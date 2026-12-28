// One tile of a matrix product modulo p, for p < 2^30: out[i, j] is the sum of left[k, i] * right[k, j]
// over all k, reduced modulo p.
//
// No sum can overflow. Eight products are below 2^63, and a sum of 2^63 or more loses `fold`, the
// largest multiple of p up to 2^63, before the next eight are added.
//
// The remainder comes from a product with `reciprocal`, which is 2^64 / p rounded down (Barrett,
// "Implementing the Rivest Shamir and Adleman public key encryption algorithm", 1986). The quotient
// is right or one too small, so the remainder is below 2 p, and the smaller one of `rest` and
// `rest - p` is right, because a difference below zero is a huge number here.
func.func @matrix_tile(%left: memref<?x?xi32>, %right: memref<?x?xi32>, %out: memref<?x?xi32>,
                       %rows: index, %columns: index, %runs: index,
                       %p: i64, %fold: i64, %reciprocal: i64) {
  %c0 = arith.constant 0 : index
  %c1 = arith.constant 1 : index
  %c8 = arith.constant 8 : index
  %zero = arith.constant 0 : i64
  %c63 = arith.constant 63 : i64
  scf.parallel (%i, %j) = (%c0, %c0) to (%rows, %columns) step (%c1, %c1) {
    %sum = scf.for %run = %c0 to %runs step %c1 iter_args(%before = %zero) -> (i64) {
      %first = arith.muli %run, %c8 : index
      %eight = scf.for %t = %c0 to %c8 step %c1 iter_args(%so_far = %before) -> (i64) {
        %k = arith.addi %first, %t : index
        %x = memref.load %left[%k, %i] : memref<?x?xi32>
        %y = memref.load %right[%k, %j] : memref<?x?xi32>
        %x_wide = arith.extui %x : i32 to i64
        %y_wide = arith.extui %y : i32 to i64
        %product = arith.muli %x_wide, %y_wide : i64
        %next = arith.addi %so_far, %product : i64
        scf.yield %next : i64
      }
      %is_large = arith.shrsi %eight, %c63 : i64
      %extra = arith.andi %is_large, %fold : i64
      %less = arith.subi %eight, %extra : i64
      scf.yield %less : i64
    }
    %below, %quotient = arith.mului_extended %sum, %reciprocal : i64
    %part = arith.muli %quotient, %p : i64
    %rest = arith.subi %sum, %part : i64
    %other = arith.subi %rest, %p : i64
    %smaller = arith.minui %rest, %other : i64
    %entry = arith.trunci %smaller : i64 to i32
    memref.store %entry, %out[%i, %j] : memref<?x?xi32>
    scf.reduce
  }
  return
}
