// Written by tools/kernels.py from kernels/matrix.mlir. Change that, not this file.
kernel void matrix_tile(global const uint *restrict left,
                        global const uint *restrict right,
                        global uint *restrict out,
                        ulong tiles,
                        ulong runs,
                        ulong p,
                        ulong fold,
                        ulong reciprocal) {
    const size_t j = get_global_id(0) % 16;
    const size_t across = get_global_id(0) / 16, down = get_global_id(1);
    left += down * runs * 32;
    right += across * runs * 128;
    out += (down * tiles + across) * 64;
    ulong4 before = 0;
    for (size_t run = 0; run < runs; run++) {
        size_t first = run * 8;
        ulong4 so_far = before;
        for (size_t t = 0; t < 8; t++) {
            size_t k = first + t;
            uint4 x = vload4(k, left);
            uint y = right[k * 16 + j];
            ulong4 x_wide = convert_ulong4(x);
            ulong y_wide = convert_ulong(y);
            ulong4 product = x_wide * y_wide;
            ulong4 next = so_far + product;
            so_far = next;
        }
        ulong4 is_large = as_ulong4(as_long4(so_far) >> 63);
        ulong4 extra = is_large & fold;
        ulong4 less = so_far - extra;
        before = less;
    }
    ulong4 quotient = mul_hi((ulong4)(before), (ulong4)(reciprocal));
    ulong4 part = quotient * p;
    ulong4 rest = before - part;
    ulong4 other = rest - p;
    ulong4 smaller = min(rest, other);
    uint4 entry = convert_uint4(smaller);
    out[0 + j] = entry.s0;
    out[16 + j] = entry.s1;
    out[32 + j] = entry.s2;
    out[48 + j] = entry.s3;
}
