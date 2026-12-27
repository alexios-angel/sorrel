# Builds GMP, MPFR, FLINT and SymEngine: libraries.sh NAME HOST MARCH
# GCC 15 reads C23 by default, which GMP's configure script is too old for.
prefix=/judges/$1
flags="-O2 $3"
jobs=2

mkdir -p /build/$1 && cd /build/$1
mkdir gmp && cd gmp
CC="gcc -std=gnu17" /src/gmp-6.3.0/configure --build=$2 --disable-shared --with-pic --prefix=$prefix > log
make -j$jobs > log 2>&1 && make install > log 2>&1
cd .. && mkdir mpfr && cd mpfr
/src/mpfr-4.2.2/configure --disable-shared --with-pic --with-gmp=$prefix --prefix=$prefix CFLAGS="$flags" > log
make -j$jobs > log 2>&1 && make install > log 2>&1
# FLINT finds out by itself what the processor has when it isn't told.
cd .. && cp -r /src/flint-3.6.0 flint && cd flint
[ $1 = small ] && host="--build=$2"
./configure $host --disable-shared --disable-debug --with-gmp=$prefix --with-mpfr=$prefix \
    --prefix=$prefix CC=gcc > log
make -j$jobs > log 2>&1 || { tail -30 log; exit 1; }
make install > log 2>&1
cd .. && mkdir symengine && cd symengine
cmake /src/symengine-0.16.1 -DCMAKE_BUILD_TYPE=Release -DCMAKE_CXX_FLAGS="$3" -DINTEGER_CLASS=flint \
    -DWITH_FLINT=ON -DWITH_MPFR=ON -DCMAKE_PREFIX_PATH=$prefix -DBUILD_TESTS=OFF -DBUILD_BENCHMARKS=OFF \
    -DCMAKE_INSTALL_PREFIX=$prefix > log 2>&1 || { tail -30 log; exit 1; }
make -j$jobs > log 2>&1 || { tail -30 log; exit 1; }
make install > log 2>&1
rm -rf /build/$1
