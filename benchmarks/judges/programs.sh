# Compiles the programs that answer the questions: programs.sh NAME MARCH
prefix=/judges/$1

mkdir -p $prefix/bin
gcc -O2 $2 -o $prefix/bin/flint flint.c -I$prefix/include -I$prefix/include/flint \
    $prefix/lib/libflint.a $prefix/lib/libmpfr.a $prefix/lib/libgmp.a -lm -lpthread
g++ -O2 $2 -std=c++17 -static-libstdc++ -static-libgcc -o $prefix/bin/symengine symengine.cpp \
    -I$prefix/include $prefix/lib/libsymengine.a $prefix/lib/libflint.a $prefix/lib/libmpfr.a \
    $prefix/lib/libgmp.a -lm -lpthread
rm -r $prefix/lib $prefix/include
