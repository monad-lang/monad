    .text
    .globl _start
# shift_slt: srai of a negative, slti signed compare, slli; a0 = 13.
# x1 = -8; x2 = x1 >>> 1 = -4; x3 = (x1 < 0 signed) = 1;
# x5 = x2 + x3 = -3; x6 = 1 << 4 = 16; x5 = x5 + x6 = 13. Exit code 13.
_start:
    li x1, -8
    srai x2, x1, 1
    slti x3, x1, 0
    add x5, x2, x3
    li x6, 1
    slli x6, x6, 4
    add x5, x5, x6
    mv x10, x5
    li x17, 93
    ecall
