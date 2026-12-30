    .option arch, +m
    .text
    .globl _start
# mul_div: M-extension mix; a0 = 74. x3 = 6*7 = 42; x5 = 100/7 = 14;
# x6 = 100%7 = 2; x3 = 42+14+2 = 58; x8 = -100/7 = -14; x9 = -100%7 = -2;
# x8 = -16; x3 = 58 - (-16) = 74. Exit code 74.
_start:
    li x1, 6
    li x2, 7
    mul x3, x1, x2
    li x4, 100
    div x5, x4, x2
    rem x6, x4, x2
    add x3, x3, x5
    add x3, x3, x6
    li x7, -100
    div x8, x7, x2
    rem x9, x7, x2
    add x8, x8, x9
    sub x3, x3, x8
    mv x10, x3
    li x17, 93
    ecall
