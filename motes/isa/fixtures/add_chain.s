    .text
    .globl _start
# add_chain: arithmetic chain; a0 = 5 + 8 + ... = x1 + x2 where
# x1 = 5, x2 = x1 + 3 = 8, x3 = x1 + x2 = 13. Exit code 13.
_start:
    addi x1, x0, 5
    addi x2, x1, 3
    add x3, x1, x2
    mv x10, x3
    li x17, 93
    ecall
