    .text
    .globl _start
# branch_loop: sum 1..5 with a backward bne; a0 = 15. Exit code 15.
# Exercises B-type negative immediates and the not-taken fall-through.
_start:
    li x1, 0
    li x2, 5
loop:
    add x1, x1, x2
    addi x2, x2, -1
    bne x2, x0, loop
    mv x10, x1
    li x17, 93
    ecall
