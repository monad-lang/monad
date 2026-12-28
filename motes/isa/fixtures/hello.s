    .data
msg: .ascii "hello from riscv\n"
    .text
    .globl _start
# hello: write(1, msg, 17) then exit(7). Exercises the A5 process
# model: the write syscall appends "hello from riscv\n" to the output
# channel and returns 17 in a0; the exit syscall halts with code 7.
_start:
    la x1, msg
    li x10, 1
    mv x11, x1
    li x12, 17
    li x17, 64
    ecall
    li x10, 7
    li x17, 93
    ecall
