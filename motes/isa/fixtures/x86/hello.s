    .data
msg: .ascii "hello from x86\n"
    .text
    .globl _start
# hello: write(1, msg, 15) then exit(7). Exercises the A4.2 process
# model: the write syscall appends "hello from x86\n" to the output
# channel and returns 15 in rax; the exit syscall halts with code 7.
_start:
    lea msg(%rip), %rsi
    mov $1, %rdi
    mov $15, %rdx
    mov $1, %rax
    syscall
    mov $7, %rdi
    mov $60, %rax
    syscall
