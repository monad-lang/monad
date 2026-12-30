    .text
    .globl _start
# add_chain: arithmetic chain; rdi = x1 + x2 where x1 = 5,
# x2 = x1 + 3 = 8, so the exit code is 13.
_start:
    mov $5, %rax
    mov %rax, %rbx
    add $3, %rbx
    mov %rax, %rcx
    add %rbx, %rcx
    mov %rcx, %rdi
    mov $60, %rax
    syscall
