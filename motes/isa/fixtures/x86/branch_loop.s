    .text
    .globl _start
# branch_loop: sum 1..5 with a backward jne; rdi = 15. Exit code 15.
# Exercises a negative rel8 displacement and the not-taken fall-through.
_start:
    xor %eax, %eax
    mov $5, %rcx
loop:
    add %rcx, %rax
    dec %rcx
    jne loop
    mov %rax, %rdi
    mov $60, %rax
    syscall
