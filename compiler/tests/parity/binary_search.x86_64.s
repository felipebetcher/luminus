f.examples_dbinary__search_dbinary__search_d1:
	testq	%rsi, %rsi
	je	.LBB0_1
	xorl	%r8d, %r8d
	jmp	.LBB0_3
.LBB0_6:
	incq	%rcx
	movq	%rcx, %r8
	cmpq	%rsi, %r8
	jae	.LBB0_8
.LBB0_3:
	movq	%rsi, %rcx
	subq	%r8, %rcx
	shrq	%rcx
	addq	%r8, %rcx
	movq	(%rdi,%rcx,8), %rax
	cmpq	%rdx, %rax
	sete	%al
	je	.LBB0_9
	jbe	.LBB0_6
	movq	%rcx, %rsi
	cmpq	%rsi, %r8
	jb	.LBB0_3
	jmp	.LBB0_8
.LBB0_1:
	xorl	%eax, %eax
.LBB0_8:
	xorl	%ecx, %ecx
.LBB0_9:
	movq	%rcx, %rdx
	retq
.Lfunc_end0:
