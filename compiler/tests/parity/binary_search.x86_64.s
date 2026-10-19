f.examples_dbinary__search_dbinary__search_d1:
	xorl	%eax, %eax
	testq	%rsi, %rsi
	je	.LBB0_8
	xorl	%r8d, %r8d
	jmp	.LBB0_2
.LBB0_6:
	incq	%rcx
	movq	%rcx, %r8
	cmpq	%rsi, %r8
	jae	.LBB0_8
.LBB0_2:
	movq	%rsi, %rcx
	subq	%r8, %rcx
	shrq	%rcx
	addq	%r8, %rcx
	movq	(%rdi,%rcx,8), %r9
	cmpq	%rdx, %r9
	je	.LBB0_3
	jbe	.LBB0_6
	movq	%rcx, %rsi
	cmpq	%rsi, %r8
	jb	.LBB0_2
.LBB0_8:
	xorl	%ecx, %ecx
	movq	%rcx, %rdx
	retq
.LBB0_3:
	movl	$1, %eax
	movq	%rcx, %rdx
	retq
.Lfunc_end0:
