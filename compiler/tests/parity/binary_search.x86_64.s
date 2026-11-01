f.examples_dbinary__search_dbinary__search_d1:
	testq	%rsi, %rsi
	je	.LBB0_6
	movq	%rdx, %rcx
	xorl	%eax, %eax
	xorl	%r8d, %r8d
	jmp	.LBB0_3
.LBB0_2:
	movq	%r9, %rsi
	cmpq	%r9, %r8
	jae	.LBB0_8
.LBB0_3:
	movq	%rsi, %rdx
	subq	%r8, %rdx
	shrq	%rdx
	addq	%r8, %rdx
	movq	(%rdi,%rdx,8), %r9
	cmpq	%rcx, %r9
	je	.LBB0_7
	movq	%rdx, %r9
	ja	.LBB0_2
	leaq	1(%rdx), %r8
	movq	%rsi, %r9
	jmp	.LBB0_2
.LBB0_6:
	xorl	%eax, %eax
	retq
.LBB0_7:
	movl	$1, %eax
.LBB0_8:
	retq
.Lfunc_end0:
