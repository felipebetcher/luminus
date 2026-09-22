f.binary__search_dbinary__search:
	movq	%rdi, %rax
	testq	%rdx, %rdx
	je	.LBB0_1
	xorl	%r9d, %r9d
	movq	%rdx, %r10
	jmp	.LBB0_3
.LBB0_8:
	incq	%rdi
	movq	%rdi, %r9
.LBB0_9:
	cmpq	%r10, %r9
	jae	.LBB0_1
.LBB0_3:
	movq	%r10, %rdi
	subq	%r9, %rdi
	shrq	%rdi
	addq	%r9, %rdi
	movq	(%rsi,%rdi,8), %r11
	cmpq	%r8, %r11
	je	.LBB0_4
	jbe	.LBB0_8
	movq	%rdi, %r10
	jmp	.LBB0_9
.LBB0_1:
	xorl	%r8d, %r8d
	xorl	%edi, %edi
	jmp	.LBB0_5
.LBB0_4:
	movb	$1, %r8b
.LBB0_5:
	movq	%rcx, 32(%rax)
	movq	%rdx, 24(%rax)
	movq	%rsi, 16(%rax)
	movq	%rdi, 8(%rax)
	andb	$1, %r8b
	movb	%r8b, (%rax)
	retq
.Lfunc_end0:
