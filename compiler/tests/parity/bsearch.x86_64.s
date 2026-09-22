bsearch:
	movl	$-1, %eax
	testl	%esi, %esi
	jle	.LBB0_8
	decl	%esi
	xorl	%ecx, %ecx
	jmp	.LBB0_2
.LBB0_6:
	decl	%r8d
	movl	%r8d, %esi
	cmpl	%esi, %ecx
	jg	.LBB0_8
.LBB0_2:
	movl	%esi, %r8d
	subl	%ecx, %r8d
	shrl	%r8d
	addl	%ecx, %r8d
	movl	(%rdi,%r8,4), %r9d
	cmpl	%edx, %r9d
	je	.LBB0_3
	jge	.LBB0_6
	incl	%r8d
	movl	%r8d, %ecx
	cmpl	%esi, %ecx
	jle	.LBB0_2
.LBB0_8:
	retq
.LBB0_3:
	movl	%r8d, %eax
	retq
.Lfunc_end0:
