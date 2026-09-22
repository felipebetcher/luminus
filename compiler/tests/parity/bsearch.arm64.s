_bsearch:
	subs	w9, w1, #1
	b.lt	LBB0_4
	mov	w10, #0
LBB0_2:
	sub	w8, w9, w10
	add	w8, w10, w8, lsr #1
	ldr	w11, [x0, w8, uxtw #2]
	cmp	w11, w2
	b.eq	LBB0_5
	sub	w12, w8, #1
	cmp	w11, w2
	csel	w9, w9, w12, lt
	csinc	w10, w10, w8, ge
	cmp	w10, w9
	b.le	LBB0_2
LBB0_4:
	mov	w8, #-1
LBB0_5:
	mov	x0, x8
	ret
