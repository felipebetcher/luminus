_f.examples_dbinary__search_dbinary__search_d1:
	cbz	x1, LBB0_6
	mov	x8, x1
	mov	x9, x0
	mov	x10, #0
	mov	w0, #1
LBB0_2:
	sub	x11, x8, x10
	add	x1, x10, x11, lsr #1
	ldr	x11, [x9, x1, lsl #3]
	cmp	x11, x2
	b.eq	LBB0_5
	cmp	x2, x11
	csel	x8, x1, x8, lo
	csinc	x10, x10, x1, lo
	cmp	x10, x8
	b.lo	LBB0_2
	mov	x0, #0
LBB0_5:
	ret
LBB0_6:
	mov	x0, #0
	ret
