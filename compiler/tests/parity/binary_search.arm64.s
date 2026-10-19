_f.examples_dbinary__search_dbinary__search_d1:
	cbz	x1, LBB0_4
	mov	x8, x0
	mov	x10, #0
	mov	w0, #1
LBB0_2:
	sub	x9, x1, x10
	add	x9, x10, x9, lsr #1
	ldr	x11, [x8, x9, lsl #3]
	cmp	x11, x2
	b.eq	LBB0_5
	cmp	x2, x11
	csel	x1, x9, x1, lo
	csinc	x10, x10, x9, lo
	cmp	x10, x1
	b.lo	LBB0_2
LBB0_4:
	mov	x0, #0
	mov	x9, #0
LBB0_5:
	mov	x1, x9
	ret
