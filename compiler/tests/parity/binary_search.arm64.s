_f.binary__search_dbinary__search:
	mov	x4, x2
	mov	x8, x1
	mov	x2, x0
	cbz	x1, LBB0_5
	mov	x9, #0
	mov	x10, x8
LBB0_2:
	sub	x11, x10, x9
	add	x1, x9, x11, lsr #1
	ldr	x11, [x2, x1, lsl #3]
	cmp	x11, x3
	b.eq	LBB0_6
	cmp	x3, x11
	csel	x10, x1, x10, lo
	csinc	x9, x9, x1, lo
	cmp	x9, x10
	b.lo	LBB0_2
	mov	w9, #0
	mov	x1, #0
	b	LBB0_7
LBB0_5:
	mov	w9, #0
	b	LBB0_7
LBB0_6:
	mov	w9, #1
LBB0_7:
	and	w0, w9, #0x1
	mov	x3, x8
	ret
