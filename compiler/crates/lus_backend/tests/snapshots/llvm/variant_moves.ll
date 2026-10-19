; the LLVM IR of a Luminus program
target triple = "arm64-apple-macosx"

@s.0 = private constant [5 x i8] c"none\00"

declare i32 @puts(ptr noundef)
declare i32 @putchar(i32 noundef)

; function print_u64
define internal fastcc void @f.print_u64(i64 noundef %v0) nounwind {
b0:
  br label %b1
b1:
  %v2 = phi i64 [ %v0, %b0 ], [ %v8, %b3 ]
  %v3 = phi i64 [ 0, %b0 ], [ %v10, %b3 ]
  %v5 = icmp uge i64 %v2, 10
  br i1 %v5, label %b3, label %b2
b2:
  %v7 = icmp ne i64 %v3, 0
  br i1 %v7, label %b5, label %b4
b3:
  %v8 = sub nuw i64 %v2, 10
  %v10 = add nuw i64 %v3, 1
  br label %b1
b4:
  %v12 = add nuw i64 %v2, 48
  %t.0 = trunc i64 %v12 to i32
  %t.1 = call i32 @putchar(i32 noundef %t.0)
  %t.2 = freeze i32 %t.1
  %v13 = sext i32 %t.2 to i64
  ret void
b5:
  call fastcc void @f.print_u64(i64 noundef %v3)
  br label %b4
}

; function print_line
define internal fastcc void @f.print_line(i64 noundef %v0) nounwind {
b0:
  call fastcc void @f.print_u64(i64 noundef %v0)
  %t.0 = trunc i64 10 to i32
  %t.1 = call i32 @putchar(i32 noundef %t.0)
  %t.2 = freeze i32 %t.1
  %v2 = sext i32 %t.2 to i64
  ret void
}

; function show
define internal fastcc void @f.show(i64 noundef %v0.0, i64 noundef %v0.1) nounwind {
b0:
  switch i64 %v0.0, label %b0.missing [
    i64 0, label %b0.arm0
    i64 1, label %b2
  ]
b0.arm0:
  br label %b1
b0.missing:
  unreachable
b1:
  %v1 = phi i64 [ %v0.1, %b0.arm0 ]
  call fastcc void @f.print_line(i64 noundef %v1)
  ret void
b2:
  %t.0 = call i32 @puts(ptr noundef @s.0)
  %t.1 = freeze i32 %t.0
  %v3 = sext i32 %t.1 to i64
  ret void
}

; function down
define internal tailcc noundef { i64, i64 } @f.down(i64 noundef %v0.0, i64 noundef %v0.1, i64 noundef %v1) nounwind {
b0:
  %v3 = icmp ne i64 %v1, 0
  br i1 %v3, label %b2, label %b1
b1:
  %t.0 = insertvalue { i64, i64 } poison, i64 %v0.0, 0
  %t.1 = insertvalue { i64, i64 } %t.0, i64 %v0.1, 1
  ret { i64, i64 } %t.1
b2:
  %v5 = sub nuw i64 %v1, 1
  %t.2 = musttail call tailcc noundef { i64, i64 } @f.up(i64 noundef %v0.0, i64 noundef %v0.1, i64 noundef %v5)
  ret { i64, i64 } %t.2
}

; function up
define internal tailcc noundef { i64, i64 } @f.up(i64 noundef %v0.0, i64 noundef %v0.1, i64 noundef %v1) nounwind {
b0:
  %t.0 = musttail call tailcc noundef { i64, i64 } @f.down(i64 noundef %v0.0, i64 noundef %v0.1, i64 noundef %v1)
  ret { i64, i64 } %t.0
}

; function wide_down
define internal tailcc void @f.wide_down(ptr noundef nonnull noalias %ret, i64 noundef %v0) nounwind {
b0:
  %v2 = icmp ne i64 %v0, 0
  br i1 %v2, label %b2, label %b1
b1:
  %t.0 = getelementptr inbounds { i64, i64, i64, i64 }, ptr %ret, i32 0, i32 0
  store i64 0, ptr %t.0, align 8
  %t.1 = getelementptr inbounds { i64, i64, i64, i64 }, ptr %ret, i32 0, i32 1
  store i64 9, ptr %t.1, align 8
  %t.2 = getelementptr inbounds { i64, i64, i64, i64 }, ptr %ret, i32 0, i32 2
  store i64 1, ptr %t.2, align 8
  %t.3 = getelementptr inbounds { i64, i64, i64, i64 }, ptr %ret, i32 0, i32 3
  store i64 0, ptr %t.3, align 8
  ret void
b2:
  %v7 = sub nuw i64 %v0, 1
  musttail call tailcc void @f.wide_up(ptr noundef %ret, i64 noundef %v7)
  ret void
}

; function wide_up
define internal tailcc void @f.wide_up(ptr noundef nonnull noalias %ret, i64 noundef %v0) nounwind {
b0:
  musttail call tailcc void @f.wide_down(ptr noundef %ret, i64 noundef %v0)
  ret void
}

; function spread
define internal fastcc noundef { i64, i64, i64 } @f.spread(i64 noundef %v0) nounwind {
b0:
  %v3 = add nuw i64 %v0, 1
  %t.0 = insertvalue { i64, i64, i64 } poison, i64 %v3, 0
  %t.1 = insertvalue { i64, i64, i64 } %t.0, i64 0, 1
  %t.2 = insertvalue { i64, i64, i64 } %t.1, i64 %v0, 2
  ret { i64, i64, i64 } %t.2
}

; function pick
define internal fastcc noundef i64 @f.pick(i64 noundef %v0.0, i64 noundef %v0.1) nounwind {
b0:
  switch i64 %v0.0, label %b0.missing [
    i64 0, label %b0.arm0
    i64 1, label %b0.arm1
  ]
b0.arm0:
  br label %b1
b0.arm1:
  br label %b1
b0.missing:
  unreachable
b1:
  %v1 = phi i64 [ %v0.1, %b0.arm0 ], [ %v0.1, %b0.arm1 ]
  ret i64 %v1
}

; function choose
define internal fastcc void @f.choose(i64 noundef %v0) nounwind {
b0:
  %v2 = icmp ne i64 %v0, 0
  br i1 %v2, label %b2, label %b1
b1:
  br label %b3
b2:
  br label %b3
b3:
  %v5.0 = phi i64 [ 1, %b1 ], [ 0, %b2 ]
  %v5.1 = phi i64 [ 0, %b1 ], [ %v0, %b2 ]
  call fastcc void @f.show(i64 noundef %v5.0, i64 noundef %v5.1)
  ret void
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %t.0 = alloca { i64, i64, i64, i64 }
  %t.1 = call tailcc noundef { i64, i64 } @f.down(i64 noundef 0, i64 noundef 5, i64 noundef 4)
  %v3.0 = extractvalue { i64, i64 } %t.1, 0
  %v3.1 = extractvalue { i64, i64 } %t.1, 1
  call fastcc void @f.show(i64 noundef %v3.0, i64 noundef %v3.1)
  call tailcc void @f.wide_down(ptr noundef %t.0, i64 noundef 3)
  %t.2 = getelementptr inbounds { i64, i64, i64, i64 }, ptr %t.0, i32 0, i32 0
  %v5.0 = load i64, ptr %t.2, align 8
  %t.3 = getelementptr inbounds { i64, i64, i64, i64 }, ptr %t.0, i32 0, i32 1
  %v5.1 = load i64, ptr %t.3, align 8
  %t.4 = getelementptr inbounds { i64, i64, i64, i64 }, ptr %t.0, i32 0, i32 2
  %v6.0 = load i64, ptr %t.4, align 8
  %t.5 = getelementptr inbounds { i64, i64, i64, i64 }, ptr %t.0, i32 0, i32 3
  %v6.1 = load i64, ptr %t.5, align 8
  call fastcc void @f.show(i64 noundef %v5.0, i64 noundef %v5.1)
  call fastcc void @f.show(i64 noundef %v6.0, i64 noundef %v6.1)
  %t.6 = call fastcc noundef { i64, i64, i64 } @f.spread(i64 noundef 7)
  %v8 = extractvalue { i64, i64, i64 } %t.6, 0
  %v9.0 = extractvalue { i64, i64, i64 } %t.6, 1
  %v9.1 = extractvalue { i64, i64, i64 } %t.6, 2
  call fastcc void @f.print_line(i64 noundef %v8)
  call fastcc void @f.show(i64 noundef %v9.0, i64 noundef %v9.1)
  %v12 = call fastcc noundef i64 @f.pick(i64 noundef 1, i64 noundef 1)
  call fastcc void @f.print_line(i64 noundef %v12)
  %v15 = call fastcc noundef i64 @f.pick(i64 noundef 0, i64 noundef 2)
  call fastcc void @f.print_line(i64 noundef %v15)
  call fastcc void @f.choose(i64 noundef 0)
  call fastcc void @f.choose(i64 noundef 6)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
