; the LLVM IR of a Luminus program
target triple = "arm64-apple-macosx"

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

; function walk_a
define internal tailcc void @f.walk_a(ptr noundef nonnull noalias %ret, i64 noundef %v0, i64 noundef %v1) nounwind {
b0:
  %v3 = icmp ne i64 %v0, 0
  br i1 %v3, label %b2, label %b1
b1:
  %t.0 = getelementptr inbounds { i64, i64, i64, i64 }, ptr %ret, i32 0, i32 0
  store i64 %v0, ptr %t.0, align 8
  %t.1 = getelementptr inbounds { i64, i64, i64, i64 }, ptr %ret, i32 0, i32 1
  store i64 %v1, ptr %t.1, align 8
  %t.2 = getelementptr inbounds { i64, i64, i64, i64 }, ptr %ret, i32 0, i32 2
  store i64 1, ptr %t.2, align 8
  %t.3 = getelementptr inbounds { i64, i64, i64, i64 }, ptr %ret, i32 0, i32 3
  store i64 7, ptr %t.3, align 8
  ret void
b2:
  %v7 = sub nuw i64 %v0, 1
  %v8 = add nuw i64 %v1, 1
  musttail call tailcc void @f.walk_b(ptr noundef %ret, i64 noundef %v7, i64 noundef %v8)
  ret void
}

; function walk_b
define internal tailcc void @f.walk_b(ptr noundef nonnull noalias %ret, i64 noundef %v0, i64 noundef %v1) nounwind {
b0:
  %v3 = icmp ne i64 %v0, 0
  br i1 %v3, label %b2, label %b1
b1:
  %t.0 = getelementptr inbounds { i64, i64, i64, i64 }, ptr %ret, i32 0, i32 0
  store i64 %v0, ptr %t.0, align 8
  %t.1 = getelementptr inbounds { i64, i64, i64, i64 }, ptr %ret, i32 0, i32 1
  store i64 %v1, ptr %t.1, align 8
  %t.2 = getelementptr inbounds { i64, i64, i64, i64 }, ptr %ret, i32 0, i32 2
  store i64 2, ptr %t.2, align 8
  %t.3 = getelementptr inbounds { i64, i64, i64, i64 }, ptr %ret, i32 0, i32 3
  store i64 7, ptr %t.3, align 8
  ret void
b2:
  %v7 = sub nuw i64 %v0, 1
  %v8 = add nuw i64 %v1, 1
  musttail call tailcc void @f.walk_a(ptr noundef %ret, i64 noundef %v7, i64 noundef %v8)
  ret void
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %t.0 = alloca { i64, i64, i64, i64 }
  call tailcc void @f.walk_a(ptr noundef %t.0, i64 noundef 1000000, i64 noundef 0)
  %t.1 = getelementptr inbounds { i64, i64, i64, i64 }, ptr %t.0, i32 0, i32 0
  %v2 = load i64, ptr %t.1, align 8
  %t.2 = getelementptr inbounds { i64, i64, i64, i64 }, ptr %t.0, i32 0, i32 1
  %v3 = load i64, ptr %t.2, align 8
  %t.3 = getelementptr inbounds { i64, i64, i64, i64 }, ptr %t.0, i32 0, i32 2
  %v4 = load i64, ptr %t.3, align 8
  %t.4 = getelementptr inbounds { i64, i64, i64, i64 }, ptr %t.0, i32 0, i32 3
  %v5 = load i64, ptr %t.4, align 8
  call fastcc void @f.print_line(i64 noundef %v2)
  call fastcc void @f.print_line(i64 noundef %v3)
  call fastcc void @f.print_line(i64 noundef %v4)
  call fastcc void @f.print_line(i64 noundef %v5)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
