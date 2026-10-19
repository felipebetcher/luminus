; the LLVM IR of a Luminus program
target triple = "arm64-apple-macosx"

; function walk
define internal tailcc void @f.walk(ptr noundef nonnull noalias %ret, i64 noundef %v0, ptr noundef %v1) nounwind {
b0:
  %v3 = icmp ne i64 %v0, 0
  br i1 %v3, label %b2, label %b1
b1:
  %t.0 = getelementptr inbounds { i64, i64, ptr, i64 }, ptr %ret, i32 0, i32 0
  store i64 0, ptr %t.0, align 8
  %t.1 = getelementptr inbounds { i64, i64, ptr, i64 }, ptr %ret, i32 0, i32 1
  store i64 %v0, ptr %t.1, align 8
  %t.2 = getelementptr inbounds { i64, i64, ptr, i64 }, ptr %ret, i32 0, i32 2
  store ptr %v1, ptr %t.2, align 8
  %t.3 = getelementptr inbounds { i64, i64, ptr, i64 }, ptr %ret, i32 0, i32 3
  store i64 %v0, ptr %t.3, align 8
  ret void
b2:
  %v6 = sub nuw i64 %v0, 1
  musttail call tailcc void @f.back(ptr noundef %ret, i64 noundef %v6, ptr noundef %v1)
  ret void
}

; function back
define internal tailcc void @f.back(ptr noundef nonnull noalias %ret, i64 noundef %v0, ptr noundef %v1) nounwind {
b0:
  musttail call tailcc void @f.walk(ptr noundef %ret, i64 noundef %v0, ptr noundef %v1)
  ret void
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %t.0 = alloca { i64, i64, ptr, i64 }
  call tailcc void @f.walk(ptr noundef %t.0, i64 noundef 2, ptr noundef null)
  %t.1 = getelementptr inbounds { i64, i64, ptr, i64 }, ptr %t.0, i32 0, i32 0
  %v2.0 = load i64, ptr %t.1, align 8
  %t.2 = getelementptr inbounds { i64, i64, ptr, i64 }, ptr %t.0, i32 0, i32 1
  %v2.1 = load i64, ptr %t.2, align 8
  %t.3 = getelementptr inbounds { i64, i64, ptr, i64 }, ptr %t.0, i32 0, i32 2
  %v2.2 = load ptr, ptr %t.3, align 8
  %t.4 = getelementptr inbounds { i64, i64, ptr, i64 }, ptr %t.0, i32 0, i32 3
  %v2.3 = load i64, ptr %t.4, align 8
  switch i64 %v2.0, label %b0.missing [
    i64 0, label %b0.arm0
    i64 1, label %b2
  ]
b0.arm0:
  br label %b1
b0.missing:
  unreachable
b1:
  %v3 = phi i64 [ %v2.1, %b0.arm0 ]
  %v4 = phi ptr [ %v2.2, %b0.arm0 ]
  %v5 = phi i64 [ %v2.3, %b0.arm0 ]
  ret void
b2:
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
