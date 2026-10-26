; the LLVM IR of a Luminus program
target triple = "arm64-apple-macosx"

declare ptr @malloc(i64 noundef)
declare void @exit(i32 noundef)

declare i64 @llvm.ctpop.i64(i64)
declare void @llvm.assume(i1 noundef)

; function read_pair
define internal fastcc noundef i64 @f.read_pair(ptr noundef noalias readonly nonnull dereferenceable(16) %v0, i64 noundef %v1) mustprogress willreturn nounwind {
b0:
  %v2 = getelementptr inbounds i8, ptr %v0, i64 0
  %v3 = load i64, ptr %v2, align 8
  %v4 = getelementptr inbounds i8, ptr %v0, i64 8
  %v5 = load i64, ptr %v4, align 8
  %v6 = add nuw i64 %v3, %v5
  %v7 = mul nuw i64 %v6, %v1
  ret i64 %v7
}

; function at
define internal fastcc noundef i64 @f.at(ptr noundef nonnull %v0, i64 noundef %v1) nounwind {
b0:
  %v2 = getelementptr inbounds [8 x i8], ptr %v0, i64 %v1
  %v3 = load i64, ptr %v2, align 8
  ret i64 %v3
}

; function same
define internal fastcc noundef nonnull ptr @f.same(ptr noundef nonnull %v0) mustprogress willreturn nounwind {
b0:
  ret ptr %v0
}

; function walk
define internal tailcc void @f.walk(ptr noundef nonnull noalias %ret, ptr noundef noalias nonnull dereferenceable(16) %v0, i64 noundef %v1) nounwind {
b0:
  %v3 = icmp ne i64 %v1, 0
  br i1 %v3, label %b2, label %b1
b1:
  %t.0 = getelementptr inbounds { i64, i64, ptr, i64 }, ptr %ret, i32 0, i32 0
  store i64 0, ptr %t.0, align 8
  %t.1 = getelementptr inbounds { i64, i64, ptr, i64 }, ptr %ret, i32 0, i32 1
  store i64 %v1, ptr %t.1, align 8
  %t.2 = getelementptr inbounds { i64, i64, ptr, i64 }, ptr %ret, i32 0, i32 2
  store ptr %v0, ptr %t.2, align 8
  %t.3 = getelementptr inbounds { i64, i64, ptr, i64 }, ptr %ret, i32 0, i32 3
  store i64 %v1, ptr %t.3, align 8
  ret void
b2:
  %v6 = sub nuw i64 %v1, 1
  musttail call tailcc void @f.back(ptr noundef %ret, ptr noundef %v0, i64 noundef %v6)
  ret void
}

; function back
define internal tailcc void @f.back(ptr noundef nonnull noalias %ret, ptr noundef noalias nonnull dereferenceable(16) %v0, i64 noundef %v1) nounwind {
b0:
  musttail call tailcc void @f.walk(ptr noundef %ret, ptr noundef %v0, i64 noundef %v1)
  ret void
}

; function only_full
define internal fastcc noundef i64 @f.only_full(i64 noundef %v0.0, i64 noundef %v0.1, ptr noundef %v0.2, i64 noundef %v0.3) nounwind {
b0:
  switch i64 %v0.0, label %b0.missing [
    i64 0, label %b0.arm0
  ]
b0.arm0:
  br label %b1
b0.missing:
  unreachable
b1:
  %v1 = phi i64 [ %v0.1, %b0.arm0 ]
  %v2 = phi ptr [ %v0.2, %b0.arm0 ]
  %v3 = phi i64 [ %v0.3, %b0.arm0 ]
  ret i64 %v1
}

; function mask
define internal fastcc noundef i64 @f.mask(i64 noundef %v0, i64 noundef %v1) nounwind {
b0:
  %t.0 = call i64 @llvm.ctpop.i64(i64 %v1)
  %t.1 = icmp eq i64 %t.0, 1
  call void @llvm.assume(i1 %t.1)
  %v2 = urem i64 %v0, %v1
  ret i64 %v2
}

; function nowhere
define internal fastcc noundef i64 @f.nowhere() nounwind {
b0:
  unreachable
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %t.0 = alloca { i64, i64, ptr, i64 }
  %t.1 = call ptr @malloc(i64 noundef 16)
  %v1 = freeze ptr %t.1
  %v3 = icmp ne ptr %v1, null
  br i1 %v3, label %b2, label %b1
b1:
  %t.2 = trunc i64 1 to i32
  call void @exit(i32 noundef %t.2)
  unreachable
b2:
  call tailcc void @f.walk(ptr noundef %t.0, ptr noundef %v1, i64 noundef 0)
  %t.3 = getelementptr inbounds { i64, i64, ptr, i64 }, ptr %t.0, i32 0, i32 0
  %v6.0 = load i64, ptr %t.3, align 8
  %t.4 = getelementptr inbounds { i64, i64, ptr, i64 }, ptr %t.0, i32 0, i32 1
  %v6.1 = load i64, ptr %t.4, align 8
  %t.5 = getelementptr inbounds { i64, i64, ptr, i64 }, ptr %t.0, i32 0, i32 2
  %v6.2 = load ptr, ptr %t.5, align 8
  %t.6 = getelementptr inbounds { i64, i64, ptr, i64 }, ptr %t.0, i32 0, i32 3
  %v6.3 = load i64, ptr %t.6, align 8
  %v7 = call fastcc noundef i64 @f.only_full(i64 noundef %v6.0, i64 noundef %v6.1, ptr noundef %v6.2, i64 noundef %v6.3)
  %v8 = call fastcc noundef ptr @f.same(ptr noundef %v1)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
