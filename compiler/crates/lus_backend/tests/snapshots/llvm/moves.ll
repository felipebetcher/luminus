; the LLVM IR of a Luminus program
target triple = "arm64-apple-macosx"

; function get
define internal fastcc { i64, i64 } @f.get(ptr noundef %v0) nounwind {
b0:
  %t.0 = load i8, ptr %v0, align 1
  %t.1 = freeze i8 %t.0
  %v1.0 = zext i8 %t.1 to i64
  %t.2 = getelementptr i8, ptr %v0, i64 8
  %t.3 = load i64, ptr %t.2, align 8
  %v1.1 = freeze i64 %t.3
  %t.4 = insertvalue { i64, i64 } poison, i64 %v1.0, 0
  %t.5 = insertvalue { i64, i64 } %t.4, i64 %v1.1, 1
  ret { i64, i64 } %t.5
}

; function put
define internal fastcc void @f.put(ptr noundef %v0, i64 noundef %v1.0, i64 %v1.1) nounwind {
b0:
  %t.0 = trunc i64 %v1.0 to i8
  store i8 %t.0, ptr %v0, align 1
  %t.1 = getelementptr i8, ptr %v0, i64 8
  store i64 %v1.1, ptr %t.1, align 8
  ret void
}

; function get_mixed
define internal fastcc noundef { i64, i64, ptr } @f.get_mixed(ptr noundef %v0) nounwind {
b0:
  %t.0 = load i8, ptr %v0, align 1
  %t.1 = freeze i8 %t.0
  %v1.0 = zext i8 %t.1 to i64
  switch i64 %v1.0, label %b0.i0.ctor0 [
    i64 1, label %b0.i0.ctor1
  ]
b0.i0.ctor0:
  %t.3 = getelementptr i8, ptr %v0, i64 8
  %t.2 = load i64, ptr %t.3, align 8
  %t.5 = getelementptr i8, ptr %v0, i64 16
  %t.4 = load ptr, ptr %t.5, align 8
  br label %b0.i0.join
b0.i0.ctor1:
  %t.7 = getelementptr i8, ptr %v0, i64 8
  %t.6 = load ptr, ptr %t.7, align 8
  %t.9 = getelementptr i8, ptr %v0, i64 16
  %t.8 = load i64, ptr %t.9, align 8
  br label %b0.i0.join
b0.i0.join:
  %v1.1 = phi i64 [ %t.2, %b0.i0.ctor0 ], [ %t.8, %b0.i0.ctor1 ]
  %v1.2 = phi ptr [ %t.4, %b0.i0.ctor0 ], [ %t.6, %b0.i0.ctor1 ]
  %t.10 = insertvalue { i64, i64, ptr } poison, i64 %v1.0, 0
  %t.11 = insertvalue { i64, i64, ptr } %t.10, i64 %v1.1, 1
  %t.12 = insertvalue { i64, i64, ptr } %t.11, ptr %v1.2, 2
  ret { i64, i64, ptr } %t.12
}

; function put_mixed
define internal fastcc void @f.put_mixed(ptr noundef %v0, i64 noundef %v1.0, i64 noundef %v1.1, ptr noundef %v1.2) nounwind {
b0:
  %t.0 = trunc i64 %v1.0 to i8
  store i8 %t.0, ptr %v0, align 1
  switch i64 %v1.0, label %b0.i0.ctor0 [
    i64 1, label %b0.i0.ctor1
  ]
b0.i0.ctor0:
  %t.1 = getelementptr i8, ptr %v0, i64 8
  store i64 %v1.1, ptr %t.1, align 8
  %t.2 = getelementptr i8, ptr %v0, i64 16
  store ptr %v1.2, ptr %t.2, align 8
  br label %b0.i0.join
b0.i0.ctor1:
  %t.3 = getelementptr i8, ptr %v0, i64 8
  store ptr %v1.2, ptr %t.3, align 8
  %t.4 = getelementptr i8, ptr %v0, i64 16
  store i64 %v1.1, ptr %t.4, align 8
  br label %b0.i0.join
b0.i0.join:
  ret void
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
