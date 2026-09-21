; the LLVM IR of a Luminus program (m5.md B2)
target triple = "arm64-apple-macosx"

declare ptr @malloc(i64 noundef)
declare void @free(ptr noundef)
declare i32 @putchar(i32 noundef)
declare void @exit(i32 noundef)

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %t.0 = call ptr @malloc(i64 noundef 16)
  %v1 = freeze ptr %t.0
  %v3 = icmp ne ptr %v1, null
  br i1 %v3, label %b2, label %b1
b1:
  %t.1 = trunc i64 1 to i32
  call void @exit(i32 noundef %t.1)
  ret void
b2:
  call void @free(ptr noundef %v1)
  %t.2 = trunc i64 65 to i32
  %t.3 = call i32 @putchar(i32 noundef %t.2)
  %t.4 = freeze i32 %t.3
  %v6 = sext i32 %t.4 to i64
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
