; the LLVM IR of a Luminus program (m5.md B2)
target triple = "arm64-apple-macosx"

declare i64 @ask(i64 noundef)
declare i64 @paint(i64 noundef)

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %t.0 = zext i1 false to i64
  %t.1 = call i64 @ask(i64 noundef %t.0)
  %t.2 = freeze i64 %t.1
  %v1 = trunc i64 %t.2 to i1
  br i1 %v1, label %b2, label %b1
b1:
  %t.3 = call i64 @paint(i64 noundef 1)
  %v3 = freeze i64 %t.3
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
