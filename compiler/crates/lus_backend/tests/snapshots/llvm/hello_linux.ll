; the LLVM IR of a Luminus program (m5.md B2)
target triple = "x86_64-unknown-linux-gnu"

@s.0 = private constant [6 x i8] c"hello\00"
@s.1 = private constant [6 x i8] c"world\00"

declare i32 @puts(ptr noundef)

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %t.0 = call i32 @puts(ptr noundef @s.0)
  %t.1 = freeze i32 %t.0
  %v1 = sext i32 %t.1 to i64
  %t.2 = call i32 @puts(ptr noundef @s.1)
  %t.3 = freeze i32 %t.2
  %v3 = sext i32 %t.3 to i64
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
