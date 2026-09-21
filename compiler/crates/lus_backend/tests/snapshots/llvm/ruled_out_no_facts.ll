; the LLVM IR of a Luminus program (m5.md B2)
target triple = "arm64-apple-macosx"

@s.0 = private constant [4 x i8] c"red\00"
@s.1 = private constant [6 x i8] c"green\00"

declare i32 @puts(ptr noundef)

declare void @llvm.trap()

; function show
define internal fastcc void @f.show(i64 noundef %v0) nounwind {
b0:
  switch i64 %v0, label %b0.missing [
    i64 0, label %b1
    i64 1, label %b2
  ]
b0.missing:
  call void @llvm.trap()
  unreachable
b1:
  %t.0 = call i32 @puts(ptr noundef @s.0)
  %t.1 = freeze i32 %t.0
  %v2 = sext i32 %t.1 to i64
  ret void
b2:
  %t.2 = call i32 @puts(ptr noundef @s.1)
  %t.3 = freeze i32 %t.2
  %v4 = sext i32 %t.3 to i64
  ret void
}

; function first
define internal fastcc noundef i64 @f.first(i64 noundef %v0, i64 noundef %v1) nounwind {
b0:
  %v2 = icmp uge i64 %v0, %v1
  br i1 %v2, label %b0.missing, label %b1
b0.missing:
  call void @llvm.trap()
  unreachable
b1:
  ret i64 %v0
}

; function nowhere
define internal fastcc noundef i64 @f.nowhere() nounwind {
b0:
  call void @llvm.trap()
  unreachable
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  call fastcc void @f.show(i64 noundef 0)
  call fastcc void @f.show(i64 noundef 1)
  %v5 = call fastcc noundef i64 @f.first(i64 noundef 1, i64 noundef 2)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
