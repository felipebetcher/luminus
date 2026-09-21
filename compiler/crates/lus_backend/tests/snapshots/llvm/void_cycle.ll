; the LLVM IR of a Luminus program (m5.md B2)
target triple = "arm64-apple-macosx"

; function ping
define internal tailcc void @f.ping(i64 noundef %v0) nounwind {
b0:
  %v2 = icmp ne i64 %v0, 0
  br i1 %v2, label %b2, label %b1
b1:
  ret void
b2:
  %v4 = sub nuw i64 %v0, 1
  musttail call tailcc void @f.pong(i64 noundef %v4)
  ret void
}

; function pong
define internal tailcc void @f.pong(i64 noundef %v0) nounwind {
b0:
  musttail call tailcc void @f.ping(i64 noundef %v0)
  ret void
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  call tailcc void @f.ping(i64 noundef 4)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
