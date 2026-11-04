; the LLVM IR of a Luminus program
target triple = "x86_64-unknown-linux-gnu"

@s.0 = private constant [31 x i8] c"%.2f and %.3f, through printf\0A\00"
@s.1 = private constant [31 x i8] c"%.2f and %.3f, an f32 widened\0A\00"
@s.2 = private constant [25 x i8] c"C takes and gives an f32\00"
@s.3 = private constant [24 x i8] c"the f32 C gave is wrong\00"
@s.4 = private constant [26 x i8] c"and f64 beside an integer\00"
@s.5 = private constant [24 x i8] c"the f64 C gave is wrong\00"
@s.6 = private constant [38 x i8] c"C takes and gives a struct of two f32\00"
@s.7 = private constant [25 x i8] c"the pair C gave is wrong\00"
@s.8 = private constant [17 x i8] c"and of three f64\00"
@s.9 = private constant [27 x i8] c"the triple C gave is wrong\00"
@s.10 = private constant [29 x i8] c"and an f64 beside an integer\00"
@s.11 = private constant [37 x i8] c"the f64 of the mixed struct is wrong\00"
@s.12 = private constant [26 x i8] c"and the integer beside it\00"
@s.13 = private constant [41 x i8] c"the integer of the mixed struct is wrong\00"
@s.14 = private constant [37 x i8] c"and an f32 in a word with an integer\00"
@s.15 = private constant [39 x i8] c"the f32 of the counted struct is wrong\00"
@s.16 = private constant [41 x i8] c"and a struct after every vector register\00"
@s.17 = private constant [40 x i8] c"the struct after eight doubles is wrong\00"

declare i32 @printf(ptr noundef, ...)
declare float @scale(float noundef, float noundef)
declare i32 @puts(ptr noundef)
declare double @mix(double noundef, i64 noundef, float noundef, double noundef)
declare <2 x float> @swap(<2 x float> noundef)
declare void @shift(ptr sret([3 x i64]) align 8, ptr noundef byval([3 x i64]) align 8, double noundef)
declare { double, i64 } @twice(double noundef, i64 noundef)
declare i64 @next(i64 noundef)
declare double @after_eight(double noundef, double noundef, double noundef, double noundef, double noundef, double noundef, double noundef, double noundef, ptr noundef byval([2 x i64]) align 8)

; function main_dmain
define internal fastcc void @f.main_dmain() nounwind {
b0:
  call fastcc void @f.main_dalone()
  call fastcc void @f.main_dstructs()
  %v2 = bitcast i64 4609434218613702656 to double
  %v4 = bitcast i64 4593671619917905920 to double
  %t.0 = call i32 (ptr, ...) @printf(ptr noundef @s.0, double noundef %v2, double noundef %v4)
  %v5 = freeze i32 %t.0
  %v7 = bitcast i32 1061158912 to float
  %v9 = bitcast i32 1073741824 to float
  %t.1 = call float @scale(float noundef %v7, float noundef %v9)
  %v10 = freeze float %t.1
  %v12 = fpext float %v10 to double
  %v14 = bitcast i64 4598175219545276416 to double
  %t.2 = call i32 (ptr, ...) @printf(ptr noundef @s.1, double noundef %v12, double noundef %v14)
  %v15 = freeze i32 %t.2
  ret void
}

; function main_dalone
define internal fastcc void @f.main_dalone() nounwind {
b0:
  %v1 = bitcast i32 1069547520 to float
  %v3 = bitcast i32 1082130432 to float
  %t.0 = call float @scale(float noundef %v1, float noundef %v3)
  %v4 = freeze float %t.0
  %v6 = bitcast i32 1086324736 to float
  %v7 = fcmp une float %v4, %v6
  br i1 %v7, label %b2, label %b1
b1:
  %t.1 = call i32 @puts(ptr noundef @s.2)
  %t.2 = freeze i32 %t.1
  %v9 = sext i32 %t.2 to i64
  br label %b3
b2:
  %t.3 = call i32 @puts(ptr noundef @s.3)
  %t.4 = freeze i32 %t.3
  %v11 = sext i32 %t.4 to i64
  br label %b3
b3:
  %v13 = bitcast i64 4602678819172646912 to double
  %v16 = bitcast i32 1048576000 to float
  %v18 = bitcast i64 4608308318706860032 to double
  %t.5 = call double @mix(double noundef %v13, i64 noundef 2, float noundef %v16, double noundef %v18)
  %v19 = freeze double %t.5
  %v21 = bitcast i64 4616189618054758400 to double
  %v22 = fcmp une double %v19, %v21
  br i1 %v22, label %b5, label %b4
b4:
  %t.6 = call i32 @puts(ptr noundef @s.4)
  %t.7 = freeze i32 %t.6
  %v24 = sext i32 %t.7 to i64
  br label %b6
b5:
  %t.8 = call i32 @puts(ptr noundef @s.5)
  %t.9 = freeze i32 %t.8
  %v26 = sext i32 %t.9 to i64
  br label %b6
b6:
  ret void
}

; function main_dstructs
define internal fastcc void @f.main_dstructs() nounwind {
b0:
  %t.0 = alloca [1 x i64], align 8
  %t.1 = alloca [1 x i64], align 8
  %t.2 = alloca [3 x i64], align 8
  %t.3 = alloca [3 x i64], align 8
  %t.4 = alloca [2 x i64], align 8
  %t.5 = alloca [2 x i64], align 8
  %t.6 = alloca [1 x i64], align 8
  %t.7 = alloca [1 x i64], align 8
  %t.8 = alloca [2 x i64], align 8
  %v1 = bitcast i32 1065353216 to float
  %v3 = bitcast i32 1073741824 to float
  store float %v1, ptr %t.0, align 4
  %t.9 = getelementptr i8, ptr %t.0, i64 4
  store float %v3, ptr %t.9, align 4
  %t.10 = load <2 x float>, ptr %t.0, align 8
  %t.11 = freeze <2 x float> %t.10
  %t.12 = call <2 x float> @swap(<2 x float> noundef %t.11)
  %t.13 = freeze <2 x float> %t.12
  store <2 x float> %t.13, ptr %t.1, align 8
  %t.14 = load float, ptr %t.1, align 4
  %v4 = freeze float %t.14
  %t.16 = getelementptr i8, ptr %t.1, i64 4
  %t.15 = load float, ptr %t.16, align 4
  %v5 = freeze float %t.15
  %v7 = bitcast i32 1073741824 to float
  %v8 = fcmp une float %v4, %v7
  br i1 %v8, label %b2, label %b1
b1:
  %t.17 = call i32 @puts(ptr noundef @s.6)
  %t.18 = freeze i32 %t.17
  %v10 = sext i32 %t.18 to i64
  br label %b3
b2:
  %t.19 = call i32 @puts(ptr noundef @s.7)
  %t.20 = freeze i32 %t.19
  %v12 = sext i32 %t.20 to i64
  br label %b3
b3:
  %v14 = bitcast i64 4607182418800017408 to double
  %v16 = bitcast i64 4611686018427387904 to double
  %v18 = bitcast i64 4613937818241073152 to double
  %v20 = bitcast i64 4602678819172646912 to double
  store double %v14, ptr %t.2, align 8
  %t.21 = getelementptr i8, ptr %t.2, i64 8
  store double %v16, ptr %t.21, align 8
  %t.22 = getelementptr i8, ptr %t.2, i64 16
  store double %v18, ptr %t.22, align 8
  call void @shift(ptr sret([3 x i64]) align 8 %t.3, ptr noundef byval([3 x i64]) align 8 %t.2, double noundef %v20)
  %t.23 = load double, ptr %t.3, align 8
  %v21 = freeze double %t.23
  %t.25 = getelementptr i8, ptr %t.3, i64 8
  %t.24 = load double, ptr %t.25, align 8
  %v22 = freeze double %t.24
  %t.27 = getelementptr i8, ptr %t.3, i64 16
  %t.26 = load double, ptr %t.27, align 8
  %v23 = freeze double %t.26
  %v25 = bitcast i64 4615063718147915776 to double
  %v26 = fcmp une double %v23, %v25
  br i1 %v26, label %b5, label %b4
b4:
  %t.28 = call i32 @puts(ptr noundef @s.8)
  %t.29 = freeze i32 %t.28
  %v28 = sext i32 %t.29 to i64
  br label %b6
b5:
  %t.30 = call i32 @puts(ptr noundef @s.9)
  %t.31 = freeze i32 %t.30
  %v30 = sext i32 %t.31 to i64
  br label %b6
b6:
  %v32 = bitcast i64 4608308318706860032 to double
  store double %v32, ptr %t.4, align 8
  %t.32 = getelementptr i8, ptr %t.4, i64 8
  store i64 3, ptr %t.32, align 8
  %t.33 = load double, ptr %t.4, align 8
  %t.34 = freeze double %t.33
  %t.35 = getelementptr i8, ptr %t.4, i64 8
  %t.36 = load i64, ptr %t.35, align 8
  %t.37 = freeze i64 %t.36
  %t.38 = call { double, i64 } @twice(double noundef %t.34, i64 noundef %t.37)
  %t.39 = extractvalue { double, i64 } %t.38, 0
  %t.40 = freeze double %t.39
  store double %t.40, ptr %t.5, align 8
  %t.41 = extractvalue { double, i64 } %t.38, 1
  %t.42 = freeze i64 %t.41
  %t.43 = getelementptr i8, ptr %t.5, i64 8
  store i64 %t.42, ptr %t.43, align 8
  %t.44 = load double, ptr %t.5, align 8
  %v34 = freeze double %t.44
  %t.46 = getelementptr i8, ptr %t.5, i64 8
  %t.45 = load i64, ptr %t.46, align 8
  %v35 = freeze i64 %t.45
  %v37 = bitcast i64 4612811918334230528 to double
  %v38 = fcmp une double %v34, %v37
  br i1 %v38, label %b8, label %b7
b7:
  %t.47 = call i32 @puts(ptr noundef @s.10)
  %t.48 = freeze i32 %t.47
  %v40 = sext i32 %t.48 to i64
  br label %b9
b8:
  %t.49 = call i32 @puts(ptr noundef @s.11)
  %t.50 = freeze i32 %t.49
  %v42 = sext i32 %t.50 to i64
  br label %b9
b9:
  %v44 = icmp ne i64 %v35, 6
  br i1 %v44, label %b11, label %b10
b10:
  %t.51 = call i32 @puts(ptr noundef @s.12)
  %t.52 = freeze i32 %t.51
  %v46 = sext i32 %t.52 to i64
  br label %b12
b11:
  %t.53 = call i32 @puts(ptr noundef @s.13)
  %t.54 = freeze i32 %t.53
  %v48 = sext i32 %t.54 to i64
  br label %b12
b12:
  %v50 = bitcast i32 1056964608 to float
  store float %v50, ptr %t.6, align 4
  %t.55 = getelementptr i8, ptr %t.6, i64 4
  store i32 7, ptr %t.55, align 4
  %t.56 = load i64, ptr %t.6, align 8
  %t.57 = freeze i64 %t.56
  %t.58 = call i64 @next(i64 noundef %t.57)
  %t.59 = freeze i64 %t.58
  store i64 %t.59, ptr %t.7, align 8
  %t.60 = load float, ptr %t.7, align 4
  %v52 = freeze float %t.60
  %t.62 = getelementptr i8, ptr %t.7, i64 4
  %t.61 = load i32, ptr %t.62, align 4
  %v53 = freeze i32 %t.61
  %v55 = bitcast i32 1069547520 to float
  %v56 = fcmp une float %v52, %v55
  br i1 %v56, label %b14, label %b13
b13:
  %t.63 = call i32 @puts(ptr noundef @s.14)
  %t.64 = freeze i32 %t.63
  %v58 = sext i32 %t.64 to i64
  br label %b15
b14:
  %t.65 = call i32 @puts(ptr noundef @s.15)
  %t.66 = freeze i32 %t.65
  %v60 = sext i32 %t.66 to i64
  br label %b15
b15:
  %v62 = bitcast i64 4607182418800017408 to double
  %v64 = bitcast i64 4611686018427387904 to double
  %v66 = bitcast i64 4613937818241073152 to double
  %v68 = bitcast i64 4616189618054758400 to double
  %v70 = bitcast i64 4617315517961601024 to double
  %v72 = bitcast i64 4618441417868443648 to double
  %v74 = bitcast i64 4619567317775286272 to double
  %v76 = bitcast i64 4620693217682128896 to double
  %v78 = bitcast i64 4602678819172646912 to double
  store double %v78, ptr %t.8, align 8
  %t.67 = getelementptr i8, ptr %t.8, i64 8
  store i64 4, ptr %t.67, align 8
  %t.68 = call double @after_eight(double noundef %v62, double noundef %v64, double noundef %v66, double noundef %v68, double noundef %v70, double noundef %v72, double noundef %v74, double noundef %v76, ptr noundef byval([2 x i64]) align 8 %t.8)
  %v80 = freeze double %t.68
  %v82 = bitcast i64 4630896685587890176 to double
  %v83 = fcmp une double %v80, %v82
  br i1 %v83, label %b17, label %b16
b16:
  %t.69 = call i32 @puts(ptr noundef @s.16)
  %t.70 = freeze i32 %t.69
  %v85 = sext i32 %t.70 to i64
  br label %b18
b17:
  %t.71 = call i32 @puts(ptr noundef @s.17)
  %t.72 = freeze i32 %t.71
  %v87 = sext i32 %t.72 to i64
  br label %b18
b18:
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.main_dmain()
  ret i32 0
}
