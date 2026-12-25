import OMAReductions.R_oeis_a349661_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 1000000000 < n ≤ 1000000150, n % 4 = 0 and n % 16 ≠ 0 satisfies the claim H2 of oeis-a349661.R1.H2.R1.H2.R1, by explicit witnesses.
  The leftover is every such n > 1000000150.
-/

namespace OMA.R_oeis_a349661_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1000000001 (hp1 : 1000000001%4 = 0) (hp2 : 1000000001%16 ≠ 0) : ∃ x y r k : ℕ, 1000000001 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000002 (hp1 : 1000000002%4 = 0) (hp2 : 1000000002%16 ≠ 0) : ∃ x y r k : ℕ, 1000000002 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000003 (hp1 : 1000000003%4 = 0) (hp2 : 1000000003%16 ≠ 0) : ∃ x y r k : ℕ, 1000000003 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000004 (hp1 : 1000000004%4 = 0) (hp2 : 1000000004%16 ≠ 0) : ∃ x y r k : ℕ, 1000000004 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 3926, 20620, 13, by norm_num⟩
private theorem exists_1000000005 (hp1 : 1000000005%4 = 0) (hp2 : 1000000005%16 ≠ 0) : ∃ x y r k : ℕ, 1000000005 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000006 (hp1 : 1000000006%4 = 0) (hp2 : 1000000006%16 ≠ 0) : ∃ x y r k : ℕ, 1000000006 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000007 (hp1 : 1000000007%4 = 0) (hp2 : 1000000007%16 ≠ 0) : ∃ x y r k : ℕ, 1000000007 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000008 (hp1 : 1000000008%4 = 0) (hp2 : 1000000008%16 ≠ 0) : ∃ x y r k : ℕ, 1000000008 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 664, 15210, 14, by norm_num⟩
private theorem exists_1000000009 (hp1 : 1000000009%4 = 0) (hp2 : 1000000009%16 ≠ 0) : ∃ x y r k : ℕ, 1000000009 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000010 (hp1 : 1000000010%4 = 0) (hp2 : 1000000010%16 ≠ 0) : ∃ x y r k : ℕ, 1000000010 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000011 (hp1 : 1000000011%4 = 0) (hp2 : 1000000011%16 ≠ 0) : ∃ x y r k : ℕ, 1000000011 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000012 (hp1 : 1000000012%4 = 0) (hp2 : 1000000012%16 ≠ 0) : ∃ x y r k : ℕ, 1000000012 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 3114, 22252, 1, by norm_num⟩
private theorem exists_1000000013 (hp1 : 1000000013%4 = 0) (hp2 : 1000000013%16 ≠ 0) : ∃ x y r k : ℕ, 1000000013 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000014 (hp1 : 1000000014%4 = 0) (hp2 : 1000000014%16 ≠ 0) : ∃ x y r k : ℕ, 1000000014 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000015 (hp1 : 1000000015%4 = 0) (hp2 : 1000000015%16 ≠ 0) : ∃ x y r k : ℕ, 1000000015 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000016 (hp1 : 1000000016%4 = 0) (hp2 : 1000000016%16 ≠ 0) : ∃ x y r k : ℕ, 1000000016 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd (by decide) hp2
private theorem exists_1000000017 (hp1 : 1000000017%4 = 0) (hp2 : 1000000017%16 ≠ 0) : ∃ x y r k : ℕ, 1000000017 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000018 (hp1 : 1000000018%4 = 0) (hp2 : 1000000018%16 ≠ 0) : ∃ x y r k : ℕ, 1000000018 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000019 (hp1 : 1000000019%4 = 0) (hp2 : 1000000019%16 ≠ 0) : ∃ x y r k : ℕ, 1000000019 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000020 (hp1 : 1000000020%4 = 0) (hp2 : 1000000020%16 ≠ 0) : ∃ x y r k : ℕ, 1000000020 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 9584, 21309, 0, by norm_num⟩
private theorem exists_1000000021 (hp1 : 1000000021%4 = 0) (hp2 : 1000000021%16 ≠ 0) : ∃ x y r k : ℕ, 1000000021 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000022 (hp1 : 1000000022%4 = 0) (hp2 : 1000000022%16 ≠ 0) : ∃ x y r k : ℕ, 1000000022 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000023 (hp1 : 1000000023%4 = 0) (hp2 : 1000000023%16 ≠ 0) : ∃ x y r k : ℕ, 1000000023 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000024 (hp1 : 1000000024%4 = 0) (hp2 : 1000000024%16 ≠ 0) : ∃ x y r k : ℕ, 1000000024 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 6636, 20270, 13, by norm_num⟩
private theorem exists_1000000025 (hp1 : 1000000025%4 = 0) (hp2 : 1000000025%16 ≠ 0) : ∃ x y r k : ℕ, 1000000025 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000026 (hp1 : 1000000026%4 = 0) (hp2 : 1000000026%16 ≠ 0) : ∃ x y r k : ℕ, 1000000026 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000027 (hp1 : 1000000027%4 = 0) (hp2 : 1000000027%16 ≠ 0) : ∃ x y r k : ℕ, 1000000027 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000028 (hp1 : 1000000028%4 = 0) (hp2 : 1000000028%16 ≠ 0) : ∃ x y r k : ℕ, 1000000028 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨1, 4557, 20555, 13, by norm_num⟩
private theorem exists_1000000029 (hp1 : 1000000029%4 = 0) (hp2 : 1000000029%16 ≠ 0) : ∃ x y r k : ℕ, 1000000029 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000030 (hp1 : 1000000030%4 = 0) (hp2 : 1000000030%16 ≠ 0) : ∃ x y r k : ℕ, 1000000030 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000031 (hp1 : 1000000031%4 = 0) (hp2 : 1000000031%16 ≠ 0) : ∃ x y r k : ℕ, 1000000031 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000032 (hp1 : 1000000032%4 = 0) (hp2 : 1000000032%16 ≠ 0) : ∃ x y r k : ℕ, 1000000032 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd (by decide) hp2
private theorem exists_1000000033 (hp1 : 1000000033%4 = 0) (hp2 : 1000000033%16 ≠ 0) : ∃ x y r k : ℕ, 1000000033 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000034 (hp1 : 1000000034%4 = 0) (hp2 : 1000000034%16 ≠ 0) : ∃ x y r k : ℕ, 1000000034 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000035 (hp1 : 1000000035%4 = 0) (hp2 : 1000000035%16 ≠ 0) : ∃ x y r k : ℕ, 1000000035 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000036 (hp1 : 1000000036%4 = 0) (hp2 : 1000000036%16 ≠ 0) : ∃ x y r k : ℕ, 1000000036 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 2064, 22313, 0, by norm_num⟩
private theorem exists_1000000037 (hp1 : 1000000037%4 = 0) (hp2 : 1000000037%16 ≠ 0) : ∃ x y r k : ℕ, 1000000037 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000038 (hp1 : 1000000038%4 = 0) (hp2 : 1000000038%16 ≠ 0) : ∃ x y r k : ℕ, 1000000038 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000039 (hp1 : 1000000039%4 = 0) (hp2 : 1000000039%16 ≠ 0) : ∃ x y r k : ℕ, 1000000039 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000040 (hp1 : 1000000040%4 = 0) (hp2 : 1000000040%16 ≠ 0) : ∃ x y r k : ℕ, 1000000040 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 16870, 18913, 0, by norm_num⟩
private theorem exists_1000000041 (hp1 : 1000000041%4 = 0) (hp2 : 1000000041%16 ≠ 0) : ∃ x y r k : ℕ, 1000000041 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000042 (hp1 : 1000000042%4 = 0) (hp2 : 1000000042%16 ≠ 0) : ∃ x y r k : ℕ, 1000000042 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000043 (hp1 : 1000000043%4 = 0) (hp2 : 1000000043%16 ≠ 0) : ∃ x y r k : ℕ, 1000000043 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000044 (hp1 : 1000000044%4 = 0) (hp2 : 1000000044%16 ≠ 0) : ∃ x y r k : ℕ, 1000000044 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 1082, 15198, 14, by norm_num⟩
private theorem exists_1000000045 (hp1 : 1000000045%4 = 0) (hp2 : 1000000045%16 ≠ 0) : ∃ x y r k : ℕ, 1000000045 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000046 (hp1 : 1000000046%4 = 0) (hp2 : 1000000046%16 ≠ 0) : ∃ x y r k : ℕ, 1000000046 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000047 (hp1 : 1000000047%4 = 0) (hp2 : 1000000047%16 ≠ 0) : ∃ x y r k : ℕ, 1000000047 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000048 (hp1 : 1000000048%4 = 0) (hp2 : 1000000048%16 ≠ 0) : ∃ x y r k : ℕ, 1000000048 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd (by decide) hp2
private theorem exists_1000000049 (hp1 : 1000000049%4 = 0) (hp2 : 1000000049%16 ≠ 0) : ∃ x y r k : ℕ, 1000000049 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000050 (hp1 : 1000000050%4 = 0) (hp2 : 1000000050%16 ≠ 0) : ∃ x y r k : ℕ, 1000000050 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000051 (hp1 : 1000000051%4 = 0) (hp2 : 1000000051%16 ≠ 0) : ∃ x y r k : ℕ, 1000000051 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000052 (hp1 : 1000000052%4 = 0) (hp2 : 1000000052%16 ≠ 0) : ∃ x y r k : ℕ, 1000000052 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 9526, 21322, 1, by norm_num⟩
private theorem exists_1000000053 (hp1 : 1000000053%4 = 0) (hp2 : 1000000053%16 ≠ 0) : ∃ x y r k : ℕ, 1000000053 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000054 (hp1 : 1000000054%4 = 0) (hp2 : 1000000054%16 ≠ 0) : ∃ x y r k : ℕ, 1000000054 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000055 (hp1 : 1000000055%4 = 0) (hp2 : 1000000055%16 ≠ 0) : ∃ x y r k : ℕ, 1000000055 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000056 (hp1 : 1000000056%4 = 0) (hp2 : 1000000056%16 ≠ 0) : ∃ x y r k : ℕ, 1000000056 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 1106, 22347, 0, by norm_num⟩
private theorem exists_1000000057 (hp1 : 1000000057%4 = 0) (hp2 : 1000000057%16 ≠ 0) : ∃ x y r k : ℕ, 1000000057 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000058 (hp1 : 1000000058%4 = 0) (hp2 : 1000000058%16 ≠ 0) : ∃ x y r k : ℕ, 1000000058 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000059 (hp1 : 1000000059%4 = 0) (hp2 : 1000000059%16 ≠ 0) : ∃ x y r k : ℕ, 1000000059 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000060 (hp1 : 1000000060%4 = 0) (hp2 : 1000000060%16 ≠ 0) : ∃ x y r k : ℕ, 1000000060 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨1, 7357, 21723, 10, by norm_num⟩
private theorem exists_1000000061 (hp1 : 1000000061%4 = 0) (hp2 : 1000000061%16 ≠ 0) : ∃ x y r k : ℕ, 1000000061 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000062 (hp1 : 1000000062%4 = 0) (hp2 : 1000000062%16 ≠ 0) : ∃ x y r k : ℕ, 1000000062 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000063 (hp1 : 1000000063%4 = 0) (hp2 : 1000000063%16 ≠ 0) : ∃ x y r k : ℕ, 1000000063 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000064 (hp1 : 1000000064%4 = 0) (hp2 : 1000000064%16 ≠ 0) : ∃ x y r k : ℕ, 1000000064 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd (by decide) hp2
private theorem exists_1000000065 (hp1 : 1000000065%4 = 0) (hp2 : 1000000065%16 ≠ 0) : ∃ x y r k : ℕ, 1000000065 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000066 (hp1 : 1000000066%4 = 0) (hp2 : 1000000066%16 ≠ 0) : ∃ x y r k : ℕ, 1000000066 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000067 (hp1 : 1000000067%4 = 0) (hp2 : 1000000067%16 ≠ 0) : ∃ x y r k : ℕ, 1000000067 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000068 (hp1 : 1000000068%4 = 0) (hp2 : 1000000068%16 ≠ 0) : ∃ x y r k : ℕ, 1000000068 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 31622, 156, 4, by norm_num⟩
private theorem exists_1000000069 (hp1 : 1000000069%4 = 0) (hp2 : 1000000069%16 ≠ 0) : ∃ x y r k : ℕ, 1000000069 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000070 (hp1 : 1000000070%4 = 0) (hp2 : 1000000070%16 ≠ 0) : ∃ x y r k : ℕ, 1000000070 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000071 (hp1 : 1000000071%4 = 0) (hp2 : 1000000071%16 ≠ 0) : ∃ x y r k : ℕ, 1000000071 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000072 (hp1 : 1000000072%4 = 0) (hp2 : 1000000072%16 ≠ 0) : ∃ x y r k : ℕ, 1000000072 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 18336, 18218, 3, by norm_num⟩
private theorem exists_1000000073 (hp1 : 1000000073%4 = 0) (hp2 : 1000000073%16 ≠ 0) : ∃ x y r k : ℕ, 1000000073 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000074 (hp1 : 1000000074%4 = 0) (hp2 : 1000000074%16 ≠ 0) : ∃ x y r k : ℕ, 1000000074 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000075 (hp1 : 1000000075%4 = 0) (hp2 : 1000000075%16 ≠ 0) : ∃ x y r k : ℕ, 1000000075 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000076 (hp1 : 1000000076%4 = 0) (hp2 : 1000000076%16 ≠ 0) : ∃ x y r k : ℕ, 1000000076 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 1166, 22322, 10, by norm_num⟩
private theorem exists_1000000077 (hp1 : 1000000077%4 = 0) (hp2 : 1000000077%16 ≠ 0) : ∃ x y r k : ℕ, 1000000077 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000078 (hp1 : 1000000078%4 = 0) (hp2 : 1000000078%16 ≠ 0) : ∃ x y r k : ℕ, 1000000078 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000079 (hp1 : 1000000079%4 = 0) (hp2 : 1000000079%16 ≠ 0) : ∃ x y r k : ℕ, 1000000079 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000080 (hp1 : 1000000080%4 = 0) (hp2 : 1000000080%16 ≠ 0) : ∃ x y r k : ℕ, 1000000080 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd (by decide) hp2
private theorem exists_1000000081 (hp1 : 1000000081%4 = 0) (hp2 : 1000000081%16 ≠ 0) : ∃ x y r k : ℕ, 1000000081 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000082 (hp1 : 1000000082%4 = 0) (hp2 : 1000000082%16 ≠ 0) : ∃ x y r k : ℕ, 1000000082 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000083 (hp1 : 1000000083%4 = 0) (hp2 : 1000000083%16 ≠ 0) : ∃ x y r k : ℕ, 1000000083 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000084 (hp1 : 1000000084%4 = 0) (hp2 : 1000000084%16 ≠ 0) : ∃ x y r k : ℕ, 1000000084 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 16020, 19279, 0, by norm_num⟩
private theorem exists_1000000085 (hp1 : 1000000085%4 = 0) (hp2 : 1000000085%16 ≠ 0) : ∃ x y r k : ℕ, 1000000085 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000086 (hp1 : 1000000086%4 = 0) (hp2 : 1000000086%16 ≠ 0) : ∃ x y r k : ℕ, 1000000086 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000087 (hp1 : 1000000087%4 = 0) (hp2 : 1000000087%16 ≠ 0) : ∃ x y r k : ℕ, 1000000087 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000088 (hp1 : 1000000088%4 = 0) (hp2 : 1000000088%16 ≠ 0) : ∃ x y r k : ℕ, 1000000088 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 1022, 22349, 0, by norm_num⟩
private theorem exists_1000000089 (hp1 : 1000000089%4 = 0) (hp2 : 1000000089%16 ≠ 0) : ∃ x y r k : ℕ, 1000000089 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000090 (hp1 : 1000000090%4 = 0) (hp2 : 1000000090%16 ≠ 0) : ∃ x y r k : ℕ, 1000000090 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000091 (hp1 : 1000000091%4 = 0) (hp2 : 1000000091%16 ≠ 0) : ∃ x y r k : ℕ, 1000000091 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000092 (hp1 : 1000000092%4 = 0) (hp2 : 1000000092%16 ≠ 0) : ∃ x y r k : ℕ, 1000000092 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨1, 707, 22355, 6, by norm_num⟩
private theorem exists_1000000093 (hp1 : 1000000093%4 = 0) (hp2 : 1000000093%16 ≠ 0) : ∃ x y r k : ℕ, 1000000093 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000094 (hp1 : 1000000094%4 = 0) (hp2 : 1000000094%16 ≠ 0) : ∃ x y r k : ℕ, 1000000094 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000095 (hp1 : 1000000095%4 = 0) (hp2 : 1000000095%16 ≠ 0) : ∃ x y r k : ℕ, 1000000095 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000096 (hp1 : 1000000096%4 = 0) (hp2 : 1000000096%16 ≠ 0) : ∃ x y r k : ℕ, 1000000096 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd (by decide) hp2
private theorem exists_1000000097 (hp1 : 1000000097%4 = 0) (hp2 : 1000000097%16 ≠ 0) : ∃ x y r k : ℕ, 1000000097 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000098 (hp1 : 1000000098%4 = 0) (hp2 : 1000000098%16 ≠ 0) : ∃ x y r k : ℕ, 1000000098 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000099 (hp1 : 1000000099%4 = 0) (hp2 : 1000000099%16 ≠ 0) : ∃ x y r k : ℕ, 1000000099 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000100 (hp1 : 1000000100%4 = 0) (hp2 : 1000000100%16 ≠ 0) : ∃ x y r k : ℕ, 1000000100 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 490, 22264, 11, by norm_num⟩
private theorem exists_1000000101 (hp1 : 1000000101%4 = 0) (hp2 : 1000000101%16 ≠ 0) : ∃ x y r k : ℕ, 1000000101 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000102 (hp1 : 1000000102%4 = 0) (hp2 : 1000000102%16 ≠ 0) : ∃ x y r k : ℕ, 1000000102 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000103 (hp1 : 1000000103%4 = 0) (hp2 : 1000000103%16 ≠ 0) : ∃ x y r k : ℕ, 1000000103 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000104 (hp1 : 1000000104%4 = 0) (hp2 : 1000000104%16 ≠ 0) : ∃ x y r k : ℕ, 1000000104 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 18178, 18297, 0, by norm_num⟩
private theorem exists_1000000105 (hp1 : 1000000105%4 = 0) (hp2 : 1000000105%16 ≠ 0) : ∃ x y r k : ℕ, 1000000105 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000106 (hp1 : 1000000106%4 = 0) (hp2 : 1000000106%16 ≠ 0) : ∃ x y r k : ℕ, 1000000106 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000107 (hp1 : 1000000107%4 = 0) (hp2 : 1000000107%16 ≠ 0) : ∃ x y r k : ℕ, 1000000107 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000108 (hp1 : 1000000108%4 = 0) (hp2 : 1000000108%16 ≠ 0) : ∃ x y r k : ℕ, 1000000108 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 16518, 19066, 8, by norm_num⟩
private theorem exists_1000000109 (hp1 : 1000000109%4 = 0) (hp2 : 1000000109%16 ≠ 0) : ∃ x y r k : ℕ, 1000000109 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000110 (hp1 : 1000000110%4 = 0) (hp2 : 1000000110%16 ≠ 0) : ∃ x y r k : ℕ, 1000000110 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000111 (hp1 : 1000000111%4 = 0) (hp2 : 1000000111%16 ≠ 0) : ∃ x y r k : ℕ, 1000000111 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000112 (hp1 : 1000000112%4 = 0) (hp2 : 1000000112%16 ≠ 0) : ∃ x y r k : ℕ, 1000000112 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd (by decide) hp2
private theorem exists_1000000113 (hp1 : 1000000113%4 = 0) (hp2 : 1000000113%16 ≠ 0) : ∃ x y r k : ℕ, 1000000113 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000114 (hp1 : 1000000114%4 = 0) (hp2 : 1000000114%16 ≠ 0) : ∃ x y r k : ℕ, 1000000114 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000115 (hp1 : 1000000115%4 = 0) (hp2 : 1000000115%16 ≠ 0) : ∃ x y r k : ℕ, 1000000115 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000116 (hp1 : 1000000116%4 = 0) (hp2 : 1000000116%16 ≠ 0) : ∃ x y r k : ℕ, 1000000116 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 21056, 16683, 0, by norm_num⟩
private theorem exists_1000000117 (hp1 : 1000000117%4 = 0) (hp2 : 1000000117%16 ≠ 0) : ∃ x y r k : ℕ, 1000000117 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000118 (hp1 : 1000000118%4 = 0) (hp2 : 1000000118%16 ≠ 0) : ∃ x y r k : ℕ, 1000000118 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000119 (hp1 : 1000000119%4 = 0) (hp2 : 1000000119%16 ≠ 0) : ∃ x y r k : ℕ, 1000000119 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000120 (hp1 : 1000000120%4 = 0) (hp2 : 1000000120%16 ≠ 0) : ∃ x y r k : ℕ, 1000000120 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 7596, 21706, 2, by norm_num⟩
private theorem exists_1000000121 (hp1 : 1000000121%4 = 0) (hp2 : 1000000121%16 ≠ 0) : ∃ x y r k : ℕ, 1000000121 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000122 (hp1 : 1000000122%4 = 0) (hp2 : 1000000122%16 ≠ 0) : ∃ x y r k : ℕ, 1000000122 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000123 (hp1 : 1000000123%4 = 0) (hp2 : 1000000123%16 ≠ 0) : ∃ x y r k : ℕ, 1000000123 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000124 (hp1 : 1000000124%4 = 0) (hp2 : 1000000124%16 ≠ 0) : ∃ x y r k : ℕ, 1000000124 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨1, 13413, 19831, 12, by norm_num⟩
private theorem exists_1000000125 (hp1 : 1000000125%4 = 0) (hp2 : 1000000125%16 ≠ 0) : ∃ x y r k : ℕ, 1000000125 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000126 (hp1 : 1000000126%4 = 0) (hp2 : 1000000126%16 ≠ 0) : ∃ x y r k : ℕ, 1000000126 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000127 (hp1 : 1000000127%4 = 0) (hp2 : 1000000127%16 ≠ 0) : ∃ x y r k : ℕ, 1000000127 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000128 (hp1 : 1000000128%4 = 0) (hp2 : 1000000128%16 ≠ 0) : ∃ x y r k : ℕ, 1000000128 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd (by decide) hp2
private theorem exists_1000000129 (hp1 : 1000000129%4 = 0) (hp2 : 1000000129%16 ≠ 0) : ∃ x y r k : ℕ, 1000000129 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000130 (hp1 : 1000000130%4 = 0) (hp2 : 1000000130%16 ≠ 0) : ∃ x y r k : ℕ, 1000000130 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000131 (hp1 : 1000000131%4 = 0) (hp2 : 1000000131%16 ≠ 0) : ∃ x y r k : ℕ, 1000000131 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000132 (hp1 : 1000000132%4 = 0) (hp2 : 1000000132%16 ≠ 0) : ∃ x y r k : ℕ, 1000000132 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 3114, 22252, 3, by norm_num⟩
private theorem exists_1000000133 (hp1 : 1000000133%4 = 0) (hp2 : 1000000133%16 ≠ 0) : ∃ x y r k : ℕ, 1000000133 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000134 (hp1 : 1000000134%4 = 0) (hp2 : 1000000134%16 ≠ 0) : ∃ x y r k : ℕ, 1000000134 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000135 (hp1 : 1000000135%4 = 0) (hp2 : 1000000135%16 ≠ 0) : ∃ x y r k : ℕ, 1000000135 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000136 (hp1 : 1000000136%4 = 0) (hp2 : 1000000136%16 ≠ 0) : ∃ x y r k : ℕ, 1000000136 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 56, 20806, 13, by norm_num⟩
private theorem exists_1000000137 (hp1 : 1000000137%4 = 0) (hp2 : 1000000137%16 ≠ 0) : ∃ x y r k : ℕ, 1000000137 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000138 (hp1 : 1000000138%4 = 0) (hp2 : 1000000138%16 ≠ 0) : ∃ x y r k : ℕ, 1000000138 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000139 (hp1 : 1000000139%4 = 0) (hp2 : 1000000139%16 ≠ 0) : ∃ x y r k : ℕ, 1000000139 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000140 (hp1 : 1000000140%4 = 0) (hp2 : 1000000140%16 ≠ 0) : ∃ x y r k : ℕ, 1000000140 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 7550, 21714, 5, by norm_num⟩
private theorem exists_1000000141 (hp1 : 1000000141%4 = 0) (hp2 : 1000000141%16 ≠ 0) : ∃ x y r k : ℕ, 1000000141 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000142 (hp1 : 1000000142%4 = 0) (hp2 : 1000000142%16 ≠ 0) : ∃ x y r k : ℕ, 1000000142 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000143 (hp1 : 1000000143%4 = 0) (hp2 : 1000000143%16 ≠ 0) : ∃ x y r k : ℕ, 1000000143 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000144 (hp1 : 1000000144%4 = 0) (hp2 : 1000000144%16 ≠ 0) : ∃ x y r k : ℕ, 1000000144 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd (by decide) hp2
private theorem exists_1000000145 (hp1 : 1000000145%4 = 0) (hp2 : 1000000145%16 ≠ 0) : ∃ x y r k : ℕ, 1000000145 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000146 (hp1 : 1000000146%4 = 0) (hp2 : 1000000146%16 ≠ 0) : ∃ x y r k : ℕ, 1000000146 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000147 (hp1 : 1000000147%4 = 0) (hp2 : 1000000147%16 ≠ 0) : ∃ x y r k : ℕ, 1000000147 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000148 (hp1 : 1000000148%4 = 0) (hp2 : 1000000148%16 ≠ 0) : ∃ x y r k : ℕ, 1000000148 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact ⟨0, 13336, 20275, 0, by norm_num⟩
private theorem exists_1000000149 (hp1 : 1000000149%4 = 0) (hp2 : 1000000149%16 ≠ 0) : ∃ x y r k : ℕ, 1000000149 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_1000000150 (hp1 : 1000000150%4 = 0) (hp2 : 1000000150%16 ≠ 0) : ∃ x y r k : ℕ, 1000000150 = x^4 + y^2 + 2*r^2 + 2*4^k :=
  by exact absurd hp1 (by decide)
private theorem exists_block_1000000001_1000000020 (n : ℕ) (hlo : 1000000001 ≤ n) (hhi : n ≤ 1000000020) (hp1 : n%4 = 0) (hp2 : n%16 ≠ 0) :
    ∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k := by
  interval_cases n
  · exact exists_1000000001 hp1 hp2
  · exact exists_1000000002 hp1 hp2
  · exact exists_1000000003 hp1 hp2
  · exact exists_1000000004 hp1 hp2
  · exact exists_1000000005 hp1 hp2
  · exact exists_1000000006 hp1 hp2
  · exact exists_1000000007 hp1 hp2
  · exact exists_1000000008 hp1 hp2
  · exact exists_1000000009 hp1 hp2
  · exact exists_1000000010 hp1 hp2
  · exact exists_1000000011 hp1 hp2
  · exact exists_1000000012 hp1 hp2
  · exact exists_1000000013 hp1 hp2
  · exact exists_1000000014 hp1 hp2
  · exact exists_1000000015 hp1 hp2
  · exact exists_1000000016 hp1 hp2
  · exact exists_1000000017 hp1 hp2
  · exact exists_1000000018 hp1 hp2
  · exact exists_1000000019 hp1 hp2
  · exact exists_1000000020 hp1 hp2
private theorem exists_block_1000000021_1000000040 (n : ℕ) (hlo : 1000000021 ≤ n) (hhi : n ≤ 1000000040) (hp1 : n%4 = 0) (hp2 : n%16 ≠ 0) :
    ∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k := by
  interval_cases n
  · exact exists_1000000021 hp1 hp2
  · exact exists_1000000022 hp1 hp2
  · exact exists_1000000023 hp1 hp2
  · exact exists_1000000024 hp1 hp2
  · exact exists_1000000025 hp1 hp2
  · exact exists_1000000026 hp1 hp2
  · exact exists_1000000027 hp1 hp2
  · exact exists_1000000028 hp1 hp2
  · exact exists_1000000029 hp1 hp2
  · exact exists_1000000030 hp1 hp2
  · exact exists_1000000031 hp1 hp2
  · exact exists_1000000032 hp1 hp2
  · exact exists_1000000033 hp1 hp2
  · exact exists_1000000034 hp1 hp2
  · exact exists_1000000035 hp1 hp2
  · exact exists_1000000036 hp1 hp2
  · exact exists_1000000037 hp1 hp2
  · exact exists_1000000038 hp1 hp2
  · exact exists_1000000039 hp1 hp2
  · exact exists_1000000040 hp1 hp2
private theorem exists_block_1000000041_1000000060 (n : ℕ) (hlo : 1000000041 ≤ n) (hhi : n ≤ 1000000060) (hp1 : n%4 = 0) (hp2 : n%16 ≠ 0) :
    ∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k := by
  interval_cases n
  · exact exists_1000000041 hp1 hp2
  · exact exists_1000000042 hp1 hp2
  · exact exists_1000000043 hp1 hp2
  · exact exists_1000000044 hp1 hp2
  · exact exists_1000000045 hp1 hp2
  · exact exists_1000000046 hp1 hp2
  · exact exists_1000000047 hp1 hp2
  · exact exists_1000000048 hp1 hp2
  · exact exists_1000000049 hp1 hp2
  · exact exists_1000000050 hp1 hp2
  · exact exists_1000000051 hp1 hp2
  · exact exists_1000000052 hp1 hp2
  · exact exists_1000000053 hp1 hp2
  · exact exists_1000000054 hp1 hp2
  · exact exists_1000000055 hp1 hp2
  · exact exists_1000000056 hp1 hp2
  · exact exists_1000000057 hp1 hp2
  · exact exists_1000000058 hp1 hp2
  · exact exists_1000000059 hp1 hp2
  · exact exists_1000000060 hp1 hp2
private theorem exists_block_1000000061_1000000080 (n : ℕ) (hlo : 1000000061 ≤ n) (hhi : n ≤ 1000000080) (hp1 : n%4 = 0) (hp2 : n%16 ≠ 0) :
    ∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k := by
  interval_cases n
  · exact exists_1000000061 hp1 hp2
  · exact exists_1000000062 hp1 hp2
  · exact exists_1000000063 hp1 hp2
  · exact exists_1000000064 hp1 hp2
  · exact exists_1000000065 hp1 hp2
  · exact exists_1000000066 hp1 hp2
  · exact exists_1000000067 hp1 hp2
  · exact exists_1000000068 hp1 hp2
  · exact exists_1000000069 hp1 hp2
  · exact exists_1000000070 hp1 hp2
  · exact exists_1000000071 hp1 hp2
  · exact exists_1000000072 hp1 hp2
  · exact exists_1000000073 hp1 hp2
  · exact exists_1000000074 hp1 hp2
  · exact exists_1000000075 hp1 hp2
  · exact exists_1000000076 hp1 hp2
  · exact exists_1000000077 hp1 hp2
  · exact exists_1000000078 hp1 hp2
  · exact exists_1000000079 hp1 hp2
  · exact exists_1000000080 hp1 hp2
private theorem exists_block_1000000081_1000000100 (n : ℕ) (hlo : 1000000081 ≤ n) (hhi : n ≤ 1000000100) (hp1 : n%4 = 0) (hp2 : n%16 ≠ 0) :
    ∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k := by
  interval_cases n
  · exact exists_1000000081 hp1 hp2
  · exact exists_1000000082 hp1 hp2
  · exact exists_1000000083 hp1 hp2
  · exact exists_1000000084 hp1 hp2
  · exact exists_1000000085 hp1 hp2
  · exact exists_1000000086 hp1 hp2
  · exact exists_1000000087 hp1 hp2
  · exact exists_1000000088 hp1 hp2
  · exact exists_1000000089 hp1 hp2
  · exact exists_1000000090 hp1 hp2
  · exact exists_1000000091 hp1 hp2
  · exact exists_1000000092 hp1 hp2
  · exact exists_1000000093 hp1 hp2
  · exact exists_1000000094 hp1 hp2
  · exact exists_1000000095 hp1 hp2
  · exact exists_1000000096 hp1 hp2
  · exact exists_1000000097 hp1 hp2
  · exact exists_1000000098 hp1 hp2
  · exact exists_1000000099 hp1 hp2
  · exact exists_1000000100 hp1 hp2
private theorem exists_block_1000000101_1000000120 (n : ℕ) (hlo : 1000000101 ≤ n) (hhi : n ≤ 1000000120) (hp1 : n%4 = 0) (hp2 : n%16 ≠ 0) :
    ∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k := by
  interval_cases n
  · exact exists_1000000101 hp1 hp2
  · exact exists_1000000102 hp1 hp2
  · exact exists_1000000103 hp1 hp2
  · exact exists_1000000104 hp1 hp2
  · exact exists_1000000105 hp1 hp2
  · exact exists_1000000106 hp1 hp2
  · exact exists_1000000107 hp1 hp2
  · exact exists_1000000108 hp1 hp2
  · exact exists_1000000109 hp1 hp2
  · exact exists_1000000110 hp1 hp2
  · exact exists_1000000111 hp1 hp2
  · exact exists_1000000112 hp1 hp2
  · exact exists_1000000113 hp1 hp2
  · exact exists_1000000114 hp1 hp2
  · exact exists_1000000115 hp1 hp2
  · exact exists_1000000116 hp1 hp2
  · exact exists_1000000117 hp1 hp2
  · exact exists_1000000118 hp1 hp2
  · exact exists_1000000119 hp1 hp2
  · exact exists_1000000120 hp1 hp2
private theorem exists_block_1000000121_1000000140 (n : ℕ) (hlo : 1000000121 ≤ n) (hhi : n ≤ 1000000140) (hp1 : n%4 = 0) (hp2 : n%16 ≠ 0) :
    ∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k := by
  interval_cases n
  · exact exists_1000000121 hp1 hp2
  · exact exists_1000000122 hp1 hp2
  · exact exists_1000000123 hp1 hp2
  · exact exists_1000000124 hp1 hp2
  · exact exists_1000000125 hp1 hp2
  · exact exists_1000000126 hp1 hp2
  · exact exists_1000000127 hp1 hp2
  · exact exists_1000000128 hp1 hp2
  · exact exists_1000000129 hp1 hp2
  · exact exists_1000000130 hp1 hp2
  · exact exists_1000000131 hp1 hp2
  · exact exists_1000000132 hp1 hp2
  · exact exists_1000000133 hp1 hp2
  · exact exists_1000000134 hp1 hp2
  · exact exists_1000000135 hp1 hp2
  · exact exists_1000000136 hp1 hp2
  · exact exists_1000000137 hp1 hp2
  · exact exists_1000000138 hp1 hp2
  · exact exists_1000000139 hp1 hp2
  · exact exists_1000000140 hp1 hp2
private theorem exists_block_1000000141_1000000150 (n : ℕ) (hlo : 1000000141 ≤ n) (hhi : n ≤ 1000000150) (hp1 : n%4 = 0) (hp2 : n%16 ≠ 0) :
    ∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k := by
  interval_cases n
  · exact exists_1000000141 hp1 hp2
  · exact exists_1000000142 hp1 hp2
  · exact exists_1000000143 hp1 hp2
  · exact exists_1000000144 hp1 hp2
  · exact exists_1000000145 hp1 hp2
  · exact exists_1000000146 hp1 hp2
  · exact exists_1000000147 hp1 hp2
  · exact exists_1000000148 hp1 hp2
  · exact exists_1000000149 hp1 hp2
  · exact exists_1000000150 hp1 hp2

private theorem exists_of_range (n : ℕ) (hn : 1000000000 < n) (hN : n ≤ 1000000150) (hp1 : n%4 = 0) (hp2 : n%16 ≠ 0) :
    ∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k := by
  rcases Nat.lt_or_ge n 1000000021 with h1000000021 | h1000000021
  · exact exists_block_1000000001_1000000020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1000000021) hp1 hp2
  rcases Nat.lt_or_ge n 1000000041 with h1000000041 | h1000000041
  · exact exists_block_1000000021_1000000040 n h1000000021 (Nat.lt_succ_iff.mp h1000000041) hp1 hp2
  rcases Nat.lt_or_ge n 1000000061 with h1000000061 | h1000000061
  · exact exists_block_1000000041_1000000060 n h1000000041 (Nat.lt_succ_iff.mp h1000000061) hp1 hp2
  rcases Nat.lt_or_ge n 1000000081 with h1000000081 | h1000000081
  · exact exists_block_1000000061_1000000080 n h1000000061 (Nat.lt_succ_iff.mp h1000000081) hp1 hp2
  rcases Nat.lt_or_ge n 1000000101 with h1000000101 | h1000000101
  · exact exists_block_1000000081_1000000100 n h1000000081 (Nat.lt_succ_iff.mp h1000000101) hp1 hp2
  rcases Nat.lt_or_ge n 1000000121 with h1000000121 | h1000000121
  · exact exists_block_1000000101_1000000120 n h1000000101 (Nat.lt_succ_iff.mp h1000000121) hp1 hp2
  rcases Nat.lt_or_ge n 1000000141 with h1000000141 | h1000000141
  · exact exists_block_1000000121_1000000140 n h1000000121 (Nat.lt_succ_iff.mp h1000000141) hp1 hp2
  exact exists_block_1000000141_1000000150 n h1000000141 hN hp1 hp2

def H1 : Prop :=
  ∀ n : ℕ, 1000000000 < n → n ≤ 1000000150 → n%4 = 0 → n%16 ≠ 0 → ∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k

def H2 : Prop :=
  ∀ n : ℕ, 1000000150 < n → n%4 = 0 → n%16 ≠ 0 → ∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k

theorem H1_holds : H1 := by
  intro n hn hN hp1 hp2
  exact exists_of_range n hn hN hp1 hp2

theorem main : H1 → H2 → OMA.R_oeis_a349661_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hp1 hp2
  rcases Nat.lt_or_ge 1000000150 n with h | h
  · exact h2 n h hp1 hp2
  · exact h1 n hn h hp1 hp2

end OMA.R_oeis_a349661_R1_H2_R1_H2_R1_H2_R1
