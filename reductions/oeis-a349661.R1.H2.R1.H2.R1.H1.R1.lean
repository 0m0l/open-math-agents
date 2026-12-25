import OMAReductions.R_oeis_a349661_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 1000000000 < n ≤ 1000000150 and n % 4 ≠ 0 satisfies the claim H1 of oeis-a349661.R1.H2.R1.H2.R1, by explicit witnesses.
  The leftover is every such n > 1000000150.
-/

namespace OMA.R_oeis_a349661_R1_H2_R1_H2_R1_H1_R1

private theorem exists_1000000001 (hp : 1000000001%4 ≠ 0) : (∃ x y r : ℕ, 1000000001 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000001 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 881, 22352, 2, by norm_num⟩
private theorem exists_1000000002 (hp : 1000000002%4 ≠ 0) : (∃ x y r : ℕ, 1000000002 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000002 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 836, 22347, 9, by norm_num⟩
private theorem exists_1000000003 (hp : 1000000003%4 ≠ 0) : (∃ x y r : ℕ, 1000000003 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000003 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 10383, 21121, 2, by norm_num⟩
private theorem exists_1000000004 (hp : 1000000004%4 ≠ 0) : (∃ x y r : ℕ, 1000000004 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000004 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000005 (hp : 1000000005%4 ≠ 0) : (∃ x y r : ℕ, 1000000005 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000005 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨1, 3926, 20620, 13, by norm_num⟩
private theorem exists_1000000006 (hp : 1000000006%4 ≠ 0) : (∃ x y r : ℕ, 1000000006 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000006 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 1254, 22343, 6, by norm_num⟩
private theorem exists_1000000007 (hp : 1000000007%4 ≠ 0) : (∃ x y r : ℕ, 1000000007 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000007 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨1, 1254, 22343, 6, by norm_num⟩
private theorem exists_1000000008 (hp : 1000000008%4 ≠ 0) : (∃ x y r : ℕ, 1000000008 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000008 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000009 (hp : 1000000009%4 ≠ 0) : (∃ x y r : ℕ, 1000000009 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000009 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 1857, 22322, 6, by norm_num⟩
private theorem exists_1000000010 (hp : 1000000010%4 ≠ 0) : (∃ x y r : ℕ, 1000000010 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000010 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨0, 1615, 22331, by norm_num⟩
private theorem exists_1000000011 (hp : 1000000011%4 ≠ 0) : (∃ x y r : ℕ, 1000000011 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000011 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 1835, 22323, 3, by norm_num⟩
private theorem exists_1000000012 (hp : 1000000012%4 ≠ 0) : (∃ x y r : ℕ, 1000000012 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000012 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000013 (hp : 1000000013%4 ≠ 0) : (∃ x y r : ℕ, 1000000013 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000013 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨0, 15150, 19627, by norm_num⟩
private theorem exists_1000000014 (hp : 1000000014%4 ≠ 0) : (∃ x y r : ℕ, 1000000014 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000014 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 31334, 3015, 1, by norm_num⟩
private theorem exists_1000000015 (hp : 1000000015%4 ≠ 0) : (∃ x y r : ℕ, 1000000015 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000015 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨1, 31334, 3015, 1, by norm_num⟩
private theorem exists_1000000016 (hp : 1000000016%4 ≠ 0) : (∃ x y r : ℕ, 1000000016 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000016 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000017 (hp : 1000000017%4 ≠ 0) : (∃ x y r : ℕ, 1000000017 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000017 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 5399, 22032, 7, by norm_num⟩
private theorem exists_1000000018 (hp : 1000000018%4 ≠ 0) : (∃ x y r : ℕ, 1000000018 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000018 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 1392, 22339, 4, by norm_num⟩
private theorem exists_1000000019 (hp : 1000000019%4 ≠ 0) : (∃ x y r : ℕ, 1000000019 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000019 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 4185, 22164, 0, by norm_num⟩
private theorem exists_1000000020 (hp : 1000000020%4 ≠ 0) : (∃ x y r : ℕ, 1000000020 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000020 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000021 (hp : 1000000021%4 ≠ 0) : (∃ x y r : ℕ, 1000000021 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000021 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 18729, 18017, 0, by norm_num⟩
private theorem exists_1000000022 (hp : 1000000022%4 ≠ 0) : (∃ x y r : ℕ, 1000000022 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000022 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨0, 3671, 22209, by norm_num⟩
private theorem exists_1000000023 (hp : 1000000023%4 ≠ 0) : (∃ x y r : ℕ, 1000000023 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000023 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨1, 3671, 22209, by norm_num⟩
private theorem exists_1000000024 (hp : 1000000024%4 ≠ 0) : (∃ x y r : ℕ, 1000000024 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000024 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000025 (hp : 1000000025%4 ≠ 0) : (∃ x y r : ℕ, 1000000025 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000025 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 55, 20806, 13, by norm_num⟩
private theorem exists_1000000026 (hp : 1000000026%4 ≠ 0) : (∃ x y r : ℕ, 1000000026 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000026 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 9436, 21342, 0, by norm_num⟩
private theorem exists_1000000027 (hp : 1000000027%4 ≠ 0) : (∃ x y r : ℕ, 1000000027 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000027 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 4557, 20555, 13, by norm_num⟩
private theorem exists_1000000028 (hp : 1000000028%4 ≠ 0) : (∃ x y r : ℕ, 1000000028 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000028 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000029 (hp : 1000000029%4 ≠ 0) : (∃ x y r : ℕ, 1000000029 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000029 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨0, 23404, 15037, by norm_num⟩
private theorem exists_1000000030 (hp : 1000000030%4 ≠ 0) : (∃ x y r : ℕ, 1000000030 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000030 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨0, 6723, 21849, by norm_num⟩
private theorem exists_1000000031 (hp : 1000000031%4 ≠ 0) : (∃ x y r : ℕ, 1000000031 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000031 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨1, 6723, 21849, by norm_num⟩
private theorem exists_1000000032 (hp : 1000000032%4 ≠ 0) : (∃ x y r : ℕ, 1000000032 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000032 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000033 (hp : 1000000033%4 ≠ 0) : (∃ x y r : ℕ, 1000000033 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000033 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 24933, 13754, 4, by norm_num⟩
private theorem exists_1000000034 (hp : 1000000034%4 ≠ 0) : (∃ x y r : ℕ, 1000000034 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000034 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 1184, 22345, 3, by norm_num⟩
private theorem exists_1000000035 (hp : 1000000035%4 ≠ 0) : (∃ x y r : ℕ, 1000000035 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000035 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 385, 22359, 5, by norm_num⟩
private theorem exists_1000000036 (hp : 1000000036%4 ≠ 0) : (∃ x y r : ℕ, 1000000036 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000036 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000037 (hp : 1000000037%4 ≠ 0) : (∃ x y r : ℕ, 1000000037 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000037 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨0, 7868, 21657, by norm_num⟩
private theorem exists_1000000038 (hp : 1000000038%4 ≠ 0) : (∃ x y r : ℕ, 1000000038 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000038 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 29282, 8439, 8, by norm_num⟩
private theorem exists_1000000039 (hp : 1000000039%4 ≠ 0) : (∃ x y r : ℕ, 1000000039 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000039 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨1, 29282, 8439, 8, by norm_num⟩
private theorem exists_1000000040 (hp : 1000000040%4 ≠ 0) : (∃ x y r : ℕ, 1000000040 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000040 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000041 (hp : 1000000041%4 ≠ 0) : (∃ x y r : ℕ, 1000000041 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000041 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 977, 22350, 4, by norm_num⟩
private theorem exists_1000000042 (hp : 1000000042%4 ≠ 0) : (∃ x y r : ℕ, 1000000042 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000042 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 2064, 22313, 1, by norm_num⟩
private theorem exists_1000000043 (hp : 1000000043%4 ≠ 0) : (∃ x y r : ℕ, 1000000043 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000043 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 387, 22359, 4, by norm_num⟩
private theorem exists_1000000044 (hp : 1000000044%4 ≠ 0) : (∃ x y r : ℕ, 1000000044 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000044 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000045 (hp : 1000000045%4 ≠ 0) : (∃ x y r : ℕ, 1000000045 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000045 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨0, 9078, 21419, by norm_num⟩
private theorem exists_1000000046 (hp : 1000000046%4 ≠ 0) : (∃ x y r : ℕ, 1000000046 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000046 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 9526, 21322, 0, by norm_num⟩
private theorem exists_1000000047 (hp : 1000000047%4 ≠ 0) : (∃ x y r : ℕ, 1000000047 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000047 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨1, 9526, 21322, 0, by norm_num⟩
private theorem exists_1000000048 (hp : 1000000048%4 ≠ 0) : (∃ x y r : ℕ, 1000000048 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000048 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000049 (hp : 1000000049%4 ≠ 0) : (∃ x y r : ℕ, 1000000049 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000049 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 3079, 22160, 11, by norm_num⟩
private theorem exists_1000000050 (hp : 1000000050%4 ≠ 0) : (∃ x y r : ℕ, 1000000050 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000050 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨0, 127, 22360, by norm_num⟩
private theorem exists_1000000051 (hp : 1000000051%4 ≠ 0) : (∃ x y r : ℕ, 1000000051 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000051 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 5649, 20419, 13, by norm_num⟩
private theorem exists_1000000052 (hp : 1000000052%4 ≠ 0) : (∃ x y r : ℕ, 1000000052 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000052 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000053 (hp : 1000000053%4 ≠ 0) : (∃ x y r : ℕ, 1000000053 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000053 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨1, 9526, 21322, 1, by norm_num⟩
private theorem exists_1000000054 (hp : 1000000054%4 ≠ 0) : (∃ x y r : ℕ, 1000000054 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000054 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 3654, 22205, 9, by norm_num⟩
private theorem exists_1000000055 (hp : 1000000055%4 ≠ 0) : (∃ x y r : ℕ, 1000000055 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000055 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨1, 3654, 22205, 9, by norm_num⟩
private theorem exists_1000000056 (hp : 1000000056%4 ≠ 0) : (∃ x y r : ℕ, 1000000056 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000056 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000057 (hp : 1000000057%4 ≠ 0) : (∃ x y r : ℕ, 1000000057 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000057 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨0, 4584, 22124, by norm_num⟩
private theorem exists_1000000058 (hp : 1000000058%4 ≠ 0) : (∃ x y r : ℕ, 1000000058 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000058 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨1, 4584, 22124, by norm_num⟩
private theorem exists_1000000059 (hp : 1000000059%4 ≠ 0) : (∃ x y r : ℕ, 1000000059 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000059 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 7357, 21723, 10, by norm_num⟩
private theorem exists_1000000060 (hp : 1000000060%4 ≠ 0) : (∃ x y r : ℕ, 1000000060 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000060 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000061 (hp : 1000000061%4 ≠ 0) : (∃ x y r : ℕ, 1000000061 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000061 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨2, 9078, 21419, by norm_num⟩
private theorem exists_1000000062 (hp : 1000000062%4 ≠ 0) : (∃ x y r : ℕ, 1000000062 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000062 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 1106, 22347, 1, by norm_num⟩
private theorem exists_1000000063 (hp : 1000000063%4 ≠ 0) : (∃ x y r : ℕ, 1000000063 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000063 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨1, 1106, 22347, 1, by norm_num⟩
private theorem exists_1000000064 (hp : 1000000064%4 ≠ 0) : (∃ x y r : ℕ, 1000000064 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000064 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000065 (hp : 1000000065%4 ≠ 0) : (∃ x y r : ℕ, 1000000065 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000065 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 9937, 21228, 3, by norm_num⟩
private theorem exists_1000000066 (hp : 1000000066%4 ≠ 0) : (∃ x y r : ℕ, 1000000066 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000066 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 2064, 22313, 2, by norm_num⟩
private theorem exists_1000000067 (hp : 1000000067%4 ≠ 0) : (∃ x y r : ℕ, 1000000067 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000067 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 3903, 22095, 11, by norm_num⟩
private theorem exists_1000000068 (hp : 1000000068%4 ≠ 0) : (∃ x y r : ℕ, 1000000068 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000068 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000069 (hp : 1000000069%4 ≠ 0) : (∃ x y r : ℕ, 1000000069 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000069 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨0, 20412, 17078, by norm_num⟩
private theorem exists_1000000070 (hp : 1000000070%4 ≠ 0) : (∃ x y r : ℕ, 1000000070 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000070 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 926, 22351, 6, by norm_num⟩
private theorem exists_1000000071 (hp : 1000000071%4 ≠ 0) : (∃ x y r : ℕ, 1000000071 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000071 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨1, 926, 22351, 6, by norm_num⟩
private theorem exists_1000000072 (hp : 1000000072%4 ≠ 0) : (∃ x y r : ℕ, 1000000072 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000072 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000073 (hp : 1000000073%4 ≠ 0) : (∃ x y r : ℕ, 1000000073 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000073 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 1087, 22346, 8, by norm_num⟩
private theorem exists_1000000074 (hp : 1000000074%4 ≠ 0) : (∃ x y r : ℕ, 1000000074 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000074 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨0, 3973, 22183, by norm_num⟩
private theorem exists_1000000075 (hp : 1000000075%4 ≠ 0) : (∃ x y r : ℕ, 1000000075 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000075 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 17643, 18557, 3, by norm_num⟩
private theorem exists_1000000076 (hp : 1000000076%4 ≠ 0) : (∃ x y r : ℕ, 1000000076 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000076 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000077 (hp : 1000000077%4 ≠ 0) : (∃ x y r : ℕ, 1000000077 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000077 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨0, 12916, 20410, by norm_num⟩
private theorem exists_1000000078 (hp : 1000000078%4 ≠ 0) : (∃ x y r : ℕ, 1000000078 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000078 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 29826, 7430, 0, by norm_num⟩
private theorem exists_1000000079 (hp : 1000000079%4 ≠ 0) : (∃ x y r : ℕ, 1000000079 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000079 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨1, 29826, 7430, 0, by norm_num⟩
private theorem exists_1000000080 (hp : 1000000080%4 ≠ 0) : (∃ x y r : ℕ, 1000000080 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000080 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000081 (hp : 1000000081%4 ≠ 0) : (∃ x y r : ℕ, 1000000081 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000081 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 6009, 14612, 14, by norm_num⟩
private theorem exists_1000000082 (hp : 1000000082%4 ≠ 0) : (∃ x y r : ℕ, 1000000082 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000082 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 6124, 21937, 7, by norm_num⟩
private theorem exists_1000000083 (hp : 1000000083%4 ≠ 0) : (∃ x y r : ℕ, 1000000083 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000083 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 377, 22359, 6, by norm_num⟩
private theorem exists_1000000084 (hp : 1000000084%4 ≠ 0) : (∃ x y r : ℕ, 1000000084 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000084 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000085 (hp : 1000000085%4 ≠ 0) : (∃ x y r : ℕ, 1000000085 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000085 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 1735, 22327, 0, by norm_num⟩
private theorem exists_1000000086 (hp : 1000000086%4 ≠ 0) : (∃ x y r : ℕ, 1000000086 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000086 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 1106, 22347, 2, by norm_num⟩
private theorem exists_1000000087 (hp : 1000000087%4 ≠ 0) : (∃ x y r : ℕ, 1000000087 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000087 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨1, 1106, 22347, 2, by norm_num⟩
private theorem exists_1000000088 (hp : 1000000088%4 ≠ 0) : (∃ x y r : ℕ, 1000000088 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000088 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000089 (hp : 1000000089%4 ≠ 0) : (∃ x y r : ℕ, 1000000089 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000089 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 617, 21978, 12, by norm_num⟩
private theorem exists_1000000090 (hp : 1000000090%4 ≠ 0) : (∃ x y r : ℕ, 1000000090 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000090 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 7596, 21706, 0, by norm_num⟩
private theorem exists_1000000091 (hp : 1000000091%4 ≠ 0) : (∃ x y r : ℕ, 1000000091 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000091 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 707, 22355, 6, by norm_num⟩
private theorem exists_1000000092 (hp : 1000000092%4 ≠ 0) : (∃ x y r : ℕ, 1000000092 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000092 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000093 (hp : 1000000093%4 ≠ 0) : (∃ x y r : ℕ, 1000000093 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000093 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨2, 12916, 20410, by norm_num⟩
private theorem exists_1000000094 (hp : 1000000094%4 ≠ 0) : (∃ x y r : ℕ, 1000000094 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000094 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 1022, 22349, 1, by norm_num⟩
private theorem exists_1000000095 (hp : 1000000095%4 ≠ 0) : (∃ x y r : ℕ, 1000000095 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000095 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨1, 1022, 22349, 1, by norm_num⟩
private theorem exists_1000000096 (hp : 1000000096%4 ≠ 0) : (∃ x y r : ℕ, 1000000096 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000096 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000097 (hp : 1000000097%4 ≠ 0) : (∃ x y r : ℕ, 1000000097 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000097 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 881, 22352, 3, by norm_num⟩
private theorem exists_1000000098 (hp : 1000000098%4 ≠ 0) : (∃ x y r : ℕ, 1000000098 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000098 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 12316, 20595, 6, by norm_num⟩
private theorem exists_1000000099 (hp : 1000000099%4 ≠ 0) : (∃ x y r : ℕ, 1000000099 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000099 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 10383, 21121, 3, by norm_num⟩
private theorem exists_1000000100 (hp : 1000000100%4 ≠ 0) : (∃ x y r : ℕ, 1000000100 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000100 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000101 (hp : 1000000101%4 ≠ 0) : (∃ x y r : ℕ, 1000000101 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000101 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨0, 22090, 16000, by norm_num⟩
private theorem exists_1000000102 (hp : 1000000102%4 ≠ 0) : (∃ x y r : ℕ, 1000000102 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000102 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 1554, 20777, 13, by norm_num⟩
private theorem exists_1000000103 (hp : 1000000103%4 ≠ 0) : (∃ x y r : ℕ, 1000000103 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000103 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨1, 1554, 20777, 13, by norm_num⟩
private theorem exists_1000000104 (hp : 1000000104%4 ≠ 0) : (∃ x y r : ℕ, 1000000104 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000104 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000105 (hp : 1000000105%4 ≠ 0) : (∃ x y r : ℕ, 1000000105 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000105 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 4977, 22082, 3, by norm_num⟩
private theorem exists_1000000106 (hp : 1000000106%4 ≠ 0) : (∃ x y r : ℕ, 1000000106 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000106 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨0, 325, 22359, by norm_num⟩
private theorem exists_1000000107 (hp : 1000000107%4 ≠ 0) : (∃ x y r : ℕ, 1000000107 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000107 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 13163, 20325, 9, by norm_num⟩
private theorem exists_1000000108 (hp : 1000000108%4 ≠ 0) : (∃ x y r : ℕ, 1000000108 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000108 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000109 (hp : 1000000109%4 ≠ 0) : (∃ x y r : ℕ, 1000000109 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000109 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 1573, 22333, 0, by norm_num⟩
private theorem exists_1000000110 (hp : 1000000110%4 ≠ 0) : (∃ x y r : ℕ, 1000000110 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000110 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨0, 8617, 21514, by norm_num⟩
private theorem exists_1000000111 (hp : 1000000111%4 ≠ 0) : (∃ x y r : ℕ, 1000000111 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000111 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨1, 8617, 21514, by norm_num⟩
private theorem exists_1000000112 (hp : 1000000112%4 ≠ 0) : (∃ x y r : ℕ, 1000000112 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000112 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000113 (hp : 1000000113%4 ≠ 0) : (∃ x y r : ℕ, 1000000113 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000113 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 647, 22356, 2, by norm_num⟩
private theorem exists_1000000114 (hp : 1000000114%4 ≠ 0) : (∃ x y r : ℕ, 1000000114 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000114 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 2952, 21883, 12, by norm_num⟩
private theorem exists_1000000115 (hp : 1000000115%4 ≠ 0) : (∃ x y r : ℕ, 1000000115 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000115 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 1573, 22333, 1, by norm_num⟩
private theorem exists_1000000116 (hp : 1000000116%4 ≠ 0) : (∃ x y r : ℕ, 1000000116 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000116 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000117 (hp : 1000000117%4 ≠ 0) : (∃ x y r : ℕ, 1000000117 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000117 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨1, 21056, 16683, 0, by norm_num⟩
private theorem exists_1000000118 (hp : 1000000118%4 ≠ 0) : (∃ x y r : ℕ, 1000000118 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000118 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 342, 21981, 12, by norm_num⟩
private theorem exists_1000000119 (hp : 1000000119%4 ≠ 0) : (∃ x y r : ℕ, 1000000119 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000119 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨1, 342, 21981, 12, by norm_num⟩
private theorem exists_1000000120 (hp : 1000000120%4 ≠ 0) : (∃ x y r : ℕ, 1000000120 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000120 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000121 (hp : 1000000121%4 ≠ 0) : (∃ x y r : ℕ, 1000000121 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000121 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 249, 22266, 11, by norm_num⟩
private theorem exists_1000000122 (hp : 1000000122%4 ≠ 0) : (∃ x y r : ℕ, 1000000122 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000122 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 21056, 16683, 1, by norm_num⟩
private theorem exists_1000000123 (hp : 1000000123%4 ≠ 0) : (∃ x y r : ℕ, 1000000123 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000123 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 13413, 19831, 12, by norm_num⟩
private theorem exists_1000000124 (hp : 1000000124%4 ≠ 0) : (∃ x y r : ℕ, 1000000124 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000124 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000125 (hp : 1000000125%4 ≠ 0) : (∃ x y r : ℕ, 1000000125 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000125 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨0, 18538, 18115, by norm_num⟩
private theorem exists_1000000126 (hp : 1000000126%4 ≠ 0) : (∃ x y r : ℕ, 1000000126 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000126 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨0, 17865, 18450, by norm_num⟩
private theorem exists_1000000127 (hp : 1000000127%4 ≠ 0) : (∃ x y r : ℕ, 1000000127 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000127 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨1, 17865, 18450, by norm_num⟩
private theorem exists_1000000128 (hp : 1000000128%4 ≠ 0) : (∃ x y r : ℕ, 1000000128 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000128 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000129 (hp : 1000000129%4 ≠ 0) : (∃ x y r : ℕ, 1000000129 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000129 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 1359, 22340, 5, by norm_num⟩
private theorem exists_1000000130 (hp : 1000000130%4 ≠ 0) : (∃ x y r : ℕ, 1000000130 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000130 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 572, 22357, 5, by norm_num⟩
private theorem exists_1000000131 (hp : 1000000131%4 ≠ 0) : (∃ x y r : ℕ, 1000000131 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000131 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 1519, 22329, 9, by norm_num⟩
private theorem exists_1000000132 (hp : 1000000132%4 ≠ 0) : (∃ x y r : ℕ, 1000000132 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000132 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000133 (hp : 1000000133%4 ≠ 0) : (∃ x y r : ℕ, 1000000133 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000133 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨1, 3114, 22252, 3, by norm_num⟩
private theorem exists_1000000134 (hp : 1000000134%4 ≠ 0) : (∃ x y r : ℕ, 1000000134 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000134 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 6842, 21831, 5, by norm_num⟩
private theorem exists_1000000135 (hp : 1000000135%4 ≠ 0) : (∃ x y r : ℕ, 1000000135 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000135 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨1, 6842, 21831, 5, by norm_num⟩
private theorem exists_1000000136 (hp : 1000000136%4 ≠ 0) : (∃ x y r : ℕ, 1000000136 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000136 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000137 (hp : 1000000137%4 ≠ 0) : (∃ x y r : ℕ, 1000000137 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000137 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 10699, 21042, 1, by norm_num⟩
private theorem exists_1000000138 (hp : 1000000138%4 ≠ 0) : (∃ x y r : ℕ, 1000000138 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000138 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 1656, 22330, 0, by norm_num⟩
private theorem exists_1000000139 (hp : 1000000139%4 ≠ 0) : (∃ x y r : ℕ, 1000000139 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000139 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 1443, 15183, 14, by norm_num⟩
private theorem exists_1000000140 (hp : 1000000140%4 ≠ 0) : (∃ x y r : ℕ, 1000000140 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000140 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000141 (hp : 1000000141%4 ≠ 0) : (∃ x y r : ℕ, 1000000141 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000141 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by left; exact ⟨0, 6000, 21954, by norm_num⟩
private theorem exists_1000000142 (hp : 1000000142%4 ≠ 0) : (∃ x y r : ℕ, 1000000142 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000142 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 2422, 22295, 1, by norm_num⟩
private theorem exists_1000000143 (hp : 1000000143%4 ≠ 0) : (∃ x y r : ℕ, 1000000143 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000143 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨1, 2422, 22295, 1, by norm_num⟩
private theorem exists_1000000144 (hp : 1000000144%4 ≠ 0) : (∃ x y r : ℕ, 1000000144 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000144 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000145 (hp : 1000000145%4 ≠ 0) : (∃ x y r : ℕ, 1000000145 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000145 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 4185, 22164, 3, by norm_num⟩
private theorem exists_1000000146 (hp : 1000000146%4 ≠ 0) : (∃ x y r : ℕ, 1000000146 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000146 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 9584, 21309, 3, by norm_num⟩
private theorem exists_1000000147 (hp : 1000000147%4 ≠ 0) : (∃ x y r : ℕ, 1000000147 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000147 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 18729, 18017, 3, by norm_num⟩
private theorem exists_1000000148 (hp : 1000000148%4 ≠ 0) : (∃ x y r : ℕ, 1000000148 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000148 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by exact absurd (by decide) hp
private theorem exists_1000000149 (hp : 1000000149%4 ≠ 0) : (∃ x y r : ℕ, 1000000149 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000149 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨1, 13336, 20275, 0, by norm_num⟩
private theorem exists_1000000150 (hp : 1000000150%4 ≠ 0) : (∃ x y r : ℕ, 1000000150 = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, 1000000150 = x^4 + y^2 + 2*r^2 + 2*4^k) :=
  by right; exact ⟨0, 8694, 21499, 4, by norm_num⟩
private theorem exists_block_1000000001_1000000020 (n : ℕ) (hlo : 1000000001 ≤ n) (hhi : n ≤ 1000000020) (hp : n%4 ≠ 0) :
    (∃ x y r : ℕ, n = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k) := by
  interval_cases n
  · exact exists_1000000001 hp
  · exact exists_1000000002 hp
  · exact exists_1000000003 hp
  · exact exists_1000000004 hp
  · exact exists_1000000005 hp
  · exact exists_1000000006 hp
  · exact exists_1000000007 hp
  · exact exists_1000000008 hp
  · exact exists_1000000009 hp
  · exact exists_1000000010 hp
  · exact exists_1000000011 hp
  · exact exists_1000000012 hp
  · exact exists_1000000013 hp
  · exact exists_1000000014 hp
  · exact exists_1000000015 hp
  · exact exists_1000000016 hp
  · exact exists_1000000017 hp
  · exact exists_1000000018 hp
  · exact exists_1000000019 hp
  · exact exists_1000000020 hp
private theorem exists_block_1000000021_1000000040 (n : ℕ) (hlo : 1000000021 ≤ n) (hhi : n ≤ 1000000040) (hp : n%4 ≠ 0) :
    (∃ x y r : ℕ, n = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k) := by
  interval_cases n
  · exact exists_1000000021 hp
  · exact exists_1000000022 hp
  · exact exists_1000000023 hp
  · exact exists_1000000024 hp
  · exact exists_1000000025 hp
  · exact exists_1000000026 hp
  · exact exists_1000000027 hp
  · exact exists_1000000028 hp
  · exact exists_1000000029 hp
  · exact exists_1000000030 hp
  · exact exists_1000000031 hp
  · exact exists_1000000032 hp
  · exact exists_1000000033 hp
  · exact exists_1000000034 hp
  · exact exists_1000000035 hp
  · exact exists_1000000036 hp
  · exact exists_1000000037 hp
  · exact exists_1000000038 hp
  · exact exists_1000000039 hp
  · exact exists_1000000040 hp
private theorem exists_block_1000000041_1000000060 (n : ℕ) (hlo : 1000000041 ≤ n) (hhi : n ≤ 1000000060) (hp : n%4 ≠ 0) :
    (∃ x y r : ℕ, n = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k) := by
  interval_cases n
  · exact exists_1000000041 hp
  · exact exists_1000000042 hp
  · exact exists_1000000043 hp
  · exact exists_1000000044 hp
  · exact exists_1000000045 hp
  · exact exists_1000000046 hp
  · exact exists_1000000047 hp
  · exact exists_1000000048 hp
  · exact exists_1000000049 hp
  · exact exists_1000000050 hp
  · exact exists_1000000051 hp
  · exact exists_1000000052 hp
  · exact exists_1000000053 hp
  · exact exists_1000000054 hp
  · exact exists_1000000055 hp
  · exact exists_1000000056 hp
  · exact exists_1000000057 hp
  · exact exists_1000000058 hp
  · exact exists_1000000059 hp
  · exact exists_1000000060 hp
private theorem exists_block_1000000061_1000000080 (n : ℕ) (hlo : 1000000061 ≤ n) (hhi : n ≤ 1000000080) (hp : n%4 ≠ 0) :
    (∃ x y r : ℕ, n = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k) := by
  interval_cases n
  · exact exists_1000000061 hp
  · exact exists_1000000062 hp
  · exact exists_1000000063 hp
  · exact exists_1000000064 hp
  · exact exists_1000000065 hp
  · exact exists_1000000066 hp
  · exact exists_1000000067 hp
  · exact exists_1000000068 hp
  · exact exists_1000000069 hp
  · exact exists_1000000070 hp
  · exact exists_1000000071 hp
  · exact exists_1000000072 hp
  · exact exists_1000000073 hp
  · exact exists_1000000074 hp
  · exact exists_1000000075 hp
  · exact exists_1000000076 hp
  · exact exists_1000000077 hp
  · exact exists_1000000078 hp
  · exact exists_1000000079 hp
  · exact exists_1000000080 hp
private theorem exists_block_1000000081_1000000100 (n : ℕ) (hlo : 1000000081 ≤ n) (hhi : n ≤ 1000000100) (hp : n%4 ≠ 0) :
    (∃ x y r : ℕ, n = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k) := by
  interval_cases n
  · exact exists_1000000081 hp
  · exact exists_1000000082 hp
  · exact exists_1000000083 hp
  · exact exists_1000000084 hp
  · exact exists_1000000085 hp
  · exact exists_1000000086 hp
  · exact exists_1000000087 hp
  · exact exists_1000000088 hp
  · exact exists_1000000089 hp
  · exact exists_1000000090 hp
  · exact exists_1000000091 hp
  · exact exists_1000000092 hp
  · exact exists_1000000093 hp
  · exact exists_1000000094 hp
  · exact exists_1000000095 hp
  · exact exists_1000000096 hp
  · exact exists_1000000097 hp
  · exact exists_1000000098 hp
  · exact exists_1000000099 hp
  · exact exists_1000000100 hp
private theorem exists_block_1000000101_1000000120 (n : ℕ) (hlo : 1000000101 ≤ n) (hhi : n ≤ 1000000120) (hp : n%4 ≠ 0) :
    (∃ x y r : ℕ, n = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k) := by
  interval_cases n
  · exact exists_1000000101 hp
  · exact exists_1000000102 hp
  · exact exists_1000000103 hp
  · exact exists_1000000104 hp
  · exact exists_1000000105 hp
  · exact exists_1000000106 hp
  · exact exists_1000000107 hp
  · exact exists_1000000108 hp
  · exact exists_1000000109 hp
  · exact exists_1000000110 hp
  · exact exists_1000000111 hp
  · exact exists_1000000112 hp
  · exact exists_1000000113 hp
  · exact exists_1000000114 hp
  · exact exists_1000000115 hp
  · exact exists_1000000116 hp
  · exact exists_1000000117 hp
  · exact exists_1000000118 hp
  · exact exists_1000000119 hp
  · exact exists_1000000120 hp
private theorem exists_block_1000000121_1000000140 (n : ℕ) (hlo : 1000000121 ≤ n) (hhi : n ≤ 1000000140) (hp : n%4 ≠ 0) :
    (∃ x y r : ℕ, n = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k) := by
  interval_cases n
  · exact exists_1000000121 hp
  · exact exists_1000000122 hp
  · exact exists_1000000123 hp
  · exact exists_1000000124 hp
  · exact exists_1000000125 hp
  · exact exists_1000000126 hp
  · exact exists_1000000127 hp
  · exact exists_1000000128 hp
  · exact exists_1000000129 hp
  · exact exists_1000000130 hp
  · exact exists_1000000131 hp
  · exact exists_1000000132 hp
  · exact exists_1000000133 hp
  · exact exists_1000000134 hp
  · exact exists_1000000135 hp
  · exact exists_1000000136 hp
  · exact exists_1000000137 hp
  · exact exists_1000000138 hp
  · exact exists_1000000139 hp
  · exact exists_1000000140 hp
private theorem exists_block_1000000141_1000000150 (n : ℕ) (hlo : 1000000141 ≤ n) (hhi : n ≤ 1000000150) (hp : n%4 ≠ 0) :
    (∃ x y r : ℕ, n = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k) := by
  interval_cases n
  · exact exists_1000000141 hp
  · exact exists_1000000142 hp
  · exact exists_1000000143 hp
  · exact exists_1000000144 hp
  · exact exists_1000000145 hp
  · exact exists_1000000146 hp
  · exact exists_1000000147 hp
  · exact exists_1000000148 hp
  · exact exists_1000000149 hp
  · exact exists_1000000150 hp

private theorem exists_of_range (n : ℕ) (hn : 1000000000 < n) (hN : n ≤ 1000000150) (hp : n%4 ≠ 0) :
    (∃ x y r : ℕ, n = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k) := by
  rcases Nat.lt_or_ge n 1000000021 with h1000000021 | h1000000021
  · exact exists_block_1000000001_1000000020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1000000021) hp
  rcases Nat.lt_or_ge n 1000000041 with h1000000041 | h1000000041
  · exact exists_block_1000000021_1000000040 n h1000000021 (Nat.lt_succ_iff.mp h1000000041) hp
  rcases Nat.lt_or_ge n 1000000061 with h1000000061 | h1000000061
  · exact exists_block_1000000041_1000000060 n h1000000041 (Nat.lt_succ_iff.mp h1000000061) hp
  rcases Nat.lt_or_ge n 1000000081 with h1000000081 | h1000000081
  · exact exists_block_1000000061_1000000080 n h1000000061 (Nat.lt_succ_iff.mp h1000000081) hp
  rcases Nat.lt_or_ge n 1000000101 with h1000000101 | h1000000101
  · exact exists_block_1000000081_1000000100 n h1000000081 (Nat.lt_succ_iff.mp h1000000101) hp
  rcases Nat.lt_or_ge n 1000000121 with h1000000121 | h1000000121
  · exact exists_block_1000000101_1000000120 n h1000000101 (Nat.lt_succ_iff.mp h1000000121) hp
  rcases Nat.lt_or_ge n 1000000141 with h1000000141 | h1000000141
  · exact exists_block_1000000121_1000000140 n h1000000121 (Nat.lt_succ_iff.mp h1000000141) hp
  exact exists_block_1000000141_1000000150 n h1000000141 hN hp

def H1 : Prop :=
  ∀ n : ℕ, 1000000000 < n → n ≤ 1000000150 → n%4 ≠ 0 → (∃ x y r : ℕ, n = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k)

def H2 : Prop :=
  ∀ n : ℕ, 1000000150 < n → n%4 ≠ 0 → (∃ x y r : ℕ, n = x^4 + y^2 + 2*r*(r+1) + 1) ∨
    (∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k)

theorem H1_holds : H1 := by
  intro n hn hN hp
  exact exists_of_range n hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a349661_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hn hp
  rcases Nat.lt_or_ge 1000000150 n with h | h
  · exact h2 n h hp
  · exact h1 n hn h hp

end OMA.R_oeis_a349661_R1_H2_R1_H2_R1_H1_R1
