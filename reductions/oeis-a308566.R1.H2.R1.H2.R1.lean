import OMAReductions.R_oeis_a308566_R1_H2_R1
import Mathlib

/-
  Every n with 1000000000 < n ≤ 1000000150 and n % 25 ≠ 6 is w^2 + x*(x+1) + 4^y*5^z, by explicit witnesses.
  The leftover is every such n > 1000000150.
-/

namespace OMA.R_oeis_a308566_R1_H2_R1_H2_R1

private theorem exists_1000000001 (hp : 1000000001%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000001 :=
  by exact ⟨24226, 20324, 0, 6, by norm_num⟩
private theorem exists_1000000002 (hp : 1000000002%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000002 :=
  by exact ⟨27005, 16451, 0, 7, by norm_num⟩
private theorem exists_1000000003 (hp : 1000000003%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000003 :=
  by exact ⟨25514, 18682, 0, 0, by norm_num⟩
private theorem exists_1000000004 (hp : 1000000004%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000004 :=
  by exact ⟨18889, 25361, 0, 0, by norm_num⟩
private theorem exists_1000000005 (hp : 1000000005%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000005 :=
  by exact ⟨31350, 4144, 0, 4, by norm_num⟩
private theorem exists_1000000006 (hp : 1000000006%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000006 :=
  by exact absurd (by decide) hp
private theorem exists_1000000007 (hp : 1000000007%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000007 :=
  by exact ⟨25514, 18682, 0, 1, by norm_num⟩
private theorem exists_1000000008 (hp : 1000000008%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000008 :=
  by exact ⟨18889, 25361, 0, 1, by norm_num⟩
private theorem exists_1000000009 (hp : 1000000009%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000009 :=
  by exact ⟨30524, 8263, 0, 0, by norm_num⟩
private theorem exists_1000000010 (hp : 1000000010%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000010 :=
  by exact ⟨23307, 21372, 0, 1, by norm_num⟩
private theorem exists_1000000011 (hp : 1000000011%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000011 :=
  by exact ⟨28698, 13282, 0, 0, by norm_num⟩
private theorem exists_1000000012 (hp : 1000000012%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000012 :=
  by exact ⟨31141, 5497, 0, 6, by norm_num⟩
private theorem exists_1000000013 (hp : 1000000013%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000013 :=
  by exact ⟨30524, 8263, 0, 1, by norm_num⟩
private theorem exists_1000000014 (hp : 1000000014%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000014 :=
  by exact ⟨15263, 27695, 0, 3, by norm_num⟩
private theorem exists_1000000015 (hp : 1000000015%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000015 :=
  by exact ⟨28698, 13282, 0, 1, by norm_num⟩
private theorem exists_1000000016 (hp : 1000000016%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000016 :=
  by exact ⟨30991, 6289, 0, 3, by norm_num⟩
private theorem exists_1000000017 (hp : 1000000017%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000017 :=
  by exact ⟨7694, 30672, 0, 3, by norm_num⟩
private theorem exists_1000000018 (hp : 1000000018%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000018 :=
  by exact ⟨31531, 2407, 0, 0, by norm_num⟩
private theorem exists_1000000019 (hp : 1000000019%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000019 :=
  by exact ⟨30214, 9333, 0, 0, by norm_num⟩
private theorem exists_1000000020 (hp : 1000000020%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000020 :=
  by exact ⟨24903, 19489, 0, 0, by norm_num⟩
private theorem exists_1000000021 (hp : 1000000021%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000021 :=
  by exact ⟨30782, 7216, 0, 8, by norm_num⟩
private theorem exists_1000000022 (hp : 1000000022%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000022 :=
  by exact ⟨28861, 12924, 0, 0, by norm_num⟩
private theorem exists_1000000023 (hp : 1000000023%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000023 :=
  by exact ⟨30214, 9333, 0, 1, by norm_num⟩
private theorem exists_1000000024 (hp : 1000000024%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000024 :=
  by exact ⟨24903, 19489, 0, 1, by norm_num⟩
private theorem exists_1000000025 (hp : 1000000025%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000025 :=
  by exact ⟨23238, 21447, 0, 3, by norm_num⟩
private theorem exists_1000000026 (hp : 1000000026%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000026 :=
  by exact ⟨28861, 12924, 0, 1, by norm_num⟩
private theorem exists_1000000027 (hp : 1000000027%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000027 :=
  by exact ⟨25514, 18682, 0, 2, by norm_num⟩
private theorem exists_1000000028 (hp : 1000000028%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000028 :=
  by exact ⟨18889, 25361, 0, 2, by norm_num⟩
private theorem exists_1000000029 (hp : 1000000029%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000029 :=
  by exact ⟨1104, 31603, 0, 0, by norm_num⟩
private theorem exists_1000000030 (hp : 1000000030%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000030 :=
  by exact ⟨23307, 21372, 0, 2, by norm_num⟩
private theorem exists_1000000031 (hp : 1000000031%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000031 :=
  by exact absurd (by decide) hp
private theorem exists_1000000032 (hp : 1000000032%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000032 :=
  by exact ⟨4001, 31337, 0, 9, by norm_num⟩
private theorem exists_1000000033 (hp : 1000000033%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000033 :=
  by exact ⟨24324, 20207, 0, 0, by norm_num⟩
private theorem exists_1000000034 (hp : 1000000034%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000034 :=
  by exact ⟨13199, 28736, 0, 0, by norm_num⟩
private theorem exists_1000000035 (hp : 1000000035%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000035 :=
  by exact ⟨28698, 13282, 0, 2, by norm_num⟩
private theorem exists_1000000036 (hp : 1000000036%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000036 :=
  by exact ⟨30435, 8585, 0, 0, by norm_num⟩
private theorem exists_1000000037 (hp : 1000000037%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000037 :=
  by exact ⟨23968, 20628, 0, 0, by norm_num⟩
private theorem exists_1000000038 (hp : 1000000038%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000038 :=
  by exact ⟨13199, 28736, 0, 1, by norm_num⟩
private theorem exists_1000000039 (hp : 1000000039%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000039 :=
  by exact ⟨28722, 13230, 0, 4, by norm_num⟩
private theorem exists_1000000040 (hp : 1000000040%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000040 :=
  by exact ⟨12017, 29250, 0, 0, by norm_num⟩
private theorem exists_1000000041 (hp : 1000000041%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000041 :=
  by exact ⟨23968, 20628, 0, 1, by norm_num⟩
private theorem exists_1000000042 (hp : 1000000042%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000042 :=
  by exact ⟨31531, 2407, 0, 2, by norm_num⟩
private theorem exists_1000000043 (hp : 1000000043%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000043 :=
  by exact ⟨30214, 9333, 0, 2, by norm_num⟩
private theorem exists_1000000044 (hp : 1000000044%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000044 :=
  by exact ⟨12017, 29250, 0, 1, by norm_num⟩
private theorem exists_1000000045 (hp : 1000000045%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000045 :=
  by exact ⟨18150, 25895, 0, 4, by norm_num⟩
private theorem exists_1000000046 (hp : 1000000046%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000046 :=
  by exact ⟨11267, 29547, 0, 0, by norm_num⟩
private theorem exists_1000000047 (hp : 1000000047%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000047 :=
  by exact ⟨31196, 5177, 0, 5, by norm_num⟩
private theorem exists_1000000048 (hp : 1000000048%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000048 :=
  by exact ⟨18031, 25978, 0, 4, by norm_num⟩
private theorem exists_1000000049 (hp : 1000000049%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000049 :=
  by exact ⟨12404, 29088, 0, 0, by norm_num⟩
private theorem exists_1000000050 (hp : 1000000050%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000050 :=
  by exact ⟨11267, 29547, 0, 1, by norm_num⟩
private theorem exists_1000000051 (hp : 1000000051%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000051 :=
  by exact ⟨31614, 405, 0, 8, by norm_num⟩
private theorem exists_1000000052 (hp : 1000000052%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000052 :=
  by exact ⟨27779, 15110, 0, 0, by norm_num⟩
private theorem exists_1000000053 (hp : 1000000053%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000053 :=
  by exact ⟨12404, 29088, 0, 1, by norm_num⟩
private theorem exists_1000000054 (hp : 1000000054%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000054 :=
  by exact ⟨6061, 31036, 0, 0, by norm_num⟩
private theorem exists_1000000055 (hp : 1000000055%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000055 :=
  by exact ⟨28882, 12877, 0, 3, by norm_num⟩
private theorem exists_1000000056 (hp : 1000000056%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000056 :=
  by exact absurd (by decide) hp
private theorem exists_1000000057 (hp : 1000000057%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000057 :=
  by exact ⟨31554, 2084, 0, 0, by norm_num⟩
private theorem exists_1000000058 (hp : 1000000058%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000058 :=
  by exact ⟨6775, 30888, 0, 0, by norm_num⟩
private theorem exists_1000000059 (hp : 1000000059%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000059 :=
  by exact ⟨23648, 20994, 0, 5, by norm_num⟩
private theorem exists_1000000060 (hp : 1000000060%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000060 :=
  by exact ⟨30435, 8585, 0, 2, by norm_num⟩
private theorem exists_1000000061 (hp : 1000000061%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000061 :=
  by exact ⟨24998, 19367, 0, 0, by norm_num⟩
private theorem exists_1000000062 (hp : 1000000062%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000062 :=
  by exact ⟨6775, 30888, 0, 1, by norm_num⟩
private theorem exists_1000000063 (hp : 1000000063%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000063 :=
  by exact ⟨10314, 29893, 0, 3, by norm_num⟩
private theorem exists_1000000064 (hp : 1000000064%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000064 :=
  by exact ⟨27889, 14906, 0, 0, by norm_num⟩
private theorem exists_1000000065 (hp : 1000000065%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000065 :=
  by exact ⟨24998, 19367, 0, 1, by norm_num⟩
private theorem exists_1000000066 (hp : 1000000066%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000066 :=
  by exact ⟨21021, 23624, 0, 4, by norm_num⟩
private theorem exists_1000000067 (hp : 1000000067%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000067 :=
  by exact ⟨28830, 12993, 0, 3, by norm_num⟩
private theorem exists_1000000068 (hp : 1000000068%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000068 :=
  by exact ⟨27889, 14906, 0, 1, by norm_num⟩
private theorem exists_1000000069 (hp : 1000000069%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000069 :=
  by exact ⟨31516, 2596, 0, 0, by norm_num⟩
private theorem exists_1000000070 (hp : 1000000070%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000070 :=
  by exact ⟨11267, 29547, 0, 2, by norm_num⟩
private theorem exists_1000000071 (hp : 1000000071%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000071 :=
  by exact ⟨31622, 221, 0, 3, by norm_num⟩
private theorem exists_1000000072 (hp : 1000000072%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000072 :=
  by exact ⟨31371, 3982, 0, 3, by norm_num⟩
private theorem exists_1000000073 (hp : 1000000073%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000073 :=
  by exact ⟨31516, 2596, 0, 1, by norm_num⟩
private theorem exists_1000000074 (hp : 1000000074%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000074 :=
  by exact ⟨17293, 26475, 0, 3, by norm_num⟩
private theorem exists_1000000075 (hp : 1000000075%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000075 :=
  by exact ⟨16512, 26969, 0, 0, by norm_num⟩
private theorem exists_1000000076 (hp : 1000000076%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000076 :=
  by exact ⟨27779, 15110, 0, 2, by norm_num⟩
private theorem exists_1000000077 (hp : 1000000077%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000077 :=
  by exact ⟨18110, 25923, 0, 3, by norm_num⟩
private theorem exists_1000000078 (hp : 1000000078%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000078 :=
  by exact ⟨6061, 31036, 0, 2, by norm_num⟩
private theorem exists_1000000079 (hp : 1000000079%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000079 :=
  by exact ⟨29884, 10341, 0, 0, by norm_num⟩
private theorem exists_1000000080 (hp : 1000000080%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000080 :=
  by exact ⟨27607, 15422, 0, 3, by norm_num⟩
private theorem exists_1000000081 (hp : 1000000081%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000081 :=
  by exact absurd (by decide) hp
private theorem exists_1000000082 (hp : 1000000082%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000082 :=
  by exact ⟨6775, 30888, 0, 2, by norm_num⟩
private theorem exists_1000000083 (hp : 1000000083%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000083 :=
  by exact ⟨31524, 2497, 0, 0, by norm_num⟩
private theorem exists_1000000084 (hp : 1000000084%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000084 :=
  by exact ⟨27033, 14845, 0, 11, by norm_num⟩
private theorem exists_1000000085 (hp : 1000000085%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000085 :=
  by exact ⟨31568, 1860, 0, 0, by norm_num⟩
private theorem exists_1000000086 (hp : 1000000086%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000086 :=
  by exact ⟨31507, 2703, 0, 3, by norm_num⟩
private theorem exists_1000000087 (hp : 1000000087%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000087 :=
  by exact ⟨31524, 2497, 0, 1, by norm_num⟩
private theorem exists_1000000088 (hp : 1000000088%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000088 :=
  by exact ⟨27889, 14906, 0, 2, by norm_num⟩
private theorem exists_1000000089 (hp : 1000000089%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000089 :=
  by exact ⟨31568, 1860, 0, 1, by norm_num⟩
private theorem exists_1000000090 (hp : 1000000090%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000090 :=
  by exact ⟨6403, 30967, 0, 6, by norm_num⟩
private theorem exists_1000000091 (hp : 1000000091%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000091 :=
  by exact ⟨21422, 23261, 0, 4, by norm_num⟩
private theorem exists_1000000092 (hp : 1000000092%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000092 :=
  by exact ⟨9715, 30093, 0, 3, by norm_num⟩
private theorem exists_1000000093 (hp : 1000000093%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000093 :=
  by exact ⟨31516, 2596, 0, 2, by norm_num⟩
private theorem exists_1000000094 (hp : 1000000094%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000094 :=
  by exact ⟨28111, 14483, 0, 0, by norm_num⟩
private theorem exists_1000000095 (hp : 1000000095%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000095 :=
  by exact ⟨8150, 30554, 0, 3, by norm_num⟩
private theorem exists_1000000096 (hp : 1000000096%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000096 :=
  by exact ⟨31365, 4029, 0, 0, by norm_num⟩
private theorem exists_1000000097 (hp : 1000000097%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000097 :=
  by exact ⟨30392, 8736, 0, 0, by norm_num⟩
private theorem exists_1000000098 (hp : 1000000098%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000098 :=
  by exact ⟨28111, 14483, 0, 1, by norm_num⟩
private theorem exists_1000000099 (hp : 1000000099%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000099 :=
  by exact ⟨30786, 7226, 0, 0, by norm_num⟩
private theorem exists_1000000100 (hp : 1000000100%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000100 :=
  by exact ⟨29537, 11294, 0, 0, by norm_num⟩
private theorem exists_1000000101 (hp : 1000000101%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000101 :=
  by exact ⟨30392, 8736, 0, 1, by norm_num⟩
private theorem exists_1000000102 (hp : 1000000102%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000102 :=
  by exact ⟨29439, 11547, 0, 4, by norm_num⟩
private theorem exists_1000000103 (hp : 1000000103%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000103 :=
  by exact ⟨30786, 7226, 0, 1, by norm_num⟩
private theorem exists_1000000104 (hp : 1000000104%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000104 :=
  by exact ⟨29537, 11294, 0, 1, by norm_num⟩
private theorem exists_1000000105 (hp : 1000000105%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000105 :=
  by exact ⟨23307, 21372, 1, 2, by norm_num⟩
private theorem exists_1000000106 (hp : 1000000106%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000106 :=
  by exact absurd (by decide) hp
private theorem exists_1000000107 (hp : 1000000107%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000107 :=
  by exact ⟨31524, 2497, 0, 2, by norm_num⟩
private theorem exists_1000000108 (hp : 1000000108%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000108 :=
  by exact ⟨17319, 26458, 0, 3, by norm_num⟩
private theorem exists_1000000109 (hp : 1000000109%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000109 :=
  by exact ⟨31568, 1860, 0, 2, by norm_num⟩
private theorem exists_1000000110 (hp : 1000000110%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000110 :=
  by exact ⟨31617, 604, 0, 0, by norm_num⟩
private theorem exists_1000000111 (hp : 1000000111%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000111 :=
  by exact ⟨28436, 13834, 0, 4, by norm_num⟩
private theorem exists_1000000112 (hp : 1000000112%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000112 :=
  by exact ⟨31475, 3053, 0, 4, by norm_num⟩
private theorem exists_1000000113 (hp : 1000000113%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000113 :=
  by exact ⟨31526, 2471, 0, 5, by norm_num⟩
private theorem exists_1000000114 (hp : 1000000114%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000114 :=
  by exact ⟨31511, 2656, 0, 0, by norm_num⟩
private theorem exists_1000000115 (hp : 1000000115%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000115 :=
  by exact ⟨21818, 22890, 0, 0, by norm_num⟩
private theorem exists_1000000116 (hp : 1000000116%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000116 :=
  by exact ⟨31591, 1389, 0, 7, by norm_num⟩
private theorem exists_1000000117 (hp : 1000000117%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000117 :=
  by exact ⟨31488, 2916, 0, 0, by norm_num⟩
private theorem exists_1000000118 (hp : 1000000118%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000118 :=
  by exact ⟨31511, 2656, 0, 1, by norm_num⟩
private theorem exists_1000000119 (hp : 1000000119%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000119 :=
  by exact ⟨21818, 22890, 0, 1, by norm_num⟩
private theorem exists_1000000120 (hp : 1000000120%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000120 :=
  by exact ⟨31365, 4029, 0, 2, by norm_num⟩
private theorem exists_1000000121 (hp : 1000000121%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000121 :=
  by exact ⟨31488, 2916, 0, 1, by norm_num⟩
private theorem exists_1000000122 (hp : 1000000122%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000122 :=
  by exact ⟨31515, 2608, 0, 4, by norm_num⟩
private theorem exists_1000000123 (hp : 1000000123%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000123 :=
  by exact ⟨30786, 7226, 0, 2, by norm_num⟩
private theorem exists_1000000124 (hp : 1000000124%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000124 :=
  by exact ⟨13151, 28758, 0, 0, by norm_num⟩
private theorem exists_1000000125 (hp : 1000000125%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000125 :=
  by exact ⟨29188, 12087, 0, 9, by norm_num⟩
private theorem exists_1000000126 (hp : 1000000126%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000126 :=
  by exact ⟨31339, 4180, 0, 8, by norm_num⟩
private theorem exists_1000000127 (hp : 1000000127%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000127 :=
  by exact ⟨25514, 18682, 0, 3, by norm_num⟩
private theorem exists_1000000128 (hp : 1000000128%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000128 :=
  by exact ⟨13151, 28758, 0, 1, by norm_num⟩
private theorem exists_1000000129 (hp : 1000000129%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000129 :=
  by exact ⟨31622, 220, 0, 4, by norm_num⟩
private theorem exists_1000000130 (hp : 1000000130%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000130 :=
  by exact ⟨15493, 27567, 0, 2, by norm_num⟩
private theorem exists_1000000131 (hp : 1000000131%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000131 :=
  by exact absurd (by decide) hp
private theorem exists_1000000132 (hp : 1000000132%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000132 :=
  by exact ⟨22825, 21886, 0, 4, by norm_num⟩
private theorem exists_1000000133 (hp : 1000000133%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000133 :=
  by exact ⟨30524, 8263, 0, 3, by norm_num⟩
private theorem exists_1000000134 (hp : 1000000134%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000134 :=
  by exact ⟨31617, 604, 0, 2, by norm_num⟩
private theorem exists_1000000135 (hp : 1000000135%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000135 :=
  by exact ⟨30288, 9090, 0, 0, by norm_num⟩
private theorem exists_1000000136 (hp : 1000000136%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000136 :=
  by exact ⟨30381, 8774, 0, 5, by norm_num⟩
private theorem exists_1000000137 (hp : 1000000137%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000137 :=
  by exact ⟨31104, 5704, 0, 0, by norm_num⟩
private theorem exists_1000000138 (hp : 1000000138%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000138 :=
  by exact ⟨31511, 2656, 0, 2, by norm_num⟩
private theorem exists_1000000139 (hp : 1000000139%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000139 :=
  by exact ⟨766, 31613, 0, 0, by norm_num⟩
private theorem exists_1000000140 (hp : 1000000140%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000140 :=
  by exact ⟨25503, 18697, 0, 4, by norm_num⟩
private theorem exists_1000000141 (hp : 1000000141%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000141 :=
  by exact ⟨25422, 18807, 0, 0, by norm_num⟩
private theorem exists_1000000142 (hp : 1000000142%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000142 :=
  by exact ⟨31531, 2407, 0, 3, by norm_num⟩
private theorem exists_1000000143 (hp : 1000000143%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000143 :=
  by exact ⟨766, 31613, 0, 1, by norm_num⟩
private theorem exists_1000000144 (hp : 1000000144%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000144 :=
  by exact ⟨29169, 12213, 0, 0, by norm_num⟩
private theorem exists_1000000145 (hp : 1000000145%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000145 :=
  by exact ⟨30778, 7260, 0, 0, by norm_num⟩
private theorem exists_1000000146 (hp : 1000000146%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000146 :=
  by exact ⟨28861, 12924, 0, 3, by norm_num⟩
private theorem exists_1000000147 (hp : 1000000147%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000147 :=
  by exact ⟨31528, 2446, 0, 0, by norm_num⟩
private theorem exists_1000000148 (hp : 1000000148%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000148 :=
  by exact ⟨25079, 19262, 0, 0, by norm_num⟩
private theorem exists_1000000149 (hp : 1000000149%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000149 :=
  by exact ⟨30778, 7260, 0, 1, by norm_num⟩
private theorem exists_1000000150 (hp : 1000000150%25 ≠ 6) : ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = 1000000150 :=
  by exact ⟨18313, 25780, 0, 0, by norm_num⟩
private theorem exists_block_1000000001_1000000020 (n : ℕ) (hlo : 1000000001 ≤ n) (hhi : n ≤ 1000000020) (hp : n%25 ≠ 6) :
    ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = n := by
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
private theorem exists_block_1000000021_1000000040 (n : ℕ) (hlo : 1000000021 ≤ n) (hhi : n ≤ 1000000040) (hp : n%25 ≠ 6) :
    ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = n := by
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
private theorem exists_block_1000000041_1000000060 (n : ℕ) (hlo : 1000000041 ≤ n) (hhi : n ≤ 1000000060) (hp : n%25 ≠ 6) :
    ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = n := by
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
private theorem exists_block_1000000061_1000000080 (n : ℕ) (hlo : 1000000061 ≤ n) (hhi : n ≤ 1000000080) (hp : n%25 ≠ 6) :
    ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = n := by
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
private theorem exists_block_1000000081_1000000100 (n : ℕ) (hlo : 1000000081 ≤ n) (hhi : n ≤ 1000000100) (hp : n%25 ≠ 6) :
    ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = n := by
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
private theorem exists_block_1000000101_1000000120 (n : ℕ) (hlo : 1000000101 ≤ n) (hhi : n ≤ 1000000120) (hp : n%25 ≠ 6) :
    ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = n := by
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
private theorem exists_block_1000000121_1000000140 (n : ℕ) (hlo : 1000000121 ≤ n) (hhi : n ≤ 1000000140) (hp : n%25 ≠ 6) :
    ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = n := by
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
private theorem exists_block_1000000141_1000000150 (n : ℕ) (hlo : 1000000141 ≤ n) (hhi : n ≤ 1000000150) (hp : n%25 ≠ 6) :
    ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = n := by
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

private theorem exists_of_range (n : ℕ) (hn : 1000000000 < n) (hN : n ≤ 1000000150) (hp : n%25 ≠ 6) :
    ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = n := by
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
  ∀ n : ℕ, 1000000000 < n → n ≤ 1000000150 → n%25 ≠ 6 → ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = n

def H2 : Prop :=
  ∀ n : ℕ, 1000000150 < n → n%25 ≠ 6 → ∃ w x y z : ℕ, w^2 + x*(x+1) + 4^y*5^z = n

theorem H1_holds : H1 := by
  intro n hn hN hp
  exact exists_of_range n hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a308566_R1_H2_R1.H2 := by
  intro h1 h2 n hn hp
  rcases Nat.lt_or_ge 1000000150 n with h | h
  · exact h2 n h hp
  · exact h1 n hn h hp

end OMA.R_oeis_a308566_R1_H2_R1_H2_R1
