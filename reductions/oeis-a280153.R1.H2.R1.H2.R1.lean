import OMAReductions.R_oeis_a280153_R1_H2_R1
import Mathlib

/-
  Every n with 1000000000 < n ≤ 1000000150 satisfies the leftover claim H2 of oeis-a280153.R1.H2.R1, by explicit witnesses.
  The leftover is every n > 1000000150.
-/

namespace OMA.R_oeis_a280153_R1_H2_R1_H2_R1

private theorem exists_1000000001 (h64 : 1000000001%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000001 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨28, 486, 27756, 0, by norm_num, by norm_num⟩
private theorem exists_1000000002 (h64 : 1000000002%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000002 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨1, 750, 12500, 0, by norm_num, by norm_num⟩
private theorem exists_1000000003 (h64 : 1000000003%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000003 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨103, 25, 31605, 0, by norm_num, by norm_num⟩
private theorem exists_1000000004 (h64 : 1000000004%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000004 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨28, 721, 15823, 0, by norm_num, by norm_num⟩
private theorem exists_1000000005 (h64 : 1000000005%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000005 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨148, 36, 31570, 0, by norm_num, by norm_num⟩
private theorem exists_1000000006 (h64 : 1000000006%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000006 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨7, 29, 31622, 0, by norm_num, by norm_num⟩
private theorem exists_1000000007 (h64 : 1000000007%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000007 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨69, 144, 31523, 0, by norm_num, by norm_num⟩
private theorem exists_1000000008 (h64 : 1000000008%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000008 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨12, 719, 16019, 0, by norm_num, by norm_num⟩
private theorem exists_1000000009 (h64 : 1000000009%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000009 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨2, 750, 12500, 0, by norm_num, by norm_num⟩
private theorem exists_1000000010 (h64 : 1000000010%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000010 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨41, 106, 31584, 0, by norm_num, by norm_num⟩
private theorem exists_1000000011 (h64 : 1000000011%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000011 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨138, 793, 132, 0, by norm_num, by norm_num⟩
private theorem exists_1000000012 (h64 : 1000000012%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000012 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨58, 733, 14565, 0, by norm_num, by norm_num⟩
private theorem exists_1000000013 (h64 : 1000000013%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000013 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨149, 239, 31135, 0, by norm_num, by norm_num⟩
private theorem exists_1000000014 (h64 : 1000000014%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000014 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨117, 668, 20056, 0, by norm_num, by norm_num⟩
private theorem exists_1000000015 (h64 : 1000000015%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000015 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨34, 17, 31622, 0, by norm_num, by norm_num⟩
private theorem exists_1000000016 (h64 : 1000000016%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000016 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨35, 782, 6598, 0, by norm_num, by norm_num⟩
private theorem exists_1000000017 (h64 : 1000000017%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000017 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨31, 660, 20615, 0, by norm_num, by norm_num⟩
private theorem exists_1000000018 (h64 : 1000000018%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000018 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨40, 212, 31319, 0, by norm_num, by norm_num⟩
private theorem exists_1000000019 (h64 : 1000000019%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000019 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨56, 1, 31620, 0, by norm_num, by norm_num⟩
private theorem exists_1000000020 (h64 : 1000000020%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000020 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨136, 621, 22771, 0, by norm_num, by norm_num⟩
private theorem exists_1000000021 (h64 : 1000000021%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000021 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨4, 466, 28242, 0, by norm_num, by norm_num⟩
private theorem exists_1000000022 (h64 : 1000000022%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000022 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨273, 600, 23402, 0, by norm_num, by norm_num⟩
private theorem exists_1000000023 (h64 : 1000000023%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000023 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨79, 591, 24221, 0, by norm_num, by norm_num⟩
private theorem exists_1000000024 (h64 : 1000000024%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000024 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨11, 572, 25014, 0, by norm_num, by norm_num⟩
private theorem exists_1000000025 (h64 : 1000000025%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000025 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨49, 763, 10559, 0, by norm_num, by norm_num⟩
private theorem exists_1000000026 (h64 : 1000000026%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000026 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨10, 728, 15111, 0, by norm_num, by norm_num⟩
private theorem exists_1000000027 (h64 : 1000000027%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000027 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨82, 761, 10864, 0, by norm_num, by norm_num⟩
private theorem exists_1000000028 (h64 : 1000000028%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000028 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨3, 750, 12500, 0, by norm_num, by norm_num⟩
private theorem exists_1000000029 (h64 : 1000000029%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000029 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨145, 321, 30509, 0, by norm_num, by norm_num⟩
private theorem exists_1000000030 (h64 : 1000000030%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000030 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨25, 730, 14898, 0, by norm_num, by norm_num⟩
private theorem exists_1000000031 (h64 : 1000000031%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000031 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨102, 129, 31538, 0, by norm_num, by norm_num⟩
private theorem exists_1000000032 (h64 : 1000000032%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000032 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨336, 455, 27815, 0, by norm_num, by norm_num⟩
private theorem exists_1000000033 (h64 : 1000000033%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000033 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨36, 250, 31124, 0, by norm_num, by norm_num⟩
private theorem exists_1000000034 (h64 : 1000000034%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000034 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨96, 446, 28665, 0, by norm_num, by norm_num⟩
private theorem exists_1000000035 (h64 : 1000000035%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000035 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨1, 98, 31593, 0, by norm_num, by norm_num⟩
private theorem exists_1000000036 (h64 : 1000000036%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000036 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨63, 508, 27158, 0, by norm_num, by norm_num⟩
private theorem exists_1000000037 (h64 : 1000000037%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000037 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨32, 508, 27162, 0, by norm_num, by norm_num⟩
private theorem exists_1000000038 (h64 : 1000000038%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000038 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨33, 640, 21810, 0, by norm_num, by norm_num⟩
private theorem exists_1000000039 (h64 : 1000000039%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000039 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨61, 134, 31543, 0, by norm_num, by norm_num⟩
private theorem exists_1000000040 (h64 : 1000000040%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000040 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨56, 743, 13397, 0, by norm_num, by norm_num⟩
private theorem exists_1000000041 (h64 : 1000000041%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000041 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨225, 767, 9283, 0, by norm_num, by norm_num⟩
private theorem exists_1000000042 (h64 : 1000000042%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000042 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨2, 98, 31593, 0, by norm_num, by norm_num⟩
private theorem exists_1000000043 (h64 : 1000000043%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000043 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨97, 370, 29963, 0, by norm_num, by norm_num⟩
private theorem exists_1000000044 (h64 : 1000000044%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000044 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨16, 389, 29703, 0, by norm_num, by norm_num⟩
private theorem exists_1000000045 (h64 : 1000000045%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000045 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨38, 222, 31274, 0, by norm_num, by norm_num⟩
private theorem exists_1000000046 (h64 : 1000000046%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000046 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨329, 710, 15766, 0, by norm_num, by norm_num⟩
private theorem exists_1000000047 (h64 : 1000000047%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000047 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨45, 386, 29747, 0, by norm_num, by norm_num⟩
private theorem exists_1000000048 (h64 : 1000000048%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000048 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨100, 599, 23857, 0, by norm_num, by norm_num⟩
private theorem exists_1000000049 (h64 : 1000000049%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000049 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨551, 494, 24323, 0, by norm_num, by norm_num⟩
private theorem exists_1000000050 (h64 : 1000000050%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000050 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨21, 656, 20866, 0, by norm_num, by norm_num⟩
private theorem exists_1000000051 (h64 : 1000000051%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000051 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨186, 709, 16756, 0, by norm_num, by norm_num⟩
private theorem exists_1000000052 (h64 : 1000000052%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000052 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨40, 745, 13151, 0, by norm_num, by norm_num⟩
private theorem exists_1000000053 (h64 : 1000000053%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000053 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨5, 639, 21867, 0, by norm_num, by norm_num⟩
private theorem exists_1000000054 (h64 : 1000000054%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000054 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨43, 401, 29512, 0, by norm_num, by norm_num⟩
private theorem exists_1000000055 (h64 : 1000000055%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000055 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨29, 512, 27047, 0, by norm_num, by norm_num⟩
private theorem exists_1000000056 (h64 : 1000000056%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000056 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨10, 627, 22517, 0, by norm_num, by norm_num⟩
private theorem exists_1000000057 (h64 : 1000000057%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000057 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨154, 752, 12076, 0, by norm_num, by norm_num⟩
private theorem exists_1000000058 (h64 : 1000000058%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000058 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨99, 159, 31480, 0, by norm_num, by norm_num⟩
private theorem exists_1000000059 (h64 : 1000000059%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000059 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨59, 655, 20923, 0, by norm_num, by norm_num⟩
private theorem exists_1000000060 (h64 : 1000000060%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000060 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨17, 197, 31380, 0, by norm_num, by norm_num⟩
private theorem exists_1000000061 (h64 : 1000000061%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000061 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨3, 98, 31593, 0, by norm_num, by norm_num⟩
private theorem exists_1000000062 (h64 : 1000000062%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000062 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨19, 657, 20804, 0, by norm_num, by norm_num⟩
private theorem exists_1000000063 (h64 : 1000000063%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000063 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨45, 22, 31621, 0, by norm_num, by norm_num⟩
private theorem exists_1000000064 (h64 : 1000000064%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000064 = x^3 + 2*y^3 + z^2 + 4^k :=
  absurd (by decide) h64
private theorem exists_1000000065 (h64 : 1000000065%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000065 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨4, 750, 12500, 0, by norm_num, by norm_num⟩
private theorem exists_1000000066 (h64 : 1000000066%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000066 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨33, 346, 30284, 0, by norm_num, by norm_num⟩
private theorem exists_1000000067 (h64 : 1000000067%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000067 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨108, 303, 30710, 0, by norm_num, by norm_num⟩
private theorem exists_1000000068 (h64 : 1000000068%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000068 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨45, 119, 31568, 0, by norm_num, by norm_num⟩
private theorem exists_1000000069 (h64 : 1000000069%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000069 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨45, 619, 22925, 0, by norm_num, by norm_num⟩
private theorem exists_1000000070 (h64 : 1000000070%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000070 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨141, 758, 11232, 0, by norm_num, by norm_num⟩
private theorem exists_1000000071 (h64 : 1000000071%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000071 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨56, 3, 31620, 0, by norm_num, by norm_num⟩
private theorem exists_1000000072 (h64 : 1000000072%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000072 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨81, 793, 1454, 0, by norm_num, by norm_num⟩
private theorem exists_1000000073 (h64 : 1000000073%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000073 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨13, 645, 21525, 0, by norm_num, by norm_num⟩
private theorem exists_1000000074 (h64 : 1000000074%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000074 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨119, 793, 980, 0, by norm_num, by norm_num⟩
private theorem exists_1000000075 (h64 : 1000000075%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000075 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨40, 539, 26206, 0, by norm_num, by norm_num⟩
private theorem exists_1000000076 (h64 : 1000000076%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000076 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨22, 589, 24317, 0, by norm_num, by norm_num⟩
private theorem exists_1000000077 (h64 : 1000000077%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000077 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨37, 399, 29545, 0, by norm_num, by norm_num⟩
private theorem exists_1000000078 (h64 : 1000000078%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000078 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨147, 769, 9344, 0, by norm_num, by norm_num⟩
private theorem exists_1000000079 (h64 : 1000000079%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000079 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨18, 65, 31614, 0, by norm_num, by norm_num⟩
private theorem exists_1000000080 (h64 : 1000000080%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000080 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨48, 311, 30655, 0, by norm_num, by norm_num⟩
private theorem exists_1000000081 (h64 : 1000000081%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000081 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨28, 236, 31204, 0, by norm_num, by norm_num⟩
private theorem exists_1000000082 (h64 : 1000000082%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000082 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨5, 466, 28242, 0, by norm_num, by norm_num⟩
private theorem exists_1000000083 (h64 : 1000000083%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000083 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨336, 631, 21438, 0, by norm_num, by norm_num⟩
private theorem exists_1000000084 (h64 : 1000000084%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000084 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨53, 315, 30616, 0, by norm_num, by norm_num⟩
private theorem exists_1000000085 (h64 : 1000000085%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000085 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨609, 717, 6077, 0, by norm_num, by norm_num⟩
private theorem exists_1000000086 (h64 : 1000000086%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000086 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨97, 42, 31606, 0, by norm_num, by norm_num⟩
private theorem exists_1000000087 (h64 : 1000000087%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000087 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨20, 425, 29094, 0, by norm_num, by norm_num⟩
private theorem exists_1000000088 (h64 : 1000000088%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000088 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨87, 240, 31172, 0, by norm_num, by norm_num⟩
private theorem exists_1000000089 (h64 : 1000000089%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000089 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨6, 494, 27548, 0, by norm_num, by norm_num⟩
private theorem exists_1000000090 (h64 : 1000000090%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000090 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨12, 790, 3731, 0, by norm_num, by norm_num⟩
private theorem exists_1000000091 (h64 : 1000000091%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000091 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨11, 319, 30579, 0, by norm_num, by norm_num⟩
private theorem exists_1000000092 (h64 : 1000000092%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000092 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨34, 357, 30149, 0, by norm_num, by norm_num⟩
private theorem exists_1000000093 (h64 : 1000000093%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000093 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨30, 124, 31562, 0, by norm_num, by norm_num⟩
private theorem exists_1000000094 (h64 : 1000000094%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000094 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨169, 544, 25946, 0, by norm_num, by norm_num⟩
private theorem exists_1000000095 (h64 : 1000000095%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000095 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨133, 306, 30665, 0, by norm_num, by norm_num⟩
private theorem exists_1000000096 (h64 : 1000000096%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000096 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨17, 239, 31188, 0, by norm_num, by norm_num⟩
private theorem exists_1000000097 (h64 : 1000000097%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000097 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨345, 95, 30939, 0, by norm_num, by norm_num⟩
private theorem exists_1000000098 (h64 : 1000000098%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000098 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨4, 98, 31593, 0, by norm_num, by norm_num⟩
private theorem exists_1000000099 (h64 : 1000000099%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000099 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨8, 255, 31094, 0, by norm_num, by norm_num⟩
private theorem exists_1000000100 (h64 : 1000000100%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000100 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨58, 117, 31569, 0, by norm_num, by norm_num⟩
private theorem exists_1000000101 (h64 : 1000000101%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000101 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨11, 664, 20359, 0, by norm_num, by norm_num⟩
private theorem exists_1000000102 (h64 : 1000000102%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000102 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨369, 634, 20978, 0, by norm_num, by norm_num⟩
private theorem exists_1000000103 (h64 : 1000000103%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000103 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨84, 753, 12062, 0, by norm_num, by norm_num⟩
private theorem exists_1000000104 (h64 : 1000000104%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000104 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨171, 122, 31486, 0, by norm_num, by norm_num⟩
private theorem exists_1000000105 (h64 : 1000000105%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000105 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨7, 320, 30569, 0, by norm_num, by norm_num⟩
private theorem exists_1000000106 (h64 : 1000000106%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000106 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨40, 418, 29221, 0, by norm_num, by norm_num⟩
private theorem exists_1000000107 (h64 : 1000000107%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000107 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨51, 383, 29791, 0, by norm_num, by norm_num⟩
private theorem exists_1000000108 (h64 : 1000000108%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000108 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨35, 294, 30808, 0, by norm_num, by norm_num⟩
private theorem exists_1000000109 (h64 : 1000000109%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000109 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨171, 792, 1189, 0, by norm_num, by norm_num⟩
private theorem exists_1000000110 (h64 : 1000000110%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000110 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨55, 273, 30970, 0, by norm_num, by norm_num⟩
private theorem exists_1000000111 (h64 : 1000000111%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000111 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨8, 141, 31534, 0, by norm_num, by norm_num⟩
private theorem exists_1000000112 (h64 : 1000000112%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000112 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨34, 559, 25507, 0, by norm_num, by norm_num⟩
private theorem exists_1000000113 (h64 : 1000000113%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000113 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨15, 782, 6601, 0, by norm_num, by norm_num⟩
private theorem exists_1000000114 (h64 : 1000000114%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000114 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨16, 704, 17383, 0, by norm_num, by norm_num⟩
private theorem exists_1000000115 (h64 : 1000000115%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000115 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨54, 765, 10220, 0, by norm_num, by norm_num⟩
private theorem exists_1000000116 (h64 : 1000000116%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000116 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨152, 709, 16843, 0, by norm_num, by norm_num⟩
private theorem exists_1000000117 (h64 : 1000000117%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000117 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨36, 718, 16114, 0, by norm_num, by norm_num⟩
private theorem exists_1000000118 (h64 : 1000000118%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000118 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨211, 781, 6152, 0, by norm_num, by norm_num⟩
private theorem exists_1000000119 (h64 : 1000000119%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000119 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨12, 793, 1626, 0, by norm_num, by norm_num⟩
private theorem exists_1000000120 (h64 : 1000000120%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000120 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨97, 265, 31014, 0, by norm_num, by norm_num⟩
private theorem exists_1000000121 (h64 : 1000000121%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000121 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨46, 400, 29528, 0, by norm_num, by norm_num⟩
private theorem exists_1000000122 (h64 : 1000000122%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000122 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨8, 514, 26989, 0, by norm_num, by norm_num⟩
private theorem exists_1000000123 (h64 : 1000000123%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000123 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨371, 107, 30765, 0, by norm_num, by norm_num⟩
private theorem exists_1000000124 (h64 : 1000000124%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000124 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨41, 767, 9874, 0, by norm_num, by norm_num⟩
private theorem exists_1000000125 (h64 : 1000000125%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000125 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨141, 263, 30997, 0, by norm_num, by norm_num⟩
private theorem exists_1000000126 (h64 : 1000000126%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000126 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨5, 750, 12500, 0, by norm_num, by norm_num⟩
private theorem exists_1000000127 (h64 : 1000000127%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000127 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨22, 363, 30072, 0, by norm_num, by norm_num⟩
private theorem exists_1000000128 (h64 : 1000000128%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000128 = x^3 + 2*y^3 + z^2 + 4^k :=
  absurd (by decide) h64
private theorem exists_1000000129 (h64 : 1000000129%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000129 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨12, 700, 17720, 0, by norm_num, by norm_num⟩
private theorem exists_1000000130 (h64 : 1000000130%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000130 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨14, 38, 31621, 0, by norm_num, by norm_num⟩
private theorem exists_1000000131 (h64 : 1000000131%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000131 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨102, 629, 22388, 0, by norm_num, by norm_num⟩
private theorem exists_1000000132 (h64 : 1000000132%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000132 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨113, 135, 31522, 0, by norm_num, by norm_num⟩
private theorem exists_1000000133 (h64 : 1000000133%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000133 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨27, 710, 16857, 0, by norm_num, by norm_num⟩
private theorem exists_1000000134 (h64 : 1000000134%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000134 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨271, 467, 27864, 0, by norm_num, by norm_num⟩
private theorem exists_1000000135 (h64 : 1000000135%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000135 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨165, 730, 14747, 0, by norm_num, by norm_num⟩
private theorem exists_1000000136 (h64 : 1000000136%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000136 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨106, 619, 22901, 0, by norm_num, by norm_num⟩
private theorem exists_1000000137 (h64 : 1000000137%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000137 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨34, 624, 22672, 0, by norm_num, by norm_num⟩
private theorem exists_1000000138 (h64 : 1000000138%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000138 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨20, 792, 2531, 0, by norm_num, by norm_num⟩
private theorem exists_1000000139 (h64 : 1000000139%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000139 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨89, 374, 29911, 0, by norm_num, by norm_num⟩
private theorem exists_1000000140 (h64 : 1000000140%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000140 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨83, 592, 24176, 0, by norm_num, by norm_num⟩
private theorem exists_1000000141 (h64 : 1000000141%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000141 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨83, 504, 27265, 0, by norm_num, by norm_num⟩
private theorem exists_1000000142 (h64 : 1000000142%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000142 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨197, 458, 28288, 0, by norm_num, by norm_num⟩
private theorem exists_1000000143 (h64 : 1000000143%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000143 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨8, 397, 29578, 0, by norm_num, by norm_num⟩
private theorem exists_1000000144 (h64 : 1000000144%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000144 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨6, 639, 21867, 0, by norm_num, by norm_num⟩
private theorem exists_1000000145 (h64 : 1000000145%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000145 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨1, 651, 21171, 0, by norm_num, by norm_num⟩
private theorem exists_1000000146 (h64 : 1000000146%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000146 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨67, 9, 31618, 0, by norm_num, by norm_num⟩
private theorem exists_1000000147 (h64 : 1000000147%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000147 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨59, 459, 28397, 0, by norm_num, by norm_num⟩
private theorem exists_1000000148 (h64 : 1000000148%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000148 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨63, 750, 12490, 0, by norm_num, by norm_num⟩
private theorem exists_1000000149 (h64 : 1000000149%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000149 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨1, 717, 16211, 0, by norm_num, by norm_num⟩
private theorem exists_1000000150 (h64 : 1000000150%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ 1000000150 = x^3 + 2*y^3 + z^2 + 4^k :=
  ⟨275, 299, 30426, 0, by norm_num, by norm_num⟩
private theorem exists_block_1000000001_1000000020 (n : ℕ) (hlo : 1000000001 ≤ n) (hhi : n ≤ 1000000020) (h64 : n%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ n = x^3 + 2*y^3 + z^2 + 4^k := by
  interval_cases n
  · exact exists_1000000001 h64
  · exact exists_1000000002 h64
  · exact exists_1000000003 h64
  · exact exists_1000000004 h64
  · exact exists_1000000005 h64
  · exact exists_1000000006 h64
  · exact exists_1000000007 h64
  · exact exists_1000000008 h64
  · exact exists_1000000009 h64
  · exact exists_1000000010 h64
  · exact exists_1000000011 h64
  · exact exists_1000000012 h64
  · exact exists_1000000013 h64
  · exact exists_1000000014 h64
  · exact exists_1000000015 h64
  · exact exists_1000000016 h64
  · exact exists_1000000017 h64
  · exact exists_1000000018 h64
  · exact exists_1000000019 h64
  · exact exists_1000000020 h64
private theorem exists_block_1000000021_1000000040 (n : ℕ) (hlo : 1000000021 ≤ n) (hhi : n ≤ 1000000040) (h64 : n%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ n = x^3 + 2*y^3 + z^2 + 4^k := by
  interval_cases n
  · exact exists_1000000021 h64
  · exact exists_1000000022 h64
  · exact exists_1000000023 h64
  · exact exists_1000000024 h64
  · exact exists_1000000025 h64
  · exact exists_1000000026 h64
  · exact exists_1000000027 h64
  · exact exists_1000000028 h64
  · exact exists_1000000029 h64
  · exact exists_1000000030 h64
  · exact exists_1000000031 h64
  · exact exists_1000000032 h64
  · exact exists_1000000033 h64
  · exact exists_1000000034 h64
  · exact exists_1000000035 h64
  · exact exists_1000000036 h64
  · exact exists_1000000037 h64
  · exact exists_1000000038 h64
  · exact exists_1000000039 h64
  · exact exists_1000000040 h64
private theorem exists_block_1000000041_1000000060 (n : ℕ) (hlo : 1000000041 ≤ n) (hhi : n ≤ 1000000060) (h64 : n%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ n = x^3 + 2*y^3 + z^2 + 4^k := by
  interval_cases n
  · exact exists_1000000041 h64
  · exact exists_1000000042 h64
  · exact exists_1000000043 h64
  · exact exists_1000000044 h64
  · exact exists_1000000045 h64
  · exact exists_1000000046 h64
  · exact exists_1000000047 h64
  · exact exists_1000000048 h64
  · exact exists_1000000049 h64
  · exact exists_1000000050 h64
  · exact exists_1000000051 h64
  · exact exists_1000000052 h64
  · exact exists_1000000053 h64
  · exact exists_1000000054 h64
  · exact exists_1000000055 h64
  · exact exists_1000000056 h64
  · exact exists_1000000057 h64
  · exact exists_1000000058 h64
  · exact exists_1000000059 h64
  · exact exists_1000000060 h64
private theorem exists_block_1000000061_1000000080 (n : ℕ) (hlo : 1000000061 ≤ n) (hhi : n ≤ 1000000080) (h64 : n%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ n = x^3 + 2*y^3 + z^2 + 4^k := by
  interval_cases n
  · exact exists_1000000061 h64
  · exact exists_1000000062 h64
  · exact exists_1000000063 h64
  · exact exists_1000000064 h64
  · exact exists_1000000065 h64
  · exact exists_1000000066 h64
  · exact exists_1000000067 h64
  · exact exists_1000000068 h64
  · exact exists_1000000069 h64
  · exact exists_1000000070 h64
  · exact exists_1000000071 h64
  · exact exists_1000000072 h64
  · exact exists_1000000073 h64
  · exact exists_1000000074 h64
  · exact exists_1000000075 h64
  · exact exists_1000000076 h64
  · exact exists_1000000077 h64
  · exact exists_1000000078 h64
  · exact exists_1000000079 h64
  · exact exists_1000000080 h64
private theorem exists_block_1000000081_1000000100 (n : ℕ) (hlo : 1000000081 ≤ n) (hhi : n ≤ 1000000100) (h64 : n%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ n = x^3 + 2*y^3 + z^2 + 4^k := by
  interval_cases n
  · exact exists_1000000081 h64
  · exact exists_1000000082 h64
  · exact exists_1000000083 h64
  · exact exists_1000000084 h64
  · exact exists_1000000085 h64
  · exact exists_1000000086 h64
  · exact exists_1000000087 h64
  · exact exists_1000000088 h64
  · exact exists_1000000089 h64
  · exact exists_1000000090 h64
  · exact exists_1000000091 h64
  · exact exists_1000000092 h64
  · exact exists_1000000093 h64
  · exact exists_1000000094 h64
  · exact exists_1000000095 h64
  · exact exists_1000000096 h64
  · exact exists_1000000097 h64
  · exact exists_1000000098 h64
  · exact exists_1000000099 h64
  · exact exists_1000000100 h64
private theorem exists_block_1000000101_1000000120 (n : ℕ) (hlo : 1000000101 ≤ n) (hhi : n ≤ 1000000120) (h64 : n%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ n = x^3 + 2*y^3 + z^2 + 4^k := by
  interval_cases n
  · exact exists_1000000101 h64
  · exact exists_1000000102 h64
  · exact exists_1000000103 h64
  · exact exists_1000000104 h64
  · exact exists_1000000105 h64
  · exact exists_1000000106 h64
  · exact exists_1000000107 h64
  · exact exists_1000000108 h64
  · exact exists_1000000109 h64
  · exact exists_1000000110 h64
  · exact exists_1000000111 h64
  · exact exists_1000000112 h64
  · exact exists_1000000113 h64
  · exact exists_1000000114 h64
  · exact exists_1000000115 h64
  · exact exists_1000000116 h64
  · exact exists_1000000117 h64
  · exact exists_1000000118 h64
  · exact exists_1000000119 h64
  · exact exists_1000000120 h64
private theorem exists_block_1000000121_1000000140 (n : ℕ) (hlo : 1000000121 ≤ n) (hhi : n ≤ 1000000140) (h64 : n%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ n = x^3 + 2*y^3 + z^2 + 4^k := by
  interval_cases n
  · exact exists_1000000121 h64
  · exact exists_1000000122 h64
  · exact exists_1000000123 h64
  · exact exists_1000000124 h64
  · exact exists_1000000125 h64
  · exact exists_1000000126 h64
  · exact exists_1000000127 h64
  · exact exists_1000000128 h64
  · exact exists_1000000129 h64
  · exact exists_1000000130 h64
  · exact exists_1000000131 h64
  · exact exists_1000000132 h64
  · exact exists_1000000133 h64
  · exact exists_1000000134 h64
  · exact exists_1000000135 h64
  · exact exists_1000000136 h64
  · exact exists_1000000137 h64
  · exact exists_1000000138 h64
  · exact exists_1000000139 h64
  · exact exists_1000000140 h64
private theorem exists_block_1000000141_1000000150 (n : ℕ) (hlo : 1000000141 ≤ n) (hhi : n ≤ 1000000150) (h64 : n%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ n = x^3 + 2*y^3 + z^2 + 4^k := by
  interval_cases n
  · exact exists_1000000141 h64
  · exact exists_1000000142 h64
  · exact exists_1000000143 h64
  · exact exists_1000000144 h64
  · exact exists_1000000145 h64
  · exact exists_1000000146 h64
  · exact exists_1000000147 h64
  · exact exists_1000000148 h64
  · exact exists_1000000149 h64
  · exact exists_1000000150 h64

private theorem exists_of_range (n : ℕ) (hn : 1000000000 < n) (hN : n ≤ 1000000150) (h64 : n%64 ≠ 0) :
    ∃ x y z k : ℕ, 0 < x ∧ n = x^3 + 2*y^3 + z^2 + 4^k := by
  rcases Nat.lt_or_ge n 1000000021 with h1000000021 | h1000000021
  · exact exists_block_1000000001_1000000020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1000000021) h64
  rcases Nat.lt_or_ge n 1000000041 with h1000000041 | h1000000041
  · exact exists_block_1000000021_1000000040 n h1000000021 (Nat.lt_succ_iff.mp h1000000041) h64
  rcases Nat.lt_or_ge n 1000000061 with h1000000061 | h1000000061
  · exact exists_block_1000000041_1000000060 n h1000000041 (Nat.lt_succ_iff.mp h1000000061) h64
  rcases Nat.lt_or_ge n 1000000081 with h1000000081 | h1000000081
  · exact exists_block_1000000061_1000000080 n h1000000061 (Nat.lt_succ_iff.mp h1000000081) h64
  rcases Nat.lt_or_ge n 1000000101 with h1000000101 | h1000000101
  · exact exists_block_1000000081_1000000100 n h1000000081 (Nat.lt_succ_iff.mp h1000000101) h64
  rcases Nat.lt_or_ge n 1000000121 with h1000000121 | h1000000121
  · exact exists_block_1000000101_1000000120 n h1000000101 (Nat.lt_succ_iff.mp h1000000121) h64
  rcases Nat.lt_or_ge n 1000000141 with h1000000141 | h1000000141
  · exact exists_block_1000000121_1000000140 n h1000000121 (Nat.lt_succ_iff.mp h1000000141) h64
  exact exists_block_1000000141_1000000150 n h1000000141 hN h64

def H1 : Prop :=
  ∀ n : ℕ, 1000000000 < n → n ≤ 1000000150 → n%64 ≠ 0 →
    ∃ x y z k : ℕ, 0 < x ∧ n = x^3 + 2*y^3 + z^2 + 4^k

def H2 : Prop :=
  ∀ n : ℕ, 1000000150 < n → n%64 ≠ 0 →
    ∃ x y z k : ℕ, 0 < x ∧ n = x^3 + 2*y^3 + z^2 + 4^k

theorem H1_holds : H1 := by
  intro n hn hN h64
  exact exists_of_range n hn hN h64

theorem main : H1 → H2 → OMA.R_oeis_a280153_R1_H2_R1.H2 := by
  intro h1 h2 n hn h64
  rcases Nat.lt_or_ge 1000000150 n with h | h
  · exact h2 n h h64
  · exact h1 n hn h h64

end OMA.R_oeis_a280153_R1_H2_R1_H2_R1
