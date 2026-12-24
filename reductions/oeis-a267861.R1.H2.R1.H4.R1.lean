import OMAReductions.R_oeis_a267861_R1_H2_R1
import Mathlib

/-
  Every m with 5000000 < m ≤ 5000150, 4 ∣ m, m % 64 ≠ 0 and m % 64 ≠ 16 is represented by u^4 + v^4 + 2w^4 + 3x^4 + 4y^4 + 6z^4, by explicit witnesses.
  The leftover is every such m > 5000150.
-/

namespace OMA.R_oeis_a267861_R1_H2_R1_H4_R1

private theorem exists_5000001 (hp1 : 4 ∣ 5000001) (hp2 : 5000001 % 64 ≠ 0) (hp3 : 5000001 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000001 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000002 (hp1 : 4 ∣ 5000002) (hp2 : 5000002 % 64 ≠ 0) (hp3 : 5000002 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000002 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000003 (hp1 : 4 ∣ 5000003) (hp2 : 5000003 % 64 ≠ 0) (hp3 : 5000003 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000003 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000004 (hp1 : 4 ∣ 5000004) (hp2 : 5000004 % 64 ≠ 0) (hp3 : 5000004 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000004 = F u v w x y z :=
  by exact ⟨18, 47, 4, 5, 6, 6, by dsimp only; norm_num⟩
private theorem exists_5000005 (hp1 : 4 ∣ 5000005) (hp2 : 5000005 % 64 ≠ 0) (hp3 : 5000005 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000005 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000006 (hp1 : 4 ∣ 5000006) (hp2 : 5000006 % 64 ≠ 0) (hp3 : 5000006 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000006 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000007 (hp1 : 4 ∣ 5000007) (hp2 : 5000007 % 64 ≠ 0) (hp3 : 5000007 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000007 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000008 (hp1 : 4 ∣ 5000008) (hp2 : 5000008 % 64 ≠ 0) (hp3 : 5000008 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000008 = F u v w x y z :=
  by exact ⟨35, 43, 14, 0, 0, 5, by dsimp only; norm_num⟩
private theorem exists_5000009 (hp1 : 4 ∣ 5000009) (hp2 : 5000009 % 64 ≠ 0) (hp3 : 5000009 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000009 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000010 (hp1 : 4 ∣ 5000010) (hp2 : 5000010 % 64 ≠ 0) (hp3 : 5000010 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000010 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000011 (hp1 : 4 ∣ 5000011) (hp2 : 5000011 % 64 ≠ 0) (hp3 : 5000011 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000011 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000012 (hp1 : 4 ∣ 5000012) (hp2 : 5000012 % 64 ≠ 0) (hp3 : 5000012 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000012 = F u v w x y z :=
  by exact ⟨37, 42, 9, 1, 4, 1, by dsimp only; norm_num⟩
private theorem exists_5000013 (hp1 : 4 ∣ 5000013) (hp2 : 5000013 % 64 ≠ 0) (hp3 : 5000013 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000013 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000014 (hp1 : 4 ∣ 5000014) (hp2 : 5000014 % 64 ≠ 0) (hp3 : 5000014 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000014 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000015 (hp1 : 4 ∣ 5000015) (hp2 : 5000015 % 64 ≠ 0) (hp3 : 5000015 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000015 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000016 (hp1 : 4 ∣ 5000016) (hp2 : 5000016 % 64 ≠ 0) (hp3 : 5000016 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000016 = F u v w x y z :=
  by exact absurd hp3 (by decide)
private theorem exists_5000017 (hp1 : 4 ∣ 5000017) (hp2 : 5000017 % 64 ≠ 0) (hp3 : 5000017 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000017 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000018 (hp1 : 4 ∣ 5000018) (hp2 : 5000018 % 64 ≠ 0) (hp3 : 5000018 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000018 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000019 (hp1 : 4 ∣ 5000019) (hp2 : 5000019 % 64 ≠ 0) (hp3 : 5000019 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000019 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000020 (hp1 : 4 ∣ 5000020) (hp2 : 5000020 % 64 ≠ 0) (hp3 : 5000020 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000020 = F u v w x y z :=
  by exact ⟨15, 47, 5, 6, 10, 8, by dsimp only; norm_num⟩
private theorem exists_5000021 (hp1 : 4 ∣ 5000021) (hp2 : 5000021 % 64 ≠ 0) (hp3 : 5000021 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000021 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000022 (hp1 : 4 ∣ 5000022) (hp2 : 5000022 % 64 ≠ 0) (hp3 : 5000022 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000022 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000023 (hp1 : 4 ∣ 5000023) (hp2 : 5000023 % 64 ≠ 0) (hp3 : 5000023 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000023 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000024 (hp1 : 4 ∣ 5000024) (hp2 : 5000024 % 64 ≠ 0) (hp3 : 5000024 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000024 = F u v w x y z :=
  by exact ⟨37, 42, 6, 5, 7, 2, by dsimp only; norm_num⟩
private theorem exists_5000025 (hp1 : 4 ∣ 5000025) (hp2 : 5000025 % 64 ≠ 0) (hp3 : 5000025 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000025 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000026 (hp1 : 4 ∣ 5000026) (hp2 : 5000026 % 64 ≠ 0) (hp3 : 5000026 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000026 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000027 (hp1 : 4 ∣ 5000027) (hp2 : 5000027 % 64 ≠ 0) (hp3 : 5000027 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000027 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000028 (hp1 : 4 ∣ 5000028) (hp2 : 5000028 % 64 ≠ 0) (hp3 : 5000028 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000028 = F u v w x y z :=
  by exact ⟨16, 47, 3, 3, 10, 7, by dsimp only; norm_num⟩
private theorem exists_5000029 (hp1 : 4 ∣ 5000029) (hp2 : 5000029 % 64 ≠ 0) (hp3 : 5000029 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000029 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000030 (hp1 : 4 ∣ 5000030) (hp2 : 5000030 % 64 ≠ 0) (hp3 : 5000030 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000030 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000031 (hp1 : 4 ∣ 5000031) (hp2 : 5000031 % 64 ≠ 0) (hp3 : 5000031 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000031 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000032 (hp1 : 4 ∣ 5000032) (hp2 : 5000032 % 64 ≠ 0) (hp3 : 5000032 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000032 = F u v w x y z :=
  by exact ⟨37, 42, 9, 3, 3, 3, by dsimp only; norm_num⟩
private theorem exists_5000033 (hp1 : 4 ∣ 5000033) (hp2 : 5000033 % 64 ≠ 0) (hp3 : 5000033 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000033 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000034 (hp1 : 4 ∣ 5000034) (hp2 : 5000034 % 64 ≠ 0) (hp3 : 5000034 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000034 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000035 (hp1 : 4 ∣ 5000035) (hp2 : 5000035 % 64 ≠ 0) (hp3 : 5000035 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000035 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000036 (hp1 : 4 ∣ 5000036) (hp2 : 5000036 % 64 ≠ 0) (hp3 : 5000036 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000036 = F u v w x y z :=
  by exact ⟨35, 43, 9, 12, 6, 2, by dsimp only; norm_num⟩
private theorem exists_5000037 (hp1 : 4 ∣ 5000037) (hp2 : 5000037 % 64 ≠ 0) (hp3 : 5000037 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000037 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000038 (hp1 : 4 ∣ 5000038) (hp2 : 5000038 % 64 ≠ 0) (hp3 : 5000038 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000038 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000039 (hp1 : 4 ∣ 5000039) (hp2 : 5000039 % 64 ≠ 0) (hp3 : 5000039 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000039 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000040 (hp1 : 4 ∣ 5000040) (hp2 : 5000040 % 64 ≠ 0) (hp3 : 5000040 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000040 = F u v w x y z :=
  by exact ⟨33, 44, 10, 9, 9, 2, by dsimp only; norm_num⟩
private theorem exists_5000041 (hp1 : 4 ∣ 5000041) (hp2 : 5000041 % 64 ≠ 0) (hp3 : 5000041 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000041 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000042 (hp1 : 4 ∣ 5000042) (hp2 : 5000042 % 64 ≠ 0) (hp3 : 5000042 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000042 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000043 (hp1 : 4 ∣ 5000043) (hp2 : 5000043 % 64 ≠ 0) (hp3 : 5000043 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000043 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000044 (hp1 : 4 ∣ 5000044) (hp2 : 5000044 % 64 ≠ 0) (hp3 : 5000044 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000044 = F u v w x y z :=
  by exact ⟨26, 46, 1, 0, 9, 9, by dsimp only; norm_num⟩
private theorem exists_5000045 (hp1 : 4 ∣ 5000045) (hp2 : 5000045 % 64 ≠ 0) (hp3 : 5000045 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000045 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000046 (hp1 : 4 ∣ 5000046) (hp2 : 5000046 % 64 ≠ 0) (hp3 : 5000046 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000046 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000047 (hp1 : 4 ∣ 5000047) (hp2 : 5000047 % 64 ≠ 0) (hp3 : 5000047 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000047 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000048 (hp1 : 4 ∣ 5000048) (hp2 : 5000048 % 64 ≠ 0) (hp3 : 5000048 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000048 = F u v w x y z :=
  by exact ⟨18, 47, 3, 5, 7, 5, by dsimp only; norm_num⟩
private theorem exists_5000049 (hp1 : 4 ∣ 5000049) (hp2 : 5000049 % 64 ≠ 0) (hp3 : 5000049 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000049 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000050 (hp1 : 4 ∣ 5000050) (hp2 : 5000050 % 64 ≠ 0) (hp3 : 5000050 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000050 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000051 (hp1 : 4 ∣ 5000051) (hp2 : 5000051 % 64 ≠ 0) (hp3 : 5000051 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000051 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000052 (hp1 : 4 ∣ 5000052) (hp2 : 5000052 % 64 ≠ 0) (hp3 : 5000052 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000052 = F u v w x y z :=
  by exact ⟨18, 47, 8, 7, 0, 0, by dsimp only; norm_num⟩
private theorem exists_5000053 (hp1 : 4 ∣ 5000053) (hp2 : 5000053 % 64 ≠ 0) (hp3 : 5000053 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000053 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000054 (hp1 : 4 ∣ 5000054) (hp2 : 5000054 % 64 ≠ 0) (hp3 : 5000054 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000054 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000055 (hp1 : 4 ∣ 5000055) (hp2 : 5000055 % 64 ≠ 0) (hp3 : 5000055 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000055 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000056 (hp1 : 4 ∣ 5000056) (hp2 : 5000056 % 64 ≠ 0) (hp3 : 5000056 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000056 = F u v w x y z :=
  by exact ⟨18, 47, 8, 7, 1, 0, by dsimp only; norm_num⟩
private theorem exists_5000057 (hp1 : 4 ∣ 5000057) (hp2 : 5000057 % 64 ≠ 0) (hp3 : 5000057 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000057 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000058 (hp1 : 4 ∣ 5000058) (hp2 : 5000058 % 64 ≠ 0) (hp3 : 5000058 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000058 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000059 (hp1 : 4 ∣ 5000059) (hp2 : 5000059 % 64 ≠ 0) (hp3 : 5000059 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000059 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000060 (hp1 : 4 ∣ 5000060) (hp2 : 5000060 % 64 ≠ 0) (hp3 : 5000060 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000060 = F u v w x y z :=
  by exact ⟨35, 43, 14, 2, 1, 5, by dsimp only; norm_num⟩
private theorem exists_5000061 (hp1 : 4 ∣ 5000061) (hp2 : 5000061 % 64 ≠ 0) (hp3 : 5000061 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000061 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000062 (hp1 : 4 ∣ 5000062) (hp2 : 5000062 % 64 ≠ 0) (hp3 : 5000062 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000062 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000063 (hp1 : 4 ∣ 5000063) (hp2 : 5000063 % 64 ≠ 0) (hp3 : 5000063 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000063 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000064 (hp1 : 4 ∣ 5000064) (hp2 : 5000064 % 64 ≠ 0) (hp3 : 5000064 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000064 = F u v w x y z :=
  by exact absurd hp2 (by decide)
private theorem exists_5000065 (hp1 : 4 ∣ 5000065) (hp2 : 5000065 % 64 ≠ 0) (hp3 : 5000065 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000065 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000066 (hp1 : 4 ∣ 5000066) (hp2 : 5000066 % 64 ≠ 0) (hp3 : 5000066 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000066 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000067 (hp1 : 4 ∣ 5000067) (hp2 : 5000067 % 64 ≠ 0) (hp3 : 5000067 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000067 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000068 (hp1 : 4 ∣ 5000068) (hp2 : 5000068 % 64 ≠ 0) (hp3 : 5000068 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000068 = F u v w x y z :=
  by exact ⟨17, 47, 1, 8, 0, 8, by dsimp only; norm_num⟩
private theorem exists_5000069 (hp1 : 4 ∣ 5000069) (hp2 : 5000069 % 64 ≠ 0) (hp3 : 5000069 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000069 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000070 (hp1 : 4 ∣ 5000070) (hp2 : 5000070 % 64 ≠ 0) (hp3 : 5000070 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000070 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000071 (hp1 : 4 ∣ 5000071) (hp2 : 5000071 % 64 ≠ 0) (hp3 : 5000071 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000071 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000072 (hp1 : 4 ∣ 5000072) (hp2 : 5000072 % 64 ≠ 0) (hp3 : 5000072 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000072 = F u v w x y z :=
  by exact ⟨17, 47, 1, 8, 1, 8, by dsimp only; norm_num⟩
private theorem exists_5000073 (hp1 : 4 ∣ 5000073) (hp2 : 5000073 % 64 ≠ 0) (hp3 : 5000073 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000073 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000074 (hp1 : 4 ∣ 5000074) (hp2 : 5000074 % 64 ≠ 0) (hp3 : 5000074 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000074 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000075 (hp1 : 4 ∣ 5000075) (hp2 : 5000075 % 64 ≠ 0) (hp3 : 5000075 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000075 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000076 (hp1 : 4 ∣ 5000076) (hp2 : 5000076 % 64 ≠ 0) (hp3 : 5000076 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000076 = F u v w x y z :=
  by exact ⟨33, 44, 13, 1, 6, 5, by dsimp only; norm_num⟩
private theorem exists_5000077 (hp1 : 4 ∣ 5000077) (hp2 : 5000077 % 64 ≠ 0) (hp3 : 5000077 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000077 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000078 (hp1 : 4 ∣ 5000078) (hp2 : 5000078 % 64 ≠ 0) (hp3 : 5000078 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000078 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000079 (hp1 : 4 ∣ 5000079) (hp2 : 5000079 % 64 ≠ 0) (hp3 : 5000079 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000079 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000080 (hp1 : 4 ∣ 5000080) (hp2 : 5000080 % 64 ≠ 0) (hp3 : 5000080 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000080 = F u v w x y z :=
  by exact absurd hp3 (by decide)
private theorem exists_5000081 (hp1 : 4 ∣ 5000081) (hp2 : 5000081 % 64 ≠ 0) (hp3 : 5000081 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000081 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000082 (hp1 : 4 ∣ 5000082) (hp2 : 5000082 % 64 ≠ 0) (hp3 : 5000082 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000082 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000083 (hp1 : 4 ∣ 5000083) (hp2 : 5000083 % 64 ≠ 0) (hp3 : 5000083 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000083 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000084 (hp1 : 4 ∣ 5000084) (hp2 : 5000084 % 64 ≠ 0) (hp3 : 5000084 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000084 = F u v w x y z :=
  by exact ⟨17, 47, 3, 10, 6, 4, by dsimp only; norm_num⟩
private theorem exists_5000085 (hp1 : 4 ∣ 5000085) (hp2 : 5000085 % 64 ≠ 0) (hp3 : 5000085 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000085 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000086 (hp1 : 4 ∣ 5000086) (hp2 : 5000086 % 64 ≠ 0) (hp3 : 5000086 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000086 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000087 (hp1 : 4 ∣ 5000087) (hp2 : 5000087 % 64 ≠ 0) (hp3 : 5000087 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000087 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000088 (hp1 : 4 ∣ 5000088) (hp2 : 5000088 % 64 ≠ 0) (hp3 : 5000088 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000088 = F u v w x y z :=
  by exact ⟨7, 47, 3, 14, 5, 2, by dsimp only; norm_num⟩
private theorem exists_5000089 (hp1 : 4 ∣ 5000089) (hp2 : 5000089 % 64 ≠ 0) (hp3 : 5000089 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000089 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000090 (hp1 : 4 ∣ 5000090) (hp2 : 5000090 % 64 ≠ 0) (hp3 : 5000090 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000090 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000091 (hp1 : 4 ∣ 5000091) (hp2 : 5000091 % 64 ≠ 0) (hp3 : 5000091 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000091 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000092 (hp1 : 4 ∣ 5000092) (hp2 : 5000092 % 64 ≠ 0) (hp3 : 5000092 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000092 = F u v w x y z :=
  by exact ⟨18, 47, 1, 1, 4, 7, by dsimp only; norm_num⟩
private theorem exists_5000093 (hp1 : 4 ∣ 5000093) (hp2 : 5000093 % 64 ≠ 0) (hp3 : 5000093 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000093 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000094 (hp1 : 4 ∣ 5000094) (hp2 : 5000094 % 64 ≠ 0) (hp3 : 5000094 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000094 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000095 (hp1 : 4 ∣ 5000095) (hp2 : 5000095 % 64 ≠ 0) (hp3 : 5000095 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000095 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000096 (hp1 : 4 ∣ 5000096) (hp2 : 5000096 % 64 ≠ 0) (hp3 : 5000096 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000096 = F u v w x y z :=
  by exact ⟨14, 47, 1, 9, 11, 5, by dsimp only; norm_num⟩
private theorem exists_5000097 (hp1 : 4 ∣ 5000097) (hp2 : 5000097 % 64 ≠ 0) (hp3 : 5000097 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000097 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000098 (hp1 : 4 ∣ 5000098) (hp2 : 5000098 % 64 ≠ 0) (hp3 : 5000098 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000098 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000099 (hp1 : 4 ∣ 5000099) (hp2 : 5000099 % 64 ≠ 0) (hp3 : 5000099 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000099 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000100 (hp1 : 4 ∣ 5000100) (hp2 : 5000100 % 64 ≠ 0) (hp3 : 5000100 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000100 = F u v w x y z :=
  by exact ⟨12, 47, 10, 9, 0, 10, by dsimp only; norm_num⟩
private theorem exists_5000101 (hp1 : 4 ∣ 5000101) (hp2 : 5000101 % 64 ≠ 0) (hp3 : 5000101 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000101 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000102 (hp1 : 4 ∣ 5000102) (hp2 : 5000102 % 64 ≠ 0) (hp3 : 5000102 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000102 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000103 (hp1 : 4 ∣ 5000103) (hp2 : 5000103 % 64 ≠ 0) (hp3 : 5000103 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000103 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000104 (hp1 : 4 ∣ 5000104) (hp2 : 5000104 % 64 ≠ 0) (hp3 : 5000104 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000104 = F u v w x y z :=
  by exact ⟨12, 47, 10, 9, 1, 10, by dsimp only; norm_num⟩
private theorem exists_5000105 (hp1 : 4 ∣ 5000105) (hp2 : 5000105 % 64 ≠ 0) (hp3 : 5000105 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000105 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000106 (hp1 : 4 ∣ 5000106) (hp2 : 5000106 % 64 ≠ 0) (hp3 : 5000106 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000106 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000107 (hp1 : 4 ∣ 5000107) (hp2 : 5000107 % 64 ≠ 0) (hp3 : 5000107 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000107 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000108 (hp1 : 4 ∣ 5000108) (hp2 : 5000108 % 64 ≠ 0) (hp3 : 5000108 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000108 = F u v w x y z :=
  by exact ⟨17, 47, 10, 0, 5, 7, by dsimp only; norm_num⟩
private theorem exists_5000109 (hp1 : 4 ∣ 5000109) (hp2 : 5000109 % 64 ≠ 0) (hp3 : 5000109 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000109 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000110 (hp1 : 4 ∣ 5000110) (hp2 : 5000110 % 64 ≠ 0) (hp3 : 5000110 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000110 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000111 (hp1 : 4 ∣ 5000111) (hp2 : 5000111 % 64 ≠ 0) (hp3 : 5000111 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000111 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000112 (hp1 : 4 ∣ 5000112) (hp2 : 5000112 % 64 ≠ 0) (hp3 : 5000112 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000112 = F u v w x y z :=
  by exact ⟨26, 46, 12, 2, 8, 6, by dsimp only; norm_num⟩
private theorem exists_5000113 (hp1 : 4 ∣ 5000113) (hp2 : 5000113 % 64 ≠ 0) (hp3 : 5000113 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000113 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000114 (hp1 : 4 ∣ 5000114) (hp2 : 5000114 % 64 ≠ 0) (hp3 : 5000114 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000114 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000115 (hp1 : 4 ∣ 5000115) (hp2 : 5000115 % 64 ≠ 0) (hp3 : 5000115 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000115 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000116 (hp1 : 4 ∣ 5000116) (hp2 : 5000116 % 64 ≠ 0) (hp3 : 5000116 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000116 = F u v w x y z :=
  by exact ⟨18, 47, 8, 7, 2, 0, by dsimp only; norm_num⟩
private theorem exists_5000117 (hp1 : 4 ∣ 5000117) (hp2 : 5000117 % 64 ≠ 0) (hp3 : 5000117 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000117 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000118 (hp1 : 4 ∣ 5000118) (hp2 : 5000118 % 64 ≠ 0) (hp3 : 5000118 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000118 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000119 (hp1 : 4 ∣ 5000119) (hp2 : 5000119 % 64 ≠ 0) (hp3 : 5000119 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000119 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000120 (hp1 : 4 ∣ 5000120) (hp2 : 5000120 % 64 ≠ 0) (hp3 : 5000120 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000120 = F u v w x y z :=
  by exact ⟨17, 47, 10, 2, 8, 3, by dsimp only; norm_num⟩
private theorem exists_5000121 (hp1 : 4 ∣ 5000121) (hp2 : 5000121 % 64 ≠ 0) (hp3 : 5000121 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000121 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000122 (hp1 : 4 ∣ 5000122) (hp2 : 5000122 % 64 ≠ 0) (hp3 : 5000122 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000122 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000123 (hp1 : 4 ∣ 5000123) (hp2 : 5000123 % 64 ≠ 0) (hp3 : 5000123 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000123 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000124 (hp1 : 4 ∣ 5000124) (hp2 : 5000124 % 64 ≠ 0) (hp3 : 5000124 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000124 = F u v w x y z :=
  by exact ⟨30, 45, 1, 13, 2, 5, by dsimp only; norm_num⟩
private theorem exists_5000125 (hp1 : 4 ∣ 5000125) (hp2 : 5000125 % 64 ≠ 0) (hp3 : 5000125 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000125 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000126 (hp1 : 4 ∣ 5000126) (hp2 : 5000126 % 64 ≠ 0) (hp3 : 5000126 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000126 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000127 (hp1 : 4 ∣ 5000127) (hp2 : 5000127 % 64 ≠ 0) (hp3 : 5000127 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000127 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000128 (hp1 : 4 ∣ 5000128) (hp2 : 5000128 % 64 ≠ 0) (hp3 : 5000128 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000128 = F u v w x y z :=
  by exact absurd hp2 (by decide)
private theorem exists_5000129 (hp1 : 4 ∣ 5000129) (hp2 : 5000129 % 64 ≠ 0) (hp3 : 5000129 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000129 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000130 (hp1 : 4 ∣ 5000130) (hp2 : 5000130 % 64 ≠ 0) (hp3 : 5000130 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000130 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000131 (hp1 : 4 ∣ 5000131) (hp2 : 5000131 % 64 ≠ 0) (hp3 : 5000131 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000131 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000132 (hp1 : 4 ∣ 5000132) (hp2 : 5000132 % 64 ≠ 0) (hp3 : 5000132 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000132 = F u v w x y z :=
  by exact ⟨17, 47, 1, 8, 2, 8, by dsimp only; norm_num⟩
private theorem exists_5000133 (hp1 : 4 ∣ 5000133) (hp2 : 5000133 % 64 ≠ 0) (hp3 : 5000133 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000133 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000134 (hp1 : 4 ∣ 5000134) (hp2 : 5000134 % 64 ≠ 0) (hp3 : 5000134 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000134 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000135 (hp1 : 4 ∣ 5000135) (hp2 : 5000135 % 64 ≠ 0) (hp3 : 5000135 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000135 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000136 (hp1 : 4 ∣ 5000136) (hp2 : 5000136 % 64 ≠ 0) (hp3 : 5000136 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000136 = F u v w x y z :=
  by exact ⟨15, 47, 13, 8, 3, 2, by dsimp only; norm_num⟩
private theorem exists_5000137 (hp1 : 4 ∣ 5000137) (hp2 : 5000137 % 64 ≠ 0) (hp3 : 5000137 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000137 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000138 (hp1 : 4 ∣ 5000138) (hp2 : 5000138 % 64 ≠ 0) (hp3 : 5000138 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000138 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000139 (hp1 : 4 ∣ 5000139) (hp2 : 5000139 % 64 ≠ 0) (hp3 : 5000139 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000139 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000140 (hp1 : 4 ∣ 5000140) (hp2 : 5000140 % 64 ≠ 0) (hp3 : 5000140 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000140 = F u v w x y z :=
  by exact ⟨18, 47, 9, 5, 0, 3, by dsimp only; norm_num⟩
private theorem exists_5000141 (hp1 : 4 ∣ 5000141) (hp2 : 5000141 % 64 ≠ 0) (hp3 : 5000141 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000141 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000142 (hp1 : 4 ∣ 5000142) (hp2 : 5000142 % 64 ≠ 0) (hp3 : 5000142 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000142 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000143 (hp1 : 4 ∣ 5000143) (hp2 : 5000143 % 64 ≠ 0) (hp3 : 5000143 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000143 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000144 (hp1 : 4 ∣ 5000144) (hp2 : 5000144 % 64 ≠ 0) (hp3 : 5000144 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000144 = F u v w x y z :=
  by exact absurd hp3 (by decide)
private theorem exists_5000145 (hp1 : 4 ∣ 5000145) (hp2 : 5000145 % 64 ≠ 0) (hp3 : 5000145 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000145 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000146 (hp1 : 4 ∣ 5000146) (hp2 : 5000146 % 64 ≠ 0) (hp3 : 5000146 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000146 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000147 (hp1 : 4 ∣ 5000147) (hp2 : 5000147 % 64 ≠ 0) (hp3 : 5000147 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000147 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000148 (hp1 : 4 ∣ 5000148) (hp2 : 5000148 % 64 ≠ 0) (hp3 : 5000148 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000148 = F u v w x y z :=
  by exact ⟨18, 47, 4, 7, 0, 6, by dsimp only; norm_num⟩
private theorem exists_5000149 (hp1 : 4 ∣ 5000149) (hp2 : 5000149 % 64 ≠ 0) (hp3 : 5000149 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000149 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_5000150 (hp1 : 4 ∣ 5000150) (hp2 : 5000150 % 64 ≠ 0) (hp3 : 5000150 % 64 ≠ 16) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000150 = F u v w x y z :=
  by exact absurd hp1 (by decide)
private theorem exists_block_5000001_5000020 (m : ℕ) (hlo : 5000001 ≤ m) (hhi : m ≤ 5000020) (hp1 : 4 ∣ m) (hp2 : m % 64 ≠ 0) (hp3 : m % 64 ≠ 16) :
    let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z := by
  interval_cases m
  · exact exists_5000001 hp1 hp2 hp3
  · exact exists_5000002 hp1 hp2 hp3
  · exact exists_5000003 hp1 hp2 hp3
  · exact exists_5000004 hp1 hp2 hp3
  · exact exists_5000005 hp1 hp2 hp3
  · exact exists_5000006 hp1 hp2 hp3
  · exact exists_5000007 hp1 hp2 hp3
  · exact exists_5000008 hp1 hp2 hp3
  · exact exists_5000009 hp1 hp2 hp3
  · exact exists_5000010 hp1 hp2 hp3
  · exact exists_5000011 hp1 hp2 hp3
  · exact exists_5000012 hp1 hp2 hp3
  · exact exists_5000013 hp1 hp2 hp3
  · exact exists_5000014 hp1 hp2 hp3
  · exact exists_5000015 hp1 hp2 hp3
  · exact exists_5000016 hp1 hp2 hp3
  · exact exists_5000017 hp1 hp2 hp3
  · exact exists_5000018 hp1 hp2 hp3
  · exact exists_5000019 hp1 hp2 hp3
  · exact exists_5000020 hp1 hp2 hp3
private theorem exists_block_5000021_5000040 (m : ℕ) (hlo : 5000021 ≤ m) (hhi : m ≤ 5000040) (hp1 : 4 ∣ m) (hp2 : m % 64 ≠ 0) (hp3 : m % 64 ≠ 16) :
    let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z := by
  interval_cases m
  · exact exists_5000021 hp1 hp2 hp3
  · exact exists_5000022 hp1 hp2 hp3
  · exact exists_5000023 hp1 hp2 hp3
  · exact exists_5000024 hp1 hp2 hp3
  · exact exists_5000025 hp1 hp2 hp3
  · exact exists_5000026 hp1 hp2 hp3
  · exact exists_5000027 hp1 hp2 hp3
  · exact exists_5000028 hp1 hp2 hp3
  · exact exists_5000029 hp1 hp2 hp3
  · exact exists_5000030 hp1 hp2 hp3
  · exact exists_5000031 hp1 hp2 hp3
  · exact exists_5000032 hp1 hp2 hp3
  · exact exists_5000033 hp1 hp2 hp3
  · exact exists_5000034 hp1 hp2 hp3
  · exact exists_5000035 hp1 hp2 hp3
  · exact exists_5000036 hp1 hp2 hp3
  · exact exists_5000037 hp1 hp2 hp3
  · exact exists_5000038 hp1 hp2 hp3
  · exact exists_5000039 hp1 hp2 hp3
  · exact exists_5000040 hp1 hp2 hp3
private theorem exists_block_5000041_5000060 (m : ℕ) (hlo : 5000041 ≤ m) (hhi : m ≤ 5000060) (hp1 : 4 ∣ m) (hp2 : m % 64 ≠ 0) (hp3 : m % 64 ≠ 16) :
    let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z := by
  interval_cases m
  · exact exists_5000041 hp1 hp2 hp3
  · exact exists_5000042 hp1 hp2 hp3
  · exact exists_5000043 hp1 hp2 hp3
  · exact exists_5000044 hp1 hp2 hp3
  · exact exists_5000045 hp1 hp2 hp3
  · exact exists_5000046 hp1 hp2 hp3
  · exact exists_5000047 hp1 hp2 hp3
  · exact exists_5000048 hp1 hp2 hp3
  · exact exists_5000049 hp1 hp2 hp3
  · exact exists_5000050 hp1 hp2 hp3
  · exact exists_5000051 hp1 hp2 hp3
  · exact exists_5000052 hp1 hp2 hp3
  · exact exists_5000053 hp1 hp2 hp3
  · exact exists_5000054 hp1 hp2 hp3
  · exact exists_5000055 hp1 hp2 hp3
  · exact exists_5000056 hp1 hp2 hp3
  · exact exists_5000057 hp1 hp2 hp3
  · exact exists_5000058 hp1 hp2 hp3
  · exact exists_5000059 hp1 hp2 hp3
  · exact exists_5000060 hp1 hp2 hp3
private theorem exists_block_5000061_5000080 (m : ℕ) (hlo : 5000061 ≤ m) (hhi : m ≤ 5000080) (hp1 : 4 ∣ m) (hp2 : m % 64 ≠ 0) (hp3 : m % 64 ≠ 16) :
    let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z := by
  interval_cases m
  · exact exists_5000061 hp1 hp2 hp3
  · exact exists_5000062 hp1 hp2 hp3
  · exact exists_5000063 hp1 hp2 hp3
  · exact exists_5000064 hp1 hp2 hp3
  · exact exists_5000065 hp1 hp2 hp3
  · exact exists_5000066 hp1 hp2 hp3
  · exact exists_5000067 hp1 hp2 hp3
  · exact exists_5000068 hp1 hp2 hp3
  · exact exists_5000069 hp1 hp2 hp3
  · exact exists_5000070 hp1 hp2 hp3
  · exact exists_5000071 hp1 hp2 hp3
  · exact exists_5000072 hp1 hp2 hp3
  · exact exists_5000073 hp1 hp2 hp3
  · exact exists_5000074 hp1 hp2 hp3
  · exact exists_5000075 hp1 hp2 hp3
  · exact exists_5000076 hp1 hp2 hp3
  · exact exists_5000077 hp1 hp2 hp3
  · exact exists_5000078 hp1 hp2 hp3
  · exact exists_5000079 hp1 hp2 hp3
  · exact exists_5000080 hp1 hp2 hp3
private theorem exists_block_5000081_5000100 (m : ℕ) (hlo : 5000081 ≤ m) (hhi : m ≤ 5000100) (hp1 : 4 ∣ m) (hp2 : m % 64 ≠ 0) (hp3 : m % 64 ≠ 16) :
    let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z := by
  interval_cases m
  · exact exists_5000081 hp1 hp2 hp3
  · exact exists_5000082 hp1 hp2 hp3
  · exact exists_5000083 hp1 hp2 hp3
  · exact exists_5000084 hp1 hp2 hp3
  · exact exists_5000085 hp1 hp2 hp3
  · exact exists_5000086 hp1 hp2 hp3
  · exact exists_5000087 hp1 hp2 hp3
  · exact exists_5000088 hp1 hp2 hp3
  · exact exists_5000089 hp1 hp2 hp3
  · exact exists_5000090 hp1 hp2 hp3
  · exact exists_5000091 hp1 hp2 hp3
  · exact exists_5000092 hp1 hp2 hp3
  · exact exists_5000093 hp1 hp2 hp3
  · exact exists_5000094 hp1 hp2 hp3
  · exact exists_5000095 hp1 hp2 hp3
  · exact exists_5000096 hp1 hp2 hp3
  · exact exists_5000097 hp1 hp2 hp3
  · exact exists_5000098 hp1 hp2 hp3
  · exact exists_5000099 hp1 hp2 hp3
  · exact exists_5000100 hp1 hp2 hp3
private theorem exists_block_5000101_5000120 (m : ℕ) (hlo : 5000101 ≤ m) (hhi : m ≤ 5000120) (hp1 : 4 ∣ m) (hp2 : m % 64 ≠ 0) (hp3 : m % 64 ≠ 16) :
    let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z := by
  interval_cases m
  · exact exists_5000101 hp1 hp2 hp3
  · exact exists_5000102 hp1 hp2 hp3
  · exact exists_5000103 hp1 hp2 hp3
  · exact exists_5000104 hp1 hp2 hp3
  · exact exists_5000105 hp1 hp2 hp3
  · exact exists_5000106 hp1 hp2 hp3
  · exact exists_5000107 hp1 hp2 hp3
  · exact exists_5000108 hp1 hp2 hp3
  · exact exists_5000109 hp1 hp2 hp3
  · exact exists_5000110 hp1 hp2 hp3
  · exact exists_5000111 hp1 hp2 hp3
  · exact exists_5000112 hp1 hp2 hp3
  · exact exists_5000113 hp1 hp2 hp3
  · exact exists_5000114 hp1 hp2 hp3
  · exact exists_5000115 hp1 hp2 hp3
  · exact exists_5000116 hp1 hp2 hp3
  · exact exists_5000117 hp1 hp2 hp3
  · exact exists_5000118 hp1 hp2 hp3
  · exact exists_5000119 hp1 hp2 hp3
  · exact exists_5000120 hp1 hp2 hp3
private theorem exists_block_5000121_5000140 (m : ℕ) (hlo : 5000121 ≤ m) (hhi : m ≤ 5000140) (hp1 : 4 ∣ m) (hp2 : m % 64 ≠ 0) (hp3 : m % 64 ≠ 16) :
    let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z := by
  interval_cases m
  · exact exists_5000121 hp1 hp2 hp3
  · exact exists_5000122 hp1 hp2 hp3
  · exact exists_5000123 hp1 hp2 hp3
  · exact exists_5000124 hp1 hp2 hp3
  · exact exists_5000125 hp1 hp2 hp3
  · exact exists_5000126 hp1 hp2 hp3
  · exact exists_5000127 hp1 hp2 hp3
  · exact exists_5000128 hp1 hp2 hp3
  · exact exists_5000129 hp1 hp2 hp3
  · exact exists_5000130 hp1 hp2 hp3
  · exact exists_5000131 hp1 hp2 hp3
  · exact exists_5000132 hp1 hp2 hp3
  · exact exists_5000133 hp1 hp2 hp3
  · exact exists_5000134 hp1 hp2 hp3
  · exact exists_5000135 hp1 hp2 hp3
  · exact exists_5000136 hp1 hp2 hp3
  · exact exists_5000137 hp1 hp2 hp3
  · exact exists_5000138 hp1 hp2 hp3
  · exact exists_5000139 hp1 hp2 hp3
  · exact exists_5000140 hp1 hp2 hp3
private theorem exists_block_5000141_5000150 (m : ℕ) (hlo : 5000141 ≤ m) (hhi : m ≤ 5000150) (hp1 : 4 ∣ m) (hp2 : m % 64 ≠ 0) (hp3 : m % 64 ≠ 16) :
    let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z := by
  interval_cases m
  · exact exists_5000141 hp1 hp2 hp3
  · exact exists_5000142 hp1 hp2 hp3
  · exact exists_5000143 hp1 hp2 hp3
  · exact exists_5000144 hp1 hp2 hp3
  · exact exists_5000145 hp1 hp2 hp3
  · exact exists_5000146 hp1 hp2 hp3
  · exact exists_5000147 hp1 hp2 hp3
  · exact exists_5000148 hp1 hp2 hp3
  · exact exists_5000149 hp1 hp2 hp3
  · exact exists_5000150 hp1 hp2 hp3

private theorem exists_of_range (m : ℕ) (hn : 5000000 < m) (hN : m ≤ 5000150) (hp1 : 4 ∣ m) (hp2 : m % 64 ≠ 0) (hp3 : m % 64 ≠ 16) :
    let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z := by
  rcases Nat.lt_or_ge m 5000021 with h5000021 | h5000021
  · exact exists_block_5000001_5000020 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h5000021) hp1 hp2 hp3
  rcases Nat.lt_or_ge m 5000041 with h5000041 | h5000041
  · exact exists_block_5000021_5000040 m h5000021 (Nat.lt_succ_iff.mp h5000041) hp1 hp2 hp3
  rcases Nat.lt_or_ge m 5000061 with h5000061 | h5000061
  · exact exists_block_5000041_5000060 m h5000041 (Nat.lt_succ_iff.mp h5000061) hp1 hp2 hp3
  rcases Nat.lt_or_ge m 5000081 with h5000081 | h5000081
  · exact exists_block_5000061_5000080 m h5000061 (Nat.lt_succ_iff.mp h5000081) hp1 hp2 hp3
  rcases Nat.lt_or_ge m 5000101 with h5000101 | h5000101
  · exact exists_block_5000081_5000100 m h5000081 (Nat.lt_succ_iff.mp h5000101) hp1 hp2 hp3
  rcases Nat.lt_or_ge m 5000121 with h5000121 | h5000121
  · exact exists_block_5000101_5000120 m h5000101 (Nat.lt_succ_iff.mp h5000121) hp1 hp2 hp3
  rcases Nat.lt_or_ge m 5000141 with h5000141 | h5000141
  · exact exists_block_5000121_5000140 m h5000121 (Nat.lt_succ_iff.mp h5000141) hp1 hp2 hp3
  exact exists_block_5000141_5000150 m h5000141 hN hp1 hp2 hp3

def H1 : Prop :=
  ∀ m : ℕ, 5000000 < m → m ≤ 5000150 → 4 ∣ m → m % 64 ≠ 0 → m % 64 ≠ 16 → let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z

def H2 : Prop :=
  ∀ m : ℕ, 5000150 < m → 4 ∣ m → m % 64 ≠ 0 → m % 64 ≠ 16 → let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z

theorem H1_holds : H1 := by
  intro m hn hN hp1 hp2 hp3
  exact exists_of_range m hn hN hp1 hp2 hp3

theorem main : H1 → H2 → OMA.R_oeis_a267861_R1_H2_R1.H4 := by
  intro h1 h2 m hn hp1 hp2 hp3
  rcases Nat.lt_or_ge 5000150 m with h | h
  · exact h2 m h hp1 hp2 hp3
  · exact h1 m hn h hp1 hp2 hp3

end OMA.R_oeis_a267861_R1_H2_R1_H4_R1
