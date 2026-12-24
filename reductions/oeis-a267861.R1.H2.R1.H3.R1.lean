import OMAReductions.R_oeis_a267861_R1_H2_R1
import Mathlib

/-
  Every m with 5000000 < m ≤ 5000150 and m % 4 = 1 is represented by u^4 + v^4 + 2w^4 + 3x^4 + 4y^4 + 6z^4, by explicit witnesses.
  The leftover is every such m > 5000150.
-/

namespace OMA.R_oeis_a267861_R1_H2_R1_H3_R1

private theorem exists_5000001 (hp : 5000001 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000001 = F u v w x y z :=
  by exact ⟨37, 42, 8, 4, 6, 0, by dsimp only; norm_num⟩
private theorem exists_5000002 (hp : 5000002 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000002 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000003 (hp : 5000003 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000003 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000004 (hp : 5000004 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000004 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000005 (hp : 5000005 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000005 = F u v w x y z :=
  by exact ⟨37, 42, 0, 8, 3, 4, by dsimp only; norm_num⟩
private theorem exists_5000006 (hp : 5000006 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000006 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000007 (hp : 5000007 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000007 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000008 (hp : 5000008 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000008 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000009 (hp : 5000009 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000009 = F u v w x y z :=
  by exact ⟨37, 42, 9, 0, 4, 1, by dsimp only; norm_num⟩
private theorem exists_5000010 (hp : 5000010 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000010 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000011 (hp : 5000011 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000011 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000012 (hp : 5000012 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000012 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000013 (hp : 5000013 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000013 = F u v w x y z :=
  by exact ⟨26, 46, 12, 7, 5, 7, by dsimp only; norm_num⟩
private theorem exists_5000014 (hp : 5000014 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000014 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000015 (hp : 5000015 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000015 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000016 (hp : 5000016 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000016 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000017 (hp : 5000017 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000017 = F u v w x y z :=
  by exact ⟨18, 47, 4, 8, 4, 4, by dsimp only; norm_num⟩
private theorem exists_5000018 (hp : 5000018 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000018 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000019 (hp : 5000019 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000019 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000020 (hp : 5000020 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000020 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000021 (hp : 5000021 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000021 = F u v w x y z :=
  by exact ⟨37, 42, 0, 6, 5, 6, by dsimp only; norm_num⟩
private theorem exists_5000022 (hp : 5000022 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000022 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000023 (hp : 5000023 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000023 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000024 (hp : 5000024 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000024 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000025 (hp : 5000025 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000025 = F u v w x y z :=
  by exact ⟨9, 47, 10, 13, 3, 6, by dsimp only; norm_num⟩
private theorem exists_5000026 (hp : 5000026 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000026 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000027 (hp : 5000027 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000027 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000028 (hp : 5000028 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000028 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000029 (hp : 5000029 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000029 = F u v w x y z :=
  by exact ⟨18, 47, 5, 4, 7, 5, by dsimp only; norm_num⟩
private theorem exists_5000030 (hp : 5000030 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000030 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000031 (hp : 5000031 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000031 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000032 (hp : 5000032 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000032 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000033 (hp : 5000033 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000033 = F u v w x y z :=
  by exact ⟨35, 43, 9, 5, 9, 9, by dsimp only; norm_num⟩
private theorem exists_5000034 (hp : 5000034 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000034 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000035 (hp : 5000035 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000035 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000036 (hp : 5000036 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000036 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000037 (hp : 5000037 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000037 = F u v w x y z :=
  by exact ⟨37, 42, 2, 8, 3, 4, by dsimp only; norm_num⟩
private theorem exists_5000038 (hp : 5000038 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000038 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000039 (hp : 5000039 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000039 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000040 (hp : 5000040 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000040 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000041 (hp : 5000041 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000041 = F u v w x y z :=
  by exact ⟨33, 44, 1, 12, 2, 5, by dsimp only; norm_num⟩
private theorem exists_5000042 (hp : 5000042 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000042 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000043 (hp : 5000043 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000043 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000044 (hp : 5000044 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000044 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000045 (hp : 5000045 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000045 = F u v w x y z :=
  by exact ⟨26, 46, 0, 1, 9, 9, by dsimp only; norm_num⟩
private theorem exists_5000046 (hp : 5000046 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000046 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000047 (hp : 5000047 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000047 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000048 (hp : 5000048 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000048 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000049 (hp : 5000049 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000049 = F u v w x y z :=
  by exact ⟨30, 45, 6, 6, 12, 0, by dsimp only; norm_num⟩
private theorem exists_5000050 (hp : 5000050 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000050 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000051 (hp : 5000051 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000051 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000052 (hp : 5000052 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000052 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000053 (hp : 5000053 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000053 = F u v w x y z :=
  by exact ⟨37, 42, 2, 6, 5, 6, by dsimp only; norm_num⟩
private theorem exists_5000054 (hp : 5000054 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000054 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000055 (hp : 5000055 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000055 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000056 (hp : 5000056 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000056 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000057 (hp : 5000057 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000057 = F u v w x y z :=
  by exact ⟨37, 42, 9, 2, 4, 1, by dsimp only; norm_num⟩
private theorem exists_5000058 (hp : 5000058 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000058 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000059 (hp : 5000059 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000059 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000060 (hp : 5000060 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000060 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000061 (hp : 5000061 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000061 = F u v w x y z :=
  by exact ⟨10, 47, 3, 8, 11, 9, by dsimp only; norm_num⟩
private theorem exists_5000062 (hp : 5000062 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000062 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000063 (hp : 5000063 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000063 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000064 (hp : 5000064 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000064 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000065 (hp : 5000065 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000065 = F u v w x y z :=
  by exact ⟨33, 44, 12, 0, 0, 8, by dsimp only; norm_num⟩
private theorem exists_5000066 (hp : 5000066 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000066 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000067 (hp : 5000067 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000067 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000068 (hp : 5000068 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000068 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000069 (hp : 5000069 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000069 = F u v w x y z :=
  by exact ⟨33, 44, 12, 0, 1, 8, by dsimp only; norm_num⟩
private theorem exists_5000070 (hp : 5000070 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000070 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000071 (hp : 5000071 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000071 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000072 (hp : 5000072 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000072 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000073 (hp : 5000073 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000073 = F u v w x y z :=
  by exact ⟨17, 47, 6, 7, 5, 8, by dsimp only; norm_num⟩
private theorem exists_5000074 (hp : 5000074 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000074 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000075 (hp : 5000075 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000075 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000076 (hp : 5000076 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000076 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000077 (hp : 5000077 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000077 = F u v w x y z :=
  by exact ⟨37, 42, 9, 4, 3, 1, by dsimp only; norm_num⟩
private theorem exists_5000078 (hp : 5000078 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000078 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000079 (hp : 5000079 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000079 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000080 (hp : 5000080 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000080 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000081 (hp : 5000081 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000081 = F u v w x y z :=
  by exact ⟨17, 47, 9, 9, 3, 5, by dsimp only; norm_num⟩
private theorem exists_5000082 (hp : 5000082 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000082 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000083 (hp : 5000083 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000083 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000084 (hp : 5000084 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000084 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000085 (hp : 5000085 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000085 = F u v w x y z :=
  by exact ⟨32, 44, 15, 13, 8, 2, by dsimp only; norm_num⟩
private theorem exists_5000086 (hp : 5000086 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000086 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000087 (hp : 5000087 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000087 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000088 (hp : 5000088 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000088 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000089 (hp : 5000089 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000089 = F u v w x y z :=
  by exact ⟨18, 47, 1, 0, 4, 7, by dsimp only; norm_num⟩
private theorem exists_5000090 (hp : 5000090 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000090 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000091 (hp : 5000091 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000091 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000092 (hp : 5000092 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000092 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000093 (hp : 5000093 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000093 = F u v w x y z :=
  by exact ⟨18, 47, 3, 8, 5, 3, by dsimp only; norm_num⟩
private theorem exists_5000094 (hp : 5000094 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000094 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000095 (hp : 5000095 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000095 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000096 (hp : 5000096 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000096 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000097 (hp : 5000097 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000097 = F u v w x y z :=
  by exact ⟨37, 42, 4, 4, 6, 6, by dsimp only; norm_num⟩
private theorem exists_5000098 (hp : 5000098 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000098 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000099 (hp : 5000099 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000099 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000100 (hp : 5000100 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000100 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000101 (hp : 5000101 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000101 = F u v w x y z :=
  by exact ⟨15, 47, 6, 7, 0, 10, by dsimp only; norm_num⟩
private theorem exists_5000102 (hp : 5000102 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000102 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000103 (hp : 5000103 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000103 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000104 (hp : 5000104 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000104 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000105 (hp : 5000105 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000105 = F u v w x y z :=
  by exact ⟨17, 47, 10, 7, 7, 2, by dsimp only; norm_num⟩
private theorem exists_5000106 (hp : 5000106 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000106 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000107 (hp : 5000107 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000107 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000108 (hp : 5000108 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000108 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000109 (hp : 5000109 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000109 = F u v w x y z :=
  by exact ⟨38, 41, 3, 10, 11, 3, by dsimp only; norm_num⟩
private theorem exists_5000110 (hp : 5000110 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000110 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000111 (hp : 5000111 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000111 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000112 (hp : 5000112 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000112 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000113 (hp : 5000113 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000113 = F u v w x y z :=
  by exact ⟨37, 42, 6, 6, 0, 6, by dsimp only; norm_num⟩
private theorem exists_5000114 (hp : 5000114 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000114 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000115 (hp : 5000115 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000115 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000116 (hp : 5000116 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000116 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000117 (hp : 5000117 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000117 = F u v w x y z :=
  by exact ⟨37, 42, 6, 6, 1, 6, by dsimp only; norm_num⟩
private theorem exists_5000118 (hp : 5000118 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000118 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000119 (hp : 5000119 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000119 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000120 (hp : 5000120 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000120 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000121 (hp : 5000121 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000121 = F u v w x y z :=
  by exact ⟨33, 44, 13, 2, 6, 5, by dsimp only; norm_num⟩
private theorem exists_5000122 (hp : 5000122 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000122 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000123 (hp : 5000123 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000123 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000124 (hp : 5000124 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000124 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000125 (hp : 5000125 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000125 = F u v w x y z :=
  by exact ⟨13, 47, 5, 7, 12, 3, by dsimp only; norm_num⟩
private theorem exists_5000126 (hp : 5000126 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000126 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000127 (hp : 5000127 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000127 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000128 (hp : 5000128 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000128 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000129 (hp : 5000129 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000129 = F u v w x y z :=
  by exact ⟨33, 44, 12, 0, 2, 8, by dsimp only; norm_num⟩
private theorem exists_5000130 (hp : 5000130 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000130 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000131 (hp : 5000131 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000131 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000132 (hp : 5000132 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000132 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000133 (hp : 5000133 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000133 = F u v w x y z :=
  by exact ⟨35, 43, 0, 9, 4, 10, by dsimp only; norm_num⟩
private theorem exists_5000134 (hp : 5000134 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000134 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000135 (hp : 5000135 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000135 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000136 (hp : 5000136 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000136 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000137 (hp : 5000137 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000137 = F u v w x y z :=
  by exact ⟨18, 47, 1, 2, 4, 7, by dsimp only; norm_num⟩
private theorem exists_5000138 (hp : 5000138 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000138 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000139 (hp : 5000139 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000139 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000140 (hp : 5000140 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000140 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000141 (hp : 5000141 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000141 = F u v w x y z :=
  by exact ⟨37, 42, 3, 4, 7, 5, by dsimp only; norm_num⟩
private theorem exists_5000142 (hp : 5000142 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000142 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000143 (hp : 5000143 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000143 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000144 (hp : 5000144 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000144 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000145 (hp : 5000145 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000145 = F u v w x y z :=
  by exact ⟨38, 41, 12, 0, 10, 6, by dsimp only; norm_num⟩
private theorem exists_5000146 (hp : 5000146 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000146 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000147 (hp : 5000147 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000147 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000148 (hp : 5000148 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000148 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_5000149 (hp : 5000149 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000149 = F u v w x y z :=
  by exact ⟨16, 47, 2, 10, 3, 8, by dsimp only; norm_num⟩
private theorem exists_5000150 (hp : 5000150 % 4 = 1) : let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, 5000150 = F u v w x y z :=
  by exact absurd hp (by decide)
private theorem exists_block_5000001_5000020 (m : ℕ) (hlo : 5000001 ≤ m) (hhi : m ≤ 5000020) (hp : m % 4 = 1) :
    let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z := by
  interval_cases m
  · exact exists_5000001 hp
  · exact exists_5000002 hp
  · exact exists_5000003 hp
  · exact exists_5000004 hp
  · exact exists_5000005 hp
  · exact exists_5000006 hp
  · exact exists_5000007 hp
  · exact exists_5000008 hp
  · exact exists_5000009 hp
  · exact exists_5000010 hp
  · exact exists_5000011 hp
  · exact exists_5000012 hp
  · exact exists_5000013 hp
  · exact exists_5000014 hp
  · exact exists_5000015 hp
  · exact exists_5000016 hp
  · exact exists_5000017 hp
  · exact exists_5000018 hp
  · exact exists_5000019 hp
  · exact exists_5000020 hp
private theorem exists_block_5000021_5000040 (m : ℕ) (hlo : 5000021 ≤ m) (hhi : m ≤ 5000040) (hp : m % 4 = 1) :
    let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z := by
  interval_cases m
  · exact exists_5000021 hp
  · exact exists_5000022 hp
  · exact exists_5000023 hp
  · exact exists_5000024 hp
  · exact exists_5000025 hp
  · exact exists_5000026 hp
  · exact exists_5000027 hp
  · exact exists_5000028 hp
  · exact exists_5000029 hp
  · exact exists_5000030 hp
  · exact exists_5000031 hp
  · exact exists_5000032 hp
  · exact exists_5000033 hp
  · exact exists_5000034 hp
  · exact exists_5000035 hp
  · exact exists_5000036 hp
  · exact exists_5000037 hp
  · exact exists_5000038 hp
  · exact exists_5000039 hp
  · exact exists_5000040 hp
private theorem exists_block_5000041_5000060 (m : ℕ) (hlo : 5000041 ≤ m) (hhi : m ≤ 5000060) (hp : m % 4 = 1) :
    let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z := by
  interval_cases m
  · exact exists_5000041 hp
  · exact exists_5000042 hp
  · exact exists_5000043 hp
  · exact exists_5000044 hp
  · exact exists_5000045 hp
  · exact exists_5000046 hp
  · exact exists_5000047 hp
  · exact exists_5000048 hp
  · exact exists_5000049 hp
  · exact exists_5000050 hp
  · exact exists_5000051 hp
  · exact exists_5000052 hp
  · exact exists_5000053 hp
  · exact exists_5000054 hp
  · exact exists_5000055 hp
  · exact exists_5000056 hp
  · exact exists_5000057 hp
  · exact exists_5000058 hp
  · exact exists_5000059 hp
  · exact exists_5000060 hp
private theorem exists_block_5000061_5000080 (m : ℕ) (hlo : 5000061 ≤ m) (hhi : m ≤ 5000080) (hp : m % 4 = 1) :
    let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z := by
  interval_cases m
  · exact exists_5000061 hp
  · exact exists_5000062 hp
  · exact exists_5000063 hp
  · exact exists_5000064 hp
  · exact exists_5000065 hp
  · exact exists_5000066 hp
  · exact exists_5000067 hp
  · exact exists_5000068 hp
  · exact exists_5000069 hp
  · exact exists_5000070 hp
  · exact exists_5000071 hp
  · exact exists_5000072 hp
  · exact exists_5000073 hp
  · exact exists_5000074 hp
  · exact exists_5000075 hp
  · exact exists_5000076 hp
  · exact exists_5000077 hp
  · exact exists_5000078 hp
  · exact exists_5000079 hp
  · exact exists_5000080 hp
private theorem exists_block_5000081_5000100 (m : ℕ) (hlo : 5000081 ≤ m) (hhi : m ≤ 5000100) (hp : m % 4 = 1) :
    let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z := by
  interval_cases m
  · exact exists_5000081 hp
  · exact exists_5000082 hp
  · exact exists_5000083 hp
  · exact exists_5000084 hp
  · exact exists_5000085 hp
  · exact exists_5000086 hp
  · exact exists_5000087 hp
  · exact exists_5000088 hp
  · exact exists_5000089 hp
  · exact exists_5000090 hp
  · exact exists_5000091 hp
  · exact exists_5000092 hp
  · exact exists_5000093 hp
  · exact exists_5000094 hp
  · exact exists_5000095 hp
  · exact exists_5000096 hp
  · exact exists_5000097 hp
  · exact exists_5000098 hp
  · exact exists_5000099 hp
  · exact exists_5000100 hp
private theorem exists_block_5000101_5000120 (m : ℕ) (hlo : 5000101 ≤ m) (hhi : m ≤ 5000120) (hp : m % 4 = 1) :
    let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z := by
  interval_cases m
  · exact exists_5000101 hp
  · exact exists_5000102 hp
  · exact exists_5000103 hp
  · exact exists_5000104 hp
  · exact exists_5000105 hp
  · exact exists_5000106 hp
  · exact exists_5000107 hp
  · exact exists_5000108 hp
  · exact exists_5000109 hp
  · exact exists_5000110 hp
  · exact exists_5000111 hp
  · exact exists_5000112 hp
  · exact exists_5000113 hp
  · exact exists_5000114 hp
  · exact exists_5000115 hp
  · exact exists_5000116 hp
  · exact exists_5000117 hp
  · exact exists_5000118 hp
  · exact exists_5000119 hp
  · exact exists_5000120 hp
private theorem exists_block_5000121_5000140 (m : ℕ) (hlo : 5000121 ≤ m) (hhi : m ≤ 5000140) (hp : m % 4 = 1) :
    let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z := by
  interval_cases m
  · exact exists_5000121 hp
  · exact exists_5000122 hp
  · exact exists_5000123 hp
  · exact exists_5000124 hp
  · exact exists_5000125 hp
  · exact exists_5000126 hp
  · exact exists_5000127 hp
  · exact exists_5000128 hp
  · exact exists_5000129 hp
  · exact exists_5000130 hp
  · exact exists_5000131 hp
  · exact exists_5000132 hp
  · exact exists_5000133 hp
  · exact exists_5000134 hp
  · exact exists_5000135 hp
  · exact exists_5000136 hp
  · exact exists_5000137 hp
  · exact exists_5000138 hp
  · exact exists_5000139 hp
  · exact exists_5000140 hp
private theorem exists_block_5000141_5000150 (m : ℕ) (hlo : 5000141 ≤ m) (hhi : m ≤ 5000150) (hp : m % 4 = 1) :
    let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z := by
  interval_cases m
  · exact exists_5000141 hp
  · exact exists_5000142 hp
  · exact exists_5000143 hp
  · exact exists_5000144 hp
  · exact exists_5000145 hp
  · exact exists_5000146 hp
  · exact exists_5000147 hp
  · exact exists_5000148 hp
  · exact exists_5000149 hp
  · exact exists_5000150 hp

private theorem exists_of_range (m : ℕ) (hn : 5000000 < m) (hN : m ≤ 5000150) (hp : m % 4 = 1) :
    let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z := by
  rcases Nat.lt_or_ge m 5000021 with h5000021 | h5000021
  · exact exists_block_5000001_5000020 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h5000021) hp
  rcases Nat.lt_or_ge m 5000041 with h5000041 | h5000041
  · exact exists_block_5000021_5000040 m h5000021 (Nat.lt_succ_iff.mp h5000041) hp
  rcases Nat.lt_or_ge m 5000061 with h5000061 | h5000061
  · exact exists_block_5000041_5000060 m h5000041 (Nat.lt_succ_iff.mp h5000061) hp
  rcases Nat.lt_or_ge m 5000081 with h5000081 | h5000081
  · exact exists_block_5000061_5000080 m h5000061 (Nat.lt_succ_iff.mp h5000081) hp
  rcases Nat.lt_or_ge m 5000101 with h5000101 | h5000101
  · exact exists_block_5000081_5000100 m h5000081 (Nat.lt_succ_iff.mp h5000101) hp
  rcases Nat.lt_or_ge m 5000121 with h5000121 | h5000121
  · exact exists_block_5000101_5000120 m h5000101 (Nat.lt_succ_iff.mp h5000121) hp
  rcases Nat.lt_or_ge m 5000141 with h5000141 | h5000141
  · exact exists_block_5000121_5000140 m h5000121 (Nat.lt_succ_iff.mp h5000141) hp
  exact exists_block_5000141_5000150 m h5000141 hN hp

def H1 : Prop :=
  ∀ m : ℕ, 5000000 < m → m ≤ 5000150 → m % 4 = 1 → let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z

def H2 : Prop :=
  ∀ m : ℕ, 5000150 < m → m % 4 = 1 → let F := fun u v w x y z : ℕ => u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4
    ∃ u v w x y z : ℕ, m = F u v w x y z

theorem H1_holds : H1 := by
  intro m hn hN hp
  exact exists_of_range m hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a267861_R1_H2_R1.H3 := by
  intro h1 h2 m hn hp
  rcases Nat.lt_or_ge 5000150 m with h | h
  · exact h2 m h hp
  · exact h1 m hn h hp

end OMA.R_oeis_a267861_R1_H2_R1_H3_R1
