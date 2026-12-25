import OMAReductions.R_oeis_a273875_R2
import Mathlib

/-
  Every m ≤ 150 with 2 ∣ m and ¬ 8 ∣ m satisfies the claim H2 of oeis-a273875.R2, by explicit witnesses.
  The leftover is every such m > 150.
-/

namespace OMA.R_oeis_a273875_R2_H2_R1

private theorem exists_1 (hp1 : 2 ∣ 1) (hp2 : ¬ 8 ∣ 1) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (1:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_2 (hp1 : 2 ∣ 2) (hp2 : ¬ 8 ∣ 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (2:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨1, 1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3 (hp1 : 2 ∣ 3) (hp2 : ¬ 8 ∣ 3) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (3:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_4 (hp1 : 2 ∣ 4) (hp2 : ¬ 8 ∣ 4) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (4:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 2, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 (hp1 : 2 ∣ 5) (hp2 : ¬ 8 ∣ 5) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (5:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_6 (hp1 : 2 ∣ 6) (hp2 : ¬ 8 ∣ 6) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (6:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨1, 1, 2, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 (hp1 : 2 ∣ 7) (hp2 : ¬ 8 ∣ 7) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (7:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_8 (hp1 : 2 ∣ 8) (hp2 : ¬ 8 ∣ 8) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (8:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd (by decide) hp2
private theorem exists_9 (hp1 : 2 ∣ 9) (hp2 : ¬ 8 ∣ 9) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (9:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_10 (hp1 : 2 ∣ 10) (hp2 : ¬ 8 ∣ 10) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (10:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨1, 2, (-2), 1, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 (hp1 : 2 ∣ 11) (hp2 : ¬ 8 ∣ 11) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (11:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_12 (hp1 : 2 ∣ 12) (hp2 : ¬ 8 ∣ 12) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (12:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨2, 2, 0, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (hp1 : 2 ∣ 13) (hp2 : ¬ 8 ∣ 13) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (13:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_14 (hp1 : 2 ∣ 14) (hp2 : ¬ 8 ∣ 14) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (14:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 2, (-1), 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (hp1 : 2 ∣ 15) (hp2 : ¬ 8 ∣ 15) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (15:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_16 (hp1 : 2 ∣ 16) (hp2 : ¬ 8 ∣ 16) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (16:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd (by decide) hp2
private theorem exists_17 (hp1 : 2 ∣ 17) (hp2 : ¬ 8 ∣ 17) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (17:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_18 (hp1 : 2 ∣ 18) (hp2 : ¬ 8 ∣ 18) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (18:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 1, (-4), (-1), 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (hp1 : 2 ∣ 19) (hp2 : ¬ 8 ∣ 19) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (19:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_20 (hp1 : 2 ∣ 20) (hp2 : ¬ 8 ∣ 20) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (20:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨2, 4, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (hp1 : 2 ∣ 21) (hp2 : ¬ 8 ∣ 21) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (21:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_22 (hp1 : 2 ∣ 22) (hp2 : ¬ 8 ∣ 22) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (22:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 2, (-3), 3, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 (hp1 : 2 ∣ 23) (hp2 : ¬ 8 ∣ 23) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (23:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_24 (hp1 : 2 ∣ 24) (hp2 : ¬ 8 ∣ 24) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (24:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd (by decide) hp2
private theorem exists_25 (hp1 : 2 ∣ 25) (hp2 : ¬ 8 ∣ 25) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (25:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_26 (hp1 : 2 ∣ 26) (hp2 : ¬ 8 ∣ 26) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (26:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨1, 5, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (hp1 : 2 ∣ 27) (hp2 : ¬ 8 ∣ 27) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (27:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_28 (hp1 : 2 ∣ 28) (hp2 : ¬ 8 ∣ 28) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (28:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨2, 4, (-2), 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (hp1 : 2 ∣ 29) (hp2 : ¬ 8 ∣ 29) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (29:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_30 (hp1 : 2 ∣ 30) (hp2 : ¬ 8 ∣ 30) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (30:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨1, 2, (-3), 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 (hp1 : 2 ∣ 31) (hp2 : ¬ 8 ∣ 31) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (31:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_32 (hp1 : 2 ∣ 32) (hp2 : ¬ 8 ∣ 32) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (32:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd (by decide) hp2
private theorem exists_33 (hp1 : 2 ∣ 33) (hp2 : ¬ 8 ∣ 33) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (33:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_34 (hp1 : 2 ∣ 34) (hp2 : ¬ 8 ∣ 34) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (34:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 3, (-4), 3, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (hp1 : 2 ∣ 35) (hp2 : ¬ 8 ∣ 35) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (35:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_36 (hp1 : 2 ∣ 36) (hp2 : ¬ 8 ∣ 36) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (36:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 4, (-4), 2, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (hp1 : 2 ∣ 37) (hp2 : ¬ 8 ∣ 37) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (37:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_38 (hp1 : 2 ∣ 38) (hp2 : ¬ 8 ∣ 38) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (38:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 1, (-6), (-1), 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (hp1 : 2 ∣ 39) (hp2 : ¬ 8 ∣ 39) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (39:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_40 (hp1 : 2 ∣ 40) (hp2 : ¬ 8 ∣ 40) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (40:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd (by decide) hp2
private theorem exists_41 (hp1 : 2 ∣ 41) (hp2 : ¬ 8 ∣ 41) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (41:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_42 (hp1 : 2 ∣ 42) (hp2 : ¬ 8 ∣ 42) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (42:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 1, (-4), (-5), 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (hp1 : 2 ∣ 43) (hp2 : ¬ 8 ∣ 43) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (43:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_44 (hp1 : 2 ∣ 44) (hp2 : ¬ 8 ∣ 44) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (44:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨6, 2, 0, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (hp1 : 2 ∣ 45) (hp2 : ¬ 8 ∣ 45) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (45:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_46 (hp1 : 2 ∣ 46) (hp2 : ¬ 8 ∣ 46) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (46:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 1, 6, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (hp1 : 2 ∣ 47) (hp2 : ¬ 8 ∣ 47) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (47:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_48 (hp1 : 2 ∣ 48) (hp2 : ¬ 8 ∣ 48) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (48:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd (by decide) hp2
private theorem exists_49 (hp1 : 2 ∣ 49) (hp2 : ¬ 8 ∣ 49) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (49:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_50 (hp1 : 2 ∣ 50) (hp2 : ¬ 8 ∣ 50) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (50:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 5, (-4), 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (hp1 : 2 ∣ 51) (hp2 : ¬ 8 ∣ 51) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (51:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_52 (hp1 : 2 ∣ 52) (hp2 : ¬ 8 ∣ 52) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (52:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨2, 4, (-4), 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (hp1 : 2 ∣ 53) (hp2 : ¬ 8 ∣ 53) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (53:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_54 (hp1 : 2 ∣ 54) (hp2 : ¬ 8 ∣ 54) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (54:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 2, (-5), (-5), 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (hp1 : 2 ∣ 55) (hp2 : ¬ 8 ∣ 55) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (55:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_56 (hp1 : 2 ∣ 56) (hp2 : ¬ 8 ∣ 56) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (56:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd (by decide) hp2
private theorem exists_57 (hp1 : 2 ∣ 57) (hp2 : ¬ 8 ∣ 57) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (57:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_58 (hp1 : 2 ∣ 58) (hp2 : ¬ 8 ∣ 58) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (58:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨2, 2, (-5), (-5), 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (hp1 : 2 ∣ 59) (hp2 : ¬ 8 ∣ 59) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (59:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_60 (hp1 : 2 ∣ 60) (hp2 : ¬ 8 ∣ 60) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (60:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨2, 4, 2, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (hp1 : 2 ∣ 61) (hp2 : ¬ 8 ∣ 61) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (61:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_62 (hp1 : 2 ∣ 62) (hp2 : ¬ 8 ∣ 62) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (62:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨1, 6, (-3), 4, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (hp1 : 2 ∣ 63) (hp2 : ¬ 8 ∣ 63) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (63:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_64 (hp1 : 2 ∣ 64) (hp2 : ¬ 8 ∣ 64) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (64:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd (by decide) hp2
private theorem exists_65 (hp1 : 2 ∣ 65) (hp2 : ¬ 8 ∣ 65) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (65:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_66 (hp1 : 2 ∣ 66) (hp2 : ¬ 8 ∣ 66) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (66:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨1, 2, (-5), (-6), 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (hp1 : 2 ∣ 67) (hp2 : ¬ 8 ∣ 67) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (67:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_68 (hp1 : 2 ∣ 68) (hp2 : ¬ 8 ∣ 68) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (68:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 2, 8, 0, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hp1 : 2 ∣ 69) (hp2 : ¬ 8 ∣ 69) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (69:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_70 (hp1 : 2 ∣ 70) (hp2 : ¬ 8 ∣ 70) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (70:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨1, 1, (-8), (-2), 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (hp1 : 2 ∣ 71) (hp2 : ¬ 8 ∣ 71) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (71:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_72 (hp1 : 2 ∣ 72) (hp2 : ¬ 8 ∣ 72) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (72:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd (by decide) hp2
private theorem exists_73 (hp1 : 2 ∣ 73) (hp2 : ¬ 8 ∣ 73) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (73:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_74 (hp1 : 2 ∣ 74) (hp2 : ¬ 8 ∣ 74) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (74:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 3, (-4), 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (hp1 : 2 ∣ 75) (hp2 : ¬ 8 ∣ 75) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (75:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_76 (hp1 : 2 ∣ 76) (hp2 : ¬ 8 ∣ 76) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (76:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨2, 2, (-8), (-2), 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (hp1 : 2 ∣ 77) (hp2 : ¬ 8 ∣ 77) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (77:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_78 (hp1 : 2 ∣ 78) (hp2 : ¬ 8 ∣ 78) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (78:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 2, (-7), (-5), 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (hp1 : 2 ∣ 79) (hp2 : ¬ 8 ∣ 79) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (79:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_80 (hp1 : 2 ∣ 80) (hp2 : ¬ 8 ∣ 80) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (80:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd (by decide) hp2
private theorem exists_81 (hp1 : 2 ∣ 81) (hp2 : ¬ 8 ∣ 81) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (81:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_82 (hp1 : 2 ∣ 82) (hp2 : ¬ 8 ∣ 82) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (82:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 8, (-3), 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (hp1 : 2 ∣ 83) (hp2 : ¬ 8 ∣ 83) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (83:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_84 (hp1 : 2 ∣ 84) (hp2 : ¬ 8 ∣ 84) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (84:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 2, (-8), (-4), 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (hp1 : 2 ∣ 85) (hp2 : ¬ 8 ∣ 85) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (85:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_86 (hp1 : 2 ∣ 86) (hp2 : ¬ 8 ∣ 86) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (86:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 7, 6, (-1), 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (hp1 : 2 ∣ 87) (hp2 : ¬ 8 ∣ 87) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (87:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_88 (hp1 : 2 ∣ 88) (hp2 : ¬ 8 ∣ 88) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (88:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd (by decide) hp2
private theorem exists_89 (hp1 : 2 ∣ 89) (hp2 : ¬ 8 ∣ 89) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (89:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_90 (hp1 : 2 ∣ 90) (hp2 : ¬ 8 ∣ 90) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (90:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨1, 2, (-9), (-2), 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (hp1 : 2 ∣ 91) (hp2 : ¬ 8 ∣ 91) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (91:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_92 (hp1 : 2 ∣ 92) (hp2 : ¬ 8 ∣ 92) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (92:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨2, 4, (-6), 6, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (hp1 : 2 ∣ 93) (hp2 : ¬ 8 ∣ 93) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (93:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_94 (hp1 : 2 ∣ 94) (hp2 : ¬ 8 ∣ 94) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (94:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨4, 2, (-7), (-5), 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (hp1 : 2 ∣ 95) (hp2 : ¬ 8 ∣ 95) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (95:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_96 (hp1 : 2 ∣ 96) (hp2 : ¬ 8 ∣ 96) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (96:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd (by decide) hp2
private theorem exists_97 (hp1 : 2 ∣ 97) (hp2 : ¬ 8 ∣ 97) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (97:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_98 (hp1 : 2 ∣ 98) (hp2 : ¬ 8 ∣ 98) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (98:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 4, 9, (-1), 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (hp1 : 2 ∣ 99) (hp2 : ¬ 8 ∣ 99) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (99:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_100 (hp1 : 2 ∣ 100) (hp2 : ¬ 8 ∣ 100) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (100:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 10, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (hp1 : 2 ∣ 101) (hp2 : ¬ 8 ∣ 101) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (101:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_102 (hp1 : 2 ∣ 102) (hp2 : ¬ 8 ∣ 102) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (102:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨1, 1, 8, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (hp1 : 2 ∣ 103) (hp2 : ¬ 8 ∣ 103) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (103:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_104 (hp1 : 2 ∣ 104) (hp2 : ¬ 8 ∣ 104) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (104:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd (by decide) hp2
private theorem exists_105 (hp1 : 2 ∣ 105) (hp2 : ¬ 8 ∣ 105) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (105:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_106 (hp1 : 2 ∣ 106) (hp2 : ¬ 8 ∣ 106) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (106:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨1, 10, (-2), 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (hp1 : 2 ∣ 107) (hp2 : ¬ 8 ∣ 107) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (107:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_108 (hp1 : 2 ∣ 108) (hp2 : ¬ 8 ∣ 108) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (108:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨2, 6, 8, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (hp1 : 2 ∣ 109) (hp2 : ¬ 8 ∣ 109) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (109:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_110 (hp1 : 2 ∣ 110) (hp2 : ¬ 8 ∣ 110) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (110:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨1, 3, (-8), (-6), 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (hp1 : 2 ∣ 111) (hp2 : ¬ 8 ∣ 111) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (111:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_112 (hp1 : 2 ∣ 112) (hp2 : ¬ 8 ∣ 112) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (112:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd (by decide) hp2
private theorem exists_113 (hp1 : 2 ∣ 113) (hp2 : ¬ 8 ∣ 113) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (113:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_114 (hp1 : 2 ∣ 114) (hp2 : ¬ 8 ∣ 114) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (114:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 8, 5, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (hp1 : 2 ∣ 115) (hp2 : ¬ 8 ∣ 115) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (115:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_116 (hp1 : 2 ∣ 116) (hp2 : ¬ 8 ∣ 116) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (116:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨4, 10, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (hp1 : 2 ∣ 117) (hp2 : ¬ 8 ∣ 117) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (117:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_118 (hp1 : 2 ∣ 118) (hp2 : ¬ 8 ∣ 118) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (118:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨1, 1, (-10), (-4), 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (hp1 : 2 ∣ 119) (hp2 : ¬ 8 ∣ 119) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (119:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_120 (hp1 : 2 ∣ 120) (hp2 : ¬ 8 ∣ 120) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (120:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd (by decide) hp2
private theorem exists_121 (hp1 : 2 ∣ 121) (hp2 : ¬ 8 ∣ 121) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (121:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_122 (hp1 : 2 ∣ 122) (hp2 : ¬ 8 ∣ 122) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (122:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨1, 7, (-6), 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (hp1 : 2 ∣ 123) (hp2 : ¬ 8 ∣ 123) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (123:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_124 (hp1 : 2 ∣ 124) (hp2 : ¬ 8 ∣ 124) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (124:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨6, 4, (-6), 6, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (hp1 : 2 ∣ 125) (hp2 : ¬ 8 ∣ 125) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (125:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_126 (hp1 : 2 ∣ 126) (hp2 : ¬ 8 ∣ 126) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (126:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 10, 5, (-1), 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (hp1 : 2 ∣ 127) (hp2 : ¬ 8 ∣ 127) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (127:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_128 (hp1 : 2 ∣ 128) (hp2 : ¬ 8 ∣ 128) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (128:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd (by decide) hp2
private theorem exists_129 (hp1 : 2 ∣ 129) (hp2 : ¬ 8 ∣ 129) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (129:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_130 (hp1 : 2 ∣ 130) (hp2 : ¬ 8 ∣ 130) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (130:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨1, 5, 2, 10, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (hp1 : 2 ∣ 131) (hp2 : ¬ 8 ∣ 131) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (131:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_132 (hp1 : 2 ∣ 132) (hp2 : ¬ 8 ∣ 132) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (132:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨8, 2, 8, 0, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hp1 : 2 ∣ 133) (hp2 : ¬ 8 ∣ 133) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (133:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_134 (hp1 : 2 ∣ 134) (hp2 : ¬ 8 ∣ 134) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (134:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 2, (-3), 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (hp1 : 2 ∣ 135) (hp2 : ¬ 8 ∣ 135) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (135:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_136 (hp1 : 2 ∣ 136) (hp2 : ¬ 8 ∣ 136) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (136:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd (by decide) hp2
private theorem exists_137 (hp1 : 2 ∣ 137) (hp2 : ¬ 8 ∣ 137) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (137:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_138 (hp1 : 2 ∣ 138) (hp2 : ¬ 8 ∣ 138) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (138:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨1, 6, 10, (-1), 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (hp1 : 2 ∣ 139) (hp2 : ¬ 8 ∣ 139) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (139:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_140 (hp1 : 2 ∣ 140) (hp2 : ¬ 8 ∣ 140) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (140:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨2, 6, (-8), 6, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (hp1 : 2 ∣ 141) (hp2 : ¬ 8 ∣ 141) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (141:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_142 (hp1 : 2 ∣ 142) (hp2 : ¬ 8 ∣ 142) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (142:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨1, 10, 5, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (hp1 : 2 ∣ 143) (hp2 : ¬ 8 ∣ 143) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (143:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_144 (hp1 : 2 ∣ 144) (hp2 : ¬ 8 ∣ 144) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (144:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd (by decide) hp2
private theorem exists_145 (hp1 : 2 ∣ 145) (hp2 : ¬ 8 ∣ 145) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (145:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_146 (hp1 : 2 ∣ 146) (hp2 : ¬ 8 ∣ 146) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (146:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨3, 6, 10, (-1), 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (hp1 : 2 ∣ 147) (hp2 : ¬ 8 ∣ 147) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (147:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_148 (hp1 : 2 ∣ 148) (hp2 : ¬ 8 ∣ 148) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (148:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨2, 8, (-8), 4, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (hp1 : 2 ∣ 149) (hp2 : ¬ 8 ∣ 149) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (149:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact absurd hp1 (by decide)
private theorem exists_150 (hp1 : 2 ∣ 150) (hp2 : ¬ 8 ∣ 150) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (150:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 :=
  by exact ⟨0, 5, 10, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1_20 (m : ℕ) (hlo : 1 ≤ m) (hhi : m ≤ 20) (hp1 : 2 ∣ m) (hp2 : ¬ 8 ∣ m) :
    ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 := by
  interval_cases m
  · exact exists_1 hp1 hp2
  · exact exists_2 hp1 hp2
  · exact exists_3 hp1 hp2
  · exact exists_4 hp1 hp2
  · exact exists_5 hp1 hp2
  · exact exists_6 hp1 hp2
  · exact exists_7 hp1 hp2
  · exact exists_8 hp1 hp2
  · exact exists_9 hp1 hp2
  · exact exists_10 hp1 hp2
  · exact exists_11 hp1 hp2
  · exact exists_12 hp1 hp2
  · exact exists_13 hp1 hp2
  · exact exists_14 hp1 hp2
  · exact exists_15 hp1 hp2
  · exact exists_16 hp1 hp2
  · exact exists_17 hp1 hp2
  · exact exists_18 hp1 hp2
  · exact exists_19 hp1 hp2
  · exact exists_20 hp1 hp2
private theorem exists_block_21_40 (m : ℕ) (hlo : 21 ≤ m) (hhi : m ≤ 40) (hp1 : 2 ∣ m) (hp2 : ¬ 8 ∣ m) :
    ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 := by
  interval_cases m
  · exact exists_21 hp1 hp2
  · exact exists_22 hp1 hp2
  · exact exists_23 hp1 hp2
  · exact exists_24 hp1 hp2
  · exact exists_25 hp1 hp2
  · exact exists_26 hp1 hp2
  · exact exists_27 hp1 hp2
  · exact exists_28 hp1 hp2
  · exact exists_29 hp1 hp2
  · exact exists_30 hp1 hp2
  · exact exists_31 hp1 hp2
  · exact exists_32 hp1 hp2
  · exact exists_33 hp1 hp2
  · exact exists_34 hp1 hp2
  · exact exists_35 hp1 hp2
  · exact exists_36 hp1 hp2
  · exact exists_37 hp1 hp2
  · exact exists_38 hp1 hp2
  · exact exists_39 hp1 hp2
  · exact exists_40 hp1 hp2
private theorem exists_block_41_60 (m : ℕ) (hlo : 41 ≤ m) (hhi : m ≤ 60) (hp1 : 2 ∣ m) (hp2 : ¬ 8 ∣ m) :
    ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 := by
  interval_cases m
  · exact exists_41 hp1 hp2
  · exact exists_42 hp1 hp2
  · exact exists_43 hp1 hp2
  · exact exists_44 hp1 hp2
  · exact exists_45 hp1 hp2
  · exact exists_46 hp1 hp2
  · exact exists_47 hp1 hp2
  · exact exists_48 hp1 hp2
  · exact exists_49 hp1 hp2
  · exact exists_50 hp1 hp2
  · exact exists_51 hp1 hp2
  · exact exists_52 hp1 hp2
  · exact exists_53 hp1 hp2
  · exact exists_54 hp1 hp2
  · exact exists_55 hp1 hp2
  · exact exists_56 hp1 hp2
  · exact exists_57 hp1 hp2
  · exact exists_58 hp1 hp2
  · exact exists_59 hp1 hp2
  · exact exists_60 hp1 hp2
private theorem exists_block_61_80 (m : ℕ) (hlo : 61 ≤ m) (hhi : m ≤ 80) (hp1 : 2 ∣ m) (hp2 : ¬ 8 ∣ m) :
    ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 := by
  interval_cases m
  · exact exists_61 hp1 hp2
  · exact exists_62 hp1 hp2
  · exact exists_63 hp1 hp2
  · exact exists_64 hp1 hp2
  · exact exists_65 hp1 hp2
  · exact exists_66 hp1 hp2
  · exact exists_67 hp1 hp2
  · exact exists_68 hp1 hp2
  · exact exists_69 hp1 hp2
  · exact exists_70 hp1 hp2
  · exact exists_71 hp1 hp2
  · exact exists_72 hp1 hp2
  · exact exists_73 hp1 hp2
  · exact exists_74 hp1 hp2
  · exact exists_75 hp1 hp2
  · exact exists_76 hp1 hp2
  · exact exists_77 hp1 hp2
  · exact exists_78 hp1 hp2
  · exact exists_79 hp1 hp2
  · exact exists_80 hp1 hp2
private theorem exists_block_81_100 (m : ℕ) (hlo : 81 ≤ m) (hhi : m ≤ 100) (hp1 : 2 ∣ m) (hp2 : ¬ 8 ∣ m) :
    ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 := by
  interval_cases m
  · exact exists_81 hp1 hp2
  · exact exists_82 hp1 hp2
  · exact exists_83 hp1 hp2
  · exact exists_84 hp1 hp2
  · exact exists_85 hp1 hp2
  · exact exists_86 hp1 hp2
  · exact exists_87 hp1 hp2
  · exact exists_88 hp1 hp2
  · exact exists_89 hp1 hp2
  · exact exists_90 hp1 hp2
  · exact exists_91 hp1 hp2
  · exact exists_92 hp1 hp2
  · exact exists_93 hp1 hp2
  · exact exists_94 hp1 hp2
  · exact exists_95 hp1 hp2
  · exact exists_96 hp1 hp2
  · exact exists_97 hp1 hp2
  · exact exists_98 hp1 hp2
  · exact exists_99 hp1 hp2
  · exact exists_100 hp1 hp2
private theorem exists_block_101_120 (m : ℕ) (hlo : 101 ≤ m) (hhi : m ≤ 120) (hp1 : 2 ∣ m) (hp2 : ¬ 8 ∣ m) :
    ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 := by
  interval_cases m
  · exact exists_101 hp1 hp2
  · exact exists_102 hp1 hp2
  · exact exists_103 hp1 hp2
  · exact exists_104 hp1 hp2
  · exact exists_105 hp1 hp2
  · exact exists_106 hp1 hp2
  · exact exists_107 hp1 hp2
  · exact exists_108 hp1 hp2
  · exact exists_109 hp1 hp2
  · exact exists_110 hp1 hp2
  · exact exists_111 hp1 hp2
  · exact exists_112 hp1 hp2
  · exact exists_113 hp1 hp2
  · exact exists_114 hp1 hp2
  · exact exists_115 hp1 hp2
  · exact exists_116 hp1 hp2
  · exact exists_117 hp1 hp2
  · exact exists_118 hp1 hp2
  · exact exists_119 hp1 hp2
  · exact exists_120 hp1 hp2
private theorem exists_block_121_140 (m : ℕ) (hlo : 121 ≤ m) (hhi : m ≤ 140) (hp1 : 2 ∣ m) (hp2 : ¬ 8 ∣ m) :
    ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 := by
  interval_cases m
  · exact exists_121 hp1 hp2
  · exact exists_122 hp1 hp2
  · exact exists_123 hp1 hp2
  · exact exists_124 hp1 hp2
  · exact exists_125 hp1 hp2
  · exact exists_126 hp1 hp2
  · exact exists_127 hp1 hp2
  · exact exists_128 hp1 hp2
  · exact exists_129 hp1 hp2
  · exact exists_130 hp1 hp2
  · exact exists_131 hp1 hp2
  · exact exists_132 hp1 hp2
  · exact exists_133 hp1 hp2
  · exact exists_134 hp1 hp2
  · exact exists_135 hp1 hp2
  · exact exists_136 hp1 hp2
  · exact exists_137 hp1 hp2
  · exact exists_138 hp1 hp2
  · exact exists_139 hp1 hp2
  · exact exists_140 hp1 hp2
private theorem exists_block_141_150 (m : ℕ) (hlo : 141 ≤ m) (hhi : m ≤ 150) (hp1 : 2 ∣ m) (hp2 : ¬ 8 ∣ m) :
    ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 := by
  interval_cases m
  · exact exists_141 hp1 hp2
  · exact exists_142 hp1 hp2
  · exact exists_143 hp1 hp2
  · exact exists_144 hp1 hp2
  · exact exists_145 hp1 hp2
  · exact exists_146 hp1 hp2
  · exact exists_147 hp1 hp2
  · exact exists_148 hp1 hp2
  · exact exists_149 hp1 hp2
  · exact exists_150 hp1 hp2

private theorem exists_of_range (m : ℕ) (hn : 0 < m) (hN : m ≤ 150) (hp1 : 2 ∣ m) (hp2 : ¬ 8 ∣ m) :
    ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3 := by
  rcases Nat.lt_or_ge m 21 with h21 | h21
  · exact exists_block_1_20 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h21) hp1 hp2
  rcases Nat.lt_or_ge m 41 with h41 | h41
  · exact exists_block_21_40 m h21 (Nat.lt_succ_iff.mp h41) hp1 hp2
  rcases Nat.lt_or_ge m 61 with h61 | h61
  · exact exists_block_41_60 m h41 (Nat.lt_succ_iff.mp h61) hp1 hp2
  rcases Nat.lt_or_ge m 81 with h81 | h81
  · exact exists_block_61_80 m h61 (Nat.lt_succ_iff.mp h81) hp1 hp2
  rcases Nat.lt_or_ge m 101 with h101 | h101
  · exact exists_block_81_100 m h81 (Nat.lt_succ_iff.mp h101) hp1 hp2
  rcases Nat.lt_or_ge m 121 with h121 | h121
  · exact exists_block_101_120 m h101 (Nat.lt_succ_iff.mp h121) hp1 hp2
  rcases Nat.lt_or_ge m 141 with h141 | h141
  · exact exists_block_121_140 m h121 (Nat.lt_succ_iff.mp h141) hp1 hp2
  exact exists_block_141_150 m h141 hN hp1 hp2

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 150 → 2 ∣ m → ¬ 8 ∣ m → ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → 2 ∣ m → ¬ 8 ∣ m → ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 2*(c:ℤ)^3

theorem H1_holds : H1 := by
  intro m hn hN hp1 hp2
  exact exists_of_range m hn hN hp1 hp2

theorem main : H1 → H2 → OMA.R_oeis_a273875_R2.H2 := by
  intro h1 h2 m hp1 hp2
  have hn : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact absurd (by rw [h]; decide) hp2
    · exact h
  rcases Nat.lt_or_ge 150 m with h | h
  · exact h2 m h hp1 hp2
  · exact h1 m hn h hp1 hp2

end OMA.R_oeis_a273875_R2_H2_R1
