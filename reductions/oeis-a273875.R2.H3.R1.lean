import OMAReductions.R_oeis_a273875_R2
import Mathlib

/-
  Every m ≤ 150 with m % 4 = 2 satisfies the claim H3 of oeis-a273875.R2, by explicit witnesses.
  The leftover is every such m > 150.
-/

namespace OMA.R_oeis_a273875_R2_H3_R1

private theorem exists_1 (hp : 1%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (1:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_2 (hp : 2%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (2:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 1, 0, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3 (hp : 3%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (3:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_4 (hp : 4%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (4:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_5 (hp : 5%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (5:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_6 (hp : 6%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (6:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 2, (-1), 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 (hp : 7%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (7:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_8 (hp : 8%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (8:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_9 (hp : 9%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (9:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_10 (hp : 10%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (10:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨1, 2, (-2), 1, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 (hp : 11%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (11:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_12 (hp : 12%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (12:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_13 (hp : 13%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (13:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_14 (hp : 14%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (14:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 2, 1, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (hp : 15%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (15:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_16 (hp : 16%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (16:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_17 (hp : 17%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (17:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_18 (hp : 18%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (18:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 1, (-4), (-1), 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (hp : 19%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (19:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_20 (hp : 20%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (20:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_21 (hp : 21%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (21:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_22 (hp : 22%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (22:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 2, (-3), 3, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 (hp : 23%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (23:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_24 (hp : 24%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (24:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_25 (hp : 25%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (25:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_26 (hp : 26%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (26:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 3, 4, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (hp : 27%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (27:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_28 (hp : 28%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (28:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_29 (hp : 29%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (29:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_30 (hp : 30%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (30:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨2, 3, 4, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 (hp : 31%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (31:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_32 (hp : 32%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (32:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_33 (hp : 33%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (33:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_34 (hp : 34%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (34:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 3, (-4), 3, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (hp : 35%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (35:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_36 (hp : 36%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (36:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_37 (hp : 37%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (37:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_38 (hp : 38%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (38:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 2, (-3), 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (hp : 39%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (39:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_40 (hp : 40%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (40:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_41 (hp : 41%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (41:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_42 (hp : 42%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (42:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨1, 2, 6, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (hp : 43%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (43:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_44 (hp : 44%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (44:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_45 (hp : 45%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (45:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_46 (hp : 46%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (46:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 6, (-3), 1, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (hp : 47%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (47:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_48 (hp : 48%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (48:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_49 (hp : 49%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (49:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_50 (hp : 50%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (50:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨1, 2, (-6), (-3), 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (hp : 51%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (51:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_52 (hp : 52%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (52:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_53 (hp : 53%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (53:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_54 (hp : 54%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (54:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 2, (-5), (-5), 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (hp : 55%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (55:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_56 (hp : 56%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (56:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_57 (hp : 57%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (57:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_58 (hp : 58%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (58:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨1, 4, (-5), 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (hp : 59%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (59:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_60 (hp : 60%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (60:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_61 (hp : 61%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (61:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_62 (hp : 62%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (62:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 2, (-7), (-3), 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (hp : 63%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (63:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_64 (hp : 64%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (64:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_65 (hp : 65%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (65:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_66 (hp : 66%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (66:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 1, (-8), (-1), 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (hp : 67%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (67:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_68 (hp : 68%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (68:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_69 (hp : 69%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (69:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_70 (hp : 70%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (70:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨2, 1, (-8), (-1), 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (hp : 71%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (71:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_72 (hp : 72%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (72:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_73 (hp : 73%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (73:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_74 (hp : 74%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (74:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 7, (-4), 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (hp : 75%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (75:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_76 (hp : 76%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (76:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_77 (hp : 77%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (77:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_78 (hp : 78%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (78:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 2, (-5), (-7), 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (hp : 79%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (79:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_80 (hp : 80%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (80:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_81 (hp : 81%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (81:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_82 (hp : 82%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (82:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 3, 8, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (hp : 83%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (83:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_84 (hp : 84%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (84:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_85 (hp : 85%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (85:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_86 (hp : 86%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (86:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 6, 7, (-1), 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (hp : 87%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (87:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_88 (hp : 88%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (88:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_89 (hp : 89%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (89:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_90 (hp : 90%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (90:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 1, 8, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (hp : 91%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (91:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_92 (hp : 92%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (92:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_93 (hp : 93%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (93:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_94 (hp : 94%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (94:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 6, (-3), 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (hp : 95%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (95:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_96 (hp : 96%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (96:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_97 (hp : 97%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (97:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_98 (hp : 98%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (98:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 1, (-4), (-9), 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (hp : 99%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (99:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_100 (hp : 100%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (100:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_101 (hp : 101%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (101:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_102 (hp : 102%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (102:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨1, 4, (-6), 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (hp : 103%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (103:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_104 (hp : 104%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (104:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_105 (hp : 105%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (105:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_106 (hp : 106%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (106:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨4, 1, 8, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (hp : 107%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (107:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_108 (hp : 108%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (108:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_109 (hp : 109%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (109:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_110 (hp : 110%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (110:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 2, (-9), (-5), 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (hp : 111%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (111:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_112 (hp : 112%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (112:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_113 (hp : 113%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (113:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_114 (hp : 114%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (114:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨2, 2, (-9), (-5), 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (hp : 115%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (115:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_116 (hp : 116%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (116:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_117 (hp : 117%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (117:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_118 (hp : 118%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (118:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨1, 4, 10, (-1), 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (hp : 119%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (119:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_120 (hp : 120%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (120:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_121 (hp : 121%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (121:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_122 (hp : 122%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (122:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 3, (-8), (-7), 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (hp : 123%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (123:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_124 (hp : 124%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (124:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_125 (hp : 125%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (125:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_126 (hp : 126%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (126:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 10, 5, (-1), 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (hp : 127%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (127:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_128 (hp : 128%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (128:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_129 (hp : 129%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (129:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_130 (hp : 130%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (130:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨1, 4, 8, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (hp : 131%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (131:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_132 (hp : 132%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (132:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_133 (hp : 133%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (133:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_134 (hp : 134%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (134:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨3, 5, 8, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (hp : 135%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (135:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_136 (hp : 136%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (136:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_137 (hp : 137%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (137:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_138 (hp : 138%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (138:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 7, (-8), 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (hp : 139%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (139:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_140 (hp : 140%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (140:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_141 (hp : 141%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (141:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_142 (hp : 142%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (142:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨2, 7, (-8), 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (hp : 143%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (143:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_144 (hp : 144%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (144:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_145 (hp : 145%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (145:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_146 (hp : 146%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (146:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 3, (-4), 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (hp : 147%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (147:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_148 (hp : 148%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (148:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_149 (hp : 149%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (149:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact absurd hp (by decide)
private theorem exists_150 (hp : 150%4 = 2) : ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (150:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 :=
  by exact ⟨0, 10, (-1), 7, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1_20 (m : ℕ) (hlo : 1 ≤ m) (hhi : m ≤ 20) (hp : m%4 = 2) :
    ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 := by
  interval_cases m
  · exact exists_1 hp
  · exact exists_2 hp
  · exact exists_3 hp
  · exact exists_4 hp
  · exact exists_5 hp
  · exact exists_6 hp
  · exact exists_7 hp
  · exact exists_8 hp
  · exact exists_9 hp
  · exact exists_10 hp
  · exact exists_11 hp
  · exact exists_12 hp
  · exact exists_13 hp
  · exact exists_14 hp
  · exact exists_15 hp
  · exact exists_16 hp
  · exact exists_17 hp
  · exact exists_18 hp
  · exact exists_19 hp
  · exact exists_20 hp
private theorem exists_block_21_40 (m : ℕ) (hlo : 21 ≤ m) (hhi : m ≤ 40) (hp : m%4 = 2) :
    ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 := by
  interval_cases m
  · exact exists_21 hp
  · exact exists_22 hp
  · exact exists_23 hp
  · exact exists_24 hp
  · exact exists_25 hp
  · exact exists_26 hp
  · exact exists_27 hp
  · exact exists_28 hp
  · exact exists_29 hp
  · exact exists_30 hp
  · exact exists_31 hp
  · exact exists_32 hp
  · exact exists_33 hp
  · exact exists_34 hp
  · exact exists_35 hp
  · exact exists_36 hp
  · exact exists_37 hp
  · exact exists_38 hp
  · exact exists_39 hp
  · exact exists_40 hp
private theorem exists_block_41_60 (m : ℕ) (hlo : 41 ≤ m) (hhi : m ≤ 60) (hp : m%4 = 2) :
    ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 := by
  interval_cases m
  · exact exists_41 hp
  · exact exists_42 hp
  · exact exists_43 hp
  · exact exists_44 hp
  · exact exists_45 hp
  · exact exists_46 hp
  · exact exists_47 hp
  · exact exists_48 hp
  · exact exists_49 hp
  · exact exists_50 hp
  · exact exists_51 hp
  · exact exists_52 hp
  · exact exists_53 hp
  · exact exists_54 hp
  · exact exists_55 hp
  · exact exists_56 hp
  · exact exists_57 hp
  · exact exists_58 hp
  · exact exists_59 hp
  · exact exists_60 hp
private theorem exists_block_61_80 (m : ℕ) (hlo : 61 ≤ m) (hhi : m ≤ 80) (hp : m%4 = 2) :
    ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 := by
  interval_cases m
  · exact exists_61 hp
  · exact exists_62 hp
  · exact exists_63 hp
  · exact exists_64 hp
  · exact exists_65 hp
  · exact exists_66 hp
  · exact exists_67 hp
  · exact exists_68 hp
  · exact exists_69 hp
  · exact exists_70 hp
  · exact exists_71 hp
  · exact exists_72 hp
  · exact exists_73 hp
  · exact exists_74 hp
  · exact exists_75 hp
  · exact exists_76 hp
  · exact exists_77 hp
  · exact exists_78 hp
  · exact exists_79 hp
  · exact exists_80 hp
private theorem exists_block_81_100 (m : ℕ) (hlo : 81 ≤ m) (hhi : m ≤ 100) (hp : m%4 = 2) :
    ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 := by
  interval_cases m
  · exact exists_81 hp
  · exact exists_82 hp
  · exact exists_83 hp
  · exact exists_84 hp
  · exact exists_85 hp
  · exact exists_86 hp
  · exact exists_87 hp
  · exact exists_88 hp
  · exact exists_89 hp
  · exact exists_90 hp
  · exact exists_91 hp
  · exact exists_92 hp
  · exact exists_93 hp
  · exact exists_94 hp
  · exact exists_95 hp
  · exact exists_96 hp
  · exact exists_97 hp
  · exact exists_98 hp
  · exact exists_99 hp
  · exact exists_100 hp
private theorem exists_block_101_120 (m : ℕ) (hlo : 101 ≤ m) (hhi : m ≤ 120) (hp : m%4 = 2) :
    ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 := by
  interval_cases m
  · exact exists_101 hp
  · exact exists_102 hp
  · exact exists_103 hp
  · exact exists_104 hp
  · exact exists_105 hp
  · exact exists_106 hp
  · exact exists_107 hp
  · exact exists_108 hp
  · exact exists_109 hp
  · exact exists_110 hp
  · exact exists_111 hp
  · exact exists_112 hp
  · exact exists_113 hp
  · exact exists_114 hp
  · exact exists_115 hp
  · exact exists_116 hp
  · exact exists_117 hp
  · exact exists_118 hp
  · exact exists_119 hp
  · exact exists_120 hp
private theorem exists_block_121_140 (m : ℕ) (hlo : 121 ≤ m) (hhi : m ≤ 140) (hp : m%4 = 2) :
    ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 := by
  interval_cases m
  · exact exists_121 hp
  · exact exists_122 hp
  · exact exists_123 hp
  · exact exists_124 hp
  · exact exists_125 hp
  · exact exists_126 hp
  · exact exists_127 hp
  · exact exists_128 hp
  · exact exists_129 hp
  · exact exists_130 hp
  · exact exists_131 hp
  · exact exists_132 hp
  · exact exists_133 hp
  · exact exists_134 hp
  · exact exists_135 hp
  · exact exists_136 hp
  · exact exists_137 hp
  · exact exists_138 hp
  · exact exists_139 hp
  · exact exists_140 hp
private theorem exists_block_141_150 (m : ℕ) (hlo : 141 ≤ m) (hhi : m ≤ 150) (hp : m%4 = 2) :
    ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 := by
  interval_cases m
  · exact exists_141 hp
  · exact exists_142 hp
  · exact exists_143 hp
  · exact exists_144 hp
  · exact exists_145 hp
  · exact exists_146 hp
  · exact exists_147 hp
  · exact exists_148 hp
  · exact exists_149 hp
  · exact exists_150 hp

private theorem exists_of_range (m : ℕ) (hn : 0 < m) (hN : m ≤ 150) (hp : m%4 = 2) :
    ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3 := by
  rcases Nat.lt_or_ge m 21 with h21 | h21
  · exact exists_block_1_20 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h21) hp
  rcases Nat.lt_or_ge m 41 with h41 | h41
  · exact exists_block_21_40 m h21 (Nat.lt_succ_iff.mp h41) hp
  rcases Nat.lt_or_ge m 61 with h61 | h61
  · exact exists_block_41_60 m h41 (Nat.lt_succ_iff.mp h61) hp
  rcases Nat.lt_or_ge m 81 with h81 | h81
  · exact exists_block_61_80 m h61 (Nat.lt_succ_iff.mp h81) hp
  rcases Nat.lt_or_ge m 101 with h101 | h101
  · exact exists_block_81_100 m h81 (Nat.lt_succ_iff.mp h101) hp
  rcases Nat.lt_or_ge m 121 with h121 | h121
  · exact exists_block_101_120 m h101 (Nat.lt_succ_iff.mp h121) hp
  rcases Nat.lt_or_ge m 141 with h141 | h141
  · exact exists_block_121_140 m h121 (Nat.lt_succ_iff.mp h141) hp
  exact exists_block_141_150 m h141 hN hp

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 150 → m%4 = 2 → ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → m%4 = 2 → ∃ w x y z : ℤ, ∃ c : ℕ,
    0 ≤ w ∧ 0 < x ∧ w^2+x^2+y^2+z^2 = (m:ℤ) ∧ x*y+2*y*z+4*z*x = 4*(c:ℤ)^3

theorem H1_holds : H1 := by
  intro m hn hN hp
  exact exists_of_range m hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a273875_R2.H3 := by
  intro h1 h2 m hp
  have hn : 0 < m := by omega
  rcases Nat.lt_or_ge 150 m with h | h
  · exact h2 m h hp
  · exact h1 m hn h hp

end OMA.R_oeis_a273875_R2_H3_R1
