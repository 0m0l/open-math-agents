import OMAReductions.R_oeis_a300139_R2
import Mathlib

/-
  Explicit witnesses for n ≤ 150 of H3 of oeis-a300139.R2; multiples of 16 are contradictory.
  The leftover is the same statement for n > 150.
-/

namespace OMA.R_oeis_a300139_R2_H3_R1

private theorem exists_0 (hc : ¬ (16 ∣ 0)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=0 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_1 (hc : ¬ (16 ∣ 1)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=1 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 0, 1, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_2 (hc : ¬ (16 ∣ 2)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=2 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 1, 1, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_3 (hc : ¬ (16 ∣ 3)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=3 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 0, 1, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_4 (hc : ¬ (16 ∣ 4)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=4 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 0, 2, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_5 (hc : ¬ (16 ∣ 5)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=5 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 1, 2, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_6 (hc : ¬ (16 ∣ 6)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=6 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 0, 2, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_7 (hc : ¬ (16 ∣ 7)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=7 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 1, 2, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_8 (hc : ¬ (16 ∣ 8)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=8 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 2, 2, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_9 (hc : ¬ (16 ∣ 9)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=9 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 0, 3, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_10 (hc : ¬ (16 ∣ 10)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=10 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 1, 3, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_11 (hc : ¬ (16 ∣ 11)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=11 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 0, 3, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_12 (hc : ¬ (16 ∣ 12)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=12 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 1, 3, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_13 (hc : ¬ (16 ∣ 13)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=13 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 2, 3, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_14 (hc : ¬ (16 ∣ 14)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=14 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 0, 2, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_15 (hc : ¬ (16 ∣ 15)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=15 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 2, 3, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_16 (hc : ¬ (16 ∣ 16)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=16 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_17 (hc : ¬ (16 ∣ 17)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=17 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 1, 4, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_18 (hc : ¬ (16 ∣ 18)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=18 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 3, 3, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_19 (hc : ¬ (16 ∣ 19)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=19 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 1, 4, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_20 (hc : ¬ (16 ∣ 20)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=20 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 2, 4, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_21 (hc : ¬ (16 ∣ 21)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=21 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 0, 1, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_22 (hc : ¬ (16 ∣ 22)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=22 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 2, 4, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_23 (hc : ¬ (16 ∣ 23)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=23 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 2, 3, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_24 (hc : ¬ (16 ∣ 24)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=24 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 0, 2, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_25 (hc : ¬ (16 ∣ 25)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=25 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 0, 5, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_26 (hc : ¬ (16 ∣ 26)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=26 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 1, 5, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_27 (hc : ¬ (16 ∣ 27)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=27 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 0, 5, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_28 (hc : ¬ (16 ∣ 28)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=28 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 1, 5, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_29 (hc : ¬ (16 ∣ 29)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=29 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 2, 5, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_30 (hc : ¬ (16 ∣ 30)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=30 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 1, 3, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_31 (hc : ¬ (16 ∣ 31)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=31 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 2, 5, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_32 (hc : ¬ (16 ∣ 32)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=32 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_33 (hc : ¬ (16 ∣ 33)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=33 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 2, 3, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_34 (hc : ¬ (16 ∣ 34)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=34 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 3, 5, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_35 (hc : ¬ (16 ∣ 35)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=35 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 0, 5, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_36 (hc : ¬ (16 ∣ 36)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=36 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 0, 6, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_37 (hc : ¬ (16 ∣ 37)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=37 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 1, 6, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_38 (hc : ¬ (16 ∣ 38)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=38 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 0, 6, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_39 (hc : ¬ (16 ∣ 39)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=39 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 1, 6, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_40 (hc : ¬ (16 ∣ 40)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=40 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 2, 6, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_41 (hc : ¬ (16 ∣ 41)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=41 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 4, 5, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_42 (hc : ¬ (16 ∣ 42)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=42 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 2, 6, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_43 (hc : ¬ (16 ∣ 43)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=43 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 4, 5, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_44 (hc : ¬ (16 ∣ 44)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=44 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 3, 5, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_45 (hc : ¬ (16 ∣ 45)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=45 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 3, 6, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_46 (hc : ¬ (16 ∣ 46)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=46 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 1, 5, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_47 (hc : ¬ (16 ∣ 47)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=47 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 3, 6, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_48 (hc : ¬ (16 ∣ 48)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=48 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_49 (hc : ¬ (16 ∣ 49)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=49 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 0, 7, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_50 (hc : ¬ (16 ∣ 50)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=50 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 1, 7, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_51 (hc : ¬ (16 ∣ 51)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=51 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 0, 7, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_52 (hc : ¬ (16 ∣ 52)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=52 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 4, 6, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_53 (hc : ¬ (16 ∣ 53)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=53 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 2, 7, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_54 (hc : ¬ (16 ∣ 54)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=54 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 4, 6, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_55 (hc : ¬ (16 ∣ 55)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=55 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 2, 7, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_56 (hc : ¬ (16 ∣ 56)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=56 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 0, 6, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_57 (hc : ¬ (16 ∣ 57)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=57 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 1, 6, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_58 (hc : ¬ (16 ∣ 58)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=58 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 3, 7, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_59 (hc : ¬ (16 ∣ 59)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=59 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 0, 7, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_60 (hc : ¬ (16 ∣ 60)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=60 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 3, 7, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_61 (hc : ¬ (16 ∣ 61)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=61 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 5, 6, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_62 (hc : ¬ (16 ∣ 62)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=62 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 4, 6, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_63 (hc : ¬ (16 ∣ 63)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=63 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 5, 6, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_64 (hc : ¬ (16 ∣ 64)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=64 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_65 (hc : ¬ (16 ∣ 65)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=65 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 1, 8, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_66 (hc : ¬ (16 ∣ 66)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=66 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 0, 8, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_67 (hc : ¬ (16 ∣ 67)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=67 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 1, 8, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_68 (hc : ¬ (16 ∣ 68)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=68 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 2, 8, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_69 (hc : ¬ (16 ∣ 69)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=69 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 0, 7, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_70 (hc : ¬ (16 ∣ 70)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=70 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 2, 8, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_71 (hc : ¬ (16 ∣ 71)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=71 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 5, 6, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_72 (hc : ¬ (16 ∣ 72)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=72 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 6, 6, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_73 (hc : ¬ (16 ∣ 73)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=73 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 3, 8, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_74 (hc : ¬ (16 ∣ 74)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=74 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 5, 7, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_75 (hc : ¬ (16 ∣ 75)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=75 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 3, 8, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_76 (hc : ¬ (16 ∣ 76)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=76 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 5, 7, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_77 (hc : ¬ (16 ∣ 77)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=77 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨4, 4, 3, 6, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_78 (hc : ¬ (16 ∣ 78)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=78 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 3, 7, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_79 (hc : ¬ (16 ∣ 79)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=79 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨5, 7, 1, 2, by norm_num, ⟨2, by norm_num⟩, Or.inl ⟨5, by norm_num⟩⟩
private theorem exists_80 (hc : ¬ (16 ∣ 80)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=80 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_81 (hc : ¬ (16 ∣ 81)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=81 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 0, 9, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_82 (hc : ¬ (16 ∣ 82)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=82 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 1, 9, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_83 (hc : ¬ (16 ∣ 83)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=83 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 0, 9, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_84 (hc : ¬ (16 ∣ 84)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=84 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 1, 9, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_85 (hc : ¬ (16 ∣ 85)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=85 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 2, 9, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_86 (hc : ¬ (16 ∣ 86)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=86 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨6, 0, 1, 7, by norm_num, ⟨3, by norm_num⟩, Or.inr ⟨0, by norm_num⟩⟩
private theorem exists_87 (hc : ¬ (16 ∣ 87)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=87 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 2, 9, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_88 (hc : ¬ (16 ∣ 88)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=88 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 2, 8, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_89 (hc : ¬ (16 ∣ 89)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=89 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 5, 8, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_90 (hc : ¬ (16 ∣ 90)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=90 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 3, 9, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_91 (hc : ¬ (16 ∣ 91)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=91 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 5, 8, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_92 (hc : ¬ (16 ∣ 92)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=92 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 3, 9, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_93 (hc : ¬ (16 ∣ 93)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=93 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 3, 8, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_94 (hc : ¬ (16 ∣ 94)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=94 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 5, 7, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_95 (hc : ¬ (16 ∣ 95)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=95 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 2, 9, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_96 (hc : ¬ (16 ∣ 96)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=96 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_97 (hc : ¬ (16 ∣ 97)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=97 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 4, 9, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_98 (hc : ¬ (16 ∣ 98)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=98 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 7, 7, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_99 (hc : ¬ (16 ∣ 99)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=99 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 4, 9, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_100 (hc : ¬ (16 ∣ 100)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=100 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 0, 10, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_101 (hc : ¬ (16 ∣ 101)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=101 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 1, 10, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_102 (hc : ¬ (16 ∣ 102)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=102 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 0, 10, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_103 (hc : ¬ (16 ∣ 103)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=103 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 1, 10, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_104 (hc : ¬ (16 ∣ 104)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=104 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 2, 10, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_105 (hc : ¬ (16 ∣ 105)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=105 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 2, 9, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_106 (hc : ¬ (16 ∣ 106)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=106 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 5, 9, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_107 (hc : ¬ (16 ∣ 107)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=107 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 4, 9, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_108 (hc : ¬ (16 ∣ 108)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=108 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 5, 9, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_109 (hc : ¬ (16 ∣ 109)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=109 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 3, 10, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_110 (hc : ¬ (16 ∣ 110)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=110 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 3, 9, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_111 (hc : ¬ (16 ∣ 111)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=111 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 3, 10, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_112 (hc : ¬ (16 ∣ 112)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=112 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_113 (hc : ¬ (16 ∣ 113)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=113 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 7, 8, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_114 (hc : ¬ (16 ∣ 114)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=114 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 2, 10, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_115 (hc : ¬ (16 ∣ 115)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=115 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 7, 8, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_116 (hc : ¬ (16 ∣ 116)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=116 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 4, 10, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_117 (hc : ¬ (16 ∣ 117)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=117 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 6, 9, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_118 (hc : ¬ (16 ∣ 118)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=118 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 4, 10, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_119 (hc : ¬ (16 ∣ 119)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=119 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 6, 9, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_120 (hc : ¬ (16 ∣ 120)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=120 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 0, 10, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_121 (hc : ¬ (16 ∣ 121)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=121 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 0, 11, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_122 (hc : ¬ (16 ∣ 122)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=122 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 1, 11, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_123 (hc : ¬ (16 ∣ 123)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=123 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 0, 11, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_124 (hc : ¬ (16 ∣ 124)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=124 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 1, 11, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_125 (hc : ¬ (16 ∣ 125)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=125 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 2, 11, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_126 (hc : ¬ (16 ∣ 126)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=126 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 5, 9, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_127 (hc : ¬ (16 ∣ 127)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=127 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 2, 11, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_128 (hc : ¬ (16 ∣ 128)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=128 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_129 (hc : ¬ (16 ∣ 129)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=129 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 3, 10, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_130 (hc : ¬ (16 ∣ 130)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=130 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 3, 11, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_131 (hc : ¬ (16 ∣ 131)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=131 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 0, 11, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_132 (hc : ¬ (16 ∣ 132)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=132 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 3, 11, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_133 (hc : ¬ (16 ∣ 133)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=133 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 7, 8, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_134 (hc : ¬ (16 ∣ 134)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=134 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨6, 0, 7, 7, by norm_num, ⟨3, by norm_num⟩, Or.inr ⟨0, by norm_num⟩⟩
private theorem exists_135 (hc : ¬ (16 ∣ 135)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=135 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 2, 11, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_136 (hc : ¬ (16 ∣ 136)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=136 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 6, 10, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_137 (hc : ¬ (16 ∣ 137)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=137 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 4, 11, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_138 (hc : ¬ (16 ∣ 138)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=138 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 6, 10, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_139 (hc : ¬ (16 ∣ 139)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=139 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 4, 11, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_140 (hc : ¬ (16 ∣ 140)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=140 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 1, 3, 11, by norm_num, ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_141 (hc : ¬ (16 ∣ 141)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=141 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 0, 11, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_142 (hc : ¬ (16 ∣ 142)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=142 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨2, 4, 1, 11, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩
private theorem exists_143 (hc : ¬ (16 ∣ 143)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=143 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨3, 9, 2, 7, by norm_num, ⟨0, by norm_num⟩, Or.inr ⟨3, by norm_num⟩⟩
private theorem exists_144 (hc : ¬ (16 ∣ 144)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=144 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  absurd hc (by decide)
private theorem exists_145 (hc : ¬ (16 ∣ 145)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=145 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 1, 12, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_146 (hc : ¬ (16 ∣ 146)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=146 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 5, 11, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_147 (hc : ¬ (16 ∣ 147)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=147 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 1, 12, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_148 (hc : ¬ (16 ∣ 148)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=148 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 2, 12, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_149 (hc : ¬ (16 ∣ 149)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=149 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨0, 0, 7, 10, by norm_num, ⟨0, by norm_num⟩, Or.inl ⟨0, by norm_num⟩⟩
private theorem exists_150 (hc : ¬ (16 ∣ 150)) : ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=150 ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) :=
  ⟨1, 1, 2, 12, by norm_num, ⟨1, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (hc : ¬ (16 ∣ n)) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
  interval_cases n
  · exact exists_0 hc
  · exact exists_1 hc
  · exact exists_2 hc
  · exact exists_3 hc
  · exact exists_4 hc
  · exact exists_5 hc
  · exact exists_6 hc
  · exact exists_7 hc
  · exact exists_8 hc
  · exact exists_9 hc
  · exact exists_10 hc
  · exact exists_11 hc
  · exact exists_12 hc
  · exact exists_13 hc
  · exact exists_14 hc
  · exact exists_15 hc
  · exact exists_16 hc
  · exact exists_17 hc
  · exact exists_18 hc
  · exact exists_19 hc
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) (hc : ¬ (16 ∣ n)) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
  interval_cases n
  · exact exists_20 hc
  · exact exists_21 hc
  · exact exists_22 hc
  · exact exists_23 hc
  · exact exists_24 hc
  · exact exists_25 hc
  · exact exists_26 hc
  · exact exists_27 hc
  · exact exists_28 hc
  · exact exists_29 hc
  · exact exists_30 hc
  · exact exists_31 hc
  · exact exists_32 hc
  · exact exists_33 hc
  · exact exists_34 hc
  · exact exists_35 hc
  · exact exists_36 hc
  · exact exists_37 hc
  · exact exists_38 hc
  · exact exists_39 hc
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) (hc : ¬ (16 ∣ n)) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
  interval_cases n
  · exact exists_40 hc
  · exact exists_41 hc
  · exact exists_42 hc
  · exact exists_43 hc
  · exact exists_44 hc
  · exact exists_45 hc
  · exact exists_46 hc
  · exact exists_47 hc
  · exact exists_48 hc
  · exact exists_49 hc
  · exact exists_50 hc
  · exact exists_51 hc
  · exact exists_52 hc
  · exact exists_53 hc
  · exact exists_54 hc
  · exact exists_55 hc
  · exact exists_56 hc
  · exact exists_57 hc
  · exact exists_58 hc
  · exact exists_59 hc
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) (hc : ¬ (16 ∣ n)) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
  interval_cases n
  · exact exists_60 hc
  · exact exists_61 hc
  · exact exists_62 hc
  · exact exists_63 hc
  · exact exists_64 hc
  · exact exists_65 hc
  · exact exists_66 hc
  · exact exists_67 hc
  · exact exists_68 hc
  · exact exists_69 hc
  · exact exists_70 hc
  · exact exists_71 hc
  · exact exists_72 hc
  · exact exists_73 hc
  · exact exists_74 hc
  · exact exists_75 hc
  · exact exists_76 hc
  · exact exists_77 hc
  · exact exists_78 hc
  · exact exists_79 hc
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) (hc : ¬ (16 ∣ n)) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
  interval_cases n
  · exact exists_80 hc
  · exact exists_81 hc
  · exact exists_82 hc
  · exact exists_83 hc
  · exact exists_84 hc
  · exact exists_85 hc
  · exact exists_86 hc
  · exact exists_87 hc
  · exact exists_88 hc
  · exact exists_89 hc
  · exact exists_90 hc
  · exact exists_91 hc
  · exact exists_92 hc
  · exact exists_93 hc
  · exact exists_94 hc
  · exact exists_95 hc
  · exact exists_96 hc
  · exact exists_97 hc
  · exact exists_98 hc
  · exact exists_99 hc
private theorem exists_block_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) (hc : ¬ (16 ∣ n)) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
  interval_cases n
  · exact exists_100 hc
  · exact exists_101 hc
  · exact exists_102 hc
  · exact exists_103 hc
  · exact exists_104 hc
  · exact exists_105 hc
  · exact exists_106 hc
  · exact exists_107 hc
  · exact exists_108 hc
  · exact exists_109 hc
  · exact exists_110 hc
  · exact exists_111 hc
  · exact exists_112 hc
  · exact exists_113 hc
  · exact exists_114 hc
  · exact exists_115 hc
  · exact exists_116 hc
  · exact exists_117 hc
  · exact exists_118 hc
  · exact exists_119 hc
private theorem exists_block_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) (hc : ¬ (16 ∣ n)) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
  interval_cases n
  · exact exists_120 hc
  · exact exists_121 hc
  · exact exists_122 hc
  · exact exists_123 hc
  · exact exists_124 hc
  · exact exists_125 hc
  · exact exists_126 hc
  · exact exists_127 hc
  · exact exists_128 hc
  · exact exists_129 hc
  · exact exists_130 hc
  · exact exists_131 hc
  · exact exists_132 hc
  · exact exists_133 hc
  · exact exists_134 hc
  · exact exists_135 hc
  · exact exists_136 hc
  · exact exists_137 hc
  · exact exists_138 hc
  · exact exists_139 hc
private theorem exists_block_140_150 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 150) (hc : ¬ (16 ∣ n)) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
  interval_cases n
  · exact exists_140 hc
  · exact exists_141 hc
  · exact exists_142 hc
  · exact exists_143 hc
  · exact exists_144 hc
  · exact exists_145 hc
  · exact exists_146 hc
  · exact exists_147 hc
  · exact exists_148 hc
  · exact exists_149 hc
  · exact exists_150 hc

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 150) (hc : ¬ (16 ∣ n)) :
    ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y) := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20) hc
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40) hc
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60) hc
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80) hc
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100) hc
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact exists_block_100_119 n h100 (Nat.lt_succ_iff.mp h120) hc
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact exists_block_120_139 n h120 (Nat.lt_succ_iff.mp h140) hc
  exact exists_block_140_150 n h140 hN hc

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ¬ (16 ∣ n) → ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y)

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → ¬ (16 ∣ n) → ∃ x y z w : ℕ, x^2+y^2+z^2+w^2=n ∧ (∃ s : ℤ, 3*(x:ℤ)-y=2*s^2) ∧ (IsSquare (5*x) ∨ IsSquare y)

theorem H1_holds : H1 := by
  intro n hN hc
  exact exists_of_range n (Nat.zero_le n) hN hc

theorem main : H1 → H2 → OMA.R_oeis_a300139_R2.H3 := by
  intro h1 h2 n hc
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h hc
  · exact h1 n h hc

end OMA.R_oeis_a300139_R2_H3_R1
