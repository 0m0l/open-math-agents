import OMAReductions.R_oeis_a275300_R2
import Mathlib

/-
  Explicit witnesses for n ≤ 150 of H2 of oeis-a275300.R2; excluded values are contradictory.
  The leftover is the same statement for n > 150.
-/

namespace OMA.R_oeis_a275300_R2_H2_R1

private theorem exists_0 (he : 0 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(0 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(0 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  absurd (by decide) he
private theorem exists_1 (he : 1 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(1 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(1 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 1, 0, Or.inl (by decide), ⟨(-1 : ℤ), 0, by norm_num⟩, ⟨0, 0, by norm_num⟩⟩
private theorem exists_2 (he : 2 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(2 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(2 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 1, 1, Or.inl (by decide), ⟨(-2 : ℤ), 1, by norm_num⟩, ⟨(-1 : ℤ), 0, by norm_num⟩⟩
private theorem exists_3 (he : 3 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(3 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(3 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 1, 0, Or.inl (by decide), ⟨(-2 : ℤ), 0, by norm_num⟩, ⟨(-2 : ℤ), 1, by norm_num⟩⟩
private theorem exists_4 (he : 4 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(4 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(4 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  absurd (by decide) he
private theorem exists_5 (he : 5 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(5 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(5 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  absurd (by decide) he
private theorem exists_6 (he : 6 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(6 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(6 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-3 : ℤ), 0, by norm_num⟩, ⟨(-1 : ℤ), 0, by norm_num⟩⟩
private theorem exists_7 (he : 7 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(7 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(7 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 0, 1, 2, Or.inr (by decide), ⟨(-3 : ℤ), 0, by norm_num⟩, ⟨(-1 : ℤ), 0, by norm_num⟩⟩
private theorem exists_8 (he : 8 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(8 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(8 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-4 : ℤ), 2, by norm_num⟩, ⟨(-2 : ℤ), 0, by norm_num⟩⟩
private theorem exists_9 (he : 9 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(9 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(9 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 1, 0, Or.inl (by decide), ⟨(-4 : ℤ), 1, by norm_num⟩, ⟨(-4 : ℤ), 2, by norm_num⟩⟩
private theorem exists_10 (he : 10 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(10 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(10 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 1, 1, Or.inl (by decide), ⟨(-3 : ℤ), 1, by norm_num⟩, ⟨(-4 : ℤ), 1, by norm_num⟩⟩
private theorem exists_11 (he : 11 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(11 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(11 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 1, 2, Or.inl (by decide), ⟨(-4 : ℤ), 0, by norm_num⟩, ⟨(-3 : ℤ), 1, by norm_num⟩⟩
private theorem exists_12 (he : 12 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(12 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(12 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  absurd (by decide) he
private theorem exists_13 (he : 13 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(13 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(13 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 2, 1, Or.inl (by decide), ⟨(-5 : ℤ), 2, by norm_num⟩, ⟨(-3 : ℤ), 1, by norm_num⟩⟩
private theorem exists_14 (he : 14 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(14 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(14 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-5 : ℤ), 1, by norm_num⟩, ⟨(-4 : ℤ), 1, by norm_num⟩⟩
private theorem exists_15 (he : 15 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(15 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(15 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 0, 1, 2, Or.inr (by decide), ⟨(-5 : ℤ), 1, by norm_num⟩, ⟨(-4 : ℤ), 1, by norm_num⟩⟩
private theorem exists_16 (he : 16 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(16 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(16 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 2, 0, Or.inl (by decide), ⟨(-4 : ℤ), 0, by norm_num⟩, ⟨(-4 : ℤ), 2, by norm_num⟩⟩
private theorem exists_17 (he : 17 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(17 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(17 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 1, 2, Or.inl (by decide), ⟨(-5 : ℤ), 0, by norm_num⟩, ⟨(-4 : ℤ), 0, by norm_num⟩⟩
private theorem exists_18 (he : 18 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(18 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(18 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-6 : ℤ), 3, by norm_num⟩, ⟨(-5 : ℤ), 2, by norm_num⟩⟩
private theorem exists_19 (he : 19 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(19 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(19 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 1, 0, Or.inl (by decide), ⟨(-6 : ℤ), 2, by norm_num⟩, ⟨(-6 : ℤ), 3, by norm_num⟩⟩
private theorem exists_20 (he : 20 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(20 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(20 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  absurd (by decide) he
private theorem exists_21 (he : 21 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(21 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(21 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 2, 1, Or.inl (by decide), ⟨(-6 : ℤ), 1, by norm_num⟩, ⟨(-5 : ℤ), 2, by norm_num⟩⟩
private theorem exists_22 (he : 22 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(22 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(22 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 1, 1, Or.inl (by decide), ⟨(-5 : ℤ), 0, by norm_num⟩, ⟨(-6 : ℤ), 1, by norm_num⟩⟩
private theorem exists_23 (he : 23 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(23 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(23 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  absurd (by decide) he
private theorem exists_24 (he : 24 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(24 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(24 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-6 : ℤ), 0, by norm_num⟩, ⟨(-6 : ℤ), 2, by norm_num⟩⟩
private theorem exists_25 (he : 25 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(25 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(25 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 1, 0, Or.inl (by decide), ⟨(-7 : ℤ), 3, by norm_num⟩, ⟨(-6 : ℤ), 0, by norm_num⟩⟩
private theorem exists_26 (he : 26 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(26 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(26 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-7 : ℤ), 2, by norm_num⟩, ⟨(-6 : ℤ), 1, by norm_num⟩⟩
private theorem exists_27 (he : 27 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(27 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(27 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 3, 1, 0, Or.inl (by decide), ⟨0, 0, by norm_num⟩, ⟨(-7 : ℤ), 2, by norm_num⟩⟩
private theorem exists_28 (he : 28 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(28 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(28 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 3, 3, 1, Or.inl (by decide), ⟨0, 0, by norm_num⟩, ⟨(-1 : ℤ), 0, by norm_num⟩⟩
private theorem exists_29 (he : 29 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(29 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(29 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 0, 3, Or.inr (by decide), ⟨(-7 : ℤ), 1, by norm_num⟩, ⟨(-2 : ℤ), 1, by norm_num⟩⟩
private theorem exists_30 (he : 30 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(30 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(30 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 1, 1, Or.inl (by decide), ⟨(-7 : ℤ), 3, by norm_num⟩, ⟨(-7 : ℤ), 1, by norm_num⟩⟩
private theorem exists_31 (he : 31 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(31 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(31 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  absurd (by decide) he
private theorem exists_32 (he : 32 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(32 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(32 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 2, 0, Or.inl (by decide), ⟨(-8 : ℤ), 4, by norm_num⟩, ⟨(-6 : ℤ), 0, by norm_num⟩⟩
private theorem exists_33 (he : 33 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(33 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(33 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 0, 3, Or.inr (by decide), ⟨(-8 : ℤ), 3, by norm_num⟩, ⟨(-3 : ℤ), 0, by norm_num⟩⟩
private theorem exists_34 (he : 34 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(34 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(34 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 1, 1, Or.inl (by decide), ⟨(-7 : ℤ), 1, by norm_num⟩, ⟨(-8 : ℤ), 3, by norm_num⟩⟩
private theorem exists_35 (he : 35 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(35 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(35 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 0, 3, Or.inr (by decide), ⟨(-8 : ℤ), 2, by norm_num⟩, ⟨(-4 : ℤ), 2, by norm_num⟩⟩
private theorem exists_36 (he : 36 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(36 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(36 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 1, 1, 3, Or.inr (by decide), ⟨(-8 : ℤ), 2, by norm_num⟩, ⟨(-4 : ℤ), 2, by norm_num⟩⟩
private theorem exists_37 (he : 37 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(37 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(37 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨2, 1, 2, 3, Or.inr (by decide), ⟨(-7 : ℤ), 1, by norm_num⟩, ⟨(-2 : ℤ), 1, by norm_num⟩⟩
private theorem exists_38 (he : 38 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(38 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(38 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-8 : ℤ), 1, by norm_num⟩, ⟨(-8 : ℤ), 3, by norm_num⟩⟩
private theorem exists_39 (he : 39 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(39 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(39 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 0, 1, 2, Or.inr (by decide), ⟨(-8 : ℤ), 1, by norm_num⟩, ⟨(-8 : ℤ), 3, by norm_num⟩⟩
private theorem exists_40 (he : 40 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(40 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(40 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 2, 0, Or.inl (by decide), ⟨(-8 : ℤ), 2, by norm_num⟩, ⟨(-8 : ℤ), 4, by norm_num⟩⟩
private theorem exists_41 (he : 41 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(41 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(41 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 0, 3, Or.inr (by decide), ⟨(-9 : ℤ), 4, by norm_num⟩, ⟨(-5 : ℤ), 1, by norm_num⟩⟩
private theorem exists_42 (he : 42 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(42 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(42 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 1, 1, Or.inl (by decide), ⟨(-9 : ℤ), 3, by norm_num⟩, ⟨(-9 : ℤ), 4, by norm_num⟩⟩
private theorem exists_43 (he : 43 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(43 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(43 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 1, 0, Or.inl (by decide), ⟨(-8 : ℤ), 0, by norm_num⟩, ⟨(-9 : ℤ), 3, by norm_num⟩⟩
private theorem exists_44 (he : 44 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(44 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(44 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 1, 3, 1, Or.inl (by decide), ⟨(-8 : ℤ), 0, by norm_num⟩, ⟨(-5 : ℤ), 0, by norm_num⟩⟩
private theorem exists_45 (he : 45 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(45 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(45 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 0, 3, Or.inr (by decide), ⟨(-9 : ℤ), 2, by norm_num⟩, ⟨(-6 : ℤ), 3, by norm_num⟩⟩
private theorem exists_46 (he : 46 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(46 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(46 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 1, 1, Or.inl (by decide), ⟨(-9 : ℤ), 4, by norm_num⟩, ⟨(-9 : ℤ), 2, by norm_num⟩⟩
private theorem exists_47 (he : 47 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(47 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(47 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  absurd (by decide) he
private theorem exists_48 (he : 48 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(48 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(48 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 2, 2, Or.inl (by decide), ⟨(-8 : ℤ), 0, by norm_num⟩, ⟨(-8 : ℤ), 2, by norm_num⟩⟩
private theorem exists_49 (he : 49 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(49 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(49 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 1, 2, Or.inl (by decide), ⟨(-9 : ℤ), 1, by norm_num⟩, ⟨(-8 : ℤ), 0, by norm_num⟩⟩
private theorem exists_50 (he : 50 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(50 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(50 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-10 : ℤ), 5, by norm_num⟩, ⟨(-9 : ℤ), 2, by norm_num⟩⟩
private theorem exists_51 (he : 51 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(51 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(51 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 0, 3, Or.inr (by decide), ⟨(-10 : ℤ), 4, by norm_num⟩, ⟨(-6 : ℤ), 0, by norm_num⟩⟩
private theorem exists_52 (he : 52 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(52 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(52 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 1, 1, 3, Or.inr (by decide), ⟨(-10 : ℤ), 4, by norm_num⟩, ⟨(-6 : ℤ), 0, by norm_num⟩⟩
private theorem exists_53 (he : 53 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(53 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(53 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 0, 3, Or.inr (by decide), ⟨(-10 : ℤ), 3, by norm_num⟩, ⟨(-7 : ℤ), 2, by norm_num⟩⟩
private theorem exists_54 (he : 54 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(54 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(54 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-9 : ℤ), 0, by norm_num⟩, ⟨(-9 : ℤ), 1, by norm_num⟩⟩
private theorem exists_55 (he : 55 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(55 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(55 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 0, 1, 2, Or.inr (by decide), ⟨(-9 : ℤ), 0, by norm_num⟩, ⟨(-9 : ℤ), 1, by norm_num⟩⟩
private theorem exists_56 (he : 56 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(56 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(56 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-10 : ℤ), 2, by norm_num⟩, ⟨(-10 : ℤ), 4, by norm_num⟩⟩
private theorem exists_57 (he : 57 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(57 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(57 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 0, 1, 2, Or.inr (by decide), ⟨(-10 : ℤ), 2, by norm_num⟩, ⟨(-10 : ℤ), 4, by norm_num⟩⟩
private theorem exists_58 (he : 58 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(58 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(58 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 2, 0, Or.inl (by decide), ⟨(-10 : ℤ), 3, by norm_num⟩, ⟨(-10 : ℤ), 5, by norm_num⟩⟩
private theorem exists_59 (he : 59 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(59 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(59 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 3, 1, 2, Or.inl (by decide), ⟨(-8 : ℤ), 4, by norm_num⟩, ⟨(-10 : ℤ), 3, by norm_num⟩⟩
private theorem exists_60 (he : 60 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(60 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(60 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 3, 3, 1, Or.inl (by decide), ⟨(-8 : ℤ), 4, by norm_num⟩, ⟨(-8 : ℤ), 3, by norm_num⟩⟩
private theorem exists_61 (he : 61 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(61 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(61 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 2, 1, Or.inl (by decide), ⟨(-11 : ℤ), 5, by norm_num⟩, ⟨(-10 : ℤ), 3, by norm_num⟩⟩
private theorem exists_62 (he : 62 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(62 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(62 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 1, 1, Or.inl (by decide), ⟨(-11 : ℤ), 4, by norm_num⟩, ⟨(-11 : ℤ), 5, by norm_num⟩⟩
private theorem exists_63 (he : 63 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(63 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(63 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  absurd (by decide) he
private theorem exists_64 (he : 64 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(64 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(64 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨2, 0, 2, 2, Or.inr (by decide), ⟨(-10 : ℤ), 2, by norm_num⟩, ⟨(-10 : ℤ), 4, by norm_num⟩⟩
private theorem exists_65 (he : 65 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(65 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(65 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 0, 3, Or.inr (by decide), ⟨(-11 : ℤ), 3, by norm_num⟩, ⟨(-8 : ℤ), 1, by norm_num⟩⟩
private theorem exists_66 (he : 66 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(66 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(66 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 1, 1, Or.inl (by decide), ⟨(-11 : ℤ), 5, by norm_num⟩, ⟨(-11 : ℤ), 3, by norm_num⟩⟩
private theorem exists_67 (he : 67 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(67 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(67 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 1, 2, Or.inl (by decide), ⟨(-10 : ℤ), 0, by norm_num⟩, ⟨(-11 : ℤ), 5, by norm_num⟩⟩
private theorem exists_68 (he : 68 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(68 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(68 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 1, 3, 1, Or.inl (by decide), ⟨(-10 : ℤ), 0, by norm_num⟩, ⟨(-9 : ℤ), 4, by norm_num⟩⟩
private theorem exists_69 (he : 69 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(69 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(69 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 0, 3, Or.inr (by decide), ⟨(-11 : ℤ), 2, by norm_num⟩, ⟨(-9 : ℤ), 3, by norm_num⟩⟩
private theorem exists_70 (he : 70 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(70 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(70 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 1, 1, Or.inl (by decide), ⟨(-11 : ℤ), 3, by norm_num⟩, ⟨(-11 : ℤ), 2, by norm_num⟩⟩
private theorem exists_71 (he : 71 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(71 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(71 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  absurd (by decide) he
private theorem exists_72 (he : 72 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(72 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(72 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-12 : ℤ), 6, by norm_num⟩, ⟨(-10 : ℤ), 0, by norm_num⟩⟩
private theorem exists_73 (he : 73 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(73 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(73 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 1, 0, Or.inl (by decide), ⟨(-12 : ℤ), 5, by norm_num⟩, ⟨(-12 : ℤ), 6, by norm_num⟩⟩
private theorem exists_74 (he : 74 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(74 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(74 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-11 : ℤ), 1, by norm_num⟩, ⟨(-11 : ℤ), 2, by norm_num⟩⟩
private theorem exists_75 (he : 75 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(75 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(75 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 1, 0, Or.inl (by decide), ⟨(-12 : ℤ), 4, by norm_num⟩, ⟨(-11 : ℤ), 1, by norm_num⟩⟩
private theorem exists_76 (he : 76 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(76 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(76 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 1, 3, 1, Or.inl (by decide), ⟨(-12 : ℤ), 4, by norm_num⟩, ⟨(-9 : ℤ), 1, by norm_num⟩⟩
private theorem exists_77 (he : 77 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(77 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(77 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 3, 2, 1, Or.inl (by decide), ⟨(-10 : ℤ), 5, by norm_num⟩, ⟨(-11 : ℤ), 2, by norm_num⟩⟩
private theorem exists_78 (he : 78 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(78 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(78 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-12 : ℤ), 3, by norm_num⟩, ⟨(-12 : ℤ), 5, by norm_num⟩⟩
private theorem exists_79 (he : 79 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(79 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(79 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 0, 1, 2, Or.inr (by decide), ⟨(-12 : ℤ), 3, by norm_num⟩, ⟨(-12 : ℤ), 5, by norm_num⟩⟩
private theorem exists_80 (he : 80 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(80 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(80 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 2, 0, Or.inl (by decide), ⟨(-12 : ℤ), 4, by norm_num⟩, ⟨(-12 : ℤ), 6, by norm_num⟩⟩
private theorem exists_81 (he : 81 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(81 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(81 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 0, 3, Or.inr (by decide), ⟨(-11 : ℤ), 0, by norm_num⟩, ⟨(-9 : ℤ), 0, by norm_num⟩⟩
private theorem exists_82 (he : 82 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(82 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(82 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 1, 1, 3, Or.inr (by decide), ⟨(-11 : ℤ), 0, by norm_num⟩, ⟨(-9 : ℤ), 0, by norm_num⟩⟩
private theorem exists_83 (he : 83 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(83 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(83 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 0, 3, Or.inr (by decide), ⟨(-12 : ℤ), 2, by norm_num⟩, ⟨(-10 : ℤ), 2, by norm_num⟩⟩
private theorem exists_84 (he : 84 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(84 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(84 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 1, 1, 3, Or.inr (by decide), ⟨(-12 : ℤ), 2, by norm_num⟩, ⟨(-10 : ℤ), 2, by norm_num⟩⟩
private theorem exists_85 (he : 85 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(85 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(85 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 2, 3, Or.inl (by decide), ⟨(-13 : ℤ), 6, by norm_num⟩, ⟨(-10 : ℤ), 5, by norm_num⟩⟩
private theorem exists_86 (he : 86 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(86 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(86 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-13 : ℤ), 5, by norm_num⟩, ⟨(-11 : ℤ), 0, by norm_num⟩⟩
private theorem exists_87 (he : 87 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(87 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(87 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 0, 1, 2, Or.inr (by decide), ⟨(-13 : ℤ), 5, by norm_num⟩, ⟨(-11 : ℤ), 0, by norm_num⟩⟩
private theorem exists_88 (he : 88 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(88 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(88 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 0, 4, Or.inr (by decide), ⟨(-12 : ℤ), 2, by norm_num⟩, ⟨(-2 : ℤ), 0, by norm_num⟩⟩
private theorem exists_89 (he : 89 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(89 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(89 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 0, 3, Or.inr (by decide), ⟨(-13 : ℤ), 4, by norm_num⟩, ⟨(-11 : ℤ), 4, by norm_num⟩⟩
private theorem exists_90 (he : 90 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(90 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(90 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 0, 4, Or.inr (by decide), ⟨(-13 : ℤ), 6, by norm_num⟩, ⟨(-3 : ℤ), 1, by norm_num⟩⟩
private theorem exists_91 (he : 91 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(91 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(91 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 2, 1, 4, Or.inr (by decide), ⟨(-13 : ℤ), 6, by norm_num⟩, ⟨(-3 : ℤ), 1, by norm_num⟩⟩
private theorem exists_92 (he : 92 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(92 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(92 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨3, 1, 3, 3, Or.inr (by decide), ⟨(-11 : ℤ), 3, by norm_num⟩, ⟨(-8 : ℤ), 1, by norm_num⟩⟩
private theorem exists_93 (he : 93 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(93 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(93 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 2, 1, Or.inl (by decide), ⟨(-13 : ℤ), 3, by norm_num⟩, ⟨(-13 : ℤ), 6, by norm_num⟩⟩
private theorem exists_94 (he : 94 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(94 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(94 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 0, 4, Or.inr (by decide), ⟨(-13 : ℤ), 4, by norm_num⟩, ⟨(-4 : ℤ), 1, by norm_num⟩⟩
private theorem exists_95 (he : 95 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(95 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(95 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 2, 1, 4, Or.inr (by decide), ⟨(-13 : ℤ), 4, by norm_num⟩, ⟨(-4 : ℤ), 1, by norm_num⟩⟩
private theorem exists_96 (he : 96 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(96 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(96 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 4, Or.inr (by decide), ⟨(-12 : ℤ), 0, by norm_num⟩, ⟨(-4 : ℤ), 0, by norm_num⟩⟩
private theorem exists_97 (he : 97 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(97 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(97 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 0, 1, 4, Or.inr (by decide), ⟨(-12 : ℤ), 0, by norm_num⟩, ⟨(-4 : ℤ), 0, by norm_num⟩⟩
private theorem exists_98 (he : 98 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(98 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(98 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-14 : ℤ), 7, by norm_num⟩, ⟨(-13 : ℤ), 3, by norm_num⟩⟩
private theorem exists_99 (he : 99 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(99 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(99 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 0, 3, Or.inr (by decide), ⟨(-14 : ℤ), 6, by norm_num⟩, ⟨(-12 : ℤ), 6, by norm_num⟩⟩
private theorem exists_100 (he : 100 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(100 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(100 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 1, 1, 3, Or.inr (by decide), ⟨(-14 : ℤ), 6, by norm_num⟩, ⟨(-12 : ℤ), 6, by norm_num⟩⟩
private theorem exists_101 (he : 101 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(101 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(101 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 0, 3, Or.inr (by decide), ⟨(-14 : ℤ), 5, by norm_num⟩, ⟨(-11 : ℤ), 1, by norm_num⟩⟩
private theorem exists_102 (he : 102 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(102 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(102 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 4, 1, 1, Or.inl (by decide), ⟨(-5 : ℤ), 0, by norm_num⟩, ⟨(-14 : ℤ), 5, by norm_num⟩⟩
private theorem exists_103 (he : 103 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(103 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(103 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  absurd (by decide) he
private theorem exists_104 (he : 104 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(104 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(104 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-14 : ℤ), 4, by norm_num⟩, ⟨(-14 : ℤ), 6, by norm_num⟩⟩
private theorem exists_105 (he : 105 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(105 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(105 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 0, 3, Or.inr (by decide), ⟨(-13 : ℤ), 1, by norm_num⟩, ⟨(-12 : ℤ), 3, by norm_num⟩⟩
private theorem exists_106 (he : 106 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(106 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(106 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 0, 4, Or.inr (by decide), ⟨(-14 : ℤ), 5, by norm_num⟩, ⟨(-6 : ℤ), 1, by norm_num⟩⟩
private theorem exists_107 (he : 107 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(107 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(107 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 2, 1, 4, Or.inr (by decide), ⟨(-14 : ℤ), 5, by norm_num⟩, ⟨(-6 : ℤ), 1, by norm_num⟩⟩
private theorem exists_108 (he : 108 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(108 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(108 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨3, 1, 3, 3, Or.inr (by decide), ⟨(-11 : ℤ), 0, by norm_num⟩, ⟨(-9 : ℤ), 0, by norm_num⟩⟩
private theorem exists_109 (he : 109 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(109 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(109 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 2, 1, Or.inl (by decide), ⟨(-14 : ℤ), 3, by norm_num⟩, ⟨(-14 : ℤ), 5, by norm_num⟩⟩
private theorem exists_110 (he : 110 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(110 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(110 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 0, 4, Or.inr (by decide), ⟨(-13 : ℤ), 1, by norm_num⟩, ⟨(-7 : ℤ), 3, by norm_num⟩⟩
private theorem exists_111 (he : 111 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(111 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(111 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 2, 1, 4, Or.inr (by decide), ⟨(-13 : ℤ), 1, by norm_num⟩, ⟨(-7 : ℤ), 3, by norm_num⟩⟩
private theorem exists_112 (he : 112 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(112 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(112 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨2, 0, 2, 2, Or.inr (by decide), ⟨(-14 : ℤ), 4, by norm_num⟩, ⟨(-14 : ℤ), 6, by norm_num⟩⟩
private theorem exists_113 (he : 113 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(113 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(113 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 0, 3, Or.inr (by decide), ⟨(-15 : ℤ), 7, by norm_num⟩, ⟨(-13 : ℤ), 5, by norm_num⟩⟩
private theorem exists_114 (he : 114 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(114 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(114 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-15 : ℤ), 6, by norm_num⟩, ⟨(-14 : ℤ), 3, by norm_num⟩⟩
private theorem exists_115 (he : 115 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(115 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(115 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 1, 0, Or.inl (by decide), ⟨(-14 : ℤ), 2, by norm_num⟩, ⟨(-15 : ℤ), 6, by norm_num⟩⟩
private theorem exists_116 (he : 116 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(116 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(116 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 1, 3, 1, Or.inl (by decide), ⟨(-14 : ℤ), 2, by norm_num⟩, ⟨(-13 : ℤ), 4, by norm_num⟩⟩
private theorem exists_117 (he : 117 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(117 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(117 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 2, 1, Or.inl (by decide), ⟨(-15 : ℤ), 5, by norm_num⟩, ⟨(-14 : ℤ), 3, by norm_num⟩⟩
private theorem exists_118 (he : 118 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(118 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(118 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 0, 4, Or.inr (by decide), ⟨(-15 : ℤ), 7, by norm_num⟩, ⟨(-8 : ℤ), 3, by norm_num⟩⟩
private theorem exists_119 (he : 119 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(119 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(119 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 2, 1, 4, Or.inr (by decide), ⟨(-15 : ℤ), 7, by norm_num⟩, ⟨(-8 : ℤ), 3, by norm_num⟩⟩
private theorem exists_120 (he : 120 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(120 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(120 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 0, 4, Or.inr (by decide), ⟨(-14 : ℤ), 2, by norm_num⟩, ⟨(-8 : ℤ), 2, by norm_num⟩⟩
private theorem exists_121 (he : 121 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(121 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(121 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 1, 2, Or.inl (by decide), ⟨(-15 : ℤ), 4, by norm_num⟩, ⟨(-14 : ℤ), 2, by norm_num⟩⟩
private theorem exists_122 (he : 122 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(122 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(122 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-14 : ℤ), 1, by norm_num⟩, ⟨(-15 : ℤ), 5, by norm_num⟩⟩
private theorem exists_123 (he : 123 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(123 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(123 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 3, 1, 0, Or.inl (by decide), ⟨(-12 : ℤ), 0, by norm_num⟩, ⟨(-14 : ℤ), 1, by norm_num⟩⟩
private theorem exists_124 (he : 124 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(124 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(124 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  absurd (by decide) he
private theorem exists_125 (he : 125 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(125 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(125 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 3, 2, 1, Or.inl (by decide), ⟨(-14 : ℤ), 7, by norm_num⟩, ⟨(-15 : ℤ), 5, by norm_num⟩⟩
private theorem exists_126 (he : 126 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(126 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(126 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-15 : ℤ), 3, by norm_num⟩, ⟨(-15 : ℤ), 4, by norm_num⟩⟩
private theorem exists_127 (he : 127 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(127 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(127 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 0, 1, 2, Or.inr (by decide), ⟨(-15 : ℤ), 3, by norm_num⟩, ⟨(-15 : ℤ), 4, by norm_num⟩⟩
private theorem exists_128 (he : 128 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(128 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(128 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 4, Or.inr (by decide), ⟨(-8 : ℤ), (-8 : ℤ), by norm_num⟩, ⟨(-8 : ℤ), 0, by norm_num⟩⟩
private theorem exists_129 (he : 129 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(129 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(129 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 1, 0, Or.inl (by decide), ⟨(-9 : ℤ), (-7 : ℤ), by norm_num⟩, ⟨(-8 : ℤ), (-8 : ℤ), by norm_num⟩⟩
private theorem exists_130 (he : 130 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(130 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(130 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 4, 1, 1, Or.inl (by decide), ⟨(-9 : ℤ), 2, by norm_num⟩, ⟨(-9 : ℤ), (-7 : ℤ), by norm_num⟩⟩
private theorem exists_131 (he : 131 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(131 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(131 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 0, 3, Or.inr (by decide), ⟨(-16 : ℤ), 6, by norm_num⟩, ⟨(-14 : ℤ), 4, by norm_num⟩⟩
private theorem exists_132 (he : 132 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(132 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(132 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 1, 1, 3, Or.inr (by decide), ⟨(-16 : ℤ), 6, by norm_num⟩, ⟨(-14 : ℤ), 4, by norm_num⟩⟩
private theorem exists_133 (he : 133 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(133 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(133 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 2, 3, Or.inl (by decide), ⟨(-15 : ℤ), 2, by norm_num⟩, ⟨(-14 : ℤ), 7, by norm_num⟩⟩
private theorem exists_134 (he : 134 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(134 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(134 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-16 : ℤ), 5, by norm_num⟩, ⟨(-9 : ℤ), (-7 : ℤ), by norm_num⟩⟩
private theorem exists_135 (he : 135 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(135 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(135 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 0, 1, 2, Or.inr (by decide), ⟨(-16 : ℤ), 5, by norm_num⟩, ⟨(-9 : ℤ), (-7 : ℤ), by norm_num⟩⟩
private theorem exists_136 (he : 136 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(136 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(136 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 0, 4, Or.inr (by decide), ⟨(-16 : ℤ), 6, by norm_num⟩, ⟨(-10 : ℤ), 4, by norm_num⟩⟩
private theorem exists_137 (he : 137 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(137 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(137 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 2, 1, 4, Or.inr (by decide), ⟨(-16 : ℤ), 6, by norm_num⟩, ⟨(-10 : ℤ), 4, by norm_num⟩⟩
private theorem exists_138 (he : 138 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(138 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(138 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 0, 4, Or.inr (by decide), ⟨(-15 : ℤ), 2, by norm_num⟩, ⟨(-10 : ℤ), 3, by norm_num⟩⟩
private theorem exists_139 (he : 139 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(139 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(139 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 1, 2, Or.inl (by decide), ⟨(-16 : ℤ), 4, by norm_num⟩, ⟨(-15 : ℤ), 2, by norm_num⟩⟩
private theorem exists_140 (he : 140 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(140 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(140 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 1, 3, 1, Or.inl (by decide), ⟨(-16 : ℤ), 4, by norm_num⟩, ⟨(-15 : ℤ), 7, by norm_num⟩⟩
private theorem exists_141 (he : 141 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(141 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(141 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 0, 3, Or.inr (by decide), ⟨(-15 : ℤ), 1, by norm_num⟩, ⟨(-15 : ℤ), 6, by norm_num⟩⟩
private theorem exists_142 (he : 142 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(142 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(142 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 1, 1, 3, Or.inr (by decide), ⟨(-15 : ℤ), 1, by norm_num⟩, ⟨(-15 : ℤ), 6, by norm_num⟩⟩
private theorem exists_143 (he : 143 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(143 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(143 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨5, 0, 5, 2, Or.inr (by decide), ⟨(-6 : ℤ), 3, by norm_num⟩, ⟨(-5 : ℤ), 2, by norm_num⟩⟩
private theorem exists_144 (he : 144 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(144 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(144 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 2, 2, 2, Or.inl (by decide), ⟨(-16 : ℤ), 4, by norm_num⟩, ⟨(-16 : ℤ), 6, by norm_num⟩⟩
private theorem exists_145 (he : 145 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(145 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(145 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 1, 2, Or.inl (by decide), ⟨(-16 : ℤ), 3, by norm_num⟩, ⟨(-16 : ℤ), 4, by norm_num⟩⟩
private theorem exists_146 (he : 146 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(146 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(146 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-10 : ℤ), (-7 : ℤ), by norm_num⟩, ⟨(-15 : ℤ), 1, by norm_num⟩⟩
private theorem exists_147 (he : 147 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(147 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(147 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨1, 0, 1, 2, Or.inr (by decide), ⟨(-10 : ℤ), (-7 : ℤ), by norm_num⟩, ⟨(-15 : ℤ), 1, by norm_num⟩⟩
private theorem exists_148 (he : 148 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(148 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(148 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  absurd (by decide) he
private theorem exists_149 (he : 149 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(149 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(149 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 1, 0, 3, Or.inr (by decide), ⟨(-11 : ℤ), (-6 : ℤ), by norm_num⟩, ⟨(-14 : ℤ), 1, by norm_num⟩⟩
private theorem exists_150 (he : 150 ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) : ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(150 : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(150 : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) :=
  ⟨0, 0, 0, 2, Or.inr (by decide), ⟨(-15 : ℤ), 0, by norm_num⟩, ⟨(-16 : ℤ), 3, by norm_num⟩⟩
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (he : n ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) :
    ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) := by
  interval_cases n
  · exact exists_0 he
  · exact exists_1 he
  · exact exists_2 he
  · exact exists_3 he
  · exact exists_4 he
  · exact exists_5 he
  · exact exists_6 he
  · exact exists_7 he
  · exact exists_8 he
  · exact exists_9 he
  · exact exists_10 he
  · exact exists_11 he
  · exact exists_12 he
  · exact exists_13 he
  · exact exists_14 he
  · exact exists_15 he
  · exact exists_16 he
  · exact exists_17 he
  · exact exists_18 he
  · exact exists_19 he
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) (he : n ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) :
    ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) := by
  interval_cases n
  · exact exists_20 he
  · exact exists_21 he
  · exact exists_22 he
  · exact exists_23 he
  · exact exists_24 he
  · exact exists_25 he
  · exact exists_26 he
  · exact exists_27 he
  · exact exists_28 he
  · exact exists_29 he
  · exact exists_30 he
  · exact exists_31 he
  · exact exists_32 he
  · exact exists_33 he
  · exact exists_34 he
  · exact exists_35 he
  · exact exists_36 he
  · exact exists_37 he
  · exact exists_38 he
  · exact exists_39 he
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) (he : n ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) :
    ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) := by
  interval_cases n
  · exact exists_40 he
  · exact exists_41 he
  · exact exists_42 he
  · exact exists_43 he
  · exact exists_44 he
  · exact exists_45 he
  · exact exists_46 he
  · exact exists_47 he
  · exact exists_48 he
  · exact exists_49 he
  · exact exists_50 he
  · exact exists_51 he
  · exact exists_52 he
  · exact exists_53 he
  · exact exists_54 he
  · exact exists_55 he
  · exact exists_56 he
  · exact exists_57 he
  · exact exists_58 he
  · exact exists_59 he
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) (he : n ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) :
    ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) := by
  interval_cases n
  · exact exists_60 he
  · exact exists_61 he
  · exact exists_62 he
  · exact exists_63 he
  · exact exists_64 he
  · exact exists_65 he
  · exact exists_66 he
  · exact exists_67 he
  · exact exists_68 he
  · exact exists_69 he
  · exact exists_70 he
  · exact exists_71 he
  · exact exists_72 he
  · exact exists_73 he
  · exact exists_74 he
  · exact exists_75 he
  · exact exists_76 he
  · exact exists_77 he
  · exact exists_78 he
  · exact exists_79 he
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) (he : n ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) :
    ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) := by
  interval_cases n
  · exact exists_80 he
  · exact exists_81 he
  · exact exists_82 he
  · exact exists_83 he
  · exact exists_84 he
  · exact exists_85 he
  · exact exists_86 he
  · exact exists_87 he
  · exact exists_88 he
  · exact exists_89 he
  · exact exists_90 he
  · exact exists_91 he
  · exact exists_92 he
  · exact exists_93 he
  · exact exists_94 he
  · exact exists_95 he
  · exact exists_96 he
  · exact exists_97 he
  · exact exists_98 he
  · exact exists_99 he
private theorem exists_block_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) (he : n ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) :
    ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) := by
  interval_cases n
  · exact exists_100 he
  · exact exists_101 he
  · exact exists_102 he
  · exact exists_103 he
  · exact exists_104 he
  · exact exists_105 he
  · exact exists_106 he
  · exact exists_107 he
  · exact exists_108 he
  · exact exists_109 he
  · exact exists_110 he
  · exact exists_111 he
  · exact exists_112 he
  · exact exists_113 he
  · exact exists_114 he
  · exact exists_115 he
  · exact exists_116 he
  · exact exists_117 he
  · exact exists_118 he
  · exact exists_119 he
private theorem exists_block_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) (he : n ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) :
    ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) := by
  interval_cases n
  · exact exists_120 he
  · exact exists_121 he
  · exact exists_122 he
  · exact exists_123 he
  · exact exists_124 he
  · exact exists_125 he
  · exact exists_126 he
  · exact exists_127 he
  · exact exists_128 he
  · exact exists_129 he
  · exact exists_130 he
  · exact exists_131 he
  · exact exists_132 he
  · exact exists_133 he
  · exact exists_134 he
  · exact exists_135 he
  · exact exists_136 he
  · exact exists_137 he
  · exact exists_138 he
  · exact exists_139 he
private theorem exists_block_140_150 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 150) (he : n ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) :
    ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) := by
  interval_cases n
  · exact exists_140 he
  · exact exists_141 he
  · exact exists_142 he
  · exact exists_143 he
  · exact exists_144 he
  · exact exists_145 he
  · exact exists_146 he
  · exact exists_147 he
  · exact exists_148 he
  · exact exists_149 he
  · exact exists_150 he

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 150) (he : n ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ)) :
    ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3) := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20) he
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40) he
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60) he
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80) he
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100) he
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact exists_block_100_119 n h100 (Nat.lt_succ_iff.mp h120) he
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact exists_block_120_139 n h120 (Nat.lt_succ_iff.mp h140) he
  exact exists_block_140_150 n h140 hN he

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → n ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ) → ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3)

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ∉ ({0,4,5,12,20,23,31,47,63,71,103,124,148,164} : Finset ℕ) → ∃ w s r t : ℕ, (w ≠ r ∨ s ≠ t) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(s : ℤ)^4+3*(w : ℤ)^3) ∧ (∃ u v : ℤ, 3*(n : ℤ) = 2*(u^2+u*v+v^2)+(t : ℤ)^4+3*(r : ℤ)^3)

theorem H1_holds : H1 := by
  intro n hN he
  exact exists_of_range n (Nat.zero_le n) hN he

theorem main : H1 → H2 → OMA.R_oeis_a275300_R2.H2 := by
  intro h1 h2 n he
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h he
  · exact h1 n h he

end OMA.R_oeis_a275300_R2_H2_R1
