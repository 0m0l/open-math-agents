import OMAStatements.S_mo_403921
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403921.main := by
  intro p hp
  have hp' : p.Prime := hp.out
  -- an integer is a unit of ℤ_[p] exactly when p does not divide it
  have key : ∀ k : ℤ, IsUnit (k : ℤ_[p]) ↔ ¬ (p : ℤ) ∣ k := by
    intro k
    rw [PadicInt.isUnit_iff, ← PadicInt.norm_int_lt_one_iff_dvd]
    constructor
    · intro h
      rw [h]
      exact lt_irrefl 1
    · intro h
      exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp h)
  have cast4 : ∀ u : ℤ, (u : ℤ_[p]) ^ 4 - 1 = ((u ^ 4 - 1 : ℤ) : ℤ_[p]) := by
    intro u
    rw [Int.cast_sub, Int.cast_pow, Int.cast_one]
  -- for p = 2, 3, 5 every u prime to p has u ^ 4 ≡ 1
  have fermat : ∀ (q : ℕ) [NeZero q], (∀ x : ZMod q, x ≠ 0 → x ^ 4 - 1 = 0) →
      ∀ u : ℤ, ¬ (q : ℤ) ∣ u → (q : ℤ) ∣ u ^ 4 - 1 := by
    intro q _ hq u hu
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hu ⊢
    push_cast
    exact hq _ hu
  simp only [cast4, key]
  constructor
  · rintro ⟨u, hu, hu4⟩
    by_contra hlt
    push_neg at hlt
    have hsmall : p = 2 ∨ p = 3 ∨ p = 5 := by
      have h2 := hp'.two_le
      interval_cases p
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hp' (by norm_num)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hp' (by norm_num)
    rcases hsmall with rfl | rfl | rfl
    · exact hu4 (fermat 2 (by decide +kernel) u hu)
    · exact hu4 (fermat 3 (by decide +kernel) u hu)
    · exact hu4 (fermat 5 (by decide +kernel) u hu)
  · intro h7
    refine ⟨2, ?_, ?_⟩
    · intro hd
      have := Int.le_of_dvd (by norm_num) hd
      omega
    · intro hd
      have e : (2 : ℤ) ^ 4 - 1 = 15 := by norm_num
      rw [e] at hd
      have hle := Int.le_of_dvd (by norm_num) hd
      have hle' : p ≤ 15 := by omega
      interval_cases p <;> first | omega | exact absurd hp' (by norm_num)
