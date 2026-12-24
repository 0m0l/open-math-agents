import OMAStatements.S_mo_227062
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_227062.main := by
  intro f hf n
  induction n with
  | zero =>
    intro i hi step k
    have : k = i := rfl
    rw [this]
    refine ⟨by simp, by simp, le_refl _⟩
  | succ n ih =>
    intro i hi step k
    have hs : (step i = 2*i ∨ step i = 2*i+1) ∧ f i ≤ f (step i) := by
      simp only [step]
      split_ifs with h
      · refine ⟨Or.inr rfl, ?_⟩
        have := hf i
        linarith
      · refine ⟨Or.inl rfl, ?_⟩
        have := hf i
        push Not at h
        linarith
    have hpos : 0 < step i := by rcases hs.1 with h | h <;> omega
    have := ih (step i) hpos
    have hk : k = step^[n] (step i) := Function.iterate_succ_apply step n i
    change step i * 2^n ≤ step^[n] (step i) ∧ step^[n] (step i) < (step i + 1) * 2^n ∧ f (step i) ≤ f (step^[n] (step i)) at this
    rw [← hk] at this
    obtain ⟨h1, h2, h3⟩ := this
    refine ⟨?_, ?_, le_trans hs.2 h3⟩
    · refine le_trans ?_ h1
      rw [pow_succ']
      rcases hs.1 with h | h <;> rw [h] <;> nlinarith
    · refine lt_of_lt_of_le h2 ?_
      rw [pow_succ', ← mul_assoc]
      apply Nat.mul_le_mul_right
      rcases hs.1 with h | h <;> omega
