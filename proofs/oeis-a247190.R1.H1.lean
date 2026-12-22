import OMAReductions.R_oeis_a247190_R1
import Mathlib

theorem fact_refl (p : ℕ) [Fact p.Prime] :
    ∀ k : ℕ, k ≤ p - 1 → ((k.factorial * (p - 1 - k).factorial : ℕ) : ZMod p) = (-1) ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [ZMod.wilsons_lemma]
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have hp := (Fact.out : p.Prime).two_le
    have e : p - 1 - k = (p - 1 - (k + 1)) + 1 := by omega
    rw [e, Nat.factorial_succ] at h1
    have hc : ((p - 1 - (k + 1) + 1 : ℕ) : ZMod p) = -((k : ZMod p) + 1) := by
      have : (p - 1 - (k + 1) + 1 : ℕ) + (k + 1) = p := by omega
      have h2 : (((p - 1 - (k + 1) + 1 : ℕ) + (k + 1) : ℕ) : ZMod p) = 0 := by
        rw [this]; exact ZMod.natCast_self p
      push_cast at h2 ⊢
      linear_combination h2
    push_cast at hc h1 ⊢
    rw [hc] at h1
    rw [Nat.factorial_succ]
    push_cast
    rw [pow_succ] at h1 ⊢
    linear_combination (-1 : ZMod p) * h1

theorem OMA.solution : OMA.R_oeis_a247190_R1.H1 := by
  intro p hp h5 h4
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h, hh⟩ : ∃ h, p = 2 * h + 1 := ⟨(p - 1) / 2, by omega⟩
  have key := fact_refl p h (by omega)
  have e : p - 1 - h = h := by omega
  rw [e] at key
  have hsq : ((h.factorial : ℕ) : ZMod p) * (h.factorial : ZMod p) = 1 := by
    push_cast at key
    rw [key]
    have : Even (h + 1) := by
      rw [Nat.even_iff]; omega
    exact this.neg_one_pow
  have wil : ((p - 1).factorial : ZMod p) = -1 := ZMod.wilsons_lemma p
  have k1 := fact_refl p 1 (by omega)
  have hp2 : ((p - 2).factorial : ZMod p) = 1 := by
    have : p - 1 - 1 = p - 2 := by omega
    rw [this] at k1
    simpa using k1
  rcases mul_self_eq_one_iff.mp hsq with h1 | h1
  · refine ⟨h, p - 2, by omega, by omega, by omega, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff']
    rw [h1, hp2]
  · refine ⟨h, p - 1, by omega, by omega, by omega, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff']
    rw [h1, wil]
