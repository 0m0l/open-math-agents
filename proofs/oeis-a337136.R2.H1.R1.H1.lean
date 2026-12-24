import OMAReductions.R_oeis_a337136_R2_H1_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a337136 OMA.R_oeis_a337136_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a337136_R2_H1_R1.H1 := by
  intro a _ N hN ho k
  have hpair : ∀ i, N - 2 ≤ i → a i % 2 ≠ a (i + 1) % 2 := by
    intro i hi
    have h := ho (i + 2) (by omega)
    have e1 : i + 2 - 2 = i := by omega
    have e2 : i + 2 - 1 = i + 1 := by omega
    rw [e1, e2] at h
    omega
  induction k with
  | zero =>
    simp only [mul_zero, add_zero]
    exact ⟨True.intro, (hpair _ (le_refl _)).symm⟩
  | succ k ih =>
    have e : N - 2 + 2 * (k + 1) = (N - 2 + 2 * k + 1) + 1 := by omega
    have h1 := hpair (N - 2 + 2 * k) (by omega)
    have h2 := hpair (N - 2 + 2 * k + 1) (by omega)
    change a (N - 2 + 2 * (k + 1)) % 2 = _ ∧ _
    rw [e]
    have h3 := hpair (N - 2 + 2 * k + 1 + 1) (by omega)
    omega

