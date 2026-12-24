import OMAReductions.R_oeis_a069197_R1

open OMA.S_oeis_a069197 OMA.R_oeis_a069197_R1

private lemma step_dvd_input (s : ℕ) : step s ∣ s := by
  unfold step
  split_ifs <;> first | exact Nat.div_dvd_of_dvd (by assumption) | exact dvd_rfl

private lemma adjacent_coprime (n : ℕ) : (a (n + 1)).Coprime (a (n + 2)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (a (n + 2)).Coprime (a (n + 3))
    rw [a_rec]
    exact (Nat.coprime_self_add_right.mpr ih.symm).of_dvd_right (step_dvd_input _)

private lemma tail_lower_bound (n : ℕ) : 2 ≤ a (n + 2) ∧ 2 ≤ a (n + 3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h₂, h₃⟩ := ih
    refine ⟨h₃, ?_⟩
    change 2 ≤ a (n + 4)
    have h := step_le (a_rec (n + 1)).symm
    change a (n + 3) + a (n + 2) ≤ 3 * a (n + 4) at h
    omega

theorem OMA.solution : OMA.R_oeis_a069197_R1.H1 := by
  intro N c
  by_contra! ht
  have h₁ := ht (N + 2) (by omega)
  have h₂ := ht (N + 3) (by omega)
  have hc := adjacent_coprime (N + 1)
  rw [h₁, h₂] at hc
  have he : c = 1 := by simpa [Nat.Coprime] using hc
  have hbound := (tail_lower_bound N).1
  omega
