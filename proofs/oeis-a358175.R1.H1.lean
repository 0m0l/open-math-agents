import OMAReductions.R_oeis_a358175_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a358175

private theorem next_pos (l : List ℕ) (hj : 1 < (l.map aliquot).sum) : 0 < next l := by
  let j := (l.map aliquot).sum
  have hj' : 1 < j := hj
  have hmem : {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k j}.Nonempty := by
    refine ⟨j * (l.sum + 1), by positivity, ?_, ?_⟩
    · intro h
      have h₁ := List.single_le_sum (fun x _ => Nat.zero_le x) _ h
      have h₂ : l.sum + 1 ≤ j * (l.sum + 1) := by
        simpa using Nat.mul_le_mul_right (l.sum + 1) (show 1 ≤ j by omega)
      omega
    · rw [Nat.gcd_eq_right_iff_dvd.mpr (dvd_mul_right j (l.sum + 1))]
      exact hj'
  exact (Nat.sInf_mem hmem).1

private theorem terms_sum (k : ℕ) : 1 < ((terms k).map aliquot).sum := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    simp only [terms, List.map_cons, List.sum_cons]
    omega

private theorem terms_pos (k : ℕ) : ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    simp only [terms, List.mem_cons, forall_eq_or_imp]
    exact ⟨next_pos _ (terms_sum k), ih⟩

private theorem terms_length (k : ℕ) : (terms k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [terms, List.length_cons, ih] <;> omega

theorem OMA.solution : OMA.R_oeis_a358175_R1.H1 := by
  intro n hn
  change 1 ≤ n at hn
  change 1 ≤ (terms (n - 1)).reverse.getD (n - 1) 0
  have hi : n - 1 < (terms (n - 1)).reverse.length := by
    rw [List.length_reverse, terms_length]
    omega
  rw [List.getD_eq_getElem _ _ hi]
  exact terms_pos _ _ (List.mem_reverse.mp (List.getElem_mem hi))

