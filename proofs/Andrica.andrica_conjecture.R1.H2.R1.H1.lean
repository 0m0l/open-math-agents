import OMAReductions.R_Andrica_andrica_conjecture_R1_H2_R1

-- Factorial coprimality certificate method adapted from the merged Oppermann proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e970f0a7e4363738ebce731cc1428e1f83ad1a11/proofs/Oppermann.oppermann_conjecture.parts.ii.R1.H2.R1.H1.R1.H1.lean

private def hasWitness (x : ℕ) : Bool :=
  (List.range' 1 58).any (fun d => decide (d < x) &&
    (Nat.gcd (x ^ 2 + d) (Nat.factorial x) == 1))

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R1_H2_R1.H1 := by
  have h₁ : (List.range' 2 333).all hasWitness := by decide +kernel
  have h₂ : (List.range' 335 333).all hasWitness := by decide +kernel
  have h₃ : (List.range' 668 333).all hasWitness := by decide +kernel
  intro x hx h
  simp only [List.all_eq_true, List.mem_range'_1] at h₁ h₂ h₃
  have check : hasWitness x = true := by
    by_cases h1 : x < 335
    · exact h₁ x (by omega)
    by_cases h2 : x < 668
    · exact h₂ x (by omega)
    · exact h₃ x (by omega)
  simp only [hasWitness, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at check
  obtain ⟨d, hd, hd'', hc⟩ := check
  have hd' := List.mem_range'_1.1 hd
  have hp : 1 < x ^ 2 + d := by nlinarith
  have hlt : x ^ 2 + d < x * (x + 1) := by
    rw [Nat.mul_add, Nat.mul_one, pow_two]
    exact Nat.add_lt_add_left hd'' _
  refine ⟨x ^ 2 + d, Finset.mem_Ioo.2 ⟨by omega, hlt⟩, ?_⟩
  by_contra hn
  have hmin := (Nat.coprime_factorial_iff hp.ne').1 hc
  have hsq := Nat.minFac_sq_le_self hp.le hn
  have hu : x * (x + 1) ≤ (x + 1) ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have hl : (x + 1) ^ 2 ≤ (x ^ 2 + d).minFac ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  omega
