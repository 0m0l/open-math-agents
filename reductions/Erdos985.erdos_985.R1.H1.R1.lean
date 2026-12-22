import OMAReductions.R_Erdos985_erdos_985_R1

open scoped BigOperators

namespace OMA.R_Erdos985_erdos_985_R1_H1_R1

/-- Nonvanishing in the right half of the critical strip at conductor one. -/
def H1 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0

/-- Nonvanishing in the same strip for primitive characters of conductor greater than one. -/
def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M] (ψ : DirichletCharacter ℂ M),
    ψ.IsPrimitive → 1 < M →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → ψ.LFunction s ≠ 0

theorem main : H1 → H2 → OMA.R_Erdos985_erdos_985_R1.H1 := by
  intro hζ hDir N _ χ s hs hχs
  by_cases hsge : 1 ≤ s.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hχs hsge
  have hslt : s.re < 1 := lt_of_not_ge hsge
  have hsne : s ≠ 1 := by
    rintro rfl
    norm_num at hslt
  have hprimitive :
      ∀ (M : ℕ) [NeZero M] (ψ : DirichletCharacter ℂ M),
        ψ.IsPrimitive → ψ.LFunction s ≠ 0 := by
    intro M _ ψ hψ
    rcases eq_or_ne M 1 with rfl | hM
    · rw [DirichletCharacter.LFunction_modOne_eq]
      exact hζ s hs hslt
    · have hM0 : M ≠ 0 := NeZero.ne M
      exact hDir M ψ hψ (by omega) s hs hslt
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hfactor := DirichletCharacter.LFunction_changeLevel
    χ.conductor_dvd_level χ.primitiveCharacter (s := s) (Or.inr hsne)
  rw [χ.changeLevel_primitiveCharacter] at hfactor
  rw [hfactor]
  refine mul_ne_zero
    (hprimitive χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive) ?_
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpow : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp'.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp'.one_lt)
      (by linarith)
  have hterm : ‖χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (χ.primitiveCharacter.norm_le_one (p : ZMod χ.conductor))).trans_lt hpow
  apply sub_ne_zero.mpr
  intro heq
  have hnorm := congrArg (fun z : ℂ => ‖z‖) heq
  rw [norm_one] at hnorm
  exact (ne_of_gt hterm) hnorm

end OMA.R_Erdos985_erdos_985_R1_H1_R1
