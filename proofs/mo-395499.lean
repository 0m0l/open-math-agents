import OMAStatements.S_mo_395499

open Matrix OMA.S_mo_395499
open scoped NNReal ENNReal Matrix.Norms.Frobenius

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395499.main) := by
  rintro ⟨c, hc⟩
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let τ := a * b
  have hlen : cayley (1 : Equiv.Perm (Fin 3)) τ ≤ 2 := by
    apply Nat.sInf_le
    refine ⟨[a, b], rfl, ?_, by simp [τ]⟩
    intro p hp
    simp at hp
    rcases hp with rfl | rfl
    · exact ⟨0, 1, by decide, rfl⟩
    · exact ⟨1, 2, by decide, rfl⟩
  have hlower : edist (1 : Mat 3) (τ.permMatrix ℝ) ≤ intrinsic 1 (τ.permMatrix ℝ) := by
    unfold intrinsic
    apply le_iInf
    intro f
    have he := eVariationOn.edist_le f.val
      (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    rwa [f.property.2.1, f.property.2.2.1] at he
  have hnorm : ‖(1 : Mat 3) - τ.permMatrix ℝ‖ = Real.sqrt 6 := by
    have hτ : τ.permMatrix ℝ = !![0, 1, 0; 0, 0, 1; 1, 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hτ, frobenius_norm_def, Real.sqrt_eq_rpow]
    congr 1
    norm_num [Fin.sum_univ_three, Matrix.sub_apply, Matrix.one_apply, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Real.rpow_two, Real.norm_eq_abs,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  have hedge : (2 : ℝ≥0∞) < edist (1 : Mat 3) (τ.permMatrix ℝ) := by
    rw [edist_dist, dist_eq_norm, hnorm, ← ENNReal.ofReal_ofNat]
    apply (ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.2 (by norm_num))).mpr
    have hsq : (Real.sqrt 6) ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (6 : ℝ)]
  have hupper : intrinsic 1 (τ.permMatrix ℝ) ≤ (cayley (1 : Equiv.Perm (Fin 3)) τ : ℝ≥0∞) := by
    simpa using (hc 3 1 τ).1
  have hle : (cayley (1 : Equiv.Perm (Fin 3)) τ : ℝ≥0∞) ≤ 2 := by exact_mod_cast hlen
  exact hedge.not_ge (hlower.trans (hupper.trans hle))
