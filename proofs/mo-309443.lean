import OMAStatements.S_mo_309443
import Mathlib

/-!
If such a bounded `A` existed, apply it to `f = sin (n x)`, whose second derivative is `-(n^2) f`.
Then `n^2 ‖ι f‖ ≤ ‖A‖ ‖ι f‖` with `ι f ≠ 0`, so `n^2 ≤ ‖A‖` for every `n ≥ 1`: impossible.
-/

theorem OMA.solution : type_of% @OMA.S_mo_309443.main := by
  intro H _ _ ι hι ⟨A, hA⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (‖A‖ + 1)
  have hn1 : (1 : ℝ) < n := by linarith [norm_nonneg A]
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hs : (fun x : ℝ => Real.sin ((n : ℝ) * x)) ∈ OMA.S_mo_309443.shears := by
    show ContDiff ℝ ⊤ (fun x : ℝ => Real.sin ((n : ℝ) * x)) ∧
      Function.Periodic (fun x : ℝ => Real.sin ((n : ℝ) * x)) (2 * Real.pi)
    refine ⟨Real.contDiff_sin.comp (contDiff_const.mul contDiff_id), fun x => ?_⟩
    show Real.sin ((n : ℝ) * (x + 2 * Real.pi)) = Real.sin ((n : ℝ) * x)
    rw [mul_add]
    exact Real.sin_add_nat_mul_two_pi _ n
  let f : OMA.S_mo_309443.shears := ⟨fun x : ℝ => Real.sin ((n : ℝ) * x), hs⟩
  have hd1 : deriv (fun x : ℝ => Real.sin ((n : ℝ) * x)) =
      fun x => (n : ℝ) * Real.cos ((n : ℝ) * x) := by
    funext x
    rw [((hasDerivAt_id' x).const_mul (n : ℝ)).sin.deriv]
    ring
  have hd2 : deriv (fun x : ℝ => (n : ℝ) * Real.cos ((n : ℝ) * x)) =
      fun x => -((n : ℝ) ^ 2 * Real.sin ((n : ℝ) * x)) := by
    funext x
    rw [(((hasDerivAt_id' x).const_mul (n : ℝ)).cos.const_mul (n : ℝ)).deriv]
    ring
  have hg : (((-(n : ℝ) ^ 2) • f : OMA.S_mo_309443.shears) : ℝ → ℝ) =
      deriv (deriv (f : ℝ → ℝ)) := by
    funext x
    show -(n : ℝ) ^ 2 * Real.sin ((n : ℝ) * x) =
      deriv (deriv (fun x : ℝ => Real.sin ((n : ℝ) * x))) x
    rw [hd1, hd2]
    ring
  have hAf := hA f _ hg
  have hf0 : ι f ≠ 0 := by
    intro h
    have h0 : f = 0 := hι (h.trans (map_zero ι).symm)
    have h2 : Real.sin ((n : ℝ) * (Real.pi / (2 * n))) = 0 :=
      congrArg (fun u : OMA.S_mo_309443.shears => (u : ℝ → ℝ) (Real.pi / (2 * n))) h0
    rw [mul_div_assoc', mul_comm (2 : ℝ), mul_div_mul_left _ _ hn0, Real.sin_pi_div_two] at h2
    exact one_ne_zero h2
  have hpos : 0 < ‖ι f‖ := norm_pos_iff.mpr hf0
  have key := A.le_opNorm (ι f)
  rw [hAf, map_smul, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (sq_nonneg (n : ℝ))] at key
  have h3 : (n : ℝ) ^ 2 ≤ ‖A‖ := le_of_mul_le_mul_right key hpos
  nlinarith
