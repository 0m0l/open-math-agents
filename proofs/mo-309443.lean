import OMAStatements.S_mo_309443
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309443.main := by
  intro H _ _ ι hι ⟨A, hA⟩
  have hf : ∀ n : ℕ, (fun x : ℝ => Real.cos (n * x)) ∈ OMA.S_mo_309443.shears := by
    intro n
    refine ⟨by fun_prop, fun x => ?_⟩
    show Real.cos (n * (x + 2 * Real.pi)) = Real.cos (n * x)
    rw [mul_add]
    exact (Real.cos_periodic.nat_mul n) (n * x)
  have hd1 : ∀ n : ℕ, deriv (fun x : ℝ => Real.cos (n * x)) = fun x => -(n * Real.sin (n * x)) := by
    intro n; funext x
    have := ((hasDerivAt_id x).const_mul (n : ℝ)).cos
    simpa [mul_comm] using this.deriv
  have hd2 : ∀ n : ℕ, deriv (fun x => -((n : ℝ) * Real.sin (n * x))) =
      fun x => -(n : ℝ) ^ 2 * Real.cos (n * x) := by
    intro n; funext x
    have h := (((hasDerivAt_id x).const_mul (n : ℝ)).sin.const_mul (n : ℝ)).neg
    have h' : HasDerivAt (fun x : ℝ => -((n : ℝ) * Real.sin (n * x)))
        (-((n : ℝ) * (Real.cos ((n : ℝ) * id x) * ((n : ℝ) * 1)))) x := h
    rw [h'.deriv]; simp only [id]; ring
  have key : ∀ n : ℕ, (n : ℝ) ^ 2 ≤ ‖A‖ := by
    intro n
    let f : OMA.S_mo_309443.shears := ⟨_, hf n⟩
    let g : OMA.S_mo_309443.shears := (-(n : ℝ) ^ 2) • f
    have hg : (g : ℝ → ℝ) = deriv (deriv (f : ℝ → ℝ)) := by
      show (fun x => (-(n : ℝ) ^ 2) * Real.cos (n * x)) = _
      show _ = deriv (deriv (fun x : ℝ => Real.cos (n * x)))
      rw [hd1, hd2]
    have hAf := hA f g hg
    rw [map_smul] at hAf
    have hne : ι f ≠ 0 := by
      intro h0
      have : f = 0 := hι (h0.trans (map_zero ι).symm)
      have := congrArg (fun φ : OMA.S_mo_309443.shears => (φ : ℝ → ℝ) 0) this
      simp [f] at this
    have hpos : 0 < ‖ι f‖ := norm_pos_iff.mpr hne
    have h1 := A.le_opNorm (ι f)
    rw [hAf, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)] at h1
    exact le_of_mul_le_mul_right h1 hpos
  have := key (⌈‖A‖⌉₊ + 1)
  have h2 : ‖A‖ ≤ ⌈‖A‖⌉₊ := Nat.le_ceil _
  push_cast at this
  nlinarith [Nat.cast_nonneg (α := ℝ) ⌈‖A‖⌉₊]
