import OMAStatements.S_mo_227091
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open OMA.S_mo_227091

theorem OMA.solution : type_of% @OMA.S_mo_227091.main := by
  refine ⟨?_, ?_⟩
  · intro A B κ θ σ μ t hA hB
    have hdt : ∀ x : ℝ,
        deriv (fun s => cirAnsatz A B s x) t =
          (-deriv A t - deriv B t * x) * cirAnsatz A B t x := by
      intro x
      have h1 : HasDerivAt (fun s => -A s - B s * x) (-deriv A t - deriv B t * x) t :=
        hA.hasDerivAt.neg.sub (hB.hasDerivAt.mul_const x)
      have h2 := h1.exp
      simp only [cirAnsatz]
      rw [h2.deriv, mul_comm]
    have hdx_fun : deriv (fun y => cirAnsatz A B t y) =
        fun y => (-B t) * cirAnsatz A B t y := by
      ext y
      have hmul : HasDerivAt (fun z => B t * z) (B t) y := by
        simpa using (hasDerivAt_id y).const_mul (B t)
      have h1 : HasDerivAt (fun z => -A t - B t * z) (-B t) y :=
        hmul.const_sub (-A t)
      have h2 := h1.exp
      simp only [cirAnsatz]
      rw [h2.deriv, mul_comm]
    have hdxx : ∀ x : ℝ,
        deriv (deriv (fun y => cirAnsatz A B t y)) x = (B t) ^ 2 * cirAnsatz A B t x := by
      intro x
      rw [hdx_fun]
      have hmul : HasDerivAt (fun z => B t * z) (B t) x := by
        simpa using (hasDerivAt_id x).const_mul (B t)
      have h1 : HasDerivAt (fun z => -A t - B t * z) (-B t) x :=
        hmul.const_sub (-A t)
      have h2 := h1.exp.const_mul (-B t)
      simp only [cirAnsatz]
      rw [h2.deriv]
      ring
    constructor
    · intro hpde
      have hcoeff : ∀ x : ℝ,
          -deriv A t - deriv B t * x =
            κ * (θ - x) * (-B t) + (1 / 2 : ℝ) * σ ^ 2 * x * (B t) ^ 2 - μ * x := by
        intro x
        have hx := hpde x
        rw [hdt x, hdxx x, hdx_fun] at hx
        dsimp only at hx
        have hpos : cirAnsatz A B t x ≠ 0 := Real.exp_ne_zero _
        apply mul_right_cancel₀ hpos
        linarith
      have h0 := hcoeff 0
      have h1 := hcoeff 1
      constructor <;> linarith
    · rintro ⟨hA', hB'⟩ x
      rw [hdt x, hdxx x, hdx_fun]
      dsimp only
      rw [hA', hB']
      ring
  · intro κ σ μ hdisc hσμ
    set γ : ℝ := Real.sqrt (κ ^ 2 + 2 * σ ^ 2 * μ)
    have hγ_pos : 0 < γ := Real.sqrt_pos.mpr hdisc
    have hγ_sq : γ ^ 2 = κ ^ 2 + 2 * σ ^ 2 * μ := Real.sq_sqrt (le_of_lt hdisc)
    have hγ_ge_negκ : 0 ≤ γ + κ := by
      have hsq : κ ^ 2 ≤ γ ^ 2 := by linarith
      nlinarith
    refine ⟨?_, ?_⟩
    · simp only [cirB, mul_zero, Real.exp_zero, sub_self, mul_zero, zero_div]
    · intro t ht
      have hexp_ge1 : 1 ≤ Real.exp (γ * t) := Real.one_le_exp (mul_nonneg (le_of_lt hγ_pos) ht)
      have hD_pos : 0 < (γ + κ) * (Real.exp (γ * t) - 1) + 2 * γ := by nlinarith
      have hD_ne : (γ + κ) * (Real.exp (γ * t) - 1) + 2 * γ ≠ 0 := ne_of_gt hD_pos
      have hγt : HasDerivAt (fun s => γ * s) γ t := by
        simpa using (hasDerivAt_id t).const_mul γ
      have hexp : HasDerivAt (fun s => Real.exp (γ * s)) (Real.exp (γ * t) * γ) t := hγt.exp
      have hsub : HasDerivAt (fun s => Real.exp (γ * s) - 1) (Real.exp (γ * t) * γ) t :=
        hexp.sub_const 1
      have hN : HasDerivAt (fun s => 2 * μ * (Real.exp (γ * s) - 1))
          (2 * μ * (Real.exp (γ * t) * γ)) t := hsub.const_mul (2 * μ)
      have hD : HasDerivAt (fun s => (γ + κ) * (Real.exp (γ * s) - 1) + 2 * γ)
          ((γ + κ) * (Real.exp (γ * t) * γ)) t :=
        (hsub.const_mul (γ + κ)).add_const (2 * γ)
      have hdiv := hN.div hD hD_ne
      have hval :
          (2 * μ * (Real.exp (γ * t) * γ) * ((γ + κ) * (Real.exp (γ * t) - 1) + 2 * γ) -
            2 * μ * (Real.exp (γ * t) - 1) * ((γ + κ) * (Real.exp (γ * t) * γ))) /
            ((γ + κ) * (Real.exp (γ * t) - 1) + 2 * γ) ^ 2 =
          -κ * cirB κ σ μ t - (1 / 2 : ℝ) * σ ^ 2 * (cirB κ σ μ t) ^ 2 + μ := by
        dsimp only [cirB]
        change (2 * μ * (Real.exp (γ * t) * γ) * ((γ + κ) * (Real.exp (γ * t) - 1) + 2 * γ) -
            2 * μ * (Real.exp (γ * t) - 1) * ((γ + κ) * (Real.exp (γ * t) * γ))) /
            ((γ + κ) * (Real.exp (γ * t) - 1) + 2 * γ) ^ 2 =
          -κ * (2 * μ * (Real.exp (γ * t) - 1) / ((γ + κ) * (Real.exp (γ * t) - 1) + 2 * γ)) -
            (1 / 2 : ℝ) * σ ^ 2 *
              (2 * μ * (Real.exp (γ * t) - 1) / ((γ + κ) * (Real.exp (γ * t) - 1) + 2 * γ)) ^ 2 +
            μ
        field_simp [hD_ne]
        linear_combination -μ * (Real.exp (γ * t) - 1) ^ 2 * hγ_sq
      rw [← hval]
      exact hdiv
