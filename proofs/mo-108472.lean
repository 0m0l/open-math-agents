import OMAStatements.S_mo_108472
import Mathlib

namespace OMA_H_S
open Real

lemma d1 (k : ℝ) : deriv (fun x => exp (k * x) * sin x) = fun x => exp (k*x) * (k * sin x + cos x) := by
  funext x
  have h : HasDerivAt (fun x => exp (k * x) * sin x) (exp (k*x) * (k*1) * sin x + exp (k*x) * cos x) x :=
    (((hasDerivAt_id x).const_mul k).exp).mul (hasDerivAt_sin x)
  rw [h.deriv]; ring

lemma d2 (k x : ℝ) : deriv (deriv (fun x => exp (k * x) * sin x)) x = exp (k*x) * ((k^2-1) * sin x + 2*k*cos x) := by
  rw [d1]
  have h : HasDerivAt (fun x => exp (k * x) * (k * sin x + cos x)) (exp (k*x) * (k*1) * (k * sin x + cos x) + exp (k*x) * (k * cos x + -sin x)) x :=
    (((hasDerivAt_id x).const_mul k).exp).mul (((hasDerivAt_sin x).const_mul k).add (hasDerivAt_cos x))
  rw [h.deriv]; ring

end OMA_H_S

open Real OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_108472.main := by
  have hp := Real.pi_pos
  have h2 : π/2 ∈ Set.Ioo 0 π := ⟨by linarith, by linarith⟩
  have h4 : π/4 ∈ Set.Ioo 0 π := ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc φ ψ lam
    refine ⟨by simp [φ], by simp [φ], fun x hx => mul_pos (exp_pos _) (sin_pos_of_mem_Ioo hx),
      by simp [ψ], by simp [ψ], fun x hx => mul_pos (exp_pos _) (sin_pos_of_mem_Ioo hx), ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      simp only [φ, lam]
      rw [d2, d1]; ring
    · intro x
      simp only [ψ, lam]
      rw [d2, d1]; ring
    · rintro ⟨μ, h⟩
      have key : ∀ x ∈ Set.Ioo 0 π, (3*c^2-1+μ) * sin x = 4*c*cos x := by
        intro x hx
        have := h x hx
        simp only [φ] at this
        rw [d2, d1] at this
        have e := exp_pos (-c*x)
        apply mul_left_cancel₀ e.ne'
        linear_combination this
      have a := key _ h2
      rw [sin_pi_div_two, cos_pi_div_two] at a
      have b := key _ h4
      have a' : 3*c^2-1+μ = 0 := by linarith
      rw [a', zero_mul, cos_pi_div_four] at b
      have : (0:ℝ) < √2 / 2 := by positivity
      rcases mul_eq_zero.mp b.symm with h | h
      · exact hc (by linarith)
      · linarith
    · rintro ⟨κ, h⟩
      have key : ∀ x ∈ Set.Ioo 0 π, exp (c*x) = κ * exp (-c*x) := by
        intro x hx
        have := h x hx
        simp only [φ, ψ] at this
        apply mul_right_cancel₀ (sin_pos_of_mem_Ioo hx).ne'
        linear_combination this
      have key2 : ∀ x ∈ Set.Ioo 0 π, exp (2*c*x) = κ := by
        intro x hx
        have : exp (2*c*x) = exp (c*x) * exp (c*x) := by rw [← exp_add]; ring_nf
        rw [this]
        nth_rewrite 2 [key x hx]
        rw [mul_left_comm, ← exp_add]; ring_nf; simp
      have := exp_injective ((key2 _ h2).trans (key2 _ h4).symm)
      have : c * π = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact hc h
      · linarith
    · rintro ⟨κ, h⟩
      have key : ∀ x ∈ Set.Ioo 0 π, exp (c*x) = κ := by
        intro x hx
        have := h x hx
        simp only [ψ] at this
        exact mul_right_cancel₀ (sin_pos_of_mem_Ioo hx).ne' this
      have := exp_injective ((key _ h2).trans (key _ h4).symm)
      have : c * π = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact hc h
      · linarith
  · intro a lam φ ha hφ hpos hza heq ψ
    have hd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
    have hd' : Differentiable ℝ (deriv φ) := by
      have : ContDiff ℝ (1+1) φ := by
        rw [one_add_one_eq_two]; exact_mod_cast hφ
      exact (contDiff_succ_iff_deriv.mp this).2.2.differentiable (by norm_num)
    have hg : ∀ x : ℝ, HasDerivAt (fun x : ℝ => exp (-(x^2)/2)) (exp (-(x^2)/2) * (-x)) x := by
      intro x
      have := (((hasDerivAt_pow 2 x).neg).div_const 2).exp
      refine this.congr_deriv ?_
      simp; ring
    have p1 : deriv ψ = fun x => exp (-(x^2)/2) * (deriv φ x - x * φ x) := by
      funext x
      have : HasDerivAt ψ (exp (-(x^2)/2) * (-x) * φ x + exp (-(x^2)/2) * deriv φ x) x :=
        (hg x).mul (hd x).hasDerivAt
      rw [this.deriv]; ring
    have p2 : ∀ x, deriv (deriv ψ) x = exp (-(x^2)/2) * (deriv (deriv φ) x - 2*x*deriv φ x + (x^2-1) * φ x) := by
      intro x
      rw [p1]
      have : HasDerivAt (fun x => exp (-(x^2)/2) * (deriv φ x - x * φ x)) (exp (-(x^2)/2) * (-x) * (deriv φ x - x * φ x) + exp (-(x^2)/2) * (deriv (deriv φ) x - (1 * φ x + x * deriv φ x))) x :=
        (hg x).mul ((hd' x).hasDerivAt.sub ((hasDerivAt_id x).mul (hd x).hasDerivAt))
      rw [this.deriv]; ring
    have h0 : (0:ℝ) ∈ Set.Ioo (-a) a := ⟨by linarith, ha⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [p2, p1]
      simp only [ψ]
      linear_combination (exp (-(x^2)/2)) * heq x hx
    · rintro ⟨κ, h⟩
      have key : ∀ x ∈ Set.Ioo (-a) a, exp (-(x^2)/2) = κ := by
        intro x hx
        exact mul_right_cancel₀ (hpos x hx).ne' (h x hx)
      have hh : a/2 ∈ Set.Ioo (-a) a := ⟨by linarith, by linarith⟩
      have := exp_injective ((key _ h0).trans (key _ hh).symm)
      have : 0 < a^2 := by positivity
      nlinarith
    · rintro ⟨μ, h⟩
      have key : ∀ x ∈ Set.Ioo (-a) a, 2*x*deriv φ x + (1-lam+μ) * φ x = 0 := by
        intro x hx
        linear_combination h x hx - heq x hx
      have k0 := key 0 h0
      have hk : 1-lam+μ = 0 := by
        have : (1-lam+μ) * φ 0 = 0 := by linear_combination k0
        exact (mul_eq_zero.mp this).resolve_right (hpos 0 h0).ne'
      have hz : ∀ x ∈ Set.Ioo 0 a, deriv φ x = 0 := by
        intro x hx
        have := key x ⟨by linarith [hx.1], hx.2⟩
        rw [hk, zero_mul, add_zero] at this
        exact (mul_eq_zero.mp this).resolve_left (by linarith [hx.1])
      obtain ⟨y, hy, e⟩ := exists_deriv_eq_slope φ ha hd.continuous.continuousOn hd.differentiableOn
      rw [hz y hy, hza, sub_zero] at e
      have : (0 - φ 0) / a < 0 := div_neg_of_neg_of_pos (by linarith [hpos 0 h0]) ha
      linarith
  · intro c _ φ
    have q1 : ∀ x y : ℝ, deriv (deriv (fun s => φ (s, y))) x = -(sin x * sin y) := by
      intro x y
      have : deriv (fun s => φ (s, y)) = fun s => cos s * sin y := by
        funext s; exact ((hasDerivAt_sin s).mul_const (sin y)).deriv
      rw [this, ((hasDerivAt_cos x).mul_const _).deriv]; ring
    have q2 : ∀ x y : ℝ, deriv (deriv (fun t => φ (x, t))) y = -(sin x * sin y) := by
      intro x y
      have : deriv (fun t => φ (x, t)) = fun t => sin x * cos t := by
        funext s; exact ((hasDerivAt_sin s).const_mul (sin x)).deriv
      rw [this, ((hasDerivAt_cos y).const_mul _).deriv]; ring
    have q3 : ∀ x y : ℝ, deriv (fun s => deriv (fun t => φ (s, t)) y) x = cos x * cos y := by
      intro x y
      have : (fun s => deriv (fun t => φ (s, t)) y) = fun s => sin s * cos y := by
        funext s; exact ((hasDerivAt_sin y).const_mul (sin s)).deriv
      rw [this, ((hasDerivAt_sin x).mul_const _).deriv]
    constructor
    · rintro ⟨lam, h⟩
      have a := h _ h2 _ h2
      have b := h _ h4 _ h4
      rw [q1, q2, q3] at a b
      simp only [φ, sin_pi_div_two, cos_pi_div_two] at a
      have hl : lam = 2 := by linarith
      simp only [φ, hl, sin_pi_div_four, cos_pi_div_four] at b
      have s : √2/2 * (√2/2) = (1/2 : ℝ) := by
        have := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
        linear_combination this/4
      rw [s] at b
      linarith
    · rintro rfl
      refine ⟨2, fun x _ y _ => ?_⟩
      rw [q1, q2]
      simp only [φ]; ring
  · intro φ ρ
    have r : deriv ρ = fun y => 2 * sin y * cos y := by
      funext y
      have : HasDerivAt ρ ((2:ℕ) * sin y ^ (2-1) * cos y) y := (hasDerivAt_sin y).pow 2
      rw [this.deriv]; simp
    constructor
    · intro x hx
      have : (fun y => deriv ρ y - 2 * (deriv φ y / φ y) * ρ y) =ᶠ[nhds x] fun _ => (0:ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        have := (sin_pos_of_mem_Ioo hy).ne'
        rw [r]
        simp only [ρ, φ, Real.deriv_sin]
        field_simp
        ring
      rw [this.deriv_eq]; simp
    · intro h
      have := h _ h2
      have e : (fun y => deriv φ y - 2 * (deriv φ y / φ y) * φ y) =ᶠ[nhds (π/2)] fun y => -cos y := by
        filter_upwards [isOpen_Ioo.mem_nhds h2] with y hy
        have := (sin_pos_of_mem_Ioo hy).ne'
        simp only [φ, Real.deriv_sin]
        field_simp
        ring
      rw [e.deriv_eq, (hasDerivAt_cos _).fun_neg.deriv, sin_pi_div_two] at this
      norm_num at this
