import OMAStatements.S_mo_477957
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring

open Complex OMA.S_mo_477957

theorem OMA.solution : type_of% @OMA.S_mo_477957.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d h ω α a0 at1 att ax axx φ hh hw E utt uxx
    have hn : ‖E * a0‖ ^ 2 = h⁻¹ * ‖a0‖ ^ 2 := by
      unfold E
      rw [norm_mul, norm_mul, norm_exp_I_mul_ofReal, mul_one, norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hh.le]
    have hw' : ∑ k, (ω k : ℂ) ^ 2 = 1 := by
      exact_mod_cast hw
    have hs : ∑ k, uxx k = E * (-(1 / (h : ℂ) ^ 2) * a0 +
        (2 * I / (h : ℂ)) * (∑ k, (ω k : ℂ) * ax k) + ∑ k, axx k) := by
      unfold uxx
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      push_cast
      congr 3
      · rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.sum_div, hw']
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
    rw [hs, hn]
    unfold utt
    push_cast
    ring
  · intro h c f f' s _ hf
    have hd := (((((hasDerivAt_id' s).const_mul c).div_const h).ofReal_comp.const_mul I).cexp.const_mul
      (((Real.sqrt h)⁻¹ : ℝ) : ℂ)).mul hf
    unfold wkbOsc
    convert hd using 1 <;> try rfl
    push_cast
    ring
  · intro b α hb s
    have hd (x : ℝ) : HasDerivAt (fun t => ‖b t‖ ^ 2) 0 x := by
      convert (hb x).norm_sq using 1
      rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply, mul_assoc _ (b x), Complex.mul_conj]
      simp [-Complex.ofReal_pow]
    exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv) s 0
  · intro b₀ α A hA
    let b := fun s => b₀ * exp (-(I / 2) * ((‖b₀‖ ^ 2 : ℝ) : ℂ) * ((A s - A 0 : ℝ) : ℂ))
    have hn (s : ℝ) : ‖b s‖ ^ 2 = ‖b₀‖ ^ 2 := by
      simp [b, norm_exp, -Complex.ofReal_pow]
    refine ⟨b, by simp [b], hn, ?_⟩
    intro s
    rw [hn]
    have hd := (((hA s).sub_const (A 0)).ofReal_comp.const_mul
      (-(I / 2) * ((‖b₀‖ ^ 2 : ℝ) : ℂ))).cexp.const_mul b₀
    unfold b
    convert hd using 1 <;> try rfl
    ring
