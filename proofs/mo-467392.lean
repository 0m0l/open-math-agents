import OMAStatements.S_mo_467392
import Mathlib

-- Problem: mo-467392
-- Upstream: https://mathoverflow.net/questions/467392
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_467392 ComplexConjugate

namespace OMA.Aux_mo_467392
noncomputable section

def e (k : ℤ) (z : ℂ) : H := lp.single 2 k z

lemma mode (a : ℤ → ℂ) (k : ℤ) : (e k 1, e k (a k)) ∈ diagonal a := by
  intro j
  change e k (a k) j = a j * e k 1 j
  by_cases h : j = k
  · subst j
    simp [e]
  · simp [e, Pi.single_eq_of_ne h]

lemma test (k : ℤ) (x : H) : inner ℂ (e k 1) x = x k := by
  simp [e, lp.inner_single_left, RCLike.inner_apply]

lemma adj (a : ℤ → ℂ) :
    (diagonal a).adjoint = diagonal (fun k => conj (a k)) := by
  ext p
  rw [Submodule.mem_adjoint_iff]
  constructor
  · intro h k
    have t := sub_eq_zero.mp (h _ _ (mode a k))
    rw [test] at t
    simpa [e, lp.inner_single_left, RCLike.inner_apply, mul_comm] using t.symm
  · intro h x y hy
    apply sub_eq_zero.mpr
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro k
    have hyk : y k = a k * x k := hy k
    simp only [RCLike.inner_apply, hyk, h k, map_mul]
    ring

end
end OMA.Aux_mo_467392

open OMA.Aux_mo_467392

theorem OMA.solution : type_of% @OMA.S_mo_467392.main := by
  intro c hc
  refine ⟨?_, ?_, ?_, ?_, ⟨_, _, mode spinodal 1, ?_⟩,
    ⟨_, _, mode spinodal 2, ?_⟩, ⟨_, _, mode (spatial c) 1, ?_⟩⟩
  · rw [adj]
    congr 1
    funext k
    simp [drift]
  · rw [adj]
    congr 1
    funext k
    exact Complex.conj_ofReal _
  · rw [adj]
    intro he
    have hm := mode (spatial c) 1
    rw [← he] at hm
    have ht := congrArg Complex.im (hm 1)
    norm_num [e, spatial, drift, spinodal] at ht
    exact hc (by linarith)
  · intro x y
    constructor
    · intro h
      have hv : Memℓp (fun k => drift c k * x k) 2 := by
        apply Memℓp.mono' (lp.memℓp y)
        intro k
        have hk : y k = spatial c k * x k := h k
        rw [hk, norm_mul, norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hi : (spatial c k).im = c * (k : ℝ) := by
          simp only [spatial, Pi.add_apply, drift, spinodal, Complex.add_im,
            Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im,
            Complex.ofReal_re, zero_mul, one_mul, zero_add, add_zero]
        have hb := Complex.abs_im_le_norm (spatial c k)
        rw [hi] at hb
        simpa only [drift, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_mul] using hb
      let v : H := ⟨_, hv⟩
      refine ⟨v, y - v, fun _ => rfl, ?_, by abel⟩
      intro k
      change y k - drift c k * x k = spinodal k * x k
      have hk : y k = (drift c k + spinodal k) * x k := h k
      rw [hk, add_mul, add_sub_cancel_left]
    · rintro ⟨v, w, hv, hw, rfl⟩ k
      change v k + w k = (drift c k + spinodal k) * x k
      rw [add_mul]
      exact congrArg₂ (· + ·) (hv k) (hw k)
  · rw [test]
    norm_num [e, spinodal]
  · rw [test]
    norm_num [e, spinodal]
  · rintro ⟨v, w, he, hv, hw⟩
    have hn : (inner ℂ (e 1 1) (e 1 (spatial c 1))).re < 0 := by
      rw [test]
      norm_num [e, spatial, drift, spinodal]
    rw [he, inner_add_right, Complex.add_re, hv] at hn
    linarith
