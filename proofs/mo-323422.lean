import OMAStatements.S_mo_323422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_323422.main := by
  intro g b hb hg
  have hb1 : (0:ℝ) < 1 + 2 * b := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have h1 : 1 + 2 * b ≤ (1 + 2 * b) * Real.exp (2 * t) := by
      have : (1:ℝ) ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
      nlinarith
    unfold OMA.S_mo_323422.sol
    rw [if_pos h1, div_self hb1.ne']
    simp
  · intro x hx hxb
    unfold OMA.S_mo_323422.sol
    rw [if_neg]
    simp only [mul_zero, Real.exp_zero, mul_one, not_le]
    linarith
  · intro t x ht hx hxb hne
    have hx1 : (0:ℝ) < 1 + 2 * x := by linarith
    have hcs : ContinuousAt (fun s : ℝ => (1 + 2 * x) * Real.exp (2 * s)) t := by fun_prop
    have hcy : ContinuousAt (fun y : ℝ => (1 + 2 * y) * Real.exp (2 * t)) x := by fun_prop
    rcases lt_or_gt_of_ne hne with h | h
    · have e1 : (fun s => OMA.S_mo_323422.sol g b s x) =ᶠ[nhds t] fun _ => (0:ℝ) := by
        filter_upwards [hcs.eventually_lt continuousAt_const h] with s hs
        simp [OMA.S_mo_323422.sol, not_le.mpr hs]
      have e2 : (fun y => (1 + 2 * y) * OMA.S_mo_323422.sol g b t y) =ᶠ[nhds x]
          fun _ => (0:ℝ) := by
        filter_upwards [hcy.eventually_lt continuousAt_const h] with y hy
        simp [OMA.S_mo_323422.sol, not_le.mpr hy]
      refine ⟨e1.differentiableAt_iff.mpr (differentiableAt_const _),
        e2.differentiableAt_iff.mpr (differentiableAt_const _), ?_⟩
      rw [e1.deriv_eq, e2.deriv_eq]
      simp
    · set A : ℝ := t + Real.log ((1 + 2 * x) / (1 + 2 * b)) / 2 with hA
      have e1 : (fun s => OMA.S_mo_323422.sol g b s x) =ᶠ[nhds t]
          fun s => (1 + 2 * b) / (1 + 2 * x) *
            g (s + Real.log ((1 + 2 * x) / (1 + 2 * b)) / 2) := by
        filter_upwards [continuousAt_const.eventually_lt hcs h] with s hs
        simp [OMA.S_mo_323422.sol, hs.le]
      have e2 : (fun y => (1 + 2 * y) * OMA.S_mo_323422.sol g b t y) =ᶠ[nhds x]
          fun y => (1 + 2 * b) * g (t + Real.log ((1 + 2 * y) / (1 + 2 * b)) / 2) := by
        have hpos : ∀ᶠ y : ℝ in nhds x, 0 < 1 + 2 * y := by
          have hc : ContinuousAt (fun y : ℝ => 1 + 2 * y) x := by fun_prop
          exact continuousAt_const.eventually_lt hc hx1
        filter_upwards [continuousAt_const.eventually_lt hcy h, hpos] with y hy hy0
        simp only [OMA.S_mo_323422.sol, if_pos hy.le]
        field_simp
      have d1 : HasDerivAt (fun s => OMA.S_mo_323422.sol g b s x)
          ((1 + 2 * b) / (1 + 2 * x) * deriv g A) t := by
        have h0 : HasDerivAt g (deriv g A) (t + Real.log ((1 + 2 * x) / (1 + 2 * b)) / 2) :=
          (hg A).hasDerivAt
        exact ((h0.comp_add_const t _).const_mul _).congr_of_eventuallyEq e1
      have d2 : HasDerivAt (fun y => (1 + 2 * y) * OMA.S_mo_323422.sol g b t y)
          ((1 + 2 * b) / (1 + 2 * x) * deriv g A) x := by
        have i1 : HasDerivAt (fun y : ℝ => (1 + 2 * y) / (1 + 2 * b)) (2 / (1 + 2 * b)) x := by
          have := (((hasDerivAt_id x).const_mul 2).const_add 1).div_const (1 + 2 * b)
          simpa using this
        have hne' : (1 + 2 * x) / (1 + 2 * b) ≠ 0 := (div_pos hx1 hb1).ne'
        have i2 : HasDerivAt (fun y : ℝ => t + Real.log ((1 + 2 * y) / (1 + 2 * b)) / 2)
            (1 / (1 + 2 * x)) x := by
          have := ((i1.log hne').div_const 2).const_add t
          exact this.congr_deriv (by field_simp)
        have h0 : HasDerivAt g (deriv g A) (t + Real.log ((1 + 2 * x) / (1 + 2 * b)) / 2) :=
          (hg A).hasDerivAt
        have i3 := (h0.comp x i2).const_mul (1 + 2 * b)
        have i4 : HasDerivAt
            (fun y => (1 + 2 * b) * g (t + Real.log ((1 + 2 * y) / (1 + 2 * b)) / 2))
            ((1 + 2 * b) / (1 + 2 * x) * deriv g A) x := by
          exact i3.congr_deriv (by field_simp)
        exact i4.congr_of_eventuallyEq e2
      exact ⟨d1.differentiableAt, d2.differentiableAt, by rw [d1.deriv, d2.deriv]⟩
