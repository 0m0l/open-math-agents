import OMAStatements.S_mo_267520
import Mathlib

/-!
The function `a` is `Real.smoothTransition`, smooth, constant `0` on `(-∞, 0]` and `1` on `[1, ∞)`,
so its derivative vanishes outside `[0, 1]`. Hamilton's equations are checked by computing the
derivatives directly. The map `C = -id` is linear with derivative `-id`, which preserves `omega`,
and evaluating at the origin shows `C ∘ S ∘ C ≠ S`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_267520.main := by
  have hda : ∀ t, HasDerivAt OMA.S_mo_267520.a (OMA.S_mo_267520.b t) t := fun t =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)).differentiableAt.hasDerivAt
  refine ⟨Real.smoothTransition.contDiff, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    show deriv OMA.S_mo_267520.a t = 0
    rcases ht with ht | ht
    · have h : OMA.S_mo_267520.a =ᶠ[nhds t] fun _ => 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs =>
          Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      exact h.deriv_eq.trans (deriv_const t 0)
    · have h : OMA.S_mo_267520.a =ᶠ[nhds t] fun _ => 1 :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs =>
          Real.smoothTransition.one_of_one_le (le_of_lt hs)
      exact h.deriv_eq.trans (deriv_const t 1)
  · intro x t
    have hH : ∀ q p0 : ℝ, HasDerivAt (fun p => OMA.S_mo_267520.H t q p)
        (p0 + OMA.S_mo_267520.b t) p0 := by
      intro q p0
      have h := ((hasDerivAt_pow 2 p0).div_const 2).add
        ((hasDerivAt_id p0).const_mul (OMA.S_mo_267520.b t))
      rw [show (2 : ℕ) - 1 = 1 from rfl] at h
      push_cast at h
      exact h.congr_deriv (by ring)
    refine ⟨?_, ?_⟩
    · rw [(hH _ _).deriv]
      exact ((((hasDerivAt_id t).mul_const x.2).const_add x.1).add (hda t)).congr_deriv
        (by simp [OMA.S_mo_267520.trajectory])
    · have h0 : deriv (fun q => OMA.S_mo_267520.H t q (OMA.S_mo_267520.trajectory x t).2)
          (OMA.S_mo_267520.trajectory x t).1 = 0 :=
        deriv_const _ (OMA.S_mo_267520.H t 0 (OMA.S_mo_267520.trajectory x t).2)
      rw [h0, neg_zero]
      exact hasDerivAt_const t x.2
  · intro x t ht
    show (x.1 + t * x.2 + Real.smoothTransition t, x.2) = (x.1 + t * x.2, x.2)
    rw [Real.smoothTransition.zero_of_nonpos ht, add_zero]
  · intro x t ht
    show (x.1 + t * x.2 + Real.smoothTransition t, x.2) = (x.1 + 1 + t * x.2, x.2)
    rw [Real.smoothTransition.one_of_one_le ht]
    congr 1
    ring
  · refine ⟨fun x => neg_neg x, fun x => neg_neg x, contDiff_neg, contDiff_neg, ?_⟩
    intro x u v
    have hC : fderiv ℝ OMA.S_mo_267520.C x = -ContinuousLinearMap.id ℝ OMA.S_mo_267520.Phase :=
      (hasFDerivAt_id x).neg.fderiv
    rw [hC]
    simp [OMA.S_mo_267520.omega]
  · intro h
    have h1 := congrArg Prod.fst (congrFun h (0, 0))
    norm_num [OMA.S_mo_267520.C, OMA.S_mo_267520.S] at h1
