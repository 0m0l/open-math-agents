import OMAStatements.S_mo_257897
import Mathlib

open Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_257897.main := by
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hmid : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by positivity, by linarith⟩
  have no0 : ¬ ∃ u, OMA.S_mo_257897.Mode (fun _ => 1) OMA.S_mo_257897.D 0 u := by
    rintro ⟨u, hc, ⟨x0, hx0, hux0⟩, ⟨hu0, hupi⟩, hd⟩
    have hdu : ∀ x ∈ Ioo 0 Real.pi, HasDerivAt (deriv u) 0 x := by
      intro x hx
      have := (hd x hx).2
      simpa using this
    have hconst : ∀ x ∈ Ioo 0 Real.pi, ∀ y ∈ Ioo 0 Real.pi, deriv u x = deriv u y :=
      fun x hx y hy => IsOpen.is_const_of_deriv_eq_zero (f := deriv u) isOpen_Ioo
        isPreconnected_Ioo (fun x hx => (hdu x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hdu x hx).deriv) hx hy
    have hdiff : ∀ b, 0 < b → b ≤ Real.pi → DifferentiableOn ℝ u (Ioo 0 b) := fun b _ hb x hx =>
      ((hd x ⟨hx.1, lt_of_lt_of_le hx.2 hb⟩).1).differentiableWithinAt
    obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope u hpi hc (hdiff _ hpi le_rfl)
    rw [hu0, hupi, sub_self, zero_div] at hξd
    have hzero : ∀ x ∈ Ioo 0 Real.pi, deriv u x = 0 := fun x hx => (hconst x hx ξ hξ).trans hξd
    obtain ⟨η, hη, hηd⟩ := exists_deriv_eq_slope u hx0.1
      (hc.mono (Icc_subset_Icc le_rfl hx0.2.le)) (hdiff _ hx0.1 hx0.2.le)
    rw [hzero η ⟨hη.1, hη.2.trans hx0.2⟩, hu0, sub_zero, sub_zero] at hηd
    have : u x0 = 0 := by
      have hx0ne : x0 ≠ 0 := hx0.1.ne'
      field_simp at hηd; linarith
    exact hux0 this
  refine ⟨fun _ => 1, fun _ => fun _ => 1, fun _ => rfl, fun _ => rfl, fun n => ?_, ?_, no0,
    ?_, ?_⟩
  · refine ⟨continuousOn_const, ⟨Real.pi / 2, hmid, one_ne_zero⟩,
      ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩, fun x _ => ⟨differentiableAt_const _, ?_⟩⟩
    simp only [deriv_const', mul_zero, zero_mul, neg_zero]
    exact hasDerivAt_const _ _
  · refine ⟨Real.continuous_sin.continuousOn, ⟨Real.pi / 2, hmid, by simp⟩,
      ⟨Real.sin_zero, Real.sin_pi⟩, fun x _ => ⟨Real.differentiableAt_sin, ?_⟩⟩
    simp only [Real.deriv_sin, one_mul]
    exact Real.hasDerivAt_cos x
  · rintro ⟨a, -, -, ⟨h0, -⟩, -⟩
    exact one_ne_zero h0
  · rintro ⟨a, u, hm, ht⟩
    have : a = 0 := (tendsto_const_nhds_iff.mp ht).symm
    subst this
    exact no0 ⟨u, hm⟩
