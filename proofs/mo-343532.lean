import OMAStatements.S_mo_343532
import Mathlib

namespace OMA.P343532
open MeasureTheory Filter Topology Set

lemma gint (c t : ℝ) :
    (∫ z in Ioi t, Real.exp (z - c - Real.exp (z - c))) = Real.exp (-Real.exp (t - c)) := by
  have hderiv : ∀ z : ℝ, HasDerivAt (fun z => -Real.exp (-Real.exp (z - c)))
      (Real.exp (z - c - Real.exp (z - c))) z := by
    intro z
    have h1 := ((hasDerivAt_id z).sub_const c).exp
    have h2 := h1.neg.exp.neg
    convert h2 using 1
    all_goals try rfl
    rw [show z - c - Real.exp (z - c) = (z - c) + -Real.exp (z - c) by ring, Real.exp_add]
    simp only [id, Pi.neg_apply]
    ring
  have htend : Tendsto (fun z => -Real.exp (-Real.exp (z - c))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ => Real.exp (z - c)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-c) tendsto_id)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).neg
    simpa using h2
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun z _ => hderiv z) (fun z _ => (Real.exp_pos _).le)
    htend]
  ring

end OMA.P343532

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_343532.main := by
  intro α₁ α₂ a b h12 hba hd
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold OMA.S_mo_343532.p
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  · intro x
    have hc : ∀ y ∈ Iic x, OMA.S_mo_343532.p a x y =
        Real.exp (Real.exp (a - x)) * Real.exp (-y - (-a) - Real.exp (-y - (-a))) := by
      intro y hy
      unfold OMA.S_mo_343532.p
      rw [if_pos (mem_Iic.1 hy), ← Real.exp_add]
      congr 1
      ring_nf
    rw [setIntegral_congr_fun measurableSet_Iic hc, integral_const_mul]
    have h := integral_comp_neg_Iic x (fun y => Real.exp (y - (-a) - Real.exp (y - (-a))))
    rw [h, OMA.P343532.gint, ← Real.exp_add]
    simp only [sub_neg_eq_add]
    rw [show Real.exp (a - x) + -Real.exp (-x + a) = 0 by ring_nf, Real.exp_zero]
  · intro y
    have hc : ∀ x ∈ Ioi y, OMA.S_mo_343532.f12 α₁ α₂ a b x * OMA.S_mo_343532.p a x y =
        Real.exp (α₂ * a - α₁ * b + a + b - y - Real.exp (a - y)) *
          Real.exp (x - b - Real.exp (x - b)) := by
      intro x hx
      unfold OMA.S_mo_343532.p OMA.S_mo_343532.f12
      rw [if_pos (mem_Ioi.1 hx).le, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have : α₁ = α₂ + 1 := by linarith
      subst this
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hc, integral_const_mul, OMA.P343532.gint,
      ← Real.exp_add]
    unfold OMA.S_mo_343532.f21
    congr 1
    have : α₁ = α₂ + 1 := by linarith
    subst this
    ring
