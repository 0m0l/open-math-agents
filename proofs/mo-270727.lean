import OMAStatements.S_mo_270727
import Mathlib

/-!
The map a is a dilation by √δ followed by a translation. Lebesgue measure is translation invariant
and scales by r ^ (d+1) under dilation by r ≥ 0 (and by its inverse under preimages). The superlevel
set of f over a '' Q is the image under a of the superlevel set of f ∘ a over Q.
-/

open MeasureTheory Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_270727.main := by
  intro d δ hδ b S Q f t a J
  have hc : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hkey : ∀ T : Set (OMA.S_mo_270727.Space d), volume (a '' T) = J * volume T := by
    intro T
    have h : a '' T = (fun y => b + y) '' (Real.sqrt δ • T) := by
      rw [← Set.image_smul, Set.image_image]
    rw [h, Set.image_add_left, measure_preimage_add,
      Measure.addHaar_smul_of_nonneg volume hc.le, Module.finrank_fin_fun ℝ]
  refine ⟨hkey S, ?_, ?_⟩
  · have h : a ⁻¹' S = (fun x => Real.sqrt δ • x) ⁻¹' ((fun y => b + y) ⁻¹' S) := rfl
    rw [h, Measure.addHaar_preimage_smul volume hc.ne', measure_preimage_add, Module.finrank_fin_fun ℝ,
      abs_of_pos (inv_pos.mpr (pow_pos hc _))]
  · have hset : {y ∈ a '' Q | t < ‖f y‖} = a '' {x ∈ Q | t < ‖f (a x)‖} := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, ht⟩
        exact ⟨x, ⟨hx, ht⟩, rfl⟩
      · rintro ⟨x, ⟨hx, ht⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, ht⟩
    rw [hset]
    exact hkey _
