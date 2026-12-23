import OMAStatements.S_mo_392521
import Mathlib

open MeasureTheory

namespace OMA.P392521

theorem memQ {G : Type*} [Group G] (N H : Subgroup G) [N.Normal] (a : G) :
    (a : G ⧸ N) ∈ H.map (QuotientGroup.mk' N) ↔ a ∈ H ⊔ N := by
  have := Subgroup.comap_map_eq (QuotientGroup.mk' N) H
  rw [QuotientGroup.ker_mk'] at this
  rw [← this, Subgroup.mem_comap]
  rfl

end OMA.P392521

open MeasureTheory OMA.P392521 in
theorem OMA.solution : type_of% @OMA.S_mo_392521.main := by
  intro G _ _ _ N H _
  set Q := H.map (QuotientGroup.mk' N) with hQ
  let f₀ : G ⧸ N → G ⧸ (H ⊔ N : Subgroup G) := fun x =>
    Quotient.liftOn' x (fun g => (g : G ⧸ (H ⊔ N : Subgroup G))) (fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab
      exact QuotientGroup.eq.mpr (le_sup_right (a := H) hab))
  have hf₀ : ∀ g : G, f₀ (g : G ⧸ N) = (g : G ⧸ (H ⊔ N : Subgroup G)) := fun g => rfl
  let f : (G ⧸ N) ⧸ Q → G ⧸ (H ⊔ N : Subgroup G) := fun y =>
    Quotient.liftOn' y f₀ (fun x y hxy => by
      rw [QuotientGroup.leftRel_apply] at hxy
      induction x using QuotientGroup.induction_on with | H a => ?_
      induction y using QuotientGroup.induction_on with | H b => ?_
      rw [hf₀, hf₀]
      apply QuotientGroup.eq.mpr
      rw [← memQ N H, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      exact hxy)
  let g : G ⧸ (H ⊔ N : Subgroup G) → (G ⧸ N) ⧸ Q := fun z =>
    Quotient.liftOn' z (fun a => (((a : G ⧸ N)) : (G ⧸ N) ⧸ Q)) (fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab
      apply QuotientGroup.eq.mpr
      rw [← memQ N H, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hab
      exact hab)
  have hfg : ∀ z, f (g z) = z := by
    intro z
    induction z using QuotientGroup.induction_on with | H a => rfl
  have hgf : ∀ y, g (f y) = y := by
    intro y
    induction y using QuotientGroup.induction_on with | H x => ?_
    induction x using QuotientGroup.induction_on with | H a => rfl
  have hfc : Continuous f := by
    apply Continuous.quotient_liftOn'
    apply Continuous.quotient_liftOn'
    exact continuous_quot_mk
  have hgc : Continuous g := by
    apply Continuous.quotient_liftOn'
    exact continuous_quot_mk.comp continuous_quot_mk
  let e : (G ⧸ N) ⧸ Q ≃ₜ G ⧸ (H ⊔ N : Subgroup G) :=
    { toFun := f
      invFun := g
      left_inv := hgf
      right_inv := hfg
      continuous_toFun := hfc
      continuous_invFun := hgc }
  have heq : ∀ (c : G) (x : (G ⧸ N) ⧸ Q), e (QuotientGroup.mk' N c • x) = c • e x := by
    intro c x
    induction x using QuotientGroup.induction_on with | H x => ?_
    induction x using QuotientGroup.induction_on with | H a => rfl
  refine ⟨e, fun _ => rfl, heq, ?_⟩
  letI : MeasurableSpace ((G ⧸ N) ⧸ Q) := borel _
  letI : MeasurableSpace (G ⧸ (H ⊔ N : Subgroup G)) := borel _
  haveI : BorelSpace ((G ⧸ N) ⧸ Q) := ⟨rfl⟩
  haveI : BorelSpace (G ⧸ (H ⊔ N : Subgroup G)) := ⟨rfl⟩
  intro μ hμ
  have hm : Measurable e := e.continuous.measurable
  refine ⟨μ.map e, ⟨fun c s hs => ?_⟩, ⟨hm, rfl⟩, ?_⟩
  · have hpre : (fun x => c • x) ⁻¹' s = s.preimage (fun x => c • x) := rfl
    have hms : MeasurableSet ((fun x => c • x) ⁻¹' s) :=
      (continuous_const_smul c).measurable hs
    rw [Measure.map_apply hm hms, Measure.map_apply hm hs]
    have : e ⁻¹' ((fun x => c • x) ⁻¹' s) =
        (fun x => QuotientGroup.mk' N c • x) ⁻¹' (e ⁻¹' s) := by
      ext x; simp only [Set.mem_preimage, heq]
    rw [this]
    exact hμ.measure_preimage_smul (QuotientGroup.mk' N c) (hm hs)
  · rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
