import OMAStatements.S_mo_479486
import Mathlib

-- Problem: mo-479486
-- Upstream: https://mathoverflow.net/questions/479486
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_479486
open OMA.S_mo_479486 Relation
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

lemma criterion (S : Set A) (hu : ∀ x : S, IsUnit (x : A))
    (step : ∀ x y : S, SplitPencil (x : A) y → Joined x y)
    (a b : S) : Joined a b ↔ ByExactSequences S a b := by
  constructor
  · intro h
    let p := h.somePath
    let C : Set unitInterval := {t | ByExactSequences S a (p t)}
    have near (t : unitInterval) : ∀ᶠ s in nhds t, ByExactSequences S (p t) (p s) := by
      obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp Units.isOpen _ (hu (p t))
      have hc : Continuous (fun s => (p s : A)) := continuous_subtype_val.comp p.continuous
      filter_upwards [hc.continuousAt (x := t) (Metric.ball_mem_nhds _ hr)] with s hs
      apply EqvGen.rel
      intro u h₀ h₁
      exact sub (convex_ball _ _ (Metric.mem_ball_self hr) hs
        (sub_nonneg.mpr h₁) h₀ (sub_add_cancel _ _))
    have cl : IsClopen C := by
      constructor
      · apply isOpen_compl_iff.mp
        apply isOpen_iff_mem_nhds.mpr
        intro t ht
        filter_upwards [near t] with s hs
        exact fun h => ht (EqvGen.trans _ _ _ h (EqvGen.symm _ _ hs))
      · apply isOpen_iff_mem_nhds.mpr
        intro t ht
        filter_upwards [near t] with s hs
        exact EqvGen.trans _ _ _ ht hs
    have hz : (0 : unitInterval) ∈ C := by
      change ByExactSequences S a (p 0)
      rw [p.source]
      exact EqvGen.refl _
    have ho : ByExactSequences S a (p 1) := show (1 : unitInterval) ∈ C from
      cl.eq_univ ⟨_, hz⟩ ▸ Set.mem_univ _
    rwa [p.target] at ho
  · intro h
    induction h with
    | rel x y h => exact step x y h
    | refl x => exact Joined.refl x
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh

lemma gradPath (G : Set A) (a b : Gradations G) (h : SplitPencil (a : A) b) :
    Joined a b := by
  let p := fun t : unitInterval => (1 - (t : ℝ) / 2) • (a : A) + ((t : ℝ) / 2) • (b : A)
  have hp (t) : IsUnit (p t) := h _ (by linarith [t.property.1]) (by linarith [t.property.2])
  let f := fun t => p t * (a : A) * Ring.inverse (p t)
  have hf (t) : f t * p t = p t * (a : A) := by
    unfold f
    rw [mul_assoc, Ring.inverse_mul_cancel _ (hp t), mul_one]
  have mem (t) : f t ∈ Gradations G := by
    constructor
    · apply (hp t).mul_left_inj.mp
      rw [mul_assoc, hf, ← mul_assoc, hf, mul_assoc, a.property.1, mul_one, one_mul]
    · intro g hg
      have anti : p t * g = -(g * p t) := by
        unfold p
        rw [add_mul, smul_mul_assoc, smul_mul_assoc, a.property.2 g hg, b.property.2 g hg,
          mul_add, mul_smul_comm, mul_smul_comm, smul_neg, smul_neg, neg_add]
      apply (hp t).mul_left_inj.mp
      rw [mul_assoc, show g * p t = -(p t * g) by rw [anti, neg_neg],
        mul_neg, ← mul_assoc, hf, mul_assoc, a.property.2 g hg, mul_neg,
        neg_neg, neg_mul, mul_assoc, hf, ← mul_assoc, anti, neg_mul, mul_assoc]
  have cp : Continuous p := by unfold p; fun_prop
  have ci : Continuous (fun t => Ring.inverse (p t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hc : ContinuousAt Ring.inverse (p t) := by
      obtain ⟨u, hu⟩ := hp t
      rw [← hu]
      exact NormedRing.inverse_continuousAt u
    exact hc.comp cp.continuousAt
  refine ⟨⟨⟨fun t => ⟨f t, mem t⟩, ((cp.mul continuous_const).mul ci).subtype_mk _⟩,
    Subtype.ext ?_, Subtype.ext ?_⟩⟩
  · change f 0 = (a : A)
    apply (hp 0).mul_left_inj.mp
    rw [hf]
    simp [p]
  · change f 1 = (b : A)
    apply (hp 1).mul_left_inj.mp
    rw [hf]
    simp only [p, show ((1 : unitInterval) : ℝ) = 1 by rfl, add_mul, smul_mul_assoc, mul_add, mul_smul_comm,
      a.property.1, b.property.1]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, add_comm]

end OMA.Aux_mo_479486

open OMA.Aux_mo_479486 in
theorem OMA.solution : type_of% @OMA.S_mo_479486.main := by
  intro A _ _ _
  constructor
  · apply criterion _ (fun x => x.property)
    intro a b h
    refine ⟨⟨⟨fun t => ⟨(1 - (t : ℝ)) • (a : A) + (t : ℝ) • (b : A),
      h _ t.property.1 t.property.2⟩, Continuous.subtype_mk (by fun_prop) _⟩,
      Subtype.ext ?_, Subtype.ext ?_⟩⟩ <;> simp
  · intro G
    apply criterion _ _ (gradPath G)
    intro x
    exact ⟨⟨x, x, x.property.1, x.property.1⟩, rfl⟩
