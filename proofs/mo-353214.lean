import OMAStatements.S_mo_353214
import Mathlib

-- Problem: mo-353214
-- Upstream: https://mathoverflow.net/questions/353214
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_353214.main := by
  intro C _ _ W X I _ z o a H h₀ h₁ hw Y e
  let τ : W.Q ⋙ 𝟭 W.Localization ⟶
      W.Q ⋙ (Functor.const W.Localization).obj (W.Q.obj (⊤_ C)) :=
    { app := fun A => W.Q.map (terminal.from A)
      naturality := by
        intro A B f
        have h : W.Q.map f ≫ W.Q.map (terminal.from B) = W.Q.map (terminal.from A) := by
          rw [← W.Q.map_comp]
          exact congrArg _ (Subsingleton.elim _ _)
        simpa using h }
  let η := Localization.Construction.natTransExtension τ
  have hη : η.app (W.Q.obj (⊤_ C)) = 𝟙 _ := by
    have h := congrArg (fun t => NatTrans.app t (⊤_ C))
      (Localization.Construction.natTransExtension_hcomp τ)
    have h2 : W.Q.map (terminal.from (⊤_ C)) = 𝟙 _ := by
      rw [← W.Q.map_id]
      exact congrArg _ (Subsingleton.elim _ _)
    have h3 : η.app (W.Q.obj (⊤_ C)) = W.Q.map (terminal.from (⊤_ C)) := by
      exact h
    exact h3.trans h2
  have key : ∀ f : W.Q.obj (⊤_ C) ⟶ W.Q.obj (⊤_ C), f = 𝟙 _ := by
    intro f
    have h : f ≫ η.app (W.Q.obj (⊤_ C)) = η.app (W.Q.obj (⊤_ C)) ≫ 𝟙 _ := η.naturality f
    rw [hη] at h
    exact (Category.comp_id f).symm.trans (h.trans (Category.comp_id _))
  have : IsIso (W.Q.map (prod.fst : X ⨯ I ⟶ X)) :=
    (Localization.Construction.wIso _ hw).isIso_hom
  have hs : W.Q.map (prod.lift (𝟙 X) (terminal.from X ≫ z)) =
      W.Q.map (prod.lift (𝟙 X) (terminal.from X ≫ o)) := by
    rw [← cancel_mono (W.Q.map (prod.fst : X ⨯ I ⟶ X)), ← W.Q.map_comp, ← W.Q.map_comp,
      prod.lift_fst, prod.lift_fst]
  have hc : W.Q.map (terminal.from X) ≫ W.Q.map a = 𝟙 _ := by
    rw [← W.Q.map_comp, ← h₁, W.Q.map_comp, ← hs, ← W.Q.map_comp, h₀, W.Q.map_id]
  refine ⟨⟨⟨W.Q.map a ≫ e.inv⟩, fun g => ?_⟩⟩
  change g = W.Q.map a ≫ e.inv
  have h := key ((g ≫ e.hom) ≫ W.Q.map (terminal.from X))
  rw [← cancel_mono e.hom, Category.assoc, e.inv_hom_id, Category.comp_id]
  calc g ≫ e.hom = ((g ≫ e.hom) ≫ W.Q.map (terminal.from X)) ≫ W.Q.map a := by
        rw [Category.assoc, hc, Category.comp_id]
    _ = W.Q.map a := by rw [h, Category.id_comp]
