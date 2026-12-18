import OMAStatements.S_mo_474480
import Mathlib

-- Problem: mo-474480
-- Upstream: https://mathoverflow.net/questions/474480
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Set


theorem OMA.solution : type_of% @OMA.S_mo_474480.main := by
  intro G _ X _ _ _
  classical
  have hq := MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := X)
  have key : ∀ U : Set X, OMA.S_mo_474480.IsEquivariantCategorical G U →
      OMA.S_mo_474480.IsCategorical
        ((Quotient.mk (MulAction.orbitRel G X) '' U : Set (MulAction.orbitRel.Quotient G X))) := by
    intro U hU
    obtain ⟨hUo, _hUinv, x₀, H, hHc, hHeq, hH0, hH1⟩ := hU
    refine ⟨hq.isOpenMap U hUo, Quotient.mk (MulAction.orbitRel G X) x₀, ?_⟩
    let r : U → (Quotient.mk (MulAction.orbitRel G X) '' U : Set (MulAction.orbitRel.Quotient G X)) :=
      fun x => ⟨Quotient.mk (MulAction.orbitRel G X) x.1, x.1, x.2, rfl⟩
    have hr : IsOpenQuotientMap r := by
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨y, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      · exact Continuous.subtype_mk (f := fun x : U => Quotient.mk (MulAction.orbitRel G X) x.1)
          (hq.continuous.comp continuous_subtype_val) (fun x => ⟨x.1, x.2, rfl⟩)
      · exact IsOpenMap.subtype_mk (f := fun x : U => Quotient.mk (MulAction.orbitRel G X) x.1)
          (hq.isOpenMap.domRestrict hUo) (fun x => ⟨x.1, x.2, rfl⟩)
    let sec : (Quotient.mk (MulAction.orbitRel G X) '' U : Set (MulAction.orbitRel.Quotient G X)) → U :=
      fun y => ⟨y.2.choose, y.2.choose_spec.1⟩
    have hsec : ∀ y, Quotient.mk (MulAction.orbitRel G X) (sec y).1 = y.1 :=
      fun y => y.2.choose_spec.2
    let H' : unitInterval × (Quotient.mk (MulAction.orbitRel G X) '' U : Set (MulAction.orbitRel.Quotient G X)) → MulAction.orbitRel.Quotient G X :=
      fun p => Quotient.mk (MulAction.orbitRel G X) (H (p.1, sec p.2))
    have hcomp : ∀ (t : unitInterval) (x : U),
        H' (t, r x) = Quotient.mk (MulAction.orbitRel G X) (H (t, x)) := by
      intro t x
      have h1 : Quotient.mk (MulAction.orbitRel G X) (sec (r x)).1 =
          Quotient.mk (MulAction.orbitRel G X) x.1 := hsec (r x)
      have h2 : (sec (r x)).1 ∈ MulAction.orbit G x.1 := Quotient.exact h1
      obtain ⟨g, hg⟩ := h2
      have hx' : g • x.1 ∈ U := by
        have := (sec (r x)).2
        rw [← hg] at this
        exact this
      have h3 : sec (r x) = ⟨g • x.1, hx'⟩ := Subtype.ext hg.symm
      show Quotient.mk (MulAction.orbitRel G X) (H (t, sec (r x))) = _
      rw [h3, hHeq g t x hx']
      exact Quotient.sound (MulAction.mem_orbit _ g)
    refine ⟨H', ?_, ?_, ?_⟩
    · rw [← (IsOpenQuotientMap.id.prodMap hr).continuous_comp_iff]
      have : H' ∘ Prod.map id r = Quotient.mk (MulAction.orbitRel G X) ∘ H :=
        funext fun p => hcomp p.1 p.2
      rw [this]
      exact hq.continuous.comp hHc
    · intro y
      show Quotient.mk (MulAction.orbitRel G X) (H (0, sec y)) = y.1
      rw [hH0]
      exact hsec y
    · intro y
      show Quotient.mk (MulAction.orbitRel G X) (H (1, sec y)) = _
      obtain ⟨g, hg⟩ := hH1 (sec y)
      rw [hg]
      exact Quotient.sound (MulAction.mem_orbit _ g)
  unfold OMA.S_mo_474480.lsCategory OMA.S_mo_474480.equivariantLSCategory
  apply le_sInf
  rintro k ⟨n, U, rfl, hU, hcov⟩
  apply sInf_le
  refine ⟨n, fun i => (Quotient.mk (MulAction.orbitRel G X) '' U i : Set (MulAction.orbitRel.Quotient G X)),
    rfl, fun i => key _ (hU i), ?_⟩
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨x, rfl⟩ := hq.surjective y
  have hx : x ∈ ⋃ i, U i := hcov ▸ Set.mem_univ x
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨i, x, hi, rfl⟩
