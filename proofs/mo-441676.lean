import OMAStatements.S_mo_441676
import Mathlib

-- Problem: mo-441676
-- Upstream: https://mathoverflow.net/questions/441676
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_441676

open OMA.S_mo_441676

lemma extendClosed {α : Type} {T : TopSpace α} {U C : α → Prop}
    (hir : OMA.S_mo_441676.IsIrreducible T) (hu : T.IsOpen U) (hne : ∃ x, U x)
    (hc : OMA.S_mo_441676.IsClosed T C) (hsub : ∀ x, U x → C x) (x : α) : C x := by
  apply Classical.byContradiction
  intro hx
  obtain ⟨z, hz, hn⟩ := hir U (fun y => ¬ C y) hu hc hne ⟨x, hx⟩
  exact hn (hsub z hz)

end OMA.Aux_mo_441676

open OMA.S_mo_441676 OMA.Aux_mo_441676

theorem OMA.solution : type_of% @OMA.S_mo_441676.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro D T hir hu hne hc
    have hall : ∀ w, ProjectedS D w := by
      apply extendClosed hir hu hne hc
      intro w hw
      exact ⟨D.phi w.val.2, D.phi_in_gamma _ hw, D.phi_contains _ _ hw w.property⟩
    refine ⟨hall, ?_⟩
    intro H L _ uniq p hp
    obtain ⟨M, hm, hin⟩ := hall ⟨(p, H), hp⟩
    rw [← uniq M hm]
    exact hin
  · intro D T hir hu hne hc H L hl p hp
    have hall : ∀ y, IncidenceZ D y := by
      apply extendClosed hir hu hne hc
      intro y hy
      unfold IncidenceZ
      rw [hy.2]
      exact D.phi_contains _ _ hy.1 y.property.1
    exact hall ⟨(p, H, L), hp, hl⟩
  · rintro ⟨⟨p, H⟩, hp⟩
    change Option (Fin 3) at H
    cases H with
    | none => exact ⟨p, True.intro, rfl⟩
    | some x => exact ⟨x, rfl, hp⟩
  · exact ⟨0, True.intro, 1, True.intro, show (1 : Fin 3) ≠ 0 by decide⟩
  · intro A T h hir hsc
    have transfer (U : A → Prop) (hu : T.IsOpen U) (hne : ∃ x, U x)
        (hs : ∀ x, U x → 1 ≤ h x) : ∀ x, 1 ≤ h x :=
      extendClosed hir hu hne (hsc 1) hs
    refine ⟨transfer, ?_⟩
    intro x hx
    refine ⟨?_, ⟨x, hx⟩, ?_⟩
    · have he : (fun y => h y = 0) = (fun y => ¬ 1 ≤ h y) := by
        funext y
        apply propext
        omega
      rw [he]
      exact hsc 1
    · intro U hu hne hs
      have hpos := transfer U hu hne hs x
      omega
  · intro K V R VS X beta span van v
    induction span v with
    | zero => exact beta.map_zero
    | cons a x y hx _ ih =>
      rw [beta.map_add, beta.map_smul, van x hx, R.mul_zero, R.zero_add, ih]
