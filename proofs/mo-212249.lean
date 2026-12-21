import OMAStatements.S_mo_212249
import Mathlib

-- Problem: mo-212249
-- Upstream: https://mathoverflow.net/questions/212249
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Topology

theorem OMA.solution : type_of% @OMA.S_mo_212249.main := by
  intro G E X _ _ _ _ _ _
  let Q := MulAction.orbitRel.Quotient G E
  let F := {f : C(E, X) // ∀ (g : G) (e : E), f (g • e) = f e}
  have hq : IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G E)) :=
    MulAction.isOpenQuotientMap_quotientMk
  let q : C(E, Q) := ⟨_, hq.continuous⟩
  let down : F → C(Q, X) := fun f =>
    ⟨Quotient.lift f.val (by
      intro a b h
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      exact f.property g b), hq.continuous_comp_iff.mp f.val.continuous⟩
  refine ⟨{
    toFun := fun f => ⟨f.comp q, fun g e => congrArg f (Quotient.sound
      (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)))⟩
    invFun := down
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := (ContinuousMap.continuous_precomp q).subtype_mk _
    continuous_invFun := ?_ }⟩
  · intro f
    apply ContinuousMap.ext
    intro x
    obtain ⟨e, rfl⟩ := hq.surjective x
    rfl
  · intro f
    exact Subtype.ext (ContinuousMap.ext fun _ => rfl)
  · apply ContinuousMap.continuous_of_continuous_uncurry
    apply (IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff.mp
    exact ContinuousMap.continuous_uncurry_of_continuous
      (⟨Subtype.val, continuous_subtype_val⟩ : C(F, C(E, X)))
