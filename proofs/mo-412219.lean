import OMAStatements.S_mo_412219
import Mathlib

open OMA.S_mo_412219

theorem OMA.solution : type_of% @OMA.S_mo_412219.main := by
  classical
  intro G _
  constructor
  · intro h
    infer_instance
  constructor
  · intro h
    obtain ⟨s, hs, hf⟩ := Group.fg_iff.mp h
    let c := Pi.constMonoidHom G G
    apply (Group.fg_iff_subgroup_fg _).2
    apply (Subgroup.fg_iff _).2
    refine ⟨c '' s ∪ {id}, ?_, (hf.image c).union (Set.finite_singleton _)⟩
    unfold E
    rw [Subgroup.closure_union, Subgroup.closure_union, ← MonoidHom.map_closure, hs, ← MonoidHom.range_eq_map]
    change c.range ⊔ _ = Subgroup.closure (c.range : Set (G → G)) ⊔ _
    rw [Subgroup.closure_eq]
    rfl
  · intro h f hf
    have hn : ∃ x, f.val x ≠ 1 := by
      by_contra! he
      exact hf (Subtype.ext (funext he))
    obtain ⟨x, hx⟩ := hn
    obtain ⟨N,hN,hi,hn⟩ := h _ hx
    let p := (Pi.evalMonoidHom (fun _ : G => G) x).comp (E G).subtype
    let q := (QuotientGroup.mk' N).comp p
    refine ⟨q.ker, inferInstance, inferInstance, ?_⟩
    change ¬ QuotientGroup.mk' N (f.val x) = 1
    simpa using hn
