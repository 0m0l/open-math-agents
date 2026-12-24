import OMAStatements.S_mo_509414
import Mathlib

-- Problem: mo-509414
-- Upstream: https://mathoverflow.net/questions/509414
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_509414
open OMA.S_mo_509414

def V : SetStructure := ⟨ZFSet.{0}, fun _ => False, fun x y => x ∈ y⟩

lemma repl (a : ZFSet.{0}) (P : ZFSet.{0} → ZFSet.{0} → Prop)
    (h : ∀ x ∈ a, ∃! y, P x y) :
    ∃ b : ZFSet.{0}, ∀ y, y ∈ b ↔ ∃ x ∈ a, P x y := by
  classical
  let f := fun x => Classical.epsilon (P x)
  let _ : ZFSet.Definable₁ f :=
    ZFSet.Definable₁.mk (fun x => Quotient.out (f (ZFSet.mk x)))
      (fun _ => Quotient.out_eq _)
  have hf (x) (hx : x ∈ a) : P x (f x) := Classical.epsilon_spec (h x hx).exists
  refine ⟨ZFSet.image f a, fun y => ZFSet.mem_image.trans ?_⟩
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, hf x hx⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, (h x hx).unique (hf x hx) hy⟩

lemma model : IsZFA V where
  atomsEmpty _ h := False.elim h
  extensionality _ _ _ _ h := ZFSet.ext h
  emptySet := ⟨(∅ : ZFSet.{0}), id, ZFSet.notMem_empty⟩
  pairing a b := ⟨({a, b} : ZFSet.{0}), id, fun _ => ZFSet.mem_pair⟩
  union a _ := ⟨ZFSet.sUnion a, id, fun _ => ZFSet.mem_sUnion⟩
  powerSet a _ := by
    refine ⟨ZFSet.powerset a, id, fun z => ZFSet.mem_powerset.trans ?_⟩
    exact ⟨fun h => ⟨id, fun _ hz => h hz⟩, fun h _ hz => h.2 _ hz⟩
  infinity := by
    refine ⟨ZFSet.omega, id, ⟨(∅ : ZFSet.{0}), ⟨id, ZFSet.notMem_empty⟩,
      ZFSet.omega_zero⟩, fun a ha => ⟨(insert a a : ZFSet.{0}), ⟨id, fun z => ?_⟩,
      ZFSet.omega_succ ha⟩⟩
    exact ZFSet.mem_insert_iff.trans or_comm
  separation _ φ v a _ :=
    ⟨ZFSet.sep (fun z => V.realize φ (fun x => x.elim z v)) a, id, fun _ => ZFSet.mem_sep⟩
  foundation a h := by
    obtain ⟨b, hb, hm⟩ := ZFSet.mem_wf.has_min {z | V.mem z a} h
    exact ⟨b, hb, fun z hz => hm z hz⟩
  replacement _ φ v a _ h := by
    obtain ⟨b, hb⟩ := repl a (fun x y => V.realize φ (replacementAssignment v x y)) h
    exact ⟨b, id, hb⟩

lemma impossible {M : SmallSetStructure} (h : BasicAxioms M) : False := by
  let u := M.dualProject M.emptySet M.emptySet
  have hu (x) : M.mem x u := (h.dualProject _ _).2 x |>.mpr (fun _ hx => hx)
  let d := M.dualProject (M.membershipTable u) (M.equalityTable u)
  have hd (x) : M.mem x d ↔ M.mem x x := by
    unfold d
    rw [(h.dualProject _ _).2]
    constructor
    · intro hx
      obtain ⟨a, b, e, hab, _⟩ := ((h.membershipTable u).2 _).mp
        (hx x (((h.equalityTable u).2 _).mpr ⟨x, rfl, hu x⟩))
      obtain ⟨rfl, rfl⟩ := h.orderedPairInjective _ _ _ _ e
      exact hab
    · intro hx y hy
      obtain ⟨a, e, _⟩ := ((h.equalityTable u).2 _).mp hy
      obtain ⟨rfl, rfl⟩ := h.orderedPairInjective _ _ _ _ e
      exact ((h.membershipTable u).2 _).mpr ⟨_, _, rfl, hx, hu _⟩
  let r := M.pseudocomplement d M.emptySet u
  have hr : M.mem r r ↔ ¬ M.mem r r := by
    exact ((h.pseudocomplement d M.emptySet u).2 r).trans (by
      dsimp only
      rw [hd, h.emptySet.2, and_iff_left (hu r)])
  exact iff_not_self hr

end OMA.Aux_mo_509414

open OMA.Aux_mo_509414 in
theorem OMA.solution : type_of% @OMA.S_mo_509414.main := by
  constructor
  · intro h
    exact h ⊥ (fun _ hm => (impossible hm.1.toBasicAxioms).elim) V model.toIsZermelo
  · intro _ h
    exact h ⊥ (fun _ hm => (impossible hm.1.toBasicAxioms).elim) V model
