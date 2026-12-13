import OMAStatements.S_mo_376168
import Mathlib

universe u v

open OMA.S_mo_376168

namespace OMA.H_mo_376168

def Rel {I : Type u} (X : I → Type v) (G : ∀ i j, (X i ≃ X j) → Prop) (i j : I) : Prop :=
  ∃ e : X i ≃ X j, Generated G e

theorem rel_equiv {I : Type u} (X : I → Type v) (G : ∀ i j, (X i ≃ X j) → Prop) :
    Equivalence (Rel X G) :=
  ⟨fun i => ⟨_, Generated.id i⟩, fun ⟨_, h⟩ => ⟨_, Generated.inv h⟩,
    fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, Generated.comp h h'⟩⟩

theorem uniq {I : Type u} {X : I → Type v} {G : ∀ i j, (X i ≃ X j) → Prop}
    (hloop : ∀ i (e : X i ≃ X i), Generated G e → e = Equiv.refl _) {i j : I}
    {e1 e2 : X i ≃ X j} (h1 : Generated G e1) (h2 : Generated G e2) : e1 = e2 := by
  have := hloop i _ (Generated.comp h1 (Generated.inv h2))
  ext x
  have hx := congrArg (fun f => f x) this
  simp only [Equiv.trans_apply, Equiv.refl_apply] at hx
  rw [Equiv.symm_apply_eq] at hx
  exact hx

theorem castGen {I : Type u} {X : I → Type v} {G : ∀ i j, (X i ≃ X j) → Prop}
    {U : Type u} (o : U → I) (u w : U) (p : u = w) :
    Generated G (Equiv.cast (congrArg (fun z => X (o z)) p)) := by
  subst p
  rw [Equiv.cast_refl]
  exact Generated.id _

theorem forward {I : Type u} (X : I → Type v) (G : ∀ i j, (X i ≃ X j) → Prop)
    (hloop : ∀ i (e : X i ≃ X i), Generated G e → e = Equiv.refl _) :
    ∃ (U : Type u) (code : I → U) (El : U → Type v) (n : ∀ i, X i ≃ El (code i)),
      Function.Surjective code ∧ ∀ i j (e : X i ≃ X j), Generated G e ↔
        ∃ p : code i = code j,
          e = ((n i).trans (Equiv.cast (congrArg El p))).trans (n j).symm := by
  have hR := rel_equiv X G
  have hrel : ∀ i : I, Rel X G i (Quot.out (Quot.mk (Rel X G) i)) := by
    intro i
    have h := Quot.eqvGen_exact (Quot.out_eq (Quot.mk (Rel X G) i))
    exact hR.symm (hR.eqvGen_iff.1 h)
  choose n hn using hrel
  refine ⟨Quot (Rel X G), Quot.mk _, fun z => X (Quot.out z), n, ?_, ?_⟩
  · intro q
    obtain ⟨i, rfl⟩ := Quot.exists_rep q
    exact ⟨i, rfl⟩
  · intro i j e
    have hcomp : ∀ p : Quot.mk (Rel X G) i = Quot.mk (Rel X G) j,
        Generated G (((n i).trans (Equiv.cast (congrArg (fun z => X (Quot.out z)) p))).trans
          (n j).symm) := by
      intro p
      exact Generated.comp (Generated.comp (hn i) (castGen Quot.out _ _ p)) (Generated.inv (hn j))
    constructor
    · intro he
      have p : Quot.mk (Rel X G) i = Quot.mk (Rel X G) j := Quot.sound ⟨e, he⟩
      exact ⟨p, uniq hloop he (hcomp p)⟩
    · rintro ⟨p, rfl⟩
      exact hcomp p

theorem backward {I : Type u} (X : I → Type v) (G : ∀ i j, (X i ≃ X j) → Prop)
    (h : ∃ (U : Type u) (code : I → U) (El : U → Type v) (n : ∀ i, X i ≃ El (code i)),
      Function.Surjective code ∧ ∀ i j (e : X i ≃ X j), Generated G e ↔
        ∃ p : code i = code j,
          e = ((n i).trans (Equiv.cast (congrArg El p))).trans (n j).symm) :
    ∀ i (e : X i ≃ X i), Generated G e → e = Equiv.refl _ := by
  obtain ⟨U, code, El, n, -, hgen⟩ := h
  intro i e he
  obtain ⟨p, hp⟩ := (hgen i i e).1 he
  rw [hp]
  have hc : congrArg El p = rfl := rfl
  rw [hc, Equiv.cast_refl]
  ext x
  simp

end OMA.H_mo_376168

theorem OMA.solution : type_of% @OMA.S_mo_376168.main := by
  intro I X G
  exact ⟨OMA.H_mo_376168.forward X G, OMA.H_mo_376168.backward X G⟩
