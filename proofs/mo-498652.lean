import OMAStatements.S_mo_498652
import Mathlib

-- Problem: mo-498652
-- Upstream: https://mathoverflow.net/questions/498652
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_498652
namespace OMA.Aux_mo_498652

variable {C D : QLinCat} {X Y Z : C.Obj}

lemma cancel (a : C.Hom X Y) (b : C.Hom Y X) (h : C.comp b a = C.id X)
    {U V : C.Obj} (g : C.Hom X V) (f : C.Hom U X) :
    C.comp (C.comp g b) (C.comp a f) = C.comp g f := by
  rw [C.comp_assoc, ← C.comp_assoc b, h, C.id_comp]

lemma idem (s : C.Hom X Y) (r : C.Hom Y X) (h : C.comp r s = C.id X) :
    C.comp (C.comp s r) (C.comp s r) = C.comp s r :=
  cancel s r h s r

def chain (i : QIso C X Y) (j : QIso C Y Z) : QIso C X Z :=
  ⟨C.comp j.toFun i.toFun, C.comp i.invFun j.invFun,
   (cancel _ _ j.left_inv _ _).trans i.left_inv,
   (cancel _ _ i.right_inv _ _).trans j.right_inv⟩

def reverseIso (i : QIso C X Y) : QIso C Y X :=
  ⟨i.invFun, i.toFun, i.right_inv, i.left_inv⟩

def mapped (F : QLinFunctor C D) (i : QIso C X Y) : QIso D (F.obj X) (F.obj Y) :=
  ⟨F.map i.toFun, F.map i.invFun,
   by rw [← F.map_comp, i.left_inv, F.map_id],
   by rw [← F.map_comp, i.right_inv, F.map_id]⟩

lemma traceSplit {d : Nat} (T : TracePair C D d) (hd : 1 ≤ d) (M : C.Obj) :
    IsDirectSummand C M (T.res.obj (T.bc.obj M)) := by
  have hn : (d : ℚ) ≠ 0 := by positivity
  exact ⟨T.unit M, C.smul (d : ℚ)⁻¹ (T.trace M), by
    rw [C.comp_smul_left, T.trace_comp_unit, C.smul_mul, inv_mul_cancel₀ hn, C.smul_one]⟩

variable {F : QLinFunctor C D}

lemma reflectIso (hf : IsFullyFaithful F) (X Y : C.Obj)
    (hi : Nonempty (QIso D (F.obj X) (F.obj Y))) : Nonempty (QIso C X Y) := by
  obtain ⟨i⟩ := hi
  obtain ⟨a, ha⟩ := hf.1 i.toFun
  obtain ⟨b, hb⟩ := hf.1 i.invFun
  exact ⟨⟨a, b, hf.2 _ _ (by rw [F.map_comp, ha, hb, i.left_inv, F.map_id]),
    hf.2 _ _ (by rw [F.map_comp, ha, hb, i.right_inv, F.map_id])⟩⟩

lemma liftIdem (hf : IsFullyFaithful F) (X : C.Obj) (e : D.Hom (F.obj X) (F.obj X))
    (he : D.comp e e = e) :
    ∃ p : C.Hom X X, F.map p = e ∧ C.comp p p = p ∧
      ∀ q : C.Hom X X, F.map q = e → q = p := by
  obtain ⟨p, hp⟩ := hf.1 e
  exact ⟨p, hp, hf.2 _ _ (by rw [F.map_comp, hp, he]),
    fun q hq => hf.2 q p (hq.trans hp.symm)⟩

lemma descend (hc : IsIdempotentComplete C) (hf : IsFullyFaithful F)
    {M : D.Obj} (h : IsDirectSummand D M (F.obj X)) :
    ∃ Y : C.Obj, Nonempty (QIso D (F.obj Y) M) := by
  obtain ⟨s, r, hr⟩ := h
  obtain ⟨p, hp, he, _⟩ := liftIdem hf X _ (idem s r hr)
  obtain ⟨Y, a, b, hab, hba⟩ := hc p he
  have h₁ : D.comp (F.map b) (F.map a) = D.id (F.obj Y) := by
    rw [← F.map_comp, hab, F.map_id]
  have h₂ : D.comp (F.map a) (F.map b) = D.comp s r := by
    rw [← F.map_comp, hba, hp]
  refine ⟨Y, ⟨⟨D.comp r (F.map a), D.comp (F.map b) s, ?_, ?_⟩⟩⟩
  · rw [D.comp_assoc, ← D.comp_assoc s, ← h₂, D.comp_assoc (F.map a), h₁, D.comp_id, h₁]
  · rw [D.comp_assoc, ← D.comp_assoc (F.map a), h₂, D.comp_assoc s, hr, D.comp_id, hr]

lemma avg (d : Nat) (hd : 1 ≤ d) (v : ℚ) : avgTrace d (diagVec d v) = v := by
  have aux (k : Nat) (hk : k ≤ d) :
      ratSum.go d (diagVec d v) k hk = (k : ℚ) * v := by
    induction k with
    | zero => simp [ratSum.go]
    | succ k ih => rw [ratSum.go, ih, Nat.cast_succ, add_mul, one_mul]; rfl
  have hn : (d : ℚ) ≠ 0 := by positivity
  unfold avgTrace ratSum
  rw [aux, inv_mul_cancel_left₀ hn]

end OMA.Aux_mo_498652

open OMA.Aux_mo_498652

theorem OMA.solution : type_of% @OMA.S_mo_498652.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C D d T hd M
    have h := traceSplit T hd M
    refine ⟨h, ?_⟩
    obtain ⟨s, r, hr⟩ := h
    exact ⟨_, s, r, idem s r hr, hr, rfl⟩
  · intro C D F hf
    exact ⟨reflectIso hf, liftIdem hf⟩
  · intro K L C D d F G T B R hd hc hf hg hb hr M A hi
    obtain ⟨i⟩ := hi
    obtain ⟨j⟩ := hr A
    let u := chain (mapped T.res i) (reverseIso j)
    have h : IsDirectSummand C M (F.obj (R.obj A)) := by
      obtain ⟨s, r, hrs⟩ := traceSplit T hd M
      exact ⟨C.comp u.toFun s, C.comp r u.invFun, (cancel _ _ u.left_inv r s).trans hrs⟩
    obtain ⟨Y, ⟨v⟩⟩ := descend hc hf h
    obtain ⟨w⟩ := hb Y
    exact ⟨h, Y, ⟨v⟩, reflectIso hg _ _ ⟨chain (chain w (mapped T.bc v)) i⟩⟩
  · intro d hd
    exact ⟨avg d hd, fun f => congrArg (diagVec d) (avg d hd (avgTrace d f))⟩
