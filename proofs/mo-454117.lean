import OMAStatements.S_mo_454117
import Mathlib

open OMA.S_mo_454117

namespace Mo454117

instance instHomGroup (A : AdditiveCat) (X Y : A.toCat.Obj) : AddCommGroup (A.toCat.Hom X Y) :=
  letI : Add (A.toCat.Hom X Y) := ⟨A.add⟩
  letI : Zero (A.toCat.Hom X Y) := ⟨A.zero X Y⟩
  letI : Neg (A.toCat.Hom X Y) := ⟨A.neg⟩
  { AddGroup.ofLeftAxioms A.add_assoc A.zero_add (fun f => (A.add_comm _ _).trans (A.add_neg f))
      with add_comm := A.add_comm }

section
variable {A : AdditiveCat} {X Y Z : A.toCat.Obj}

theorem comp_add' (h : A.toCat.Hom Y Z) (f g : A.toCat.Hom X Y) :
    A.toCat.comp h (f + g) = A.toCat.comp h f + A.toCat.comp h g := A.comp_add_right h f g

theorem add_comp' (h k : A.toCat.Hom Y Z) (f : A.toCat.Hom X Y) :
    A.toCat.comp (h + k) f = A.toCat.comp h f + A.toCat.comp k f := A.comp_add_left h k f

theorem comp_zero' (h : A.toCat.Hom Y Z) : A.toCat.comp h (0 : A.toCat.Hom X Y) = 0 :=
  A.comp_zero_pf h

theorem zero_comp' (f : A.toCat.Hom X Y) : A.toCat.comp (0 : A.toCat.Hom Y Z) f = 0 :=
  A.zero_comp_pf f

theorem comp_neg' (h : A.toCat.Hom Y Z) (f : A.toCat.Hom X Y) :
    A.toCat.comp h (-f) = -A.toCat.comp h f := A.comp_neg_pf h f

theorem neg_comp' (h : A.toCat.Hom Y Z) (f : A.toCat.Hom X Y) :
    A.toCat.comp (-h) f = -A.toCat.comp h f := A.neg_comp_pf h f

theorem comp_sub' (h : A.toCat.Hom Y Z) (f g : A.toCat.Hom X Y) :
    A.toCat.comp h (f - g) = A.toCat.comp h f - A.toCat.comp h g := by
  rw [sub_eq_add_neg, comp_add', comp_neg', ← sub_eq_add_neg]

theorem sub_comp' (h k : A.toCat.Hom Y Z) (f : A.toCat.Hom X Y) :
    A.toCat.comp (h - k) f = A.toCat.comp h f - A.toCat.comp k f := by
  rw [sub_eq_add_neg, add_comp', neg_comp', ← sub_eq_add_neg]

end

theorem fpRel_equiv (B : AdditiveCat) (X Y : FpObj B) : Equivalence (@FpRel B X Y) where
  refl m := ⟨0, by
    change m.p - m.p = B.toCat.comp (0 : B.toCat.Hom Y.cod X.dom) Y.u
    rw [sub_self, zero_comp']⟩
  symm := by
    rintro m₁ m₂ ⟨h, e⟩
    refine ⟨-h, ?_⟩
    change m₂.p - m₁.p = B.toCat.comp (-h) Y.u
    change m₁.p - m₂.p = B.toCat.comp h Y.u at e
    rw [neg_comp', ← e, neg_sub]
  trans := by
    rintro m₁ m₂ m₃ ⟨h, e⟩ ⟨k, e'⟩
    refine ⟨h + k, ?_⟩
    change m₁.p - m₃.p = B.toCat.comp (h + k) Y.u
    change m₁.p - m₂.p = _ at e
    change m₂.p - m₃.p = _ at e'
    rw [add_comp', ← e, ← e', sub_add_sub_cancel]

theorem fp_exact {B : AdditiveCat} {X Y : FpObj B} {m₁ m₂ : FpPreHom B X Y}
    (e : Quot.mk (@FpRel B X Y) m₁ = Quot.mk (@FpRel B X Y) m₂) : FpRel B m₁ m₂ :=
  Quotient.exact (s := ⟨FpRel B, fpRel_equiv B X Y⟩) e

/-! ### The functor from Adelman's category to Freyd's category -/

section Phi
variable {A : AdditiveCat}

abbrev PhiU (X : AdelmanObj A) : FpObj A := ⟨X.objB, X.objC, X.g⟩

abbrev PhiV (X : AdelmanObj A) : FpObj A := ⟨X.objA, X.objC, A.toCat.comp X.g X.f⟩

def PhiWpre (X : AdelmanObj A) : FpPreHom A (PhiU X) (PhiV X) :=
  FpPreHom.mk X.f (A.toCat.id X.objC)
    (by
      change A.toCat.comp X.g X.f = A.toCat.comp (A.toCat.id X.objC) (A.toCat.comp X.g X.f)
      rw [A.toCat.id_comp])

def PhiW (X : AdelmanObj A) : (fpCat A).toCat.Hom (PhiU X) (PhiV X) :=
  Quot.mk _ (PhiWpre X)

abbrev PhiObj (X : AdelmanObj A) : (freydCat A).toCat.Obj := FpObj.mk (PhiU X) (PhiV X) (PhiW X)

def PhiPpre {X Y : AdelmanObj A} (m : AdelmanPreHom A X Y) : FpPreHom A (PhiU Y) (PhiU X) :=
  FpPreHom.mk m.β m.γ m.sq2

def PhiP {X Y : AdelmanObj A} (m : AdelmanPreHom A X Y) : (fpCat A).toCat.Hom (PhiU Y) (PhiU X) :=
  Quot.mk _ (PhiPpre m)

def PhiQpre {X Y : AdelmanObj A} (m : AdelmanPreHom A X Y) : FpPreHom A (PhiV Y) (PhiV X) :=
  FpPreHom.mk m.α m.γ
    (by
      change A.toCat.comp (A.toCat.comp Y.g Y.f) m.α = A.toCat.comp m.γ (A.toCat.comp X.g X.f)
      rw [A.toCat.assoc, m.sq1, ← A.toCat.assoc, m.sq2, A.toCat.assoc])

def PhiQ {X Y : AdelmanObj A} (m : AdelmanPreHom A X Y) : (fpCat A).toCat.Hom (PhiV Y) (PhiV X) :=
  Quot.mk _ (PhiQpre m)

theorem PhiSq {X Y : AdelmanObj A} (m : AdelmanPreHom A X Y) :
    (fpCat A).toCat.comp (PhiW X) (PhiP m) = (fpCat A).toCat.comp (PhiQ m) (PhiW Y) := by
  apply Quot.sound
  refine ⟨0, ?_⟩
  change A.toCat.comp m.β X.f - A.toCat.comp Y.f m.α =
    A.toCat.comp (0 : A.toCat.Hom X.objC Y.objB) (A.toCat.comp X.g X.f)
  rw [zero_comp', m.sq1, sub_self]

def PhiMapPre {X Y : AdelmanObj A} (m : AdelmanPreHom A X Y) :
    FpPreHom (fpCat A) (PhiObj X) (PhiObj Y) :=
  ⟨PhiP m, PhiQ m, PhiSq m⟩

theorem hq_sq {X Y : AdelmanObj A} (m₁ m₂ : AdelmanPreHom A X Y)
    (δ : A.toCat.Hom X.objB Y.objA) (ε : A.toCat.Hom X.objC Y.objB)
    (h : m₁.β - m₂.β = A.toCat.comp Y.f δ + A.toCat.comp ε X.g) :
    A.toCat.comp (A.toCat.comp Y.g Y.f) δ =
      A.toCat.comp ((m₁.γ - m₂.γ) - A.toCat.comp Y.g ε) X.g := by
  have h1 := congrArg (A.toCat.comp Y.g) h
  rw [comp_sub', comp_add', m₁.sq2, m₂.sq2] at h1
  rw [sub_comp', sub_comp', A.toCat.assoc Y.g Y.f δ, A.toCat.assoc Y.g ε X.g, h1]
  abel

def PhiMap {X Y : AdelmanObj A} : AdelmanHom A X Y →
    (freydCat A).toCat.Hom (PhiObj X) (PhiObj Y) :=
  Quot.lift (fun m => Quot.mk _ (PhiMapPre m))
    (fun m₁ m₂ hr => by
      obtain ⟨δ, ε, h⟩ := hr
      have h' : m₁.β - m₂.β = A.toCat.comp Y.f δ + A.toCat.comp ε X.g := h
      apply Quot.sound
      refine ⟨Quot.mk _ (FpPreHom.mk (B := A) (X := PhiV Y) (Y := PhiU X) δ
        ((m₁.γ - m₂.γ) - A.toCat.comp Y.g ε) (hq_sq m₁ m₂ δ ε h')), ?_⟩
      apply Quot.sound
      refine ⟨ε, ?_⟩
      change m₁.β + -m₂.β - A.toCat.comp Y.f δ = A.toCat.comp ε X.g
      rw [← sub_eq_add_neg, h']
      abel)

def Phi (A : AdditiveCat) : Functor (adelmanCat A) (freydCat A).toCat where
  obj := PhiObj
  map := PhiMap
  map_id _ := rfl
  map_comp {X Y Z} g f := by
    induction g using Quot.ind with | _ m₂ =>
    induction f using Quot.ind with | _ m₁ =>
    rfl

theorem Phi_faithful {X Y : AdelmanObj A} (f g : AdelmanHom A X Y)
    (e : PhiMap f = PhiMap g) : f = g := by
  induction f using Quot.ind with | _ m₁ =>
  induction g using Quot.ind with | _ m₂ =>
  obtain ⟨hh, hrel⟩ := fp_exact (B := fpCat A) (X := PhiObj X) (Y := PhiObj Y)
    (m₁ := PhiMapPre m₁) (m₂ := PhiMapPre m₂) e
  obtain ⟨hm, rfl⟩ := Quot.exists_rep hh
  obtain ⟨k, hk⟩ := fp_exact (B := A) (X := PhiU Y) (Y := PhiU X)
    (m₁ := fpPreAdd A (PhiPpre m₁) (fpPreNeg A (PhiPpre m₂)))
    (m₂ := fpPreComp A hm (PhiWpre Y)) hrel
  have hk' : m₁.β + -m₂.β - A.toCat.comp Y.f hm.p = A.toCat.comp k X.g := hk
  apply Quot.sound
  refine ⟨hm.p, k, ?_⟩
  change m₁.β - m₂.β = A.toCat.comp Y.f hm.p + A.toCat.comp k X.g
  rw [← hk']
  abel

theorem Phi_full {X Y : AdelmanObj A} (φ : (freydCat A).toCat.Hom (PhiObj X) (PhiObj Y)) :
    ∃ g : AdelmanHom A X Y, PhiMap g = φ := by
  induction φ using Quot.ind with | _ M =>
  obtain ⟨P, Q, sq⟩ := M
  obtain ⟨pp, rfl⟩ := Quot.exists_rep P
  obtain ⟨qq, rfl⟩ := Quot.exists_rep Q
  obtain ⟨k, hk⟩ := fp_exact (B := A) (X := PhiU Y) (Y := PhiV X)
    (m₁ := fpPreComp A (PhiWpre X) pp) (m₂ := fpPreComp A qq (PhiWpre Y)) sq
  have hk' : A.toCat.comp pp.p X.f - A.toCat.comp Y.f qq.p =
      A.toCat.comp k (A.toCat.comp X.g X.f) := hk
  have hs : A.toCat.comp Y.g pp.p = A.toCat.comp pp.q X.g := pp.sq
  refine ⟨Quot.mk _ (AdelmanPreHom.mk (A := A) (X := X) (Y := Y) qq.p
    (pp.p - A.toCat.comp k X.g) (pp.q - A.toCat.comp Y.g k) ?_ ?_), ?_⟩
  · rw [sub_comp', A.toCat.assoc k X.g X.f, ← hk']
    abel
  · rw [comp_sub', sub_comp', hs, A.toCat.assoc Y.g k X.g]
  · apply Quot.sound
    refine ⟨0, ?_⟩
    apply Quot.sound
    refine ⟨-k, ?_⟩
    change (pp.p - A.toCat.comp k X.g) + -pp.p - A.toCat.comp Y.f (0 : A.toCat.Hom X.objB Y.objA) =
      A.toCat.comp (-k) X.g
    rw [comp_zero', sub_zero, neg_comp']
    abel

end Phi

theorem fp_mk_eq {B : AdditiveCat} {X Y : FpObj B} (m₁ m₂ : FpPreHom B X Y)
    (k : B.toCat.Hom Y.cod X.dom) (h : m₁.p - m₂.p = B.toCat.comp k Y.u) :
    (Quot.mk (@FpRel B X Y) m₁) = Quot.mk (@FpRel B X Y) m₂ := Quot.sound ⟨k, h⟩

theorem fp_mk_eq_of_p {B : AdditiveCat} {X Y : FpObj B} (m₁ m₂ : FpPreHom B X Y)
    (h : m₁.p = m₂.p) : (Quot.mk (@FpRel B X Y) m₁) = Quot.mk (@FpRel B X Y) m₂ :=
  fp_mk_eq m₁ m₂ 0 (by rw [h, sub_self, zero_comp'])

/-! ### Essential surjectivity -/

section Ess
variable {A : AdditiveCat}

theorem zero_eq' {X Y : A.toCat.Obj} : A.zero X Y = (0 : A.toCat.Hom X Y) := rfl

def essF {a1 b0 b1 : A.toCat.Obj} (p : A.toCat.Hom b1 a1) (v : A.toCat.Hom b1 b0) :
    A.toCat.Hom b1 (A.biprod a1 b0) :=
  A.toCat.comp (A.inl a1 b0) p + A.toCat.comp (A.inr a1 b0) v

def essG {a1 a0 b0 : A.toCat.Obj} (u : A.toCat.Hom a1 a0) (q : A.toCat.Hom b0 a0) :
    A.toCat.Hom (A.biprod a1 b0) (A.biprod a0 b0) :=
  A.toCat.comp (A.inl a0 b0) (A.toCat.comp u (A.fst a1 b0)) -
    A.toCat.comp (A.inl a0 b0) (A.toCat.comp q (A.snd a1 b0)) +
    A.toCat.comp (A.inr a0 b0) (A.snd a1 b0)

theorem essG_inl {a1 a0 b0 : A.toCat.Obj} (u : A.toCat.Hom a1 a0) (q : A.toCat.Hom b0 a0) :
    A.toCat.comp (essG u q) (A.inl a1 b0) = A.toCat.comp (A.inl a0 b0) u := by
  simp only [essG, add_comp', sub_comp', A.toCat.assoc, A.fst_inl, A.snd_inl, A.toCat.comp_id,
    zero_eq', comp_zero', sub_zero, add_zero]

theorem essG_inr {a1 a0 b0 : A.toCat.Obj} (u : A.toCat.Hom a1 a0) (q : A.toCat.Hom b0 a0) :
    A.toCat.comp (essG u q) (A.inr a1 b0) = A.inr a0 b0 - A.toCat.comp (A.inl a0 b0) q := by
  simp only [essG, add_comp', sub_comp', A.toCat.assoc, A.fst_inr, A.snd_inr, A.toCat.comp_id,
    zero_eq', comp_zero']
  abel

theorem essG_fst {a1 a0 b0 : A.toCat.Obj} (u : A.toCat.Hom a1 a0) (q : A.toCat.Hom b0 a0) :
    A.toCat.comp (A.fst a0 b0) (essG u q) =
      A.toCat.comp u (A.fst a1 b0) - A.toCat.comp q (A.snd a1 b0) := by
  simp only [essG, comp_add', comp_sub', ← A.toCat.assoc, A.fst_inl, A.fst_inr, A.toCat.id_comp,
    zero_eq', zero_comp', add_zero]

theorem essG_snd {a1 a0 b0 : A.toCat.Obj} (u : A.toCat.Hom a1 a0) (q : A.toCat.Hom b0 a0) :
    A.toCat.comp (A.snd a0 b0) (essG u q) = A.snd a1 b0 := by
  simp only [essG, comp_add', comp_sub', ← A.toCat.assoc, A.snd_inl, A.snd_inr, A.toCat.id_comp,
    zero_eq', zero_comp', sub_zero, zero_add]

theorem essG_essF {a1 a0 b0 b1 : A.toCat.Obj} (u : A.toCat.Hom a1 a0) (q : A.toCat.Hom b0 a0)
    (p : A.toCat.Hom b1 a1) (v : A.toCat.Hom b1 b0)
    (h : A.toCat.comp u p = A.toCat.comp q v) :
    A.toCat.comp (essG u q) (essF p v) = A.toCat.comp (A.inr a0 b0) v := by
  rw [essF, comp_add', ← A.toCat.assoc, ← A.toCat.assoc, essG_inl, essG_inr, sub_comp']
  simp only [A.toCat.assoc]
  rw [h]
  abel

theorem essF_fst {a1 b0 b1 : A.toCat.Obj} (p : A.toCat.Hom b1 a1) (v : A.toCat.Hom b1 b0) :
    A.toCat.comp (A.fst a1 b0) (essF p v) = p := by
  simp only [essF, comp_add', ← A.toCat.assoc, A.fst_inl, A.fst_inr, A.toCat.id_comp,
    zero_eq', zero_comp', add_zero]

theorem essF_snd {a1 b0 b1 : A.toCat.Obj} (p : A.toCat.Hom b1 a1) (v : A.toCat.Hom b1 b0) :
    A.toCat.comp (A.snd a1 b0) (essF p v) = v := by
  simp only [essF, comp_add', ← A.toCat.assoc, A.snd_inl, A.snd_inr, A.toCat.id_comp,
    zero_eq', zero_comp', zero_add]

abbrev essObj {U V : FpObj A} (w : FpPreHom A U V) : AdelmanObj A where
  objA := V.dom
  objB := A.biprod U.dom V.cod
  objC := A.biprod U.cod V.cod
  f := essF w.p V.u
  g := essG U.u w.q

def essSP {U V : FpObj A} (w : FpPreHom A U V) : FpPreHom A (PhiU (essObj w)) U :=
  FpPreHom.mk (A.inl U.dom V.cod) (A.inl U.cod V.cod) (essG_inl U.u w.q)

def essSQ {U V : FpObj A} (w : FpPreHom A U V) : FpPreHom A (PhiV (essObj w)) V :=
  FpPreHom.mk (A.toCat.id V.dom) (A.inr U.cod V.cod)
    (by
      change A.toCat.comp (A.toCat.comp (essG U.u w.q) (essF w.p V.u)) (A.toCat.id V.dom) =
        A.toCat.comp (A.inr U.cod V.cod) V.u
      rw [A.toCat.comp_id]
      exact essG_essF U.u w.q w.p V.u w.sq)

def essTP {U V : FpObj A} (w : FpPreHom A U V) : FpPreHom A U (PhiU (essObj w)) :=
  FpPreHom.mk (A.fst U.dom V.cod) (A.fst U.cod V.cod + A.toCat.comp w.q (A.snd U.cod V.cod))
    (by
      change A.toCat.comp U.u (A.fst U.dom V.cod) =
        A.toCat.comp (A.fst U.cod V.cod + A.toCat.comp w.q (A.snd U.cod V.cod)) (essG U.u w.q)
      rw [add_comp', A.toCat.assoc, essG_fst, essG_snd]
      abel)

def essTQ {U V : FpObj A} (w : FpPreHom A U V) : FpPreHom A V (PhiV (essObj w)) :=
  FpPreHom.mk (A.toCat.id V.dom) (A.snd U.cod V.cod)
    (by
      change A.toCat.comp V.u (A.toCat.id V.dom) =
        A.toCat.comp (A.snd U.cod V.cod) (A.toCat.comp (essG U.u w.q) (essF w.p V.u))
      rw [A.toCat.comp_id, essG_essF U.u w.q w.p V.u w.sq, ← A.toCat.assoc, A.snd_inr,
        A.toCat.id_comp])

def essS {U V : FpObj A} (w : FpPreHom A U V) :
    FpPreHom (fpCat A) (FpObj.mk U V (Quot.mk _ w)) (PhiObj (essObj w)) :=
  FpPreHom.mk (Quot.mk _ (essSP w)) (Quot.mk _ (essSQ w)) (by
    apply Quot.sound
    refine ⟨-A.inr U.dom V.cod, ?_⟩
    change A.toCat.comp (A.inl U.dom V.cod) w.p - A.toCat.comp (essF w.p V.u) (A.toCat.id V.dom) =
      A.toCat.comp (-A.inr U.dom V.cod) V.u
    rw [A.toCat.comp_id, neg_comp', essF]
    abel)

def essT {U V : FpObj A} (w : FpPreHom A U V) :
    FpPreHom (fpCat A) (PhiObj (essObj w)) (FpObj.mk U V (Quot.mk _ w)) :=
  FpPreHom.mk (Quot.mk _ (essTP w)) (Quot.mk _ (essTQ w)) (by
    apply Quot.sound
    refine ⟨0, ?_⟩
    change A.toCat.comp (A.fst U.dom V.cod) (essF w.p V.u) - A.toCat.comp w.p (A.toCat.id V.dom) =
      A.toCat.comp (0 : A.toCat.Hom _ _) (A.toCat.comp (essG U.u w.q) (essF w.p V.u))
    rw [essF_fst, A.toCat.comp_id, sub_self, zero_comp'])

theorem ess_ts {U V : FpObj A} (w : FpPreHom A U V) :
    (freydCat A).toCat.comp (Quot.mk _ (essT w)) (Quot.mk _ (essS w)) =
      (freydCat A).toCat.id (FpObj.mk U V (Quot.mk _ w)) :=
  fp_mk_eq_of_p _ _ (fp_mk_eq_of_p _ _ (A.fst_inl U.dom V.cod))

theorem ess_st {U V : FpObj A} (w : FpPreHom A U V) :
    (freydCat A).toCat.comp (Quot.mk _ (essS w)) (Quot.mk _ (essT w)) =
      (freydCat A).toCat.id (PhiObj (essObj w)) := by
  apply fp_mk_eq_of_p
  apply fp_mk_eq (k := -(A.toCat.comp (A.inr U.dom V.cod) (A.snd U.cod V.cod)))
  change A.toCat.comp (A.inl U.dom V.cod) (A.fst U.dom V.cod) - A.toCat.id (A.biprod U.dom V.cod) =
    A.toCat.comp (-(A.toCat.comp (A.inr U.dom V.cod) (A.snd U.cod V.cod))) (essG U.u w.q)
  have hb : A.toCat.comp (A.inl U.dom V.cod) (A.fst U.dom V.cod) +
      A.toCat.comp (A.inr U.dom V.cod) (A.snd U.dom V.cod) = A.toCat.id (A.biprod U.dom V.cod) :=
    A.biprod_id U.dom V.cod
  rw [neg_comp', A.toCat.assoc, essG_snd, ← hb]
  abel

theorem Phi_ess (Z : (freydCat A).toCat.Obj) :
    ∃ X : AdelmanObj A, Nonempty (CatIso (freydCat A).toCat (PhiObj X) Z) := by
  obtain ⟨U, V, wc⟩ := Z
  obtain ⟨w, rfl⟩ := Quot.exists_rep wc
  exact ⟨essObj w, ⟨{ hom := Quot.mk _ (essT w)
                      inv := Quot.mk _ (essS w)
                      hom_inv := ess_ts w
                      inv_hom := ess_st w }⟩⟩

end Ess

/-! ### Fully faithful and essentially surjective functors give equivalences -/

theorem equiv_of_ff_es {C D : Cat} (F : Functor C D)
    (hfull : ∀ {X Y : C.Obj} (f : D.Hom (F.obj X) (F.obj Y)), ∃ g : C.Hom X Y, F.map g = f)
    (hfaith : ∀ {X Y : C.Obj} (f g : C.Hom X Y), F.map f = F.map g → f = g)
    (hes : ∀ Y : D.Obj, ∃ X : C.Obj, Nonempty (CatIso D (F.obj X) Y)) :
    ∃ e : CatEquiv C D, e.toFun = F := by
  choose G0 hG0 using hes
  let i : ∀ Y : D.Obj, CatIso D (F.obj (G0 Y)) Y := fun Y => Classical.choice (hG0 Y)
  choose Gm hGm using fun (Y Y' : D.Obj) (f : D.Hom Y Y') =>
    hfull (X := G0 Y) (Y := G0 Y') (D.comp (i Y').inv (D.comp f (i Y).hom))
  let Ginv : Functor D C :=
    { obj := G0
      map := fun {Y Y'} f => Gm Y Y' f
      map_id := fun Y => by
        apply hfaith
        rw [hGm, F.map_id, D.id_comp]
        exact (i Y).inv_hom
      map_comp := fun {Y1 Y2 Y3} g f => by
        apply hfaith
        rw [F.map_comp, hGm, hGm, hGm]
        simp only [D.assoc]
        rw [← D.assoc (i Y2).hom, (i Y2).hom_inv, D.id_comp] }
  choose Uh hUh using fun X : C.Obj => hfull (X := X) (Y := G0 (F.obj X)) (i (F.obj X)).inv
  choose Ui hUi using fun X : C.Obj => hfull (X := G0 (F.obj X)) (Y := X) (i (F.obj X)).hom
  refine ⟨{ toFun := F
            invFun := Ginv
            unitIso :=
              { app := fun X =>
                  { hom := Uh X
                    inv := Ui X
                    hom_inv := by
                      apply hfaith
                      change F.map (C.comp (Uh X) (Ui X)) = F.map (C.id (G0 (F.obj X)))
                      rw [F.map_comp, hUh, hUi, F.map_id]
                      exact (i (F.obj X)).inv_hom
                    inv_hom := by
                      apply hfaith
                      change F.map (C.comp (Ui X) (Uh X)) = F.map (C.id X)
                      rw [F.map_comp, hUh, hUi, F.map_id]
                      exact (i (F.obj X)).hom_inv }
                naturality := fun {X Y} f => by
                  apply hfaith
                  change F.map (C.comp (Uh Y) f) = F.map (C.comp (Gm _ _ (F.map f)) (Uh X))
                  rw [F.map_comp, F.map_comp, hUh, hUh, hGm]
                  simp only [D.assoc]
                  rw [(i (F.obj X)).hom_inv, D.comp_id] }
            counitIso :=
              { app := fun Y => i Y
                naturality := fun {Y Y'} f => by
                  change D.comp (i Y').hom (F.map (Gm Y Y' f)) = D.comp f (i Y).hom
                  rw [hGm, ← D.assoc, (i Y').hom_inv, D.id_comp] } }, rfl⟩

/-! ### Compatibility with the embeddings -/

section Emb
variable (A : AdditiveCat)

def embHP (X : A.toCat.Obj) : FpPreHom A ((freydEmbed A).obj X).dom
    (PhiObj ((adelmanEmbed A).obj X)).dom :=
  FpPreHom.mk (A.toCat.id X) (A.toCat.id A.zeroObj)
    (by
      change A.toCat.comp (A.zero X A.zeroObj) (A.toCat.id X) =
        A.toCat.comp (A.toCat.id A.zeroObj) (A.zero X A.zeroObj)
      rw [A.toCat.comp_id, A.toCat.id_comp])

def embHQ (X : A.toCat.Obj) : FpPreHom A ((freydEmbed A).obj X).cod
    (PhiObj ((adelmanEmbed A).obj X)).cod :=
  FpPreHom.mk (A.toCat.id A.zeroObj) (A.toCat.id A.zeroObj)
    (by
      change A.toCat.comp (A.zero A.zeroObj A.zeroObj) (A.toCat.id A.zeroObj) =
        A.toCat.comp (A.toCat.id A.zeroObj)
          (A.toCat.comp (A.zero X A.zeroObj) (A.zero A.zeroObj X))
      rw [A.toCat.comp_id, A.toCat.id_comp, A.comp_zero_pf])

def embIP (X : A.toCat.Obj) : FpPreHom A (PhiObj ((adelmanEmbed A).obj X)).dom
    ((freydEmbed A).obj X).dom :=
  FpPreHom.mk (A.toCat.id X) (A.toCat.id A.zeroObj)
    (by
      change A.toCat.comp (A.zero X A.zeroObj) (A.toCat.id X) =
        A.toCat.comp (A.toCat.id A.zeroObj) (A.zero X A.zeroObj)
      rw [A.toCat.comp_id, A.toCat.id_comp])

def embIQ (X : A.toCat.Obj) : FpPreHom A (PhiObj ((adelmanEmbed A).obj X)).cod
    ((freydEmbed A).obj X).cod :=
  FpPreHom.mk (A.toCat.id A.zeroObj) (A.toCat.id A.zeroObj)
    (by
      change A.toCat.comp (A.toCat.comp (A.zero X A.zeroObj) (A.zero A.zeroObj X))
          (A.toCat.id A.zeroObj) =
        A.toCat.comp (A.toCat.id A.zeroObj) (A.zero A.zeroObj A.zeroObj)
      rw [A.toCat.comp_id, A.toCat.id_comp, A.comp_zero_pf])

def embIso (X : A.toCat.Obj) :
    CatIso (freydCat A).toCat (PhiObj ((adelmanEmbed A).obj X)) ((freydEmbed A).obj X) where
  hom := Quot.mk _ (FpPreHom.mk (Quot.mk _ (embHP A X)) (Quot.mk _ (embHQ A X))
    (fp_mk_eq_of_p _ _ (by
      change A.toCat.comp (A.toCat.id X) (A.zero A.zeroObj X) =
        A.toCat.comp (A.zero A.zeroObj X) (A.toCat.id A.zeroObj)
      rw [A.toCat.comp_id, A.toCat.id_comp])))
  inv := Quot.mk _ (FpPreHom.mk (Quot.mk _ (embIP A X)) (Quot.mk _ (embIQ A X))
    (fp_mk_eq_of_p _ _ (by
      change A.toCat.comp (A.toCat.id X) (A.zero A.zeroObj X) =
        A.toCat.comp (A.zero A.zeroObj X) (A.toCat.id A.zeroObj)
      rw [A.toCat.comp_id, A.toCat.id_comp])))
  hom_inv := fp_mk_eq_of_p _ _ (fp_mk_eq_of_p _ _ (A.toCat.id_comp _))
  inv_hom := fp_mk_eq_of_p _ _ (fp_mk_eq_of_p _ _ (A.toCat.id_comp _))

def embNatIso : NatIso (funComp (Phi A) (adelmanEmbed A)) (freydEmbed A) where
  app := embIso A
  naturality := fun f =>
    fp_mk_eq_of_p _ _ (fp_mk_eq_of_p _ _ ((A.toCat.id_comp f).trans (A.toCat.comp_id f).symm))

end Emb

/-! ### A nontrivial additive category -/

abbrev zCat : Cat where
  Obj := ℕ
  Hom m n := (Fin m → ℤ) →+ (Fin n → ℤ)
  id _ := AddMonoidHom.id _
  comp g f := g.comp f
  id_comp _ := AddMonoidHom.id_comp _
  comp_id _ := AddMonoidHom.comp_id _
  assoc _ _ _ := AddMonoidHom.comp_assoc _ _ _

def zAdd : AdditiveCat where
  toCat := zCat
  zero X Y := (0 : (Fin X → ℤ) →+ (Fin Y → ℤ))
  add f g := (f + g : (Fin _ → ℤ) →+ (Fin _ → ℤ))
  neg f := (-f : (Fin _ → ℤ) →+ (Fin _ → ℤ))
  add_assoc f g h := _root_.add_assoc (f : (Fin _ → ℤ) →+ (Fin _ → ℤ)) g h
  zero_add f := _root_.zero_add (f : (Fin _ → ℤ) →+ (Fin _ → ℤ))
  add_comm f g := _root_.add_comm (f : (Fin _ → ℤ) →+ (Fin _ → ℤ)) g
  add_neg f := _root_.add_neg_cancel (f : (Fin _ → ℤ) →+ (Fin _ → ℤ))
  comp_add_left h₁ h₂ f := AddMonoidHom.add_comp (h₁ : (Fin _ → ℤ) →+ (Fin _ → ℤ)) h₂ f
  comp_add_right h f₁ f₂ := AddMonoidHom.comp_add (h : (Fin _ → ℤ) →+ (Fin _ → ℤ)) f₁ f₂
  zeroObj := 0
  zeroObj_id := AddMonoidHom.ext fun x => funext fun i => i.elim0
  biprod m n := m + n
  inl m n := AddMonoidHom.mk' (fun x : Fin m → ℤ => (Fin.append x (0 : Fin n → ℤ) : Fin (m + n) → ℤ))
    (by
      intro a b
      funext i
      refine Fin.addCases ?_ ?_ i <;> simp)
  inr m n := AddMonoidHom.mk' (fun x : Fin n → ℤ => (Fin.append (0 : Fin m → ℤ) x : Fin (m + n) → ℤ))
    (by
      intro a b
      funext i
      refine Fin.addCases ?_ ?_ i <;> simp)
  fst m n := AddMonoidHom.mk' (fun y : Fin (m + n) → ℤ => fun i : Fin m => y (Fin.castAdd n i))
    (fun _ _ => rfl)
  snd m n := AddMonoidHom.mk' (fun y : Fin (m + n) → ℤ => fun i : Fin n => y (Fin.natAdd m i))
    (fun _ _ => rfl)
  fst_inl m n := AddMonoidHom.ext fun x => funext fun i => by simp [zCat]
  snd_inr m n := AddMonoidHom.ext fun x => funext fun i => by simp [zCat]
  fst_inr m n := AddMonoidHom.ext fun x => funext fun i => by simp [zCat]
  snd_inl m n := AddMonoidHom.ext fun x => funext fun i => by simp [zCat]
  biprod_id m n := AddMonoidHom.ext fun y => funext fun i => by
    refine Fin.addCases ?_ ?_ i <;> simp [zCat]

theorem zAdd_nontrivial : ∃ X : zAdd.toCat.Obj, zAdd.toCat.id X ≠ zAdd.zero X X := by
  refine ⟨(1 : ℕ), fun h => ?_⟩
  have h' : (AddMonoidHom.id (Fin 1 → ℤ)) = (0 : (Fin 1 → ℤ) →+ (Fin 1 → ℤ)) := h
  have := congrFun (congrArg (fun f : (Fin 1 → ℤ) →+ (Fin 1 → ℤ) => f (fun _ => 1)) h') 0
  simp at this

end Mo454117

theorem OMA.solution : type_of% @OMA.S_mo_454117.main := by
  refine ⟨fun A => ?_, ⟨Mo454117.zAdd, Mo454117.zAdd_nontrivial⟩⟩
  obtain ⟨e, he⟩ := Mo454117.equiv_of_ff_es (Mo454117.Phi A)
    (fun f => Mo454117.Phi_full f) (fun f g h => Mo454117.Phi_faithful f g h)
    (fun Z => Mo454117.Phi_ess Z)
  refine ⟨e, ?_⟩
  rw [he]
  exact ⟨Mo454117.embNatIso A⟩
