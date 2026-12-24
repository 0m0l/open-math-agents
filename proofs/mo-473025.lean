import OMAStatements.S_mo_473025
import Mathlib

-- Problem: mo-473025
-- Upstream: https://mathoverflow.net/questions/473025
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_473025
namespace OMA.Aux_mo_473025
variable {A : Type} [CommRing A]

omit [CommRing A] in
lemma eqM {M N : Mat2 A} (a : M.a = N.a) (b : M.b = N.b)
    (c : M.c = N.c) (d : M.d = N.d) : M = N := by
  cases M
  cases N
  simp_all

lemma assoc (M N P : Mat2 A) : (M.mul N).mul P = M.mul (N.mul P) := by
  apply eqM <;> simp only [Mat2.mul] <;> ring

lemma detMul (M N : Mat2 A) : (M.mul N).det = M.det * N.det := by
  simp only [Mat2.det, Mat2.mul]
  ring

lemma invId (P : GL2 A) : P.detUnit.inv *
    (P.mat.a * P.mat.d - P.mat.b * P.mat.c) = 1 := by
  change P.detUnit.inv * P.mat.det = 1
  rw [P.det_eq, P.detUnit.inv_val]

lemma left (P : GL2 A) (M : Mat2 A) : P.inv.mat.mul (P.mat.mul M) = M := by
  apply eqM <;> simp only [GL2.inv, Mat2.mul]
  · linear_combination M.a * invId P
  · linear_combination M.b * invId P
  · linear_combination M.c * invId P
  · linear_combination M.d * invId P

lemma right (P : GL2 A) (M : Mat2 A) : P.mat.mul (P.inv.mat.mul M) = M := by
  apply eqM <;> simp only [GL2.inv, Mat2.mul]
  · linear_combination M.a * invId P
  · linear_combination M.b * invId P
  · linear_combination M.c * invId P
  · linear_combination M.d * invId P

def conjM (P : GL2 A) (M : Mat2 A) := (P.inv.mat.mul M).mul P.mat

lemma intertwine (P : GL2 A) (M : Mat2 A) :
    M.mul P.mat = P.mat.mul (conjM P M) := by
  rw [conjM, assoc, right]

lemma eigen (P : GL2 A) (M : Mat2 A) (x : A)
    (ha : (conjM P M).a = x) (hc : (conjM P M).c = 0) :
    M.mulVec (P.mat.a, P.mat.c) = (x * P.mat.a, x * P.mat.c) := by
  change ((M.mul P.mat).a, (M.mul P.mat).c) = _
  rw [intertwine]
  simp [Mat2.mul, ha, hc, mul_comm]

lemma detConj (P : GL2 A) (M : Mat2 A) : (conjM P M).det = M.det := by
  rw [conjM, detMul, detMul, P.det_eq, P.inv.det_eq]
  change P.detUnit.inv * M.det * P.detUnit.val = _
  rw [mul_right_comm, P.detUnit.inv_val, one_mul]

lemma extendCol (v : A × A) (hv : IsUnimodular v) :
    ∃ P : GL2 A, (P.mat.a, P.mat.c) = v := by
  rcases hv with h | h
  · exact ⟨⟨⟨v.1, 0, v.2, 1⟩, h.unit, by simp [Mat2.det]⟩, rfl⟩
  · exact ⟨⟨⟨v.1, -1, v.2, 0⟩, h.unit, by simp [Mat2.det]⟩, rfl⟩

lemma ordinary (P : GL2 A) (M : Mat2 A) (x : Aˣ)
    (hv : M.mulVec (P.mat.a, P.mat.c) = (x.val * P.mat.a, x.val * P.mat.c))
    (hd : M.det = x.val) :
    (conjM P M).a = x.val ∧ (conjM P M).c = 0 ∧ (conjM P M).d = 1 := by
  have e : ((conjM P M).a, (conjM P M).c) = (x.val, 0) := by
    unfold conjM
    rw [assoc]
    change P.inv.mat.mulVec (M.mulVec (P.mat.a, P.mat.c)) = _
    rw [hv]
    apply Prod.ext <;> simp only [Mat2.mulVec, GL2.inv]
    · linear_combination x.val * invId P
    · ring
  obtain ⟨a,c⟩ := Prod.mk.inj e
  refine ⟨a,c,x.isUnit.mul_left_cancel ?_⟩
  have h := (detConj P M).trans hd
  simpa [Mat2.det, a,c] using h

lemma act (M N : Mat2 A) (v : A × A) :
    (M.mul N).mulVec v = M.mulVec (N.mulVec v) := by
  apply Prod.ext <;> simp only [Mat2.mul, Mat2.mulVec] <;> ring

lemma uniqueLine (P : GL2 A) (M : Mat2 A) (x : A)
    (hc : (conjM P M).c = 0) (hd : (conjM P M).d = 1)
    (hu : IsUnit (x - 1)) (w : A × A)
    (hw : M.mulVec w = (x*w.1,x*w.2)) :
    ∃ t : A, w = (t * P.mat.a, t * P.mat.c) := by
  let v := P.inv.mat.mulVec w
  have back : P.mat.mulVec v = w := by
    unfold v
    apply Prod.ext <;> simp only [Mat2.mulVec, GL2.inv]
    · linear_combination w.1 * invId P
    · linear_combination w.2 * invId P
  have e : (conjM P M).mulVec v = (x*v.1,x*v.2) := by
    rw [conjM, act, back, act, hw]
    apply Prod.ext <;> simp only [v, Mat2.mulVec] <;> ring
  have h : v.2 = x * v.2 := by
    simpa [Mat2.mulVec,hc,hd] using congrArg Prod.snd e
  have z : v.2 = 0 := by
    apply hu.mul_right_cancel
    linear_combination -h
  exact ⟨v.1, back.symm.trans (by simp [Mat2.mulVec,z,mul_comm])⟩

lemma diag (L : IsLocalCommRing A) (M : Mat2 A) (x : A)
    (hd : M.det = x) (ht : M.trace = x + 1)
    (ha : IsUnit (M.a - 1)) (hc : ¬ IsUnit M.c) :
    ∃ P : GL2 A, (P.inv.mat.mul M).mul P.mat = ⟨x,0,0,1⟩ := by
  let N : Mat2 A := ⟨M.a-1,-M.b,M.c,M.a-1⟩
  have u : IsUnit N.det := by
    have H := L.2 N.det (-M.b*M.c) (by
      simp only [N,Mat2.det,sub_add_cancel]
      exact ha.mul ha)
    exact H.resolve_right (fun h => hc (isUnit_of_mul_isUnit_right h))
  let P : GL2 A := ⟨N,u.unit,rfl⟩
  have e : M.mul P.mat = P.mat.mul ⟨x,0,0,1⟩ := by
    unfold Mat2.det at hd
    unfold Mat2.trace at ht
    apply eqM <;> simp only [P,N,Mat2.mul]
    · linear_combination M.a * ht - hd
    · ring
    · linear_combination M.c * ht
    · linear_combination hd - ht
  exact ⟨P, by rw [assoc,e,left]⟩

def D (t : A) : DualNum A := ⟨1,t⟩

lemma Dmul (s t : A) : D s * D t = D (s+t) := by
  change DualNum.mk (1*1 : A) (1*t+s*1) = _
  simp [D,add_comm]

def liftM (A : Type) [CommRing A] (g : ZGroup) : GL2 (DualNum A) where
  mat := ⟨D (g.val : A),0,0,D (-(g.val : A))⟩
  detUnit := 1
  det_eq := by
    simp only [Mat2.det,Dmul,add_neg_cancel,mul_zero,sub_zero]
    rfl

def liftRep (A : Type) [CommRing A] : Rep2 ZGroup (DualNum A) where
  toFun := liftM A
  map_one := by
    change Mat2.mk (D ((0 : ℤ) : A)) 0 0 (D (-((0 : ℤ) : A))) = _
    rw [Int.cast_zero, neg_zero]
    rfl
  map_mul g h := by
    have e : (g*h).val = g.val + h.val := rfl
    simp [liftM,Mat2.mul,e,Dmul,add_comm]

lemma bad (hne : (1 : A) ≠ 0) : ¬ IsOrdinary (liftRep A) (fun _ => 1) := by
  rintro ⟨P,h⟩
  let g : ZGroup := ⟨1⟩
  have E := eigen P ((liftRep A).toFun g).mat 1 (h g).1 (h g).2.1
  have eg : g.val = 1 := rfl
  simp only [liftRep,liftM,Mat2.mulVec,eg,Int.cast_one,zero_mul,add_zero,zero_add,one_mul] at E
  obtain ⟨a,c⟩ := Prod.mk.inj E
  have za := congrArg DualNum.eps a
  have zc := congrArg DualNum.eps c
  change 1 * P.mat.a.eps + 1 * P.mat.a.re = P.mat.a.eps at za
  change 1 * P.mat.c.eps + (-1) * P.mat.c.re = P.mat.c.eps at zc
  simp at za zc
  have e := congrArg DualNum.re (invId P)
  change P.detUnit.inv.re * (P.mat.a.re * P.mat.d.re + -(P.mat.b.re * P.mat.c.re)) = 1 at e
  exact hne (by simpa [za,zc] using e.symm)

end OMA.Aux_mo_473025
open OMA.Aux_mo_473025

theorem OMA.solution : type_of% @OMA.S_mo_473025.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro I _ A _ L ρ χ
    constructor
    · rintro ⟨P,h⟩
      refine ⟨(P.mat.a,P.mat.c),?_,?_⟩
      · have u : IsUnit P.mat.det := P.det_eq.symm ▸ P.detUnit.isUnit
        unfold Mat2.det at u
        rw [sub_eq_add_neg, ← neg_mul] at u
        rcases L.2 _ _ u with a | c
        · exact Or.inl (isUnit_of_mul_isUnit_left a)
        · exact Or.inr (isUnit_of_mul_isUnit_right c)
      · intro g
        obtain ⟨a,c,d⟩ := h g
        refine ⟨eigen P _ _ a c,?_⟩
        rw [← detConj P, Mat2.det, conjM,a,c,d]
        ring
    · rintro ⟨v,hv,h⟩
      obtain ⟨P,rfl⟩ := extendCol v hv
      exact ⟨P,fun g => ordinary P _ (χ g) (h g).1 (h g).2⟩
  · rintro I _ A _ ρ χ P h ⟨g,u⟩ w hw
    exact uniqueLine P _ _ (h g).2.1 (h g).2.2 u w (hw g)
  · intro A _ L M x hd ht ha _ hc
    exact diag L M.mat x.val hd ht ha hc
  · intro k _ h
    exact ⟨liftRep k,fun _ => rfl,fun g => (liftM k g).det_eq,bad h⟩
