import OMAStatements.S_mo_315926
import Mathlib

-- Problem: mo-315926
-- Upstream: https://mathoverflow.net/questions/315926
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_315926
open OMA.S_mo_315926

variable (R : CRingData)

instance : Zero R.Carrier := ⟨R.zero⟩
instance : Add R.Carrier := ⟨R.add⟩
instance : Neg R.Carrier := ⟨R.neg⟩

lemma mz (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h := R.mul_add a R.zero R.zero
  rw [R.zero_add] at h
  have e := congrArg (fun z => R.add z (R.neg (R.mul a R.zero))) h
  rw [R.add_assoc, R.add_neg, R.add_zero] at e
  exact e.symm

instance : CommRing R.Carrier where
  zero := R.zero
  one := R.one
  add := R.add
  mul := R.mul
  neg := R.neg
  add_assoc := R.add_assoc
  add_comm := R.add_comm
  add_zero := R.add_zero
  zero_add := R.zero_add
  neg_add_cancel a := (R.add_comm _ _).trans (R.add_neg a)
  mul_assoc := R.mul_assoc
  mul_comm := R.mul_comm
  one_mul := R.one_mul
  mul_one := R.mul_one
  left_distrib := R.mul_add
  right_distrib a b c := by
    change R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_zero := mz R
  zero_mul a := (R.mul_comm _ _).trans (mz R a)

def flip (p : UnimodPair R) : UnimodPair R :=
  ⟨p.lam, -p.mu, p.cofR, -p.cofS, by
    change p.cofR * p.lam + -p.cofS * -p.mu = 1
    rw [neg_mul_neg]
    exact p.unimod⟩

lemma equiv (p q : UnimodPair R) :
    ProjEq R p q ↔ ProjEq R (flip R p) (flip R q) := by
  constructor
  · rintro ⟨c,d,h,l,m⟩
    refine ⟨c,d,h,l,?_⟩
    change -q.mu = c * -p.mu
    rw [m, mul_neg]
    rfl
  · rintro ⟨c,d,h,l,m⟩
    refine ⟨c,d,h,l,?_⟩
    change -q.mu = c * -p.mu at m
    rw [mul_neg] at m
    exact neg_injective m

lemma twice (p : UnimodPair R) : ProjEq R (flip R (flip R p)) p := by
  refine ⟨1,1,one_mul _,(one_mul _).symm,?_⟩
  change p.mu = 1 * - -p.mu
  rw [neg_neg, one_mul]

lemma scale (p q : UnimodPair R) (h : q.lam * p.mu = q.mu * p.lam) :
    ProjEq R p q := by
  have hp : p.cofR * p.lam + p.cofS * p.mu = 1 := p.unimod
  let c := p.cofR * q.lam + p.cofS * q.mu
  have l : q.lam = c * p.lam := by
    unfold c
    linear_combination p.cofS * h - q.lam * hp
  have m : q.mu = c * p.mu := by
    unfold c
    linear_combination -p.cofR * h - q.mu * hp
  refine ⟨c,q.cofR * p.lam + q.cofS * p.mu,?_,l,m⟩
  have hq : q.cofR * q.lam + q.cofS * q.mu = 1 := q.unimod
  rw [l,m] at hq
  change c * (q.cofR * p.lam + q.cofS * p.mu) = 1
  linear_combination hq

lemma liftPoint (a u x : R.Carrier) (w : InvertibleIdealWitness R a u x) :
    ∃ p : HeckePoint R a u x, ∀ q : HeckePoint R a u x, ProjEq R p.pair q.pair := by
  have hu : u = w.cof.lam * w.gen := w.eq_u
  have hx : x - a = w.cof.mu * w.gen := w.eq_xa
  refine ⟨⟨flip R w.cof, ?_⟩, ?_⟩
  · change w.cof.lam * (x - a) + -w.cof.mu * u = 0
    simp only [hu,hx]
    ring
  · intro q
    apply scale
    change q.pair.lam * -w.cof.mu = q.pair.mu * w.cof.lam
    apply sub_eq_zero.mp
    apply w.nzd
    have h : q.pair.lam * (x - a) + q.pair.mu * u = 0 := q.rel
    simp only [hu,hx] at h
    change (q.pair.lam * -w.cof.mu - q.pair.mu * w.cof.lam) * w.gen = 0
    linear_combination -h

lemma away (inv : R.Carrier → R.Carrier) (hi : ∀ z, z ≠ 0 → z * inv z = 1)
    (a u x : R.Carrier) (h : u ≠ 0 ∨ x ≠ a) :
    ∃ p : HeckePoint R a u x, ∀ q : HeckePoint R a u x, ProjEq R p.pair q.pair := by
  obtain ⟨r,s,e⟩ : ∃ r s : R.Carrier, r * u + s * (x-a) = 1 := by
    rcases h with hu | hx
    · exact ⟨inv u,0,by rw [zero_mul,add_zero,mul_comm,hi u hu]⟩
    · exact ⟨0,inv (x-a),by rw [zero_mul,zero_add,mul_comm,hi _ (sub_ne_zero.mpr hx)]⟩
  apply liftPoint R a u x
  exact ⟨1,fun z hz => (mul_one z).symm.trans hz,⟨u,x-a,r,s,e⟩,
    (mul_one u).symm,(mul_one (x-a)).symm⟩

end OMA.Aux_mo_315926

open OMA.S_mo_315926 OMA.Aux_mo_315926

theorem OMA.solution : type_of% @OMA.S_mo_315926.main := by
  refine ⟨?_,fun K => away K.toCRingData K.inv K.mul_inv,?_,liftPoint⟩
  · intro R a u x
    refine ⟨fun p => ⟨OMA.Aux_mo_315926.flip R p.pair,?_⟩,
      fun q => ⟨OMA.Aux_mo_315926.flip R q.pair,?_⟩,
      fun p => twice R p.pair,fun q => twice R q.pair,
      fun p q => equiv R p.pair q.pair⟩
    · change p.pair.lam * (x-a) = -p.pair.mu * u
      rw [neg_mul]
      exact eq_neg_of_add_eq_zero_left p.rel
    · change q.pair.lam * (x-a) + -q.pair.mu * u = 0
      have h : q.pair.lam * (x-a) = q.pair.mu * u := q.rel
      rw [h,neg_mul,add_neg_cancel]
  · rintro R a u x ⟨rfl,rfl⟩ p
    refine ⟨⟨p,?_⟩,rfl⟩
    change p.lam * (x-x) + p.mu * 0 = 0
    simp
