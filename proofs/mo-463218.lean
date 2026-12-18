import OMAStatements.S_mo_463218
import Mathlib

open OMA.S_mo_463218
noncomputable section
namespace Period

variable {G : GroupObj}
local instance cr (A : CommRingObj) : CommRing A.carrier :=
  letI : Add A.carrier := ⟨A.add⟩
  letI : Mul A.carrier := ⟨A.mul⟩
  letI : Neg A.carrier := ⟨A.neg⟩
  letI : Zero A.carrier := ⟨A.zero⟩
  letI : One A.carrier := ⟨A.one⟩
  CommRing.ofMinimalAxioms A.add_assoc A.zero_add A.add_left_neg A.mul_assoc
    A.mul_comm A.one_mul A.left_distrib

def hom {A B : CommRingObj} (f : RingHomObj A B) : A.carrier →+* B.carrier :=
  RingHom.mk' (MonoidHom.mk ⟨f.toFun, f.map_one⟩ f.map_mul) f.map_add

def ideal {A : GRingObj G} (I : GIdeal A) : Ideal A.carrier where
  carrier := {x | I.mem x}
  zero_mem' := I.zero_mem
  add_mem' := I.add_mem
  smul_mem' := I.mul_mem

lemma qe {A : GRingObj G} (I : GIdeal A) {X : Type} (v : X → A.carrier)
    (x y : X) :
    Quot.mk (fun a b => I.mem (v a - v b)) x = Quot.mk _ y ↔ I.mem (v x - v y) := by
  let s : Setoid X := Setoid.comap (fun a => Ideal.Quotient.mk (ideal I) (v a)) ⊥
  have he : (fun a b => I.mem (v a - v b)) = s.r := by
    funext a b
    exact propext (Ideal.Quotient.eq (I := ideal I)).symm
  change _ ↔ (fun a b => I.mem (v a - v b)) x y
  rw [he]
  exact ⟨fun h => Quotient.exact (s := s) h, Quot.sound⟩

abbrev Q {A : GRingObj G} (I : GIdeal A) := Quot (idealRel A I)
abbrev D {A : GRingObj G} (I J : GIdeal A) := Quot (subIdealRel A I J)

variable {A : GRingObj G}
lemma eqQ (I : GIdeal A) (x y : A.carrier) :
    Quot.mk (idealRel A I) x = Quot.mk _ y ↔ I.mem (x - y) :=
  qe I id x y

lemma eqD (I J : GIdeal A) (x y : Subtype I.mem) :
    Quot.mk (subIdealRel A I J) x = Quot.mk _ y ↔ J.mem (x.val - y.val) :=
  qe J Subtype.val x y

lemma splitQ (I J : GIdeal A) {S : Type} [AddCommGroup S] (f : A.carrier →+ S)
    (sur : Function.Surjective f) (ker : ∀ x, I.mem x ↔ f x = 0)
    (le : ∀ x, J.mem x → I.mem x) : ∃ e : Q J ≃ D I J × S,
      ∀ x : Subtype I.mem, e (Quot.mk _ x.val) = (Quot.mk _ x, 0) := by
  let v := Function.surjInv sur
  have hv : ∀ s, f (v s) = s := Function.surjInv_eq sur
  let u := fun s => v s - v 0
  have hu : ∀ s, f (u s) = s := by intro s; unfold u; rw [map_sub, hv, hv, sub_zero]
  let b : S → D I J → Q J := fun s => Quot.lift
    (fun x : Subtype I.mem => Quot.mk (idealRel A J) (x.val + u s))
    (by
      intro x y h
      apply (eqQ J _ _).mpr
      rw [add_sub_add_right_eq_sub]
      exact h)
  let w := fun p : D I J × S => b p.2 p.1
  suffices hh : Function.Bijective w by
    refine ⟨(Equiv.ofBijective w hh).symm, fun x => ?_⟩
    apply (Equiv.symm_apply_eq _).mpr
    change Quot.mk (idealRel A J) x.val = Quot.mk _ (x.val + (v 0 - v 0))
    rw [sub_self, add_zero]
  unfold w
  constructor
  · rintro ⟨x,s⟩ ⟨y,t⟩
    induction x using Quot.inductionOn with
    | _ x =>
      induction y using Quot.inductionOn with
      | _ y =>
        intro h
        have e := (eqQ J (x.val + u s) (y.val + u t)).mp h
        have w := (ker _).mp (le _ e)
        rw [map_sub, map_add, map_add, (ker _).mp x.property, (ker _).mp y.property,
          hu, hu, zero_add, zero_add, sub_eq_zero] at w
        subst t
        rw [add_sub_add_right_eq_sub] at e
        exact Prod.ext ((eqD I J x y).mpr e) rfl
  · intro q
    induction q using Quot.inductionOn with
    | _ x =>
      refine ⟨(Quot.mk _ ⟨x - u (f x), (ker _).mpr (by rw [map_sub, hu, sub_self])⟩, f x), ?_⟩
      change Quot.mk (idealRel A J) (x - u (f x) + u (f x)) = _
      rw [sub_add_cancel]

def tr (M : GModObj G) {X : Type} (e : X ≃ M.carrier) : GModObj G where
  carrier := X
  zero := e.symm M.zero
  add a b := e.symm (M.add (e a) (e b))
  neg a := e.symm (M.neg (e a))
  act g a := e.symm (M.act g (e a))
  add_assoc := by intros; simp only [Equiv.apply_symm_apply, M.add_assoc]
  add_comm := by intros; rw [M.add_comm]
  zero_add := by intros; simp [M.zero_add]
  add_left_neg := by intros; simp [M.add_left_neg]
  act_one := by intros; simp [M.act_one]
  act_mul := by intros; simp [M.act_mul]
  act_add := by intros; simp [M.act_add]

def out (M : GModObj G) {X : Type} (e : X ≃ M.carrier) : GModHom (tr M e) M :=
  ⟨e, by intros; exact e.apply_symm_apply _, by intros; exact e.apply_symm_apply _⟩

def into (M : GModObj G) {X : Type} (e : X ≃ M.carrier) : GModHom M (tr M e) :=
  ⟨e.symm, by intros; simp [tr], by intros; simp [tr]⟩

lemma iso {M N : GModObj G} (f : GModHom M N) (e : M.carrier ≃ N.carrier)
    (h : f.toFun = e) : IsGModIso f := by
  unfold IsGModIso IsInjG IsSurjG
  rw [h]
  exact ⟨fun _ _ h => e.injective h, e.surjective⟩

def triv (G : GroupObj) (X : Type) [AddCommGroup X] : GModObj G :=
  ⟨X, 0, (· + ·), Neg.neg, fun _ => id, add_assoc, add_comm, zero_add,
    neg_add_cancel, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

def pair (L N : GModObj G) : GModObj G where
  carrier := L.carrier × N.carrier
  zero := (L.zero, N.zero)
  add a b := (L.add a.1 b.1, N.add a.2 b.2)
  neg a := (L.neg a.1, N.neg a.2)
  act g a := (L.act g a.1, N.act g a.2)
  add_assoc := fun _ _ _ => Prod.ext (L.add_assoc ..) (N.add_assoc ..)
  add_comm := fun _ _ => Prod.ext (L.add_comm ..) (N.add_comm ..)
  zero_add := fun _ => Prod.ext (L.zero_add _) (N.zero_add _)
  add_left_neg := fun _ => Prod.ext (L.add_left_neg _) (N.add_left_neg _)
  act_one := fun _ => Prod.ext (L.act_one _) (N.act_one _)
  act_mul := fun _ _ _ => Prod.ext (L.act_mul ..) (N.act_mul ..)
  act_add := fun _ _ _ => Prod.ext (L.act_add ..) (N.act_add ..)

lemma seq (L N : GModObj G) {X : Type} (e : X ≃ L.carrier × N.carrier) :
    ∃ (i : GModHom L (tr (pair L N) e)) (p : GModHom (tr (pair L N) e) N),
      IsShortExactG i p ∧ ∀ x, p.toFun x = (e x).2 := by
  have az (g) : N.act g N.zero = N.zero := by
    have h := N.act_add g N.zero N.zero
    rw [N.zero_add] at h
    have t := congrArg (N.add (N.neg (N.act g N.zero))) h
    rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at t
    exact t.symm
  refine ⟨⟨fun x => e.symm (x, N.zero), ?_, ?_⟩,
    ⟨fun x => (e x).2, ?_, ?_⟩, ⟨?_, ⟨?_, ?_⟩, ?_⟩, fun _ => rfl⟩
  · intros; simp [tr, pair, N.zero_add]
  · intros; simp [tr, pair, az]
  · intros; simp [tr, pair]
  · intros; simp [tr, pair]
  · exact fun _ _ h => congrArg Prod.fst (e.symm.injective h)
  · intro x; exact congrArg Prod.snd (e.apply_symm_apply (x, N.zero))
  · intro y h
    exact ⟨(e y).1, e.injective ((e.apply_symm_apply _).trans (Prod.ext rfl h.symm))⟩
  · intro y
    exact ⟨e.symm (L.zero, y), congrArg Prod.snd (e.apply_symm_apply _)⟩

def qEquiv (I : GIdeal A) : Q I ≃ (A.carrier ⧸ ideal I) :=
  Equiv.ofBijective (Quot.lift (Ideal.Quotient.mk (ideal I))
    (fun _ _ h => Ideal.Quotient.eq.mpr h) : Q I → A.carrier ⧸ ideal I) (by
      constructor
      · intro x y
        induction x using Quot.inductionOn with
        | _ a =>
          induction y using Quot.inductionOn with
          | _ b => exact fun h => (eqQ I a b).mpr (Ideal.Quotient.eq.mp h)
      · intro y
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨Quot.mk _ x, rfl⟩)

lemma tower (I J : GIdeal A) (le : ∀ x, J.mem x → I.mem x)
    (L : GModObj G) (h : L.carrier = D I J) :
    ∃ (N M : GModObj G) (i : GModHom L M) (p : GModHom M N),
      N.carrier = Q I ∧ M.carrier = Q J ∧ IsShortExactG i p := by
  let N := tr (triv G (A.carrier ⧸ ideal I)) (qEquiv I)
  obtain ⟨s,_⟩ := splitQ I J (Ideal.Quotient.mk (ideal I)).toAddMonoidHom
    Ideal.Quotient.mk_surjective (fun x => (show x ∈ ideal I ↔ Ideal.Quotient.mk (ideal I) x = 0 from Ideal.Quotient.eq_zero_iff_mem.symm)) le
  let e := s.trans
    (Equiv.prodCongr (Equiv.cast h.symm) (qEquiv I).symm)
  obtain ⟨i,p,hp,_⟩ := seq L N e
  exact ⟨N, _, i, p, rfl, rfl, hp⟩

lemma rp (R : CommRingObj) (x : R.carrier) (n : ℕ) : ringPow R x n = x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ringPow, ih, pow_succ]; rfl

structure Reg (A : GRingObj G) where
  t : A.carrier
  cancel : ∀ x, t * x = 0 → x = 0
  stable : ∀ g, t ∣ A.act g t

namespace Reg
variable (r : Reg A)

def I (m : ℕ) : GIdeal A where
  mem x := r.t ^ m ∣ x
  zero_mem := dvd_zero _
  add_mem := fun h k => dvd_add h k
  neg_mem := fun h => dvd_neg.mpr h
  mul_mem := fun _ {_} h => dvd_mul_of_dvd_right h _
  act_mem := by
    rintro g _ ⟨x,rfl⟩
    let f := hom (A := A.toCommRingObj) (B := A.toCommRingObj)
      ⟨A.act g, A.act_one_elem g, A.act_add g, A.act_mul_elem g⟩
    change r.t ^ m ∣ f (r.t ^ m * x)
    rw [map_mul, map_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (r.stable g) m) _

lemma spec (m) (x) : (r.I m).mem x ↔ principalPowMem A r.t m x := by
  unfold principalPowMem
  rw [rp]
  rfl

lemma le (m) (x) (h : (r.I (m+1)).mem x) : (r.I m).mem x :=
  dvd_trans (pow_dvd_pow _ (Nat.le_succ m)) h

lemma cut (m) (x : A.carrier) : r.t ^ (m+1) ∣ r.t ^ m * x ↔ r.t ∣ x := by
  have inj : Function.Injective (fun y => r.t ^ m * y) := by
    induction m with
    | zero => simp [Function.Injective]
    | succ n ih =>
      intro a b h
      simp only [pow_succ, mul_assoc] at h
      exact sub_eq_zero.mp (r.cancel _ (by rw [mul_sub, ih h, sub_self]))
  rw [pow_succ]
  constructor
  · rintro ⟨y,h⟩
    rw [mul_assoc] at h
    exact ⟨y, inj h⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y, (mul_assoc ..).symm⟩

def elem (m) (x : A.carrier) : Subtype (r.I m).mem := ⟨r.t ^ m * x, x, rfl⟩

def grade (m) : Q (r.I 1) ≃ D (r.I m) (r.I (m+1)) := by
  let f := fun x => Quot.mk (subIdealRel A (r.I m) (r.I (m+1))) (r.elem m x)
  have he (x y) : f x = f y ↔ (r.I 1).mem (x - y) := by
    rw [show f x = f y ↔ _ from eqD _ _ (r.elem m x) (r.elem m y)]
    change r.t ^ (m+1) ∣ r.t ^ m * x - r.t ^ m * y ↔ r.t ^ 1 ∣ x - y
    rw [← mul_sub, r.cut, pow_one]
  refine Equiv.ofBijective (Quot.lift f (fun x y h => (he x y).mpr h) : Q (r.I 1) → _) ⟨?_, ?_⟩
  · intro a b
    induction a using Quot.inductionOn with
    | _ x =>
      induction b using Quot.inductionOn with
      | _ y => exact fun h => (eqQ _ x y).mpr ((he x y).mp h)
  · intro a
    induction a using Quot.inductionOn with
    | _ x =>
      obtain ⟨x, y, rfl⟩ := x
      exact ⟨Quot.mk _ y, rfl⟩
end Reg

def residue (I : GIdeal A) {S : Type} [AddCommGroup S] (f : A.carrier →+ S)
    (sur : Function.Surjective f) (ker : ∀ x, I.mem x ↔ f x = 0) : Q I ≃ S := by
  have he (x y) : f x = f y ↔ I.mem (x - y) := by rw [ker, map_sub, sub_eq_zero]
  refine Equiv.ofBijective (Quot.lift f (fun x y h => (he x y).mpr h) : Q I → S) ⟨?_, ?_⟩
  · intro a b
    induction a using Quot.inductionOn with
    | _ x =>
      induction b using Quot.inductionOn with
      | _ y => exact fun h => (eqQ _ x y).mpr ((he x y).mp h)
  · intro a
    obtain ⟨x,rfl⟩ := sur a
    exact ⟨Quot.mk _ x, rfl⟩

variable (P : FontainePeriodPair G)
abbrev inc := hom P.ι.toRingHomObj
abbrev theta := hom P.θ.toRingHomObj
abbrev comp := (theta P).comp (inc P)

def dr : Reg P.B_dR where
  t := inc P P.t
  cancel := P.t_nzd_dR
  stable := by
    intro g
    change P.ι.toFun P.t ∣ P.B_dR.act g (P.ι.toFun P.t)
    rw [← P.ι.map_act, P.act_t, P.ι.map_mul]
    exact dvd_mul_left _ _

def cris : Reg P.B_cris where
  t := P.t
  cancel := by
    intro x h
    apply P.ι_inj
    change inc P x = inc P 0
    rw [map_zero]
    apply P.t_nzd_dR
    change inc P P.t * inc P x = 0
    rw [← map_mul, h, map_zero]
  stable := by intro g; rw [P.act_t]; exact dvd_mul_left _ _

def F (m : ℕ) : GIdeal P.B_cris where
  mem x := (dr P).t ^ m ∣ inc P x
  zero_mem := by change _ ∣ inc P 0; rw [map_zero]; exact dvd_zero _
  add_mem := by
    intro x y h k
    change _ ∣ inc P (x + y)
    rw [map_add]
    exact dvd_add h k
  neg_mem := by
    intro x h
    change _ ∣ inc P (-x)
    rw [map_neg]
    exact dvd_neg.mpr h
  mul_mem := by
    intro r x h
    change _ ∣ inc P (r * x)
    rw [map_mul]
    exact dvd_mul_of_dvd_right h _
  act_mem := by
    intro g x h
    change ((dr P).I m).mem (P.ι.toFun (P.B_cris.act g x))
    rw [P.ι.map_act]
    exact ((dr P).I m).act_mem g h

lemma fs (m x) : (F P m).mem x ↔ filMem P m x := (dr P).spec m _

lemma kd (x) : ((dr P).I 1).mem x ↔ theta P x = 0 := by
  change (inc P P.t) ^ 1 ∣ x ↔ _
  rw [pow_one]
  exact (P.ker_θ x).symm

lemma kc (x) : (F P 1).mem x ↔ comp P x = 0 := kd P _

lemma incl (x) (h : ((cris P).I 1).mem x) : (F P 1).mem x := by
  change (inc P P.t) ^ 1 ∣ inc P x
  rw [← map_pow]
  exact map_dvd (inc P) h

def de (m) : D ((dr P).I m) ((dr P).I (m+1)) ≃ P.C.carrier :=
  ((dr P).grade m).symm.trans (residue _ (theta P).toAddMonoidHom (by
    intro c
    obtain ⟨x,h⟩ := P.θ_surj_cris c
    exact ⟨inc P x,h⟩) (kd P))

def fe (m) : D (F P m) (F P (m+1)) ≃ P.C.carrier := by
  let f := fun x : Subtype (F P m).mem =>
    Quot.mk (subIdealRel P.B_dR ((dr P).I m) ((dr P).I (m+1))) ⟨inc P x.val,x.property⟩
  have he (x y : Subtype (F P m).mem) :
      f x = f y ↔ (F P (m+1)).mem (x.val - y.val) := by
    unfold f
    rw [eqD]
    change _ ↔ (dr P).t ^ (m+1) ∣ inc P (x.val - y.val)
    rw [map_sub]
    rfl
  refine Equiv.trans (Equiv.ofBijective (Quot.lift f (fun x y h => (he x y).mpr h) :
    D (F P m) (F P (m+1)) → _) ⟨?_, ?_⟩) (de P m)
  · intro a b
    induction a using Quot.inductionOn with
    | _ x =>
      induction b using Quot.inductionOn with
      | _ y => exact fun h => (eqD _ _ x y).mpr ((he x y).mp h)
  · intro a
    induction a using Quot.inductionOn with
    | _ z =>
      obtain ⟨_,y,rfl⟩ := z
      obtain ⟨x,hx⟩ := P.θ_surj_cris (theta P y)
      have h : inc P (P.t ^ m * x) = (dr P).t ^ m * inc P x := by
        rw [map_mul, map_pow]; rfl
      let w : Subtype (F P m).mem := ⟨P.t ^ m * x, inc P x, h⟩
      refine ⟨Quot.mk _ w, (eqD _ _ ⟨inc P w.val,w.property⟩ _).mpr ?_⟩
      change (dr P).t ^ (m+1) ∣ inc P (P.t ^ m * x) - (dr P).t ^ m * y
      rw [h, ← mul_sub, Reg.cut]
      have k := (kd P (inc P x - y)).mpr (by rw [map_sub, sub_eq_zero]; exact hx)
      change (dr P).t ^ 1 ∣ _ at k
      rwa [pow_one] at k

lemma submod (I J : GIdeal A) :
    ∃ L : GModObj G, ∃ e : D I J ≃ L.carrier,
      e (Quot.mk _ ⟨A.zero,I.zero_mem⟩) = L.zero := by
  let f := (Ideal.Quotient.mk (ideal J)).toAddMonoidHom.comp (ideal I).toAddSubgroup.subtype
  let g : D I J → f.range := Quot.lift (fun x : Subtype I.mem => f.rangeRestrict x)
    (fun x y h => Subtype.ext ((Ideal.Quotient.eq (I := ideal J)).mpr h))
  have hg : Function.Bijective g := by
    constructor
    · intro a b
      induction a using Quot.inductionOn with
      | _ x =>
        induction b using Quot.inductionOn with
        | _ y =>
          intro h
          apply (eqD I J x y).mpr
          exact (Ideal.Quotient.eq (I := ideal J)).mp (congrArg Subtype.val h)
    · rintro ⟨_,x,rfl⟩
      exact ⟨Quot.mk _ x,rfl⟩
  refine ⟨triv G f.range, Equiv.ofBijective g hg, ?_⟩
  exact Subtype.ext (map_zero f)

lemma obstruction (φ : RingHomObj P.B_cris.toCommRingObj P.B_cris.toCommRingObj)
    (p ξ : P.B_cris.carrier) (hp : φ.toFun P.t = P.B_cris.mul p P.t)
    (hx : filMem P 1 ξ) (hn : P.θ.toFun (P.ι.toFun (φ.toFun ξ)) ≠ P.C.zero)
    (n : ℕ) : (F P 1).mem (ξ ^ (n+1)) ∧ ¬ ((cris P).I 1).mem (ξ ^ (n+1)) := by
  constructor
  · rw [pow_succ]
    exact (F P 1).mul_mem _ ((fs P _ _).mpr hx)
  · intro h
    change P.t ^ 1 ∣ ξ ^ (n+1) at h
    rw [pow_one] at h
    let f := (comp P).comp (hom φ)
    have ht : comp P P.t = 0 := (kc P _).mp (incl P _ (by
      change P.t ^ 1 ∣ P.t
      rw [pow_one]))
    have hf : f P.t = 0 := by
      change comp P (φ.toFun P.t) = 0
      rw [hp]
      change comp P (p * P.t) = 0
      rw [map_mul, ht, mul_zero]
    have hn' : ∀ k : ℕ, f (ξ ^ (k+1)) ≠ 0 := by
      intro k
      induction k with
      | zero => rw [pow_one]; exact hn
      | succ k ih =>
        rw [pow_succ, map_mul]
        exact fun e => (P.C_domain _ _ e).elim ih hn
    obtain ⟨y,hy⟩ := h
    apply hn' n
    rw [hy, map_mul, hf, zero_mul]

open Polynomial

def obj (R : Type) [CommRing R] : GRingObj z2Group where
  carrier := R
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  act _ := id
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_add _ _ _ := rfl
  act_one_elem _ := rfl
  act_mul_elem _ _ _ := rfl

def arrow {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    GRingHom (obj R) (obj S) :=
  ⟨⟨f, map_one f, map_add f, map_mul f⟩, fun _ _ => rfl⟩

variable (k : Type) [CommRing k] [IsDomain k]
abbrev Fr := FractionRing k[X]
abbrev j := algebraMap k[X] (Fr k)
abbrev U := k[X] × k[X] × k[X]
abbrev V := k[X] × Fr k × Fr k
def emb : U k →+* V k where
  toFun x := (x.1, j k x.2.1, j k x.2.2)
  map_one' := by simp
  map_zero' := by simp
  map_add' := by intros; simp
  map_mul' := by intros; simp

def tt : U k := (X,X,X)
def ct : V k →+* k := constantCoeff.comp (RingHom.fst _ _)
lemma jx : j k X ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective k[X] (Fr k))).mpr X_ne_zero

lemma dom (a b : k) : a * b = 0 → a = 0 ∨ b = 0 := mul_eq_zero.mp

def model : FontainePeriodPair z2Group where
  B_dR := obj (V k)
  B_cris := obj (U k)
  C := obj k
  C_domain := dom k
  ι := arrow (emb k)
  ι_inj := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    change (a,j k b,j k c) = (d,j k e,j k f) at h
    change (a,b,c) = (d,e,f)
    simpa [Prod.mk.injEq, (IsFractionRing.injective k[X] (Fr k)).eq_iff] using h
  θ := arrow (ct k)
  θ_surj_cris := fun a => ⟨(C a,0,0), by change (C (a : k)).coeff 0 = a; simp⟩
  t := tt k
  t_nzd_dR := by
    rintro ⟨a,b,c⟩ h
    change (X * a,j k X * b,j k X * c) = (0,0,0) at h
    change (a,b,c) = (0,0,0)
    simpa [jx, X_ne_zero] using h
  ker_θ := by
    rintro ⟨a,b,c⟩
    change a.coeff 0 = 0 ↔ ∃ y : V k, (a,b,c) = (X * y.1,j k X * y.2.1,j k X * y.2.2)
    rw [← X_dvd_iff]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨(z,b / j k X,c / j k X), by simp [mul_div_cancel₀ _ (jx k)]⟩
    · rintro ⟨y,h⟩
      exact ⟨y.1, congrArg Prod.fst h⟩
  chi _ := 1
  chi_one := rfl
  chi_mul _ _ := (one_mul (1 : U k)).symm
  chi_inv _ _ := rfl
  act_t _ := (one_mul (tt k)).symm

def ev : (model k).B_cris.carrier →+ (k × k × k) where
  toFun x := (constantCoeff (R := k) (Prod.fst (x : U k)), constantCoeff (x : U k).2.1, constantCoeff (x : U k).2.2)
  map_zero' := by change (constantCoeff (0 : k[X]),constantCoeff (0 : k[X]),constantCoeff (0 : k[X])) = _; simp
  map_add' := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩
    change (constantCoeff (a+d),constantCoeff (b+e),constantCoeff (c+f)) =
      (constantCoeff a + constantCoeff d,constantCoeff b + constantCoeff e,constantCoeff c + constantCoeff f)
    simp

lemma domain (K : BaseField2) : IsDomain K.carrier := by
  let _ : Nontrivial K.carrier := ⟨K.zero,K.one,K.zero_ne_one⟩
  let _ : NoZeroDivisors K.carrier := ⟨by
    intro x y h
    by_cases hx : x = 0
    · exact Or.inl hx
    right
    have e : x * K.inv x = 1 := K.mul_inv x hx
    calc
      y = (x * K.inv x) * y := by rw [e, one_mul]
      _ = 0 := by rw [mul_comm x, mul_assoc, h, mul_zero]⟩
  exact NoZeroDivisors.to_isDomain _

lemma evker (x) : ((cris (model k)).I 1).mem x ↔ ev k x = 0 := by
  change (cris (model k)).t ^ 1 ∣ x ↔ _
  rw [pow_one]
  obtain ⟨a,b,c⟩ := x
  change (∃ y : U k, (a,b,c) = (X * y.1,X * y.2.1,X * y.2.2)) ↔
    (a.coeff 0,b.coeff 0,c.coeff 0) = (0,0,0)
  simp only [Prod.mk.injEq, ← X_dvd_iff]
  constructor
  · rintro ⟨⟨d,e,f⟩,h,i,l⟩
    exact ⟨⟨d,h⟩,⟨e,i⟩,⟨f,l⟩⟩
  · rintro ⟨⟨d,rfl⟩,⟨e,rfl⟩,⟨f,rfl⟩⟩
    exact ⟨(d,e,f),rfl,rfl,rfl⟩

def three (m) : D ((cris (model k)).I m) ((cris (model k)).I (m+1)) ≃ k × k × k :=
  ((cris (model k)).grade m).symm.trans (residue _ (ev k) (by
    rintro ⟨a,b,c⟩
    refine ⟨(C a,C b,C c), ?_⟩
    change ((C a).coeff 0,(C b).coeff 0,(C c).coeff 0) = (a,b,c)
    simp) (evker k))

def xi : (model k).B_cris.carrier := (0,1,0)

lemma xf : filMem (model k) 1 (xi k) := by
  apply (fs _ _ _).mp
  rw [kc]
  change (0 : k[X]).coeff 0 = 0
  simp

lemma xn (m) : ¬ principalPowMem (model k).B_cris (model k).t (m+1)
    ((model k).B_cris.mul (ringPow (model k).B_cris.toCommRingObj (model k).t m) (xi k)) := by
  let r := cris (model k)
  rw [rp]
  apply mt (r.spec _ _).mpr
  change ¬ r.t ^ (m+1) ∣ r.t ^ m * xi k
  rw [r.cut]
  intro h
  have he := (evker k (xi k)).mp (by change r.t ^ 1 ∣ xi k; rwa [pow_one])
  change ((0 : k[X]).coeff 0,(1 : k[X]).coeff 0,(0 : k[X]).coeff 0) = (0,0,0) at he
  simp at he

end Period
open Period
local instance (A : CommRingObj) : CommRing A.carrier := cr A

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_463218.main := by
  constructor
  · intro G P m
    let r := cris P
    let T := twistCMod P m
    let B := tr T (de P m)
    let H := tr T (fe P m)
    obtain ⟨L,l,hl⟩ := submod (F P 1) (r.I 1)
    let K := tr L l
    obtain ⟨s,hs⟩ := splitQ (F P 1) (r.I 1) (comp P).toAddMonoidHom
      P.θ_surj_cris (kc P) (incl P)
    let e := (r.grade m).symm.trans s
    let M := tr (pair K T) e
    obtain ⟨i,p,hp,hp'⟩ := seq K T e
    obtain ⟨N₁,M₁,i₁,p₁,h₁,h₂,h₃⟩ := tower _ _ ((dr P).le m) B rfl
    obtain ⟨N₂,M₂,i₂,p₂,h₄,h₅,h₆⟩ := tower _ _ (r.le m) M rfl
    let q := Quot.mk (subIdealRel P.B_cris (r.I m) (r.I (m+1)))
    have eq (x : Subtype (F P 1).mem) :
        e (q (r.elem m x.val)) = (Quot.mk (subIdealRel P.B_cris (F P 1) (r.I 1)) x, P.C.zero) := by
      change s ((r.grade m).symm (r.grade m (Quot.mk _ x.val))) = _
      rw [Equiv.symm_apply_apply, hs x]
      rfl
    have hz : q (r.elem m 0) = M.zero := by
      apply e.injective
      rw [show e (q (r.elem m 0)) = _ from eq ⟨0,(F P 1).zero_mem⟩]
      change _ = e (e.symm (l.symm L.zero, P.C.zero))
      rw [Equiv.apply_symm_apply, ← hl, Equiv.symm_apply_apply]
      rfl
    have test (x : Subtype (r.I m).mem) : q x = M.zero ↔ (r.I (m+1)).mem x.val := by
      rw [← hz]
      unfold q
      rw [eqD]
      change _ ^ _ ∣ x.val - r.t ^ m * 0 ↔ _
      rw [mul_zero, sub_zero]
      rfl
    refine ⟨_, _, _, _, _, _, _, _, N₁, M₁, B, N₂, M₂, M,
      tr M (r.grade m), K, H, i₁, p₁, i₂, p₂, into T (de P m), out M (r.grade m),
      i, p, out T (fe P m), q, (dr P).spec m, (dr P).spec (m+1), r.spec m,
      r.spec (m+1), r.spec 1, fs P 1, fs P m, fs P (m+1),
      h₁, h₂, rfl, h₄, h₅, rfl, rfl, rfl, rfl, test, h₃, h₆,
      iso _ (de P m).symm rfl, iso _ (r.grade m) rfl, hp, ?_, iso _ (fe P m) rfl⟩
    intro φ a ξ ha hx hn n
    dsimp only
    rw [rp, rp]
    obtain ⟨h,k⟩ := obstruction P φ a ξ ha hx hn n
    let x := ξ ^ (n+1)
    refine ⟨(r.elem m x).property, ?_, ?_⟩
    · change p.toFun (q (r.elem m x)) = _
      exact (hp' _).trans (congrArg Prod.snd (eq ⟨x,h⟩))
    · change q (r.elem m x) ≠ M.zero
      apply mt (test _).mp
      change ¬ r.t ^ (m+1) ∣ r.t ^ m * x
      rw [r.cut]
      change ¬ r.t ^ 1 ∣ x at k
      rwa [pow_one] at k
  · intro K
    let _ := domain K
    let P := model K.carrier
    let r := cris P
    refine ⟨P, xi K.carrier, rfl, xf K.carrier, xn K.carrier, ?_⟩
    intro m
    let a := three K.carrier m
    let b := fe P m
    refine ⟨r.I m, r.I (m+1), F P m, F P (m+1),
      tr (z2Ext3 K m) a, tr (z2Twist1 K m) b,
      out (z2Ext3 K m) a, out (z2Twist1 K m) b, r.spec m, r.spec (m+1), fs P m, fs P (m+1),
      rfl, rfl, iso (out (z2Ext3 K m) a) a rfl, iso (out (z2Twist1 K m) b) b rfl⟩
