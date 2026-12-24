import OMAStatements.S_mo_332060
import Mathlib

open OMA.S_mo_332060
namespace Weil
noncomputable section

variable {A G B C : AbGrp}

local instance (D : AbGrp) : Zero D.Carrier := ⟨D.zero⟩
local instance (D : AbGrp) : Add D.Carrier := ⟨D.add⟩
local instance (D : AbGrp) : Neg D.Carrier := ⟨D.neg⟩
local instance grp (D : AbGrp) : AddCommGroup D.Carrier where
  zero := D.zero
  add := D.add
  neg := D.neg
  add_assoc := D.add_assoc
  add_comm := D.add_comm
  zero_add := D.zero_add
  add_zero x := (D.add_comm _ _).trans (D.zero_add x)
  neg_add_cancel x := (D.add_comm _ _).trans (D.add_neg x)
  nsmul := nsmulRec
  zsmul := zsmulRec

def hom (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.fn f.map_add

abbrev pack (T : Type) [AddCommGroup T] : AbGrp :=
  ⟨T, 0, (· + ·), Neg.neg, add_assoc, add_comm, zero_add, add_neg_cancel⟩

variable {e f k : AbExt A G}

lemma pi0 (e : AbExt A G) (g : G.Carrier) : hom e.p (hom e.i g) = 0 :=
  (e.exact _).2 ⟨g, rfl⟩

lemma diff (e : AbExt A G) {x y : e.E.Carrier} (h : hom e.p x = hom e.p y) :
    ∃ g, hom e.i g + y = x := by
  obtain ⟨g, hg⟩ := (e.exact (x - y)).1 (show hom e.p (x - y) = 0 by rw [map_sub, h, sub_self])
  exact ⟨g, by rw [show hom e.i g = x - y from hg, sub_add_cancel]⟩

lemma five (u : ExtHom e f) : IsInj u.hom ∧ IsSurj u.hom := by
  have hp : ∀ x, hom f.p (hom u.hom x) = hom e.p x := u.comm_p
  have hi : ∀ g, hom u.hom (hom e.i g) = hom f.i g := u.comm_i
  constructor
  · intro x y h
    change hom u.hom x = hom u.hom y at h
    obtain ⟨g, rfl⟩ := diff e (x := x) (y := y) (by rw [← hp, ← hp y, h])
    rw [map_add, hi, add_eq_right] at h
    have hz : g = 0 := f.i_inj _ _ (h.trans (map_zero (hom f.i)).symm)
    rw [hz, map_zero, zero_add]
  · intro y
    obtain ⟨x, hx⟩ := e.p_surj (hom f.p y)
    obtain ⟨g, hg⟩ := diff f (x := y) (y := hom u.hom x) ((hp x).trans hx).symm
    exact ⟨hom e.i g + x, by change hom u.hom _ = y; rw [map_add, hi, hg]⟩

abbrev cl (e : AbExt A G) : Ext1 A G := Quot.mk _ e

lemma same (u : ExtHom e f) : cl e = cl f := Quot.sound ⟨u⟩

lemma related (h : cl e = cl f) : Nonempty (ExtHom e f) := by
  let S : Setoid (AbExt A G) := {
    r := ExtEquiv A G
    iseqv := {
      refl := fun _ => ⟨⟨⟨id, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩⟩
      symm := by
        rintro a b ⟨u⟩
        let v := AddEquiv.ofBijective (hom u.hom)
          ⟨fun _ _ h => (five u).1 _ _ h, (five u).2⟩
        refine ⟨⟨⟨v.symm, map_add v.symm⟩, fun g => ?_, fun x => ?_⟩⟩
        · exact v.symm_apply_eq.mpr (u.comm_i g).symm
        · exact (u.comm_p (v.symm x)).symm.trans (congrArg b.p.fn (v.apply_symm_apply x))
      trans := by
        rintro a b c ⟨u⟩ ⟨v⟩
        exact ⟨⟨⟨v.hom.fn ∘ u.hom.fn, fun x y =>
          (congrArg v.hom.fn (u.hom.map_add x y)).trans (v.hom.map_add _ _)⟩,
          fun g => (congrArg v.hom.fn (u.comm_i g)).trans (v.comm_i g),
          fun x => (v.comm_p _).trans (u.comm_p x)⟩⟩
    }
  }
  exact @Quotient.exact _ S e f h

abbrev Factor (A G : AbGrp) := A.Carrier → A.Carrier → G.Carrier

def Has (e : AbExt A G) (c : Factor A G) : Prop :=
  ∃ s : A.Carrier → e.E.Carrier, (∀ a, hom e.p (s a) = a) ∧
    ∀ a b, s a + s b = hom e.i (c a b) + s (a + b)

lemma factors (e : AbExt A G) : ∃ c, Has e c := by
  choose s hs using e.p_surj
  change ∀ a, hom e.p (s a) = a at hs
  have aux (a b : A.Carrier) := diff e (x := s a + s b) (y := s (a+b))
    (by rw [map_add, hs, hs, hs])
  choose c hc using aux
  exact ⟨c, s, hs, fun a b => (hc a b).symm⟩

variable {c d : Factor A G}

lemma move (u : ExtHom e f) (h : Has e c) : Has f c := by
  obtain ⟨s, hs, he⟩ := h
  refine ⟨fun a => hom u.hom (s a), fun a => (u.comm_p _).trans (hs a), fun a b => ?_⟩
  rw [← map_add, he, map_add, show hom u.hom (hom e.i _) = hom f.i (c a b) from u.comm_i _]

lemma unique (h : Has e c) (h' : Has f c) : cl e = cl f := by
  obtain ⟨s, hs, he⟩ := h
  obtain ⟨t, ht, hf⟩ := h'
  choose r hr using fun x => diff e (x := x) (y := s (hom e.p x)) (hs _).symm
  let F (x : e.E.Carrier) := hom f.i (r x) + t (hom e.p x)
  have rule (g : G.Carrier) (a : A.Carrier) :
      F (hom e.i g + s a) = hom f.i g + t a := by
    have H := hr (hom e.i g + s a)
    unfold F
    rw [map_add, pi0, zero_add, hs] at H ⊢
    rw [show r (hom e.i g + s a) = g from e.i_inj _ _ (add_right_cancel H)]
  have sur (x : e.E.Carrier) : ∃ g a, hom e.i g + s a = x := ⟨_, _, hr x⟩
  let u := AddMonoidHom.mk' F (by
    intro x y
    obtain ⟨g, a, rfl⟩ := sur x
    obtain ⟨j, b, rfl⟩ := sur y
    rw [rule, rule, add_add_add_comm, he, ← add_assoc, ← map_add, ← map_add, rule,
      add_add_add_comm (hom f.i g), hf, ← add_assoc, ← map_add, ← map_add])
  apply same
  refine ⟨⟨F, map_add u⟩, fun g => ?_, fun x => ?_⟩
  · have H := rule g 0
    have H0 := rule 0 0
    rw [map_zero, zero_add, map_zero, zero_add] at H0
    change u (hom e.i g + s 0) = _ at H
    rw [map_add, show u (s 0) = t 0 from H0] at H
    exact add_right_cancel H
  · change hom f.p (hom f.i (r x) + t (hom e.p x)) = hom e.p x
    rw [map_add, pi0, zero_add, ht]

def fiber (e f : AbExt A G) : AddSubgroup (e.E.Carrier × f.E.Carrier) where
  carrier := {q | hom e.p q.1 = hom f.p q.2}
  zero_mem' := (map_zero (hom e.p)).trans (map_zero (hom f.p)).symm
  add_mem' := fun {x y} hx hy => (map_add (hom e.p) x.1 y.1).trans
    ((congrArg₂ (· + ·) hx hy).trans (map_add (hom f.p) x.2 y.2).symm)
  neg_mem' := fun {x} hx => (map_neg (hom e.p) x.1).trans
    ((congrArg Neg.neg hx).trans (map_neg (hom f.p) x.2).symm)

def pair (e f : AbExt A G) (g j : G.Carrier) : fiber e f :=
  ⟨(hom e.i g, hom f.i j), (pi0 e g).trans (pi0 f j).symm⟩

def anti (e f : AbExt A G) : G.Carrier →+ fiber e f :=
  AddMonoidHom.mk' (fun g => pair e f g (-g)) (fun g j =>
    Subtype.ext (Prod.ext (map_add (hom e.i) g j)
      (show hom f.i (-(g+j)) = hom f.i (-g) + hom f.i (-j) by rw [neg_add, map_add])))

abbrev N (e f : AbExt A G) := (anti e f).range

lemma carrier (e f : AbExt A G) : (fiber e f ⧸ N e f) = Quot (BaerRel e f) := by
  change Quot ((QuotientAddGroup.leftRel (N e f)).r) = _
  apply congrArg (@Quot (↥(fiber e f)))
  funext x y
  apply propext
  rw [QuotientAddGroup.leftRel_apply]
  change (∃ g, anti e f g = -x + y) ↔ _
  constructor
  · rintro ⟨g, hg⟩
    have H := (eq_neg_add_iff_add_eq.mp hg).symm
    refine ⟨g, congrArg (fun z : fiber e f => z.val.1) H, ?_⟩
    have h := congrArg (fun z : fiber e f => z.val.2) H
    change y.val.2 = x.val.2 + hom f.i (-g) at h
    rw [map_neg] at h
    exact h
  · rintro ⟨g, h, h'⟩
    refine ⟨g, eq_neg_add_iff_add_eq.mpr (Subtype.ext (Prod.ext h.symm ?_))⟩
    change x.val.2 + hom f.i (-g) = y.val.2
    rw [map_neg]
    exact h'.symm

lemma baer (e f : AbExt A G) :
    ∃ k : AbExt A G, k.E.Carrier = Quot (BaerRel e f) ∧
      ∀ c d, Has e c → Has f d → Has k (c + d) := by
  let q := QuotientAddGroup.mk' (N e f)
  let i : G.Carrier →+ (fiber e f ⧸ N e f) :=
    AddMonoidHom.mk' (fun g => q (pair e f g 0)) (fun g j => by
      rw [← map_add]
      exact congrArg q (Subtype.ext (Prod.ext (map_add (hom e.i) g j)
        (by change hom f.i 0 = hom f.i 0 + hom f.i 0; rw [map_zero, zero_add]))))
  have combine (g j : G.Carrier) : q (pair e f g j) = i (g+j) := by
    have H : q (anti e f j) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨j,rfl⟩
    rw [← add_zero (q _), ← H, ← map_add]
    refine congrArg q (show pair e f g j + anti e f j = pair e f (g+j) 0 from
      Subtype.ext (Prod.ext (map_add (hom e.i) g j).symm ?_))
    change hom f.i j + hom f.i (-j) = hom f.i 0
    rw [← map_add, add_neg_cancel]
  let p : (fiber e f) →+ A.Carrier :=
    AddMonoidHom.mk' (fun x => hom e.p x.val.1) (fun x y => map_add (hom e.p) _ _)
  let P := QuotientAddGroup.lift (N e f) p (by
    rintro _ ⟨g, rfl⟩
    exact pi0 e g)
  have inj : Function.Injective i := by
    apply (injective_iff_map_eq_zero i).2
    intro g hg
    obtain ⟨j, hj⟩ := (show pair e f g 0 ∈ N e f from
      (QuotientAddGroup.eq_zero_iff _).1 hg)
    have h₁ : j = g := e.i_inj _ _ (congrArg (fun z : fiber e f => z.val.1) hj)
    have h₂ : -j = 0 := f.i_inj _ _ (congrArg (fun z : fiber e f => z.val.2) hj)
    exact h₁.symm.trans (neg_eq_zero.mp h₂)
  obtain ⟨c, s, hs, he⟩ := factors e
  obtain ⟨d, t, ht, hf⟩ := factors f
  let k : AbExt A G := {
    E := pack (fiber e f ⧸ N e f)
    i := ⟨i, map_add i⟩
    p := ⟨P, map_add P⟩
    i_inj := fun _ _ h => inj h
    p_surj := fun a => ⟨q ⟨(s a, t a), (hs a).trans (ht a).symm⟩, hs a⟩
    exact := by
      intro x
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (N e f) x
      constructor
      · intro h
        have hy : hom e.p y.val.1 = hom f.p y.val.2 := y.property
        obtain ⟨g,hg⟩ := (e.exact y.val.1).1 h
        obtain ⟨j,hj⟩ := (f.exact y.val.2).1 (hy.symm.trans h)
        exact ⟨g+j, (combine g j).symm.trans (congrArg q (Subtype.ext (Prod.ext hg hj)))⟩
      · rintro ⟨g, hg⟩
        exact (congrArg P hg.symm).trans (pi0 e g)
  }
  refine ⟨k, carrier e f, ?_⟩
  rintro a b ⟨u, hu, ha⟩ ⟨v, hv, hb⟩
  let w (z : A.Carrier) : fiber e f := ⟨(u z,v z), (hu z).trans (hv z).symm⟩
  refine ⟨fun z => q (w z), hu, fun x y => ?_⟩
  change q (w x) + q (w y) = i (a x y + b x y) + q (w (x+y))
  rw [← combine, ← map_add, ← map_add]
  exact congrArg q (Subtype.ext (Prod.ext (ha x y) (hb x y)))

def sumE (e f : AbExt A G) := (baer e f).choose

lemma plus {e f : AbExt A G} (h : Has e c) (h' : Has f d) : Has (sumE e f) (c+d) :=
  (baer e f).choose_spec.2 c d h h'

def flipE (e : AbExt A G) : AbExt A G where
  E := e.E
  i := ⟨fun g => hom e.i (-g), fun g j => by
    change hom e.i (-(g+j)) = hom e.i (-g) + hom e.i (-j)
    rw [neg_add, map_add]⟩
  p := e.p
  i_inj := fun _ _ h => neg_injective (e.i_inj _ _ h)
  p_surj := e.p_surj
  exact := by
    intro x
    rw [e.exact]
    exact ⟨fun ⟨g,hg⟩ => ⟨-g, by change hom e.i (- -g) = x; rw [neg_neg]; exact hg⟩,
      fun ⟨g,hg⟩ => ⟨-g,hg⟩⟩

lemma minus (h : Has e c) : Has (flipE e) (-c) := by
  obtain ⟨s,hs,he⟩ := h
  refine ⟨s, hs, fun a b => ?_⟩
  change s a + s b = hom e.i (- -(c a b)) + s (a+b)
  rw [neg_neg, he]

lemma splitHas (A G : AbGrp) : Has (splitExt A G) 0 := by
  refine ⟨fun a => (G.zero,a), fun _ => rfl, fun a b => ?_⟩
  exact Prod.ext rfl (A.zero_add _).symm

def addE (x y : Ext1 A G) := cl (sumE (Quot.out x) (Quot.out y))
def negE (x : Ext1 A G) := cl (flipE (Quot.out x))

lemma add_mk (e f : AbExt A G) : addE (cl e) (cl f) = cl (sumE e f) := by
  obtain ⟨c,h⟩ := factors e
  obtain ⟨d,h'⟩ := factors f
  apply unique _ (plus h h')
  exact plus (move (related (Quot.out_eq (cl e)).symm).some h)
    (move (related (Quot.out_eq (cl f)).symm).some h')

lemma assoc (x y z : Ext1 A G) : addE (addE x y) z = addE x (addE y z) := by
  obtain ⟨e, rfl⟩ := Quot.exists_rep x
  obtain ⟨f, rfl⟩ := Quot.exists_rep y
  obtain ⟨k, rfl⟩ := Quot.exists_rep z
  obtain ⟨a, ha⟩ := factors e
  obtain ⟨b, hb⟩ := factors f
  obtain ⟨c, hc⟩ := factors k
  change addE (addE (cl e) (cl f)) (cl k) = addE (cl e) (addE (cl f) (cl k))
  simp only [add_mk]
  exact unique (plus (plus ha hb) hc) (by rw [add_assoc]; exact plus ha (plus hb hc))

lemma comm (x y : Ext1 A G) : addE x y = addE y x := by
  obtain ⟨a,ha⟩ := factors (Quot.out x)
  obtain ⟨b,hb⟩ := factors (Quot.out y)
  exact unique (plus ha hb) (by rw [add_comm]; exact plus hb ha)

lemma unitE (x : Ext1 A G) : addE (cl (splitExt A G)) x = x := by
  obtain ⟨e, rfl⟩ := Quot.exists_rep x
  obtain ⟨a,ha⟩ := factors e
  change addE _ (cl e) = cl e
  rw [add_mk]
  exact unique (plus (splitHas A G) ha) (by rw [zero_add]; exact ha)

lemma invE (x : Ext1 A G) : addE x (negE x) = cl (splitExt A G) := by
  obtain ⟨a,ha⟩ := factors (Quot.out x)
  unfold negE
  conv => lhs; arg 1; rw [← Quot.out_eq x]
  rw [add_mk]
  exact unique (plus ha (minus ha)) (by rw [add_neg_cancel]; exact splitHas A G)

lemma descend (e : AbExt A G) (u : e.E.Carrier →+ B.Carrier)
    (hu : ∀ g, u (hom e.i g) = 0) :
    ∃ v : AbHom A B, ∀ x, v.fn (e.p.fn x) = u x := by
  choose s hs using e.p_surj
  have H (a : A.Carrier) (x : e.E.Carrier) (h : hom e.p x = a) : u (s a) = u x := by
    obtain ⟨g,hg⟩ := diff e (x := s a) (y := x) ((hs a).trans h.symm)
    rw [← hg, map_add, hu, zero_add]
  exact ⟨⟨fun a => u (s a), fun a b => (H (a+b) (s a + s b)
    ((map_add (hom e.p) _ _).trans (congrArg₂ (· + ·) (hs a) (hs b)))).trans
      (map_add u _ _)⟩, fun x => H _ x rfl⟩

variable {r : InjResPrefix G} {a b : DerZ1 A r}

def fstH (a : DerZ1 A r) : AbHom (pullbackExt r a).E r.I0 :=
  ⟨fun x => x.val.1, fun _ _ => rfl⟩

lemma toPB (a : DerZ1 A r) (u : e.E.Carrier →+ r.I0.Carrier)
    (hi : ∀ g, u (hom e.i g) = hom r.eps g)
    (hp : ∀ x, hom r.d0 (u x) = hom a.val (hom e.p x)) :
    cl e = cl (pullbackExt r a) := by
  apply same
  exact ⟨⟨fun x => ⟨(u x, hom e.p x), hp x⟩, fun x y =>
    Subtype.ext (Prod.ext (map_add u _ _) (e.p.map_add _ _))⟩,
    fun g => Subtype.ext (Prod.ext (hi g) (pi0 e g)), fun _ => rfl⟩

lemma pb_eq (h : DerB1Rel A r a b) :
    cl (pullbackExt r a) = cl (pullbackExt r b) := by
  obtain ⟨v,hv⟩ := h
  let e := pullbackExt r a
  change ∀ x, hom a.val x - hom b.val x = hom r.d0 (hom v x) at hv
  refine toPB b (hom (fstH a) - (hom v).comp (hom e.p)) (fun g => ?_) (fun x => ?_)
  · rw [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, pi0, map_zero, sub_zero]
    rfl
  · have H : hom r.d0 (hom (fstH a) x) = hom a.val (hom e.p x) := x.property
    rw [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, map_sub, H, ← hv,
      sub_sub_cancel]

def psi (r : InjResPrefix G) : R1Hom A r → Ext1 A G :=
  Quot.lift (fun a => cl (pullbackExt r a)) (fun _ _ h => pb_eq h)

lemma psi_inj (r : InjResPrefix G) : Function.Injective (psi (A := A) r) := by
  intro x y
  induction x using Quot.inductionOn with
  | _ a =>
    induction y using Quot.inductionOn with
    | _ b =>
      intro h
      obtain ⟨u⟩ := related (e := pullbackExt r a) (f := pullbackExt r b) h
      let e := pullbackExt r a
      let v := hom (fstH a) - (hom (fstH b)).comp (hom u.hom)
      have hi (g) : v (hom e.i g) = 0 := by
        change r.eps.fn g - (fstH b).fn (u.hom.fn ((pullbackExt r a).i.fn g)) = 0
        rw [u.comm_i]
        exact sub_self _
      obtain ⟨w, hw⟩ := descend (B := r.I0) e v hi
      apply Quot.sound
      refine ⟨w, fun t => ?_⟩
      obtain ⟨z, rfl⟩ := e.p_surj t
      rw [hw]
      change hom a.val (e.p.fn z) - hom b.val (e.p.fn z) = hom r.d0
        (hom (fstH a) z - hom (fstH b) (hom u.hom z))
      rw [map_sub]
      exact congrArg₂ (· - ·) z.property.symm
        ((congrArg b.val.fn (u.comm_p z).symm).trans (u.hom.fn z).property.symm)

lemma psi_surj (r : InjResPrefix G) : Function.Surjective (psi (A := A) r) := by
  intro x
  obtain ⟨e, rfl⟩ := Quot.exists_rep x
  obtain ⟨u,hu⟩ := r.I0_inj _ _ e.i e.i_inj r.eps
  obtain ⟨v,hv⟩ := descend (B := r.I1) e ((hom r.d0).comp (hom u)) (fun g =>
    (r.exact0 _).2 ⟨g,(hu g).symm⟩)
  have hc (z) : r.d1.fn (v.fn z) = r.I2.zero := by
    obtain ⟨y,rfl⟩ := e.p_surj z
    exact (r.exact1 _).2 ⟨u.fn y,(hv y).symm⟩
  let a : DerZ1 A r := ⟨v,hc⟩
  exact ⟨Quot.mk _ a, (toPB a (hom u) hu (fun z => (hv z).symm)).symm⟩

lemma psi_zero (r : InjResPrefix G) :
    psi r (r1Zero A r) = cl (splitExt A G) := by
  let a : DerZ1 A r := ⟨AbHom.zero A r.I1, fun _ => map_zero (hom r.d1)⟩
  let u : (splitExt A G).E.Carrier →+ r.I0.Carrier :=
    AddMonoidHom.mk' (fun x => hom r.eps x.1) (fun x y => map_add (hom r.eps) x.1 y.1)
  exact (toPB (e := splitExt A G) a u (fun _ => rfl)
    (fun x => (r.exact0 _).2 ⟨x.1,rfl⟩)).symm

variable {R : RigiditySystem A G} (P : PicZeroObj R)

lemma oneP (x : P.Carrier) : P.mul P.rig x = x := by
  obtain ⟨u,hu,H⟩ := P.reg_unit_left
  have h := P.act_free _ _ ((H P.rig).symm.trans P.mul_rig)
  rw [P.proj_rig] at h
  rw [H, R.rigid1 u hu h, P.act_zero]

lemma symP (x y : P.Carrier) : P.mul x y = P.mul y x := by
  obtain ⟨u,hu,H⟩ := P.reg_comm
  have h := P.act_free _ _ (H P.rig P.rig).symm
  rw [P.proj_rig] at h
  rw [H x y, R.rigid2 u hu h, P.act_zero]

lemma assocP (x y z : P.Carrier) :
    P.mul (P.mul x y) z = P.mul x (P.mul y z) := by
  obtain ⟨u,hu,H⟩ := P.reg_assoc
  have h := H P.rig P.rig P.rig
  rw [P.proj_rig, P.mul_rig, P.mul_rig] at h
  rw [H, R.rigid3 u hu (P.act_free _ _ h.symm), P.act_zero]

lemma invP (x : P.Carrier) : ∃ y, P.mul x y = P.rig := by
  obtain ⟨y,hy⟩ := P.proj_surj (A.neg (P.proj x))
  obtain ⟨g,hg⟩ := P.act_trans (P.mul x y) P.rig
    (by rw [P.proj_mul, hy, A.add_neg, P.proj_rig])
  exact ⟨P.act g y,(P.mul_act_right _ _ _).trans hg⟩

lemma uniqP (m : P.Carrier → P.Carrier → P.Carrier)
    (h : ∃ u, R.IsReg2 u ∧ ∀ x y, m x y = P.act (u (P.proj x) (P.proj y)) (P.mul x y))
    (hm : m P.rig P.rig = P.rig) (x y) : m x y = P.mul x y := by
  obtain ⟨u,hu,H⟩ := h
  have h0 := H P.rig P.rig
  rw [hm, P.proj_rig, P.mul_rig] at h0
  rw [H, R.rigid2 u hu (P.act_free _ _ h0.symm), P.act_zero]

lemma isoP {P Q : PicZeroObj R} (u : PicZeroIso P Q) (x y) :
    u.fn (P.mul x y) = Q.mul (u.fn x) (u.fn y) := by
  obtain ⟨v,hv,H⟩ := u.reg_mul_diff
  have h := H P.rig P.rig
  rw [P.mul_rig, u.rig_eq, P.proj_rig, Q.mul_rig] at h
  rw [H, R.rigid2 v hv (Q.act_free _ _ h.symm), Q.act_zero]

def extP : AbExt A G where
  E := ⟨P.Carrier, P.rig, P.mul, fun x => (invP P x).choose,
    assocP P, symP P, oneP P, fun x => (invP P x).choose_spec⟩
  i := ⟨fun g => P.act g P.rig, fun g j => by
    change P.act (G.add g j) P.rig = P.mul (P.act g P.rig) (P.act j P.rig)
    rw [P.act_add, P.mul_act_left, oneP]⟩
  p := ⟨P.proj,P.proj_mul⟩
  i_inj := by
    intro g j h
    change P.act g P.rig = P.act j P.rig at h
    have H : P.act (g + -j) P.rig = P.rig := by
      rw [add_comm]
      change P.act (G.add (G.neg j) g) P.rig = _
      rw [P.act_add, h, ← P.act_add, G.add_comm, G.add_neg, P.act_zero]
    exact sub_eq_zero.mp (show g - j = 0 by rw [sub_eq_add_neg]; exact P.act_free _ _ H)
  p_surj := P.proj_surj
  exact := fun x => ⟨fun h => P.act_trans P.rig x (P.proj_rig.trans h.symm),
    fun ⟨g,hg⟩ => (congrArg P.proj hg.symm).trans ((P.proj_act _ _).trans P.proj_rig)⟩

def torsor (R : RigiditySystem A G) (e : AbExt A G) : PicZeroObj R where
  Carrier := e.E.Carrier
  proj := e.p.fn
  act g x := hom e.i g + x
  rig := 0
  proj_rig := map_zero (hom e.p)
  proj_act g x := (map_add (hom e.p) _ _).trans (by rw [pi0,zero_add]; rfl)
  act_zero x := by change hom e.i 0 + x = x; rw [map_zero, zero_add]
  act_add g j x := by
    change hom e.i (g+j) + x = _
    rw [map_add, add_assoc]
  proj_surj := e.p_surj
  act_free g x h := e.i_inj _ _ ((add_eq_right.mp h).trans (map_zero (hom e.i)).symm)
  act_trans x y h := diff e h.symm
  mul := (· + ·)
  proj_mul := e.p.map_add
  mul_rig := zero_add _
  mul_act_left _ _ _ := add_assoc _ _ _
  mul_act_right _ _ _ := add_left_comm _ _ _
  reg_unit_left := ⟨_,R.reg1_zero,fun x => by
    change 0 + x = hom e.i 0 + x
    rw [map_zero]⟩
  reg_unit_right := ⟨_,R.reg1_zero,fun x => by
    change x + 0 = hom e.i 0 + x
    rw [map_zero, zero_add, add_zero]⟩
  reg_comm := ⟨_,R.reg2_zero,fun x y => by
    change x + y = hom e.i 0 + (y+x)
    rw [map_zero, zero_add, add_comm]⟩
  reg_assoc := ⟨_,R.reg3_zero,fun x y z => by
    change x + y + z = hom e.i 0 + (x+(y+z))
    rw [map_zero, zero_add, add_assoc]⟩

def phi (R : RigiditySystem A G) : PicZero R → Ext1 A G :=
  Quot.lift (fun P => cl (extP P)) (by
    rintro P Q ⟨u⟩
    exact same ⟨⟨u.fn,isoP u⟩,fun g =>
      (u.act_eq _ _).trans (congrArg (Q.act g) u.rig_eq),u.proj_eq⟩)

lemma phi_inj (R : RigiditySystem A G) : Function.Injective (phi R) := by
  intro x y
  obtain ⟨P,rfl⟩ := Quot.exists_rep x
  obtain ⟨Q,rfl⟩ := Quot.exists_rep y
  intro h
  obtain ⟨u⟩ := related (e := extP P) (f := extP Q) h
  apply Quot.sound
  have H (x y) : u.hom.fn (P.mul x y) = Q.mul (u.hom.fn x) (u.hom.fn y) := u.hom.map_add x y
  have I (g) : u.hom.fn (P.act g P.rig) = Q.act g Q.rig := u.comm_i g
  refine ⟨⟨u.hom.fn, u.comm_p, fun g x => ?_, map_zero (hom u.hom),
    ⟨_, R.reg2_zero, fun x y => (H x y).trans (Q.act_zero _).symm⟩⟩⟩
  have L : P.mul (P.act g P.rig) x = P.act g x := by rw [P.mul_act_left, oneP]
  rw [← L, H, I]
  exact (Q.mul_act_left _ _ _).trans (congrArg (Q.act g) (oneP Q _))

lemma phi_surj (R : RigiditySystem A G) : Function.Surjective (phi R) := by
  intro x
  obtain ⟨e,rfl⟩ := Quot.exists_rep x
  refine ⟨Quot.mk _ (torsor R e), ?_⟩
  exact same (e := extP (torsor R e)) (f := e)
    ⟨⟨id, fun _ _ => rfl⟩, fun g => add_zero (hom e.i g), fun _ => rfl⟩

abbrev M := pack (ZMod 2)
abbrev Z := pack ℤ

def exampleE : AbExt M Z where
  E := Z
  i := ⟨fun x : ℤ => 2*x, fun x y => mul_add (2 : ℤ) x y⟩
  p := ⟨fun x : ℤ => (x : ZMod 2), fun (x y : ℤ) => Int.cast_add (R := ZMod 2) x y⟩
  i_inj := fun (x y : ℤ) h => mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h
  p_surj := fun a : ZMod 2 => ZMod.intCast_surjective a
  exact := by
    intro (x : ℤ)
    change (x : ZMod 2) = 0 ↔ ∃ g : ℤ, 2*g = x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact exists_congr (fun g => eq_comm)

lemma twice (x : ZMod 2) : x+x = 0 := by
  revert x
  decide

lemma nohom (u : AbHom M Z) (x : ZMod 2) : u.fn x = Z.zero := by
  let F : ZMod 2 → ℤ := u.fn
  have H : F (x + x) = F x + F x := u.map_add x x
  have J : F 0 = 0 := map_zero (hom u)
  have T : (x : ZMod 2) + x = 0 := twice x
  change F x = 0
  rw [T, J] at H
  omega

lemma nonsplit : ¬ ExtEquiv M Z exampleE (splitExt M Z) := by
  rintro ⟨u⟩
  let F (z : ℤ) : ℤ := (u.hom.fn z).1
  have H : F (1+1) = F 1 + F 1 := congrArg Prod.fst (u.hom.map_add (1 : ℤ) (1 : ℤ))
  have J : F (1+1) = 1 := congrArg Prod.fst (u.comm_i (1 : ℤ))
  omega

lemma selfFlip : cl exampleE = cl (flipE exampleE) := by
  apply same
  refine ⟨⟨fun z : ℤ => -z, fun (x y : ℤ) => neg_add x y⟩, fun (g : ℤ) => ?_, fun (x : ℤ) => ?_⟩
  · change -(2*(g : ℤ)) = 2 * (-g)
    rw [mul_neg]
  · change ((-(x : ℤ) : ℤ) : ZMod 2) = (x : ℤ)
    rw [Int.cast_neg]
    exact neg_eq_of_add_eq_zero_left (twice _)

def rigid : RigiditySystem M Z where
  IsReg1 f := ∀ x, f x = Z.zero
  IsReg2 f := ∀ x y, f x y = Z.zero
  IsReg3 f := ∀ x y z, f x y z = Z.zero
  reg1_zero _ := rfl
  reg2_zero _ _ := rfl
  reg3_zero _ _ _ := rfl
  rigid1 _ h _ := h
  rigid2 _ h _ := h
  rigid3 _ h _ := h

lemma doubleE : ExtEquiv M Z (sumE exampleE exampleE) (splitExt M Z) := by
  obtain ⟨c,h⟩ := factors exampleE
  have h' := move (related selfFlip.symm).some (minus h)
  exact related (unique (plus h h') (by rw [add_neg_cancel]; exact splitHas M Z))

end
end Weil

open Weil

theorem OMA.solution : type_of% @OMA.S_mo_332060.main := by
  constructor
  · intro A G
    refine ⟨fun _ _ u => five u, addE, negE, fun e f =>
      ⟨sumE e f, (baer e f).choose_spec.1, add_mk e f⟩,
      Weil.assoc, Weil.comm, unitE, invE, ?_, ?_⟩
    · intro r
      let F : R1Hom A r ≃ Ext1 A G :=
        Equiv.ofBijective (psi r) ⟨psi_inj r, psi_surj r⟩
      exact ⟨fun x y => F.symm (addE (F x) (F y)), F, fun _ => rfl, psi_zero r,
        fun _ _ => F.apply_symm_apply _, fun _ _ h => F.injective h, F.surjective⟩
    · intro R
      refine ⟨fun P => ⟨oneP P, fun x => (symP P x _).trans (oneP P x),
        symP P, assocP P, invP P, uniqP P⟩, fun _ _ u => isoP u, ?_⟩
      let F := Equiv.ofBijective (phi R) ⟨phi_inj R, phi_surj R⟩
      refine ⟨fun x y => F.symm (addE (F x) (F y)), F.symm (cl (splitExt A G)),
        fun x => F.symm (negE (F x)), F, ?_, ?_, ?_, ?_, F.apply_symm_apply _,
        fun _ _ => F.apply_symm_apply _, fun _ _ h => F.injective h, F.surjective⟩
      · intro x y z
        dsimp only
        rw [F.apply_symm_apply, F.apply_symm_apply, Weil.assoc]
      · intro x y
        dsimp only
        rw [Weil.comm]
      · intro x
        dsimp only
        rw [F.apply_symm_apply, unitE, F.symm_apply_apply]
      · intro x
        dsimp only
        rw [F.apply_symm_apply, invE]
  · exact ⟨M, Z, rigid, nohom, exampleE, torsor rigid exampleE, nonsplit,
      ⟨sumE exampleE exampleE, (baer exampleE exampleE).choose_spec.1, doubleE⟩,
      ⟨exampleE, rfl, ⟨⟨⟨id, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩⟩⟩⟩
