import OMAStatements.S_mo_509294
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_509294

instance x9_iadd (G : AbGroup) : Add G.A := ⟨G.add⟩
instance x9_izero (G : AbGroup) : Zero G.A := ⟨G.zero⟩
instance x9_ineg (G : AbGroup) : Neg G.A := ⟨G.neg⟩

instance x9_inst (G : AbGroup) : AddCommGroup G.A where
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := G.add_zero
  add_comm := G.add_comm
  neg_add_cancel := fun x => (G.add_comm _ _).trans (G.add_neg x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem x9_add (G : AbGroup) (x y : G.A) : G.add x y = x + y := rfl
theorem x9_zero (G : AbGroup) : G.zero = (0 : G.A) := rfl
theorem x9_neg (G : AbGroup) (x : G.A) : G.neg x = -x := rfl

def x9_hom {G H : AbGroup} (f : AbHom G H) : G.A →+ H.A where
  toFun := f.fn
  map_zero' := f.map_zero
  map_add' := f.map_add

theorem x9_fadd {G H : AbGroup} (f : AbHom G H) (x y : G.A) :
    f.fn (x + y) = f.fn x + f.fn y := f.map_add x y
theorem x9_fzero {G H : AbGroup} (f : AbHom G H) : f.fn 0 = 0 := f.map_zero
theorem x9_fneg {G H : AbGroup} (f : AbHom G H) (x : G.A) : f.fn (-x) = -f.fn x := f.map_neg x
theorem x9_fsub {G H : AbGroup} (f : AbHom G H) (x y : G.A) :
    f.fn (x - y) = f.fn x - f.fn y := map_sub (x9_hom f) x y

theorem x9_quot_eq {α : Type} {r : α → α → Prop} (h : Equivalence r) {a b : α} :
    Quot.mk r a = Quot.mk r b ↔ r a b :=
  ⟨fun e => h.eqvGen_iff.1 (Quot.eqvGen_exact e), Quot.sound⟩

section gen
variable {K : DoubleComplex3}

theorem x9_a2 (q : Nat) (x : (K.obj_m2 q).A) :
    (K.dh_m2 (q + 1)).fn ((K.dv_m2 q).fn x) = -(K.dv_m1 q).fn ((K.dh_m2 q).fn x) := by
  have h : (K.dh_m2 (q + 1)).fn ((K.dv_m2 q).fn x) + (K.dv_m1 q).fn ((K.dh_m2 q).fn x) = 0 :=
    K.anticomm_m2 q x
  exact eq_neg_of_add_eq_zero_left h

theorem x9_a1 (q : Nat) (x : (K.obj_m1 q).A) :
    (K.dv_0 q).fn ((K.dh_m1 q).fn x) = -(K.dh_m1 (q + 1)).fn ((K.dv_m1 q).fn x) := by
  have h : (K.dh_m1 (q + 1)).fn ((K.dv_m1 q).fn x) + (K.dv_0 q).fn ((K.dh_m1 q).fn x) = 0 :=
    K.anticomm_m1 q x
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

theorem x9_hh (q : Nat) (x : (K.obj_m2 q).A) :
    (K.dh_m1 q).fn ((K.dh_m2 q).fn x) = 0 := K.dh_sq q x

theorem x9_im0 (q : Nat) : InImDv0 K q 0 := by
  cases q with
  | zero => rfl
  | succ q => exact ⟨0, x9_fzero _⟩

theorem x9_imadd (q : Nat) {a b : (K.obj_0 q).A} (ha : InImDv0 K q a) (hb : InImDv0 K q b) :
    InImDv0 K q (a + b) := by
  cases q with
  | zero =>
    have ha' : a = 0 := ha
    have hb' : b = 0 := hb
    show a + b = 0
    rw [ha', hb', add_zero]
  | succ q =>
    obtain ⟨z, hz⟩ := ha
    obtain ⟨z', hz'⟩ := hb
    exact ⟨z + z', by rw [x9_fadd, hz, hz']⟩

theorem x9_imneg (q : Nat) {a : (K.obj_0 q).A} (ha : InImDv0 K q a) :
    InImDv0 K q (-a) := by
  cases q with
  | zero =>
    have ha' : a = 0 := ha
    show -a = 0
    rw [ha', neg_zero]
  | succ q =>
    obtain ⟨z, hz⟩ := ha
    exact ⟨-z, by rw [x9_fneg, hz]⟩

theorem x9_dm1_eq (y : TotM1 K) (t : TotElem K 0) : totDiffM1 K y = t ↔
    ((K.dv_m2 1).fn y.x_m2 = t.x_m2 ∧
      (K.dh_m2 1).fn y.x_m2 + (K.dv_m1 0).fn y.x_m1 = t.x_m1 ∧
      (K.dh_m1 0).fn y.x_m1 = t.x_0) := by
  obtain ⟨t2, t1, t0⟩ := t
  simp only [totDiffM1, TotElem.mk.injEq]
  exact Iff.rfl

theorem x9_coc (u : Z0Tot K) : (K.dv_m2 2).fn u.1.x_m2 = 0 ∧
    (K.dh_m2 2).fn u.1.x_m2 + (K.dv_m1 1).fn u.1.x_m1 = 0 ∧
    (K.dh_m1 1).fn u.1.x_m1 + (K.dv_0 0).fn u.1.x_0 = 0 :=
  ⟨congrArg TotElem.x_m2 u.2, congrArg TotElem.x_m1 u.2, congrArg TotElem.x_0 u.2⟩

def x9_mkc (a : (K.obj_m2 2).A) (b : (K.obj_m1 1).A) (c : (K.obj_0 0).A)
    (h2 : (K.dv_m2 2).fn a = 0) (h1 : (K.dh_m2 2).fn a + (K.dv_m1 1).fn b = 0)
    (h0 : (K.dh_m1 1).fn b + (K.dv_0 0).fn c = 0) : Z0Tot K :=
  ⟨⟨a, b, c⟩, by
    simp only [totDiff, totZero, TotElem.mk.injEq]
    exact ⟨h2, h1, h0⟩⟩

theorem x9_h0rel_iff (u v : Z0Tot K) : h0Rel K u v ↔ ∃ y : TotM1 K,
    (K.dv_m2 1).fn y.x_m2 = u.1.x_m2 - v.1.x_m2 ∧
    (K.dh_m2 1).fn y.x_m2 + (K.dv_m1 0).fn y.x_m1 = u.1.x_m1 - v.1.x_m1 ∧
    (K.dh_m1 0).fn y.x_m1 = u.1.x_0 - v.1.x_0 := by
  unfold h0Rel
  simp only [x9_dm1_eq, totAdd, totNeg, x9_add, x9_neg, sub_eq_add_neg]

theorem x9_eqv_h0 : Equivalence (h0Rel K) where
  refl u := (x9_h0rel_iff u u).2 ⟨⟨0, 0⟩, by simp [x9_fzero]⟩
  symm := by
    intro u v h
    obtain ⟨y, h2, h1, h0⟩ := (x9_h0rel_iff u v).1 h
    refine (x9_h0rel_iff v u).2 ⟨⟨-y.x_m2, -y.x_m1⟩, ?_, ?_, ?_⟩
    · simp only [x9_fneg]; rw [h2]; abel
    · simp only [x9_fneg]; linear_combination (norm := module) -h1
    · simp only [x9_fneg]; rw [h0]; abel
  trans := by
    intro u v w h h'
    obtain ⟨y, h2, h1, h0⟩ := (x9_h0rel_iff u v).1 h
    obtain ⟨y', h2', h1', h0'⟩ := (x9_h0rel_iff v w).1 h'
    refine (x9_h0rel_iff u w).2 ⟨⟨y.x_m2 + y'.x_m2, y.x_m1 + y'.x_m1⟩, ?_, ?_, ?_⟩
    · simp only [x9_fadd]; rw [h2, h2']; abel
    · simp only [x9_fadd]; linear_combination (norm := module) h1 + h1'
    · simp only [x9_fadd]; rw [h0, h0']; abel

theorem x9_e20rel_iff (q : Nat) (x y : Zv0 K q) : e2_0Rel K q x y ↔
    ∃ (v : (K.obj_0 q).A) (w : (K.obj_m1 q).A), InImDv0 K q v ∧
      (K.dv_m1 q).fn w = 0 ∧ v + (K.dh_m1 q).fn w = x.1 - y.1 := by
  unfold e2_0Rel
  simp only [x9_add, x9_neg, x9_zero, sub_eq_add_neg]

theorem x9_eqv_e20 (q : Nat) : Equivalence (e2_0Rel K q) where
  refl x := (x9_e20rel_iff q x x).2 ⟨0, 0, x9_im0 q, x9_fzero _, by simp [x9_fzero]⟩
  symm := by
    intro x y h
    obtain ⟨v, w, hv, hw, he⟩ := (x9_e20rel_iff q x y).1 h
    refine (x9_e20rel_iff q y x).2 ⟨-v, -w, x9_imneg q hv, by rw [x9_fneg, hw, neg_zero], ?_⟩
    rw [x9_fneg]; linear_combination (norm := module) -he
  trans := by
    intro x y z h h'
    obtain ⟨v, w, hv, hw, he⟩ := (x9_e20rel_iff q x y).1 h
    obtain ⟨v', w', hv', hw', he'⟩ := (x9_e20rel_iff q y z).1 h'
    refine (x9_e20rel_iff q x z).2 ⟨v + v', w + w', x9_imadd q hv hv',
      by rw [x9_fadd, hw, hw', add_zero], ?_⟩
    rw [x9_fadd]; linear_combination (norm := module) he + he'

theorem x9_e2m2rel_iff (q : Nat) (x y : Z2_m2 K q) : e2_m2Rel K q x y ↔
    ∃ z : (K.obj_m2 q).A, (K.dv_m2 q).fn z = x.1 - y.1 := by
  unfold e2_m2Rel
  simp only [x9_add, x9_neg, sub_eq_add_neg]

theorem x9_eqv_e2m2 (q : Nat) : Equivalence (e2_m2Rel K q) where
  refl x := (x9_e2m2rel_iff q x x).2 ⟨0, by rw [x9_fzero, sub_self]⟩
  symm := by
    intro x y h
    obtain ⟨z, hz⟩ := (x9_e2m2rel_iff q x y).1 h
    exact (x9_e2m2rel_iff q y x).2 ⟨-z, by rw [x9_fneg, hz, neg_sub]⟩
  trans := by
    intro x y w h h'
    obtain ⟨z, hz⟩ := (x9_e2m2rel_iff q x y).1 h
    obtain ⟨z', hz'⟩ := (x9_e2m2rel_iff q y w).1 h'
    exact (x9_e2m2rel_iff q x w).2 ⟨z + z', by rw [x9_fadd, hz, hz']; abel⟩

theorem x9_e2m11rel_iff (x y : Z2_m11 K) : e2_m11Rel K x y ↔
    ∃ (z : (K.obj_m1 0).A) (w : (K.obj_m2 1).A), (K.dv_m2 1).fn w = 0 ∧
      (K.dv_m1 0).fn z + (K.dh_m2 1).fn w = x.1 - y.1 := by
  unfold e2_m11Rel
  simp only [x9_add, x9_neg, x9_zero, sub_eq_add_neg]

theorem x9_eqv_e2m11 : Equivalence (e2_m11Rel K) where
  refl x := (x9_e2m11rel_iff x x).2 ⟨0, 0, x9_fzero _, by simp [x9_fzero]⟩
  symm := by
    intro x y h
    obtain ⟨z, w, hw, he⟩ := (x9_e2m11rel_iff x y).1 h
    refine (x9_e2m11rel_iff y x).2 ⟨-z, -w, by rw [x9_fneg, hw, neg_zero], ?_⟩
    simp only [x9_fneg]; linear_combination (norm := module) -he
  trans := by
    intro x y t h h'
    obtain ⟨z, w, hw, he⟩ := (x9_e2m11rel_iff x y).1 h
    obtain ⟨z', w', hw', he'⟩ := (x9_e2m11rel_iff y t).1 h'
    refine (x9_e2m11rel_iff x t).2 ⟨z + z', w + w', by rw [x9_fadd, hw, hw', add_zero], ?_⟩
    simp only [x9_fadd]; linear_combination (norm := module) he + he'

theorem x9_zv (q : Nat) (x : (K.obj_m2 (q + 1)).A) (u : (K.obj_m1 q).A)
    (h : (K.dh_m2 (q + 1)).fn x + (K.dv_m1 q).fn u = 0) :
    (K.dv_0 q).fn ((K.dh_m1 q).fn u) = 0 := by
  have hu : (K.dv_m1 q).fn u = -(K.dh_m2 (q + 1)).fn x := by
    linear_combination (norm := module) h
  rw [x9_a1, hu, x9_fneg, x9_hh, neg_zero, neg_zero]

theorem x9_d2_iff (q : Nat) (x : Z2_m2 K q) (b : E2_0 K q) :
    D2Graph K q (e2_m2Mk K q x) b ↔ ∃ (u : (K.obj_m1 q).A)
      (hu : (K.dh_m2 (q + 1)).fn x.1 + (K.dv_m1 q).fn u = 0),
      b = e2_0Mk K q ⟨(K.dh_m1 q).fn u, x9_zv q x.1 u hu⟩ := by
  constructor
  · rintro ⟨x', u', w, ha, hb, hu', hw⟩
    have hr : e2_m2Rel K q x x' := (x9_quot_eq (x9_eqv_e2m2 q)).1 ha
    obtain ⟨z, hz⟩ := (x9_e2m2rel_iff q x x').1 hr
    have hu'' : (K.dh_m2 (q + 1)).fn x'.1 + (K.dv_m1 q).fn u' = 0 := hu'
    have hu : (K.dh_m2 (q + 1)).fn x.1 + (K.dv_m1 q).fn (u' + (K.dh_m2 q).fn z) = 0 := by
      have hx : x.1 = x'.1 + (K.dv_m2 q).fn z := by rw [hz]; abel
      rw [hx, x9_fadd, x9_fadd, x9_a2]
      linear_combination (norm := module) hu''
    refine ⟨u' + (K.dh_m2 q).fn z, hu, ?_⟩
    rw [hb]
    congr 1
    apply Subtype.ext
    show w.1 = (K.dh_m1 q).fn (u' + (K.dh_m2 q).fn z)
    rw [hw, x9_fadd, x9_hh, add_zero]
  · rintro ⟨u, hu, hb⟩
    exact ⟨x, u, _, rfl, hb, hu, rfl⟩

theorem x9_d2_total (q : Nat) (a : E2_m2 K q) : ∃ b : E2_0 K q, D2Graph K q a b := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep a
  obtain ⟨w, hw⟩ := x.2.2
  have hu : (K.dh_m2 (q + 1)).fn x.1 + (K.dv_m1 q).fn (-w) = 0 := by
    rw [x9_fneg, hw, add_neg_cancel]
  exact ⟨_, (x9_d2_iff q x _).2 ⟨-w, hu, rfl⟩⟩

theorem x9_d2_unique (q : Nat) (a : E2_m2 K q) (b1 b2 : E2_0 K q)
    (h1 : D2Graph K q a b1) (h2 : D2Graph K q a b2) : b1 = b2 := by
  have h1c := h1
  obtain ⟨x, _, _, rfl, -⟩ := h1c
  obtain ⟨u1, hu1, rfl⟩ := (x9_d2_iff q x _).1 h1
  obtain ⟨u2, hu2, rfl⟩ := (x9_d2_iff q x _).1 h2
  apply Quot.sound
  refine (x9_e20rel_iff q _ _).2 ⟨0, u1 - u2, x9_im0 q, ?_, ?_⟩
  · rw [x9_fsub]; linear_combination (norm := module) hu1 - hu2
  · show 0 + (K.dh_m1 q).fn (u1 - u2) = (K.dh_m1 q).fn u1 - (K.dh_m1 q).fn u2
    rw [x9_fsub, zero_add]

theorem x9_d2_add (q : Nat) (x1 x2 x12 : Z2_m2 K q) (y1 y2 y12 : Zv0 K q)
    (hx : x12.1 = (K.obj_m2 (q + 1)).add x1.1 x2.1) (hy : y12.1 = (K.obj_0 q).add y1.1 y2.1)
    (h1 : D2Graph K q (e2_m2Mk K q x1) (e2_0Mk K q y1))
    (h2 : D2Graph K q (e2_m2Mk K q x2) (e2_0Mk K q y2)) :
    D2Graph K q (e2_m2Mk K q x12) (e2_0Mk K q y12) := by
  obtain ⟨u1, hu1, hb1⟩ := (x9_d2_iff q x1 _).1 h1
  obtain ⟨u2, hu2, hb2⟩ := (x9_d2_iff q x2 _).1 h2
  obtain ⟨v1, t1, hv1, ht1, he1⟩ :=
    (x9_e20rel_iff q _ _).1 ((x9_quot_eq (x9_eqv_e20 q)).1 hb1)
  obtain ⟨v2, t2, hv2, ht2, he2⟩ :=
    (x9_e20rel_iff q _ _).1 ((x9_quot_eq (x9_eqv_e20 q)).1 hb2)
  have hx' : x12.1 = x1.1 + x2.1 := hx
  have hy' : y12.1 = y1.1 + y2.1 := hy
  have hu : (K.dh_m2 (q + 1)).fn x12.1 + (K.dv_m1 q).fn (u1 + u2) = 0 := by
    rw [hx', x9_fadd, x9_fadd]; linear_combination (norm := module) hu1 + hu2
  refine (x9_d2_iff q x12 _).2 ⟨u1 + u2, hu, Quot.sound ?_⟩
  refine (x9_e20rel_iff q _ _).2 ⟨v1 + v2, t1 + t2, x9_imadd q hv1 hv2, ?_, ?_⟩
  · rw [x9_fadd, ht1, ht2, add_zero]
  · show v1 + v2 + (K.dh_m1 q).fn (t1 + t2) = y12.1 - (K.dh_m1 q).fn (u1 + u2)
    have he1' : v1 + (K.dh_m1 q).fn t1 = y1.1 - (K.dh_m1 q).fn u1 := he1
    have he2' : v2 + (K.dh_m1 q).fn t2 = y2.1 - (K.dh_m1 q).fn u2 := he2
    rw [hy', x9_fadd, x9_fadd]; linear_combination (norm := module) he1' + he2'

def x9_c0 (x : Zv0 K 0) : Z0Tot K :=
  x9_mkc 0 0 x.1 (x9_fzero _) (by rw [x9_fzero, x9_fzero, add_zero])
    (by rw [x9_fzero, zero_add]; exact x.2)

theorem x9_c0_mem (x : Zv0 K 0) : InF0 K (h0Mk K (x9_c0 x)) := ⟨x9_c0 x, rfl, rfl, rfl⟩

def x9_phi0 : E3_00 K → { c : H0Tot K // InF0 K c } :=
  Quot.lift (fun x => ⟨h0Mk K (x9_c0 x), x9_c0_mem x⟩) (by
    intro x y hr
    obtain ⟨a, z, hz, hd⟩ := hr
    obtain ⟨x', rfl⟩ := Quot.exists_rep a
    obtain ⟨u, hu, hb⟩ := (x9_d2_iff 0 x' _).1 hd
    obtain ⟨v, t, hv, ht, he⟩ :=
      (x9_e20rel_iff 0 _ _).1 ((x9_quot_eq (x9_eqv_e20 0)).1 hb)
    apply Subtype.ext
    apply Quot.sound
    refine (x9_h0rel_iff _ _).2 ⟨⟨x'.1, u + t⟩, ?_, ?_, ?_⟩
    · show (K.dv_m2 1).fn x'.1 = 0 - 0
      rw [sub_self]; exact x'.2.1
    · show (K.dh_m2 1).fn x'.1 + (K.dv_m1 0).fn (u + t) = 0 - 0
      rw [x9_fadd, ht, add_zero, sub_self]; exact hu
    · show (K.dh_m1 0).fn (u + t) = x.1 - y.1
      have hv' : v = 0 := hv
      have hz' : z.1 = x.1 - y.1 := hz
      have he' : v + (K.dh_m1 0).fn t = z.1 - (K.dh_m1 0).fn u := he
      rw [x9_fadd]
      linear_combination (norm := module) he' - hv' + hz')

theorem x9_phi0_spec (x : Zv0 K 0) (u : Z0Tot K)
    (h : u.1 = ⟨(K.obj_m2 2).zero, (K.obj_m1 1).zero, x.1⟩) :
    (x9_phi0 (e3_00Mk K x)).1 = h0Mk K u := by
  show h0Mk K (x9_c0 x) = h0Mk K u
  congr 1
  exact Subtype.ext h.symm

theorem x9_phi0_bij : Function.Bijective (x9_phi0 (K := K)) := by
  constructor
  · intro a b hab
    induction a using Quot.ind with
    | mk x =>
    induction b using Quot.ind with
    | mk y =>
    have h : h0Mk K (x9_c0 x) = h0Mk K (x9_c0 y) := congrArg Subtype.val hab
    obtain ⟨y', e1, e2, e3⟩ := (x9_h0rel_iff _ _).1 ((x9_quot_eq x9_eqv_h0).1 h)
    have e1' : (K.dv_m2 1).fn y'.x_m2 = 0 := by rw [e1]; exact sub_self _
    have e2' : (K.dh_m2 1).fn y'.x_m2 + (K.dv_m1 0).fn y'.x_m1 = 0 := by
      rw [e2]; exact sub_self _
    have e3' : (K.dh_m1 0).fn y'.x_m1 = x.1 - y.1 := e3
    let X : Z2_m2 K 0 := ⟨y'.x_m2, e1', ⟨-y'.x_m1, by
      rw [x9_fneg]; linear_combination (norm := module) e2'⟩⟩
    have hzv : (K.dv_0 0).fn (x.1 + -y.1) = 0 := by
      rw [x9_fadd, x9_fneg]
      have hx : (K.dv_0 0).fn x.1 = 0 := x.2
      have hy : (K.dv_0 0).fn y.1 = 0 := y.2
      rw [hx, hy, neg_zero, add_zero]
    let Z : Zv0 K 0 := ⟨x.1 + -y.1, hzv⟩
    apply Quot.sound
    refine ⟨e2_m2Mk K 0 X, Z, rfl, (x9_d2_iff 0 X _).2 ⟨y'.x_m1, e2', Quot.sound ?_⟩⟩
    refine (x9_e20rel_iff 0 _ _).2 ⟨0, 0, x9_im0 0, x9_fzero _, ?_⟩
    show 0 + (K.dh_m1 0).fn 0 = x.1 + -y.1 - (K.dh_m1 0).fn y'.x_m1
    rw [x9_fzero, e3']; abel
  · rintro ⟨c, hc⟩
    obtain ⟨⟨⟨a, b, c0⟩, hu⟩, rfl, h2, h1⟩ := hc
    change a = _ at h2
    change b = _ at h1
    subst h2 h1
    have hcc := (x9_coc ⟨⟨_, _, c0⟩, hu⟩).2.2
    have hx : (K.dv_0 0).fn c0 = 0 := by
      have h' : (K.dh_m1 1).fn 0 + (K.dv_0 0).fn c0 = 0 := hcc
      rw [x9_fzero, zero_add] at h'
      exact h'
    refine ⟨Quot.mk _ ⟨c0, hx⟩, ?_⟩
    apply Subtype.ext
    rfl

def x9_m11 (u : Z0Fm1 K) : Z2_m11 K :=
  ⟨u.1.1.x_m1, by
    have h := (x9_coc u.1).2.1
    have h2 : u.1.1.x_m2 = 0 := u.2
    rw [h2, x9_fzero, zero_add] at h
    exact h, ⟨-u.1.1.x_0, by
    have h := (x9_coc u.1).2.2
    rw [x9_fneg]
    linear_combination (norm := module) h⟩⟩

def x9_phim1 : Fm1ModF0 K → E2_m11 K :=
  Quot.lift (fun u => e2_m11Mk K (x9_m11 u)) (by
    intro u v hr
    obtain ⟨y, w0, _, hy⟩ := hr
    obtain ⟨e1, e2, e3⟩ := (x9_dm1_eq _ _).1 hy
    simp only [totAdd, totNeg, x9_add, x9_neg, x9_zero] at e1 e2 e3
    have hu2 : u.1.1.x_m2 = 0 := u.2
    have hv2 : v.1.1.x_m2 = 0 := v.2
    apply Quot.sound
    refine (x9_e2m11rel_iff _ _).2 ⟨y.x_m1, y.x_m2, ?_, ?_⟩
    · rw [e1, hu2, hv2]; abel
    · show (K.dv_m1 0).fn y.x_m1 + (K.dh_m2 1).fn y.x_m2 = u.1.1.x_m1 - v.1.1.x_m1
      linear_combination (norm := module) e2)

theorem x9_phim1_spec (u : Z0Fm1 K) (x : Z2_m11 K) (h : x.1 = u.1.1.x_m1) :
    x9_phim1 (fm1ModF0Mk K u) = e2_m11Mk K x := by
  show e2_m11Mk K (x9_m11 u) = e2_m11Mk K x
  congr 1
  exact Subtype.ext h.symm

theorem x9_phim1_bij : Function.Bijective (x9_phim1 (K := K)) := by
  constructor
  · intro a b hab
    induction a using Quot.ind with
    | mk u =>
    induction b using Quot.ind with
    | mk v =>
    have h : e2_m11Mk K (x9_m11 u) = e2_m11Mk K (x9_m11 v) := hab
    obtain ⟨z, w, hw, he⟩ := (x9_e2m11rel_iff _ _).1 ((x9_quot_eq x9_eqv_e2m11).1 h)
    have he' : (K.dv_m1 0).fn z + (K.dh_m2 1).fn w = u.1.1.x_m1 - v.1.1.x_m1 := he
    have hu2 : u.1.1.x_m2 = 0 := u.2
    have hv2 : v.1.1.x_m2 = 0 := v.2
    have cu := (x9_coc u.1).2.2
    have cv := (x9_coc v.1).2.2
    have hdz := x9_a1 0 z
    have hw0 : (K.dv_0 0).fn (u.1.1.x_0 - v.1.1.x_0 - (K.dh_m1 0).fn z) = 0 := by
      rw [x9_fsub, x9_fsub, hdz]
      have hz : (K.dv_m1 0).fn z = u.1.1.x_m1 - v.1.1.x_m1 - (K.dh_m2 1).fn w := by
        linear_combination (norm := module) he'
      rw [hz, x9_fsub, x9_fsub, x9_hh]
      linear_combination (norm := module) cu - cv
    apply Quot.sound
    refine ⟨⟨w, z⟩, u.1.1.x_0 - v.1.1.x_0 - (K.dh_m1 0).fn z, hw0, ?_⟩
    refine (x9_dm1_eq _ _).2 ⟨?_, ?_, ?_⟩
    · simp only [totAdd, totNeg, x9_add, x9_neg, x9_zero]
      rw [hw, hu2, hv2]; abel
    · simp only [totAdd, totNeg, x9_add, x9_neg, x9_zero]
      linear_combination (norm := module) he'
    · simp only [totAdd, totNeg, x9_add, x9_neg, x9_zero]
      abel
  · intro x
    obtain ⟨x1, hdv, w, hw⟩ := x
    have h1 : (K.dh_m2 2).fn 0 + (K.dv_m1 1).fn x1 = 0 := by
      rw [x9_fzero, zero_add]; exact hdv
    have h0 : (K.dh_m1 1).fn x1 + (K.dv_0 0).fn (-w) = 0 := by
      rw [x9_fneg, hw, add_neg_cancel]
    exact ⟨Quot.mk _ ⟨x9_mkc 0 x1 (-w) (x9_fzero _) h1 h0, rfl⟩, rfl⟩

def x9_m22 (u : Z0Tot K) : Z2_m2 K 1 :=
  ⟨u.1.x_m2, (x9_coc u).1, ⟨-u.1.x_m1, by
    rw [x9_fneg]; linear_combination (norm := module) (x9_coc u).2.1⟩⟩

theorem x9_m22_mem (u : Z0Tot K) : D2Graph K 1 (e2_m2Mk K 1 (x9_m22 u)) (e2_0Zero K 1) := by
  refine (x9_d2_iff 1 _ _).2 ⟨u.1.x_m1, (x9_coc u).2.1, Quot.sound ?_⟩
  refine (x9_e20rel_iff 1 _ _).2 ⟨(K.dv_0 0).fn u.1.x_0, 0, ⟨u.1.x_0, rfl⟩, x9_fzero _, ?_⟩
  show (K.dv_0 0).fn u.1.x_0 + (K.dh_m1 1).fn 0 = 0 - (K.dh_m1 1).fn u.1.x_m1
  rw [x9_fzero]
  linear_combination (norm := module) (x9_coc u).2.2

def x9_phim2 : H0ModFm1 K → E3_m22 K :=
  Quot.lift (fun u => ⟨e2_m2Mk K 1 (x9_m22 u), x9_m22_mem u⟩) (by
    intro u v hr
    obtain ⟨y, w, hy⟩ := hr
    obtain ⟨e1, -, -⟩ := (x9_dm1_eq _ _).1 hy
    simp only [totAdd, totNeg, x9_add, x9_neg] at e1
    have hw2 : w.1.1.x_m2 = 0 := w.2
    apply Subtype.ext
    apply Quot.sound
    refine (x9_e2m2rel_iff 1 _ _).2 ⟨y.x_m2, ?_⟩
    show (K.dv_m2 1).fn y.x_m2 = u.1.x_m2 - v.1.x_m2
    rw [e1, hw2]; abel)

theorem x9_phim2_spec (u : Z0Tot K) (x : Z2_m2 K 1) (h : x.1 = u.1.x_m2) :
    (x9_phim2 (h0ModFm1Mk K u)).1 = e2_m2Mk K 1 x := by
  show e2_m2Mk K 1 (x9_m22 u) = e2_m2Mk K 1 x
  congr 1
  exact Subtype.ext h.symm

theorem x9_phim2_bij : Function.Bijective (x9_phim2 (K := K)) := by
  constructor
  · intro a b hab
    induction a using Quot.ind with
    | mk u =>
    induction b using Quot.ind with
    | mk v =>
    have h : e2_m2Mk K 1 (x9_m22 u) = e2_m2Mk K 1 (x9_m22 v) := congrArg Subtype.val hab
    obtain ⟨z, hz⟩ := (x9_e2m2rel_iff 1 _ _).1 ((x9_quot_eq (x9_eqv_e2m2 1)).1 h)
    have hz' : (K.dv_m2 1).fn z = u.1.x_m2 - v.1.x_m2 := hz
    have cu := x9_coc u
    have cv := x9_coc v
    have ha := x9_a2 1 z
    have hc1 : (K.dh_m2 2).fn 0 + (K.dv_m1 1).fn (u.1.x_m1 - v.1.x_m1 - (K.dh_m2 1).fn z) = 0 := by
      rw [x9_fzero, zero_add, x9_fsub, x9_fsub]
      rw [hz', x9_fsub] at ha
      linear_combination (norm := module) cu.2.1 - cv.2.1 - ha
    have hc0 : (K.dh_m1 1).fn (u.1.x_m1 - v.1.x_m1 - (K.dh_m2 1).fn z) +
        (K.dv_0 0).fn (u.1.x_0 - v.1.x_0) = 0 := by
      rw [x9_fsub, x9_fsub, x9_fsub, x9_hh]
      linear_combination (norm := module) cu.2.2 - cv.2.2
    let W : Z0Fm1 K := ⟨x9_mkc 0 _ _ (x9_fzero _) hc1 hc0, rfl⟩
    apply Quot.sound
    refine ⟨⟨z, 0⟩, W, (x9_dm1_eq _ _).2 ⟨?_, ?_, ?_⟩⟩
    · show (K.dv_m2 1).fn z = u.1.x_m2 + -v.1.x_m2 + -0
      rw [hz']; abel
    · show (K.dh_m2 1).fn z + (K.dv_m1 0).fn 0 = u.1.x_m1 + -v.1.x_m1 +
        -(u.1.x_m1 - v.1.x_m1 - (K.dh_m2 1).fn z)
      rw [x9_fzero]; abel
    · show (K.dh_m1 0).fn 0 = u.1.x_0 + -v.1.x_0 + -(u.1.x_0 - v.1.x_0)
      rw [x9_fzero]; abel
  · rintro ⟨a, ha⟩
    induction a using Quot.ind with
    | mk x =>
    obtain ⟨u, hu, hb⟩ := (x9_d2_iff 1 x _).1 ha
    obtain ⟨v, t, ⟨s, hs⟩, ht, he⟩ :=
      (x9_e20rel_iff 1 _ _).1 ((x9_quot_eq (x9_eqv_e20 1)).1 hb)
    have he' : v + (K.dh_m1 1).fn t = 0 - (K.dh_m1 1).fn u := he
    have h1 : (K.dh_m2 2).fn x.1 + (K.dv_m1 1).fn (u + t) = 0 := by
      rw [x9_fadd, ht, add_zero]; exact hu
    have h0 : (K.dh_m1 1).fn (u + t) + (K.dv_0 0).fn s = 0 := by
      rw [x9_fadd, hs]; linear_combination (norm := module) he'
    refine ⟨Quot.mk _ (x9_mkc x.1 (u + t) s x.2.1 h1 h0), ?_⟩
    apply Subtype.ext
    rfl

theorem x9_part7 (hK : IsAcyclicM1 K) (a : E2_m2 K 0)
    (ha : D2Graph K 0 a (e2_0Zero K 0)) : a = e2_m2Zero K 0 := by
  induction a using Quot.ind with
  | mk x =>
  obtain ⟨u, hu, hb⟩ := (x9_d2_iff 0 x _).1 ha
  obtain ⟨v, t, hv, ht, he⟩ :=
    (x9_e20rel_iff 0 _ _).1 ((x9_quot_eq (x9_eqv_e20 0)).1 hb)
  have hv' : v = 0 := hv
  have he' : v + (K.dh_m1 0).fn t = 0 - (K.dh_m1 0).fn u := he
  obtain ⟨y, hy⟩ := hK ⟨x.1, u + t⟩ (by
    refine (x9_dm1_eq _ _).2 ⟨x.2.1, ?_, ?_⟩
    · show (K.dh_m2 1).fn x.1 + (K.dv_m1 0).fn (u + t) = 0
      rw [x9_fadd, ht, add_zero]
      exact hu
    · show (K.dh_m1 0).fn (u + t) = 0
      rw [x9_fadd]
      linear_combination (norm := module) he' - hv')
  have hy2 : (K.dv_m2 0).fn y = x.1 := congrArg TotM1.x_m2 hy
  apply Quot.sound
  refine (x9_e2m2rel_iff 0 _ _).2 ⟨y, ?_⟩
  show (K.dv_m2 0).fn y = x.1 - 0
  rw [hy2, sub_zero]

theorem x9_part8 (hK : IsAcyclic1 K) (b : E2_0 K 1) : ∃ a : E2_m2 K 1, D2Graph K 1 a b := by
  induction b using Quot.ind with
  | mk w =>
  have hw : (K.dv_0 1).fn w.1 = 0 := w.2
  obtain ⟨Y, hY⟩ := hK ⟨0, 0, w.1⟩ (by
    simp only [totDiff, totZero, TotElem.mk.injEq]
    refine ⟨x9_fzero _, ?_, ?_⟩
    · show (K.dh_m2 3).fn 0 + (K.dv_m1 2).fn 0 = 0
      rw [x9_fzero, x9_fzero, add_zero]
    · show (K.dh_m1 2).fn 0 + (K.dv_0 1).fn w.1 = 0
      rw [x9_fzero, hw, add_zero])
  have c2 : (K.dv_m2 2).fn Y.x_m2 = 0 := congrArg TotElem.x_m2 hY
  have c1 : (K.dh_m2 2).fn Y.x_m2 + (K.dv_m1 1).fn Y.x_m1 = 0 := congrArg TotElem.x_m1 hY
  have c0 : (K.dh_m1 1).fn Y.x_m1 + (K.dv_0 0).fn Y.x_0 = w.1 := congrArg TotElem.x_0 hY
  let X : Z2_m2 K 1 := ⟨Y.x_m2, c2, ⟨-Y.x_m1, by
    rw [x9_fneg]; linear_combination (norm := module) c1⟩⟩
  refine ⟨e2_m2Mk K 1 X, (x9_d2_iff 1 X _).2 ⟨Y.x_m1, c1, Quot.sound ?_⟩⟩
  refine (x9_e20rel_iff 1 _ _).2 ⟨(K.dv_0 0).fn Y.x_0, 0, ⟨Y.x_0, rfl⟩, x9_fzero _, ?_⟩
  show (K.dv_0 0).fn Y.x_0 + (K.dh_m1 1).fn 0 = w.1 - (K.dh_m1 1).fn Y.x_m1
  rw [x9_fzero]
  linear_combination (norm := module) c0

end gen


def x9_ofACG (α : Type) [AddCommGroup α] : AbGroup :=
  ⟨α, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_zero, add_neg_cancel, add_comm⟩

def x9_zh (G H : AbGroup) : AbHom G H :=
  ⟨fun _ => H.zero, rfl, fun _ _ => (H.zero_add _).symm, fun _ => by
    show (0 : H.A) = -0
    rw [neg_zero]⟩

def x9_ofHom {α β : Type} [AddCommGroup α] [AddCommGroup β] (f : α →+ β) :
    AbHom (x9_ofACG α) (x9_ofACG β) :=
  ⟨f, f.map_zero, f.map_add, f.map_neg⟩

def x9_GZ : AbGroup := x9_ofACG ℤ
def x9_GZ2 : AbGroup := x9_ofACG (ℤ × ℤ)
def x9_GU : AbGroup := x9_ofACG Unit

def x9_om2 : Nat → AbGroup
  | 1 => x9_GZ
  | 2 => x9_GZ
  | _ => x9_GU

def x9_om1 : Nat → AbGroup
  | 0 => x9_GZ
  | 1 => x9_GZ2
  | _ => x9_GU

def x9_o0 : Nat → AbGroup
  | 0 => x9_GZ2
  | _ => x9_GU

def x9_dhm2 : (q : Nat) → AbHom (x9_om2 q) (x9_om1 q)
  | 1 => x9_ofHom (AddMonoidHom.inl ℤ ℤ)
  | _ => x9_zh _ _

def x9_dvm1 : (q : Nat) → AbHom (x9_om1 q) (x9_om1 (q + 1))
  | 0 => x9_ofHom (-(AddMonoidHom.inl ℤ ℤ))
  | _ => x9_zh _ _

def x9_dhm1 : (q : Nat) → AbHom (x9_om1 q) (x9_o0 q)
  | 0 => x9_ofHom (AddMonoidHom.inl ℤ ℤ)
  | _ => x9_zh _ _

def x9_K : DoubleComplex3 where
  obj_m2 := x9_om2
  obj_m1 := x9_om1
  obj_0 := x9_o0
  dv_m2 := fun _ => x9_zh _ _
  dv_m1 := x9_dvm1
  dv_0 := fun _ => x9_zh _ _
  dh_m2 := x9_dhm2
  dh_m1 := x9_dhm1
  dv_m2_sq := fun _ _ => rfl
  dv_m1_sq := by
    intro q x
    rcases q with _ | _ | q <;> rfl
  dv_0_sq := fun _ _ => rfl
  dh_sq := by
    intro q x
    rcases q with _ | _ | q <;> rfl
  anticomm_m2 := by
    intro q x
    rcases q with _ | _ | q <;> rfl
  anticomm_m1 := by
    intro q x
    rcases q with _ | _ | q <;> rfl


def x9_I (x : ℤ) : ℤ := x
def x9_P2 (x : ℤ × ℤ) : ℤ := x.2
def x9_J (x : ℤ × ℤ) : ℤ × ℤ := x

theorem x9_ex_acycm1 : IsAcyclicM1 x9_K := by
  rintro ⟨α, ε⟩ h
  have h1 : ((x9_I α, 0) + (-x9_I ε, 0) : ℤ × ℤ) = (0, 0) := congrArg TotElem.x_m1 h
  have h0 : ((x9_I ε, 0) : ℤ × ℤ) = (0, 0) := congrArg TotElem.x_0 h
  have a1 : x9_I α + -x9_I ε = 0 := congrArg Prod.fst h1
  have a0 : x9_I ε = 0 := congrArg Prod.fst h0
  have hα : x9_I α = 0 := by omega
  refine ⟨(), ?_⟩
  show (⟨0, 0⟩ : TotM1 x9_K) = ⟨α, ε⟩
  congr 1
  · exact hα.symm
  · exact a0.symm

theorem x9_ex_acyc1 : IsAcyclic1 x9_K := fun _ _ => ⟨totZero x9_K 0, rfl⟩

def x9_mkZ (c g f h k : ℤ) : Z0Tot x9_K := ⟨⟨c, (g, f), (h, k)⟩, rfl⟩

theorem x9_ex_inv (u v : Z0Tot x9_K) (h : h0Mk x9_K u = h0Mk x9_K v) :
    x9_I u.1.x_m2 = x9_I v.1.x_m2 ∧ x9_P2 u.1.x_m1 = x9_P2 v.1.x_m1 ∧
      x9_P2 u.1.x_0 = x9_P2 v.1.x_0 := by
  obtain ⟨y, hy⟩ := (x9_quot_eq x9_eqv_h0).1 h
  have e2 : (0 : ℤ) = x9_I u.1.x_m2 + -x9_I v.1.x_m2 := congrArg TotElem.x_m2 hy
  have e1 : x9_P2 ((x9_I y.x_m2, 0) + (-x9_I y.x_m1, 0) : ℤ × ℤ) =
      x9_P2 u.1.x_m1 + -x9_P2 v.1.x_m1 := congrArg (fun t => x9_P2 (TotElem.x_m1 t)) hy
  have e0 : x9_P2 ((x9_I y.x_m1, 0) : ℤ × ℤ) = x9_P2 u.1.x_0 + -x9_P2 v.1.x_0 :=
    congrArg (fun t => x9_P2 (TotElem.x_0 t)) hy
  simp only [x9_P2, Prod.mk_add_mk, add_zero] at e1 e0
  simp only [x9_P2]
  refine ⟨by omega, by omega, by omega⟩

theorem x9_ex_part4 : ∃ (K : DoubleComplex3),
      IsAcyclicM1 K ∧
      IsAcyclic1 K ∧
      (∃ c0 : H0Tot K, InF0 K c0 ∧ ¬ InF1 K c0) ∧
      (∃ cm1 : H0Tot K, InFm1 K cm1 ∧ ¬ InF0 K cm1) ∧
      (∃ cm2 : H0Tot K, InFm2 K cm2 ∧ ¬ InFm1 K cm2) ∧
      (∃ (a : E2_m2 K 0) (b : E2_0 K 0), D2Graph K 0 a b ∧ b ≠ e2_0Zero K 0) := by
  refine ⟨x9_K, x9_ex_acycm1, x9_ex_acyc1, ?_, ?_, ?_, ?_⟩
  · refine ⟨h0Mk x9_K (x9_mkZ 0 0 0 0 1), ⟨_, rfl, rfl, rfl⟩, ?_⟩
    intro h
    have := (x9_ex_inv _ _ h).2.2
    simp only [x9_P2, x9_mkZ] at this
    exact absurd this (by decide)
  · refine ⟨h0Mk x9_K (x9_mkZ 0 0 1 0 0), ⟨_, rfl, rfl⟩, ?_⟩
    rintro ⟨u, hu, -, h1⟩
    have := (x9_ex_inv _ _ hu).2.1
    have h1' : x9_P2 u.1.x_m1 = 0 := by rw [show u.1.x_m1 = ((0 : ℤ), (0 : ℤ)) from h1]; rfl
    rw [h1'] at this
    simp only [x9_P2, x9_mkZ] at this
    exact absurd this (by decide)
  · refine ⟨h0Mk x9_K (x9_mkZ 1 0 0 0 0), trivial, ?_⟩
    rintro ⟨u, hu, h2⟩
    have := (x9_ex_inv _ _ hu).1
    have h2' : x9_I u.1.x_m2 = 0 := by rw [show u.1.x_m2 = (0 : ℤ) from h2]; rfl
    rw [h2'] at this
    simp only [x9_I, x9_mkZ] at this
    exact absurd this (by decide)
  · let X : Z2_m2 x9_K 0 := ⟨(1 : ℤ), rfl, ⟨(-1 : ℤ), rfl⟩⟩
    let W : Zv0 x9_K 0 := ⟨((1 : ℤ), (0 : ℤ)), rfl⟩
    refine ⟨e2_m2Mk x9_K 0 X, e2_0Mk x9_K 0 W, ⟨X, (1 : ℤ), W, rfl, rfl, rfl, rfl⟩, ?_⟩
    intro h
    obtain ⟨v, w, hv, hw, he⟩ := (x9_quot_eq (x9_eqv_e20 0)).1 h
    have hv' : x9_J v = (0, 0) := hv
    have hw' : ((-x9_I w, 0) : ℤ × ℤ) = (0, 0) := hw
    have he' : (x9_J v + (x9_I w, 0) : ℤ × ℤ) = (1, 0) + -(0, 0) := he
    have a1 : -x9_I w = 0 := congrArg Prod.fst hw'
    have a2 : (x9_J v).1 + x9_I w = 1 + -0 := congrArg Prod.fst he'
    have a3 : (x9_J v).1 = 0 := congrArg Prod.fst hv'
    omega

theorem x9_all :
    -- Parts I–III: General spectral sequence filtration and convergence for any 3-column double complex
    (∀ (K : DoubleComplex3),
      -- (1) Decreasing column filtration 0 = F^1 ⊆ F^0 ⊆ F^{-1} ⊆ F^{-2} = H^0(Tot(K))
      (∀ c, InF1 K c → InF0 K c) ∧
      (∀ c, InF0 K c → InFm1 K c) ∧
      (∀ c, InFm1 K c → InFm2 K c) ∧
      -- (2) Well-definedness (totality, uniqueness, additivity) of d_2 : E_2^{-2, q+1} → E_2^{0, q}
      (∀ q : Nat,
        (∀ a : E2_m2 K q, ∃ b : E2_0 K q, D2Graph K q a b) ∧
        (∀ a b1 b2, D2Graph K q a b1 → D2Graph K q a b2 → b1 = b2) ∧
        (∀ (x1 x2 x12 : Z2_m2 K q) (y1 y2 y12 : Zv0 K q),
          x12.1 = (K.obj_m2 (q + 1)).add x1.1 x2.1 →
          y12.1 = (K.obj_0 q).add y1.1 y2.1 →
          D2Graph K q (e2_m2Mk K q x1) (e2_0Mk K q y1) →
          D2Graph K q (e2_m2Mk K q x2) (e2_0Mk K q y2) →
          D2Graph K q (e2_m2Mk K q x12) (e2_0Mk K q y12))) ∧
      -- (3) Canonical isomorphism E_∞^{0, 0} ≅ F^0 (so E_∞^{0, 0} ≅ F^0 / F^1 = F^0)
      (∃ (φ0 : E3_00 K → { c : H0Tot K // InF0 K c }),
        Function.Bijective φ0 ∧
        (∀ (x : Zv0 K 0) (u : Z0Tot K),
          u.1 = ⟨(K.obj_m2 2).zero, (K.obj_m1 1).zero, x.1⟩ →
          (φ0 (e3_00Mk K x)).1 = h0Mk K u)) ∧
      -- (4) Canonical surjection E_1^{0, 0} ↠ E_∞^{0, 0} (reflecting H^0(P^2, E) ⊗ O ↠ F^0)
      (∃ (π0 : E1_00 K → E3_00 K),
        Function.Surjective π0 ∧ ∀ x : Zv0 K 0, π0 x = e3_00Mk K x) ∧
      -- (5) Canonical isomorphism F^{-1} / F^0 ≅ E_2^{-1, 1} = E_∞^{-1, 1}
      (∃ (φm1 : Fm1ModF0 K → E2_m11 K),
        Function.Bijective φm1 ∧
        (∀ (u : Z0Fm1 K) (x : Z2_m11 K),
          x.1 = u.1.1.x_m1 → φm1 (fm1ModF0Mk K u) = e2_m11Mk K x)) ∧
      -- (6) Canonical isomorphism F^{-2} / F^{-1} = H^0(Tot(K)) / F^{-1} ≅ ker(d_2^{-2, 2}) = E_∞^{-2, 2}
      (∃ (φm2 : H0ModFm1 K → E3_m22 K),
        Function.Bijective φm2 ∧
        (∀ (u : Z0Tot K) (x : Z2_m2 K 1),
          x.1 = u.1.x_m2 → (φm2 (h0ModFm1Mk K u)).1 = e2_m2Mk K 1 x)) ∧
      -- (7) Under Beilinson acyclicity H^{-1}(Tot) = 0, d_2^{-2, 1} is injective
      (IsAcyclicM1 K → ∀ a : E2_m2 K 0, D2Graph K 0 a (e2_0Zero K 0) → a = e2_m2Zero K 0) ∧
      -- (8) Under Beilinson acyclicity H^1(Tot) = 0, d_2^{-2, 2} is surjective
      (IsAcyclic1 K → ∀ b : E2_0 K 1, ∃ a : E2_m2 K 1, D2Graph K 1 a b)) ∧
    -- Part IV: Concrete 3-column double complex with H^{-1} = H^1 = 0, strict 3-step filtration
    -- 0 = F^1 ⊊ F^0 ⊊ F^{-1} ⊊ F^{-2} = H^0(Tot(K)), and nontrivial d_2^{-2, 1}
    (∃ (K : DoubleComplex3),
      IsAcyclicM1 K ∧
      IsAcyclic1 K ∧
      (∃ c0 : H0Tot K, InF0 K c0 ∧ ¬ InF1 K c0) ∧
      (∃ cm1 : H0Tot K, InFm1 K cm1 ∧ ¬ InF0 K cm1) ∧
      (∃ cm2 : H0Tot K, InFm2 K cm2 ∧ ¬ InFm1 K cm2) ∧
      (∃ (a : E2_m2 K 0) (b : E2_0 K 0), D2Graph K 0 a b ∧ b ≠ e2_0Zero K 0)) := by
  refine ⟨fun K => ⟨?_, ?_, ?_, fun q => ⟨x9_d2_total q, x9_d2_unique q, x9_d2_add q⟩,
    ⟨x9_phi0, x9_phi0_bij, x9_phi0_spec⟩, ⟨e3_00Mk K, fun a => Quot.exists_rep a, fun _ => rfl⟩,
    ⟨x9_phim1, x9_phim1_bij, x9_phim1_spec⟩, ⟨x9_phim2, x9_phim2_bij, x9_phim2_spec⟩,
    x9_part7, x9_part8⟩, x9_ex_part4⟩
  · intro c hc
    exact ⟨_, hc, rfl, rfl⟩
  · rintro c ⟨u, h, h2, -⟩
    exact ⟨u, h, h2⟩
  · intro _ _
    trivial

end OMA.S_mo_509294

theorem OMA.solution : type_of% @OMA.S_mo_509294.main := OMA.S_mo_509294.x9_all
