import OMAStatements.S_mo_332060
import Mathlib

open OMA.S_mo_332060

namespace OMA.P_mo_332060

instance instACG (A : AbGrp) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := fun x => (A.add_comm x A.zero).trans (A.zero_add x)
  nsmul := @nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec _ ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := fun x => (A.add_comm (A.neg x) x).trans (A.add_neg x)
  add_comm := A.add_comm

theorem gadd (A : AbGrp) (x y : A.Carrier) : A.add x y = x + y := rfl
theorem gzero (A : AbGrp) : A.zero = (0 : A.Carrier) := rfl
theorem gneg (A : AbGrp) (x : A.Carrier) : A.neg x = -x := rfl

def amOf {A B : AbGrp} (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.fn f.map_add

theorem hadd {A B : AbGrp} (f : AbHom A B) (x y : A.Carrier) : f.fn (x + y) = f.fn x + f.fn y :=
  f.map_add x y
theorem hzero {A B : AbGrp} (f : AbHom A B) : f.fn 0 = 0 := (amOf f).map_zero
theorem hneg {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) : f.fn (-x) = -f.fn x := (amOf f).map_neg x
theorem hsub {A B : AbGrp} (f : AbHom A B) (x y : A.Carrier) : f.fn (x - y) = f.fn x - f.fn y :=
  (amOf f).map_sub x y

theorem AbHom.ext' {A B : AbGrp} (f g : AbHom A B) (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

section ext
variable {A G : AbGrp}

theorem pi0 (e : AbExt A G) (g : G.Carrier) : e.p.fn (e.i.fn g) = 0 :=
  (e.exact _).mpr ⟨g, rfl⟩

theorem ker_p (e : AbExt A G) (x : e.E.Carrier) (h : e.p.fn x = 0) : ∃ g, e.i.fn g = x :=
  (e.exact x).mp h

theorem i_eq_zero (e : AbExt A G) (g : G.Carrier) (h : e.i.fn g = 0) : g = 0 :=
  e.i_inj g 0 (by rw [h, hzero])

theorem sfl (e1 e2 : AbExt A G) (φ : ExtHom e1 e2) : IsInj φ.hom ∧ IsSurj φ.hom := by
  constructor
  · intro x y hxy
    have hd : φ.hom.fn (x - y) = 0 := by rw [hsub, hxy, sub_self]
    have hp : e1.p.fn (x - y) = 0 := by rw [← φ.comm_p, hd, hzero]
    obtain ⟨g, hg⟩ := ker_p e1 _ hp
    have : g = 0 := i_eq_zero e2 g (by rw [← φ.comm_i, hg, hd])
    rw [this, hzero] at hg
    exact (sub_eq_zero.mp hg.symm)
  · intro b
    obtain ⟨x, hx⟩ := e1.p_surj (e2.p.fn b)
    have hp : e2.p.fn (b - φ.hom.fn x) = 0 := by rw [hsub, φ.comm_p, hx, sub_self]
    obtain ⟨g, hg⟩ := ker_p e2 _ hp
    refine ⟨x + e1.i.fn g, ?_⟩
    rw [hadd, φ.comm_i, hg]; abel

def extId (e : AbExt A G) : ExtHom e e where
  hom := ⟨id, fun _ _ => rfl⟩
  comm_i := fun _ => rfl
  comm_p := fun _ => rfl

def extComp {e1 e2 e3 : AbExt A G} (φ : ExtHom e1 e2) (ψ : ExtHom e2 e3) : ExtHom e1 e3 where
  hom := ⟨fun x => ψ.hom.fn (φ.hom.fn x), fun x y => by rw [φ.hom.map_add, ψ.hom.map_add]⟩
  comm_i := fun g => by simp only [φ.comm_i, ψ.comm_i]
  comm_p := fun x => by simp only [ψ.comm_p, φ.comm_p]

noncomputable def extInv {e1 e2 : AbExt A G} (φ : ExtHom e1 e2) : ExtHom e2 e1 :=
  let hs := (sfl e1 e2 φ).2
  let hi := (sfl e1 e2 φ).1
  have key : ∀ b, φ.hom.fn (Function.surjInv hs b) = b := Function.surjInv_eq hs
  { hom := ⟨Function.surjInv hs, fun x y => hi _ _ (by
        show φ.hom.fn _ = φ.hom.fn (Function.surjInv hs x + Function.surjInv hs y)
        rw [hadd, key, key, key]; rfl)⟩
    comm_i := fun g => hi _ _ (by
        show φ.hom.fn (Function.surjInv hs _) = _
        rw [key, φ.comm_i])
    comm_p := fun x => by
        show _ = e2.p.fn x
        conv_rhs => rw [← key x]
        rw [φ.comm_p] }

theorem extEquiv_equivalence : Equivalence (ExtEquiv A G) :=
  ⟨fun e => ⟨extId e⟩, fun ⟨φ⟩ => ⟨extInv φ⟩, fun ⟨φ⟩ ⟨ψ⟩ => ⟨extComp φ ψ⟩⟩

theorem ext1_eq_iff (e1 e2 : AbExt A G) :
    (Quot.mk _ e1 : Ext1 A G) = Quot.mk _ e2 ↔ ExtEquiv A G e1 e2 :=
  ⟨fun h => extEquiv_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

def transExt (e : AbExt A G) (X : Type) (σ : X ≃ e.E.Carrier) : AbExt A G where
  E := {
    Carrier := X
    zero := σ.symm 0
    add := fun x y => σ.symm (σ x + σ y)
    neg := fun x => σ.symm (-σ x)
    add_assoc := fun x y z => by simp [add_assoc]
    add_comm := fun x y => by simp [add_comm]
    zero_add := fun x => by simp
    add_neg := fun x => by simp }
  i := ⟨fun g => σ.symm (e.i.fn g), fun x y => by
    show σ.symm (e.i.fn (x + y)) = σ.symm (σ (σ.symm _) + σ (σ.symm _))
    simp [hadd]⟩
  p := ⟨fun x => e.p.fn (σ x), fun x y => by
    show e.p.fn (σ (σ.symm (σ x + σ y))) = _
    simp [hadd]; rfl⟩
  i_inj := fun x y h => e.i_inj x y (by simpa using h)
  p_surj := fun a => by
    obtain ⟨x, hx⟩ := e.p_surj a
    exact ⟨σ.symm x, by simpa using hx⟩
  exact := fun x => by
    constructor
    · intro h
      obtain ⟨g, hg⟩ := (e.exact (σ x)).mp h
      exact ⟨g, by simp [hg]⟩
    · rintro ⟨g, hg⟩
      show e.p.fn (σ x) = A.zero
      rw [← hg]; simp only [Equiv.apply_symm_apply]; exact pi0 e g

def transHom (e : AbExt A G) (X : Type) (σ : X ≃ e.E.Carrier) : ExtHom (transExt e X σ) e where
  hom := ⟨σ, fun x y => by show σ (σ.symm _) = _; simp; rfl⟩
  comm_i := fun g => by show σ (σ.symm _) = _; simp
  comm_p := fun _ => rfl

noncomputable def sec (e : AbExt A G) (a : A.Carrier) : e.E.Carrier := Classical.choose (e.p_surj a)
theorem sec_spec (e : AbExt A G) (a : A.Carrier) : e.p.fn (sec e a) = a :=
  Classical.choose_spec (e.p_surj a)

theorem coord_ex (e : AbExt A G) (x : e.E.Carrier) : ∃ g, e.i.fn g = x - sec e (e.p.fn x) :=
  ker_p e _ (by rw [hsub, sec_spec, sub_self])

noncomputable def coord (e : AbExt A G) (x : e.E.Carrier) : G.Carrier := Classical.choose (coord_ex e x)
theorem coord_spec (e : AbExt A G) (x : e.E.Carrier) : e.i.fn (coord e x) = x - sec e (e.p.fn x) :=
  Classical.choose_spec (coord_ex e x)
theorem coord_unique (e : AbExt A G) (x : e.E.Carrier) (g : G.Carrier)
    (h : e.i.fn g = x - sec e (e.p.fn x)) : coord e x = g :=
  e.i_inj _ _ (by rw [coord_spec, h])

noncomputable def prodEquiv (e : AbExt A G) : e.E.Carrier ≃ G.Carrier × A.Carrier where
  toFun x := (coord e x, e.p.fn x)
  invFun q := e.i.fn q.1 + sec e q.2
  left_inv x := by simp only [coord_spec]; abel
  right_inv q := by
    have hp : e.p.fn (e.i.fn q.1 + sec e q.2) = q.2 := by rw [hadd, pi0, sec_spec, zero_add]
    refine Prod.ext ?_ hp
    exact coord_unique e _ _ (by rw [hp]; exact (add_sub_cancel_right _ _).symm)

theorem coord_add_i (e : AbExt A G) (x : e.E.Carrier) (g : G.Carrier) :
    coord e (x + e.i.fn g) = coord e x + g :=
  coord_unique e _ _ (by rw [hadd, coord_spec, hadd, pi0, add_zero]; abel)

theorem coord_sub_i (e : AbExt A G) (x : e.E.Carrier) (g : G.Carrier) :
    coord e (x + -e.i.fn g) = coord e x - g :=
  coord_unique e _ _ (by rw [hsub, coord_spec, hadd, hneg, pi0, neg_zero, add_zero]; abel)

theorem coord_sec (e : AbExt A G) (a : A.Carrier) : coord e (sec e a) = 0 :=
  coord_unique e _ _ (by rw [hzero, sec_spec, sub_self])

noncomputable def baerEquiv (e1 e2 : AbExt A G) : Quot (BaerRel e1 e2) ≃ G.Carrier × A.Carrier where
  toFun := Quot.lift (fun q => (coord e1 q.val.1 + coord e2 q.val.2, e1.p.fn q.val.1)) (by
    rintro q1 q2 ⟨g, h1, h2⟩
    simp only [h1, h2]
    rw [gadd, gadd, gneg, coord_add_i, coord_sub_i, hadd, pi0, add_zero]
    congr 1; abel)
  invFun q := Quot.mk _ ⟨(e1.i.fn q.1 + sec e1 q.2, sec e2 q.2), by
    show e1.p.fn (e1.i.fn q.1 + sec e1 q.2) = e2.p.fn (sec e2 q.2)
    rw [hadd, pi0, sec_spec, sec_spec, zero_add]⟩
  left_inv := by
    intro x
    induction x using Quot.ind with
    | mk q =>
      symm
      apply Quot.sound
      refine ⟨coord e2 q.val.2, ?_, ?_⟩
      · show e1.i.fn (coord e1 q.val.1 + coord e2 q.val.2) + sec e1 (e1.p.fn q.val.1) =
          q.val.1 + e1.i.fn (coord e2 q.val.2)
        rw [hadd, coord_spec]; abel
      · show sec e2 (e1.p.fn q.val.1) = q.val.2 + -e2.i.fn (coord e2 q.val.2)
        rw [coord_spec, q.property]; abel
  right_inv := by
    intro q
    show (coord e1 (e1.i.fn q.1 + sec e1 q.2) + coord e2 (sec e2 q.2),
      e1.p.fn (e1.i.fn q.1 + sec e1 q.2)) = q
    have hp : e1.p.fn (e1.i.fn q.1 + sec e1 q.2) = q.2 := by rw [hadd, pi0, sec_spec, zero_add]
    rw [coord_sec, add_zero, hp]
    refine Prod.ext ?_ rfl
    exact coord_unique e1 _ _ (by rw [hp]; abel)

end ext

end OMA.P_mo_332060

namespace OMA.P_mo_332060

universe u v

theorem grp_of_equiv {α : Type u} {H : Type v} [AddCommGroup H] (σ : α ≃ H) (z : α) :
    ∃ (add : α → α → α) (neg : α → α), (∀ x y w, add (add x y) w = add x (add y w)) ∧
      (∀ x y, add x y = add y x) ∧ (∀ x, add z x = x) ∧ (∀ x, add x (neg x) = z) := by
  let τ : α → H := fun x => σ x - σ z
  have τinv : ∀ h, τ (σ.symm (h + σ z)) = h := by intro h; simp [τ]
  have τinj : ∀ x y, τ x = τ y → x = y := by
    intro x y h; simp only [τ, sub_left_inj] at h; exact σ.injective h
  refine ⟨fun x y => σ.symm (τ x + τ y + σ z), fun x => σ.symm (-τ x + σ z), ?_, ?_, ?_, ?_⟩
  · intro x y w; apply τinj; rw [τinv, τinv, τinv, τinv]; abel
  · intro x y; apply τinj; rw [τinv, τinv]; abel
  · intro x; apply τinj; rw [τinv]; simp [τ]
  · intro x; apply τinj; rw [τinv]; simp [τ]

theorem grp_any (α : Type u) (z : α) :
    ∃ (add : α → α → α) (neg : α → α), (∀ x y w, add (add x y) w = add x (add y w)) ∧
      (∀ x y, add x y = add y x) ∧ (∀ x, add z x = x) ∧ (∀ x, add x (neg x) = z) := by
  rcases finite_or_infinite α with hf | hi
  · haveI : Nonempty α := ⟨z⟩
    have hn : Nat.card α ≠ 0 := (Nat.card_pos (α := α)).ne'
    haveI : NeZero (Nat.card α) := ⟨hn⟩
    exact grp_of_equiv (Finite.equivFin α) z
  · have h : Cardinal.mk (α →₀ ULift.{u} ℤ) = Cardinal.mk α := by
      rw [Cardinal.mk_finsupp_of_infinite]
      exact max_eq_left (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk α))
    obtain ⟨σ⟩ := Cardinal.eq.mp h.symm
    exact grp_of_equiv σ z

theorem transport {X Y : Type u} (Φ : X → Y) (hi : ∀ x y, Φ x = Φ y → x = y)
    (hs : ∀ y, ∃ x, Φ x = y) (add : Y → Y → Y) (neg : Y → Y) (z : Y)
    (h1 : ∀ x y w, add (add x y) w = add x (add y w)) (h2 : ∀ x y, add x y = add y x)
    (h3 : ∀ x, add z x = x) (h4 : ∀ x, add x (neg x) = z) :
    ∃ (addP : X → X → X) (zeroP : X) (negP : X → X),
      (∀ x y w, addP (addP x y) w = addP x (addP y w)) ∧ (∀ x y, addP x y = addP y x) ∧
      (∀ x, addP zeroP x = x) ∧ (∀ x, addP x (negP x) = zeroP) ∧ Φ zeroP = z ∧
      (∀ x y, Φ (addP x y) = add (Φ x) (Φ y)) := by
  let inv := Function.surjInv hs
  have hinv : ∀ y, Φ (inv y) = y := Function.surjInv_eq hs
  refine ⟨fun x y => inv (add (Φ x) (Φ y)), inv z, fun x => inv (neg (Φ x)), ?_, ?_, ?_, ?_,
    hinv z, fun x y => hinv _⟩
  · intro x y w; apply hi; rw [hinv, hinv, hinv, hinv, h1]
  · intro x y; apply hi; rw [hinv, hinv, h2]
  · intro x; apply hi; rw [hinv, hinv, h3]
  · intro x; apply hi; rw [hinv, hinv, h4, hinv]

section res
variable {A G : AbGrp} (res : InjResPrefix G)

theorem d0eps (g : G.Carrier) : res.d0.fn (res.eps.fn g) = 0 := (res.exact0 _).mpr ⟨g, rfl⟩

def IsExtE (e : AbExt A G) (φ : AbHom e.E res.I0) : Prop := ∀ g, φ.fn (e.i.fn g) = res.eps.fn g

theorem ext0 (e : AbExt A G) : ∃ φ : AbHom e.E res.I0, IsExtE res e φ :=
  res.I0_inj G e.E e.i e.i_inj res.eps

theorem d0phi_eq (e : AbExt A G) (φ : AbHom e.E res.I0) (hφ : IsExtE res e φ)
    (x y : e.E.Carrier) (h : e.p.fn x = e.p.fn y) : res.d0.fn (φ.fn x) = res.d0.fn (φ.fn y) := by
  obtain ⟨g, hg⟩ := ker_p e (x - y) (by rw [hsub, h, sub_self])
  have : res.d0.fn (φ.fn (x - y)) = 0 := by rw [← hg, hφ, d0eps]
  rw [hsub, hsub] at this; exact sub_eq_zero.mp this

noncomputable def coc (e : AbExt A G) (φ : AbHom e.E res.I0) (hφ : IsExtE res e φ) : DerZ1 A res :=
  ⟨⟨fun a => res.d0.fn (φ.fn (sec e a)), fun a b => by
    show _ = res.d0.fn (φ.fn (sec e a)) + res.d0.fn (φ.fn (sec e b))
    rw [← hadd, ← hadd]
    exact d0phi_eq res e φ hφ _ _ (by rw [hadd, sec_spec, sec_spec, sec_spec] <;> rfl)⟩,
    fun a => (res.exact1 _).mpr ⟨_, rfl⟩⟩

theorem coc_apply (e : AbExt A G) (φ : AbHom e.E res.I0) (hφ : IsExtE res e φ) (x : e.E.Carrier) :
    (coc res e φ hφ).val.fn (e.p.fn x) = res.d0.fn (φ.fn x) :=
  d0phi_eq res e φ hφ _ _ (sec_spec _ _)

theorem diff_eq (e : AbExt A G) (φ ψ : AbHom e.E res.I0) (hφ : IsExtE res e φ) (hψ : IsExtE res e ψ)
    (x y : e.E.Carrier) (h : e.p.fn x = e.p.fn y) : φ.fn x - ψ.fn x = φ.fn y - ψ.fn y := by
  obtain ⟨g, hg⟩ := ker_p e (x - y) (by rw [hsub, h, sub_self])
  have h1 : φ.fn (x - y) = ψ.fn (x - y) := by rw [← hg, hφ, hψ]
  rw [hsub, hsub] at h1
  rw [sub_eq_sub_iff_sub_eq_sub, h1]

theorem coc_rel (e : AbExt A G) (φ ψ : AbHom e.E res.I0) (hφ : IsExtE res e φ)
    (hψ : IsExtE res e ψ) : DerB1Rel A res (coc res e φ hφ) (coc res e ψ hψ) := by
  refine ⟨⟨fun a => φ.fn (sec e a) - ψ.fn (sec e a), fun a b => ?_⟩, fun a => ?_⟩
  · show φ.fn (sec e (a + b)) - ψ.fn (sec e (a + b)) = _ + _
    rw [diff_eq res e φ ψ hφ hψ (sec e (a + b)) (sec e a + sec e b)
      (by rw [hadd, sec_spec, sec_spec, sec_spec]), hadd, hadd]
    abel
  · show res.d0.fn (φ.fn (sec e a)) + -res.d0.fn (ψ.fn (sec e a)) =
      res.d0.fn (φ.fn (sec e a) - ψ.fn (sec e a))
    rw [hsub, sub_eq_add_neg]

noncomputable def Theta (e : AbExt A G) : R1Hom A res :=
  Quot.mk _ (coc res e (Classical.choose (ext0 res e)) (Classical.choose_spec (ext0 res e)))

theorem theta_eq (e : AbExt A G) (φ : AbHom e.E res.I0) (hφ : IsExtE res e φ) :
    Theta res e = Quot.mk _ (coc res e φ hφ) :=
  Quot.sound (coc_rel res e _ _ _ _)

theorem theta_resp (e1 e2 : AbExt A G) (ψ : ExtHom e1 e2) : Theta res e1 = Theta res e2 := by
  let φ2 := Classical.choose (ext0 res e2)
  have h2 : IsExtE res e2 φ2 := Classical.choose_spec (ext0 res e2)
  let φ : AbHom e1.E res.I0 := ⟨fun x => φ2.fn (ψ.hom.fn x), fun x y => by
    rw [ψ.hom.map_add, φ2.map_add]⟩
  have hφ : IsExtE res e1 φ := fun g => by
    show φ2.fn (ψ.hom.fn (e1.i.fn g)) = _
    rw [ψ.comm_i, h2]
  rw [theta_eq res e1 φ hφ]
  show _ = Quot.mk _ (coc res e2 φ2 h2)
  congr 1
  apply Subtype.ext
  apply AbHom.ext'
  intro a
  exact d0phi_eq res e2 φ2 h2 _ _ (by rw [ψ.comm_p, sec_spec, sec_spec])

noncomputable def ThetaQ : Ext1 A G → R1Hom A res :=
  Quot.lift (Theta res) (fun e1 e2 ⟨ψ⟩ => theta_resp res e1 e2 ψ)

def pbHom (f1 f2 : DerZ1 A res) (h : AbHom A res.I0)
    (hh : ∀ a, res.I1.add (f1.val.fn a) (res.I1.neg (f2.val.fn a)) = res.d0.fn (h.fn a)) :
    ExtHom (pullbackExt res f1) (pullbackExt res f2) where
  hom := ⟨fun x => ⟨(x.val.1 - h.fn x.val.2, x.val.2), by
      have := hh x.val.2
      rw [gadd, gneg] at this
      show res.d0.fn (x.val.1 - h.fn x.val.2) = f2.val.fn x.val.2
      rw [hsub, x.property, ← this]; abel⟩, fun x y => by
      apply Subtype.ext
      apply Prod.ext
      · show (x.val.1 + y.val.1) - h.fn (x.val.2 + y.val.2) =
          (x.val.1 - h.fn x.val.2) + (y.val.1 - h.fn y.val.2)
        rw [hadd]; abel
      · rfl⟩
  comm_i := fun g => by
    apply Subtype.ext
    apply Prod.ext
    · show res.eps.fn g - h.fn A.zero = res.eps.fn g
      rw [gzero, hzero, sub_zero]
    · rfl
  comm_p := fun _ => rfl

def PsiQ : R1Hom A res → Ext1 A G :=
  Quot.lift (fun f => Quot.mk _ (pullbackExt res f)) (fun f1 f2 ⟨h, hh⟩ =>
    Quot.sound ⟨pbHom res f1 f2 h hh⟩)

theorem psi_mk (f : DerZ1 A res) : PsiQ res (Quot.mk _ f) = Quot.mk _ (pullbackExt res f) := rfl

theorem theta_psi (x : R1Hom A res) : ThetaQ res (PsiQ res x) = x := by
  induction x using Quot.ind with
  | mk f =>
    rw [psi_mk]
    show Theta res (pullbackExt res f) = _
    let φ : AbHom (pullbackExt res f).E res.I0 := ⟨fun x => x.val.1, fun _ _ => rfl⟩
    have hφ : IsExtE res (pullbackExt res f) φ := fun g => rfl
    rw [theta_eq res _ φ hφ]
    congr 1
    apply Subtype.ext
    apply AbHom.ext'
    intro a
    show res.d0.fn (sec (pullbackExt res f) a).val.1 = f.val.fn a
    rw [(sec (pullbackExt res f) a).property]
    congr 1
    exact sec_spec (pullbackExt res f) a

def toPb (e : AbExt A G) (φ : AbHom e.E res.I0) (hφ : IsExtE res e φ) :
    ExtHom e (pullbackExt res (coc res e φ hφ)) where
  hom := ⟨fun x => ⟨(φ.fn x, e.p.fn x), (coc_apply res e φ hφ x).symm⟩, fun x y =>
    Subtype.ext (Prod.ext (φ.map_add x y) (e.p.map_add x y))⟩
  comm_i := fun g => Subtype.ext (Prod.ext (hφ g) (pi0 e g))
  comm_p := fun _ => rfl

theorem psi_theta (e : Ext1 A G) : PsiQ res (ThetaQ res e) = e := by
  induction e using Quot.ind with
  | mk e =>
    show PsiQ res (Theta res e) = _
    unfold Theta
    rw [psi_mk]
    exact (Quot.sound ⟨toPb res e _ _⟩).symm

def splitTo (f : DerZ1 A res) (hf : ∀ a, f.val.fn a = res.I1.zero) :
    ExtHom (splitExt A G) (pullbackExt res f) where
  hom := ⟨fun x => ⟨(res.eps.fn x.1, x.2), by rw [d0eps, hf]; rfl⟩, fun x y =>
    Subtype.ext (Prod.ext (res.eps.map_add _ _) rfl)⟩
  comm_i := fun _ => rfl
  comm_p := fun _ => rfl

theorem part2 (addE : Ext1 A G → Ext1 A G → Ext1 A G) :
    ∃ (addR : R1Hom A res → R1Hom A res → R1Hom A res) (Psi : R1Hom A res → Ext1 A G),
      (∀ f : DerZ1 A res, Psi (Quot.mk _ f) = Quot.mk _ (pullbackExt res f)) ∧
      Psi (r1Zero A res) = Quot.mk _ (splitExt A G) ∧
      (∀ x y : R1Hom A res, Psi (addR x y) = addE (Psi x) (Psi y)) ∧
      (∀ x y : R1Hom A res, Psi x = Psi y → x = y) ∧
      (∀ e : Ext1 A G, ∃ x : R1Hom A res, Psi x = e) := by
  refine ⟨fun x y => ThetaQ res (addE (PsiQ res x) (PsiQ res y)), PsiQ res, psi_mk res, ?_,
    fun x y => psi_theta res _, ?_, fun e => ⟨ThetaQ res e, psi_theta res e⟩⟩
  · unfold r1Zero
    exact (psi_mk res _).trans (Quot.sound ⟨splitTo res _ (fun _ => rfl)⟩).symm
  · intro x y h
    rw [← theta_psi res x, ← theta_psi res y, h]

end res

section pic
variable {A G : AbGrp} {R : RigiditySystem A G}

theorem act_cancel (P : PicZeroObj R) {g h : G.Carrier} {x : P.Carrier}
    (H : P.act g x = P.act h x) : g = h := by
  have h1 := congrArg (P.act (-h)) H
  rw [← P.act_add, ← P.act_add, gadd, gadd, neg_add_cancel] at h1
  have h2 : P.act (-h + g) x = x := h1.trans (P.act_zero x)
  exact (neg_add_eq_zero.mp (P.act_free _ _ h2)).symm

theorem mul_rig_l (P : PicZeroObj R) (x : P.Carrier) : P.mul P.rig x = x := by
  obtain ⟨u, hu, hux⟩ := P.reg_unit_left
  have h0 : u A.zero = G.zero := P.act_free _ _ (by
    have := hux P.rig; rw [P.mul_rig, P.proj_rig] at this; exact this.symm)
  rw [hux, R.rigid1 u hu h0, P.act_zero]

theorem mul_rig_r (P : PicZeroObj R) (x : P.Carrier) : P.mul x P.rig = x := by
  obtain ⟨u, hu, hux⟩ := P.reg_unit_right
  have h0 : u A.zero = G.zero := P.act_free _ _ (by
    have := hux P.rig; rw [P.mul_rig, P.proj_rig] at this; exact this.symm)
  rw [hux, R.rigid1 u hu h0, P.act_zero]

theorem mul_comm' (P : PicZeroObj R) (x y : P.Carrier) : P.mul x y = P.mul y x := by
  obtain ⟨c, hc, hcx⟩ := P.reg_comm
  have h0 : c A.zero A.zero = G.zero := P.act_free _ _ (by
    have := hcx P.rig P.rig; rw [P.mul_rig, P.proj_rig] at this; exact this.symm)
  rw [hcx, R.rigid2 c hc h0, P.act_zero]

theorem mul_assoc' (P : PicZeroObj R) (x y z : P.Carrier) :
    P.mul (P.mul x y) z = P.mul x (P.mul y z) := by
  obtain ⟨c, hc, hcx⟩ := P.reg_assoc
  have h0 : c A.zero A.zero A.zero = G.zero := P.act_free _ _ (by
    have := hcx P.rig P.rig P.rig; rw [P.mul_rig, P.mul_rig, P.proj_rig] at this; exact this.symm)
  rw [hcx, R.rigid3 c hc h0, P.act_zero]

theorem mul_inv' (P : PicZeroObj R) (x : P.Carrier) : ∃ y, P.mul x y = P.rig := by
  obtain ⟨y, hy⟩ := P.proj_surj (A.neg (P.proj x))
  obtain ⟨g, hg⟩ := P.act_trans (P.mul x y) P.rig (by
    rw [P.proj_mul, hy, P.proj_rig]; exact A.add_neg _)
  exact ⟨P.act g y, by rw [P.mul_act_right, hg]⟩

theorem mul_unique (P : PicZeroObj R) (mul' : P.Carrier → P.Carrier → P.Carrier)
    (hm : ∃ δ : A.Carrier → A.Carrier → G.Carrier, R.IsReg2 δ ∧
      ∀ x y, mul' x y = P.act (δ (P.proj x) (P.proj y)) (P.mul x y))
    (h1 : mul' P.rig P.rig = P.rig) : ∀ x y, mul' x y = P.mul x y := by
  obtain ⟨δ, hδ, hx⟩ := hm
  have h0 : δ A.zero A.zero = G.zero := P.act_free _ _ (by
    have := hx P.rig P.rig; rw [h1, P.mul_rig, P.proj_rig] at this; exact this.symm)
  intro x y
  rw [hx, R.rigid2 δ hδ h0, P.act_zero]

theorem iso_mul {P1 P2 : PicZeroObj R} (φ : PicZeroIso P1 P2) (x y : P1.Carrier) :
    φ.fn (P1.mul x y) = P2.mul (φ.fn x) (φ.fn y) := by
  obtain ⟨δ, hδ, hx⟩ := φ.reg_mul_diff
  have h0 : δ A.zero A.zero = G.zero := P2.act_free _ _ (by
    have := hx P1.rig P1.rig
    rw [P1.mul_rig, φ.rig_eq, P2.mul_rig, P1.proj_rig] at this; exact this.symm)
  rw [hx, R.rigid2 δ hδ h0, P2.act_zero]

noncomputable def extOf (P : PicZeroObj R) : AbExt A G where
  E := {
    Carrier := P.Carrier
    zero := P.rig
    add := P.mul
    neg := fun x => Classical.choose (mul_inv' P x)
    add_assoc := mul_assoc' P
    add_comm := mul_comm' P
    zero_add := mul_rig_l P
    add_neg := fun x => Classical.choose_spec (mul_inv' P x) }
  i := ⟨fun g => P.act g P.rig, fun g h => by
    show P.act (G.add g h) P.rig = P.mul (P.act g P.rig) (P.act h P.rig)
    rw [P.mul_act_left, P.mul_act_right, P.mul_rig, P.act_add]⟩
  p := ⟨P.proj, P.proj_mul⟩
  i_inj := fun _ _ H => act_cancel P H
  p_surj := P.proj_surj
  exact := fun x => ⟨fun h => P.act_trans P.rig x (by rw [P.proj_rig]; exact h.symm),
    fun ⟨g, hg⟩ => by
      rw [← hg]; show P.proj (P.act g P.rig) = A.zero; rw [P.proj_act, P.proj_rig]⟩

def isoHom {P1 P2 : PicZeroObj R} (φ : PicZeroIso P1 P2) : ExtHom (extOf P1) (extOf P2) where
  hom := ⟨φ.fn, iso_mul φ⟩
  comm_i := fun g => by
    show φ.fn (P1.act g P1.rig) = P2.act g P2.rig
    rw [φ.act_eq, φ.rig_eq]
  comm_p := φ.proj_eq

noncomputable def PhiQ (R : RigiditySystem A G) : PicZero R → Ext1 A G :=
  Quot.lift (fun P => Quot.mk _ (extOf P)) (fun _ _ ⟨φ⟩ => Quot.sound ⟨isoHom φ⟩)

def picOf (R : RigiditySystem A G) (e : AbExt A G) : PicZeroObj R where
  Carrier := e.E.Carrier
  proj := e.p.fn
  act g x := e.i.fn g + x
  rig := 0
  proj_rig := hzero _
  proj_act g x := by rw [hadd, pi0, zero_add]
  act_zero x := by rw [gzero, hzero, zero_add]
  act_add g h x := by rw [gadd, hadd, add_assoc]
  proj_surj := e.p_surj
  act_free g x h := i_eq_zero e g (by
    have := congrArg (· - x) h; simpa using this)
  act_trans x y h := by
    obtain ⟨g, hg⟩ := ker_p e (y - x) (by rw [hsub, h, sub_self])
    exact ⟨g, by rw [hg, sub_add_cancel]⟩
  mul x y := x + y
  proj_mul x y := hadd e.p x y
  mul_rig := add_zero 0
  mul_act_left g x y := add_assoc _ _ _
  mul_act_right g x y := add_left_comm _ _ _
  reg_unit_left := ⟨fun _ => G.zero, R.reg1_zero, fun x => by
    show 0 + x = e.i.fn G.zero + x; rw [gzero, hzero]⟩
  reg_unit_right := ⟨fun _ => G.zero, R.reg1_zero, fun x => by
    show x + 0 = e.i.fn G.zero + x; rw [gzero, hzero, add_zero, zero_add]⟩
  reg_comm := ⟨fun _ _ => G.zero, R.reg2_zero, fun x y => by
    show x + y = e.i.fn G.zero + (y + x); rw [gzero, hzero, zero_add, add_comm]⟩
  reg_assoc := ⟨fun _ _ _ => G.zero, R.reg3_zero, fun x y z => by
    show x + y + z = e.i.fn G.zero + (x + (y + z)); rw [gzero, hzero, zero_add, add_assoc]⟩

def extOfPicOf (R : RigiditySystem A G) (e : AbExt A G) : ExtHom (extOf (picOf R e)) e where
  hom := ⟨id, fun _ _ => rfl⟩
  comm_i := fun g => add_zero (e.i.fn g)
  comm_p := fun _ => rfl

def homIso {P1 P2 : PicZeroObj R} (ψ : ExtHom (extOf P1) (extOf P2)) : PicZeroIso P1 P2 where
  fn := ψ.hom.fn
  proj_eq := ψ.comm_p
  act_eq g x := by
    have h1 : P1.act g x = P1.mul (P1.act g P1.rig) x := by rw [P1.mul_act_left, mul_rig_l]
    have h2 : ψ.hom.fn (P1.act g P1.rig) = P2.act g P2.rig := ψ.comm_i g
    have h3 : ψ.hom.fn (P1.mul (P1.act g P1.rig) x) =
        P2.mul (ψ.hom.fn (P1.act g P1.rig)) (ψ.hom.fn x) := ψ.hom.map_add _ _
    rw [h1, h3, h2]
    exact (P2.mul_act_left g P2.rig _).trans (congrArg (P2.act g) (mul_rig_l P2 _))
  rig_eq := hzero ψ.hom
  reg_mul_diff := ⟨fun _ _ => G.zero, R.reg2_zero, fun x y => by
    rw [P2.act_zero]; exact ψ.hom.map_add x y⟩

theorem phi_inj (R : RigiditySystem A G) (x y : PicZero R) : PhiQ R x = PhiQ R y → x = y := by
  induction x using Quot.ind with
  | mk P1 =>
  induction y using Quot.ind with
  | mk P2 =>
    intro h
    obtain ⟨ψ⟩ := (ext1_eq_iff _ _).mp h
    exact Quot.sound ⟨homIso ψ⟩

theorem phi_surj (R : RigiditySystem A G) (e : Ext1 A G) : ∃ x : PicZero R, PhiQ R x = e := by
  induction e using Quot.ind with
  | mk e => exact ⟨Quot.mk _ (picOf R e), Quot.sound ⟨extOfPicOf R e⟩⟩

end pic

def ofACG (X : Type) [AddCommGroup X] : AbGrp :=
  ⟨X, 0, (· + ·), Neg.neg, add_assoc, add_comm, zero_add, add_neg_cancel⟩

def Z2 : AbGrp := ofACG (ZMod 2)
def ZZ : AbGrp := ofACG ℤ
def toInt (x : ZZ.Carrier) : ℤ := x

def eZ : AbExt Z2 ZZ where
  E := ZZ
  i := ⟨fun (g : ℤ) => (2 * g : ℤ), fun (x y : ℤ) => by
    show (2 : ℤ) * (x + y) = 2 * x + 2 * y; ring⟩
  p := ⟨fun (x : ℤ) => ((x : ZMod 2)), fun (x y : ℤ) => by
    show (((x + y : ℤ)) : ZMod 2) = (x : ZMod 2) + (y : ZMod 2); push_cast; rfl⟩
  i_inj := fun (x y : ℤ) h => by
    have h' : (2 : ℤ) * x = 2 * y := h
    show @Eq ℤ x y
    omega
  p_surj := fun (a : ZMod 2) => ZMod.intCast_surjective a
  exact := fun (x : ℤ) => by
    show ((x : ZMod 2)) = 0 ↔ ∃ g : ℤ, 2 * g = x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨g, hg⟩; exact ⟨g, by push_cast at hg; omega⟩
    · rintro ⟨g, hg⟩; exact ⟨g, by push_cast; omega⟩

def R0 : RigiditySystem Z2 ZZ where
  IsReg1 f := ∀ a, f a = ZZ.zero
  IsReg2 f := ∀ a b, f a b = ZZ.zero
  IsReg3 f := ∀ a b c, f a b c = ZZ.zero
  reg1_zero := fun _ => rfl
  reg2_zero := fun _ _ => rfl
  reg3_zero := fun _ _ _ => rfl
  rigid1 := fun _ hf _ => hf
  rigid2 := fun _ hf _ => hf
  rigid3 := fun _ hf _ => hf

theorem homz (f : AbHom Z2 ZZ) (a : Z2.Carrier) : f.fn a = ZZ.zero := by
  have key : ∀ b : ZMod 2, b + b = 0 := by decide
  have h2 : a + a = (0 : Z2.Carrier) := key a
  have h1 : f.fn (a + a) = f.fn a + f.fn a := hadd f a a
  rw [h2, hzero] at h1
  have h3 : toInt (f.fn a) + toInt (f.fn a) = 0 := h1.symm
  show @Eq ℤ (toInt (f.fn a)) 0
  omega

theorem notsplit : ¬ ExtEquiv Z2 ZZ eZ (splitExt Z2 ZZ) := by
  rintro ⟨ψ⟩
  have h3 : eZ.i.fn (1 : ℤ) = ZZ.add (1 : ℤ) (1 : ℤ) := by
    show (2 : ℤ) * 1 = 1 + 1; norm_num
  have h7 := ψ.comm_i (1 : ℤ)
  rw [h3] at h7
  have h5 := ψ.hom.map_add (1 : ℤ) (1 : ℤ)
  have h6 : (splitExt Z2 ZZ).E.add (ψ.hom.fn (1 : ℤ)) (ψ.hom.fn (1 : ℤ)) =
      (splitExt Z2 ZZ).i.fn (1 : ℤ) := h5.symm.trans h7
  have h4 : toInt (ψ.hom.fn (1 : ℤ)).1 + toInt (ψ.hom.fn (1 : ℤ)).1 = 1 := congrArg Prod.fst h6
  omega

end OMA.P_mo_332060

open OMA.P_mo_332060

theorem OMA.solution : type_of% @OMA.S_mo_332060.main := by
  refine ⟨?_, ⟨Z2, ZZ, R0, homz, eZ, picOf R0 eZ, notsplit,
    ⟨transExt (splitExt Z2 ZZ) _ (baerEquiv eZ eZ), rfl, ⟨transHom _ _ _⟩⟩,
    ⟨eZ, rfl, ⟨extId eZ⟩⟩⟩⟩
  intro A G
  refine ⟨fun e1 e2 φ => sfl e1 e2 φ, ?_⟩
  obtain ⟨addE, negE, hA, hC, hZ, hN⟩ := grp_any (Ext1 A G) (Quot.mk _ (splitExt A G))
  refine ⟨addE, negE, ?_, hA, hC, hZ, hN, fun res => part2 res addE, ?_⟩
  · intro e1 e2
    obtain ⟨rep, hrep⟩ := Quot.exists_rep (addE (Quot.mk _ e1) (Quot.mk _ e2))
    refine ⟨transExt rep _ ((baerEquiv e1 e2).trans (prodEquiv rep).symm), rfl, ?_⟩
    rw [← hrep]
    exact (Quot.sound ⟨transHom _ _ _⟩).symm
  · intro R
    refine ⟨fun P => ⟨mul_rig_l P, mul_rig_r P, mul_comm' P, mul_assoc' P, mul_inv' P,
      fun mul' hm h1 => mul_unique P mul' hm h1⟩, fun P1 P2 φ => iso_mul φ, ?_⟩
    obtain ⟨addP, zeroP, negP, h1, h2, h3, h4, h5, h6⟩ :=
      transport (PhiQ R) (phi_inj R) (phi_surj R) addE negE _ hA hC hZ hN
    exact ⟨addP, zeroP, negP, PhiQ R, h1, h2, h3, h4, h5, h6, phi_inj R, phi_surj R⟩
