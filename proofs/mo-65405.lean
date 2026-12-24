import OMAStatements.S_mo_65405

open OMA.S_mo_65405

namespace OMA.P_mo_65405

universe u

/-! ## General topology helpers -/

theorem open_of_local (X : TopSpace.{u}) (T : X.Carrier → Prop)
    (h : ∀ x, T x → ∃ U, X.IsOpen U ∧ U x ∧ ∀ y, U y → T y) : X.IsOpen T := by
  have hS : X.IsOpen (fun x => ∃ U, (X.IsOpen U ∧ ∀ y, U y → T y) ∧ U x) :=
    X.isOpen_sUnion (fun U => X.IsOpen U ∧ ∀ y, U y → T y) (fun _ h => h.1)
  have e : (fun x => ∃ U, (X.IsOpen U ∧ ∀ y, U y → T y) ∧ U x) = T := by
    funext x
    apply propext
    constructor
    · intro ⟨U, ⟨_, hU⟩, hx⟩
      exact hU x hx
    · intro hx
      obtain ⟨U, hU, hUx, hUT⟩ := h x hx
      exact ⟨U, ⟨hU, hUT⟩, hUx⟩
  rw [e] at hS
  exact hS

theorem isOpen_const (X : TopSpace.{u}) (q : Prop) : X.IsOpen (fun _ => q) :=
  open_of_local X _ fun _ hq => ⟨fun _ => True, X.isOpen_univ, trivial, fun _ _ => hq⟩

theorem cm_ext {X Y : TopSpace.{u}} {f g : ContMap X Y} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f with
  | mk tf cf =>
    cases g with
    | mk tg cg =>
      have e : tf = tg := funext h
      subst e
      rfl

def incl (X : TopSpace.{u}) (V : X.Carrier → Prop) : ContMap (subspaceTop X V) X :=
  ⟨fun x => x.1, fun W hW => ⟨W, hW, fun _ => Iff.rfl⟩⟩

def restr {X Y : TopSpace.{u}} (f : ContMap X Y) (V : Y.Carrier → Prop) :
    ContMap (subspaceTop X (fun x => V (f.toFun x))) (subspaceTop Y V) :=
  ⟨fun x => ⟨f.toFun x.1, x.2⟩, fun W hW => by
    obtain ⟨U, hU, hWU⟩ := hW
    exact ⟨fun x => U (f.toFun x), f.continuous U hU, fun x => hWU ⟨f.toFun x.1, x.2⟩⟩⟩

def cst (X Y : TopSpace.{u}) (y : Y.Carrier) : ContMap X Y :=
  ⟨fun _ => y, fun V _ => isOpen_const X (V y)⟩

def pt : TopSpace.{u} where
  Carrier := PUnit.{u+1}
  IsOpen _ := True
  isOpen_univ := trivial
  isOpen_inter _ _ _ _ := trivial
  isOpen_sUnion _ _ := trivial

def ptMap (X : TopSpace.{u}) (x : X.Carrier) : ContMap pt.{u} X :=
  ⟨fun _ => x, fun _ _ => trivial⟩

def Q (X Z : TopSpace.{u}) (Rl : X.Carrier → Z.Carrier → Prop) : TopSpace.{u} where
  Carrier := {q : X.Carrier × Z.Carrier // Rl q.1 q.2}
  IsOpen W := ∀ q, W q → ∃ A B, X.IsOpen A ∧ Z.IsOpen B ∧ A q.1.1 ∧ B q.1.2 ∧
      ∀ q' : {q : X.Carrier × Z.Carrier // Rl q.1 q.2}, A q'.1.1 → B q'.1.2 → W q'
  isOpen_univ := fun _ _ => ⟨fun _ => True, fun _ => True, X.isOpen_univ, Z.isOpen_univ,
    trivial, trivial, fun _ _ _ => trivial⟩
  isOpen_inter := fun U V hU hV q hq => by
    obtain ⟨A, B, hA, hB, hAq, hBq, hAB⟩ := hU q hq.1
    obtain ⟨A', B', hA', hB', hAq', hBq', hAB'⟩ := hV q hq.2
    exact ⟨fun x => A x ∧ A' x, fun z => B z ∧ B' z, X.isOpen_inter _ _ hA hA',
      Z.isOpen_inter _ _ hB hB', ⟨hAq, hAq'⟩, ⟨hBq, hBq'⟩,
      fun q' ha hb => ⟨hAB q' ha.1 hb.1, hAB' q' ha.2 hb.2⟩⟩
  isOpen_sUnion := fun S hS q hq => by
    obtain ⟨U, hSU, hUq⟩ := hq
    obtain ⟨A, B, hA, hB, hAq, hBq, hAB⟩ := hS U hSU q hUq
    exact ⟨A, B, hA, hB, hAq, hBq, fun q' ha hb => ⟨U, hSU, hAB q' ha hb⟩⟩

def Qfst (X Z : TopSpace.{u}) (Rl : X.Carrier → Z.Carrier → Prop) : ContMap (Q X Z Rl) X :=
  ⟨fun q => q.1.1, fun V hV _ hq =>
    ⟨V, fun _ => True, hV, Z.isOpen_univ, hq, trivial, fun _ h _ => h⟩⟩

def Qsnd (X Z : TopSpace.{u}) (Rl : X.Carrier → Z.Carrier → Prop) : ContMap (Q X Z Rl) Z :=
  ⟨fun q => q.1.2, fun V hV _ hq =>
    ⟨fun _ => True, V, X.isOpen_univ, hV, trivial, hq, fun _ _ h => h⟩⟩

theorem proj_open_aux {X Z P : TopSpace.{u}} {Rl : X.Carrier → Z.Carrier → Prop}
    (p₁ : ContMap P X) (p₂ : ContMap P Z) (u : ContMap (Q X Z Rl) P)
    (hu1 : ∀ q, p₁.toFun (u.toFun q) = q.1.1) (hu2 : ∀ q, p₂.toFun (u.toFun q) = q.1.2)
    (huniq : ∀ p p', p₁.toFun p = p₁.toFun p' → p₂.toFun p = p₂.toFun p' → p = p')
    (hR : ∀ p, Rl (p₁.toFun p) (p₂.toFun p))
    (U : P.Carrier → Prop) (hU : P.IsOpen U) (p : P.Carrier) (hp : U p) :
    ∃ A B, X.IsOpen A ∧ Z.IsOpen B ∧ A (p₁.toFun p) ∧ B (p₂.toFun p) ∧
      ∀ x z (h : Rl x z), A x → B z → ∃ p', U p' ∧ p₁.toFun p' = x ∧ p₂.toFun p' = z := by
  let q0 : {q : X.Carrier × Z.Carrier // Rl q.1 q.2} := ⟨(p₁.toFun p, p₂.toFun p), hR p⟩
  have e : u.toFun q0 = p := huniq _ _ (hu1 q0) (hu2 q0)
  have hq0 : U (u.toFun q0) := by rw [e]; exact hp
  obtain ⟨A, B, hA, hB, hAq, hBq, hAB⟩ := u.continuous U hU q0 hq0
  exact ⟨A, B, hA, hB, hAq, hBq, fun x z h ha hb =>
    ⟨u.toFun ⟨(x, z), h⟩, hAB ⟨(x, z), h⟩ ha hb, hu1 _, hu2 _⟩⟩

/-! ## Pullbacks and products in TopCat via points -/

section PB
variable {X Y Z P : TopSpace.{u}} {f : ContMap X Y} {g : ContMap Z Y}
  {p₁ : ContMap P X} {p₂ : ContMap P Z}

theorem pb_comm_pt (h : IsPullback TopCat f g p₁ p₂) (p : P.Carrier) :
    f.toFun (p₁.toFun p) = g.toFun (p₂.toFun p) :=
  congrArg (fun m : ContMap P Y => m.toFun p) h.1

theorem pb_exists (h : IsPullback TopCat f g p₁ p₂) (x : X.Carrier) (z : Z.Carrier)
    (hxz : f.toFun x = g.toFun z) : ∃ p, p₁.toFun p = x ∧ p₂.toFun p = z := by
  obtain ⟨u, ⟨h1, h2⟩, _⟩ := h.2 (ptMap X x) (ptMap Z z) (cm_ext fun _ => hxz)
  exact ⟨u.toFun PUnit.unit, congrArg (fun m : ContMap pt X => m.toFun PUnit.unit) h1,
    congrArg (fun m : ContMap pt Z => m.toFun PUnit.unit) h2⟩

theorem pb_unique (h : IsPullback TopCat f g p₁ p₂) (p p' : P.Carrier)
    (e1 : p₁.toFun p = p₁.toFun p') (e2 : p₂.toFun p = p₂.toFun p') : p = p' := by
  obtain ⟨u, _, hu⟩ := h.2 (ptMap X (p₁.toFun p)) (ptMap Z (p₂.toFun p))
    (cm_ext fun _ => pb_comm_pt h p)
  have a := hu (ptMap P p) ⟨cm_ext fun _ => rfl, cm_ext fun _ => rfl⟩
  have b := hu (ptMap P p') ⟨cm_ext fun _ => e1.symm, cm_ext fun _ => e2.symm⟩
  exact congrArg (fun m : ContMap pt P => m.toFun PUnit.unit) (a.trans b.symm)

theorem open_pb (hf : IsOpenSurj f) (h : IsPullback TopCat f g p₁ p₂) : IsOpenSurj p₂ := by
  refine ⟨fun z => ?_, fun U hU => ?_⟩
  · obtain ⟨x, hx⟩ := hf.1 (g.toFun z)
    obtain ⟨p, _, hp⟩ := pb_exists h x z hx
    exact ⟨p, hp⟩
  · obtain ⟨u, ⟨hu1, hu2⟩, _⟩ := h.2 (Qfst X Z (fun x z => f.toFun x = g.toFun z))
      (Qsnd X Z (fun x z => f.toFun x = g.toFun z)) (cm_ext fun q => q.2)
    apply open_of_local
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨A, B, hA, hB, hAp, hBp, hAB⟩ := proj_open_aux p₁ p₂ u
      (fun q => congrArg (fun m : ContMap _ X => m.toFun q) hu1)
      (fun q => congrArg (fun m : ContMap _ Z => m.toFun q) hu2)
      (pb_unique h) (pb_comm_pt h) U hU p hp
    refine ⟨fun z' => B z' ∧ ∃ x', A x' ∧ f.toFun x' = g.toFun z',
      Z.isOpen_inter _ _ hB (g.continuous _ (hf.2 A hA)), ⟨hBp, p₁.toFun p, hAp, pb_comm_pt h p⟩, ?_⟩
    rintro z' ⟨hz', x', hx', e⟩
    obtain ⟨p', hp', _, e2⟩ := hAB x' z' e hx' hz'
    exact ⟨p', hp', e2⟩

theorem split_pb (hf : IsLocallySplit f) (h : IsPullback TopCat f g p₁ p₂) :
    IsLocallySplit p₂ := by
  intro z
  obtain ⟨V, hV, hVz, s, hs⟩ := hf (g.toFun z)
  obtain ⟨u, ⟨_, hu2⟩, _⟩ := h.2 (TopCat.comp s (restr g V))
    (incl Z (fun z => V (g.toFun z))) (cm_ext fun w => hs _)
  exact ⟨fun z => V (g.toFun z), g.continuous V hV, hVz, u,
    fun v => congrArg (fun m : ContMap _ Z => m.toFun v) hu2⟩

theorem lh_pb (hf : IsLocalHomeoSurj f) (h : IsPullback TopCat f g p₁ p₂) :
    IsLocalHomeoSurj p₂ := by
  refine ⟨fun z => ?_, fun p => ?_⟩
  · obtain ⟨x, hx⟩ := hf.1 (g.toFun z)
    obtain ⟨p, _, hp⟩ := pb_exists h x z hx
    exact ⟨p, hp⟩
  · obtain ⟨U, V, hU, hUx, hV, hUV, s, hsU, hs, hsx⟩ := hf.2 (p₁.toFun p)
    obtain ⟨u, ⟨hu1, hu2⟩, _⟩ := h.2 (TopCat.comp s (restr g V))
      (incl Z (fun z => V (g.toFun z))) (cm_ext fun w => hs _)
    have hu1' : ∀ v, p₁.toFun (u.toFun v) = s.toFun ⟨g.toFun v.1, v.2⟩ :=
      fun v => congrArg (fun m : ContMap _ X => m.toFun v) hu1
    have hu2' : ∀ v, p₂.toFun (u.toFun v) = v.1 :=
      fun v => congrArg (fun m : ContMap _ Z => m.toFun v) hu2
    refine ⟨fun p' => U (p₁.toFun p'), fun z => V (g.toFun z), p₁.continuous U hU, hUx,
      g.continuous V hV, fun p' hp' => (congrArg V (pb_comm_pt h p')).mp (hUV _ hp'), u,
      fun v => (congrArg U (hu1' v)).mpr (hsU _), hu2', fun p' hp' hv => ?_⟩
    exact pb_unique h _ _ ((hu1' _).trans ((congrArg s.toFun
      (Subtype.ext (pb_comm_pt h p').symm)).trans (hsx _ hp' (hUV _ hp')))) (hu2' _)

end PB

section PR
variable {A C P : TopSpace.{u}} {π1 : ContMap P A} {π2 : ContMap P C}

theorem prod_unique (h : IsProduct TopCat π1 π2) (p p' : P.Carrier)
    (e1 : π1.toFun p = π1.toFun p') (e2 : π2.toFun p = π2.toFun p') : p = p' := by
  obtain ⟨u, _, hu⟩ := h (ptMap A (π1.toFun p)) (ptMap C (π2.toFun p))
  have a := hu (ptMap P p) ⟨cm_ext fun _ => rfl, cm_ext fun _ => rfl⟩
  have b := hu (ptMap P p') ⟨cm_ext fun _ => e1.symm, cm_ext fun _ => e2.symm⟩
  exact congrArg (fun m : ContMap pt P => m.toFun PUnit.unit) (a.trans b.symm)

theorem prod_proj (h : IsProduct TopCat π1 π2) (c0 : C.Carrier) :
    IsOpenSurj π1 ∧ IsLocallySplit π1 := by
  obtain ⟨σ, ⟨hσ1, _⟩, _⟩ := h (TopCat.id A) (cst A C c0)
  have hσ : ∀ a, π1.toFun (σ.toFun a) = a :=
    fun a => congrArg (fun m : ContMap A A => m.toFun a) hσ1
  refine ⟨⟨fun a => ⟨σ.toFun a, hσ a⟩, fun U hU => ?_⟩, fun a => ⟨fun _ => True,
    A.isOpen_univ, trivial, TopCat.comp σ (incl A _), fun v => hσ v.1⟩⟩
  obtain ⟨w, ⟨hw1, hw2⟩, _⟩ := h (Qfst A C (fun _ _ => True)) (Qsnd A C (fun _ _ => True))
  apply open_of_local
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨A0, B0, hA0, _, hAp, hBp, hAB⟩ := proj_open_aux π1 π2 w
    (fun q => congrArg (fun m : ContMap _ A => m.toFun q) hw1)
    (fun q => congrArg (fun m : ContMap _ C => m.toFun q) hw2)
    (prod_unique h) (fun _ => trivial) U hU p hp
  refine ⟨A0, hA0, hAp, fun a' ha' => ?_⟩
  obtain ⟨p', hp', e, _⟩ := hAB a' (π2.toFun p) trivial ha' hBp
  exact ⟨p', hp', e⟩

end PR

/-! ## Closure properties in TopCat -/

section CL
variable {X Y Z : TopSpace.{u}}

theorem iso_pts {f : ContMap X Y} (h : IsIso TopCat f) :
    ∃ g : ContMap Y X, (∀ x, g.toFun (f.toFun x) = x) ∧ (∀ y, f.toFun (g.toFun y) = y) := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨g, fun x => congrArg (fun m : ContMap X X => m.toFun x) h1,
    fun y => congrArg (fun m : ContMap Y Y => m.toFun y) h2⟩

theorem iso_open {f : ContMap X Y} (h : IsIso TopCat f) : IsOpenSurj f := by
  obtain ⟨g, h1, h2⟩ := iso_pts h
  refine ⟨fun y => ⟨g.toFun y, h2 y⟩, fun U hU => ?_⟩
  apply open_of_local
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨fun y => U (g.toFun y), g.continuous U hU, (congrArg U (h1 x)).mpr hx,
    fun y hy => ⟨g.toFun y, hy, h2 y⟩⟩

theorem iso_split {f : ContMap X Y} (h : IsIso TopCat f) : IsLocallySplit f := by
  obtain ⟨g, _, h2⟩ := iso_pts h
  intro y
  exact ⟨fun _ => True, Y.isOpen_univ, trivial, TopCat.comp g (incl Y _), fun v => h2 v.1⟩

theorem iso_lh {f : ContMap X Y} (h : IsIso TopCat f) : IsLocalHomeoSurj f := by
  obtain ⟨g, h1, h2⟩ := iso_pts h
  exact ⟨fun y => ⟨g.toFun y, h2 y⟩, fun _ => ⟨fun _ => True, fun _ => True, X.isOpen_univ,
    trivial, Y.isOpen_univ, fun _ _ => trivial, TopCat.comp g (incl Y _), fun _ => trivial,
    fun v => h2 v.1, fun x' _ _ => h1 x'⟩⟩

theorem open_comp {f : ContMap X Y} {g : ContMap Y Z} (hf : IsOpenSurj f) (hg : IsOpenSurj g) :
    IsOpenSurj (TopCat.comp g f) := by
  refine ⟨fun z => ?_, fun U hU => ?_⟩
  · obtain ⟨y, rfl⟩ := hg.1 z
    obtain ⟨x, rfl⟩ := hf.1 y
    exact ⟨x, rfl⟩
  · apply open_of_local
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, hg.2 _ (hf.2 U hU), ⟨f.toFun x, ⟨x, hx, rfl⟩, rfl⟩, fun z hz => ?_⟩
    obtain ⟨y, ⟨x', hx', rfl⟩, rfl⟩ := hz
    exact ⟨x', hx', rfl⟩

theorem split_comp {f : ContMap X Y} {g : ContMap Y Z} (hf : IsLocallySplit f)
    (hg : IsLocallySplit g) : IsLocallySplit (TopCat.comp g f) := by
  intro z
  obtain ⟨V, hV, hz, t, ht⟩ := hg z
  obtain ⟨V2, hV2, hy, s, hs⟩ := hf (t.toFun ⟨z, hz⟩)
  obtain ⟨O, hO, hOiff⟩ := t.continuous V2 hV2
  refine ⟨fun z => V z ∧ O z, Z.isOpen_inter _ _ hV hO, ⟨hz, (hOiff ⟨z, hz⟩).mp hy⟩,
    ⟨fun v => s.toFun ⟨t.toFun ⟨v.1, v.2.1⟩, (hOiff ⟨v.1, v.2.1⟩).mpr v.2.2⟩,
      fun W hW => ?_⟩, fun v => ?_⟩
  · obtain ⟨A, hA, hAiff⟩ := s.continuous W hW
    obtain ⟨B, hB, hBiff⟩ := t.continuous A hA
    exact ⟨B, hB, fun v => (hAiff ⟨t.toFun ⟨v.1, v.2.1⟩, (hOiff ⟨v.1, v.2.1⟩).mpr v.2.2⟩).trans
      (hBiff ⟨v.1, v.2.1⟩)⟩
  · exact (congrArg g.toFun (hs _)).trans (ht _)

theorem lh_comp {f : ContMap X Y} {g : ContMap Y Z} (hf : IsLocalHomeoSurj f)
    (hg : IsLocalHomeoSurj g) : IsLocalHomeoSurj (TopCat.comp g f) := by
  refine ⟨fun z => ?_, fun x => ?_⟩
  · obtain ⟨y, rfl⟩ := hg.1 z
    obtain ⟨x, rfl⟩ := hf.1 y
    exact ⟨x, rfl⟩
  · obtain ⟨U1, V1, hU1, hU1x, hV1, hUV1, s1, hs1U, hs1, hs1x⟩ := hf.2 x
    obtain ⟨U2, V2, hU2, hU2x, hV2, hUV2, s2, hs2U, hs2, hs2x⟩ := hg.2 (f.toFun x)
    obtain ⟨O, hO, hOiff⟩ := s2.continuous V1 hV1
    refine ⟨fun x' => U1 x' ∧ U2 (f.toFun x'), fun z => V2 z ∧ O z,
      X.isOpen_inter _ _ hU1 (f.continuous U2 hU2), ⟨hU1x, hU2x⟩, Z.isOpen_inter _ _ hV2 hO,
      fun x' h => ⟨hUV2 _ h.2, (hOiff ⟨_, hUV2 _ h.2⟩).mp
        ((congrArg V1 (hs2x _ h.2 (hUV2 _ h.2))).mpr (hUV1 _ h.1))⟩,
      ⟨fun v => s1.toFun ⟨s2.toFun ⟨v.1, v.2.1⟩, (hOiff ⟨v.1, v.2.1⟩).mpr v.2.2⟩,
        fun W hW => ?_⟩, fun v => ⟨hs1U _, (congrArg U2 (hs1 _)).mpr (hs2U _)⟩,
      fun v => (congrArg g.toFun (hs1 _)).trans (hs2 _), fun x' h hv => ?_⟩
    · obtain ⟨A, hA, hAiff⟩ := s1.continuous W hW
      obtain ⟨B, hB, hBiff⟩ := s2.continuous A hA
      exact ⟨B, hB, fun v => (hAiff ⟨s2.toFun ⟨v.1, v.2.1⟩, (hOiff ⟨v.1, v.2.1⟩).mpr v.2.2⟩).trans
        (hBiff ⟨v.1, v.2.1⟩)⟩
    · refine Eq.trans ?_ (hs1x _ h.1 (hUV1 _ h.1))
      exact congrArg s1.toFun (Subtype.ext (hs2x _ h.2 hv.1))

theorem lh_open {f : ContMap X Y} (hf : IsLocalHomeoSurj f) : IsOpenSurj f := by
  refine ⟨hf.1, fun U hU => open_of_local _ _ ?_⟩
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨U1, V1, _, hU1x, hV1, hUV1, s, _, hs, hsx⟩ := hf.2 x
  obtain ⟨O, hO, hOiff⟩ := s.continuous U hU
  refine ⟨fun y => V1 y ∧ O y, Y.isOpen_inter _ _ hV1 hO, ⟨hUV1 x hU1x,
    (hOiff ⟨_, hUV1 x hU1x⟩).mp ((congrArg U (hsx x hU1x (hUV1 x hU1x))).mpr hx)⟩, ?_⟩
  rintro y' ⟨hy1, hy2⟩
  exact ⟨s.toFun ⟨y', hy1⟩, (hOiff ⟨y', hy1⟩).mpr hy2, hs _⟩

theorem lh_split {f : ContMap X Y} (hf : IsLocalHomeoSurj f) : IsLocallySplit f := by
  intro y
  obtain ⟨x, rfl⟩ := hf.1 y
  obtain ⟨_, V1, _, hU1x, hV1, hUV1, s, _, hs, _⟩ := hf.2 x
  exact ⟨V1, hV1, hUV1 x hU1x, s, hs⟩

end CL

def openPre : SingletonPretop TopCat.{u} where
  Cov f := IsOpenSurj f
  iso_mem _ hf := iso_open hf
  comp_mem hf hg := open_comp hf hg
  pullback_mem hf hpb := open_pb hf hpb

def splitPre : SingletonPretop TopCat.{u} where
  Cov f := IsLocallySplit f
  iso_mem _ hf := iso_split hf
  comp_mem hf hg := split_comp hf hg
  pullback_mem hf hpb := split_pb hf hpb

def lhPre : SingletonPretop TopCat.{u} where
  Cov f := IsLocalHomeoSurj f
  iso_mem _ hf := iso_lh hf
  comp_mem hf hg := lh_comp hf hg
  pullback_mem hf hpb := lh_pb hf hpb

def pbPretop {C D : Cat.{u}} (R : OMA.S_mo_65405.Functor C D) (hR : PreservesPullbacks R)
    (J : SingletonPretop D) : SingletonPretop C where
  Cov f := J.Cov (R.map f)
  iso_mem f hf := by
    obtain ⟨g, h1, h2⟩ := hf
    exact J.iso_mem _ ⟨R.map g, by rw [← R.map_comp, h1, R.map_id],
      by rw [← R.map_comp, h2, R.map_id]⟩
  comp_mem hf hg := by
    show J.Cov (R.map (C.comp _ _))
    rw [R.map_comp]
    exact J.comp_mem hf hg
  pullback_mem hf hpb := J.pullback_mem hf (hR hpb)

/-! ## Counterexamples -/

def Sier : TopSpace.{0} where
  Carrier := Bool
  IsOpen V := V false → V true
  isOpen_univ := fun _ => trivial
  isOpen_inter := fun _ _ hU hV h => ⟨hU h.1, hV h.2⟩
  isOpen_sUnion := fun S hS h => by
    obtain ⟨U, hSU, hU⟩ := h
    exact ⟨U, hSU, hS U hSU hU⟩

def SierX : TopSpace.{0} where
  Carrier := Bool × Bool
  IsOpen W := W (false, false) → W (true, false)
  isOpen_univ := fun _ => trivial
  isOpen_inter := fun _ _ hU hV h => ⟨hU h.1, hV h.2⟩
  isOpen_sUnion := fun S hS h => by
    obtain ⟨U, hSU, hU⟩ := h
    exact ⟨U, hSU, hS U hSU hU⟩

def e1f : ContMap SierX Sier := ⟨fun x => x.1, fun _ hV h => hV h⟩

theorem ex1 : ∃ (X Y : TopSpace.{0}) (f : ContMap X Y), IsLocallySplit f ∧ ¬ IsOpenSurj f := by
  refine ⟨SierX, Sier, e1f, fun _ => ⟨fun _ => True, Sier.isOpen_univ, trivial,
    ⟨fun v => (v.1, false), fun W hW => ⟨fun b => W (b, false), hW, fun _ => Iff.rfl⟩⟩,
    fun _ => rfl⟩, ?_⟩
  intro hh
  have h2 := hh.2 (fun x => x = (false, true)) (fun hx => absurd (congrArg Prod.snd hx) (by simp))
  obtain ⟨x, hx, e⟩ := h2 ⟨(false, true), rfl, rfl⟩
  subst hx
  simp [e1f] at e

def OY : TopSpace.{0} where
  Carrier := Option Nat
  IsOpen V := V none → ∃ N, ∀ n, N ≤ n → V (some n)
  isOpen_univ := fun _ => ⟨0, fun _ _ => trivial⟩
  isOpen_inter := fun U V hU hV h => by
    obtain ⟨N1, h1⟩ := hU h.1
    obtain ⟨N2, h2⟩ := hV h.2
    exact ⟨N1 + N2, fun n hn => ⟨h1 n (by omega), h2 n (by omega)⟩⟩
  isOpen_sUnion := fun S hS h => by
    obtain ⟨U, hSU, hU⟩ := h
    obtain ⟨N, h⟩ := hS U hSU hU
    exact ⟨N, fun n hn => ⟨U, hSU, h n hn⟩⟩

def OX : TopSpace.{0} where
  Carrier := Option (Nat × Nat)
  IsOpen W := W none → ∃ N, ∀ n, N ≤ n → ∃ M, ∀ m, M ≤ m → W (some (n, m))
  isOpen_univ := fun _ => ⟨0, fun _ _ => ⟨0, fun _ _ => trivial⟩⟩
  isOpen_inter := fun U V hU hV h => by
    obtain ⟨N1, h1⟩ := hU h.1
    obtain ⟨N2, h2⟩ := hV h.2
    refine ⟨N1 + N2, fun n hn => ?_⟩
    obtain ⟨M1, k1⟩ := h1 n (by omega)
    obtain ⟨M2, k2⟩ := h2 n (by omega)
    exact ⟨M1 + M2, fun m hm => ⟨k1 m (by omega), k2 m (by omega)⟩⟩
  isOpen_sUnion := fun S hS h => by
    obtain ⟨U, hSU, hU⟩ := h
    obtain ⟨N, h⟩ := hS U hSU hU
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨M, k⟩ := h n hn
    exact ⟨M, fun m hm => ⟨U, hSU, k m hm⟩⟩

def e2f : ContMap OX OY := ⟨fun x => x.map Prod.fst, fun _ hV h => by
  obtain ⟨N, hN⟩ := hV h
  exact ⟨N, fun n hn => ⟨0, fun _ _ => hN n hn⟩⟩⟩

theorem fst_none : ∀ x : Option (Nat × Nat), Option.map Prod.fst x = none → x = none
  | none, _ => rfl
  | some _, h => by simp at h

theorem fst_some : ∀ (x : Option (Nat × Nat)) (n : Nat), Option.map Prod.fst x = some n →
    ∃ k, x = some (n, k)
  | none, _, h => by simp at h
  | some (a, b), n, h => by
    have e : a = n := Option.some.inj h
    subst e
    exact ⟨b, rfl⟩

theorem ex2 : ∃ (X Y : TopSpace.{0}) (f : ContMap X Y), IsOpenSurj f ∧ ¬ IsLocallySplit f := by
  refine ⟨OX, OY, e2f, ⟨?_, ?_⟩, ?_⟩
  · intro y
    cases y with
    | none => exact ⟨none, rfl⟩
    | some n => exact ⟨some (n, 0), rfl⟩
  · intro U hU hnone
    obtain ⟨x, hx, e⟩ := hnone
    have := fst_none x e
    subst this
    obtain ⟨N, hN⟩ := hU hx
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨M, hM⟩ := hN n hn
    exact ⟨some (n, M), hM M (Nat.le_refl M), rfl⟩
  · intro hs
    obtain ⟨V, hV, hVn, s, hsec⟩ := hs none
    let W : Option (Nat × Nat) → Prop := fun x =>
      Option.elim x True (fun p => ∀ hn : V (some p.1), s.toFun ⟨some p.1, hn⟩ ≠ some p)
    have hW : OX.IsOpen W := by
      intro _
      refine ⟨0, fun n _ => ?_⟩
      rcases Classical.em (V (some n)) with hn | hn
      · obtain ⟨k, hk⟩ := fst_some _ n (hsec ⟨some n, hn⟩)
        refine ⟨k + 1, fun m hm hn' e => ?_⟩
        have e3 := hk.symm.trans e
        have e4 : k = m := congrArg (fun o => Option.elim o 0 Prod.snd) e3
        omega
      · exact ⟨0, fun m _ hn' => absurd hn' hn⟩
    obtain ⟨O, hO, hOiff⟩ := s.continuous W hW
    have hs0 : s.toFun ⟨none, hVn⟩ = none := fst_none _ (hsec ⟨none, hVn⟩)
    have hOn : O none := (hOiff ⟨none, hVn⟩).mp ((congrArg W hs0).mpr True.intro)
    obtain ⟨N1, h1⟩ := hO hOn
    obtain ⟨N2, h2⟩ := hV hVn
    have hv : V (some (N1 + N2)) := h2 _ (by omega)
    have hw := (hOiff ⟨some (N1 + N2), hv⟩).mpr (h1 _ (by omega))
    obtain ⟨k, hk⟩ := fst_some _ _ (hsec ⟨some (N1 + N2), hv⟩)
    have hw' : W (some (N1 + N2, k)) := (congrArg W hk).mp hw
    exact hw' hv hk

/-! ## Simplicial sets -/

theorem sh_ext {X Y : SSet.{u}} {f g : SSetHom X Y} (h : ∀ n x, f.app n x = g.app n x) :
    f = g := by
  cases f with
  | mk fa fn =>
    cases g with
    | mk ga gn =>
      have e : fa = ga := funext fun n => funext fun x => h n x
      subst e
      rfl

theorem pext {α β : Type u} {p q : α × β} (h1 : p.1 = q.1) (h2 : p.2 = q.2) : p = q := by
  cases p
  cases q
  simp only at h1 h2
  subst h1
  subst h2
  rfl

def OmZ : SSet.{u} where
  obj m := ULift.{u} (∀ k, MonoMap k m → Prop)
  map β S := ⟨fun k α => S.down k (MonoMap.comp β α)⟩
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

def chi {X Y : SSet.{u}} (f : SSetHom X Y) : SSetHom Y OmZ.{u} where
  app _ y := ⟨fun k α => ∃ x, f.app k x = Y.map α y⟩
  natural α y := by
    show ULift.up (fun k β => ∃ x, f.app k x = Y.map β (Y.map α y)) =
      ULift.up (fun k β => ∃ x, f.app k x = Y.map (MonoMap.comp α β) y)
    simp only [Y.map_comp]

def tru {Y : SSet.{u}} : SSetHom Y OmZ.{u} := ⟨fun _ _ => ⟨fun _ _ => True⟩, fun _ _ => rfl⟩

def Simp (n : Nat) : SSet.{u} where
  obj m := ULift.{u} (MonoMap m n)
  map α a := ⟨MonoMap.comp a.down α⟩
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

def yon {n : Nat} (X : SSet.{u}) (x : X.obj n) : SSetHom (Simp.{u} n) X where
  app _ a := X.map a.down x
  natural α a := X.map_comp a.down α x

theorem epi_iff {X Y : SSet.{u}} (f : SSetHom X Y) :
    IsEpi SSetCat f ↔ ∀ (n : Nat) (y : Y.obj n), ∃ x : X.obj n, f.app n x = y := by
  constructor
  · intro he n y
    have h : chi f = tru := he (chi f) tru (sh_ext fun k x => by
      show ULift.up (fun j α => ∃ x', f.app j x' = Y.map α (f.app k x)) = ULift.up (fun _ _ => True)
      congr 1
      funext j α
      exact propext ⟨fun _ => trivial, fun _ => ⟨X.map α x, f.natural α x⟩⟩)
    have h3 : (∃ x, f.app n x = Y.map (MonoMap.id n) y) = True :=
      congrArg (fun g : SSetHom Y OmZ => (g.app n y).down n (MonoMap.id n)) h
    obtain ⟨x, hx⟩ := cast h3.symm True.intro
    exact ⟨x, hx.trans (Y.map_id n y)⟩
  · intro hs Z g₁ g₂ he
    apply sh_ext
    intro n y
    obtain ⟨x, rfl⟩ := hs n y
    exact congrArg (fun m : SSetHom X Z => m.app n x) he

theorem epi_pb {X Y Z P : SSet.{u}} {f : SSetHom X Y} {g : SSetHom Z Y} {p₁ : SSetHom P X}
    {p₂ : SSetHom P Z} (hf : ∀ n y, ∃ x, f.app n x = y) (h : IsPullback SSetCat f g p₁ p₂) :
    ∀ n z, ∃ p, p₂.app n p = z := by
  intro n z
  obtain ⟨x, hx⟩ := hf n (g.app n z)
  obtain ⟨u, ⟨_, hu2⟩, _⟩ := h.2 (yon X x) (yon Z z) (sh_ext fun m a => by
    show f.app m (X.map a.down x) = g.app m (Z.map a.down z)
    rw [f.natural, g.natural, hx])
  refine ⟨u.app n ⟨MonoMap.id n⟩, ?_⟩
  have := congrArg (fun m : SSetHom (Simp n) Z => m.app n ⟨MonoMap.id n⟩) hu2
  exact this.trans (Z.map_id n z)

def epiPre : SingletonPretop SSetCat.{u} where
  Cov f := IsEpi SSetCat f
  iso_mem f hf := (epi_iff f).mpr (by
    obtain ⟨g, _, h2⟩ := hf
    intro n y
    exact ⟨g.app n y, congrArg (fun m : SSetHom _ _ => m.app n y) h2⟩)
  comp_mem hf hg := (epi_iff _).mpr (fun n z => by
    obtain ⟨y, rfl⟩ := (epi_iff _).mp hg n z
    obtain ⟨x, rfl⟩ := (epi_iff _).mp hf n y
    exact ⟨x, rfl⟩)
  pullback_mem hf hpb := (epi_iff _).mpr (epi_pb ((epi_iff _).mp hf) hpb)

theorem effective {X Y Z : SSet.{u}} (f : SSetHom X Y) (hs : ∀ n y, ∃ x, f.app n x = y)
    (h : SSetHom X Z)
    (hk : SSetCat.comp h (ssetKernelP1 f) = SSetCat.comp h (ssetKernelP2 f)) :
    ∃ g : SSetHom Y Z, SSetCat.comp g f = h ∧
      ∀ g' : SSetHom Y Z, SSetCat.comp g' f = h → g' = g := by
  have key : ∀ n x x', f.app n x = f.app n x' → h.app n x = h.app n x' := fun n x x' e =>
    congrArg (fun m : SSetHom (ssetKernelObj f) Z => m.app n ⟨(x, x'), e⟩) hk
  let g : SSetHom Y Z := {
    app := fun n y => h.app n (Classical.choose (hs n y))
    natural := fun {m n} α y => by
      show h.app m (Classical.choose (hs m (Y.map α y))) =
        Z.map α (h.app n (Classical.choose (hs n y)))
      rw [← h.natural]
      apply key
      rw [Classical.choose_spec (hs m (Y.map α y)), f.natural, Classical.choose_spec (hs n y)] }
  refine ⟨g, sh_ext fun n x => ?_, fun g' hg' => sh_ext fun n y => ?_⟩
  · show h.app n (Classical.choose (hs n (f.app n x))) = h.app n x
    exact key _ _ _ (Classical.choose_spec (hs n _))
  · obtain ⟨x, rfl⟩ := hs n y
    show g'.app n (f.app n x) = h.app n (Classical.choose (hs n (f.app n x)))
    rw [show g'.app n (f.app n x) = h.app n x from
      congrArg (fun m : SSetHom X Z => m.app n x) hg']
    exact key _ _ _ (Classical.choose_spec (hs n _)).symm

theorem subcan_iff (P : SingletonPretop SSetCat.{u}) :
    IsSubcanonical P ↔ ∀ {X Y : SSet.{u}} (f : SSetHom X Y), P.Cov f → IsEpi SSetCat f := by
  constructor
  · intro hP X Y f hf Z g₁ g₂ he
    obtain ⟨g, _, hg⟩ := hP f hf (SSetCat.comp g₁ f) (sh_ext fun n p => congrArg (g₁.app n) p.2)
    exact (hg g₁ rfl).trans (hg g₂ he.symm).symm
  · intro hP X Y Z f hf h hk
    exact effective f ((epi_iff f).mp (hP f hf)) h hk

def ssetSnd (B F : SSet.{u}) : SSetHom (ssetProd B F) F := ⟨fun _ p => p.2, fun _ _ => rfl⟩

theorem sset_isProduct (B F : SSet.{u}) : IsProduct SSetCat (ssetFst B F) (ssetSnd B F) := by
  intro W q₁ q₂
  refine ⟨⟨fun n w => (q₁.app n w, q₂.app n w), fun α w => ?_⟩,
    ⟨sh_ext fun _ _ => rfl, sh_ext fun _ _ => rfl⟩, fun u' hu' => sh_ext fun n w => ?_⟩
  · show (q₁.app _ (W.map α w), q₂.app _ (W.map α w)) = (B.map α (q₁.app _ w), F.map α (q₂.app _ w))
    rw [q₁.natural, q₂.natural]
  · have e1 := congrArg (fun m : SSetHom W B => m.app n w) hu'.1
    have e2 := congrArg (fun m : SSetHom W F => m.app n w) hu'.2
    exact pext e1 e2

end OMA.P_mo_65405

open OMA.P_mo_65405

theorem OMA.solution : type_of% @OMA.S_mo_65405.main := by
  refine ⟨fun R hR J => ⟨pbPretop R hR J, fun _ => Iff.rfl⟩,
    ⟨⟨openPre, fun _ => Iff.rfl⟩, ⟨splitPre, fun _ => Iff.rfl⟩, ⟨lhPre, fun _ => Iff.rfl⟩,
      fun _ hf => ⟨lh_open hf, lh_split hf⟩, ex1, ex2⟩,
    ⟨epi_iff, ⟨epiPre, fun _ => Iff.rfl⟩, subcan_iff⟩, fun R hR => ?_⟩
  refine ⟨pbPretop R hR openPre, pbPretop R hR splitPre, pbPretop R hR lhPre,
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, ?_, ?_, ?_⟩
  · intro X Y f hf
    obtain ⟨s, hs⟩ := hf
    show IsLocallySplit (R.map f)
    intro y
    have e : TopCat.comp (R.map f) (R.map s) = TopCat.id (R.obj Y) := by
      rw [← R.map_comp, hs, R.map_id]
    exact ⟨fun _ => True, (R.obj Y).isOpen_univ, trivial, TopCat.comp (R.map s) (incl _ _),
      fun v => congrArg (fun m : ContMap _ _ => m.toFun v.1) e⟩
  · intro hP hne B F hF
    obtain ⟨c0⟩ := hne F hF
    exact prod_proj (hP (sset_isProduct B F)) c0
  · intro hRef
    have key : ∀ {X Y : SSet} (f : SSetHom X Y),
        (∀ y, ∃ x, (R.map f).toFun x = y) → IsEpi SSetCat f :=
      fun f h => (epi_iff f).mpr (hRef f h)
    refine ⟨(subcan_iff _).mpr fun f hf => key f (show IsOpenSurj (R.map f) from hf).1, (subcan_iff _).mpr fun f hf => key f ?_⟩
    intro y
    obtain ⟨V, _, hy, s, hs⟩ := (show IsLocallySplit (R.map f) from hf) y
    exact ⟨_, hs ⟨y, hy⟩⟩
