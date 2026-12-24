import OMAStatements.S_mo_388691
import Mathlib
-- Credit: @pankajarm

namespace OMA.P388691
open OMA.S_mo_388691

theorem hom_ext {S : Pomonoid} {X Y : PoAct S} {f g : PoActHom X Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

theorem id_apply {S : Pomonoid} {X : PoAct S} (x) : (poActId X).toFun x = x := rfl

theorem comp_apply {S : Pomonoid} {X Y Z : PoAct S} (g : PoActHom Y Z) (f : PoActHom X Y) (x) :
    (poActComp g f).toFun x = g.toFun (f.toFun x) := rfl

structure MData (S T : Pomonoid) where
  e : S.Carrier
  u : S.Carrier
  v : S.Carrier
  idem : S.mul e e = e
  full : S.mul (S.mul u e) v = S.one
  φ : T.Carrier → S.Carrier
  ψ : S.Carrier → T.Carrier
  φ_one : φ T.one = e
  φ_mul : ∀ a b, φ (T.mul a b) = S.mul (φ a) (φ b)
  φ_le : ∀ {a b}, T.le a b → S.le (φ a) (φ b)
  ψ_le : ∀ {a b}, S.le a b → T.le (ψ a) (ψ b)
  φψ : ∀ s, φ (ψ s) = S.mul (S.mul e s) e
  ψφ : ∀ t, ψ (φ t) = t

variable {S T : Pomonoid} (D : MData S T)

theorem idem' (x) : S.mul D.e (S.mul D.e x) = S.mul D.e x := by
  rw [← S.mul_assoc, D.idem]

theorem full' (x) : S.mul D.u (S.mul D.e (S.mul D.v x)) = x := by
  rw [← S.mul_assoc, ← S.mul_assoc, D.full, S.one_mul]

theorem φeq (t) : D.φ t = S.mul (S.mul D.e (D.φ t)) D.e := by
  have := D.φψ (D.φ t); rwa [D.ψφ] at this

theorem φe (t) : S.mul (D.φ t) D.e = D.φ t := by
  calc S.mul (D.φ t) D.e = S.mul (S.mul (S.mul D.e (D.φ t)) D.e) D.e := by rw [← φeq]
    _ = S.mul (S.mul D.e (D.φ t)) D.e := by rw [S.mul_assoc _ D.e D.e, D.idem]
    _ = D.φ t := (φeq D t).symm

theorem eφ (t) : S.mul D.e (D.φ t) = D.φ t := by
  calc S.mul D.e (D.φ t) = S.mul D.e (S.mul (S.mul D.e (D.φ t)) D.e) := by rw [← φeq]
    _ = S.mul (S.mul D.e (D.φ t)) D.e := by
        rw [← S.mul_assoc, ← S.mul_assoc, D.idem]
    _ = D.φ t := (φeq D t).symm

theorem φe' (t x) : S.mul (D.φ t) (S.mul D.e x) = S.mul (D.φ t) x := by
  rw [← S.mul_assoc, φe]

theorem eφ' (t x) : S.mul D.e (S.mul (D.φ t) x) = S.mul (D.φ t) x := by
  rw [← S.mul_assoc, eφ]

def Fobj (X : PoAct S) : PoAct T where
  Carrier := {x : X.Carrier // X.act x D.e = x}
  le a b := X.le a.1 b.1
  act a t := ⟨X.act a.1 (D.φ t), by rw [X.act_mul, φe]⟩
  le_refl a := X.le_refl a.1
  le_trans h1 h2 := X.le_trans h1 h2
  le_antisymm h1 h2 := Subtype.ext (X.le_antisymm h1 h2)
  act_one a := Subtype.ext (by simp only [D.φ_one]; exact a.2)
  act_mul a s t := Subtype.ext (by simp only [X.act_mul, D.φ_mul])
  act_le h1 h2 := X.act_le h1 (D.φ_le h2)

def Fmap {X Y : PoAct S} (g : PoActHom X Y) : PoActHom (Fobj D X) (Fobj D Y) where
  toFun x := ⟨g.toFun x.1, by rw [← g.map_act, x.2]⟩
  map_le h := g.map_le h
  map_act x s := Subtype.ext (g.map_act x.1 (D.φ s))

def Ffun : PoActFunctor S T where
  obj := Fobj D
  map := Fmap D
  map_id _ := hom_ext (fun _ => rfl)
  map_comp _ _ := hom_ext (fun _ => rfl)

structure GElt (Y : PoAct T) where
  f : S.Carrier → Y.Carrier
  inv : ∀ a, f (S.mul a D.e) = f a
  mono : ∀ {a b}, S.le a b → Y.le (f a) (f b)
  equiv : ∀ a t, f (S.mul a (D.φ t)) = Y.act (f a) t

theorem GElt.ext' {Y : PoAct T} {x y : GElt D Y} (h : ∀ a, x.f a = y.f a) : x = y := by
  cases x; cases y; congr; funext a; exact h a

def Gobj (Y : PoAct T) : PoAct S where
  Carrier := GElt D Y
  le x y := ∀ a, Y.le (x.f a) (y.f a)
  act x s := ⟨fun a => x.f (S.mul s a), fun a => by rw [← S.mul_assoc, x.inv],
    fun h => x.mono (S.mul_le_mul (S.le_refl s) h),
    fun a t => by rw [← S.mul_assoc, x.equiv]⟩
  le_refl x a := Y.le_refl _
  le_trans h1 h2 a := Y.le_trans (h1 a) (h2 a)
  le_antisymm h1 h2 := GElt.ext' D (fun a => Y.le_antisymm (h1 a) (h2 a))
  act_one x := GElt.ext' D (fun a => by simp only [S.one_mul])
  act_mul x s t := GElt.ext' D (fun a => by simp only [S.mul_assoc])
  act_le {x1 x2 s1 s2} h1 h2 a := Y.le_trans (h1 (S.mul s1 a)) (x2.mono (S.mul_le_mul h2 (S.le_refl a)))

def Gmap {X Y : PoAct T} (g : PoActHom X Y) : PoActHom (Gobj D X) (Gobj D Y) where
  toFun x := ⟨fun a => g.toFun (x.f a), fun a => by rw [x.inv],
    fun h => g.map_le (x.mono h), fun a t => by rw [x.equiv, g.map_act]⟩
  map_le h a := g.map_le (h a)
  map_act x s := rfl

def Gfun : PoActFunctor T S where
  obj := Gobj D
  map := Gmap D
  map_id _ := hom_ext (fun _ => rfl)
  map_comp _ _ := hom_ext (fun _ => rfl)

theorem full'' : S.mul D.u (S.mul D.e D.v) = S.one := by
  rw [← S.mul_assoc, D.full]

theorem φ_inj {x y : T.Carrier} (h : D.φ x = D.φ y) : x = y := by
  rw [← D.ψφ x, ← D.ψφ y, h]

theorem ψ_e_right (a) : D.ψ (S.mul a D.e) = D.ψ a := by
  apply φ_inj D; simp only [D.φψ, D.φ_mul, D.φ_one, S.mul_assoc, D.idem, φe, eφ, φe', eφ', idem']

theorem ψ_e_left (a) : D.ψ (S.mul D.e a) = D.ψ a := by
  apply φ_inj D; simp only [D.φψ, D.φ_mul, D.φ_one, S.mul_assoc, D.idem, φe, eφ, φe', eφ', idem']

theorem ψ_mul_right (a t) : D.ψ (S.mul a (D.φ t)) = T.mul (D.ψ a) t := by
  apply φ_inj D; simp only [D.φψ, D.φ_mul, D.φ_one, S.mul_assoc, D.idem, φe, eφ, φe', eφ', idem']

theorem ψ_mul_left (a t) : D.ψ (S.mul (D.φ t) a) = T.mul t (D.ψ a) := by
  apply φ_inj D; simp only [D.φψ, D.φ_mul, D.φ_one, S.mul_assoc, D.idem, φe, eφ, φe', eφ', idem']

theorem ψ_e : D.ψ D.e = T.one := by
  apply φ_inj D; simp only [D.φψ, D.φ_mul, D.φ_one, S.mul_assoc, D.idem, φe, eφ, φe', eφ', idem']

def unitHom (X : PoAct S) : PoActHom X (Gobj D (Fobj D X)) where
  toFun x := ⟨fun a => ⟨X.act x (S.mul a D.e), by rw [X.act_mul, S.mul_assoc, D.idem]⟩,
    fun a => Subtype.ext (by simp only [S.mul_assoc, D.idem]),
    fun h => X.act_le (X.le_refl x) (S.mul_le_mul h (S.le_refl D.e)),
    fun a t => Subtype.ext (by
      show X.act x (S.mul (S.mul a (D.φ t)) D.e) = X.act (X.act x (S.mul a D.e)) (D.φ t)
      rw [X.act_mul, S.mul_assoc, φe, S.mul_assoc, eφ])⟩
  map_le h a := X.act_le h (S.le_refl _)
  map_act x s := GElt.ext' D (fun a => Subtype.ext (by
      show X.act (X.act x s) (S.mul a D.e) = X.act x (S.mul (S.mul s a) D.e)
      rw [X.act_mul, S.mul_assoc]))

theorem key_unit (s) : S.mul s (S.mul D.u D.e) =
    S.mul (S.mul D.u D.e) (D.φ (D.ψ (S.mul D.v (S.mul s D.u)))) := by
  rw [D.φψ]; simp only [S.mul_assoc]; rw [idem', full']

theorem key_unit2 (a) : S.mul a D.e =
    S.mul (S.mul D.u D.e) (D.φ (D.ψ (S.mul D.v a))) := by
  rw [D.φψ]; simp only [S.mul_assoc]; rw [idem', full']

def unitInv (X : PoAct S) : PoActHom (Gobj D (Fobj D X)) X where
  toFun g := X.act (g.f (S.mul D.u D.e)).1 D.v
  map_le h := X.act_le (h _) (S.le_refl _)
  map_act g s := by
    show X.act (g.f (S.mul s (S.mul D.u D.e))).1 D.v = X.act (X.act (g.f (S.mul D.u D.e)).1 D.v) s
    rw [key_unit, g.equiv]
    show X.act (X.act (g.f (S.mul D.u D.e)).1 _) D.v = _
    have hy := (g.f (S.mul D.u D.e)).2
    rw [D.φψ, X.act_mul, X.act_mul]
    simp only [S.mul_assoc, full'', S.mul_one]
    conv_rhs => rw [← hy]
    rw [X.act_mul]

def unitIso (X : PoAct S) : PoActIso X (Gobj D (Fobj D X)) where
  hom := unitHom D X
  inv := unitInv D X
  inv_hom := hom_ext (fun x => by
    show X.act (X.act x (S.mul (S.mul D.u D.e) D.e)) D.v = x
    rw [X.act_mul]; simp only [S.mul_assoc, full'', D.idem]; rw [X.act_one])
  hom_inv := hom_ext (fun g => GElt.ext' D (fun a => Subtype.ext (by
    show X.act (X.act (g.f (S.mul D.u D.e)).1 D.v) (S.mul a D.e) = (g.f a).1
    conv_rhs => rw [← g.inv a, key_unit2 D a, g.equiv]
    show _ = X.act (g.f (S.mul D.u D.e)).1 _
    have hy := (g.f (S.mul D.u D.e)).2
    rw [D.φψ, X.act_mul]
    simp only [S.mul_assoc, idem', D.idem]
    conv_lhs => rw [← hy]
    rw [X.act_mul])))

def counitHom (Y : PoAct T) : PoActHom (Fobj D (Gobj D Y)) Y where
  toFun g := g.1.f D.e
  map_le h := h D.e
  map_act g t := by
    show g.1.f (S.mul (D.φ t) D.e) = Y.act (g.1.f D.e) t
    rw [← g.1.equiv, φe, eφ]

def counitInv (Y : PoAct T) : PoActHom Y (Fobj D (Gobj D Y)) where
  toFun y := ⟨⟨fun a => Y.act y (D.ψ a), fun a => by rw [ψ_e_right],
    fun h => Y.act_le (Y.le_refl y) (D.ψ_le h),
    fun a t => by rw [Y.act_mul, ψ_mul_right]⟩,
    GElt.ext' D (fun a => by
      show Y.act y (D.ψ (S.mul D.e a)) = Y.act y (D.ψ a)
      rw [ψ_e_left])⟩
  map_le h a := Y.act_le h (T.le_refl _)
  map_act y t := Subtype.ext (GElt.ext' D (fun a => by
    show Y.act (Y.act y t) (D.ψ a) = Y.act y (D.ψ (S.mul (D.φ t) a))
    rw [Y.act_mul, ψ_mul_left]))

def counitIso (Y : PoAct T) : PoActIso (Fobj D (Gobj D Y)) Y where
  hom := counitHom D Y
  inv := counitInv D Y
  inv_hom := hom_ext (fun g => Subtype.ext (GElt.ext' D (fun a => by
    show Y.act (g.1.f D.e) (D.ψ a) = g.1.f a
    rw [← g.1.equiv, D.φψ]
    simp only [S.mul_assoc, D.idem, idem']
    rw [← S.mul_assoc, g.1.inv]
    exact congrArg (fun z => GElt.f z a) g.2)))
  hom_inv := hom_ext (fun y => by
    show Y.act y (D.ψ D.e) = y
    rw [ψ_e, Y.act_one])

def theEquiv : PoActEquiv S T where
  toFun := Ffun D
  invFun := Gfun D
  unit := unitIso D
  unit_nat f := hom_ext (fun x => GElt.ext' D (fun a => Subtype.ext (f.map_act x (S.mul a D.e)).symm))
  counit := counitIso D
  counit_nat g := hom_ext (fun x => rfl)

def cornerData (S : Pomonoid) (m : MoritaIdempotent S) :
    MData S (cornerPomonoid S m.e m.idem) where
  e := m.e
  u := m.u
  v := m.v
  idem := m.idem
  full := m.full
  φ c := c.1
  ψ s := ⟨S.mul (S.mul m.e s) m.e, by rw [← S.mul_assoc, ← S.mul_assoc, m.idem],
    by rw [S.mul_assoc _ m.e m.e, m.idem]⟩
  φ_one := rfl
  φ_mul _ _ := rfl
  φ_le h := h
  ψ_le h := S.mul_le_mul (S.mul_le_mul (S.le_refl _) h) (S.le_refl _)
  φψ _ := rfl
  ψφ c := Subtype.ext (by
    show S.mul (S.mul m.e c.1) m.e = c.1
    rw [c.2.1, c.2.2])

theorem part1 (S : Pomonoid) (m : MoritaIdempotent S) :
    Nonempty (PoActEquiv S (cornerPomonoid S m.e m.idem)) :=
  ⟨theEquiv (cornerData S m)⟩

def isoOf (D : MData S T) : PomonoidIso T (cornerPomonoid S D.e D.idem) where
  toHom := ⟨fun t => ⟨D.φ t, eφ D t, φe D t⟩, Subtype.ext D.φ_one,
    fun a b => Subtype.ext (D.φ_mul a b), fun h => D.φ_le h⟩
  invHom := ⟨fun c => D.ψ c.1, ψ_e D, fun a b => by
      apply φ_inj D
      show D.φ (D.ψ (S.mul a.1 b.1)) = D.φ (T.mul (D.ψ a.1) (D.ψ b.1))
      rw [D.φ_mul, D.φψ, D.φψ, D.φψ, a.2.1, a.2.2, b.2.1, b.2.2, ← S.mul_assoc D.e, a.2.1,
        S.mul_assoc, b.2.2],
    fun h => D.ψ_le h⟩
  left_inv t := D.ψφ t
  right_inv c := Subtype.ext (by
    show D.φ (D.ψ c.1) = c.1
    rw [D.φψ, c.2.1, c.2.2])

def ctxData {S T : Pomonoid} (C : SurjectiveMoritaContext S T) : MData S T where
  e := C.mu C.q0 C.p0
  u := C.mu C.q1 C.p0
  v := C.mu C.q0 C.p1
  idem := by
    rw [← C.mu_rAct, ← C.assoc_P, C.tau_surj, C.lActP_one]
  full := by
    rw [← C.mu_rAct, ← C.assoc_P, C.tau_surj, C.lActP_one, ← C.mu_rAct, ← C.assoc_P,
      C.tau_surj, C.lActP_one, C.mu_surj]
  φ t := C.mu (C.rActQ C.q0 t) C.p0
  ψ s := C.tau (C.rActP C.p0 s) C.q0
  φ_one := by rw [C.rActQ_one]
  φ_mul a b := by
    symm
    rw [← C.mu_rAct, ← C.assoc_P, C.tau_rAct, C.tau_surj, T.one_mul, ← C.mu_bal, C.rActQ_mul]
  φ_le h := C.mu_le (C.rActQ_le (C.leQ_refl _) h) (C.leP_refl _)
  ψ_le h := C.tau_le (C.rActP_le (C.leP_refl _) h) (C.leQ_refl _)
  φψ s := by
    rw [C.mu_bal, C.assoc_P, C.rActP_mul, C.mu_rAct, S.mul_assoc]
  ψφ t := by
    rw [← C.assoc_P, C.tau_rAct, C.tau_surj, T.one_mul, C.tau_lAct, C.tau_surj, T.mul_one]

theorem part2 (S T : Pomonoid) (hC : Nonempty (SurjectiveMoritaContext S T)) :
    ∃ m : MoritaIdempotent S,
      Nonempty (PomonoidIso T (cornerPomonoid S m.e m.idem)) ∧ Nonempty (PoActEquiv S T) := by
  obtain ⟨C⟩ := hC
  exact ⟨⟨(ctxData C).e, (ctxData C).u, (ctxData C).v, (ctxData C).idem, (ctxData C).full⟩,
    ⟨isoOf (ctxData C)⟩, ⟨theEquiv (ctxData C)⟩⟩

def EndN : Pomonoid where
  Carrier := {f : ℕ → ℕ // Monotone f}
  one := ⟨id, monotone_id⟩
  mul f g := ⟨f.1 ∘ g.1, f.2.comp g.2⟩
  le f g := ∀ n, f.1 n ≤ g.1 n
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl
  le_refl _ _ := le_refl _
  le_trans h1 h2 n := le_trans (h1 n) (h2 n)
  le_antisymm h1 h2 := Subtype.ext (funext (fun n => le_antisymm (h1 n) (h2 n)))
  mul_le_mul {x1 x2 y1 y2} h1 h2 n := le_trans (x1.2 (h2 n)) (h1 _)

def endM : MoritaIdempotent EndN where
  e := ⟨fun n => 2 * (n / 2), fun a b h => by dsimp only; omega⟩
  u := ⟨fun n => n / 2, fun a b h => by dsimp only; omega⟩
  v := ⟨fun n => 2 * n, fun a b h => by dsimp only; omega⟩
  idem := Subtype.ext (funext (fun n => by
    show 2 * (2 * (n / 2) / 2) = 2 * (n / 2)
    omega))
  full := Subtype.ext (funext (fun n => by
    show 2 * (2 * n / 2) / 2 = n
    omega))

theorem part3 : ∃ (S : Pomonoid) (m : MoritaIdempotent S),
      m.e ≠ S.one ∧
      (∃ a b : S.Carrier, S.le a b ∧ a ≠ b) ∧
      Nonempty (PoActEquiv S (cornerPomonoid S m.e m.idem)) := by
  refine ⟨EndN, endM, ?_, ?_, part1 EndN endM⟩
  · intro h
    have := congrArg (fun f : EndN.Carrier => f.1 1) h
    simp [endM, EndN] at this
  · refine ⟨⟨fun _ => 0, monotone_const⟩, EndN.one, fun n => Nat.zero_le _, ?_⟩
    intro h
    have := congrArg (fun f : EndN.Carrier => f.1 1) h
    simp [EndN] at this

def BP : Pomonoid where
  Carrier := Bool
  one := true
  mul a b := a && b
  le a b := a = b
  one_mul _ := Bool.true_and _
  mul_one _ := Bool.and_true _
  mul_assoc a b c := Bool.and_assoc a b c
  le_refl _ := rfl
  le_trans h1 h2 := h1.trans h2
  le_antisymm h1 _ := h1
  mul_le_mul h1 h2 := by rw [h1, h2]

abbrev CP : Pomonoid := cornerPomonoid BP false rfl

theorem CP_one (s : CP.Carrier) : s = CP.one := by
  apply Subtype.ext
  have := s.2.1
  show s.1 = false
  exact this.symm

theorem actC (Y : PoAct CP) (y : Y.Carrier) (s : CP.Carrier) : Y.act y s = y := by
  rw [CP_one s, Y.act_one]

def oneC : PoAct CP where
  Carrier := Unit
  le _ _ := True
  act _ _ := ()
  le_refl _ := trivial
  le_trans _ _ := trivial
  le_antisymm _ _ := rfl
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_le _ _ := trivial

def ptC (Y : PoAct CP) (y : Y.Carrier) : PoActHom oneC Y where
  toFun _ := y
  map_le _ := Y.le_refl y
  map_act _ s := (actC Y y s).symm

def AB : PoAct BP where
  Carrier := Bool
  le a b := a = b
  act x s := x && s
  le_refl _ := rfl
  le_trans h1 h2 := h1.trans h2
  le_antisymm h1 _ := h1
  act_one _ := Bool.and_true _
  act_mul a b c := Bool.and_assoc a b c
  act_le h1 h2 := by rw [h1, h2]

def constF : PoActHom AB AB where
  toFun _ := false
  map_le _ := rfl
  map_act _ _ := rfl

theorem appEq {S : Pomonoid} {X Y : PoAct S} {f g : PoActHom X Y} (h : f = g) (x) :
    f.toFun x = g.toFun x := by rw [h]

theorem F_faithful {S T : Pomonoid} (E : PoActEquiv S T) {X Y : PoAct S}
    (f g : PoActHom X Y) (h : E.toFun.map f = E.toFun.map g) : f = g := by
  apply hom_ext; intro x
  have h1 := appEq (E.unit_nat f) x
  have h2 := appEq (E.unit_nat g) x
  simp only [comp_apply] at h1 h2
  rw [h] at h1
  have h3 : (E.unit Y).hom.toFun (f.toFun x) = (E.unit Y).hom.toFun (g.toFun x) := by
    rw [h1, h2]
  have h4 := congrArg (E.unit Y).inv.toFun h3
  have i1 := appEq (E.unit Y).inv_hom (f.toFun x)
  have i2 := appEq (E.unit Y).inv_hom (g.toFun x)
  simp only [comp_apply] at i1 i2
  rw [i1, i2] at h4
  exact h4

theorem G_faithful {S T : Pomonoid} (E : PoActEquiv S T) {X Y : PoAct T}
    (f g : PoActHom X Y) (h : E.invFun.map f = E.invFun.map g) : f = g := by
  apply hom_ext; intro x
  have h1 := appEq (E.counit_nat f) ((E.counit X).inv.toFun x)
  have h2 := appEq (E.counit_nat g) ((E.counit X).inv.toFun x)
  simp only [comp_apply] at h1 h2
  rw [h] at h1
  have i1 := appEq (E.counit X).hom_inv x
  simp only [comp_apply, id_apply] at i1 h1 h2
  rw [i1] at h1 h2
  rw [← h1, ← h2]

theorem part4 : ∃ (S : Pomonoid) (e : S.Carrier) (hidem : S.mul e e = e),
      e ≠ S.one ∧
      (∀ u v : S.Carrier, S.mul (S.mul u e) v ≠ S.one) ∧
      ¬ Nonempty (PoActEquiv S (cornerPomonoid S e hidem)) := by
  refine ⟨BP, false, rfl, Bool.false_ne_true, ?_, ?_⟩
  · intro u v h
    cases u <;> cases v <;> exact Bool.false_ne_true h
  · rintro ⟨E⟩
    -- uniqueness of maps into Z
    have uniq : ∀ (a b : PoActHom AB (E.invFun.obj oneC)), a = b := by
      intro a b
      apply F_faithful E
      apply hom_ext; intro w
      have i1 := appEq (E.counit oneC).inv_hom ((E.toFun.map a).toFun w)
      have i2 := appEq (E.counit oneC).inv_hom ((E.toFun.map b).toFun w)
      simp only [comp_apply, id_apply] at i1 i2
      rw [← i1, ← i2]
      rfl
    have fixZ : ∀ z : (E.invFun.obj oneC).Carrier, (E.invFun.obj oneC).act z (false : BP.Carrier) = z := by
      intro z
      let m1 : PoActHom AB (E.invFun.obj oneC) := ⟨fun x => (E.invFun.obj oneC).act z x, fun h => by rw [h]; exact (E.invFun.obj oneC).le_refl _,
        fun x s => ((E.invFun.obj oneC).act_mul z x s).symm⟩
      let m2 : PoActHom AB (E.invFun.obj oneC) := ⟨fun _ => (E.invFun.obj oneC).act z (false : BP.Carrier), fun _ => (E.invFun.obj oneC).le_refl _,
        fun x s => ((E.invFun.obj oneC).act_mul z (false : BP.Carrier) s).symm⟩
      have := appEq (uniq m1 m2) true
      change (E.invFun.obj oneC).act z true = (E.invFun.obj oneC).act z (false : BP.Carrier) at this
      rw [← this]; exact (E.invFun.obj oneC).act_one z
    have hne : E.toFun.map (poActId AB) ≠ E.toFun.map constF := by
      intro h
      have := appEq (F_faithful E _ _ h) true
      exact Bool.noConfusion this
    have : ∃ y, (E.toFun.map (poActId AB)).toFun y ≠ (E.toFun.map constF).toFun y := by
      by_contra hc
      push Not at hc
      exact hne (hom_ext hc)
    obtain ⟨y, hy⟩ := this
    let p := ptC (E.toFun.obj AB) y
    have hne2 : E.invFun.map (poActComp (E.toFun.map (poActId AB)) p) ≠
        E.invFun.map (poActComp (E.toFun.map constF) p) := by
      intro h
      exact hy (appEq (G_faithful E _ _ h) ())
    rw [E.invFun.map_comp, E.invFun.map_comp] at hne2
    have : ∃ z, (E.invFun.map (E.toFun.map (poActId AB))).toFun ((E.invFun.map p).toFun z) ≠
        (E.invFun.map (E.toFun.map constF)).toFun ((E.invFun.map p).toFun z) := by
      by_contra hc
      push Not at hc
      exact hne2 (hom_ext hc)
    obtain ⟨z, hz⟩ := this
    set w := (E.invFun.map p).toFun z with hw
    let r := (E.unit AB).inv.toFun w
    have hwr : (E.unit AB).hom.toFun r = w := appEq (E.unit AB).hom_inv w
    have n1 := appEq (E.unit_nat (poActId AB)) r
    have n2 := appEq (E.unit_nat constF) r
    simp only [comp_apply] at n1 n2
    rw [hwr] at n1 n2
    rw [← n1, ← n2] at hz
    have hr : r = false := by
      have e1 : (E.unit AB).inv.toFun ((E.invFun.map p).toFun ((E.invFun.obj oneC).act z (false : BP.Carrier))) = r := by
        rw [fixZ z]
      rw [← e1]
      exact ((congrArg (E.unit AB).inv.toFun ((E.invFun.map p).map_act z false)).trans
        ((E.unit AB).inv.map_act _ false)).trans (Bool.and_false _)
    apply hz
    rw [hr]
    rfl

end OMA.P388691

theorem OMA.solution : type_of% @OMA.S_mo_388691.main :=
  ⟨OMA.P388691.part1, OMA.P388691.part2, OMA.P388691.part3, OMA.P388691.part4⟩
