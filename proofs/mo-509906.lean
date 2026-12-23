import OMAStatements.S_mo_509906

open OMA.S_mo_509906

namespace OMA.P_mo_509906

theorem smap_ext {A B : SimpSet} {f g : SimpMap A B} (h0 : f.f0 = g.f0) (h1 : f.f1 = g.f1)
    (h2 : f.f2 = g.f2) : f = g := by
  cases f; cases g; cases h0; cases h1; cases h2; rfl

theorem tmap_ext {X Y : Tuple2Simp} {f g : Tuple2Map X Y} (h0 : f.m0 = g.m0) (h1 : f.m1 = g.m1)
    (h2 : f.m2 = g.m2) : f = g := by
  cases f; cases g; cases h0; cases h1; cases h2; rfl

theorem const_d1 {B : SimpSet} (hB : IsConstSimp B) (e : B.S1) : B.d1 e = B.d0 e := by
  have h := hB.1 e
  rw [← h, B.d1_s0, B.d0_s0]

theorem const_s11 {B : SimpSet} (hB : IsConstSimp B) (y : B.S0) :
    B.s11 (B.s0 y) = B.s10 (B.s0 y) := by
  have h := hB.2 (B.s11 (B.s0 y))
  simp only [B.d20_s11, B.d0_s0] at h
  exact h.symm

theorem from_const_f1 {T : Type} {B : SimpSet} (φ : SimpMap (constSimp T) B) (x : T) :
    φ.f1 x = B.s0 (φ.f0 x) := (φ.comm_s0 x).symm

theorem from_const_f2 {T : Type} {B : SimpSet} (φ : SimpMap (constSimp T) B) (x : T) :
    φ.f2 x = B.s10 (B.s0 (φ.f0 x)) := by
  rw [← from_const_f1]; exact (φ.comm_s10 x).symm

theorem from_const_ext {T : Type} {B : SimpSet} {φ ψ : SimpMap (constSimp T) B}
    (h : ∀ x, φ.f0 x = ψ.f0 x) : φ = ψ :=
  smap_ext (funext h)
    (funext fun x => (from_const_f1 φ x).trans ((congrArg B.s0 (h x)).trans (from_const_f1 ψ x).symm))
    (funext fun x => (from_const_f2 φ x).trans
      ((congrArg (fun y => B.s10 (B.s0 y)) (h x)).trans (from_const_f2 ψ x).symm))

theorem to_const_f1 {A B : SimpSet} (hB : IsConstSimp B) (φ : SimpMap A B) (e : A.S1) :
    φ.f1 e = B.s0 (φ.f0 (A.d0 e)) := by
  have h := hB.1 (φ.f1 e)
  rw [φ.comm_d0] at h; exact h.symm

theorem to_const_f2 {A B : SimpSet} (hB : IsConstSimp B) (φ : SimpMap A B) (t : A.S2) :
    φ.f2 t = B.s10 (B.s0 (φ.f0 (A.d0 (A.d20 t)))) := by
  have h := hB.2 (φ.f2 t)
  rw [φ.comm_d20, φ.comm_d0] at h; exact h.symm

def fromConst {T : Type} (B : SimpSet) (hB : IsConstSimp B) (h : T → B.S0) :
    SimpMap (constSimp T) B where
  f0 := h
  f1 x := B.s0 (h x)
  f2 x := B.s10 (B.s0 (h x))
  comm_d0 _ := B.d0_s0 _
  comm_d1 _ := B.d1_s0 _
  comm_s0 _ := rfl
  comm_d20 _ := B.d20_s10 _
  comm_d21 _ := B.d21_s10 _
  comm_d22 _ := by rw [B.d22_s10, B.d1_s0]; rfl
  comm_s10 _ := rfl
  comm_s11 _ := const_s11 hB _

theorem const_constSimp (T : Type) : IsConstSimp (constSimp T) := ⟨fun _ => rfl, fun _ => rfl⟩

/-! sub-objects -/

structure SubData (A : SimpSet) where
  P0 : A.S0 → Prop
  P1 : A.S1 → Prop
  P2 : A.S2 → Prop
  c_d0 : ∀ e, P1 e → P0 (A.d0 e)
  c_d1 : ∀ e, P1 e → P0 (A.d1 e)
  c_s0 : ∀ x, P0 x → P1 (A.s0 x)
  c_d20 : ∀ t, P2 t → P1 (A.d20 t)
  c_d21 : ∀ t, P2 t → P1 (A.d21 t)
  c_d22 : ∀ t, P2 t → P1 (A.d22 t)
  c_s10 : ∀ e, P1 e → P2 (A.s10 e)
  c_s11 : ∀ e, P1 e → P2 (A.s11 e)

def subS (A : SimpSet) (D : SubData A) : SimpSet where
  S0 := {x // D.P0 x}
  S1 := {e // D.P1 e}
  S2 := {t // D.P2 t}
  d0 e := ⟨A.d0 e.1, D.c_d0 _ e.2⟩
  d1 e := ⟨A.d1 e.1, D.c_d1 _ e.2⟩
  s0 x := ⟨A.s0 x.1, D.c_s0 _ x.2⟩
  d20 t := ⟨A.d20 t.1, D.c_d20 _ t.2⟩
  d21 t := ⟨A.d21 t.1, D.c_d21 _ t.2⟩
  d22 t := ⟨A.d22 t.1, D.c_d22 _ t.2⟩
  s10 e := ⟨A.s10 e.1, D.c_s10 _ e.2⟩
  s11 e := ⟨A.s11 e.1, D.c_s11 _ e.2⟩
  d0_s0 _ := Subtype.ext (A.d0_s0 _)
  d1_s0 _ := Subtype.ext (A.d1_s0 _)
  d0_d22_eq_d1_d20 _ := Subtype.ext (A.d0_d22_eq_d1_d20 _)
  d1_d21_eq_d1_d22 _ := Subtype.ext (A.d1_d21_eq_d1_d22 _)
  d0_d21_eq_d0_d20 _ := Subtype.ext (A.d0_d21_eq_d0_d20 _)
  d20_s10 _ := Subtype.ext (A.d20_s10 _)
  d21_s10 _ := Subtype.ext (A.d21_s10 _)
  d22_s10 _ := Subtype.ext (A.d22_s10 _)
  d20_s11 _ := Subtype.ext (A.d20_s11 _)
  d21_s11 _ := Subtype.ext (A.d21_s11 _)
  d22_s11 _ := Subtype.ext (A.d22_s11 _)

def subIncl (A : SimpSet) (D : SubData A) : SimpMap (subS A D) A where
  f0 x := x.1
  f1 e := e.1
  f2 t := t.1
  comm_d0 _ := rfl
  comm_d1 _ := rfl
  comm_s0 _ := rfl
  comm_d20 _ := rfl
  comm_d21 _ := rfl
  comm_d22 _ := rfl
  comm_s10 _ := rfl
  comm_s11 _ := rfl

def subMap {A B : SimpSet} (D : SubData A) (E : SubData B) (φ : SimpMap A B)
    (p0 : ∀ x, D.P0 x → E.P0 (φ.f0 x)) (p1 : ∀ x, D.P1 x → E.P1 (φ.f1 x))
    (p2 : ∀ x, D.P2 x → E.P2 (φ.f2 x)) : SimpMap (subS A D) (subS B E) where
  f0 x := ⟨φ.f0 x.1, p0 _ x.2⟩
  f1 x := ⟨φ.f1 x.1, p1 _ x.2⟩
  f2 x := ⟨φ.f2 x.1, p2 _ x.2⟩
  comm_d0 _ := Subtype.ext (φ.comm_d0 _)
  comm_d1 _ := Subtype.ext (φ.comm_d1 _)
  comm_s0 _ := Subtype.ext (φ.comm_s0 _)
  comm_d20 _ := Subtype.ext (φ.comm_d20 _)
  comm_d21 _ := Subtype.ext (φ.comm_d21 _)
  comm_d22 _ := Subtype.ext (φ.comm_d22 _)
  comm_s10 _ := Subtype.ext (φ.comm_s10 _)
  comm_s11 _ := Subtype.ext (φ.comm_s11 _)

def coRestr {A B : SimpSet} (E : SubData B) (φ : SimpMap A B)
    (p0 : ∀ x, E.P0 (φ.f0 x)) (p1 : ∀ x, E.P1 (φ.f1 x))
    (p2 : ∀ x, E.P2 (φ.f2 x)) : SimpMap A (subS B E) where
  f0 x := ⟨φ.f0 x, p0 x⟩
  f1 x := ⟨φ.f1 x, p1 x⟩
  f2 x := ⟨φ.f2 x, p2 x⟩
  comm_d0 _ := Subtype.ext (φ.comm_d0 _)
  comm_d1 _ := Subtype.ext (φ.comm_d1 _)
  comm_s0 _ := Subtype.ext (φ.comm_s0 _)
  comm_d20 _ := Subtype.ext (φ.comm_d20 _)
  comm_d21 _ := Subtype.ext (φ.comm_d21 _)
  comm_d22 _ := Subtype.ext (φ.comm_d22 _)
  comm_s10 _ := Subtype.ext (φ.comm_s10 _)
  comm_s11 _ := Subtype.ext (φ.comm_s11 _)

theorem segal_subS {A : SimpSet} (D : SubData A) (hA : IsSegalSimp A)
    (lift : ∀ t : A.S2, D.P1 (A.d22 t) → D.P1 (A.d20 t) → D.P2 t) : IsSegalSimp (subS A D) := by
  constructor
  · intro t t' h
    apply Subtype.ext
    apply hA.1
    have h1 := congrArg (fun p => p.1.1.1) h
    have h2 := congrArg (fun p => p.1.2.1) h
    exact Subtype.ext (Prod.ext h1 h2)
  · rintro ⟨⟨e1, e2⟩, h⟩
    obtain ⟨t, ht⟩ := hA.2 ⟨(e1.1, e2.1), congrArg Subtype.val h⟩
    have h1 : A.d22 t = e1.1 := congrArg (fun p => p.1.1) ht
    have h2 : A.d20 t = e2.1 := congrArg (fun p => p.1.2) ht
    refine ⟨⟨t, lift t (by rw [h1]; exact e1.2) (by rw [h2]; exact e2.2)⟩, ?_⟩
    apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
    · exact h1
    · exact h2

/-! the core (maximal constant sub-object) -/

def G0 (A : SimpSet) (x : A.S0) : Prop := A.s11 (A.s0 x) = A.s10 (A.s0 x)
def G1 (A : SimpSet) (e : A.S1) : Prop := ∃ x, G0 A x ∧ A.s0 x = e
def G2 (A : SimpSet) (t : A.S2) : Prop := ∃ x, G0 A x ∧ A.s10 (A.s0 x) = t

theorem G_d0 {A : SimpSet} {e : A.S1} (h : G1 A e) : G0 A (A.d0 e) := by
  obtain ⟨x, hx, rfl⟩ := h; rw [A.d0_s0]; exact hx
theorem G_d1 {A : SimpSet} {e : A.S1} (h : G1 A e) : G0 A (A.d1 e) := by
  obtain ⟨x, hx, rfl⟩ := h; rw [A.d1_s0]; exact hx
theorem G_s0 {A : SimpSet} {x : A.S0} (h : G0 A x) : G1 A (A.s0 x) := ⟨x, h, rfl⟩
theorem G_d20 {A : SimpSet} {t : A.S2} (h : G2 A t) : G1 A (A.d20 t) := by
  obtain ⟨x, hx, rfl⟩ := h; exact ⟨x, hx, (A.d20_s10 _).symm⟩
theorem G_d21 {A : SimpSet} {t : A.S2} (h : G2 A t) : G1 A (A.d21 t) := by
  obtain ⟨x, hx, rfl⟩ := h; exact ⟨x, hx, (A.d21_s10 _).symm⟩
theorem G_d22 {A : SimpSet} {t : A.S2} (h : G2 A t) : G1 A (A.d22 t) := by
  obtain ⟨x, hx, rfl⟩ := h; exact ⟨x, hx, by rw [A.d22_s10, A.d1_s0]⟩
theorem G_s10 {A : SimpSet} {e : A.S1} (h : G1 A e) : G2 A (A.s10 e) := by
  obtain ⟨x, hx, rfl⟩ := h; exact ⟨x, hx, rfl⟩
theorem G_s11 {A : SimpSet} {e : A.S1} (h : G1 A e) : G2 A (A.s11 e) := by
  obtain ⟨x, hx, rfl⟩ := h; exact ⟨x, hx, hx.symm⟩

theorem G0_map {A B : SimpSet} (hB : IsConstSimp B) (φ : SimpMap B A) (y : B.S0) :
    G0 A (φ.f0 y) := by
  unfold G0; rw [φ.comm_s0, φ.comm_s11, φ.comm_s10, const_s11 hB]
theorem G1_map {A B : SimpSet} (hB : IsConstSimp B) (φ : SimpMap B A) (e : B.S1) :
    G1 A (φ.f1 e) := ⟨φ.f0 (B.d0 e), G0_map hB φ _, by rw [φ.comm_s0, hB.1]⟩
theorem G2_map {A B : SimpSet} (hB : IsConstSimp B) (φ : SimpMap B A) (t : B.S2) :
    G2 A (φ.f2 t) := ⟨φ.f0 (B.d0 (B.d20 t)), G0_map hB φ _, by rw [φ.comm_s0, φ.comm_s10, hB.2]⟩

theorem G_lift {A : SimpSet} (hA : IsSegalSimp A) {t : A.S2} (h22 : G1 A (A.d22 t))
    (h20 : G1 A (A.d20 t)) : G2 A t := by
  obtain ⟨x, hx, h1⟩ := h22
  obtain ⟨y, hy, h2⟩ := h20
  have hxy : x = y := by
    have := A.d0_d22_eq_d1_d20 t
    rw [← h1, ← h2, A.d0_s0, A.d1_s0] at this; exact this
  subst hxy
  refine ⟨x, hx, hA.1 _ _ ?_⟩
  apply Subtype.ext; apply Prod.ext
  · show A.d22 (A.s10 (A.s0 x)) = A.d22 t
    rw [A.d22_s10, A.d1_s0, h1]
  · show A.d20 (A.s10 (A.s0 x)) = A.d20 t
    rw [A.d20_s10, h2]

def coreD (A : SimpSet) : SubData A where
  P0 := G0 A
  P1 := G1 A
  P2 := G2 A
  c_d0 _ h := G_d0 h
  c_d1 _ h := G_d1 h
  c_s0 _ h := G_s0 h
  c_d20 _ h := G_d20 h
  c_d21 _ h := G_d21 h
  c_d22 _ h := G_d22 h
  c_s10 _ h := G_s10 h
  c_s11 _ h := G_s11 h

theorem core_const (A : SimpSet) : IsConstSimp (subS A (coreD A)) := by
  constructor
  · rintro ⟨e, x, hx, rfl⟩
    exact Subtype.ext (show A.s0 (A.d0 (A.s0 x)) = A.s0 x by rw [A.d0_s0])
  · rintro ⟨t, x, hx, rfl⟩
    exact Subtype.ext (show A.s10 (A.s0 (A.d0 (A.d20 (A.s10 (A.s0 x))))) = A.s10 (A.s0 x) by
      rw [A.d20_s10, A.d0_s0])


def D1 (X : Tuple2Simp) : SubData X.X1 where
  P0 e := G0 X.X0 (X.hd0.f0 e) ∧ G0 X.X0 (X.hd1.f0 e)
  P1 e := G1 X.X0 (X.hd0.f1 e) ∧ G1 X.X0 (X.hd1.f1 e)
  P2 e := G2 X.X0 (X.hd0.f2 e) ∧ G2 X.X0 (X.hd1.f2 e)
  c_d0 _ h := ⟨by rw [← X.hd0.comm_d0]; exact G_d0 h.1, by rw [← X.hd1.comm_d0]; exact G_d0 h.2⟩
  c_d1 _ h := ⟨by rw [← X.hd0.comm_d1]; exact G_d1 h.1, by rw [← X.hd1.comm_d1]; exact G_d1 h.2⟩
  c_s0 _ h := ⟨by rw [← X.hd0.comm_s0]; exact G_s0 h.1, by rw [← X.hd1.comm_s0]; exact G_s0 h.2⟩
  c_d20 _ h := ⟨by rw [← X.hd0.comm_d20]; exact G_d20 h.1, by rw [← X.hd1.comm_d20]; exact G_d20 h.2⟩
  c_d21 _ h := ⟨by rw [← X.hd0.comm_d21]; exact G_d21 h.1, by rw [← X.hd1.comm_d21]; exact G_d21 h.2⟩
  c_d22 _ h := ⟨by rw [← X.hd0.comm_d22]; exact G_d22 h.1, by rw [← X.hd1.comm_d22]; exact G_d22 h.2⟩
  c_s10 _ h := ⟨by rw [← X.hd0.comm_s10]; exact G_s10 h.1, by rw [← X.hd1.comm_s10]; exact G_s10 h.2⟩
  c_s11 _ h := ⟨by rw [← X.hd0.comm_s11]; exact G_s11 h.1, by rw [← X.hd1.comm_s11]; exact G_s11 h.2⟩

def D2 (X : Tuple2Simp) : SubData X.X2 where
  P0 t := G0 X.X0 (X.hd1.f0 (X.hd22.f0 t)) ∧ G0 X.X0 (X.hd0.f0 (X.hd22.f0 t)) ∧ G0 X.X0 (X.hd0.f0 (X.hd20.f0 t))
  P1 t := G1 X.X0 (X.hd1.f1 (X.hd22.f1 t)) ∧ G1 X.X0 (X.hd0.f1 (X.hd22.f1 t)) ∧ G1 X.X0 (X.hd0.f1 (X.hd20.f1 t))
  P2 t := G2 X.X0 (X.hd1.f2 (X.hd22.f2 t)) ∧ G2 X.X0 (X.hd0.f2 (X.hd22.f2 t)) ∧ G2 X.X0 (X.hd0.f2 (X.hd20.f2 t))
  c_d0 _ h := ⟨by rw [← X.hd22.comm_d0, ← X.hd1.comm_d0]; exact G_d0 h.1, by rw [← X.hd22.comm_d0, ← X.hd0.comm_d0]; exact G_d0 h.2.1, by rw [← X.hd20.comm_d0, ← X.hd0.comm_d0]; exact G_d0 h.2.2⟩
  c_d1 _ h := ⟨by rw [← X.hd22.comm_d1, ← X.hd1.comm_d1]; exact G_d1 h.1, by rw [← X.hd22.comm_d1, ← X.hd0.comm_d1]; exact G_d1 h.2.1, by rw [← X.hd20.comm_d1, ← X.hd0.comm_d1]; exact G_d1 h.2.2⟩
  c_s0 _ h := ⟨by rw [← X.hd22.comm_s0, ← X.hd1.comm_s0]; exact G_s0 h.1, by rw [← X.hd22.comm_s0, ← X.hd0.comm_s0]; exact G_s0 h.2.1, by rw [← X.hd20.comm_s0, ← X.hd0.comm_s0]; exact G_s0 h.2.2⟩
  c_d20 _ h := ⟨by rw [← X.hd22.comm_d20, ← X.hd1.comm_d20]; exact G_d20 h.1, by rw [← X.hd22.comm_d20, ← X.hd0.comm_d20]; exact G_d20 h.2.1, by rw [← X.hd20.comm_d20, ← X.hd0.comm_d20]; exact G_d20 h.2.2⟩
  c_d21 _ h := ⟨by rw [← X.hd22.comm_d21, ← X.hd1.comm_d21]; exact G_d21 h.1, by rw [← X.hd22.comm_d21, ← X.hd0.comm_d21]; exact G_d21 h.2.1, by rw [← X.hd20.comm_d21, ← X.hd0.comm_d21]; exact G_d21 h.2.2⟩
  c_d22 _ h := ⟨by rw [← X.hd22.comm_d22, ← X.hd1.comm_d22]; exact G_d22 h.1, by rw [← X.hd22.comm_d22, ← X.hd0.comm_d22]; exact G_d22 h.2.1, by rw [← X.hd20.comm_d22, ← X.hd0.comm_d22]; exact G_d22 h.2.2⟩
  c_s10 _ h := ⟨by rw [← X.hd22.comm_s10, ← X.hd1.comm_s10]; exact G_s10 h.1, by rw [← X.hd22.comm_s10, ← X.hd0.comm_s10]; exact G_s10 h.2.1, by rw [← X.hd20.comm_s10, ← X.hd0.comm_s10]; exact G_s10 h.2.2⟩
  c_s11 _ h := ⟨by rw [← X.hd22.comm_s11, ← X.hd1.comm_s11]; exact G_s11 h.1, by rw [← X.hd22.comm_s11, ← X.hd0.comm_s11]; exact G_s11 h.2.1, by rw [← X.hd20.comm_s11, ← X.hd0.comm_s11]; exact G_s11 h.2.2⟩

def RX (X : Tuple2Simp) : Tuple2Simp where
  X0 := subS X.X0 (coreD X.X0)
  X1 := subS X.X1 (D1 X)
  X2 := subS X.X2 (D2 X)
  hd0 := subMap _ _ X.hd0 (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)
  hd1 := subMap _ _ X.hd1 (fun _ h => h.2) (fun _ h => h.2) (fun _ h => h.2)
  hs0 := subMap _ _ X.hs0 (fun _ h => ⟨by rw [X.hd0_hs0_0]; exact h, by rw [X.hd1_hs0_0]; exact h⟩) (fun _ h => ⟨by rw [X.hd0_hs0_1]; exact h, by rw [X.hd1_hs0_1]; exact h⟩) (fun _ h => ⟨by rw [X.hd0_hs0_2]; exact h, by rw [X.hd1_hs0_2]; exact h⟩)
  hd20 := subMap _ _ X.hd20 (fun _ h => ⟨h.2.2, by rw [← X.hd0_hd22_0]; exact h.2.1⟩) (fun _ h => ⟨h.2.2, by rw [← X.hd0_hd22_1]; exact h.2.1⟩) (fun _ h => ⟨h.2.2, by rw [← X.hd0_hd22_2]; exact h.2.1⟩)
  hd21 := subMap _ _ X.hd21 (fun _ h => ⟨by rw [X.hd0_hd21_0]; exact h.2.2, by rw [X.hd1_hd21_0]; exact h.1⟩) (fun _ h => ⟨by rw [X.hd0_hd21_1]; exact h.2.2, by rw [X.hd1_hd21_1]; exact h.1⟩) (fun _ h => ⟨by rw [X.hd0_hd21_2]; exact h.2.2, by rw [X.hd1_hd21_2]; exact h.1⟩)
  hd22 := subMap _ _ X.hd22 (fun _ h => ⟨h.2.1, h.1⟩) (fun _ h => ⟨h.2.1, h.1⟩) (fun _ h => ⟨h.2.1, h.1⟩)
  hs10 := subMap _ _ X.hs10 (fun _ h => ⟨by rw [X.hd22_hs10_0, X.hd1_hs0_0]; exact h.2, by rw [X.hd22_hs10_0, X.hd0_hs0_0]; exact h.2, by rw [X.hd20_hs10_0]; exact h.1⟩) (fun _ h => ⟨by rw [X.hd22_hs10_1, X.hd1_hs0_1]; exact h.2, by rw [X.hd22_hs10_1, X.hd0_hs0_1]; exact h.2, by rw [X.hd20_hs10_1]; exact h.1⟩) (fun _ h => ⟨by rw [X.hd22_hs10_2, X.hd1_hs0_2]; exact h.2, by rw [X.hd22_hs10_2, X.hd0_hs0_2]; exact h.2, by rw [X.hd20_hs10_2]; exact h.1⟩)
  hs11 := subMap _ _ X.hs11 (fun _ h => ⟨by rw [X.hd22_hs11_0]; exact h.2, by rw [X.hd22_hs11_0]; exact h.1, by rw [X.hd20_hs11_0, X.hd0_hs0_0]; exact h.1⟩) (fun _ h => ⟨by rw [X.hd22_hs11_1]; exact h.2, by rw [X.hd22_hs11_1]; exact h.1, by rw [X.hd20_hs11_1, X.hd0_hs0_1]; exact h.1⟩) (fun _ h => ⟨by rw [X.hd22_hs11_2]; exact h.2, by rw [X.hd22_hs11_2]; exact h.1, by rw [X.hd20_hs11_2, X.hd0_hs0_2]; exact h.1⟩)
  hd0_hs0_0 _ := Subtype.ext (X.hd0_hs0_0 _)
  hd0_hs0_1 _ := Subtype.ext (X.hd0_hs0_1 _)
  hd0_hs0_2 _ := Subtype.ext (X.hd0_hs0_2 _)
  hd1_hs0_0 _ := Subtype.ext (X.hd1_hs0_0 _)
  hd1_hs0_1 _ := Subtype.ext (X.hd1_hs0_1 _)
  hd1_hs0_2 _ := Subtype.ext (X.hd1_hs0_2 _)
  hd0_hd22_0 _ := Subtype.ext (X.hd0_hd22_0 _)
  hd0_hd22_1 _ := Subtype.ext (X.hd0_hd22_1 _)
  hd0_hd22_2 _ := Subtype.ext (X.hd0_hd22_2 _)
  hd1_hd21_0 _ := Subtype.ext (X.hd1_hd21_0 _)
  hd1_hd21_1 _ := Subtype.ext (X.hd1_hd21_1 _)
  hd1_hd21_2 _ := Subtype.ext (X.hd1_hd21_2 _)
  hd0_hd21_0 _ := Subtype.ext (X.hd0_hd21_0 _)
  hd0_hd21_1 _ := Subtype.ext (X.hd0_hd21_1 _)
  hd0_hd21_2 _ := Subtype.ext (X.hd0_hd21_2 _)
  hd20_hs10_0 _ := Subtype.ext (X.hd20_hs10_0 _)
  hd20_hs10_1 _ := Subtype.ext (X.hd20_hs10_1 _)
  hd20_hs10_2 _ := Subtype.ext (X.hd20_hs10_2 _)
  hd21_hs10_0 _ := Subtype.ext (X.hd21_hs10_0 _)
  hd21_hs10_1 _ := Subtype.ext (X.hd21_hs10_1 _)
  hd21_hs10_2 _ := Subtype.ext (X.hd21_hs10_2 _)
  hd22_hs10_0 _ := Subtype.ext (X.hd22_hs10_0 _)
  hd22_hs10_1 _ := Subtype.ext (X.hd22_hs10_1 _)
  hd22_hs10_2 _ := Subtype.ext (X.hd22_hs10_2 _)
  hd20_hs11_0 _ := Subtype.ext (X.hd20_hs11_0 _)
  hd20_hs11_1 _ := Subtype.ext (X.hd20_hs11_1 _)
  hd20_hs11_2 _ := Subtype.ext (X.hd20_hs11_2 _)
  hd21_hs11_0 _ := Subtype.ext (X.hd21_hs11_0 _)
  hd21_hs11_1 _ := Subtype.ext (X.hd21_hs11_1 _)
  hd21_hs11_2 _ := Subtype.ext (X.hd21_hs11_2 _)
  hd22_hs11_0 _ := Subtype.ext (X.hd22_hs11_0 _)
  hd22_hs11_1 _ := Subtype.ext (X.hd22_hs11_1 _)
  hd22_hs11_2 _ := Subtype.ext (X.hd22_hs11_2 _)

def epsR (X : Tuple2Simp) : Tuple2Map (RX X) X where
  m0 := subIncl _ _
  m1 := subIncl _ _
  m2 := subIncl _ _
  comm_hd0_0 _ := rfl
  comm_hd0_1 _ := rfl
  comm_hd0_2 _ := rfl
  comm_hd1_0 _ := rfl
  comm_hd1_1 _ := rfl
  comm_hd1_2 _ := rfl
  comm_hs0_0 _ := rfl
  comm_hs0_1 _ := rfl
  comm_hs0_2 _ := rfl
  comm_hd20_0 _ := rfl
  comm_hd20_1 _ := rfl
  comm_hd20_2 _ := rfl
  comm_hd21_0 _ := rfl
  comm_hd21_1 _ := rfl
  comm_hd21_2 _ := rfl
  comm_hd22_0 _ := rfl
  comm_hd22_1 _ := rfl
  comm_hd22_2 _ := rfl
  comm_hs10_0 _ := rfl
  comm_hs10_1 _ := rfl
  comm_hs10_2 _ := rfl
  comm_hs11_0 _ := rfl
  comm_hs11_1 _ := rfl
  comm_hs11_2 _ := rfl

theorem RX_segal (X : Tuple2Simp) (hX : IsTuple2Segal X) : IsTuple2Segal (RX X) := by
  obtain ⟨h0, h1, h2, k0, k1, k2⟩ := hX
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact segal_subS _ h0 (fun t a b => G_lift h0 a b)
  · refine segal_subS _ h1 (fun t a b => ⟨G_lift h0 ?_ ?_, G_lift h0 ?_ ?_⟩)
    · rw [X.hd0.comm_d22]; exact a.1
    · rw [X.hd0.comm_d20]; exact b.1
    · rw [X.hd1.comm_d22]; exact a.2
    · rw [X.hd1.comm_d20]; exact b.2
  · refine segal_subS _ h2 (fun t a b => ⟨G_lift h0 ?_ ?_, G_lift h0 ?_ ?_, G_lift h0 ?_ ?_⟩)
    · rw [X.hd1.comm_d22, X.hd22.comm_d22]; exact a.1
    · rw [X.hd1.comm_d20, X.hd22.comm_d20]; exact b.1
    · rw [X.hd0.comm_d22, X.hd22.comm_d22]; exact a.2.1
    · rw [X.hd0.comm_d20, X.hd22.comm_d20]; exact b.2.1
    · rw [X.hd0.comm_d22, X.hd20.comm_d22]; exact a.2.2
    · rw [X.hd0.comm_d20, X.hd20.comm_d20]; exact b.2.2
  · constructor
    · intro t t' h
      apply Subtype.ext; apply k0.1
      exact Subtype.ext (Prod.ext (congrArg (fun p => p.1.1.1) h) (congrArg (fun p => p.1.2.1) h))
    · rintro ⟨⟨a, b⟩, h⟩
      obtain ⟨t, ht⟩ := k0.2 ⟨(a.1, b.1), congrArg Subtype.val h⟩
      have e1 : X.hd22.f0 t = a.1 := congrArg (fun p => p.1.1) ht
      have e2 : X.hd20.f0 t = b.1 := congrArg (fun p => p.1.2) ht
      refine ⟨⟨t, ?_, ?_, ?_⟩, ?_⟩
      · rw [e1]; exact a.2.2
      · rw [e1]; exact a.2.1
      · rw [e2]; exact b.2.1
      · apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
        · exact e1
        · exact e2
  · constructor
    · intro t t' h
      apply Subtype.ext; apply k1.1
      exact Subtype.ext (Prod.ext (congrArg (fun p => p.1.1.1) h) (congrArg (fun p => p.1.2.1) h))
    · rintro ⟨⟨a, b⟩, h⟩
      obtain ⟨t, ht⟩ := k1.2 ⟨(a.1, b.1), congrArg Subtype.val h⟩
      have e1 : X.hd22.f1 t = a.1 := congrArg (fun p => p.1.1) ht
      have e2 : X.hd20.f1 t = b.1 := congrArg (fun p => p.1.2) ht
      refine ⟨⟨t, ?_, ?_, ?_⟩, ?_⟩
      · rw [e1]; exact a.2.2
      · rw [e1]; exact a.2.1
      · rw [e2]; exact b.2.1
      · apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
        · exact e1
        · exact e2
  · constructor
    · intro t t' h
      apply Subtype.ext; apply k2.1
      exact Subtype.ext (Prod.ext (congrArg (fun p => p.1.1.1) h) (congrArg (fun p => p.1.2.1) h))
    · rintro ⟨⟨a, b⟩, h⟩
      obtain ⟨t, ht⟩ := k2.2 ⟨(a.1, b.1), congrArg Subtype.val h⟩
      have e1 : X.hd22.f2 t = a.1 := congrArg (fun p => p.1.1) ht
      have e2 : X.hd20.f2 t = b.1 := congrArg (fun p => p.1.2) ht
      refine ⟨⟨t, ?_, ?_, ?_⟩, ?_⟩
      · rw [e1]; exact a.2.2
      · rw [e1]; exact a.2.1
      · rw [e2]; exact b.2.1
      · apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
        · exact e1
        · exact e2

def liftR (Y X : Tuple2Simp) (hY : IsFold2 Y) (f : Tuple2Map Y X) : Tuple2Map Y (RX X) where
  m0 := coRestr _ f.m0 (G0_map hY f.m0) (G1_map hY f.m0) (G2_map hY f.m0)
  m1 := coRestr _ f.m1 (fun x => ⟨by rw [f.comm_hd0_0]; exact G0_map hY f.m0 _, by rw [f.comm_hd1_0]; exact G0_map hY f.m0 _⟩) (fun x => ⟨by rw [f.comm_hd0_1]; exact G1_map hY f.m0 _, by rw [f.comm_hd1_1]; exact G1_map hY f.m0 _⟩) (fun x => ⟨by rw [f.comm_hd0_2]; exact G2_map hY f.m0 _, by rw [f.comm_hd1_2]; exact G2_map hY f.m0 _⟩)
  m2 := coRestr _ f.m2 (fun x => ⟨by rw [f.comm_hd22_0, f.comm_hd1_0]; exact G0_map hY f.m0 _, by rw [f.comm_hd22_0, f.comm_hd0_0]; exact G0_map hY f.m0 _, by rw [f.comm_hd20_0, f.comm_hd0_0]; exact G0_map hY f.m0 _⟩) (fun x => ⟨by rw [f.comm_hd22_1, f.comm_hd1_1]; exact G1_map hY f.m0 _, by rw [f.comm_hd22_1, f.comm_hd0_1]; exact G1_map hY f.m0 _, by rw [f.comm_hd20_1, f.comm_hd0_1]; exact G1_map hY f.m0 _⟩) (fun x => ⟨by rw [f.comm_hd22_2, f.comm_hd1_2]; exact G2_map hY f.m0 _, by rw [f.comm_hd22_2, f.comm_hd0_2]; exact G2_map hY f.m0 _, by rw [f.comm_hd20_2, f.comm_hd0_2]; exact G2_map hY f.m0 _⟩)
  comm_hd0_0 _ := Subtype.ext (f.comm_hd0_0 _)
  comm_hd0_1 _ := Subtype.ext (f.comm_hd0_1 _)
  comm_hd0_2 _ := Subtype.ext (f.comm_hd0_2 _)
  comm_hd1_0 _ := Subtype.ext (f.comm_hd1_0 _)
  comm_hd1_1 _ := Subtype.ext (f.comm_hd1_1 _)
  comm_hd1_2 _ := Subtype.ext (f.comm_hd1_2 _)
  comm_hs0_0 _ := Subtype.ext (f.comm_hs0_0 _)
  comm_hs0_1 _ := Subtype.ext (f.comm_hs0_1 _)
  comm_hs0_2 _ := Subtype.ext (f.comm_hs0_2 _)
  comm_hd20_0 _ := Subtype.ext (f.comm_hd20_0 _)
  comm_hd20_1 _ := Subtype.ext (f.comm_hd20_1 _)
  comm_hd20_2 _ := Subtype.ext (f.comm_hd20_2 _)
  comm_hd21_0 _ := Subtype.ext (f.comm_hd21_0 _)
  comm_hd21_1 _ := Subtype.ext (f.comm_hd21_1 _)
  comm_hd21_2 _ := Subtype.ext (f.comm_hd21_2 _)
  comm_hd22_0 _ := Subtype.ext (f.comm_hd22_0 _)
  comm_hd22_1 _ := Subtype.ext (f.comm_hd22_1 _)
  comm_hd22_2 _ := Subtype.ext (f.comm_hd22_2 _)
  comm_hs10_0 _ := Subtype.ext (f.comm_hs10_0 _)
  comm_hs10_1 _ := Subtype.ext (f.comm_hs10_1 _)
  comm_hs10_2 _ := Subtype.ext (f.comm_hs10_2 _)
  comm_hs11_0 _ := Subtype.ext (f.comm_hs11_0 _)
  comm_hs11_1 _ := Subtype.ext (f.comm_hs11_1 _)
  comm_hs11_2 _ := Subtype.ext (f.comm_hs11_2 _)

theorem pillar1 : ∃ (R : Tuple2Simp → Tuple2Simp) (ε : ∀ X, Tuple2Map (R X) X),
      (∀ X, IsFold2 (R X)) ∧
      (∀ X, IsTuple2Segal X → IsTuple2Segal (R X)) ∧
      (∀ (Y X : Tuple2Simp), IsFold2 Y → ∀ f : Tuple2Map Y X,
        ∃ g : Tuple2Map Y (R X),
          Tuple2Map.comp (ε X) g = f ∧
          ∀ g' : Tuple2Map Y (R X), Tuple2Map.comp (ε X) g' = f → g' = g) := by
  refine ⟨RX, epsR, fun X => core_const X.X0, RX_segal, ?_⟩
  intro Y X hY f
  refine ⟨liftR Y X hY f, rfl, ?_⟩
  intro g' hg'
  subst hg'
  apply tmap_ext <;> apply smap_ext <;> funext x <;> rfl


/-! Pillar 2: the pre-Segal left adjoint -/

def cls0 (A : SimpSet) (x : A.S0) : Pi0 A := Quot.mk _ x
def cls1 (A : SimpSet) (e : A.S1) : Pi0 A := cls0 A (A.d0 e)
def cls2 (A : SimpSet) (t : A.S2) : Pi0 A := cls0 A (A.d0 (A.d20 t))
def dg0 (A : SimpSet) (x : A.S0) : A.S0 := x
def dg1 (A : SimpSet) (x : A.S0) : A.S1 := A.s0 x
def dg2 (A : SimpSet) (x : A.S0) : A.S2 := A.s10 (A.s0 x)
def vx0 (A : SimpSet) (x : A.S0) : A.S0 := x
def vx1 (A : SimpSet) (e : A.S1) : A.S0 := A.d0 e
def vx2 (A : SimpSet) (t : A.S2) : A.S0 := A.d0 (A.d20 t)

theorem inv_d0 (A : SimpSet) (e : A.S1) : cls0 A (A.d0 e) = cls1 A e := rfl
theorem inv_d1 (A : SimpSet) (e : A.S1) : cls0 A (A.d1 e) = cls1 A e := Quot.sound ⟨e, rfl, rfl⟩
theorem inv_s0 (A : SimpSet) (x : A.S0) : cls1 A (A.s0 x) = cls0 A x :=
  congrArg (cls0 A) (A.d0_s0 x)
theorem inv_d20 (A : SimpSet) (t : A.S2) : cls1 A (A.d20 t) = cls2 A t := rfl
theorem inv_d21 (A : SimpSet) (t : A.S2) : cls1 A (A.d21 t) = cls2 A t :=
  congrArg (cls0 A) (A.d0_d21_eq_d0_d20 t)
theorem inv_d22 (A : SimpSet) (t : A.S2) : cls1 A (A.d22 t) = cls2 A t :=
  (congrArg (cls0 A) (A.d0_d22_eq_d1_d20 t)).trans (inv_d1 A (A.d20 t))
theorem inv_s10 (A : SimpSet) (e : A.S1) : cls2 A (A.s10 e) = cls1 A e :=
  congrArg (cls0 A) (congrArg A.d0 (A.d20_s10 e))
theorem inv_s11 (A : SimpSet) (e : A.S1) : cls2 A (A.s11 e) = cls1 A e :=
  congrArg (cls0 A) ((congrArg A.d0 (A.d20_s11 e)).trans (A.d0_s0 _))
theorem inv_dg0 (A : SimpSet) (x : A.S0) : cls0 A (dg0 A x) = cls0 A x := rfl
theorem inv_dg1 (A : SimpSet) (x : A.S0) : cls1 A (dg1 A x) = cls0 A x := inv_s0 A x
theorem inv_dg2 (A : SimpSet) (x : A.S0) : cls2 A (dg2 A x) = cls0 A x :=
  (inv_s10 A _).trans (inv_s0 A x)

def eta0 (A : SimpSet) : SimpMap A (constSimp (Pi0 A)) where
  f0 := cls0 A
  f1 := cls1 A
  f2 := cls2 A
  comm_d0 x := (inv_d0 A x).symm
  comm_d1 x := (inv_d1 A x).symm
  comm_s0 x := (inv_s0 A x).symm
  comm_d20 x := (inv_d20 A x).symm
  comm_d21 x := (inv_d21 A x).symm
  comm_d22 x := (inv_d22 A x).symm
  comm_s10 x := (inv_s10 A x).symm
  comm_s11 x := (inv_s11 A x).symm

def HRel {α β γ : Type} (h : α → β) (u : α → γ) (x y : β) : Prop :=
  ∃ a b, x = h a ∧ y = h b ∧ u a = u b

theorem hrel_map {α α' β β' γ : Type} {h : α → β} {h' : α' → β'} {u : α → γ} {u' : α' → γ}
    (ψ : β → β') (op : α → α') (hc : ∀ a, ψ (h a) = h' (op a)) (hu : ∀ a, u' (op a) = u a)
    {x y : β} (r : HRel h u x y) : HRel h' u' (ψ x) (ψ y) := by
  obtain ⟨a, b, rfl, rfl, hab⟩ := r
  exact ⟨op a, op b, hc a, hc b, by rw [hu, hu, hab]⟩

structure QuotData (B : SimpSet) where
  r0 : B.S0 → B.S0 → Prop
  r1 : B.S1 → B.S1 → Prop
  r2 : B.S2 → B.S2 → Prop
  k_d0 : ∀ x y, r1 x y → (Quot.mk r0 (B.d0 x)) = Quot.mk r0 (B.d0 y)
  k_d1 : ∀ x y, r1 x y → (Quot.mk r0 (B.d1 x)) = Quot.mk r0 (B.d1 y)
  k_s0 : ∀ x y, r0 x y → (Quot.mk r1 (B.s0 x)) = Quot.mk r1 (B.s0 y)
  k_d20 : ∀ x y, r2 x y → (Quot.mk r1 (B.d20 x)) = Quot.mk r1 (B.d20 y)
  k_d21 : ∀ x y, r2 x y → (Quot.mk r1 (B.d21 x)) = Quot.mk r1 (B.d21 y)
  k_d22 : ∀ x y, r2 x y → (Quot.mk r1 (B.d22 x)) = Quot.mk r1 (B.d22 y)
  k_s10 : ∀ x y, r1 x y → (Quot.mk r2 (B.s10 x)) = Quot.mk r2 (B.s10 y)
  k_s11 : ∀ x y, r1 x y → (Quot.mk r2 (B.s11 x)) = Quot.mk r2 (B.s11 y)

def quotS (B : SimpSet) (Q : QuotData B) : SimpSet where
  S0 := Quot Q.r0
  S1 := Quot Q.r1
  S2 := Quot Q.r2
  d0 := Quot.lift (fun x => Quot.mk _ (B.d0 x)) Q.k_d0
  d1 := Quot.lift (fun x => Quot.mk _ (B.d1 x)) Q.k_d1
  s0 := Quot.lift (fun x => Quot.mk _ (B.s0 x)) Q.k_s0
  d20 := Quot.lift (fun x => Quot.mk _ (B.d20 x)) Q.k_d20
  d21 := Quot.lift (fun x => Quot.mk _ (B.d21 x)) Q.k_d21
  d22 := Quot.lift (fun x => Quot.mk _ (B.d22 x)) Q.k_d22
  s10 := Quot.lift (fun x => Quot.mk _ (B.s10 x)) Q.k_s10
  s11 := Quot.lift (fun x => Quot.mk _ (B.s11 x)) Q.k_s11
  d0_s0 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (B.d0_s0 x)
  d1_s0 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (B.d1_s0 x)
  d0_d22_eq_d1_d20 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (B.d0_d22_eq_d1_d20 x)
  d1_d21_eq_d1_d22 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (B.d1_d21_eq_d1_d22 x)
  d0_d21_eq_d0_d20 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (B.d0_d21_eq_d0_d20 x)
  d20_s10 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (B.d20_s10 x)
  d21_s10 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (B.d21_s10 x)
  d22_s10 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (B.d22_s10 x)
  d20_s11 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (B.d20_s11 x)
  d21_s11 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (B.d21_s11 x)
  d22_s11 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (B.d22_s11 x)

def quotPr (B : SimpSet) (Q : QuotData B) : SimpMap B (quotS B Q) where
  f0 := Quot.mk _
  f1 := Quot.mk _
  f2 := Quot.mk _
  comm_d0 _ := rfl
  comm_d1 _ := rfl
  comm_s0 _ := rfl
  comm_d20 _ := rfl
  comm_d21 _ := rfl
  comm_d22 _ := rfl
  comm_s10 _ := rfl
  comm_s11 _ := rfl

def quotMap {B C : SimpSet} (Q : QuotData B) (Q' : QuotData C) (φ : SimpMap B C)
    (k0 : ∀ x y, Q.r0 x y → Quot.mk Q'.r0 (φ.f0 x) = Quot.mk Q'.r0 (φ.f0 y))
    (k1 : ∀ x y, Q.r1 x y → Quot.mk Q'.r1 (φ.f1 x) = Quot.mk Q'.r1 (φ.f1 y))
    (k2 : ∀ x y, Q.r2 x y → Quot.mk Q'.r2 (φ.f2 x) = Quot.mk Q'.r2 (φ.f2 y)) :
    SimpMap (quotS B Q) (quotS C Q') where
  f0 := Quot.lift (fun x => Quot.mk _ (φ.f0 x)) k0
  f1 := Quot.lift (fun x => Quot.mk _ (φ.f1 x)) k1
  f2 := Quot.lift (fun x => Quot.mk _ (φ.f2 x)) k2
  comm_d0 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (φ.comm_d0 x)
  comm_d1 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (φ.comm_d1 x)
  comm_s0 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (φ.comm_s0 x)
  comm_d20 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (φ.comm_d20 x)
  comm_d21 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (φ.comm_d21 x)
  comm_d22 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (φ.comm_d22 x)
  comm_s10 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (φ.comm_s10 x)
  comm_s11 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (φ.comm_s11 x)

def quotLift {B C : SimpSet} (Q : QuotData B) (φ : SimpMap B C)
    (k0 : ∀ x y, Q.r0 x y → φ.f0 x = φ.f0 y)
    (k1 : ∀ x y, Q.r1 x y → φ.f1 x = φ.f1 y)
    (k2 : ∀ x y, Q.r2 x y → φ.f2 x = φ.f2 y) :
    SimpMap (quotS B Q) C where
  f0 := Quot.lift φ.f0 k0
  f1 := Quot.lift φ.f1 k1
  f2 := Quot.lift φ.f2 k2
  comm_d0 q := by induction q using Quot.ind with | mk x => exact φ.comm_d0 x
  comm_d1 q := by induction q using Quot.ind with | mk x => exact φ.comm_d1 x
  comm_s0 q := by induction q using Quot.ind with | mk x => exact φ.comm_s0 x
  comm_d20 q := by induction q using Quot.ind with | mk x => exact φ.comm_d20 x
  comm_d21 q := by induction q using Quot.ind with | mk x => exact φ.comm_d21 x
  comm_d22 q := by induction q using Quot.ind with | mk x => exact φ.comm_d22 x
  comm_s10 q := by induction q using Quot.ind with | mk x => exact φ.comm_s10 x
  comm_s11 q := by induction q using Quot.ind with | mk x => exact φ.comm_s11 x

def Q1 (X : Tuple2Simp) : QuotData X.X1 where
  r0 := HRel X.hs0.f0 (cls0 X.X0)
  r1 := HRel X.hs0.f1 (cls1 X.X0)
  r2 := HRel X.hs0.f2 (cls2 X.X0)
  k_d0 _ _ r := Quot.sound (hrel_map _ X.X0.d0 X.hs0.comm_d0 (inv_d0 X.X0) r)
  k_d1 _ _ r := Quot.sound (hrel_map _ X.X0.d1 X.hs0.comm_d1 (inv_d1 X.X0) r)
  k_s0 _ _ r := Quot.sound (hrel_map _ X.X0.s0 X.hs0.comm_s0 (inv_s0 X.X0) r)
  k_d20 _ _ r := Quot.sound (hrel_map _ X.X0.d20 X.hs0.comm_d20 (inv_d20 X.X0) r)
  k_d21 _ _ r := Quot.sound (hrel_map _ X.X0.d21 X.hs0.comm_d21 (inv_d21 X.X0) r)
  k_d22 _ _ r := Quot.sound (hrel_map _ X.X0.d22 X.hs0.comm_d22 (inv_d22 X.X0) r)
  k_s10 _ _ r := Quot.sound (hrel_map _ X.X0.s10 X.hs0.comm_s10 (inv_s10 X.X0) r)
  k_s11 _ _ r := Quot.sound (hrel_map _ X.X0.s11 X.hs0.comm_s11 (inv_s11 X.X0) r)

def Q2 (X : Tuple2Simp) : QuotData X.X2 where
  r0 x y := HRel (fun a => X.hs10.f0 (X.hs0.f0 a)) (cls0 X.X0) x y ∨ HRel (fun a => X.hs11.f0 (X.hs0.f0 a)) (cls0 X.X0) x y
  r1 x y := HRel (fun a => X.hs10.f1 (X.hs0.f1 a)) (cls1 X.X0) x y ∨ HRel (fun a => X.hs11.f1 (X.hs0.f1 a)) (cls1 X.X0) x y
  r2 x y := HRel (fun a => X.hs10.f2 (X.hs0.f2 a)) (cls2 X.X0) x y ∨ HRel (fun a => X.hs11.f2 (X.hs0.f2 a)) (cls2 X.X0) x y
  k_d0 _ _ r := r.elim (fun r => Quot.sound (Or.inl (hrel_map _ X.X0.d0 (fun a => by rw [X.hs10.comm_d0, X.hs0.comm_d0]) (inv_d0 X.X0) r))) (fun r => Quot.sound (Or.inr (hrel_map _ X.X0.d0 (fun a => by rw [X.hs11.comm_d0, X.hs0.comm_d0]) (inv_d0 X.X0) r)))
  k_d1 _ _ r := r.elim (fun r => Quot.sound (Or.inl (hrel_map _ X.X0.d1 (fun a => by rw [X.hs10.comm_d1, X.hs0.comm_d1]) (inv_d1 X.X0) r))) (fun r => Quot.sound (Or.inr (hrel_map _ X.X0.d1 (fun a => by rw [X.hs11.comm_d1, X.hs0.comm_d1]) (inv_d1 X.X0) r)))
  k_s0 _ _ r := r.elim (fun r => Quot.sound (Or.inl (hrel_map _ X.X0.s0 (fun a => by rw [X.hs10.comm_s0, X.hs0.comm_s0]) (inv_s0 X.X0) r))) (fun r => Quot.sound (Or.inr (hrel_map _ X.X0.s0 (fun a => by rw [X.hs11.comm_s0, X.hs0.comm_s0]) (inv_s0 X.X0) r)))
  k_d20 _ _ r := r.elim (fun r => Quot.sound (Or.inl (hrel_map _ X.X0.d20 (fun a => by rw [X.hs10.comm_d20, X.hs0.comm_d20]) (inv_d20 X.X0) r))) (fun r => Quot.sound (Or.inr (hrel_map _ X.X0.d20 (fun a => by rw [X.hs11.comm_d20, X.hs0.comm_d20]) (inv_d20 X.X0) r)))
  k_d21 _ _ r := r.elim (fun r => Quot.sound (Or.inl (hrel_map _ X.X0.d21 (fun a => by rw [X.hs10.comm_d21, X.hs0.comm_d21]) (inv_d21 X.X0) r))) (fun r => Quot.sound (Or.inr (hrel_map _ X.X0.d21 (fun a => by rw [X.hs11.comm_d21, X.hs0.comm_d21]) (inv_d21 X.X0) r)))
  k_d22 _ _ r := r.elim (fun r => Quot.sound (Or.inl (hrel_map _ X.X0.d22 (fun a => by rw [X.hs10.comm_d22, X.hs0.comm_d22]) (inv_d22 X.X0) r))) (fun r => Quot.sound (Or.inr (hrel_map _ X.X0.d22 (fun a => by rw [X.hs11.comm_d22, X.hs0.comm_d22]) (inv_d22 X.X0) r)))
  k_s10 _ _ r := r.elim (fun r => Quot.sound (Or.inl (hrel_map _ X.X0.s10 (fun a => by rw [X.hs10.comm_s10, X.hs0.comm_s10]) (inv_s10 X.X0) r))) (fun r => Quot.sound (Or.inr (hrel_map _ X.X0.s10 (fun a => by rw [X.hs11.comm_s10, X.hs0.comm_s10]) (inv_s10 X.X0) r)))
  k_s11 _ _ r := r.elim (fun r => Quot.sound (Or.inl (hrel_map _ X.X0.s11 (fun a => by rw [X.hs10.comm_s11, X.hs0.comm_s11]) (inv_s11 X.X0) r))) (fun r => Quot.sound (Or.inr (hrel_map _ X.X0.s11 (fun a => by rw [X.hs11.comm_s11, X.hs0.comm_s11]) (inv_s11 X.X0) r)))

def Lhd0 (X : Tuple2Simp) : SimpMap (quotS X.X1 (Q1 X)) (constSimp (Pi0 X.X0)) where
  f0 := Quot.lift (fun e => cls0 X.X0 (X.hd0.f0 e)) (by rintro _ _ ⟨a, b, rfl, rfl, h⟩; show cls0 X.X0 (X.hd0.f0 (X.hs0.f0 a)) = cls0 X.X0 (X.hd0.f0 (X.hs0.f0 b)); rw [X.hd0_hs0_0, X.hd0_hs0_0]; exact h)
  f1 := Quot.lift (fun e => cls1 X.X0 (X.hd0.f1 e)) (by rintro _ _ ⟨a, b, rfl, rfl, h⟩; show cls1 X.X0 (X.hd0.f1 (X.hs0.f1 a)) = cls1 X.X0 (X.hd0.f1 (X.hs0.f1 b)); rw [X.hd0_hs0_1, X.hd0_hs0_1]; exact h)
  f2 := Quot.lift (fun e => cls2 X.X0 (X.hd0.f2 e)) (by rintro _ _ ⟨a, b, rfl, rfl, h⟩; show cls2 X.X0 (X.hd0.f2 (X.hs0.f2 a)) = cls2 X.X0 (X.hd0.f2 (X.hs0.f2 b)); rw [X.hd0_hs0_2, X.hd0_hs0_2]; exact h)
  comm_d0 q := by induction q using Quot.ind with | mk e => exact (inv_d0 X.X0 _).symm.trans (congrArg (cls0 X.X0) (X.hd0.comm_d0 e))
  comm_d1 q := by induction q using Quot.ind with | mk e => exact (inv_d1 X.X0 _).symm.trans (congrArg (cls0 X.X0) (X.hd0.comm_d1 e))
  comm_s0 q := by induction q using Quot.ind with | mk e => exact (inv_s0 X.X0 _).symm.trans (congrArg (cls1 X.X0) (X.hd0.comm_s0 e))
  comm_d20 q := by induction q using Quot.ind with | mk e => exact (inv_d20 X.X0 _).symm.trans (congrArg (cls1 X.X0) (X.hd0.comm_d20 e))
  comm_d21 q := by induction q using Quot.ind with | mk e => exact (inv_d21 X.X0 _).symm.trans (congrArg (cls1 X.X0) (X.hd0.comm_d21 e))
  comm_d22 q := by induction q using Quot.ind with | mk e => exact (inv_d22 X.X0 _).symm.trans (congrArg (cls1 X.X0) (X.hd0.comm_d22 e))
  comm_s10 q := by induction q using Quot.ind with | mk e => exact (inv_s10 X.X0 _).symm.trans (congrArg (cls2 X.X0) (X.hd0.comm_s10 e))
  comm_s11 q := by induction q using Quot.ind with | mk e => exact (inv_s11 X.X0 _).symm.trans (congrArg (cls2 X.X0) (X.hd0.comm_s11 e))

def Lhd1 (X : Tuple2Simp) : SimpMap (quotS X.X1 (Q1 X)) (constSimp (Pi0 X.X0)) where
  f0 := Quot.lift (fun e => cls0 X.X0 (X.hd1.f0 e)) (by rintro _ _ ⟨a, b, rfl, rfl, h⟩; show cls0 X.X0 (X.hd1.f0 (X.hs0.f0 a)) = cls0 X.X0 (X.hd1.f0 (X.hs0.f0 b)); rw [X.hd1_hs0_0, X.hd1_hs0_0]; exact h)
  f1 := Quot.lift (fun e => cls1 X.X0 (X.hd1.f1 e)) (by rintro _ _ ⟨a, b, rfl, rfl, h⟩; show cls1 X.X0 (X.hd1.f1 (X.hs0.f1 a)) = cls1 X.X0 (X.hd1.f1 (X.hs0.f1 b)); rw [X.hd1_hs0_1, X.hd1_hs0_1]; exact h)
  f2 := Quot.lift (fun e => cls2 X.X0 (X.hd1.f2 e)) (by rintro _ _ ⟨a, b, rfl, rfl, h⟩; show cls2 X.X0 (X.hd1.f2 (X.hs0.f2 a)) = cls2 X.X0 (X.hd1.f2 (X.hs0.f2 b)); rw [X.hd1_hs0_2, X.hd1_hs0_2]; exact h)
  comm_d0 q := by induction q using Quot.ind with | mk e => exact (inv_d0 X.X0 _).symm.trans (congrArg (cls0 X.X0) (X.hd1.comm_d0 e))
  comm_d1 q := by induction q using Quot.ind with | mk e => exact (inv_d1 X.X0 _).symm.trans (congrArg (cls0 X.X0) (X.hd1.comm_d1 e))
  comm_s0 q := by induction q using Quot.ind with | mk e => exact (inv_s0 X.X0 _).symm.trans (congrArg (cls1 X.X0) (X.hd1.comm_s0 e))
  comm_d20 q := by induction q using Quot.ind with | mk e => exact (inv_d20 X.X0 _).symm.trans (congrArg (cls1 X.X0) (X.hd1.comm_d20 e))
  comm_d21 q := by induction q using Quot.ind with | mk e => exact (inv_d21 X.X0 _).symm.trans (congrArg (cls1 X.X0) (X.hd1.comm_d21 e))
  comm_d22 q := by induction q using Quot.ind with | mk e => exact (inv_d22 X.X0 _).symm.trans (congrArg (cls1 X.X0) (X.hd1.comm_d22 e))
  comm_s10 q := by induction q using Quot.ind with | mk e => exact (inv_s10 X.X0 _).symm.trans (congrArg (cls2 X.X0) (X.hd1.comm_s10 e))
  comm_s11 q := by induction q using Quot.ind with | mk e => exact (inv_s11 X.X0 _).symm.trans (congrArg (cls2 X.X0) (X.hd1.comm_s11 e))

def Lhs0 (X : Tuple2Simp) : SimpMap (constSimp (Pi0 X.X0)) (quotS X.X1 (Q1 X)) where
  f0 := Quot.lift (fun x => Quot.mk _ (X.hs0.f0 (dg0 X.X0 x))) (fun x y h => Quot.sound ⟨dg0 X.X0 x, dg0 X.X0 y, rfl, rfl, by rw [inv_dg0, inv_dg0]; exact Quot.sound h⟩)
  f1 := Quot.lift (fun x => Quot.mk _ (X.hs0.f1 (dg1 X.X0 x))) (fun x y h => Quot.sound ⟨dg1 X.X0 x, dg1 X.X0 y, rfl, rfl, by rw [inv_dg1, inv_dg1]; exact Quot.sound h⟩)
  f2 := Quot.lift (fun x => Quot.mk _ (X.hs0.f2 (dg2 X.X0 x))) (fun x y h => Quot.sound ⟨dg2 X.X0 x, dg2 X.X0 y, rfl, rfl, by rw [inv_dg2, inv_dg2]; exact Quot.sound h⟩)
  comm_d0 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (by rw [X.hs0.comm_d0]; exact congrArg X.hs0.f0 (X.X0.d0_s0 x))
  comm_d1 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (by rw [X.hs0.comm_d1]; exact congrArg X.hs0.f0 (X.X0.d1_s0 x))
  comm_s0 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (X.hs0.comm_s0 x)
  comm_d20 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (by rw [X.hs0.comm_d20]; exact congrArg X.hs0.f1 (X.X0.d20_s10 _))
  comm_d21 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (by rw [X.hs0.comm_d21]; exact congrArg X.hs0.f1 (X.X0.d21_s10 _))
  comm_d22 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (by rw [X.hs0.comm_d22]; exact congrArg X.hs0.f1 ((X.X0.d22_s10 _).trans (congrArg X.X0.s0 (X.X0.d1_s0 x))))
  comm_s10 q := by induction q using Quot.ind with | mk x => exact congrArg (Quot.mk _) (X.hs0.comm_s10 _)
  comm_s11 q := by
    induction q using Quot.ind with
    | mk x => exact (congrArg (Quot.mk _) (X.hs0.comm_s11 _)).trans (Quot.sound ⟨X.X0.s11 (X.X0.s0 x), X.X0.s10 (X.X0.s0 x), rfl, rfl, by rw [inv_s11, inv_s10]⟩)
def Lhd20 (X : Tuple2Simp) : SimpMap (quotS X.X2 (Q2 X)) (quotS X.X1 (Q1 X)) := quotMap _ _ X.hd20 (fun _ _ r => r.elim (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound ⟨a, b, by simp only [X.hd20_hs10_0, X.hd20_hs11_0, X.hd0_hs0_0, X.hd1_hs0_0], by simp only [X.hd20_hs10_0, X.hd20_hs11_0, X.hd0_hs0_0, X.hd1_hs0_0], h⟩) (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound ⟨a, b, by simp only [X.hd20_hs10_0, X.hd20_hs11_0, X.hd0_hs0_0, X.hd1_hs0_0], by simp only [X.hd20_hs10_0, X.hd20_hs11_0, X.hd0_hs0_0, X.hd1_hs0_0], h⟩)) (fun _ _ r => r.elim (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound ⟨a, b, by simp only [X.hd20_hs10_1, X.hd20_hs11_1, X.hd0_hs0_1, X.hd1_hs0_1], by simp only [X.hd20_hs10_1, X.hd20_hs11_1, X.hd0_hs0_1, X.hd1_hs0_1], h⟩) (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound ⟨a, b, by simp only [X.hd20_hs10_1, X.hd20_hs11_1, X.hd0_hs0_1, X.hd1_hs0_1], by simp only [X.hd20_hs10_1, X.hd20_hs11_1, X.hd0_hs0_1, X.hd1_hs0_1], h⟩)) (fun _ _ r => r.elim (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound ⟨a, b, by simp only [X.hd20_hs10_2, X.hd20_hs11_2, X.hd0_hs0_2, X.hd1_hs0_2], by simp only [X.hd20_hs10_2, X.hd20_hs11_2, X.hd0_hs0_2, X.hd1_hs0_2], h⟩) (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound ⟨a, b, by simp only [X.hd20_hs10_2, X.hd20_hs11_2, X.hd0_hs0_2, X.hd1_hs0_2], by simp only [X.hd20_hs10_2, X.hd20_hs11_2, X.hd0_hs0_2, X.hd1_hs0_2], h⟩))
def Lhd21 (X : Tuple2Simp) : SimpMap (quotS X.X2 (Q2 X)) (quotS X.X1 (Q1 X)) := quotMap _ _ X.hd21 (fun _ _ r => r.elim (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound ⟨a, b, by simp only [X.hd21_hs10_0, X.hd21_hs11_0, X.hd0_hs0_0, X.hd1_hs0_0], by simp only [X.hd21_hs10_0, X.hd21_hs11_0, X.hd0_hs0_0, X.hd1_hs0_0], h⟩) (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound ⟨a, b, by simp only [X.hd21_hs10_0, X.hd21_hs11_0, X.hd0_hs0_0, X.hd1_hs0_0], by simp only [X.hd21_hs10_0, X.hd21_hs11_0, X.hd0_hs0_0, X.hd1_hs0_0], h⟩)) (fun _ _ r => r.elim (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound ⟨a, b, by simp only [X.hd21_hs10_1, X.hd21_hs11_1, X.hd0_hs0_1, X.hd1_hs0_1], by simp only [X.hd21_hs10_1, X.hd21_hs11_1, X.hd0_hs0_1, X.hd1_hs0_1], h⟩) (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound ⟨a, b, by simp only [X.hd21_hs10_1, X.hd21_hs11_1, X.hd0_hs0_1, X.hd1_hs0_1], by simp only [X.hd21_hs10_1, X.hd21_hs11_1, X.hd0_hs0_1, X.hd1_hs0_1], h⟩)) (fun _ _ r => r.elim (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound ⟨a, b, by simp only [X.hd21_hs10_2, X.hd21_hs11_2, X.hd0_hs0_2, X.hd1_hs0_2], by simp only [X.hd21_hs10_2, X.hd21_hs11_2, X.hd0_hs0_2, X.hd1_hs0_2], h⟩) (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound ⟨a, b, by simp only [X.hd21_hs10_2, X.hd21_hs11_2, X.hd0_hs0_2, X.hd1_hs0_2], by simp only [X.hd21_hs10_2, X.hd21_hs11_2, X.hd0_hs0_2, X.hd1_hs0_2], h⟩))
def Lhd22 (X : Tuple2Simp) : SimpMap (quotS X.X2 (Q2 X)) (quotS X.X1 (Q1 X)) := quotMap _ _ X.hd22 (fun _ _ r => r.elim (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound ⟨a, b, by simp only [X.hd22_hs10_0, X.hd22_hs11_0, X.hd0_hs0_0, X.hd1_hs0_0], by simp only [X.hd22_hs10_0, X.hd22_hs11_0, X.hd0_hs0_0, X.hd1_hs0_0], h⟩) (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound ⟨a, b, by simp only [X.hd22_hs10_0, X.hd22_hs11_0, X.hd0_hs0_0, X.hd1_hs0_0], by simp only [X.hd22_hs10_0, X.hd22_hs11_0, X.hd0_hs0_0, X.hd1_hs0_0], h⟩)) (fun _ _ r => r.elim (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound ⟨a, b, by simp only [X.hd22_hs10_1, X.hd22_hs11_1, X.hd0_hs0_1, X.hd1_hs0_1], by simp only [X.hd22_hs10_1, X.hd22_hs11_1, X.hd0_hs0_1, X.hd1_hs0_1], h⟩) (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound ⟨a, b, by simp only [X.hd22_hs10_1, X.hd22_hs11_1, X.hd0_hs0_1, X.hd1_hs0_1], by simp only [X.hd22_hs10_1, X.hd22_hs11_1, X.hd0_hs0_1, X.hd1_hs0_1], h⟩)) (fun _ _ r => r.elim (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound ⟨a, b, by simp only [X.hd22_hs10_2, X.hd22_hs11_2, X.hd0_hs0_2, X.hd1_hs0_2], by simp only [X.hd22_hs10_2, X.hd22_hs11_2, X.hd0_hs0_2, X.hd1_hs0_2], h⟩) (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound ⟨a, b, by simp only [X.hd22_hs10_2, X.hd22_hs11_2, X.hd0_hs0_2, X.hd1_hs0_2], by simp only [X.hd22_hs10_2, X.hd22_hs11_2, X.hd0_hs0_2, X.hd1_hs0_2], h⟩))
def Lhs10 (X : Tuple2Simp) : SimpMap (quotS X.X1 (Q1 X)) (quotS X.X2 (Q2 X)) := quotMap _ _ X.hs10 (fun _ _ ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound (Or.inl ⟨a, b, rfl, rfl, h⟩)) (fun _ _ ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound (Or.inl ⟨a, b, rfl, rfl, h⟩)) (fun _ _ ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound (Or.inl ⟨a, b, rfl, rfl, h⟩))
def Lhs11 (X : Tuple2Simp) : SimpMap (quotS X.X1 (Q1 X)) (quotS X.X2 (Q2 X)) := quotMap _ _ X.hs11 (fun _ _ ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound (Or.inr ⟨a, b, rfl, rfl, h⟩)) (fun _ _ ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound (Or.inr ⟨a, b, rfl, rfl, h⟩)) (fun _ _ ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; exact Quot.sound (Or.inr ⟨a, b, rfl, rfl, h⟩))

def LP (X : Tuple2Simp) : Tuple2Simp where
  X0 := constSimp (Pi0 X.X0)
  X1 := quotS X.X1 (Q1 X)
  X2 := quotS X.X2 (Q2 X)
  hd0 := Lhd0 X
  hd1 := Lhd1 X
  hs0 := Lhs0 X
  hd20 := Lhd20 X
  hd21 := Lhd21 X
  hd22 := Lhd22 X
  hs10 := Lhs10 X
  hs11 := Lhs11 X
  hd0_hs0_0 c := by induction c using Quot.ind with | mk x => exact (congrArg (cls0 X.X0) (X.hd0_hs0_0 _)).trans (inv_dg0 X.X0 x)
  hd0_hs0_1 c := by induction c using Quot.ind with | mk x => exact (congrArg (cls1 X.X0) (X.hd0_hs0_1 _)).trans (inv_dg1 X.X0 x)
  hd0_hs0_2 c := by induction c using Quot.ind with | mk x => exact (congrArg (cls2 X.X0) (X.hd0_hs0_2 _)).trans (inv_dg2 X.X0 x)
  hd1_hs0_0 c := by induction c using Quot.ind with | mk x => exact (congrArg (cls0 X.X0) (X.hd1_hs0_0 _)).trans (inv_dg0 X.X0 x)
  hd1_hs0_1 c := by induction c using Quot.ind with | mk x => exact (congrArg (cls1 X.X0) (X.hd1_hs0_1 _)).trans (inv_dg1 X.X0 x)
  hd1_hs0_2 c := by induction c using Quot.ind with | mk x => exact (congrArg (cls2 X.X0) (X.hd1_hs0_2 _)).trans (inv_dg2 X.X0 x)
  hd0_hd22_0 q := by induction q using Quot.ind with | mk t => exact congrArg (cls0 X.X0) (X.hd0_hd22_0 t)
  hd0_hd22_1 q := by induction q using Quot.ind with | mk t => exact congrArg (cls1 X.X0) (X.hd0_hd22_1 t)
  hd0_hd22_2 q := by induction q using Quot.ind with | mk t => exact congrArg (cls2 X.X0) (X.hd0_hd22_2 t)
  hd1_hd21_0 q := by induction q using Quot.ind with | mk t => exact congrArg (cls0 X.X0) (X.hd1_hd21_0 t)
  hd1_hd21_1 q := by induction q using Quot.ind with | mk t => exact congrArg (cls1 X.X0) (X.hd1_hd21_1 t)
  hd1_hd21_2 q := by induction q using Quot.ind with | mk t => exact congrArg (cls2 X.X0) (X.hd1_hd21_2 t)
  hd0_hd21_0 q := by induction q using Quot.ind with | mk t => exact congrArg (cls0 X.X0) (X.hd0_hd21_0 t)
  hd0_hd21_1 q := by induction q using Quot.ind with | mk t => exact congrArg (cls1 X.X0) (X.hd0_hd21_1 t)
  hd0_hd21_2 q := by induction q using Quot.ind with | mk t => exact congrArg (cls2 X.X0) (X.hd0_hd21_2 t)
  hd20_hs10_0 q := by induction q using Quot.ind with | mk e => exact congrArg (Quot.mk _) (X.hd20_hs10_0 e)
  hd20_hs10_1 q := by induction q using Quot.ind with | mk e => exact congrArg (Quot.mk _) (X.hd20_hs10_1 e)
  hd20_hs10_2 q := by induction q using Quot.ind with | mk e => exact congrArg (Quot.mk _) (X.hd20_hs10_2 e)
  hd21_hs10_0 q := by induction q using Quot.ind with | mk e => exact congrArg (Quot.mk _) (X.hd21_hs10_0 e)
  hd21_hs10_1 q := by induction q using Quot.ind with | mk e => exact congrArg (Quot.mk _) (X.hd21_hs10_1 e)
  hd21_hs10_2 q := by induction q using Quot.ind with | mk e => exact congrArg (Quot.mk _) (X.hd21_hs10_2 e)
  hd21_hs11_0 q := by induction q using Quot.ind with | mk e => exact congrArg (Quot.mk _) (X.hd21_hs11_0 e)
  hd21_hs11_1 q := by induction q using Quot.ind with | mk e => exact congrArg (Quot.mk _) (X.hd21_hs11_1 e)
  hd21_hs11_2 q := by induction q using Quot.ind with | mk e => exact congrArg (Quot.mk _) (X.hd21_hs11_2 e)
  hd22_hs11_0 q := by induction q using Quot.ind with | mk e => exact congrArg (Quot.mk _) (X.hd22_hs11_0 e)
  hd22_hs11_1 q := by induction q using Quot.ind with | mk e => exact congrArg (Quot.mk _) (X.hd22_hs11_1 e)
  hd22_hs11_2 q := by induction q using Quot.ind with | mk e => exact congrArg (Quot.mk _) (X.hd22_hs11_2 e)
  hd22_hs10_0 q := by induction q using Quot.ind with | mk e => exact (congrArg (Quot.mk _) (X.hd22_hs10_0 e)).trans (Quot.sound ⟨X.hd1.f0 e, dg0 X.X0 (vx0 X.X0 (X.hd1.f0 e)), rfl, rfl, (inv_dg0 X.X0 _).symm⟩)
  hd22_hs10_1 q := by induction q using Quot.ind with | mk e => exact (congrArg (Quot.mk _) (X.hd22_hs10_1 e)).trans (Quot.sound ⟨X.hd1.f1 e, dg1 X.X0 (vx1 X.X0 (X.hd1.f1 e)), rfl, rfl, (inv_dg1 X.X0 _).symm⟩)
  hd22_hs10_2 q := by induction q using Quot.ind with | mk e => exact (congrArg (Quot.mk _) (X.hd22_hs10_2 e)).trans (Quot.sound ⟨X.hd1.f2 e, dg2 X.X0 (vx2 X.X0 (X.hd1.f2 e)), rfl, rfl, (inv_dg2 X.X0 _).symm⟩)
  hd20_hs11_0 q := by induction q using Quot.ind with | mk e => exact (congrArg (Quot.mk _) (X.hd20_hs11_0 e)).trans (Quot.sound ⟨X.hd0.f0 e, dg0 X.X0 (vx0 X.X0 (X.hd0.f0 e)), rfl, rfl, (inv_dg0 X.X0 _).symm⟩)
  hd20_hs11_1 q := by induction q using Quot.ind with | mk e => exact (congrArg (Quot.mk _) (X.hd20_hs11_1 e)).trans (Quot.sound ⟨X.hd0.f1 e, dg1 X.X0 (vx1 X.X0 (X.hd0.f1 e)), rfl, rfl, (inv_dg1 X.X0 _).symm⟩)
  hd20_hs11_2 q := by induction q using Quot.ind with | mk e => exact (congrArg (Quot.mk _) (X.hd20_hs11_2 e)).trans (Quot.sound ⟨X.hd0.f2 e, dg2 X.X0 (vx2 X.X0 (X.hd0.f2 e)), rfl, rfl, (inv_dg2 X.X0 _).symm⟩)

def etaL (X : Tuple2Simp) : Tuple2Map X (LP X) where
  m0 := eta0 X.X0
  m1 := quotPr _ _
  m2 := quotPr _ _
  comm_hd0_0 _ := rfl
  comm_hd0_1 _ := rfl
  comm_hd0_2 _ := rfl
  comm_hd1_0 _ := rfl
  comm_hd1_1 _ := rfl
  comm_hd1_2 _ := rfl
  comm_hd20_0 _ := rfl
  comm_hd20_1 _ := rfl
  comm_hd20_2 _ := rfl
  comm_hd21_0 _ := rfl
  comm_hd21_1 _ := rfl
  comm_hd21_2 _ := rfl
  comm_hd22_0 _ := rfl
  comm_hd22_1 _ := rfl
  comm_hd22_2 _ := rfl
  comm_hs10_0 _ := rfl
  comm_hs10_1 _ := rfl
  comm_hs10_2 _ := rfl
  comm_hs11_0 _ := rfl
  comm_hs11_1 _ := rfl
  comm_hs11_2 _ := rfl
  comm_hs0_0 x := Quot.sound ⟨dg0 X.X0 (vx0 X.X0 x), x, rfl, rfl, inv_dg0 X.X0 _⟩
  comm_hs0_1 x := Quot.sound ⟨dg1 X.X0 (vx1 X.X0 x), x, rfl, rfl, inv_dg1 X.X0 _⟩
  comm_hs0_2 x := Quot.sound ⟨dg2 X.X0 (vx2 X.X0 x), x, rfl, rfl, inv_dg2 X.X0 _⟩

section univL
variable (X Y : Tuple2Simp) (hY : IsFold2 Y) (f : Tuple2Map X Y)

def phiL : Pi0 X.X0 → Y.X0.S0 :=
  Quot.lift f.m0.f0 (by
    rintro _ _ ⟨e, rfl, rfl⟩
    rw [← f.m0.comm_d1, ← f.m0.comm_d0, const_d1 hY])

theorem keyL0 (a : X.X0.S0) : f.m1.f0 (X.hs0.f0 a) = Y.hs0.f0 (phiL X Y hY f (cls0 X.X0 a)) :=
  (f.comm_hs0_0 a).symm
theorem keyL1 (a : X.X0.S1) :
    f.m1.f1 (X.hs0.f1 a) = Y.hs0.f1 (Y.X0.s0 (phiL X Y hY f (cls1 X.X0 a))) :=
  (f.comm_hs0_1 a).symm.trans (congrArg Y.hs0.f1 (to_const_f1 hY f.m0 a))
theorem keyL2 (a : X.X0.S2) :
    f.m1.f2 (X.hs0.f2 a) = Y.hs0.f2 (Y.X0.s10 (Y.X0.s0 (phiL X Y hY f (cls2 X.X0 a)))) :=
  (f.comm_hs0_2 a).symm.trans (congrArg Y.hs0.f2 (to_const_f2 hY f.m0 a))

def liftL1 : SimpMap (quotS X.X1 (Q1 X)) Y.X1 :=
  quotLift _ f.m1
    (fun _ _ ⟨a, b, e1, e2, h⟩ => by
      subst e1; subst e2
      exact (keyL0 X Y hY f a).trans ((congrArg (fun c => Y.hs0.f0 (phiL X Y hY f c)) h).trans (keyL0 X Y hY f b).symm))
    (fun _ _ ⟨a, b, e1, e2, h⟩ => by
      subst e1; subst e2
      exact (keyL1 X Y hY f a).trans ((congrArg (fun c => Y.hs0.f1 (Y.X0.s0 (phiL X Y hY f c))) h).trans (keyL1 X Y hY f b).symm))
    (fun _ _ ⟨a, b, e1, e2, h⟩ => by
      subst e1; subst e2
      exact (keyL2 X Y hY f a).trans ((congrArg (fun c => Y.hs0.f2 (Y.X0.s10 (Y.X0.s0 (phiL X Y hY f c)))) h).trans (keyL2 X Y hY f b).symm))

def liftL2 : SimpMap (quotS X.X2 (Q2 X)) Y.X2 := quotLift _ f.m2 (fun _ _ r => r.elim (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; rw [← f.comm_hs10_0, ← f.comm_hs10_0]; exact congrArg Y.hs10.f0 ((keyL0 X Y hY f a).trans ((congrArg (fun c => Y.hs0.f0 (phiL X Y hY f c)) h).trans (keyL0 X Y hY f b).symm))) (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; rw [← f.comm_hs11_0, ← f.comm_hs11_0]; exact congrArg Y.hs11.f0 ((keyL0 X Y hY f a).trans ((congrArg (fun c => Y.hs0.f0 (phiL X Y hY f c)) h).trans (keyL0 X Y hY f b).symm)))) (fun _ _ r => r.elim (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; rw [← f.comm_hs10_1, ← f.comm_hs10_1]; exact congrArg Y.hs10.f1 ((keyL1 X Y hY f a).trans ((congrArg (fun c => Y.hs0.f1 (Y.X0.s0 (phiL X Y hY f c))) h).trans (keyL1 X Y hY f b).symm))) (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; rw [← f.comm_hs11_1, ← f.comm_hs11_1]; exact congrArg Y.hs11.f1 ((keyL1 X Y hY f a).trans ((congrArg (fun c => Y.hs0.f1 (Y.X0.s0 (phiL X Y hY f c))) h).trans (keyL1 X Y hY f b).symm)))) (fun _ _ r => r.elim (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; rw [← f.comm_hs10_2, ← f.comm_hs10_2]; exact congrArg Y.hs10.f2 ((keyL2 X Y hY f a).trans ((congrArg (fun c => Y.hs0.f2 (Y.X0.s10 (Y.X0.s0 (phiL X Y hY f c)))) h).trans (keyL2 X Y hY f b).symm))) (fun ⟨a, b, e1, e2, h⟩ => by subst e1; subst e2; rw [← f.comm_hs11_2, ← f.comm_hs11_2]; exact congrArg Y.hs11.f2 ((keyL2 X Y hY f a).trans ((congrArg (fun c => Y.hs0.f2 (Y.X0.s10 (Y.X0.s0 (phiL X Y hY f c)))) h).trans (keyL2 X Y hY f b).symm))))

def liftL : Tuple2Map (LP X) Y where
  m0 := fromConst Y.X0 hY (phiL X Y hY f)
  m1 := liftL1 X Y hY f
  m2 := liftL2 X Y hY f
  comm_hd0_0 q := by induction q using Quot.ind with | mk x => exact (f.comm_hd0_0 x).trans (rfl)
  comm_hd0_1 q := by induction q using Quot.ind with | mk x => exact (f.comm_hd0_1 x).trans (to_const_f1 hY f.m0 _)
  comm_hd0_2 q := by induction q using Quot.ind with | mk x => exact (f.comm_hd0_2 x).trans (to_const_f2 hY f.m0 _)
  comm_hd1_0 q := by induction q using Quot.ind with | mk x => exact (f.comm_hd1_0 x).trans (rfl)
  comm_hd1_1 q := by induction q using Quot.ind with | mk x => exact (f.comm_hd1_1 x).trans (to_const_f1 hY f.m0 _)
  comm_hd1_2 q := by induction q using Quot.ind with | mk x => exact (f.comm_hd1_2 x).trans (to_const_f2 hY f.m0 _)
  comm_hs0_0 q := by induction q using Quot.ind with | mk x => exact (congrArg Y.hs0.f0 (show _ = f.m0.f0 (dg0 X.X0 x) from rfl)).trans (f.comm_hs0_0 _)
  comm_hs0_1 q := by induction q using Quot.ind with | mk x => exact (congrArg Y.hs0.f1 (show _ = f.m0.f1 (dg1 X.X0 x) from f.m0.comm_s0 x)).trans (f.comm_hs0_1 _)
  comm_hs0_2 q := by induction q using Quot.ind with | mk x => exact (congrArg Y.hs0.f2 (show _ = f.m0.f2 (dg2 X.X0 x) from (congrArg Y.X0.s10 (f.m0.comm_s0 x)).trans (f.m0.comm_s10 _))).trans (f.comm_hs0_2 _)
  comm_hd20_0 q := by induction q using Quot.ind with | mk x => exact f.comm_hd20_0 x
  comm_hd20_1 q := by induction q using Quot.ind with | mk x => exact f.comm_hd20_1 x
  comm_hd20_2 q := by induction q using Quot.ind with | mk x => exact f.comm_hd20_2 x
  comm_hd21_0 q := by induction q using Quot.ind with | mk x => exact f.comm_hd21_0 x
  comm_hd21_1 q := by induction q using Quot.ind with | mk x => exact f.comm_hd21_1 x
  comm_hd21_2 q := by induction q using Quot.ind with | mk x => exact f.comm_hd21_2 x
  comm_hd22_0 q := by induction q using Quot.ind with | mk x => exact f.comm_hd22_0 x
  comm_hd22_1 q := by induction q using Quot.ind with | mk x => exact f.comm_hd22_1 x
  comm_hd22_2 q := by induction q using Quot.ind with | mk x => exact f.comm_hd22_2 x
  comm_hs10_0 q := by induction q using Quot.ind with | mk x => exact f.comm_hs10_0 x
  comm_hs10_1 q := by induction q using Quot.ind with | mk x => exact f.comm_hs10_1 x
  comm_hs10_2 q := by induction q using Quot.ind with | mk x => exact f.comm_hs10_2 x
  comm_hs11_0 q := by induction q using Quot.ind with | mk x => exact f.comm_hs11_0 x
  comm_hs11_1 q := by induction q using Quot.ind with | mk x => exact f.comm_hs11_1 x
  comm_hs11_2 q := by induction q using Quot.ind with | mk x => exact f.comm_hs11_2 x

theorem liftL_comp : Tuple2Map.comp (liftL X Y hY f) (etaL X) = f := by
  apply tmap_ext
  · apply smap_ext
    · rfl
    · funext e; exact (to_const_f1 hY f.m0 e).symm
    · funext t; exact (to_const_f2 hY f.m0 t).symm
  · rfl
  · rfl

theorem liftL_uniq (g' : Tuple2Map (LP X) Y) (h : Tuple2Map.comp g' (etaL X) = f) :
    g' = liftL X Y hY f := by
  apply tmap_ext
  · apply from_const_ext
    intro c
    induction c using Quot.ind with
    | mk x => exact congrArg (fun F => F.m0.f0 x) h
  · apply smap_ext <;> funext c <;> induction c using Quot.ind <;> rename_i x
    · exact congrArg (fun F => F.m1.f0 x) h
    · exact congrArg (fun F => F.m1.f1 x) h
    · exact congrArg (fun F => F.m1.f2 x) h
  · apply smap_ext <;> funext c <;> induction c using Quot.ind <;> rename_i x
    · exact congrArg (fun F => F.m2.f0 x) h
    · exact congrArg (fun F => F.m2.f1 x) h
    · exact congrArg (fun F => F.m2.f2 x) h

end univL

theorem LP_univ : ∀ (X Y : Tuple2Simp), IsFold2 Y → ∀ f : Tuple2Map X Y,
    ∃ g : Tuple2Map (LP X) Y,
      Tuple2Map.comp g (etaL X) = f ∧
      ∀ g' : Tuple2Map (LP X) Y, Tuple2Map.comp g' (etaL X) = f → g' = g :=
  fun X Y hY f => ⟨liftL X Y hY f, liftL_comp X Y hY f, liftL_uniq X Y hY f⟩


/-! Pillar 4A -/

theorem pillar4A : ∀ (Seg : Fold2Segalification) (X : Tuple2Simp),
    IsFold2Segal (Seg.S (LP X)) ∧
    ∀ (Y : Tuple2Simp), IsFold2Segal Y → ∀ f : Tuple2Map X Y,
      ∃ g : Tuple2Map (Seg.S (LP X)) Y,
        Tuple2Map.comp g (Tuple2Map.comp (Seg.eta (LP X)) (etaL X)) = f ∧
        ∀ g' : Tuple2Map (Seg.S (LP X)) Y,
          Tuple2Map.comp g' (Tuple2Map.comp (Seg.eta (LP X)) (etaL X)) = f → g' = g := by
  intro Seg X
  refine ⟨Seg.S_foldSegal _ (const_constSimp _), ?_⟩
  intro Y hY f
  obtain ⟨g1, hg1, hu1⟩ := LP_univ X Y hY.2 f
  obtain ⟨g, hg, hu⟩ := Seg.univ (LP X) Y (const_constSimp _) hY g1
  refine ⟨g, ?_, ?_⟩
  · subst hg1; subst hg; rfl
  · intro g' hg'
    apply hu
    apply hu1
    exact hg'

/-! Segal helpers -/

theorem segal_of (A : SimpSet) (F : SimpCompPair A → A.S2) (hF : ∀ t, F (simpSegalMap A t) = t)
    (hG : ∀ p, simpSegalMap A (F p) = p) : IsSegalSimp A :=
  ⟨fun x y h => by rw [← hF x, ← hF y, h], fun p => ⟨F p, hG p⟩⟩

theorem bij_of {α β : Type} (f : α → β) (g : β → α) (h1 : ∀ x, g (f x) = x) (h2 : ∀ y, f (g y) = y) :
    IsBijective f :=
  ⟨fun x y h => by rw [← h1 x, ← h1 y, h], fun y => ⟨g y, h2 y⟩⟩

theorem constSimp_segal (T : Type) : IsSegalSimp (constSimp T) :=
  segal_of _ (fun p => p.1.1) (fun _ => rfl) (fun p => Subtype.ext (Prod.ext rfl p.2))

/-! Pillar 3: the counterexample -/

def ceF2 (p : SimpCompPair ceX2) : ceX2.S2 :=
  ⟨(⟨(p.1.1.1.1, p.1.2.1.1), congrArg (fun q => q.1.1) p.2⟩,
    ⟨(p.1.1.1.2, p.1.2.1.2), congrArg (fun q => q.1.2) p.2⟩),
    Subtype.ext (Prod.ext p.1.1.2 p.1.2.2)⟩

theorem ce_segal : IsTuple2Segal counterExX :=
  ⟨segal_of ceX0 (fun p => p) (fun _ => rfl) (fun _ => rfl),
   segal_of ceX1 (fun p => p) (fun _ => rfl) (fun _ => rfl),
   segal_of ceX2 ceF2 (fun _ => rfl) (fun _ => rfl),
   bij_of _ (fun p => p) (fun _ => rfl) (fun _ => rfl),
   bij_of _ (fun p => p) (fun _ => rfl) (fun _ => rfl),
   bij_of _ (fun p => p) (fun _ => rfl) (fun _ => rfl)⟩

theorem ce_not_fold : ¬ IsFold2 counterExX := by
  intro h
  have := h.1 CeVEdge.v12
  cases this

def psiH : CeHEdge → Nat
  | .id _ => 0
  | .f01 => 1
  | .g23 => 2

def phiQ : (LP counterExX).X1.S0 → Nat :=
  Quot.lift psiH (by rintro _ _ ⟨a, b, rfl, rfl, _⟩; rfl)

theorem cls12 : cls0 ceX0 (⟨1, by decide⟩ : Fin 4) = cls0 ceX0 (⟨2, by decide⟩ : Fin 4) :=
  Quot.sound ⟨CeVEdge.v12, rfl, rfl⟩

theorem LP_ce_not_segal : ¬ IsTuple2Segal (LP counterExX) := by
  intro h
  obtain ⟨_, _, _, k0, _, _⟩ := h
  obtain ⟨t, ht⟩ := k0.2 ⟨((Quot.mk (Q1 counterExX).r0 CeHEdge.f01 : (LP counterExX).X1.S0),
    (Quot.mk (Q1 counterExX).r0 CeHEdge.g23 : (LP counterExX).X1.S0)), cls12⟩
  induction t using Quot.ind with
  | mk s =>
    have h1 : psiH s.1.1 = 1 :=
      congrArg (fun p : (LP counterExX).X1.S0 × (LP counterExX).X1.S0 => phiQ p.1) (congrArg Subtype.val ht)
    have h2 : psiH s.1.2 = 2 :=
      congrArg (fun p : (LP counterExX).X1.S0 × (LP counterExX).X1.S0 => phiQ p.2) (congrArg Subtype.val ht)
    rcases s with ⟨⟨a, b⟩, hab⟩
    cases a <;> cases b <;> simp [psiH] at h1 h2
    exact absurd (congrArg Fin.val hab) (by decide)

def psiV (i : Fin 4) : Nat := if i.val = 0 then 0 else if i.val = 3 then 2 else 1

def piV : Pi0 ceX0 → Nat :=
  Quot.lift psiV (by
    rintro _ _ ⟨e, rfl, rfl⟩
    cases e
    · rfl
    · decide)

theorem LP_ce_noedge : ¬ ∃ e : (LP counterExX).X1.S0,
    (LP counterExX).hd1.f0 e = (etaL counterExX).m0.f0 (⟨0, by decide⟩ : Fin 4) ∧
    (LP counterExX).hd0.f0 e = (etaL counterExX).m0.f0 (⟨3, by decide⟩ : Fin 4) := by
  rintro ⟨e, h1, h0⟩
  induction e using Quot.ind with
  | mk x =>
    have k1 : psiV (CeHEdge.src x) = psiV ⟨0, by decide⟩ := congrArg piV h1
    have k0 : psiV (CeHEdge.tgt x) = psiV ⟨3, by decide⟩ := congrArg piV h0
    cases x with
    | id i => exact absurd (k1.symm.trans k0) (by decide)
    | f01 => exact absurd k0 (by decide)
    | g23 => exact absurd k1 (by decide)

theorem LP_ce_vd : IsVertDiscrete (LP counterExX) := by
  refine ⟨const_constSimp _, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro q
    induction q using Quot.ind with
    | mk e =>
      cases e with
      | hdeg e0 => exact Quot.sound ⟨CeVEdge.id e0.tgt, e0, rfl, rfl, rfl⟩
      | f01 => rfl
      | g23 => rfl
  · intro q
    induction q using Quot.ind with
    | mk t =>
      rcases t with ⟨⟨a, b⟩, h⟩
      cases a <;> cases b
      all_goals first
        | rfl
        | (cases h; done)
        | (rename_i e1 e2
           have h' : e1.tgt = e2.src := by injection h
           exact Quot.sound ⟨⟨(.id e2.tgt, .id e2.tgt), rfl⟩, ⟨(e1, e2), h'⟩, rfl, rfl, rfl⟩)
  · intro q
    induction q using Quot.ind with
    | mk u =>
      rcases u with ⟨⟨a, b⟩, h⟩
      rcases a with (i | _) | _ | _ <;> rcases b with (j | _) | _ | _
      all_goals first
        | rfl
        | (cases h; done)
        | exact Quot.sound (Or.inl ⟨CeVEdge.id ⟨2, by decide⟩, CeVEdge.v12, rfl, rfl, rfl⟩)
  · intro q
    induction q using Quot.ind with
    | mk t =>
      rcases t with ⟨⟨⟨⟨a1, a2⟩, ha⟩, ⟨⟨b1, b2⟩, hb⟩⟩, h⟩
      have h1 : ceHd0S1 a1 = ceHd1S1 b1 := congrArg (fun p => p.1.1) h
      have h2 : ceHd0S1 a2 = ceHd1S1 b2 := congrArg (fun p => p.1.2) h
      rcases a1 with (i1 | _) | _ | _ <;> rcases a2 with (i2 | _) | _ | _ <;>
        rcases b1 with (j1 | _) | _ | _ <;> rcases b2 with (j2 | _) | _ | _
      all_goals (try (cases ha)) <;> (try (cases hb)) <;> (try (cases h1)) <;> (try (cases h2))
      all_goals first
        | rfl
        | exact Quot.sound (Or.inl ⟨⟨(.id ⟨2, by decide⟩, .id ⟨2, by decide⟩), rfl⟩,
            ⟨(.id ⟨1, by decide⟩, .v12), rfl⟩, rfl, rfl, rfl⟩)
        | exact Quot.sound (Or.inl ⟨⟨(.id ⟨2, by decide⟩, .id ⟨2, by decide⟩), rfl⟩,
            ⟨(.v12, .id ⟨2, by decide⟩), rfl⟩, rfl, rfl, rfl⟩)


/-! Pillar 4B: free Segal objects -/

inductive Tm (K : SimpSet) : Type where
  | e : K.S1 → Tm K
  | c : Tm K → Tm K → Tm K

def Tm.src {K : SimpSet} : Tm K → K.S0
  | .e x => K.d1 x
  | .c a _ => a.src

def Tm.tgt {K : SimpSet} : Tm K → K.S0
  | .e x => K.d0 x
  | .c _ b => b.tgt

def Tm.wf {K : SimpSet} : Tm K → Prop
  | .e _ => True
  | .c a b => a.wf ∧ b.wf ∧ a.tgt = b.src

inductive TR (K : SimpSet) : Tm K → Tm K → Prop where
  | unitL (a : Tm K) : a.wf → TR K (.c (.e (K.s0 a.src)) a) a
  | unitR (a : Tm K) : a.wf → TR K (.c a (.e (K.s0 a.tgt))) a
  | rel (t : K.S2) : TR K (.c (.e (K.d22 t)) (.e (K.d20 t))) (.e (K.d21 t))
  | congL (a a' b : Tm K) : TR K a a' → TR K (.c a b) (.c a' b)
  | congR (a b b' : Tm K) : TR K b b' → TR K (.c a b) (.c a b')

theorem TR_inv {K : SimpSet} {a b : Tm K} (h : TR K a b) :
    a.src = b.src ∧ a.tgt = b.tgt ∧ (a.wf ↔ b.wf) := by
  induction h with
  | unitL a _ =>
    refine ⟨K.d1_s0 _, rfl, ?_⟩
    show (True ∧ a.wf ∧ K.d0 (K.s0 a.src) = a.src) ↔ a.wf
    rw [K.d0_s0]; exact ⟨fun h => h.2.1, fun h => ⟨trivial, h, rfl⟩⟩
  | unitR a _ =>
    refine ⟨rfl, K.d0_s0 _, ?_⟩
    show (a.wf ∧ True ∧ a.tgt = K.d1 (K.s0 a.tgt)) ↔ a.wf
    rw [K.d1_s0]; exact ⟨fun h => h.1, fun h => ⟨h, trivial, rfl⟩⟩
  | rel t =>
    refine ⟨(K.d1_d21_eq_d1_d22 t).symm, (K.d0_d21_eq_d0_d20 t).symm, ?_⟩
    show (True ∧ True ∧ K.d0 (K.d22 t) = K.d1 (K.d20 t)) ↔ True
    exact ⟨fun _ => trivial, fun _ => ⟨trivial, trivial, K.d0_d22_eq_d1_d20 t⟩⟩
  | congL a a' b _ ih =>
    refine ⟨ih.1, rfl, ?_⟩
    show (a.wf ∧ b.wf ∧ a.tgt = b.src) ↔ (a'.wf ∧ b.wf ∧ a'.tgt = b.src)
    rw [ih.2.1, ih.2.2]
  | congR a b b' _ ih =>
    refine ⟨rfl, ih.2.1, ?_⟩
    show (a.wf ∧ b.wf ∧ a.tgt = b.src) ↔ (a.wf ∧ b'.wf ∧ a.tgt = b'.src)
    rw [ih.1, ih.2.2]

abbrev TQ (K : SimpSet) : Type := Quot (TR K)

def qsrc {K : SimpSet} : TQ K → K.S0 := Quot.lift Tm.src (fun _ _ h => (TR_inv h).1)
def qtgt {K : SimpSet} : TQ K → K.S0 := Quot.lift Tm.tgt (fun _ _ h => (TR_inv h).2.1)
def qwf {K : SimpSet} : TQ K → Prop := Quot.lift Tm.wf (fun _ _ h => propext (TR_inv h).2.2)

def qc {K : SimpSet} (p q : TQ K) : TQ K :=
  Quot.lift (fun a => Quot.lift (fun b => (Quot.mk _ (Tm.c a b) : TQ K))
      (fun b b' h => Quot.sound (TR.congR a b b' h)) q)
    (fun a a' h => by
      induction q using Quot.ind with
      | mk b => exact Quot.sound (TR.congL a a' b h)) p

abbrev FS1 (K : SimpSet) : Type := {q : TQ K // qwf q}

def gen {K : SimpSet} (x : K.S1) : FS1 K := ⟨Quot.mk _ (Tm.e x), trivial⟩

theorem qc_wf {K : SimpSet} (p q : TQ K) (hp : qwf p) (hq : qwf q) (h : qtgt p = qsrc q) :
    qwf (qc p q) := by
  induction p using Quot.ind with
  | mk a =>
    induction q using Quot.ind with
    | mk b => exact ⟨hp, hq, h⟩

def FreeSeg (K : SimpSet) : SimpSet where
  S0 := K.S0
  S1 := FS1 K
  S2 := {p : FS1 K × FS1 K // qtgt p.1.1 = qsrc p.2.1}
  d0 e := qtgt e.1
  d1 e := qsrc e.1
  s0 x := gen (K.s0 x)
  d20 p := p.1.2
  d21 p := ⟨qc p.1.1.1 p.1.2.1, qc_wf _ _ p.1.1.2 p.1.2.2 p.2⟩
  d22 p := p.1.1
  s10 e := ⟨(gen (K.s0 (qsrc e.1)), e), K.d0_s0 _⟩
  s11 e := ⟨(e, gen (K.s0 (qtgt e.1))), (K.d1_s0 _).symm⟩
  d0_s0 x := K.d0_s0 x
  d1_s0 x := K.d1_s0 x
  d0_d22_eq_d1_d20 p := p.2
  d1_d21_eq_d1_d22 p := by
    rcases p with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, h⟩
    induction a using Quot.ind
    induction b using Quot.ind
    rfl
  d0_d21_eq_d0_d20 p := by
    rcases p with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, h⟩
    induction a using Quot.ind
    induction b using Quot.ind
    rfl
  d20_s10 _ := rfl
  d21_s10 e := by
    rcases e with ⟨a, ha⟩
    induction a using Quot.ind with
    | mk a => exact Subtype.ext (Quot.sound (TR.unitL a ha))
  d22_s10 _ := rfl
  d20_s11 _ := rfl
  d21_s11 e := by
    rcases e with ⟨a, ha⟩
    induction a using Quot.ind with
    | mk a => exact Subtype.ext (Quot.sound (TR.unitR a ha))
  d22_s11 _ := rfl

theorem FreeSeg_segal (K : SimpSet) : IsSegalSimp (FreeSeg K) :=
  segal_of _ (fun p => p) (fun _ => rfl) (fun _ => rfl)

def unitK (K : SimpSet) : SimpMap K (FreeSeg K) where
  f0 x := x
  f1 x := gen x
  f2 t := ⟨(gen (K.d22 t), gen (K.d20 t)), K.d0_d22_eq_d1_d20 t⟩
  comm_d0 _ := rfl
  comm_d1 _ := rfl
  comm_s0 _ := rfl
  comm_d20 _ := rfl
  comm_d21 t := Subtype.ext (Quot.sound (TR.rel t))
  comm_d22 _ := rfl
  comm_s10 e := Subtype.ext (Prod.ext (congrArg gen (K.d22_s10 e).symm) (congrArg gen (K.d20_s10 e).symm))
  comm_s11 e := Subtype.ext (Prod.ext (congrArg gen (K.d22_s11 e).symm) (congrArg gen (K.d20_s11 e).symm))


noncomputable def compA {A : SimpSet} (hA : IsSegalSimp A) (x y : A.S1) (h : A.d0 x = A.d1 y) : A.S2 :=
  Classical.choose (hA.2 ⟨(x, y), h⟩)

theorem compA_spec {A : SimpSet} (hA : IsSegalSimp A) (x y : A.S1) (h : A.d0 x = A.d1 y) :
    simpSegalMap A (compA hA x y h) = ⟨(x, y), h⟩ :=
  Classical.choose_spec (hA.2 ⟨(x, y), h⟩)

theorem compA_22 {A : SimpSet} (hA : IsSegalSimp A) (x y : A.S1) (h : A.d0 x = A.d1 y) : A.d22 (compA hA x y h) = x :=
  congrArg (fun p => p.1.1) (compA_spec hA x y h)
theorem compA_20 {A : SimpSet} (hA : IsSegalSimp A) (x y : A.S1) (h : A.d0 x = A.d1 y) : A.d20 (compA hA x y h) = y :=
  congrArg (fun p => p.1.2) (compA_spec hA x y h)

theorem compA_eq {A : SimpSet} (hA : IsSegalSimp A) (x y : A.S1) (h : A.d0 x = A.d1 y) (t : A.S2) (h1 : A.d22 t = x)
    (h2 : A.d20 t = y) : compA hA x y h = t :=
  hA.1 _ _ (by rw [compA_spec]; apply Subtype.ext; apply Prod.ext; exact h1.symm; exact h2.symm)

noncomputable def cmb {A : SimpSet} (hA : IsSegalSimp A) (x y : A.S1) : A.S1 :=
  @dite _ (A.d0 x = A.d1 y) (Classical.propDecidable _) (fun h => A.d21 (compA hA x y h)) (fun _ => x)

noncomputable def interp {K A : SimpSet} (hA : IsSegalSimp A) (φ : SimpMap K A) : Tm K → A.S1
  | .e x => φ.f1 x
  | .c a b => cmb hA (interp hA φ a) (interp hA φ b)

theorem interp_c {K A : SimpSet} (hA : IsSegalSimp A) (φ : SimpMap K A) (a b : Tm K) (h : A.d0 (interp hA φ a) = A.d1 (interp hA φ b)) :
    interp hA φ (.c a b) = A.d21 (compA hA _ _ h) := by
  show cmb hA (interp hA φ a) (interp hA φ b) = _
  unfold cmb
  rw [dif_pos h]

theorem interp_ends {K A : SimpSet} (hA : IsSegalSimp A) (φ : SimpMap K A) (t : Tm K) (h : t.wf) :
    A.d1 (interp hA φ t) = φ.f0 t.src ∧ A.d0 (interp hA φ t) = φ.f0 t.tgt := by
  induction t with
  | e x => exact ⟨φ.comm_d1 x, φ.comm_d0 x⟩
  | c a b iha ihb =>
    obtain ⟨ha, hb, hab⟩ := h
    have h1 := iha ha
    have h2 := ihb hb
    have hc : A.d0 (interp hA φ a) = A.d1 (interp hA φ b) := by rw [h1.2, h2.1, hab]
    rw [interp_c hA φ a b hc]
    constructor
    · rw [A.d1_d21_eq_d1_d22, compA_22]; exact h1.1
    · rw [A.d0_d21_eq_d0_d20, compA_20]; exact h2.2

theorem interp_resp {K A : SimpSet} (hA : IsSegalSimp A) (φ : SimpMap K A) {a b : Tm K} (h : TR K a b) : interp hA φ a = interp hA φ b := by
  induction h with
  | unitL a ha =>
    have e := interp_ends hA φ a ha
    have hc : A.d0 (interp hA φ (.e (K.s0 a.src))) = A.d1 (interp hA φ a) := by
      show A.d0 (φ.f1 (K.s0 a.src)) = _
      rw [← φ.comm_s0, A.d0_s0, e.1]
    rw [interp_c hA φ _ _ hc, compA_eq hA _ _ hc (A.s10 (interp hA φ a)) ?_ (A.d20_s10 _), A.d21_s10]
    show A.d22 (A.s10 (interp hA φ a)) = φ.f1 (K.s0 a.src)
    rw [A.d22_s10, e.1, φ.comm_s0]
  | unitR a ha =>
    have e := interp_ends hA φ a ha
    have hc : A.d0 (interp hA φ a) = A.d1 (interp hA φ (.e (K.s0 a.tgt))) := by
      show _ = A.d1 (φ.f1 (K.s0 a.tgt))
      rw [← φ.comm_s0, A.d1_s0, e.2]
    rw [interp_c hA φ _ _ hc, compA_eq hA _ _ hc (A.s11 (interp hA φ a)) (A.d22_s11 _) ?_, A.d21_s11]
    show A.d20 (A.s11 (interp hA φ a)) = φ.f1 (K.s0 a.tgt)
    rw [A.d20_s11, e.2, φ.comm_s0]
  | rel t =>
    have hc : A.d0 (interp hA φ (.e (K.d22 t))) = A.d1 (interp hA φ (.e (K.d20 t))) := by
      show A.d0 (φ.f1 (K.d22 t)) = A.d1 (φ.f1 (K.d20 t))
      rw [φ.comm_d0, φ.comm_d1, K.d0_d22_eq_d1_d20]
    rw [interp_c hA φ _ _ hc, compA_eq hA _ _ hc (φ.f2 t) (φ.comm_d22 t) (φ.comm_d20 t), φ.comm_d21]
    rfl
  | congL a a' b _ ih =>
    show cmb hA (interp hA φ a) (interp hA φ b) = cmb hA (interp hA φ a') (interp hA φ b)
    rw [ih]
  | congR a b b' _ ih =>
    show cmb hA (interp hA φ a) (interp hA φ b) = cmb hA (interp hA φ a) (interp hA φ b')
    rw [ih]

noncomputable def fl1 {K A : SimpSet} (hA : IsSegalSimp A) (φ : SimpMap K A) (e : FS1 K) : A.S1 := Quot.lift (interp hA φ) (fun _ _ h => interp_resp hA φ h) e.1

theorem fl1_ends {K A : SimpSet} (hA : IsSegalSimp A) (φ : SimpMap K A) (e : FS1 K) :
    A.d1 (fl1 hA φ e) = φ.f0 (qsrc e.1) ∧ A.d0 (fl1 hA φ e) = φ.f0 (qtgt e.1) := by
  rcases e with ⟨q, hq⟩
  induction q using Quot.ind with
  | mk t => exact interp_ends hA φ t hq

noncomputable def freeLift {K A : SimpSet} (hA : IsSegalSimp A) (φ : SimpMap K A) : SimpMap (FreeSeg K) A where
  f0 := φ.f0
  f1 := fl1 hA φ
  f2 p := compA hA (fl1 hA φ p.1.1) (fl1 hA φ p.1.2)
    (by rw [(fl1_ends hA φ _).2, (fl1_ends hA φ _).1]; exact congrArg φ.f0 p.2)
  comm_d0 e := (fl1_ends hA φ e).2
  comm_d1 e := (fl1_ends hA φ e).1
  comm_s0 x := φ.comm_s0 x
  comm_d20 p := compA_20 hA _ _ _
  comm_d21 p := by
    rcases p with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, h⟩
    induction a using Quot.ind with
    | mk a =>
      induction b using Quot.ind with
      | mk b =>
        have hc : A.d0 (interp hA φ a) = A.d1 (interp hA φ b) := by
          rw [(interp_ends hA φ a ha).2, (interp_ends hA φ b hb).1]; exact congrArg φ.f0 h
        show A.d21 (compA hA (interp hA φ a) (interp hA φ b) _) = interp hA φ (.c a b)
        rw [interp_c hA φ a b hc]
  comm_d22 p := compA_22 hA _ _ _
  comm_s10 e := by
    apply (compA_eq hA _ _ _ _ _ (A.d20_s10 _)).symm
    show A.d22 (A.s10 (fl1 hA φ e)) = φ.f1 (K.s0 (qsrc e.1))
    rw [A.d22_s10, (fl1_ends hA φ e).1, φ.comm_s0]
  comm_s11 e := by
    apply (compA_eq hA _ _ _ _ (A.d22_s11 _) _).symm
    show A.d20 (A.s11 (fl1 hA φ e)) = φ.f1 (K.s0 (qtgt e.1))
    rw [A.d20_s11, (fl1_ends hA φ e).2, φ.comm_s0]

theorem freeLift_comp {K A : SimpSet} (hA : IsSegalSimp A) (φ : SimpMap K A) : SimpMap.comp (freeLift hA φ) (unitK K) = φ := by
  apply smap_ext
  · rfl
  · rfl
  · funext t
    exact compA_eq hA _ _ _ _ (φ.comm_d22 t) (φ.comm_d20 t)

theorem freeLift_uniq {K A : SimpSet} (hA : IsSegalSimp A) (φ : SimpMap K A) (ψ : SimpMap (FreeSeg K) A) (h : SimpMap.comp ψ (unitK K) = φ) :
    ψ = freeLift hA φ := by
  have h1 : ∀ e : FS1 K, ψ.f1 e = fl1 hA φ e := by
    rintro ⟨q, hq⟩
    induction q using Quot.ind with
    | mk t =>
      revert hq
      induction t with
      | e x => intro hq; exact congrArg (fun F => F.f1 x) h
      | c a b iha ihb =>
        intro hq
        obtain ⟨ha, hb, hab⟩ := hq
        have hc : A.d0 (interp hA φ a) = A.d1 (interp hA φ b) := by
          rw [(interp_ends hA φ a ha).2, (interp_ends hA φ b hb).1]; exact congrArg φ.f0 hab
        let p : (FreeSeg K).S2 := ⟨(⟨Quot.mk _ a, ha⟩, ⟨Quot.mk _ b, hb⟩), hab⟩
        have e1 : ψ.f1 ⟨Quot.mk _ (Tm.c a b), ⟨ha, hb, hab⟩⟩ = A.d21 (ψ.f2 p) := (ψ.comm_d21 p).symm
        rw [e1]
        show _ = interp hA φ (.c a b)
        rw [interp_c hA φ a b hc]
        congr 1
        exact (compA_eq hA _ _ hc _ ((ψ.comm_d22 p).trans (iha ha)) ((ψ.comm_d20 p).trans (ihb hb))).symm
  apply smap_ext
  · funext x; exact congrArg (fun F => F.f0 x) h
  · funext e; exact h1 e
  · funext p
    exact (compA_eq hA _ _ _ _ ((ψ.comm_d22 p).trans (h1 _)) ((ψ.comm_d20 p).trans (h1 _))).symm


def row0 (Z : Tuple2Simp) : SimpSet where
  S0 := Z.X0.S0
  S1 := Z.X1.S0
  S2 := Z.X2.S0
  d0 := Z.hd0.f0
  d1 := Z.hd1.f0
  s0 := Z.hs0.f0
  d20 := Z.hd20.f0
  d21 := Z.hd21.f0
  d22 := Z.hd22.f0
  s10 := Z.hs10.f0
  s11 := Z.hs11.f0
  d0_s0 := Z.hd0_hs0_0
  d1_s0 := Z.hd1_hs0_0
  d0_d22_eq_d1_d20 := Z.hd0_hd22_0
  d1_d21_eq_d1_d22 := Z.hd1_hd21_0
  d0_d21_eq_d0_d20 := Z.hd0_hd21_0
  d20_s10 := Z.hd20_hs10_0
  d21_s10 := Z.hd21_hs10_0
  d22_s10 := Z.hd22_hs10_0
  d20_s11 := Z.hd20_hs11_0
  d21_s11 := Z.hd21_hs11_0
  d22_s11 := Z.hd22_hs11_0

def cmap {S T : Type} (f : S → T) : SimpMap (constSimp S) (constSimp T) where
  f0 := f
  f1 := f
  f2 := f
  comm_d0 _ := rfl
  comm_d1 _ := rfl
  comm_s0 _ := rfl
  comm_d20 _ := rfl
  comm_d21 _ := rfl
  comm_d22 _ := rfl
  comm_s10 _ := rfl
  comm_s11 _ := rfl

def disc (H : SimpSet) : Tuple2Simp where
  X0 := constSimp H.S0
  X1 := constSimp H.S1
  X2 := constSimp H.S2
  hd0 := cmap H.d0
  hd1 := cmap H.d1
  hs0 := cmap H.s0
  hd20 := cmap H.d20
  hd21 := cmap H.d21
  hd22 := cmap H.d22
  hs10 := cmap H.s10
  hs11 := cmap H.s11
  hd0_hs0_0 := H.d0_s0
  hd0_hs0_1 := H.d0_s0
  hd0_hs0_2 := H.d0_s0
  hd1_hs0_0 := H.d1_s0
  hd1_hs0_1 := H.d1_s0
  hd1_hs0_2 := H.d1_s0
  hd0_hd22_0 := H.d0_d22_eq_d1_d20
  hd0_hd22_1 := H.d0_d22_eq_d1_d20
  hd0_hd22_2 := H.d0_d22_eq_d1_d20
  hd1_hd21_0 := H.d1_d21_eq_d1_d22
  hd1_hd21_1 := H.d1_d21_eq_d1_d22
  hd1_hd21_2 := H.d1_d21_eq_d1_d22
  hd0_hd21_0 := H.d0_d21_eq_d0_d20
  hd0_hd21_1 := H.d0_d21_eq_d0_d20
  hd0_hd21_2 := H.d0_d21_eq_d0_d20
  hd20_hs10_0 := H.d20_s10
  hd20_hs10_1 := H.d20_s10
  hd20_hs10_2 := H.d20_s10
  hd21_hs10_0 := H.d21_s10
  hd21_hs10_1 := H.d21_s10
  hd21_hs10_2 := H.d21_s10
  hd22_hs10_0 := H.d22_s10
  hd22_hs10_1 := H.d22_s10
  hd22_hs10_2 := H.d22_s10
  hd20_hs11_0 := H.d20_s11
  hd20_hs11_1 := H.d20_s11
  hd20_hs11_2 := H.d20_s11
  hd21_hs11_0 := H.d21_s11
  hd21_hs11_1 := H.d21_s11
  hd21_hs11_2 := H.d21_s11
  hd22_hs11_0 := H.d22_s11
  hd22_hs11_1 := H.d22_s11
  hd22_hs11_2 := H.d22_s11

theorem disc_segal (H : SimpSet) (hH : IsSegalSimp H) : IsTuple2Segal (disc H) :=
  ⟨constSimp_segal _, constSimp_segal _, constSimp_segal _, hH, hH, hH⟩

theorem disc_vd (H : SimpSet) : IsVertDiscrete (disc H) :=
  ⟨const_constSimp _, const_constSimp _, const_constSimp _⟩

def toConst (A : SimpSet) (hA : IsConstSimp A) {T : Type} (h : A.S0 → T) : SimpMap A (constSimp T) where
  f0 := h
  f1 e := h (A.d0 e)
  f2 t := h (A.d0 (A.d20 t))
  comm_d0 _ := rfl
  comm_d1 e := by show h (A.d0 e) = h (A.d1 e); rw [const_d1 hA]
  comm_s0 x := by show h x = h (A.d0 (A.s0 x)); rw [A.d0_s0]
  comm_d20 _ := rfl
  comm_d21 t := by show h (A.d0 (A.d20 t)) = h (A.d0 (A.d21 t)); rw [A.d0_d21_eq_d0_d20]
  comm_d22 t := by show h (A.d0 (A.d20 t)) = h (A.d0 (A.d22 t)); rw [A.d0_d22_eq_d1_d20, const_d1 hA]
  comm_s10 e := by show h (A.d0 e) = h (A.d0 (A.d20 (A.s10 e))); rw [A.d20_s10]
  comm_s11 e := by show h (A.d0 e) = h (A.d0 (A.d20 (A.s11 e))); rw [A.d20_s11, A.d0_s0]

def toDisc (Z : Tuple2Simp) (hZ : IsVertDiscrete Z) {H : SimpSet} (φ : SimpMap (row0 Z) H) :
    Tuple2Map Z (disc H) where
  m0 := toConst Z.X0 hZ.1 φ.f0
  m1 := toConst Z.X1 hZ.2.1 φ.f1
  m2 := toConst Z.X2 hZ.2.2 φ.f2
  comm_hd0_0 x := φ.comm_d0 x
  comm_hd0_1 x := by show H.d0 (φ.f1 _) = φ.f0 _; rw [Z.hd0.comm_d0]; exact φ.comm_d0 _
  comm_hd0_2 x := by show H.d0 (φ.f1 _) = φ.f0 _; rw [Z.hd0.comm_d20, Z.hd0.comm_d0]; exact φ.comm_d0 _
  comm_hd1_0 x := φ.comm_d1 x
  comm_hd1_1 x := by show H.d1 (φ.f1 _) = φ.f0 _; rw [Z.hd1.comm_d0]; exact φ.comm_d1 _
  comm_hd1_2 x := by show H.d1 (φ.f1 _) = φ.f0 _; rw [Z.hd1.comm_d20, Z.hd1.comm_d0]; exact φ.comm_d1 _
  comm_hs0_0 x := φ.comm_s0 x
  comm_hs0_1 x := by show H.s0 (φ.f0 _) = φ.f1 _; rw [Z.hs0.comm_d0]; exact φ.comm_s0 _
  comm_hs0_2 x := by show H.s0 (φ.f0 _) = φ.f1 _; rw [Z.hs0.comm_d20, Z.hs0.comm_d0]; exact φ.comm_s0 _
  comm_hd20_0 x := φ.comm_d20 x
  comm_hd20_1 x := by show H.d20 (φ.f2 _) = φ.f1 _; rw [Z.hd20.comm_d0]; exact φ.comm_d20 _
  comm_hd20_2 x := by show H.d20 (φ.f2 _) = φ.f1 _; rw [Z.hd20.comm_d20, Z.hd20.comm_d0]; exact φ.comm_d20 _
  comm_hd21_0 x := φ.comm_d21 x
  comm_hd21_1 x := by show H.d21 (φ.f2 _) = φ.f1 _; rw [Z.hd21.comm_d0]; exact φ.comm_d21 _
  comm_hd21_2 x := by show H.d21 (φ.f2 _) = φ.f1 _; rw [Z.hd21.comm_d20, Z.hd21.comm_d0]; exact φ.comm_d21 _
  comm_hd22_0 x := φ.comm_d22 x
  comm_hd22_1 x := by show H.d22 (φ.f2 _) = φ.f1 _; rw [Z.hd22.comm_d0]; exact φ.comm_d22 _
  comm_hd22_2 x := by show H.d22 (φ.f2 _) = φ.f1 _; rw [Z.hd22.comm_d20, Z.hd22.comm_d0]; exact φ.comm_d22 _
  comm_hs10_0 x := φ.comm_s10 x
  comm_hs10_1 x := by show H.s10 (φ.f1 _) = φ.f2 _; rw [Z.hs10.comm_d0]; exact φ.comm_s10 _
  comm_hs10_2 x := by show H.s10 (φ.f1 _) = φ.f2 _; rw [Z.hs10.comm_d20, Z.hs10.comm_d0]; exact φ.comm_s10 _
  comm_hs11_0 x := φ.comm_s11 x
  comm_hs11_1 x := by show H.s11 (φ.f1 _) = φ.f2 _; rw [Z.hs11.comm_d0]; exact φ.comm_s11 _
  comm_hs11_2 x := by show H.s11 (φ.f1 _) = φ.f2 _; rw [Z.hs11.comm_d20, Z.hs11.comm_d0]; exact φ.comm_s11 _

def fromDisc {H : SimpSet} (Y : Tuple2Simp) (hY : IsVertDiscrete Y) (ψ : SimpMap H (row0 Y)) :
    Tuple2Map (disc H) Y where
  m0 := fromConst Y.X0 hY.1 ψ.f0
  m1 := fromConst Y.X1 hY.2.1 ψ.f1
  m2 := fromConst Y.X2 hY.2.2 ψ.f2
  comm_hd0_0 x := ψ.comm_d0 x
  comm_hd0_1 x := (Y.hd0.comm_s0 _).symm.trans (congrArg Y.X0.s0 (ψ.comm_d0 x))
  comm_hd0_2 x := (Y.hd0.comm_s10 _).symm.trans (congrArg Y.X0.s10 ((Y.hd0.comm_s0 _).symm.trans (congrArg Y.X0.s0 (ψ.comm_d0 x))))
  comm_hd1_0 x := ψ.comm_d1 x
  comm_hd1_1 x := (Y.hd1.comm_s0 _).symm.trans (congrArg Y.X0.s0 (ψ.comm_d1 x))
  comm_hd1_2 x := (Y.hd1.comm_s10 _).symm.trans (congrArg Y.X0.s10 ((Y.hd1.comm_s0 _).symm.trans (congrArg Y.X0.s0 (ψ.comm_d1 x))))
  comm_hs0_0 x := ψ.comm_s0 x
  comm_hs0_1 x := (Y.hs0.comm_s0 _).symm.trans (congrArg Y.X1.s0 (ψ.comm_s0 x))
  comm_hs0_2 x := (Y.hs0.comm_s10 _).symm.trans (congrArg Y.X1.s10 ((Y.hs0.comm_s0 _).symm.trans (congrArg Y.X1.s0 (ψ.comm_s0 x))))
  comm_hd20_0 x := ψ.comm_d20 x
  comm_hd20_1 x := (Y.hd20.comm_s0 _).symm.trans (congrArg Y.X1.s0 (ψ.comm_d20 x))
  comm_hd20_2 x := (Y.hd20.comm_s10 _).symm.trans (congrArg Y.X1.s10 ((Y.hd20.comm_s0 _).symm.trans (congrArg Y.X1.s0 (ψ.comm_d20 x))))
  comm_hd21_0 x := ψ.comm_d21 x
  comm_hd21_1 x := (Y.hd21.comm_s0 _).symm.trans (congrArg Y.X1.s0 (ψ.comm_d21 x))
  comm_hd21_2 x := (Y.hd21.comm_s10 _).symm.trans (congrArg Y.X1.s10 ((Y.hd21.comm_s0 _).symm.trans (congrArg Y.X1.s0 (ψ.comm_d21 x))))
  comm_hd22_0 x := ψ.comm_d22 x
  comm_hd22_1 x := (Y.hd22.comm_s0 _).symm.trans (congrArg Y.X1.s0 (ψ.comm_d22 x))
  comm_hd22_2 x := (Y.hd22.comm_s10 _).symm.trans (congrArg Y.X1.s10 ((Y.hd22.comm_s0 _).symm.trans (congrArg Y.X1.s0 (ψ.comm_d22 x))))
  comm_hs10_0 x := ψ.comm_s10 x
  comm_hs10_1 x := (Y.hs10.comm_s0 _).symm.trans (congrArg Y.X2.s0 (ψ.comm_s10 x))
  comm_hs10_2 x := (Y.hs10.comm_s10 _).symm.trans (congrArg Y.X2.s10 ((Y.hs10.comm_s0 _).symm.trans (congrArg Y.X2.s0 (ψ.comm_s10 x))))
  comm_hs11_0 x := ψ.comm_s11 x
  comm_hs11_1 x := (Y.hs11.comm_s0 _).symm.trans (congrArg Y.X2.s0 (ψ.comm_s11 x))
  comm_hs11_2 x := (Y.hs11.comm_s10 _).symm.trans (congrArg Y.X2.s10 ((Y.hs11.comm_s0 _).symm.trans (congrArg Y.X2.s0 (ψ.comm_s11 x))))

def rowMap {Z Y : Tuple2Simp} (F : Tuple2Map Z Y) : SimpMap (row0 Z) (row0 Y) where
  f0 := F.m0.f0
  f1 := F.m1.f0
  f2 := F.m2.f0
  comm_d0 := F.comm_hd0_0
  comm_d1 := F.comm_hd1_0
  comm_s0 := F.comm_hs0_0
  comm_d20 := F.comm_hd20_0
  comm_d21 := F.comm_hd21_0
  comm_d22 := F.comm_hd22_0
  comm_s10 := F.comm_hs10_0
  comm_s11 := F.comm_hs11_0

def rowMapD {H : SimpSet} {Y : Tuple2Simp} (F : Tuple2Map (disc H) Y) : SimpMap H (row0 Y) where
  f0 := F.m0.f0
  f1 := F.m1.f0
  f2 := F.m2.f0
  comm_d0 := F.comm_hd0_0
  comm_d1 := F.comm_hd1_0
  comm_s0 := F.comm_hs0_0
  comm_d20 := F.comm_hd20_0
  comm_d21 := F.comm_hd21_0
  comm_d22 := F.comm_hd22_0
  comm_s10 := F.comm_hs10_0
  comm_s11 := F.comm_hs11_0

def idS (A : SimpSet) : SimpMap A A where
  f0 x := x
  f1 x := x
  f2 x := x
  comm_d0 _ := rfl
  comm_d1 _ := rfl
  comm_s0 _ := rfl
  comm_d20 _ := rfl
  comm_d21 _ := rfl
  comm_d22 _ := rfl
  comm_s10 _ := rfl
  comm_s11 _ := rfl

def idT (Z : Tuple2Simp) : Tuple2Map Z Z where
  m0 := idS _
  m1 := idS _
  m2 := idS _
  comm_hd0_0 _ := rfl
  comm_hd0_1 _ := rfl
  comm_hd0_2 _ := rfl
  comm_hd1_0 _ := rfl
  comm_hd1_1 _ := rfl
  comm_hd1_2 _ := rfl
  comm_hs0_0 _ := rfl
  comm_hs0_1 _ := rfl
  comm_hs0_2 _ := rfl
  comm_hd20_0 _ := rfl
  comm_hd20_1 _ := rfl
  comm_hd20_2 _ := rfl
  comm_hd21_0 _ := rfl
  comm_hd21_1 _ := rfl
  comm_hd21_2 _ := rfl
  comm_hd22_0 _ := rfl
  comm_hd22_1 _ := rfl
  comm_hd22_2 _ := rfl
  comm_hs10_0 _ := rfl
  comm_hs10_1 _ := rfl
  comm_hs10_2 _ := rfl
  comm_hs11_0 _ := rfl
  comm_hs11_1 _ := rfl
  comm_hs11_2 _ := rfl

theorem row0_segal (Y : Tuple2Simp) (hY : IsTuple2Segal Y) : IsSegalSimp (row0 Y) := hY.2.2.2.1

noncomputable def GF (Z : Tuple2Simp) : (W : Tuple2Simp) × Tuple2Map Z W :=
  @dite _ (IsVertDiscrete Z) (Classical.propDecidable _)
    (fun h => ⟨disc (FreeSeg (row0 Z)), toDisc Z h (unitK (row0 Z))⟩) (fun _ => ⟨Z, idT Z⟩)

theorem GF_vd (Z : Tuple2Simp) (h : IsVertDiscrete Z) :
    GF Z = ⟨disc (FreeSeg (row0 Z)), toDisc Z h (unitK (row0 Z))⟩ := dif_pos h

theorem F_univ (Z : Tuple2Simp) (hZ : IsVertDiscrete Z) (Y : Tuple2Simp) (hY : IsFold2Segal Y)
    (hYv : IsVertDiscrete Y) (f : Tuple2Map Z Y) :
    ∃ g : Tuple2Map (disc (FreeSeg (row0 Z))) Y,
      Tuple2Map.comp g (toDisc Z hZ (unitK (row0 Z))) = f ∧
      ∀ g' : Tuple2Map (disc (FreeSeg (row0 Z))) Y,
        Tuple2Map.comp g' (toDisc Z hZ (unitK (row0 Z))) = f → g' = g := by
  have hS := row0_segal Y hY.1
  have hc := freeLift_comp hS (rowMap f)
  refine ⟨fromDisc Y hYv (freeLift hS (rowMap f)), ?_, ?_⟩
  · apply tmap_ext <;> apply smap_ext
    · funext x; exact congrArg (fun F => F.f0 x) hc
    · funext e; exact ((congrArg (fun F => Y.X0.s0 (F.f0 (Z.X0.d0 e))) hc).trans
        (to_const_f1 hYv.1 f.m0 e).symm)
    · funext t; exact ((congrArg (fun F => Y.X0.s10 (Y.X0.s0 (F.f0 (Z.X0.d0 (Z.X0.d20 t))))) hc).trans
        (to_const_f2 hYv.1 f.m0 t).symm)
    · funext x; exact congrArg (fun F => F.f1 x) hc
    · funext e; exact ((congrArg (fun F => Y.X1.s0 (F.f1 (Z.X1.d0 e))) hc).trans
        (to_const_f1 hYv.2.1 f.m1 e).symm)
    · funext t; exact ((congrArg (fun F => Y.X1.s10 (Y.X1.s0 (F.f1 (Z.X1.d0 (Z.X1.d20 t))))) hc).trans
        (to_const_f2 hYv.2.1 f.m1 t).symm)
    · funext x; exact congrArg (fun F => F.f2 x) hc
    · funext e; exact ((congrArg (fun F => Y.X2.s0 (F.f2 (Z.X2.d0 e))) hc).trans
        (to_const_f1 hYv.2.2 f.m2 e).symm)
    · funext t; exact ((congrArg (fun F => Y.X2.s10 (Y.X2.s0 (F.f2 (Z.X2.d0 (Z.X2.d20 t))))) hc).trans
        (to_const_f2 hYv.2.2 f.m2 t).symm)
  · intro g' hg'
    have hu := freeLift_uniq hS (rowMap f) (rowMapD g') (by
      apply smap_ext
      · funext x; exact congrArg (fun F => F.m0.f0 x) hg'
      · funext x; exact congrArg (fun F => F.m1.f0 x) hg'
      · funext x; exact congrArg (fun F => F.m2.f0 x) hg')
    apply tmap_ext
    · exact from_const_ext (fun x => congrArg (fun F => F.f0 x) hu)
    · exact from_const_ext (fun x => congrArg (fun F => F.f1 x) hu)
    · exact from_const_ext (fun x => congrArg (fun F => F.f2 x) hu)

theorem pillar4B : ∃ (F : Tuple2Simp → Tuple2Simp) (u : ∀ Z, Tuple2Map Z (F Z)),
        (∀ Z, IsVertDiscrete Z → IsFold2Segal (F Z) ∧ IsVertDiscrete (F Z)) ∧
        (∀ (Z Y : Tuple2Simp), IsVertDiscrete Z → IsFold2Segal Y → IsVertDiscrete Y →
          ∀ f : Tuple2Map Z Y,
            ∃ g : Tuple2Map (F Z) Y,
              Tuple2Map.comp g (u Z) = f ∧
              ∀ g' : Tuple2Map (F Z) Y, Tuple2Map.comp g' (u Z) = f → g' = g) ∧
        (∃ e : (F (LP counterExX)).X1.S0,
          (F (LP counterExX)).hd1.f0 e =
            (u (LP counterExX)).m0.f0 ((etaL counterExX).m0.f0 (⟨0, by decide⟩ : Fin 4)) ∧
          (F (LP counterExX)).hd0.f0 e =
            (u (LP counterExX)).m0.f0 ((etaL counterExX).m0.f0 (⟨3, by decide⟩ : Fin 4))) := by
  refine ⟨fun Z => (GF Z).1, fun Z => (GF Z).2, ?_, ?_, ?_⟩
  · intro Z hZ
    dsimp only
    rw [GF_vd Z hZ]
    exact ⟨⟨disc_segal _ (FreeSeg_segal _), const_constSimp _⟩, disc_vd _⟩
  · intro Z Y hZ hY hYv f
    dsimp only
    rw [GF_vd Z hZ]
    exact F_univ Z hZ Y hY hYv f
  · dsimp only
    rw [GF_vd _ LP_ce_vd]
    refine ⟨⟨Quot.mk _ (Tm.c (Tm.e (Quot.mk (Q1 counterExX).r0 CeHEdge.f01))
      (Tm.e (Quot.mk (Q1 counterExX).r0 CeHEdge.g23))), ⟨trivial, trivial, cls12⟩⟩, rfl, rfl⟩

theorem solution_main : type_of% @OMA.S_mo_509906.main :=
  ⟨pillar1, LP, etaL, fun _ => rfl, fun _ => const_constSimp _, LP_univ,
    ⟨ce_segal, ce_not_fold, LP_ce_not_segal, LP_ce_vd, LP_ce_noedge⟩, pillar4A, pillar4B⟩

end OMA.P_mo_509906

theorem OMA.solution : type_of% @OMA.S_mo_509906.main := OMA.P_mo_509906.solution_main
