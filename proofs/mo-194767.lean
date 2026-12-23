import OMAStatements.S_mo_194767
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_194767

namespace OMA.X257M

instance zeroInst (G : AbGrp) : Zero G.Carrier := ⟨G.zero⟩
instance addInst (G : AbGrp) : Add G.Carrier := ⟨G.add⟩
instance negInst (G : AbGrp) : Neg G.Carrier := ⟨G.neg⟩

instance acgInst (G : AbGrp) : AddCommGroup G.Carrier where
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := G.add_zero
  add_comm := G.add_comm
  neg_add_cancel := G.neg_add_cancel
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem g_add (G : AbGrp) (x y : G.Carrier) : G.add x y = x + y := rfl
theorem g_zero (G : AbGrp) : G.zero = 0 := rfl
theorem g_neg (G : AbGrp) (x : G.Carrier) : G.neg x = -x := rfl
theorem g_sub (G : AbGrp) (x y : G.Carrier) : G.sub x y = x - y := (sub_eq_add_neg x y).symm

def toHom {A B : AbGrp} (f : LinMap A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

theorem lm_add {A B : AbGrp} (f : LinMap A B) (x y : A.Carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y
theorem lm_zero {A B : AbGrp} (f : LinMap A B) : f.toFun 0 = 0 := (toHom f).map_zero
theorem lm_neg {A B : AbGrp} (f : LinMap A B) (x : A.Carrier) : f.toFun (-x) = -f.toFun x :=
  (toHom f).map_neg x
theorem lm_sub {A B : AbGrp} (f : LinMap A B) (x y : A.Carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := (toHom f).map_sub x y

def bilL {A B C : AbGrp} (μ : BilinMap A B C) (y : B.Carrier) : A.Carrier →+ C.Carrier :=
  AddMonoidHom.mk' (fun x => μ.toFun x y) (fun a b => μ.map_add_left a b y)
def bilR {A B C : AbGrp} (μ : BilinMap A B C) (x : A.Carrier) : B.Carrier →+ C.Carrier :=
  AddMonoidHom.mk' (fun y => μ.toFun x y) (fun a b => μ.map_add_right x a b)

theorem bl_add {A B C : AbGrp} (μ : BilinMap A B C) (x x' : A.Carrier) (y : B.Carrier) :
    μ.toFun (x + x') y = μ.toFun x y + μ.toFun x' y := μ.map_add_left x x' y
theorem br_add {A B C : AbGrp} (μ : BilinMap A B C) (x : A.Carrier) (y y' : B.Carrier) :
    μ.toFun x (y + y') = μ.toFun x y + μ.toFun x y' := μ.map_add_right x y y'
theorem bl_zero {A B C : AbGrp} (μ : BilinMap A B C) (y : B.Carrier) :
    μ.toFun 0 y = 0 := (bilL μ y).map_zero
theorem br_zero {A B C : AbGrp} (μ : BilinMap A B C) (x : A.Carrier) :
    μ.toFun x 0 = 0 := (bilR μ x).map_zero
theorem bl_neg {A B C : AbGrp} (μ : BilinMap A B C) (x : A.Carrier) (y : B.Carrier) :
    μ.toFun (-x) y = -μ.toFun x y := (bilL μ y).map_neg x
theorem br_neg {A B C : AbGrp} (μ : BilinMap A B C) (x : A.Carrier) (y : B.Carrier) :
    μ.toFun x (-y) = -μ.toFun x y := (bilR μ x).map_neg y
theorem bl_sub {A B C : AbGrp} (μ : BilinMap A B C) (x x' : A.Carrier) (y : B.Carrier) :
    μ.toFun (x - x') y = μ.toFun x y - μ.toFun x' y := (bilL μ y).map_sub x x'
theorem br_sub {A B C : AbGrp} (μ : BilinMap A B C) (x : A.Carrier) (y y' : B.Carrier) :
    μ.toFun x (y - y') = μ.toFun x y - μ.toFun x y' := (bilR μ x).map_sub y y'

theorem lcomb {G : Type*} [AddCommGroup G] {a b c d : G} (h : a = b)
    (e : c - d = a - b) : c = d := by
  rw [h, sub_self] at e; exact sub_eq_zero.mp e

theorem lcombN {G : Type*} [AddCommGroup G] {a b c d : G} (h : a = b)
    (e : c - d = b - a) : c = d := by
  rw [h, sub_self] at e; exact sub_eq_zero.mp e

theorem linExt {A B : AbGrp} {f g : LinMap A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

theorem linEqZero {A B : AbGrp} (f : LinMap A B) : f = linZero ↔ ∀ x, f.toFun x = 0 := by
  constructor
  · intro h x; rw [h]; rfl
  · intro h; exact linExt h

theorem pFirst (A : AssocAlg) (μ : BilinMap A.G A.G A.G) :
    IsFirstOrderDef A μ ↔ IsHoch2Cocycle A μ := by
  constructor
  · intro h x y z
    have h2 := congrArg Prod.snd (h (x, 0) (y, 0) (z, 0))
    simp only [dualMul, g_add, g_zero, g_neg, g_sub, bl_add, br_add, bl_zero, br_zero,
      bl_neg, br_neg, bl_sub, br_sub, add_zero, zero_add] at h2
    unfold hochDelta2
    simp only [g_add, g_zero, g_neg, g_sub]
    first
      | (refine lcomb h2 ?_; abel1)
      | (refine lcombN h2 ?_; abel1)
  · intro h p q r
    have rc : ∀ x y z, A.mul.toFun (μ.toFun x y) z =
        A.mul.toFun x (μ.toFun y z) - μ.toFun (A.mul.toFun x y) z + μ.toFun x (A.mul.toFun y z) := by
      intro x y z
      have h2 := h x y z
      unfold hochDelta2 at h2
      simp only [g_add, g_zero, g_neg, g_sub] at h2
      first
        | (refine lcomb h2 ?_; abel1)
        | (refine lcombN h2 ?_; abel1)
    unfold dualMul
    refine Prod.ext (A.mul_assoc _ _ _) ?_
    simp only [g_add, g_zero, g_neg, g_sub, bl_add, br_add, bl_zero, br_zero,
      bl_neg, br_neg, bl_sub, br_sub, rc, A.mul_assoc]
    abel

theorem pGauge (A : AssocAlg) (μ₁ μ₁' : BilinMap A.G A.G A.G) (f : LinMap A.G A.G) :
    IsGaugeEquiv A μ₁ μ₁' f ↔
      ∀ x y, A.G.sub (μ₁.toFun x y) (μ₁'.toFun x y) = hochDelta1 A f x y := by
  constructor
  · intro h x y
    have h2 := congrArg Prod.snd (h (x, 0) (y, 0))
    simp only [dualGauge, dualMul, g_add, g_zero, g_neg, g_sub, bl_add, br_add, bl_zero, br_zero,
      bl_neg, br_neg, bl_sub, br_sub, lm_zero, add_zero, zero_add] at h2
    unfold hochDelta1
    simp only [g_add, g_zero, g_neg, g_sub]
    first
      | (refine lcomb h2 ?_; abel1)
      | (refine lcombN h2 ?_; abel1)
  · intro h p q
    have h2 := h p.1 q.1
    unfold hochDelta1 at h2
    simp only [g_add, g_zero, g_neg, g_sub] at h2
    unfold dualGauge dualMul
    refine Prod.ext rfl ?_
    simp only [g_add, g_zero, g_neg, g_sub, bl_add, br_add, bl_zero, br_zero,
      bl_neg, br_neg, bl_sub, br_sub]
    first
      | (refine lcomb h2 ?_; abel1)
      | (refine lcombN h2 ?_; abel1)

theorem pDelta (A : AssocAlg) (f : LinMap A.G A.G) (x y z : A.G.Carrier) :
    A.G.sub
        (A.G.add (A.G.sub (A.mul.toFun x (hochDelta1 A f y z)) (hochDelta1 A f (A.mul.toFun x y) z))
                 (hochDelta1 A f x (A.mul.toFun y z)))
        (A.mul.toFun (hochDelta1 A f x y) z) = A.G.zero := by
  unfold hochDelta1
  simp only [g_add, g_zero, g_neg, g_sub, bl_add, br_add, bl_zero, br_zero,
      bl_neg, br_neg, bl_sub, br_sub, A.mul_assoc]
  abel

theorem pSecond (A : AssocAlg) (μ₁ μ₂ : BilinMap A.G A.G A.G) :
    IsSecondOrderDef A μ₁ μ₂ ↔
      IsHoch2Cocycle A μ₁ ∧ ∀ x y z, gerstObstruction μ₁ x y z = hochDelta2 A μ₂ x y z := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro x y z
      have h2 := congrArg (fun t => t.2.1) (h (x, 0, 0) (y, 0, 0) (z, 0, 0))
      simp only [trunc3Mul, g_add, g_zero, g_neg, g_sub, bl_add, br_add, bl_zero, br_zero,
        bl_neg, br_neg, bl_sub, br_sub, add_zero, zero_add] at h2
      unfold hochDelta2
      simp only [g_add, g_zero, g_neg, g_sub]
      first
        | (refine lcomb h2 ?_; abel1)
        | (refine lcombN h2 ?_; abel1)
    · intro x y z
      have h2 := congrArg (fun t => t.2.2) (h (x, 0, 0) (y, 0, 0) (z, 0, 0))
      simp only [trunc3Mul, g_add, g_zero, g_neg, g_sub, bl_add, br_add, bl_zero, br_zero,
        bl_neg, br_neg, bl_sub, br_sub, add_zero, zero_add] at h2
      unfold hochDelta2 gerstObstruction
      simp only [g_add, g_zero, g_neg, g_sub]
      first
        | (refine lcomb h2 ?_; abel1)
        | (refine lcombN h2 ?_; abel1)
  · rintro ⟨h, ho⟩ p q r
    have rc : ∀ x y z, A.mul.toFun (μ₁.toFun x y) z =
        A.mul.toFun x (μ₁.toFun y z) - μ₁.toFun (A.mul.toFun x y) z + μ₁.toFun x (A.mul.toFun y z) := by
      intro x y z
      have h2 := h x y z
      unfold hochDelta2 at h2
      simp only [g_add, g_zero, g_neg, g_sub] at h2
      first
        | (refine lcomb h2 ?_; abel1)
        | (refine lcombN h2 ?_; abel1)
    have ro : ∀ x y z, μ₁.toFun (μ₁.toFun x y) z = μ₁.toFun x (μ₁.toFun y z) +
        (A.mul.toFun x (μ₂.toFun y z) - μ₂.toFun (A.mul.toFun x y) z + μ₂.toFun x (A.mul.toFun y z)
          - A.mul.toFun (μ₂.toFun x y) z) := by
      intro x y z
      have h2 := ho x y z
      unfold hochDelta2 gerstObstruction at h2
      simp only [g_add, g_zero, g_neg, g_sub] at h2
      first
        | (refine lcomb h2 ?_; abel1)
        | (refine lcombN h2 ?_; abel1)
    unfold trunc3Mul
    refine Prod.ext (A.mul_assoc _ _ _) (Prod.ext ?_ ?_)
    · simp only [g_add, g_zero, g_neg, g_sub, bl_add, br_add, bl_zero, br_zero,
        bl_neg, br_neg, bl_sub, br_sub, rc, A.mul_assoc]
      abel
    · simp only [g_add, g_zero, g_neg, g_sub, bl_add, br_add, bl_zero, br_zero,
        bl_neg, br_neg, bl_sub, br_sub, rc, ro, A.mul_assoc]
      abel

theorem eqOfSubEq {R : Type*} [Ring R] {a b c : R} (h : c = 0) (e : a - b = c) : a = b := by
  rw [h] at e; exact sub_eq_zero.mp e

theorem keyK {R : Type*} [Ring R] (d δ h e X Nn : R)
    (hZ2 : d*δ + δ*d + δ*δ = 0) (hZ3 : d*h + h*d + e - 1 = 0)
    (hX1 : X + δ*h*X - δ = 0) (hN : Nn * (1 + δ*h) = 1) :
    d*X + X*d + X*e*X = 0 := by
  have key : (d*X + X*d + X*e*X) + δ*h*(d*X + X*d + X*e*X) =
      d*(X + δ*h*X - δ) + (d*δ + δ*d + δ*δ) - (d*δ + δ*d + δ*δ)*h*X
        + δ*(d*h + h*d + e - 1)*X + δ*(X + δ*h*X - δ) + (X + δ*h*X - δ)*d
        + (X + δ*h*X - δ)*e*X := by noncomm_ring
  rw [hZ2, hZ3, hX1] at key
  simp only [mul_zero, zero_mul, add_zero, sub_zero] at key
  calc d*X + X*d + X*e*X = Nn * (1 + δ*h) * (d*X + X*d + X*e*X) := by rw [hN, one_mul]
    _ = Nn * ((d*X + X*d + X*e*X) + δ*h*(d*X + X*d + X*e*X)) := by noncomm_ring
    _ = 0 := by rw [key, mul_zero]

theorem tailR {R : Type*} [Ring R] {a b c : R} (h : a * b = c) (y : R) : a * (b * y) = c * y := by
  rw [← mul_assoc, h]

theorem hplRing {R : Type*} [Ring R] (d δ h e X : R)
    (hdd : d*d = 0) (hhh : h*h = 0) (hee : e*e = e) (heh : e*h = 0) (hhe : h*e = 0)
    (hde : d*e = e*d) (hdδ : d*δ = -(δ*d) - δ*δ) (hdh : d*h = 1 - e - h*d)
    (hX1 : δ*h*X = δ - X) (hX2 : X*h*δ = δ - X) (hK : d*X = -(X*d) - X*e*X) :
    (d*e + e*X*e)*(d*e + e*X*e) = 0 ∧
    (d+δ)*((1 - h*X)*e) = ((1 - h*X)*e)*(d*e + e*X*e) ∧
    (e*(1 - X*h))*(d+δ) = (d*e + e*X*e)*(e*(1 - X*h)) ∧
    (e*(1 - X*h))*((1 - h*X)*e) = e ∧
    (d+δ)*(h - h*X*h) + (h - h*X*h)*(d+δ) = 1 - ((1 - h*X)*e)*(e*(1 - X*h)) ∧
    (h - h*X*h)*(h - h*X*h) = 0 ∧
    (e*(1 - X*h))*(h - h*X*h) = 0 ∧
    (h - h*X*h)*((1 - h*X)*e) = 0 := by
  have hX1' : δ*(h*X) = δ - X := by rw [← mul_assoc, hX1]
  have hX2' : X*(h*δ) = δ - X := by rw [← mul_assoc, hX2]
  have r := And.intro (tailR hdd) (And.intro (tailR hhh) (And.intro (tailR hee)
    (And.intro (tailR heh) (And.intro (tailR hhe) (And.intro (tailR hde)
    (And.intro (tailR hdδ) (And.intro (tailR hdh) (tailR hK))))))))
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r11⟩ := r
  have r9 : ∀ y, δ*(h*(X*y)) = (δ - X)*y := fun y => by rw [← hX1, mul_assoc, mul_assoc]
  have r10 : ∀ y, X*(h*(δ*y)) = (δ - X)*y := fun y => by rw [← hX2, mul_assoc, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, mul_one, one_mul, mul_assoc,
      hdd, hhh, hee, heh, hhe, hde, hdδ, hdh, hX1', hX2', hK, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
      mul_zero, zero_mul, neg_neg, neg_zero, add_zero, zero_add, sub_zero, zero_sub]
    try abel

theorem neumannRing {R : Type*} [Ring R] (P : R) (N : ℕ → R) (h0 : N 0 = 0)
    (hs : ∀ k, N (k+1) = 1 - P * N k) :
    ∀ k, (1+P) * N k = 1 - (-P)^k ∧ N k * (1+P) = 1 - (-P)^k := by
  intro k
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [hs, pow_succ']
    constructor
    · calc (1 + P) * (1 - P * N k) = 1 + P - P * ((1 + P) * N k) := by noncomm_ring
        _ = 1 - -P * (-P)^k := by rw [ih.1]; noncomm_ring
    · calc (1 - P * N k) * (1 + P) = 1 + P - P * (N k * (1 + P)) := by noncomm_ring
        _ = 1 - -P * (-P)^k := by rw [ih.2]; noncomm_ring

theorem pMC (C : ChainCpx) (δ : LinMap C.G C.G) : IsPerturbation C δ ↔ IsMaurerCartan C δ := by
  have hdd : ∀ x, C.d.toFun (C.d.toFun x) = 0 := fun x => congrArg (fun f => f.toFun x) C.d_sq
  unfold IsPerturbation IsMaurerCartan
  rw [linEqZero, linEqZero]
  have key : ∀ x, (linComp (linAdd C.d δ) (linAdd C.d δ)).toFun x =
      (linAdd (linAdd (linComp C.d δ) (linComp δ C.d)) (linComp δ δ)).toFun x := by
    intro x
    show C.G.add (C.d.toFun (C.G.add (C.d.toFun x) (δ.toFun x)))
        (δ.toFun (C.G.add (C.d.toFun x) (δ.toFun x))) =
      C.G.add (C.G.add (C.d.toFun (δ.toFun x)) (δ.toFun (C.d.toFun x))) (δ.toFun (δ.toFun x))
    simp only [g_add, lm_add, hdd]
    abel
  simp only [key]

theorem pTrunc (C : ChainCpx) (δ₁ δ₂ : LinMap C.G C.G) :
    IsPerturbation (trunc3Cpx C) (trunc3PertOp C δ₁ δ₂) ↔
      linAdd (linComp C.d δ₁) (linComp δ₁ C.d) = linZero ∧
      linAdd (linAdd (linComp C.d δ₂) (linComp δ₂ C.d)) (linComp δ₁ δ₁) = linZero := by
  have hdd : ∀ x, C.d.toFun (C.d.toFun x) = 0 := fun x => congrArg (fun f => f.toFun x) C.d_sq
  unfold IsPerturbation
  rw [linEqZero, linEqZero, linEqZero]
  have key : ∀ a b c : C.G.Carrier,
      (linComp (linAdd (trunc3Cpx C).d (trunc3PertOp C δ₁ δ₂))
        (linAdd (trunc3Cpx C).d (trunc3PertOp C δ₁ δ₂))).toFun (a, b, c) =
      ((0 : C.G.Carrier),
        C.d.toFun (δ₁.toFun a) + δ₁.toFun (C.d.toFun a),
        (C.d.toFun (δ₁.toFun b) + δ₁.toFun (C.d.toFun b)) +
          ((C.d.toFun (δ₂.toFun a) + δ₂.toFun (C.d.toFun a)) + δ₁.toFun (δ₁.toFun a))) := by
    intro a b c
    show (C.G.add (C.d.toFun (C.G.add (C.d.toFun a) C.G.zero)) C.G.zero,
      C.G.add (C.d.toFun (C.G.add (C.d.toFun b) (δ₁.toFun a)))
        (δ₁.toFun (C.G.add (C.d.toFun a) C.G.zero)),
      C.G.add (C.d.toFun (C.G.add (C.d.toFun c) (C.G.add (δ₁.toFun b) (δ₂.toFun a))))
        (C.G.add (δ₁.toFun (C.G.add (C.d.toFun b) (δ₁.toFun a)))
          (δ₂.toFun (C.G.add (C.d.toFun a) C.G.zero)))) = _
    simp only [g_add, g_zero, lm_add, lm_zero, hdd, add_zero]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show _ + _ = _ + _
      abel
    · show _ + _ = _ + _
      abel
  constructor
  · intro h
    have hA : ∀ x, C.d.toFun (δ₁.toFun x) + δ₁.toFun (C.d.toFun x) = 0 := by
      intro x
      have := congrArg (fun t => t.2.1) ((key x 0 0).symm.trans (h (x, 0, 0)))
      exact this
    refine ⟨fun x => hA x, fun x => ?_⟩
    have := congrArg (fun t => t.2.2) ((key x 0 0).symm.trans (h (x, 0, 0)))
    have h0 := hA 0
    simp only [lm_zero, add_zero, zero_add] at this
    exact this
  · rintro ⟨hA, hB⟩ ⟨a, b, c⟩
    rw [key]
    have hA' := hA a
    have hA'' := hA b
    have hB' := hB a
    change C.d.toFun (δ₁.toFun a) + δ₁.toFun (C.d.toFun a) = 0 at hA'
    change C.d.toFun (δ₁.toFun b) + δ₁.toFun (C.d.toFun b) = 0 at hA''
    change (C.d.toFun (δ₂.toFun a) + δ₂.toFun (C.d.toFun a)) + δ₁.toFun (δ₁.toFun a) = 0 at hB'
    rw [hA', hA'', hB', add_zero]
    rfl

theorem pSmall3 (M N : ChainCpx) (s : SDR M N) (δ₁ δ₂ : LinMap M.G M.G) :
    IsSmallPert (trunc3SDR s) (trunc3PertOp M δ₁ δ₂) 3 := by
  unfold IsSmallPert
  rw [linEqZero]
  rintro ⟨a, b, c⟩
  show (M.G.zero, δ₁.toFun (s.h.toFun M.G.zero),
    M.G.add (δ₁.toFun (s.h.toFun (δ₁.toFun (s.h.toFun M.G.zero))))
      (δ₂.toFun (s.h.toFun M.G.zero))) = (M.G.zero, M.G.zero, M.G.zero)
  simp only [g_zero, g_add, lm_zero, add_zero]

def toE {G : AbGrp} (f : LinMap G G) : AddMonoid.End G.Carrier := toHom f

theorem pHPL (M N : ChainCpx) (s : SDR M N) (δ : LinMap M.G M.G) (n : Nat)
    (hP : IsPerturbation M δ) (hS : IsSmallPert s δ n) :
      linComp (hplDiffN s δ n) (hplDiffN s δ n) = linZero ∧
      linComp (linAdd M.d δ) (hplIncl s δ n) = linComp (hplIncl s δ n) (hplDiffN s δ n) ∧
      linComp (hplProj s δ n) (linAdd M.d δ) = linComp (hplDiffN s δ n) (hplProj s δ n) ∧
      linComp (hplProj s δ n) (hplIncl s δ n) = linId ∧
      linAdd (linComp (linAdd M.d δ) (hplHomotopy s δ n))
             (linComp (hplHomotopy s δ n) (linAdd M.d δ)) =
        linSub linId (linComp (hplIncl s δ n) (hplProj s δ n)) ∧
      linComp (hplHomotopy s δ n) (hplHomotopy s δ n) = linZero ∧
      linComp (hplProj s δ n) (hplHomotopy s δ n) = linZero ∧
      linComp (hplHomotopy s δ n) (hplIncl s δ n) = linZero := by
  have hpi : ∀ y, s.p.toFun (s.i.toFun y) = y := fun y => congrArg (fun f => f.toFun y) s.pi_id
  have hph : ∀ x, s.p.toFun (s.h.toFun x) = 0 := fun x => congrArg (fun f => f.toFun x) s.ph_zero
  have hhi : ∀ y, s.h.toFun (s.i.toFun y) = 0 := fun y => congrArg (fun f => f.toFun y) s.hi_zero
  have hhh : ∀ x, s.h.toFun (s.h.toFun x) = 0 := fun x => congrArg (fun f => f.toFun x) s.hh_zero
  have hpc : ∀ x, s.p.toFun (M.d.toFun x) = N.d.toFun (s.p.toFun x) :=
    fun x => congrArg (fun f => f.toFun x) s.p_chain
  have hic : ∀ y, M.d.toFun (s.i.toFun y) = s.i.toFun (N.d.toFun y) :=
    fun y => congrArg (fun f => f.toFun y) s.i_chain
  have hhom : ∀ x, M.d.toFun (s.h.toFun x) + s.h.toFun (M.d.toFun x) = x - s.i.toFun (s.p.toFun x) :=
    fun x => congrArg (fun f => f.toFun x) s.h_homotopy
  have hdd : ∀ x, M.d.toFun (M.d.toFun x) = 0 := fun x => congrArg (fun f => f.toFun x) M.d_sq
  have hpp : ∀ x, (M.d.toFun (M.d.toFun x) + M.d.toFun (δ.toFun x)) +
      (δ.toFun (M.d.toFun x) + δ.toFun (δ.toFun x)) = 0 := by
    intro x
    have := congrArg (fun f => f.toFun x) hP
    change M.G.add (M.d.toFun (M.G.add (M.d.toFun x) (δ.toFun x)))
      (δ.toFun (M.G.add (M.d.toFun x) (δ.toFun x))) = M.G.zero at this
    simpa only [g_add, g_zero, lm_add] using this
  have hiinj : ∀ y y', s.i.toFun y = s.i.toFun y' → y = y' := fun y y' h => by
    rw [← hpi y, h, hpi]
  set dR : AddMonoid.End M.G.Carrier := toE M.d with hdR
  set δR : AddMonoid.End M.G.Carrier := toE δ with hδR
  set hR : AddMonoid.End M.G.Carrier := toE s.h with hhR
  set eR : AddMonoid.End M.G.Carrier := toE (linComp s.i s.p) with heR
  set XR : AddMonoid.End M.G.Carrier := toE (hplSigma s δ n) with hXR
  have r_dd : dR * dR = 0 := AddMonoidHom.ext fun x => hdd x
  have r_hh : hR * hR = 0 := AddMonoidHom.ext fun x => hhh x
  have r_ee : eR * eR = eR := AddMonoidHom.ext fun x => by
    show s.i.toFun (s.p.toFun (s.i.toFun (s.p.toFun x))) = s.i.toFun (s.p.toFun x)
    rw [hpi]
  have r_eh : eR * hR = 0 := AddMonoidHom.ext fun x => by
    show s.i.toFun (s.p.toFun (s.h.toFun x)) = 0
    rw [hph, lm_zero]
  have r_he : hR * eR = 0 := AddMonoidHom.ext fun x => by
    show s.h.toFun (s.i.toFun (s.p.toFun x)) = 0
    rw [hhi]
  have r_de : dR * eR = eR * dR := AddMonoidHom.ext fun x => by
    show M.d.toFun (s.i.toFun (s.p.toFun x)) = s.i.toFun (s.p.toFun (M.d.toFun x))
    rw [hic, hpc]
  have r_dδ : dR * δR = -(δR * dR) - δR * δR := AddMonoidHom.ext fun x => by
    show M.d.toFun (δ.toFun x) = -(δ.toFun (M.d.toFun x)) - δ.toFun (δ.toFun x)
    have := hpp x
    rw [hdd, zero_add] at this
    first
      | (refine lcomb this ?_; abel1)
      | (refine lcombN this ?_; abel1)
  have r_dh : dR * hR = 1 - eR - hR * dR := AddMonoidHom.ext fun x => by
    show M.d.toFun (s.h.toFun x) = x - s.i.toFun (s.p.toFun x) - s.h.toFun (M.d.toFun x)
    have := hhom x
    first
      | (refine lcomb this ?_; abel1)
      | (refine lcombN this ?_; abel1)
  set Ns : ℕ → AddMonoid.End M.G.Carrier :=
    fun k => toE (neumannSeries M.G (linComp δ s.h) k) with hNs
  have h0 : Ns 0 = 0 := AddMonoidHom.ext fun x => rfl
  have hs : ∀ k, Ns (k+1) = 1 - (δR * hR) * Ns k := fun k => AddMonoidHom.ext fun x => rfl
  have hpow : ∀ k, toE (linIter (linComp δ s.h) k) = (δR * hR)^k := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact AddMonoidHom.ext fun x => rfl
    | succ k ih =>
      rw [pow_succ', ← ih]
      exact AddMonoidHom.ext fun x => rfl
  have hPn : (δR * hR)^n = 0 := by
    rw [← hpow]
    exact AddMonoidHom.ext fun x => congrArg (fun f => f.toFun x) hS
  have hNN := neumannRing (δR * hR) Ns h0 hs n
  have hnp : (-(δR * hR))^n = 0 := by rw [neg_pow, hPn, mul_zero]
  rw [hnp, sub_zero] at hNN
  obtain ⟨hL, hRt⟩ := hNN
  have hXe : XR = Ns n * δR := AddMonoidHom.ext fun x => rfl
  have hX1 : δR * hR * XR = δR - XR := by
    rw [hXe]
    exact eqOfSubEq (c := (1 + δR * hR) * Ns n * δR - δR) (by rw [hL, one_mul, sub_self])
      (by noncomm_ring)
  have hX2 : XR * hR * δR = δR - XR := by
    rw [hXe]
    exact eqOfSubEq (c := Ns n * (1 + δR * hR) * δR - δR) (by rw [hRt, one_mul, sub_self])
      (by noncomm_ring)
  have hKz := keyK dR δR hR eR XR (Ns n) (by rw [r_dδ]; abel) (by rw [r_dh]; abel)
    (by rw [hX1]; abel) hRt
  have hK : dR * XR = -(XR * dR) - XR * eR * XR := eqOfSubEq hKz (by abel)
  obtain ⟨T1, T2, T3, T4, T5, T6, T7, T8⟩ :=
    hplRing dR δR hR eR XR r_dd r_hh r_ee r_eh r_he r_de r_dδ r_dh hX1 hX2 hK
  have F1 : ∀ w, s.i.toFun ((hplDiffN s δ n).toFun w) = (dR * eR + eR * XR * eR) (s.i.toFun w) := by
    intro w
    show s.i.toFun (N.G.add (N.d.toFun w) (s.p.toFun ((hplSigma s δ n).toFun (s.i.toFun w)))) =
      M.d.toFun (s.i.toFun (s.p.toFun (s.i.toFun w))) +
        s.i.toFun (s.p.toFun ((hplSigma s δ n).toFun (s.i.toFun (s.p.toFun (s.i.toFun w)))))
    rw [g_add, lm_add, hpi, hic]
  have F2 : ∀ w, (hplIncl s δ n).toFun w = ((1 - hR * XR) * eR) (s.i.toFun w) := by
    intro w
    show M.G.add (s.i.toFun w) (M.G.neg (s.h.toFun ((hplSigma s δ n).toFun (s.i.toFun w)))) =
      s.i.toFun (s.p.toFun (s.i.toFun w)) -
        s.h.toFun ((hplSigma s δ n).toFun (s.i.toFun (s.p.toFun (s.i.toFun w))))
    rw [hpi, g_add, g_neg, sub_eq_add_neg]
  have F3 : ∀ x, s.i.toFun ((hplProj s δ n).toFun x) = (eR * (1 - XR * hR)) x := by
    intro x
    show s.i.toFun (N.G.add (s.p.toFun x) (N.G.neg (s.p.toFun ((hplSigma s δ n).toFun (s.h.toFun x))))) =
      s.i.toFun (s.p.toFun (x - (hplSigma s δ n).toFun (s.h.toFun x)))
    rw [g_add, g_neg, ← sub_eq_add_neg, lm_sub s.p]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [linEqZero]
    intro y
    apply hiinj
    show s.i.toFun ((hplDiffN s δ n).toFun ((hplDiffN s δ n).toFun y)) = s.i.toFun 0
    rw [F1, F1, lm_zero]
    exact DFunLike.congr_fun T1 (s.i.toFun y)
  · refine linExt fun y => ?_
    show (linAdd M.d δ).toFun ((hplIncl s δ n).toFun y) =
      (hplIncl s δ n).toFun ((hplDiffN s δ n).toFun y)
    rw [F2, F2, F1]
    exact DFunLike.congr_fun T2 (s.i.toFun y)
  · refine linExt fun x => hiinj _ _ ?_
    show s.i.toFun ((hplProj s δ n).toFun ((linAdd M.d δ).toFun x)) =
      s.i.toFun ((hplDiffN s δ n).toFun ((hplProj s δ n).toFun x))
    rw [F3, F1, F3]
    exact DFunLike.congr_fun T3 x
  · refine linExt fun y => hiinj _ _ ?_
    show s.i.toFun ((hplProj s δ n).toFun ((hplIncl s δ n).toFun y)) = s.i.toFun y
    rw [F3, F2]
    refine (DFunLike.congr_fun T4 (s.i.toFun y)).trans ?_
    show s.i.toFun (s.p.toFun (s.i.toFun y)) = _
    rw [hpi]
  · refine linExt fun x => ?_
    show (linAdd M.d δ).toFun ((hplHomotopy s δ n).toFun x) +
        (hplHomotopy s δ n).toFun ((linAdd M.d δ).toFun x) =
      x - (hplIncl s δ n).toFun ((hplProj s δ n).toFun x)
    rw [F2, F3]
    exact DFunLike.congr_fun T5 x
  · rw [linEqZero]
    intro x
    exact DFunLike.congr_fun T6 x
  · rw [linEqZero]
    intro x
    apply hiinj
    show s.i.toFun ((hplProj s δ n).toFun ((hplHomotopy s δ n).toFun x)) = s.i.toFun 0
    rw [F3, lm_zero]
    exact DFunLike.congr_fun T7 x
  · rw [linEqZero]
    intro y
    show (hplHomotopy s δ n).toFun ((hplIncl s δ n).toFun y) = 0
    rw [F2]
    exact DFunLike.congr_fun T8 (s.i.toFun y)

def wit1 : LinMap sepCpxM.G sepCpxM.G where
  toFun := fun (p : Int × Int × Int) => (-p.1, -p.1 + p.2.1 - p.2.2, -p.1 - p.2.2)
  map_add := fun (p q : Int × Int × Int) => by
    show ((-(p.1 + q.1), -(p.1 + q.1) + (p.2.1 + q.2.1) - (p.2.2 + q.2.2), -(p.1 + q.1) - (p.2.2 + q.2.2)) :
      Int × Int × Int) = (-p.1 + -q.1, (-p.1 + p.2.1 - p.2.2) + (-q.1 + q.2.1 - q.2.2),
        (-p.1 - p.2.2) + (-q.1 - q.2.2))
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

def wit2 : LinMap sepCpxM.G sepCpxM.G where
  toFun := fun (p : Int × Int × Int) => (-p.1 - p.2.1 - p.2.2, -p.1, p.1 + p.2.1 + p.2.2)
  map_add := fun (p q : Int × Int × Int) => by
    show ((-(p.1 + q.1) - (p.2.1 + q.2.1) - (p.2.2 + q.2.2), -(p.1 + q.1),
      (p.1 + q.1) + (p.2.1 + q.2.1) + (p.2.2 + q.2.2)) : Int × Int × Int) =
      ((-p.1 - p.2.1 - p.2.2) + (-q.1 - q.2.1 - q.2.2), -p.1 + -q.1,
        (p.1 + p.2.1 + p.2.2) + (q.1 + q.2.1 + q.2.2))
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

theorem part1 : ∃ δ : LinMap sepCpxM.G sepCpxM.G,
      IsInfinitesimal sepCpxM δ ∧ ¬ IsPerturbation sepCpxM δ := by
  refine ⟨wit1, ?_, ?_⟩
  · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩
    show (((0 : Int), (0 : Int) + 0, (0 : Int)),
      ((0 : Int), (0 : Int) + (-a), (0 : Int)) + ((-(0 : Int)), -(0 : Int) + a - 0, -(0 : Int) - 0)) =
      (((0 : Int), (0 : Int), (0 : Int)), ((0 : Int), (0 : Int), (0 : Int)))
    simp
  · intro h
    have := congrArg (fun f => f.toFun ((1 : Int), (0 : Int), (0 : Int))) h
    simp [linComp, linAdd, linZero, sepCpxM, int3AbGrp, wit1] at this

theorem part2 : ∃ δ : LinMap sepCpxM.G sepCpxM.G,
      IsPerturbation sepCpxM δ ∧ ¬ IsInfinitesimal sepCpxM δ := by
  refine ⟨wit2, ?_, ?_⟩
  · refine linExt ?_
    rintro ⟨a, b, c⟩
    show ((0 : Int) + (-(0 + (-a - b - c)) - (a + -a) - (0 + (a + b + c))),
      (0 + (-a - b - c)) + -(0 + (-a - b - c)),
      (0 : Int) + ((0 + (-a - b - c)) + (a + -a) + (0 + (a + b + c)))) = ((0 : Int), (0 : Int), (0 : Int))
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  · intro h
    have := h (((1 : Int), (0 : Int), (0 : Int)), ((0 : Int), (0 : Int), (0 : Int)))
    simp [dualD, sepCpxM, int3AbGrp, wit2] at this

theorem part11 : IsFirstOrderDef obsAlg obsMu1 ∧
     (¬ ∃ f : LinMap int2AbGrp int2AbGrp,
        IsGaugeEquiv obsAlg obsAlg.mul obsMu1 f) ∧
     (¬ ∃ μ₂ : BilinMap int2AbGrp int2AbGrp int2AbGrp,
        IsSecondOrderDef obsAlg obsMu1 μ₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨e, f⟩, ⟨g, h⟩⟩ ⟨⟨i, j⟩, ⟨k, l⟩⟩
    simp [dualMul, obsAlg, obsMu1, int2AbGrp]
  · rintro ⟨f, hf⟩
    have hf0 : f.toFun ((0 : Int), (0 : Int)) = ((0 : Int), (0 : Int)) := lm_zero f
    have := congrArg (fun t => t.2) (hf (((0 : Int), (1 : Int)), ((0 : Int), (0 : Int)))
      (((0 : Int), (1 : Int)), ((0 : Int), (0 : Int))))
    simp [dualGauge, dualMul, obsAlg, obsMu1, int2AbGrp, hf0] at this
  · rintro ⟨μ₂, h⟩
    have h2 := ((pSecond obsAlg obsMu1 μ₂).mp h).2 ((0 : Int), (1 : Int)) ((0 : Int), (1 : Int))
      ((0 : Int), (1 : Int))
    have hb0 : ∀ z, μ₂.toFun ((0 : Int), (0 : Int)) z = ((0 : Int), (0 : Int)) := fun z => bl_zero μ₂ z
    have hb0' : ∀ z, μ₂.toFun z ((0 : Int), (0 : Int)) = ((0 : Int), (0 : Int)) := fun z => br_zero μ₂ z
    unfold gerstObstruction hochDelta2 AbGrp.sub at h2
    simp [obsAlg, obsMu1, int2AbGrp] at h2
    have e1 := hb0 ((0 : Int), (1 : Int))
    have e2 := hb0' ((0 : Int), (1 : Int))
    rw [e1, e2] at h2
    simp at h2

theorem part12 : IsPerturbation sepCpxM sepDeltaBig ∧
     (∀ n : Nat, 0 < n → ¬ IsSmallPert sepSDR sepDeltaBig n) ∧
     (¬ Nonempty (SDR sepCpxMBig sepCpxN)) ∧
     IsPerturbation sepCpxM sepDeltaSmall ∧
     IsSmallPert sepSDR sepDeltaSmall 1 ∧
     hplIncl sepSDR sepDeltaSmall 1 ≠ sepSDR.i := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine linExt ?_
    rintro ⟨a, b, c⟩
    show (((0 : Int) + 0) + 0, (((0 : Int) + 0) + -(0 + 0)) + -(((0 : Int) + 0)), ((0 : Int) + 0) + 0)
      = ((0 : Int), (0 : Int), (0 : Int))
    simp
  · have claim : ∀ n : Nat, (linIter (linComp sepDeltaBig sepSDR.h) n).toFun
        ((0 : Int), (1 : Int), (0 : Int)) = ((0 : Int), (-1 : Int)^n, (0 : Int)) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        show (linComp sepDeltaBig sepSDR.h).toFun
          ((linIter (linComp sepDeltaBig sepSDR.h) n).toFun ((0 : Int), (1 : Int), (0 : Int))) = _
        rw [ih]
        show ((0 : Int), -((-1 : Int)^n), (0 : Int)) = _
        rw [pow_succ]
        simp
    intro n _ h
    have := claim n
    rw [h] at this
    have h2 := congrArg (fun t => t.2.1) this
    simp [linZero, sepCpxM, int3AbGrp] at h2
    exact absurd h2.symm (pow_ne_zero n (by norm_num))
  · rintro ⟨S⟩
    have hdM : ∀ y, sepCpxMBig.d.toFun y = 0 := by
      rintro ⟨a, b, c⟩
      show (((0 : Int) + 0), a + -a, ((0 : Int) + 0)) = ((0 : Int), (0 : Int), (0 : Int))
      simp
    have hid : ∀ x, S.i.toFun (S.p.toFun x) = x := by
      intro x
      have hh : sepCpxMBig.d.toFun (S.h.toFun x) + S.h.toFun (sepCpxMBig.d.toFun x) =
          x - S.i.toFun (S.p.toFun x) := congrArg (fun f => f.toFun x) S.h_homotopy
      rw [hdM, hdM, lm_zero, zero_add] at hh
      exact (sub_eq_zero.mp hh.symm).symm
    let φ : (Int × Int × Int) →+ Int := AddMonoidHom.mk' (fun x => S.p.toFun x)
      (fun x y => S.p.map_add x y)
    have hφ : ∀ x, φ x = S.p.toFun x := fun x => rfl
    have hi0 : S.i.toFun (0 : Int) = ((0 : Int), (0 : Int), (0 : Int)) := lm_zero S.i
    have key : φ (φ ((0 : Int), (1 : Int), (0 : Int)) • ((1 : Int), (0 : Int), (0 : Int)) -
        φ ((1 : Int), (0 : Int), (0 : Int)) • ((0 : Int), (1 : Int), (0 : Int))) = 0 := by
      rw [map_sub, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    have hv := hid (φ ((0 : Int), (1 : Int), (0 : Int)) • ((1 : Int), (0 : Int), (0 : Int)) -
        φ ((1 : Int), (0 : Int), (0 : Int)) • ((0 : Int), (1 : Int), (0 : Int)))
    rw [← hφ, key, hi0] at hv
    have hv2 := congrArg (fun t => t.2.1) hv
    simp at hv2
    have h1 := hid ((1 : Int), (0 : Int), (0 : Int))
    rw [← hφ, hv2, hi0] at h1
    have h3 := congrArg (fun t => t.1) h1
    simp at h3
  · refine linExt ?_
    rintro ⟨a, b, c⟩
    show (((0 : Int) + 0) + 0, (((0 : Int) + 0) + 0) + (0 + 0), ((0 : Int) + 0) + 0)
      = ((0 : Int), (0 : Int), (0 : Int))
    simp
  · refine linExt ?_
    rintro ⟨a, b, c⟩
    rfl
  · intro h
    have := congrArg (fun f => f.toFun (1 : Int)) h
    simp [hplIncl, hplSigma, neumannSeries, linSub, linComp, linNeg, linAdd, linId, linZero, sepSDR,
      sepDeltaSmall, int3AbGrp, sepCpxM, intAbGrp] at this

end OMA.X257M

open OMA.X257M in
theorem OMA.solution : type_of% @OMA.S_mo_194767.main :=
  ⟨part1, part2, pFirst, pGauge, pDelta, pSecond, pMC,
    fun M N s δ n hP hS => pHPL M N s δ n hP hS, pTrunc,
    fun M N s δ₁ δ₂ => pSmall3 M N s δ₁ δ₂, part11, part12⟩
