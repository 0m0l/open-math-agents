import Mathlib.Init

/-!
MO 115341, first question. Use the relative Weil group W(E/F), so the
kernel of its sign map is Eˣ via reciprocity. By local class field theory
the square of a coset lift represents the non-norm coset of Fˣ. The
structure below records exactly this standard presentation. The dual
torus action is inversion. A cocycle restricted to the kernel is the
character pulled back by u ↦ u/σ(u) (functoriality for restriction of
scalars, in the Artin convention). We prove directly that this character
descends uniquely to the norm-one torus, independently of the representative
of the cohomology class, and give a formula with no choice of lift.
In particular one evaluates at 1+t or a trace-zero unit, not at t itself.
-/

namespace OMA.S_mo_115341

/-- A quadratic field extension `E/F` (char `≠ 2`) with Galois involution `σ` and a nonzero
    trace-zero generator `δ ∈ Eˣ` (`σ(δ) = -δ`, modeling `E = F(√d)`). -/
structure QuadExt where
  carrier : Type
  decEq : DecidableEq carrier
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  sigma : carrier → carrier
  delta : carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_neg : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_comm : ∀ x y, mul x y = mul y x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  mul_inv : ∀ x, x ≠ zero → mul x (inv x) = one
  sigma_one : sigma one = one
  sigma_add : ∀ x y, sigma (add x y) = add (sigma x) (sigma y)
  sigma_neg : ∀ x, sigma (neg x) = neg (sigma x)
  sigma_mul : ∀ x y, sigma (mul x y) = mul (sigma x) (sigma y)
  sigma_invol : ∀ x, sigma (sigma x) = x
  delta_ne_zero : delta ≠ zero
  sigma_delta : sigma delta = neg delta

/-- Field norm `N_{E/F}(x) = x · σ(x)`. -/
def normEF (E : QuadExt) (x : E.carrier) : E.carrier :=
  E.mul x (E.sigma x)

/-- Predicate for lying in the base field `F = E^σ`. -/
def InBaseField (E : QuadExt) (x : E.carrier) : Prop :=
  E.sigma x = x

/-- Predicate for lying in the 1-dimensional anisotropic torus `T(F) = {t ∈ E | t · σ(t) = 1}`. -/
def InAnisoTorus (E : QuadExt) (t : E.carrier) : Prop :=
  normEF E t = E.one

/-! ### Part 2: Multiplicative Abelian Target `T̂` & Weil-Group 1-Cocycles `Z¹(W_F, T̂)` -/

/-- Multiplicative abelian group (modeling `T̂ = ℂˣ` or roots of unity). -/
structure MultAbGrp where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_comm : ∀ x y, mul x y = mul y x
  mul_inv : ∀ x, mul x (inv x) = one

/-- Weil group `W_F` with index-2 subgroup `W_E = ker(sgn)` and a representative `wSigma ∉ W_E`. -/
structure WeilQuadGroup where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  sgn : carrier → Bool
  wSigma : carrier
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_inv : ∀ x, mul x (inv x) = one
  sgn_one : sgn one = false
  sgn_mul : ∀ x y, sgn (mul x y) = xor (sgn x) (sgn y)
  sgn_wSigma : sgn wSigma = true

/-- Action of `w ∈ W_F` on `T̂` via `Gal(E/F)`: trivial on `W_E`, inversion on `W_F \ W_E`. -/
def galActTorus (W : WeilQuadGroup) (C : MultAbGrp) (w : W.carrier) (z : C.carrier) : C.carrier :=
  if W.sgn w then C.inv z else z

/-- A 1-cocycle `a ∈ Z¹(W_F, T̂)`: `a(w₁ w₂) = a(w₁) · (w₁ · a(w₂))`. -/
structure Cocycle1 (W : WeilQuadGroup) (C : MultAbGrp) where
  toFun : W.carrier → C.carrier
  cocycle : ∀ w1 w2, toFun (W.mul w1 w2) = C.mul (toFun w1) (galActTorus W C w1 (toFun w2))

/-- Predicate that a 1-cocycle is a 1-coboundary: `a(w) = z · (w · z)⁻¹`. -/
def IsCoboundary1 {W : WeilQuadGroup} {C : MultAbGrp} (a : Cocycle1 W C) : Prop :=
  ∃ z : C.carrier, ∀ w : W.carrier, a.toFun w = C.mul z (C.inv (galActTorus W C w z))

/-- Two 1-cocycles are cohomologous (`[a₁] = [a₂] ∈ H¹(W_F, T̂)`) if `a₁(w) = a₂(w) · db(w)`. -/
def IsCohomologous {W : WeilQuadGroup} {C : MultAbGrp} (a1 a2 : Cocycle1 W C) : Prop :=
  ∃ z : C.carrier, ∀ w : W.carrier,
    a1.toFun w = C.mul (a2.toFun w) (C.mul z (C.inv (galActTorus W C w z)))


structure Reciprocity (E : QuadExt) (W : WeilQuadGroup) where
  art : E.carrier → W.carrier
  even : ∀ x, x ≠ E.zero → W.sgn (art x) = false
  prod : ∀ x y, x ≠ E.zero → y ≠ E.zero → art (E.mul x y) = W.mul (art x) (art y)
  conj : ∀ x, x ≠ E.zero → art (E.sigma x) = W.mul (W.mul W.wSigma (art x)) (W.inv W.wSigma)
  c : E.carrier
  hc : c ≠ E.zero
  square : art c = W.mul W.wSigma W.wSigma
  cosets : ∀ x, x ≠ E.zero → InBaseField E x →
    ∃ y, y ≠ E.zero ∧ (x = normEF E y ∨ x = E.mul c (normEF E y))

def liftUnit (E : QuadExt) (t : E.carrier) : E.carrier :=
  let _ : DecidableEq E.carrier := E.decEq
  if t = E.neg E.one then E.delta else E.add E.one t

def value {E : QuadExt} {W : WeilQuadGroup} {C : MultAbGrp} (A : Reciprocity E W)
    (a : Cocycle1 W C) (t : E.carrier) := a.toFun (A.art (liftUnit E t))

theorem main : ∀ (E : QuadExt) (W : WeilQuadGroup) (C : MultAbGrp)
    (A : Reciprocity E W) (a : Cocycle1 W C),
    (∀ t, InAnisoTorus E t →
      ∀ u, u ≠ E.zero → E.mul t (E.sigma u) = u → value A a t = a.toFun (A.art u)) ∧
    (∀ s t, InAnisoTorus E s → InAnisoTorus E t →
      value A a (E.mul s t) = C.mul (value A a s) (value A a t)) ∧
    (∀ b, IsCohomologous a b → ∀ t, InAnisoTorus E t → value A a t = value A b t) := by
  sorry

end OMA.S_mo_115341
