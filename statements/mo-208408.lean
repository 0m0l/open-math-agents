import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Formalization of MO-208408: Binary Quadratic Forms with Coefficients in F_q[T]

For a field K of characteristic not 2 (such as F_q with q odd), the polynomial ring K[T],
and its completion L = K((T^{-1})) with discrete degree valuation deg : L -> WithBot Z and
polynomial part floor : L -> K[T], we study binary quadratic forms f = (a, b, c) over K[T]
of discriminant D = b^2 - 4ac with a square root sqrt(D) in L.

This statement formalizes from first principles:
1. Binary quadratic forms over K[T], the right action of SL_2(K[T]), and exact invariance
   of the discriminant D(a, b, c) = b^2 - 4ac under SL_2(K[T]).
2. The reduction criterion |sqrt(D) - b| < |a| < |sqrt(D)| (expressed via deg), its
   ultrametric symmetry |sqrt(D) - b| < |c| < |sqrt(D)|, and the reduction step rho
   (given by the SL_2(K[T]) matrix [[0, -1], [1, s]] with s = floor((sqrt(D) + b) / (2c))):
   rho preserves reducedness, satisfies deg(s) >= 1, and is a bijection on reduced forms
   with explicit inverse rhoInv.
3. Disproof of the Z-analogue parity claim (every cycle has an even number of reduced forms):
   over every field K with char(K) != 2, the monic even-degree discriminant D = T^2 - 4 is
   non-square in K[T], and the reduced form (1, T, 1) is a fixed point of rho (cycle length 1).
4. Function-field Serret continued-fraction equivalence theorem: if x, y in L with x irrational
   over K(T) are related by a GL_2(K[T]) Mobius transformation y = (alpha x + beta) / (gamma x + delta)
   with alpha * delta - beta * gamma in K*, then their continued fraction tails match up to
   nonzero scalar multiplication: gaussIter m y = c * gaussIter n x for some m, n : Nat and c != 0.
-/

namespace OMA.S_mo_208408

noncomputable section

/-- A valued field completion L of K[T] at infinity (modeling K((T^{-1}))),
    equipped with the embedding K[T] -> L, ultrametric degree valuation, and polynomial floor. -/
structure LaurentCompletion (K L : Type) [Field K] [Field L] where
  embed : Polynomial K →+* L
  deg : L → WithBot ℤ
  floor : L → Polynomial K
  deg_zero : deg 0 = ⊥
  deg_eq_bot_iff : ∀ x, deg x = ⊥ ↔ x = 0
  deg_embed : ∀ p : Polynomial K, deg (embed p) = WithBot.map Int.ofNat p.degree
  deg_mul : ∀ x y, deg (x * y) = deg x + deg y
  deg_add_le : ∀ x y, deg (x + y) ≤ max (deg x) (deg y)
  deg_neg : ∀ x, deg (-x) = deg x
  deg_sub_floor : ∀ x, deg (x - embed (floor x)) < (0 : WithBot ℤ)

/-- Binary quadratic form a x^2 + b x y + c y^2 with coefficients in K[T]. -/
structure BinQuadForm (K : Type) [Field K] where
  a : Polynomial K
  b : Polynomial K
  c : Polynomial K

/-- Discriminant D(a, b, c) = b^2 - 4ac. -/
def BinQuadForm.disc {K : Type} [Field K] (f : BinQuadForm K) : Polynomial K :=
  f.b ^ 2 - 4 * f.a * f.c

/-- The special linear group SL_2(K[T]). -/
structure SL2 (K : Type) [Field K] where
  p : Polynomial K
  q : Polynomial K
  r : Polynomial K
  s : Polynomial K
  det_eq_one : p * s - q * r = 1

/-- Identity matrix in SL_2(K[T]). -/
def SL2.id (K : Type) [Field K] : SL2 K where
  p := 1
  q := 0
  r := 0
  s := 1
  det_eq_one := by simp

/-- Matrix multiplication in SL_2(K[T]). -/
def SL2.mul {K : Type} [Field K] (M₁ M₂ : SL2 K) : SL2 K where
  p := M₁.p * M₂.p + M₁.q * M₂.r
  q := M₁.p * M₂.q + M₁.q * M₂.s
  r := M₁.r * M₂.p + M₁.s * M₂.r
  s := M₁.r * M₂.q + M₁.s * M₂.s
  det_eq_one := by
    have h1 := M₁.det_eq_one
    have h2 := M₂.det_eq_one
    have h : (M₁.p * M₂.p + M₁.q * M₂.r) * (M₁.r * M₂.q + M₁.s * M₂.s) -
        (M₁.p * M₂.q + M₁.q * M₂.s) * (M₁.r * M₂.p + M₁.s * M₂.r) =
        (M₁.p * M₁.s - M₁.q * M₁.r) * (M₂.p * M₂.s - M₂.q * M₂.r) := by ring
    rw [h, h1, h2, mul_one]

/-- Right action of SL_2(K[T]) on binary quadratic forms:
    (M · f)(x, y) = f(p x + q y, r x + s y). -/
def SL2.act {K : Type} [Field K] (M : SL2 K) (f : BinQuadForm K) : BinQuadForm K where
  a := f.a * M.p ^ 2 + f.b * M.p * M.r + f.c * M.r ^ 2
  b := 2 * f.a * M.p * M.q + f.b * (M.p * M.s + M.q * M.r) + 2 * f.c * M.r * M.s
  c := f.a * M.q ^ 2 + f.b * M.q * M.s + f.c * M.s ^ 2

/-- Elementary reduction matrix [[0, -1], [1, s]] in SL_2(K[T]). -/
def SL2.step {K : Type} [Field K] (s : Polynomial K) : SL2 K where
  p := 0
  q := -1
  r := 1
  s := s
  det_eq_one := by simp

/-- Inverse elementary reduction matrix [[s, 1], [-1, 0]] in SL_2(K[T]). -/
def SL2.stepInv {K : Type} [Field K] (s : Polynomial K) : SL2 K where
  p := s
  q := 1
  r := -1
  s := 0
  det_eq_one := by simp

/-- Reduced binary quadratic form with respect to sqrtD in L:
    disc(f) = sqrtD^2, a != 0, and deg(sqrtD - b) < deg(a) < deg(sqrtD). -/
def IsReduced {K L : Type} [Field K] [Field L] (C : LaurentCompletion K L)
    (sqrtD : L) (f : BinQuadForm K) : Prop :=
  C.embed f.disc = sqrtD ^ 2 ∧
  f.a ≠ 0 ∧
  C.deg (sqrtD - C.embed f.b) < C.deg (C.embed f.a) ∧
  C.deg (C.embed f.a) < C.deg sqrtD

/-- Partial quotient for the forward reduction step rho. -/
def rhoQuot {K L : Type} [Field K] [Field L] (C : LaurentCompletion K L)
    (sqrtD : L) (f : BinQuadForm K) : Polynomial K :=
  C.floor ((sqrtD + C.embed f.b) / C.embed (2 * f.c))

/-- Forward reduction step rho(f) = [[0, -1], [1, s]] · f. -/
def rho {K L : Type} [Field K] [Field L] (C : LaurentCompletion K L)
    (sqrtD : L) (f : BinQuadForm K) : BinQuadForm K :=
  (SL2.step (rhoQuot C sqrtD f)).act f

/-- Partial quotient for the backward reduction step rhoInv. -/
def rhoInvQuot {K L : Type} [Field K] [Field L] (C : LaurentCompletion K L)
    (sqrtD : L) (f : BinQuadForm K) : Polynomial K :=
  C.floor ((sqrtD + C.embed f.b) / C.embed (2 * f.a))

/-- Backward reduction step rhoInv(f) = [[s', 1], [-1, 0]] · f. -/
def rhoInv {K L : Type} [Field K] [Field L] (C : LaurentCompletion K L)
    (sqrtD : L) (f : BinQuadForm K) : BinQuadForm K :=
  (SL2.stepInv (rhoInvQuot C sqrtD f)).act f

/-- Irrationality in L over K(T): q * x != p for all p, q in K[T] with q != 0. -/
def IsIrrational {K L : Type} [Field K] [Field L] (C : LaurentCompletion K L) (x : L) : Prop :=
  ∀ p q : Polynomial K, q ≠ 0 → C.embed q * x ≠ C.embed p

/-- One step of the polynomial continued-fraction Gauss map: x |-> (x - floor(x))^{-1}. -/
def gaussStep {K L : Type} [Field K] [Field L] (C : LaurentCompletion K L) (x : L) : L :=
  (x - C.embed (C.floor x))⁻¹

/-- Iterated Gauss map for continued-fraction tails. -/
def gaussIter {K L : Type} [Field K] [Field L] (C : LaurentCompletion K L) : ℕ → L → L
  | 0, x => x
  | n + 1, x => gaussIter C n (gaussStep C x)

/-- Main theorem for MO-208408:
    1. SL_2(K[T]) acts on binary quadratic forms and preserves the discriminant.
    2. For any non-square D with sqrtD in L (char(K) != 2), reducedness is symmetric in a and c,
       rho preserves reducedness with deg(rhoQuot) >= 1, and rho / rhoInv are mutual inverses
       on reduced forms.
    3. Over every field K with char(K) != 2, D = T^2 - 4 is non-square in K[T] and the reduced
       form (1, T, 1) is a fixed point of rho (an odd cycle of length 1).
    4. Function-field Serret theorem: GL_2(K[T])-equivalent irrationals in L have continued
       fraction tails that agree up to a nonzero constant factor in K*. -/
theorem main :
    (∀ (K : Type) [Field K] (M₁ M₂ : SL2 K) (f : BinQuadForm K),
      (SL2.id K).act f = f ∧
      (M₁.mul M₂).act f = M₂.act (M₁.act f) ∧
      (M₁.act f).disc = f.disc)
    ∧
    (∀ (K L : Type) [Field K] [Field L] (_hchar : (2 : K) ≠ 0)
      (C : LaurentCompletion K L) (D : Polynomial K) (sqrtD : L),
      C.embed D = sqrtD ^ 2 →
      (∀ p : Polynomial K, p ^ 2 ≠ D) →
      ∀ f : BinQuadForm K, IsReduced C sqrtD f →
        f.c ≠ 0 ∧
        C.deg (sqrtD - C.embed f.b) < C.deg (C.embed f.c) ∧
        C.deg (C.embed f.c) < C.deg sqrtD ∧
        (1 : WithBot ℤ) ≤ C.deg (C.embed (rhoQuot C sqrtD f)) ∧
        IsReduced C sqrtD (rho C sqrtD f) ∧
        rhoInv C sqrtD (rho C sqrtD f) = f ∧
        rho C sqrtD (rhoInv C sqrtD f) = f)
    ∧
    (∀ (K L : Type) [Field K] [Field L] (_hchar : (2 : K) ≠ 0)
      (C : LaurentCompletion K L) (sqrtD : L),
      let D : Polynomial K := Polynomial.X ^ 2 - 4
      let f₀ : BinQuadForm K := ⟨1, Polynomial.X, 1⟩
      C.embed D = sqrtD ^ 2 →
      C.deg (sqrtD - C.embed Polynomial.X) < (0 : WithBot ℤ) →
      (∀ p : Polynomial K, p ^ 2 ≠ D) ∧
      IsReduced C sqrtD f₀ ∧
      rho C sqrtD f₀ = f₀)
    ∧
    (∀ (K L : Type) [Field K] [Field L] (C : LaurentCompletion K L)
      (α β γ δ : Polynomial K) (u : K),
      u ≠ 0 →
      α * δ - β * γ = Polynomial.C u →
      ∀ x y : L, IsIrrational C x →
        y = (C.embed α * x + C.embed β) / (C.embed γ * x + C.embed δ) →
        ∃ (m n : ℕ) (c : K), c ≠ 0 ∧
          gaussIter C m y = C.embed (Polynomial.C c) * gaussIter C n x) := by
  sorry

end

end OMA.S_mo_208408
