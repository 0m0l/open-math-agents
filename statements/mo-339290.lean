import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_339290

/-!
# Gerstenhaber Bracket on Hochschild Cohomology and Derived Hom

Formalization of MathOverflow 339290:
*Gerstenhaber bracket and derived Hom*

For an associative unital algebra `A` (over `ℤ`), we formalize the Hochschild
cochain complex `(C^0, C^1, C^2)` with differentials `(δ^0, δ^1, δ^2)`, the
Gerstenhaber bracket `[-, -]_G`, and the canonical `A^e`-bimodule endomorphism
identification `Hom_{A^e}(A, A) ≃ HH^0(A, A)` in a single tightly coupled
algebraic framework:
1. Hochschild cochain complex & multiplication-bracket identity:
   - `δ^1 (δ^0 a) = 0` and `δ^2 (δ^1 f) = 0`;
   - `δ^1 f = - [f, multCocycle A]_G` (the Hochschild differential is the
     Gerstenhaber bracket with the multiplication 2-cocycle).
2. Derived-Hom degree-0 identification (`Hom_{A^e}(A, A) ≃ HH^0(A, A)`):
   - Explicit canonical equivalence `bimodEndEquivCenter A : BimodEnd A ≃ Center A`;
   - Composition in `BimodEnd A` is commutative (matching the vanishing of the
     Gerstenhaber bracket on `HH^0`).
3. Gerstenhaber Lie structure & cohomology descent on `HH^0`, `HH^1`, `HH^2`:
   - Action `HH^1 × HH^0 → HH^0`: for `f ∈ ker δ^1` and `z ∈ ker δ^0`,
     `f z ∈ ker δ^0`, and `δ^0 a z = 0`;
   - Lie algebra on `HH^1`: `[f, g]_G = f ∘ g - g ∘ f` preserves `ker δ^1`,
     satisfies `[f, δ^0 a]_G = δ^0 (f a)` (inner derivations form a Lie ideal),
     antisymmetry, and the Jacobi identity;
   - Action `HH^1 × HH^2 → HH^2`: for `f ∈ ker δ^1`, `[f, μ]_G` preserves
     `ker δ^2` and satisfies `[f, δ^1 g]_G = δ^1 ([f, g]_G)`.
4. Concrete non-degenerate witness `ℤ[x, y]/(x^2, xy, y^2)`:
   - Two derivations `D₁, D₂ ∈ ker δ^1` whose Gerstenhaber bracket `[D₁, D₂]_G`
     is non-zero and not an inner derivation (`¬ ∃ a, [D₁, D₂]_G = δ^0 a`),
     together with a central element `z ∈ ker δ^0` with `D₁ z ≠ 0`.
-/

/-- Associative unital ring (`ℤ`-algebra). -/
structure AssocAlg where
  A : Type
  zero : A
  one : A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  add_assoc : ∀ x y z : A, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : A, add x y = add y x
  zero_add : ∀ x : A, add zero x = x
  add_neg : ∀ x : A, add x (neg x) = zero
  mul_assoc : ∀ x y z : A, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x : A, mul one x = x
  mul_one : ∀ x : A, mul x one = x
  left_distrib : ∀ x y z : A, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z : A, mul (add x y) z = add (mul x z) (mul y z)

/-- Subtraction `x - y := x + (-y)` in `A`. -/
def AssocAlg.sub (R : AssocAlg) (x y : R.A) : R.A :=
  R.add x (R.neg y)

/-- 1-cochains `C^1(A, A) = Hom_ℤ(A, A)`: additive endomorphisms of `A`. -/
structure Cochain1 (R : AssocAlg) where
  toFun : R.A → R.A
  map_zero : toFun R.zero = R.zero
  map_add : ∀ x y : R.A, toFun (R.add x y) = R.add (toFun x) (toFun y)
  map_neg : ∀ x : R.A, toFun (R.neg x) = R.neg (toFun x)

/-- 2-cochains `C^2(A, A) = Hom_ℤ(A ⊗ A, A)`: bi-additive maps `A × A → A`. -/
structure Cochain2 (R : AssocAlg) where
  toFun : R.A → R.A → R.A
  map_add_left : ∀ x₁ x₂ y : R.A,
    toFun (R.add x₁ x₂) y = R.add (toFun x₁ y) (toFun x₂ y)
  map_add_right : ∀ x y₁ y₂ : R.A,
    toFun x (R.add y₁ y₂) = R.add (toFun x y₁) (toFun x y₂)

/-- `A^e`-bimodule endomorphisms `Hom_{A^e}(A, A)`. -/
structure BimodEnd (R : AssocAlg) where
  toFun : R.A → R.A
  map_left : ∀ a x : R.A, toFun (R.mul a x) = R.mul a (toFun x)
  map_right : ∀ x b : R.A, toFun (R.mul x b) = R.mul (toFun x) b

/-- Composition of `A^e`-bimodule endomorphisms. -/
def compBimodEnd {R : AssocAlg} (φ ψ : BimodEnd R) : BimodEnd R where
  toFun x := φ.toFun (ψ.toFun x)
  map_left a x := by rw [ψ.map_left, φ.map_left]
  map_right x b := by rw [ψ.map_right, φ.map_right]

/-- Hochschild differential `δ^0 : C^0(A, A) → C^1(A, A)`, `(δ^0 a)(x) = a·x - x·a`. -/
def delta0Fn (R : AssocAlg) (a : R.A) (x : R.A) : R.A :=
  R.sub (R.mul a x) (R.mul x a)

/-- Hochschild differential `δ^1 : C^1(A, A) → C^2(A, A)`,
    `(δ^1 f)(x, y) = x·f(y) - f(x·y) + f(x)·y`. -/
def delta1Fn (R : AssocAlg) (f : Cochain1 R) (x y : R.A) : R.A :=
  R.add (R.sub (R.mul x (f.toFun y)) (f.toFun (R.mul x y))) (R.mul (f.toFun x) y)

/-- Hochschild differential `δ^2 : C^2(A, A) → C^3(A, A)`,
    `(δ^2 μ)(x, y, z) = x·μ(y, z) - μ(x·y, z) + μ(x, y·z) - μ(x, y)·z`. -/
def delta2Fn (R : AssocAlg) (μ : Cochain2 R) (x y z : R.A) : R.A :=
  R.sub
    (R.add (R.sub (R.mul x (μ.toFun y z)) (μ.toFun (R.mul x y) z))
           (μ.toFun x (R.mul y z)))
    (R.mul (μ.toFun x y) z)

/-- 0-cocycles `ker δ^0 = Z(A) = HH^0(A, A)`. -/
def IsCocycle0 (R : AssocAlg) (a : R.A) : Prop :=
  ∀ x : R.A, delta0Fn R a x = R.zero

/-- 1-cocycles `ker δ^1 = Der(A, A)`. -/
def IsCocycle1 (R : AssocAlg) (f : Cochain1 R) : Prop :=
  ∀ x y : R.A, delta1Fn R f x y = R.zero

/-- 2-cocycles `ker δ^2`. -/
def IsCocycle2 (R : AssocAlg) (μ : Cochain2 R) : Prop :=
  ∀ x y z : R.A, delta2Fn R μ x y z = R.zero

/-- The multiplication 2-cochain `m(x, y) = x · y`. -/
def multCochain (R : AssocAlg) : Cochain2 R where
  toFun x y := R.mul x y
  map_add_left x₁ x₂ y := R.right_distrib x₁ x₂ y
  map_add_right x y₁ y₂ := R.left_distrib x y₁ y₂

/-- Gerstenhaber bracket `[f, g]_G = f ∘ g - g ∘ f` on `C^1(A, A)`. -/
def gBracket11Fn (R : AssocAlg) (f g : Cochain1 R) (x : R.A) : R.A :=
  R.sub (f.toFun (g.toFun x)) (g.toFun (f.toFun x))

/-- Gerstenhaber bracket `[f, μ]_G(x, y) = f(μ(x, y)) - μ(f(x), y) - μ(x, f(y))`
    on `C^1(A, A) × C^2(A, A) → C^2(A, A)`. -/
def gBracket12Fn (R : AssocAlg) (f : Cochain1 R) (μ : Cochain2 R) (x y : R.A) : R.A :=
  R.sub (R.sub (f.toFun (μ.toFun x y)) (μ.toFun (f.toFun x) y)) (μ.toFun x (f.toFun y))

/-- Main theorem covering MathOverflow 339290:
    1. Hochschild cochain complex & multiplication-bracket identity:
       - `δ^1 (δ^0 a) = 0`, `δ^2 (δ^1 f) = 0`, and `δ^1 f = -[f, m]_G`.
    2. Derived-Hom degree-0 identification `Hom_{A^e}(A, A) ≃ HH^0(A, A)`:
       - Canonical equivalence `BimodEnd R ≃ { z : R.A // IsCocycle0 R z }`
         given by evaluation at `1`, and commutativity of `compBimodEnd`.
    3. Gerstenhaber bracket Lie algebra & cohomology descent on `HH^0, HH^1, HH^2`:
       - `HH^1 × HH^0 → HH^0` (preserves `ker δ^0`, vanishes on `im δ^0`);
       - `HH^1 × HH^1 → HH^1` (preserves `ker δ^1`, `[f, δ^0 a]_G = δ^0 (f a)`,
         antisymmetry, and Jacobi identity);
       - `HH^1 × HH^2 → HH^2` (preserves `ker δ^2`, and
         `[f, δ^1 g]_G = δ^1 ([f, g]_G)`).
    4. Concrete non-degenerate witness (`ℤ[x, y]/(x^2, xy, y^2)`):
       - Derivations `D₁, D₂ ∈ ker δ^1` with `[D₁, D₂]_G ≠ 0` and not an inner
         derivation (`¬ ∃ a, ∀ x, gBracket11Fn R D₁ D₂ x = delta0Fn R a x`),
         and a central element `z ∈ ker δ^0` with `D₁ z ≠ 0`. -/
theorem main :
    (∀ R : AssocAlg,
      (∀ a : R.A, ∀ x y : R.A,
        R.add (R.sub (R.mul x (delta0Fn R a y)) (delta0Fn R a (R.mul x y)))
              (R.mul (delta0Fn R a x) y) = R.zero) ∧
      (∀ f : Cochain1 R, ∀ x y z : R.A,
        R.sub
          (R.add (R.sub (R.mul x (delta1Fn R f y z)) (delta1Fn R f (R.mul x y) z))
                 (delta1Fn R f x (R.mul y z)))
          (R.mul (delta1Fn R f x y) z) = R.zero) ∧
      (∀ f : Cochain1 R, ∀ x y : R.A,
        delta1Fn R f x y = R.neg (gBracket12Fn R f (multCochain R) x y))) ∧
    (∀ R : AssocAlg,
      (∃ e : BimodEnd R ≃ { z : R.A // IsCocycle0 R z },
        (∀ φ : BimodEnd R, (e φ).val = φ.toFun R.one) ∧
        (∀ z : { z : R.A // IsCocycle0 R z }, ∀ x : R.A,
          (e.symm z).toFun x = R.mul z.val x)) ∧
      (∀ φ ψ : BimodEnd R, compBimodEnd φ ψ = compBimodEnd ψ φ)) ∧
    (∀ R : AssocAlg,
      (∀ f : Cochain1 R, IsCocycle1 R f → ∀ z : R.A, IsCocycle0 R z →
        IsCocycle0 R (f.toFun z)) ∧
      (∀ a z : R.A, IsCocycle0 R z → delta0Fn R a z = R.zero) ∧
      (∀ f g : Cochain1 R, IsCocycle1 R f → IsCocycle1 R g →
        ∀ x y : R.A,
          R.add (R.sub (R.mul x (gBracket11Fn R f g y)) (gBracket11Fn R f g (R.mul x y)))
                (R.mul (gBracket11Fn R f g x) y) = R.zero) ∧
      (∀ f : Cochain1 R, IsCocycle1 R f → ∀ a x : R.A,
        R.sub (f.toFun (delta0Fn R a x)) (delta0Fn R a (f.toFun x)) =
          delta0Fn R (f.toFun a) x) ∧
      (∀ f g : Cochain1 R, ∀ x : R.A,
        R.add (gBracket11Fn R f g x) (gBracket11Fn R g f x) = R.zero) ∧
      (∀ f g h : Cochain1 R, ∀ x : R.A,
        R.add
          (R.add
            (R.sub (f.toFun (gBracket11Fn R g h x)) (gBracket11Fn R g h (f.toFun x)))
            (R.sub (g.toFun (gBracket11Fn R h f x)) (gBracket11Fn R h f (g.toFun x))))
          (R.sub (h.toFun (gBracket11Fn R f g x)) (gBracket11Fn R f g (h.toFun x))) = R.zero) ∧
      (∀ f : Cochain1 R, IsCocycle1 R f → ∀ μ : Cochain2 R, IsCocycle2 R μ →
        ∀ x y z : R.A,
          R.sub
            (R.add (R.sub (R.mul x (gBracket12Fn R f μ y z))
                          (gBracket12Fn R f μ (R.mul x y) z))
                   (gBracket12Fn R f μ x (R.mul y z)))
            (R.mul (gBracket12Fn R f μ x y) z) = R.zero) ∧
      (∀ f g : Cochain1 R, IsCocycle1 R f → ∀ x y : R.A,
        R.sub (R.sub (f.toFun (delta1Fn R g x y)) (delta1Fn R g (f.toFun x) y))
              (delta1Fn R g x (f.toFun y)) =
          R.add (R.sub (R.mul x (gBracket11Fn R f g y)) (gBracket11Fn R f g (R.mul x y)))
                (R.mul (gBracket11Fn R f g x) y))) ∧
    (∃ (R : AssocAlg) (D₁ D₂ : Cochain1 R) (z : R.A),
      IsCocycle1 R D₁ ∧ IsCocycle1 R D₂ ∧
      (∃ x : R.A, gBracket11Fn R D₁ D₂ x ≠ R.zero) ∧
      (¬ ∃ a : R.A, ∀ x : R.A, gBracket11Fn R D₁ D₂ x = delta0Fn R a x) ∧
      IsCocycle0 R z ∧ D₁.toFun z ≠ R.zero) := by
  sorry

end OMA.S_mo_339290
