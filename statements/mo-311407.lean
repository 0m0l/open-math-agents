import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Discriminant and Artin–Schreier operations on quadratic curves

Source: https://mathoverflow.net/questions/311407

The question asks for an endomorphism of a class of curves over another
ground field that preserves points. Monic quadratic equations in `x` with
coefficients in `K[y]` give such a class. In characteristic different from
two, the discriminant construction preserves the bounds `deg b ≤ d` and
`deg c ≤ 2d` for `x² + b(y)x + c(y)`. For `d ≥ 1` these equations have
total degree at most `2d`. The coordinate change preserves the point fiber
over every `y` in every field extension, including fibers with repeated roots.
For example, over the field of three elements this operation changes the
equation `x² + x + y = 0` into `z² + y - 1 = 0`.

In characteristic two, take the class with nonzero constant linear
coefficient. The Artin–Schreier operation preserves the degree in `y` and
is idempotent on this class. It also gives a bijection on each point fiber
over every extension. Translation by one exchanges the two roots in each
nonempty transformed fiber.
-/

namespace OMA.S_mo_311407

noncomputable section

universe u v

abbrev Quadratic (K : Type u) [Field K] := Polynomial K × Polynomial K

def boundedDegree {K : Type u} [Field K] (d : ℕ) (q : Quadratic K) : Prop :=
  q.1.natDegree ≤ d ∧ q.2.natDegree ≤ 2 * d

def quadraticValue {K : Type u} {L : Type v} [Field K] [Field L]
    (φ : K →+* L) (q : Quadratic K) (x y : L) : L :=
  x ^ 2 + q.1.eval₂ φ y * x + q.2.eval₂ φ y

def fiber {K : Type u} {L : Type v} [Field K] [Field L]
    (φ : K →+* L) (q : Quadratic K) (y : L) :=
  { x : L // quadraticValue φ q x y = 0 }

def discriminant {K : Type u} [Field K] (q : Quadratic K) : Polynomial K :=
  q.1 * q.1 - Polynomial.C 4 * q.2

def discriminantTransform {K : Type u} [Field K] (q : Quadratic K) : Quadratic K :=
  (0, -discriminant q)

abbrev ConstantLinear (K : Type u) [Field K] := { q : K × Polynomial K // q.1 ≠ 0 }

def asQuadratic {K : Type u} [Field K] (q : ConstantLinear K) : Quadratic K :=
  (Polynomial.C q.val.1, q.val.2)

def artinSchreierTransform {K : Type u} [Field K] (q : ConstantLinear K) : ConstantLinear K :=
  ⟨(1, Polynomial.C ((q.val.1 ^ 2)⁻¹) * q.val.2), one_ne_zero⟩

theorem main :
    (∀ (K : Type u) [Field K], (2 : K) ≠ 0 →
      (∀ (d : ℕ) (q : Quadratic K), boundedDegree d q →
        boundedDegree d (discriminantTransform q)) ∧
      (∀ (q : Quadratic K),
        discriminant (discriminantTransform q) ≠ 0 ↔ discriminant q ≠ 0) ∧
      (∀ (L : Type v) [Field L] (φ : K →+* L) (q : Quadratic K) (y : L),
        ∃ e : fiber φ q y ≃ fiber φ (discriminantTransform q) y,
          (∀ x, (e x).val = 2 * x.val + q.1.eval₂ φ y) ∧
          (∀ z, (e.symm z).val = (z.val - q.1.eval₂ φ y) / 2))) ∧
    (∀ (K : Type u) [Field K], (2 : K) = 0 →
      (∀ (q : ConstantLinear K),
        (artinSchreierTransform q).val.2.natDegree = q.val.2.natDegree ∧
        artinSchreierTransform (artinSchreierTransform q) = artinSchreierTransform q) ∧
      (∀ (L : Type v) [Field L] (φ : K →+* L) (q : ConstantLinear K) (y : L),
        ∃ e : fiber φ (asQuadratic q) y ≃ fiber φ (asQuadratic (artinSchreierTransform q)) y,
          (∀ x, (e x).val = (φ q.val.1)⁻¹ * x.val) ∧
          (∀ z, (e.symm z).val = φ q.val.1 * z.val) ∧
          (∀ z : fiber φ (asQuadratic (artinSchreierTransform q)) y,
            z.val + 1 ≠ z.val ∧
            quadraticValue φ (asQuadratic (artinSchreierTransform q)) (z.val + 1) y = 0))) := by
  sorry

end

end OMA.S_mo_311407
