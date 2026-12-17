import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_266702

/--
Strictly lower-triangular (de Jonquières) twisted Frobenius map on `n`-dimensional affine space
`Fin n → L` over a field `L` equipped with an automorphism `φ : L → L`:
each coordinate `i` acts as `x ↦ a i * φ (x i) + f i x`, where `f i` depends only on coordinates
strictly before `i`.
-/
def triFrob {L : Type*} [Add L] [Mul L] {n : ℕ}
    (φ : L → L) (a : Fin n → L) (f : (i : Fin n) → (Fin n → L) → L)
    (x : Fin n → L) (i : Fin n) : L :=
  a i * φ (x i) + f i x

/-- Addition on `𝔽₄ = {0, 1, ω, ω²}` encoded as `Fin 4` (characteristic 2). -/
def f4Add (x y : Fin 4) : Fin 4 :=
  match x.val, y.val with
  | 0, _ => y
  | _, 0 => x
  | 1, 1 => 0
  | 1, 2 => 3
  | 1, 3 => 2
  | 2, 1 => 3
  | 2, 2 => 0
  | 2, 3 => 1
  | 3, 1 => 2
  | 3, 2 => 1
  | _, _ => 0

/-- Multiplication on `𝔽₄ = {0, 1, ω, ω²}` encoded as `Fin 4` (`ω² = ω + 1`). -/
def f4Mul (x y : Fin 4) : Fin 4 :=
  match x.val, y.val with
  | 0, _ => 0
  | _, 0 => 0
  | 1, _ => y
  | _, 1 => x
  | 2, 2 => 3
  | 2, 3 => 1
  | 3, 2 => 1
  | _, _ => 2

/-- The Frobenius involution `x ↦ x²` on `𝔽₄` with fixed field `𝔽₂ = {0, 1}`. -/
def f4Frob (x : Fin 4) : Fin 4 := f4Mul x x

/-- First coordinate `F₁(x) = ω x² + ω²` of a non-linear de Jonquières twisted Frobenius on `𝔸²(𝔽₄)`. -/
def f4F1 (x : Fin 4) : Fin 4 := f4Add (f4Mul 2 (f4Frob x)) 3

/-- Non-linear triangular shift `f(x) = x³ + ω² · F₁(x)⁶` on `𝔽₄`. -/
def f4NonLin (x : Fin 4) : Fin 4 :=
  let g (z : Fin 4) : Fin 4 := f4Mul z (f4Mul z z)
  f4Add (g x) (f4Mul 3 (f4Frob (g (f4F1 x))))

/-- Second coordinate `F₂(x, y) = ω² y² + f(x)` of the twisted Frobenius on `𝔸²(𝔽₄)`. -/
def f4F2 (x y : Fin 4) : Fin 4 := f4Add (f4Mul 3 (f4Frob y)) (f4NonLin x)

/--
Elementary (cohomology-free) proof of rational-point counting `|X(K)| = |K|ⁿ` for twisted affine
spaces via explicit multiplicative/additive Hilbert 90 and fiberwise Galois descent:

1. **1D Galois descent (`𝔸¹`-forms over any quadratic Galois extension `L/K`, any characteristic)**:
   For any field `L` with a nontrivial involutive field automorphism `φ : L → L` and any affine-linear
   twisted Frobenius `F'(x) = a * φ(x) + b` with `(F')² = id`, the 1-cocycle relations
   `a * φ(a) = 1` and `a * φ(b) + b = 0` hold automatically, and there exists an explicit affine-linear
   bijection `ψ(y) = u * y + u * v` (`u ≠ 0`) conjugating `φ` to `F'` and restricting to a bijection
   `{y : L // φ y = y} → {x : L // F' x = x}`.
2. **Arbitrary-dimensional triangular (`de Jonquières`) `𝔸ⁿ`-forms**:
   For every `n : ℕ` and every strictly lower-triangular twisted Frobenius `triFrob φ a f` on `Fin n → L`
   with `(triFrob φ a f)² = id`, there is a bijection
   `(Fin n → {y : L // φ y = y}) → {x : Fin n → L // triFrob φ a f x = x}`, yielding `|X(K)| = |K|ⁿ`
   without étale cohomology or the Grothendieck–Lefschetz trace formula.
3. **Concrete non-linear finite-field witness (`𝔽₄/𝔽₂`, `q = 2`, `n = 2`)**:
   On `𝔽₄²`, the map `(x, y) ↦ (f4F1 x, f4F2 x y)` is a genuinely non-linear, non-Frobenius-affine
   de Jonquières involution distinct from `(f4Frob x, f4Frob y)`, whose `𝔽₂`-rational fixed-point set
   is in explicit bijection with `Fin 2 × Fin 2` (size `2² = 4`).
-/
theorem main :
    (∀ (L : Type*) [Field L] (φ : L → L),
      (∀ x y, φ (x + y) = φ x + φ y) →
      (∀ x y, φ (x * y) = φ x * φ y) →
      (∀ x, φ (φ x) = x) →
      (∃ w : L, φ w ≠ w) →
      ∀ (a b : L),
      (∀ x, a * φ (a * φ x + b) + b = x) →
      (a * φ a = 1 ∧ a * φ b + b = 0) ∧
      (∃ u v : L, u ≠ 0 ∧
        (∀ y, u * φ y + u * v = a * φ (u * y + u * v) + b) ∧
        ∃ ψ : {y : L // φ y = y} → {x : L // a * φ x + b = x},
          Function.Injective ψ ∧ Function.Surjective ψ)) ∧
    (∀ (L : Type*) [Field L] (φ : L → L),
      (∀ x y, φ (x + y) = φ x + φ y) →
      (∀ x y, φ (x * y) = φ x * φ y) →
      (∀ x, φ (φ x) = x) →
      (∃ w : L, φ w ≠ w) →
      ∀ (n : ℕ) (a : Fin n → L) (f : (i : Fin n) → (Fin n → L) → L),
      (∀ (i : Fin n) (x y : Fin n → L),
        (∀ j : Fin n, j.val < i.val → x j = y j) → f i x = f i y) →
      (∀ x : Fin n → L, triFrob φ a f (triFrob φ a f x) = x) →
      ∃ Ψ : (Fin n → {y : L // φ y = y}) → {x : Fin n → L // triFrob φ a f x = x},
        Function.Injective Ψ ∧ Function.Surjective Ψ) ∧
    ((∀ x y : Fin 4, f4Frob (f4Add x y) = f4Add (f4Frob x) (f4Frob y) ∧
                     f4Frob (f4Mul x y) = f4Mul (f4Frob x) (f4Frob y)) ∧
     (∀ x : Fin 4, f4Frob (f4Frob x) = x) ∧
     (∀ x : Fin 4, f4Frob x = x ↔ x = 0 ∨ x = 1) ∧
     (∀ c d : Fin 4, ∃ x : Fin 4, f4NonLin x ≠ f4Add (f4Mul c x) d) ∧
     (∀ c d : Fin 4, ∃ x : Fin 4, f4NonLin x ≠ f4Add (f4Mul c (f4Frob x)) d) ∧
     (∀ x y : Fin 4, f4F1 (f4F1 x) = x ∧ f4F2 (f4F1 x) (f4F2 x y) = y) ∧
     (∃ x y : Fin 4, f4F1 x ≠ f4Frob x ∨ f4F2 x y ≠ f4Frob y) ∧
     ∃ e : Fin 2 × Fin 2 → {p : Fin 4 × Fin 4 // f4F1 p.1 = p.1 ∧ f4F2 p.1 p.2 = p.2},
       Function.Injective e ∧ Function.Surjective e) := by
  sorry

end OMA.S_mo_266702
