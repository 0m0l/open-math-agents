import Mathlib

/-!
# Incidence variety of 2x3 matrices and P^2: fibers, smoothness, birationality, non-equidimensionality

Source: https://mathoverflow.net/questions/464442 (answer score 1, "Nonequidimensional
birational Mori contractions").

The answer constructs the incidence variety
- `Y = M_{2×3}(k) ≅ 𝔸⁶`,
- `X = { (A, [v]) ∈ Y × ℙ²(k) | A v = 0 }`,
and claims that:
1. The projection `X → ℙ²(k)` has fiber `𝔸⁴` (a 4-dimensional linear subspace of `M_{2×3}(k)`).
2. The defining equations `A v = 0` have surjective differential (`δA ↦ (δA) v` onto `k²`)
   at every `(A, [v]) ∈ X` (hence `X` is smooth of dimension `6`).
3. The projection `π : X → Y` is surjective and birational: its fiber over `A` is
   - a single point when `rank(A) = 2` (equivalently, when the cross product of the two
     rows of `A`, i.e. the vector of signed `2×2` minors, is nonzero, giving an explicit
     inverse on the Zariski-open locus `{A | rank(A) = 2}`),
   - a projective line `ℙ¹(k)` (in bijection with `Projectivization k (Fin 2 → k)`)
     when `rank(A) = 1`,
   - the entire projective plane `ℙ²(k)` when `A = 0` (i.e. `rank(A) = 0`).
4. In particular, the exceptional locus `{rank(A) ≤ 1}` is not equidimensional over its
   image: explicit matrices of ranks `2`, `1`, and `0` have kernel dimensions `1`, `2`, and `3`
   (projective fiber dimensions `0`, `1`, and `2`).

Conventions and honest notes:
- Formalized over any field `k` using `Matrix (Fin 2) (Fin 3) k` and Mathlib's
  `Projectivization k (Fin 3 → k)`.
- What is NOT stated: scheme-theoretic properness of `X → Y`, Picard number 1 of `X`,
  and the Mori contraction / extremal-ray (`-K_X`-ample) property.

Credit: @yhay81
-/

namespace OMA.S_mo_464442

/-- The vector of signed `2×2` minors (row cross product) of a `2×3` matrix. -/
def crossRow {k : Type*} [CommRing k] (A : Matrix (Fin 2) (Fin 3) k) : Fin 3 → k :=
  ![A 0 1 * A 1 2 - A 0 2 * A 1 1,
    A 0 2 * A 1 0 - A 0 0 * A 1 2,
    A 0 0 * A 1 1 - A 0 1 * A 1 0]

/-- Linear map `A ↦ A v` whose kernel is the fiber of `X → ℙ²(k)` over `[v]`. -/
def evalAt {k : Type*} [Field k] (v : Fin 3 → k) :
    Matrix (Fin 2) (Fin 3) k →ₗ[k] (Fin 2 → k) where
  toFun A := A.mulVec v
  map_add' A B := Matrix.add_mulVec A B v
  map_smul' c A := by
    simp only [RingHom.id_apply, Matrix.smul_mulVec]

/-- Incidence relation `A v = 0` on `M_{2×3}(k) × ℙ²(k)`. -/
def inIncidence {k : Type*} [Field k] (A : Matrix (Fin 2) (Fin 3) k)
    (q : Projectivization k (Fin 3 → k)) : Prop :=
  A.mulVec q.rep = 0

/-- The fiber of `X → Y` over a matrix `A`. -/
def fiberOver {k : Type*} [Field k] (A : Matrix (Fin 2) (Fin 3) k) : Type _ :=
  { q : Projectivization k (Fin 3 → k) // inIncidence A q }

theorem main :
    ∀ (k : Type) [Field k],
      Module.finrank k (Matrix (Fin 2) (Fin 3) k) = 6 ∧
      (∀ (A : Matrix (Fin 2) (Fin 3) k) (q : Projectivization k (Fin 3 → k))
          (v : Fin 3 → k) (hv : v ≠ 0),
        Projectivization.mk k v hv = q →
          (inIncidence A q ↔ A.mulVec v = 0)) ∧
      (∀ q : Projectivization k (Fin 3 → k),
        Function.Surjective (evalAt q.rep) ∧
        Module.finrank k (LinearMap.ker (evalAt q.rep)) = 4) ∧
      (∀ A : Matrix (Fin 2) (Fin 3) k, Nonempty (fiberOver A)) ∧
      (∀ A : Matrix (Fin 2) (Fin 3) k,
        (A.rank = 2 ↔ crossRow A ≠ 0) ∧
        (A.rank = 2 →
          ∃ (h : crossRow A ≠ 0),
            (∀ q : Projectivization k (Fin 3 → k),
              inIncidence A q ↔ q = Projectivization.mk k (crossRow A) h)) ∧
        (A.rank = 1 →
          Module.finrank k (LinearMap.ker A.mulVecLin) = 2 ∧
          Nonempty (fiberOver A ≃ Projectivization k (Fin 2 → k))) ∧
        (A = 0 →
          A.rank = 0 ∧
          Module.finrank k (LinearMap.ker A.mulVecLin) = 3 ∧
          ∀ q : Projectivization k (Fin 3 → k), inIncidence A q)) ∧
      (∃ A₂ A₁ A₀ : Matrix (Fin 2) (Fin 3) k,
        A₂.rank = 2 ∧ A₁.rank = 1 ∧ A₀.rank = 0 ∧
        Module.finrank k (LinearMap.ker A₂.mulVecLin) = 1 ∧
        Module.finrank k (LinearMap.ker A₁.mulVecLin) = 2 ∧
        Module.finrank k (LinearMap.ker A₀.mulVecLin) = 3) := by
  sorry

end OMA.S_mo_464442
