import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Algebra.Field.ZMod

/-!
# Unfolding a periodic tensor product can overestimate the requested bound

Source: https://mathoverflow.net/questions/467718

Let K be the field with two elements and R = K[e]/(e^2). Take F to have one
free R-generator in each parity and both differentials equal to multiplication
by e. In the ordered basis (1,e), multiplication by e sends (u,v) to (0,u).
All the signs of the tensor differential are +1 over K.

We use the total direct sum of the chain groups to compute total homology. On
the ordinary tensor of two unfoldings there is one free generator in each
bidegree (a,b) of the square grid. In the displayed coordinates the differential
at (a,b) sums the scalar coordinates from (a+1,b) and (a,b+1) into the e
coordinate. Out-of-range coordinates are zero.

For the unfolding of the periodic tensor product, each degree has two free
generators, indexed by the two choices of the first factor's parity. Each
differential has every matrix entry equal to e. Thus both e coordinates in a
row receive the sum of the two scalar coordinates from the next row.

For a square-zero differential D on the direct sum, homologyDim is the
dimension of the quotient of cycles by boundaries. This is the sum of the
homology dimensions in all degrees.
-/

namespace OMA.S_mo_467718

abbrev K := ZMod 2

/-- The linear map induced by multiplying the coefficient matrix T by e. -/
def epsilonMatrix {V : Type} [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) : V × V →ₗ[K] V × V :=
  (0 : V × V →ₗ[K] V).prod (T.comp (LinearMap.fst K V V))

/-- Read the next coordinate, extending a finite sequence by zero. -/
def next {n : ℕ} (f : Fin n → K) (a : Fin n) : K :=
  if h : a.val + 1 < n then f ⟨a.val + 1, h⟩ else 0

abbrev Grid (n : ℕ) := Fin n → Fin n → K
abbrev TwoRows (n : ℕ) := Fin n → (K × K)

/-- The sum of the two shifts in the ordinary tensor product. -/
def grid (n : ℕ) : Grid n →ₗ[K] Grid n where
  toFun f a b := next (fun c => f c b) a + next (f a) b
  map_add' f g := by
    funext a b
    by_cases ha : a.val + 1 < n <;> by_cases hb : b.val + 1 < n <;>
      simp [next, ha, hb, add_comm, add_left_comm]
  map_smul' c f := by
    funext a b
    by_cases ha : a.val + 1 < n <;> by_cases hb : b.val + 1 < n <;>
      simp [next, ha, hb, mul_add]

/-- Sum the coefficients in the two basis directions in the next degree. -/
def rowSum (n : ℕ) : TwoRows n →ₗ[K] (Fin n → K) where
  toFun f := next (fun c => (f c).1 + (f c).2)
  map_add' f g := by
    funext a
    by_cases h : a.val + 1 < n <;>
      simp [next, h, add_comm, add_left_comm]
  map_smul' c f := by
    funext a
    by_cases h : a.val + 1 < n <;> simp [next, h, mul_add]

/-- Place the same coefficient in both basis directions of a degree. -/
def diagonal (n : ℕ) : (Fin n → K) →ₗ[K] TwoRows n where
  toFun f a := (f a, f a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev periodic (n : ℕ) : TwoRows n →ₗ[K] TwoRows n :=
  (diagonal n).comp (rowSum n)

noncomputable def homologyDim {V : Type} [AddCommGroup V] [Module K V]
    (D : V →ₗ[K] V) : ℕ :=
  Module.finrank K
    (LinearMap.ker D ⧸ (LinearMap.range D).comap (LinearMap.ker D).subtype)

/-- Total homology dimension of the ordinary tensor of the two unfoldings. -/
noncomputable abbrev ordinaryHomology (i : ℕ) : ℕ :=
  homologyDim (epsilonMatrix (grid (2 * i)))

/-- Total homology dimension of the unfolding of the periodic tensor. -/
noncomputable abbrev periodicHomology (i : ℕ) : ℕ :=
  homologyDim (epsilonMatrix (periodic (2 * i)))

/-- The two dimensions and failure of the proposed estimate after subtracting
a fixed constant inside its left factor and adding a fixed constant on the right. -/
theorem main :
    (∀ i : ℕ, 1 ≤ i → ordinaryHomology i = 4 * i ∧ periodicHomology i = 4 * i + 2) ∧
    (∀ A B N : ℕ, ∃ i ≥ N,
      ordinaryHomology i + A * i + B < i * periodicHomology i) := by
  sorry

end OMA.S_mo_467718
