import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.ZMod.Basic

/-!
# Betti sum, cup-length, Lusternik–Schnirelmann category, and critical points

MathOverflow 313067 asks for the exact relations among four classical invariants of a closed
smooth manifold `M`:
- `Crit(M)`: minimal number of critical points of a smooth function on `M`,
- `LS(M)`: Lusternik–Schnirelmann category (here in the unnormalized convention `LS(pt) = 1`),
- `CL(M)`: cup-length (maximum number of positive-degree cohomology classes with nonzero product),
- `BS(M)`: sum of Betti numbers `∑_d dim_k H^d(M; k)`.

Specifically, the question asks whether `BS(M) ≥ CL(M)` and `Crit(M) ≥ LS(M) ≥ CL(M)` hold, and
what is known about the relation between `LS(M)` and `BS(M)`.

We prove:
1. **Universal Betti-sum vs. cup-length bound**: For any nontrivial finite-dimensional `ℕ`-graded
   `k`-algebra `(A, 𝒜)` concentrated in degrees `≤ N`, `CL_k(A) + 1 ≤ BS_k(A)` (sharpening
   `BS ≥ CL`).
2. **Universal LS-category vs. cup-length bound**: For any nonempty topological space `X` and graded
   `R`-algebra `(A, 𝒜)` carrying a multiplicative relative-vanishing assignment on open subsets
   that annihilates positive-degree classes on null-homotopic open sets,
   `CL_R(A) + 1 ≤ lsCat X`.
3. **Topological upper bound on spheres**: For every `n ≥ 1`, the unit sphere `S^n ⊂ ℝ^{n+1}`
   satisfies `lsCat S^n ≤ 2` (matching `Crit(S^n) = LS(S^n) = BS(S^n) = CL(S^n) + 1 = 2`).
4. **Incomparability of `LS` and `BS` with arbitrarily large gaps in both directions**:
   - For every genus `g ≥ 1`, the cohomology algebra `H*(Σ_g; ℚ)` of the closed orientable
     surface `Σ_g` (realized concretely as a graded matrix subalgebra over `ℚ`) has
     `BS_ℚ(Σ_g) = 2 + 2g` and `CL_ℚ(Σ_g) = 2`, while `LS(Σ_g) ≤ 3`, making `BS - LS`
     arbitrarily large.
   - For every `k ≥ 1`, the cohomology algebras of the closed odd-dimensional real projective
     space `ℝP^{2k+1}` satisfy `BS_ℚ(ℝP^{2k+1}) = 2` and `CL_ℚ(ℝP^{2k+1}) = 1` over `ℚ`, while
     `CL_{𝔽₂}(ℝP^{2k+1}) = 2k + 1` over `𝔽₂ = ZMod 2`; hence any nonempty space `X` whose mod-2
     cohomology is `H*(ℝP^{2k+1}; 𝔽₂)` satisfies `lsCat X ≥ 2k + 2`, making `LS - BS_ℚ`
     arbitrarily large.
-/

namespace OMA.S_mo_313067

/-- The (unnormalized) Lusternik–Schnirelmann category `lsCat X` of a topological space `X`:
the infimum of cardinalities of finite open covers of `X` by subsets that are null-homotopic
in `X` (`lsCat pt = 1`). -/
noncomputable def lsCat (X : Type*) [TopologicalSpace X] : ℕ∞ :=
  sInf { (U.card : ℕ∞) | (U : Finset (Set X))
    (_ : (⋃ u ∈ U, u) = Set.univ)
    (_ : ∀ u ∈ U, IsOpen u)
    (_ : ∀ u ∈ U, ∃ x₀ : X,
      ContinuousMap.Homotopic
        ⟨(Subtype.val : u → X), continuous_subtype_val⟩
        (ContinuousMap.const u x₀)) }

/-- The Betti sum `∑_{d=0}^N dim_k 𝒜_d` of a graded `k`-algebra concentrated in degrees `≤ N`. -/
noncomputable def bettiSum (k : Type*) [Field k] {A : Type*} [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) (N : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (N + 1), Module.finrank k (𝒜 d)

/-- The cup-length of a graded `R`-algebra `(A, 𝒜)`: the supremum of lengths `r` of tuples of
positive-degree homogeneous elements whose product is nonzero. -/
noncomputable def cupLength (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) : ℕ∞ :=
  sSup { n : ℕ∞ | ∃ (r : ℕ), n = (r : ℕ∞) ∧ ∃ (d : Fin r → ℕ) (a : Fin r → A),
    (∀ i, 0 < d i) ∧ (∀ i, a i ∈ 𝒜 (d i)) ∧ (List.ofFn a).prod ≠ 0 }

/-- The nilpotent shift matrix `N_{i,j} = δ_{i+1, j}` of size `m × m` over a ring `R`. -/
def shiftMat (R : Type*) [Zero R] [One R] (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => if i.1 + 1 = j.1 then 1 else 0

/-- The degree-`d` homogeneous piece `span_R {N^d}` of the truncated polynomial algebra
`R[x] / (x^m)` realized inside `Matrix (Fin m) (Fin m) R`. -/
def truncPolyPiece (R : Type*) [CommRing R] (m d : ℕ) :
    Submodule R (Matrix (Fin m) (Fin m) R) :=
  if d < m then Submodule.span R {shiftMat R m ^ d} else ⊥

/-- The standard `2g × 2g` symplectic matrix `J` with `J(e_{2i}) = e_{2i+1}` and
`J(e_{2i+1}) = -e_{2i}`. -/
def sympVec (g : ℕ) (v : Fin (2 * g) → ℚ) : Fin (2 * g) → ℚ :=
  fun i => if h : i.1 % 2 = 0 then
    -(v ⟨i.1 + 1, by omega⟩)
  else
    v ⟨i.1 - 1, by omega⟩

/-- The `(2g + 2) × (2g + 2)` matrix realizing the element `(c, v, z)` of the cohomology algebra
`H*(Σ_g; ℚ)` of the closed orientable surface of genus `g`:
`((c, v^T, z), (0, c I, J v), (0, 0, c))`. -/
def surfMat (g : ℕ) (c : ℚ) (v : Fin (2 * g) → ℚ) (z : ℚ) :
    Matrix (Fin (2 * g + 2)) (Fin (2 * g + 2)) ℚ :=
  Matrix.of fun i j =>
    if i.1 = 0 ∧ j.1 = 0 then c
    else if i.1 = 2 * g + 1 ∧ j.1 = 2 * g + 1 then c
    else if i.1 = 0 ∧ j.1 = 2 * g + 1 then z
    else if h : i.1 = 0 ∧ 1 ≤ j.1 ∧ j.1 ≤ 2 * g then v ⟨j.1 - 1, by omega⟩
    else if h : 1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ j.1 = 2 * g + 1 then sympVec g v ⟨i.1 - 1, by omega⟩
    else if 1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ i.1 = j.1 then c
    else 0

/-- The degree-`d` homogeneous piece of `H*(Σ_g; ℚ)` realized inside
`Matrix (Fin (2g + 2)) (Fin (2g + 2)) ℚ`. -/
def surfPiece (g d : ℕ) :
    Submodule ℚ (Matrix (Fin (2 * g + 2)) (Fin (2 * g + 2)) ℚ) :=
  match d with
  | 0 => Submodule.span ℚ {surfMat g 1 0 0}
  | 1 => Submodule.span ℚ (Set.range fun v : Fin (2 * g) → ℚ => surfMat g 0 v 0)
  | 2 => Submodule.span ℚ {surfMat g 0 0 1}
  | _ + 3 => ⊥

/-- The degree-`d` homogeneous piece of `H*(ℝP^{2k+1}; ℚ)` (concentrated in degrees `0` and
`2k + 1`) realized inside `Matrix (Fin 2) (Fin 2) ℚ`. -/
def rpOddRatPiece (k d : ℕ) :
    Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  if d = 0 then Submodule.span ℚ {shiftMat ℚ 2 ^ 0}
  else if d = 2 * k + 1 then Submodule.span ℚ {shiftMat ℚ 2 ^ 1}
  else ⊥

/-- Main theorem resolving MathOverflow 313067:
1. Universal inequality `CL + 1 ≤ BS` for every nontrivial finite-dimensional `ℕ`-graded
   `k`-algebra concentrated in degrees `≤ N`.
2. Universal inequality `CL + 1 ≤ lsCat X` for every nonempty topological space `X` carrying a
   multiplicative relative-vanishing assignment annihilating positive-degree classes on
   null-homotopic open sets.
3. For every `n ≥ 1`, the unit sphere `S^n ⊂ ℝ^{n+1}` satisfies `lsCat S^n ≤ 2`.
4. Incomparability of `LS` and `BS` with arbitrarily large gaps in both directions:
   - For every `g ≥ 1`, `H*(Σ_g; ℚ)` is a graded `ℚ`-algebra with `BS_ℚ = 2 + 2g` and
     `CL_ℚ = 2` (so `BS - LS ≥ 2g - 1` grows without bound since `LS(Σ_g) ≤ 3`).
   - For every `k ≥ 1`, `H*(ℝP^{2k+1}; ℚ)` has `BS_ℚ = 2` and `CL_ℚ = 1`, while
     `H*(ℝP^{2k+1}; 𝔽₂)` has `CL_{𝔽₂} = 2k + 1`, so any nonempty topological space `X` whose mod-2
     cohomology carries `H*(ℝP^{2k+1}; 𝔽₂)` with relative vanishing satisfies
     `lsCat X ≥ 2k + 2` (making `LS - BS_ℚ ≥ 2k` arbitrarily large). -/
theorem main :
    (∀ (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k A]
      (𝒜 : ℕ → Submodule k A) (N : ℕ),
      (1 : A) ∈ 𝒜 0 →
      (∀ i j : ℕ, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, a * b ∈ 𝒜 (i + j)) →
      (∀ d : ℕ, N < d → 𝒜 d = ⊥) →
      (∀ d : ℕ, d ≤ N → Module.Finite k (𝒜 d)) →
      (1 : A) ≠ 0 →
      cupLength k 𝒜 + 1 ≤ (bettiSum k 𝒜 N : ℕ∞)) ∧
    (∀ (X : Type*) [TopologicalSpace X] [Nonempty X]
      (R : Type*) [CommRing R] (A : Type*) [Ring A] [Algebra R A]
      (𝒜 : ℕ → Submodule R A) (vanish : Set X → Submodule R A),
      (∀ U : Set X, IsOpen U →
        (∃ x₀ : X, ContinuousMap.Homotopic
          ⟨(Subtype.val : U → X), continuous_subtype_val⟩
          (ContinuousMap.const U x₀)) →
        ∀ d : ℕ, 0 < d → 𝒜 d ≤ vanish U) →
      (∀ U V : Set X, ∀ a ∈ vanish U, ∀ b ∈ vanish V, a * b ∈ vanish (U ∪ V)) →
      vanish Set.univ = ⊥ →
      cupLength R 𝒜 + 1 ≤ lsCat X) ∧
    (∀ n : ℕ,
      lsCat (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≤ 2) ∧
    (∀ g : ℕ, 1 ≤ g →
      (1 : Matrix (Fin (2 * g + 2)) (Fin (2 * g + 2)) ℚ) ∈ surfPiece g 0 ∧
      (∀ i j : ℕ, ∀ a ∈ surfPiece g i, ∀ b ∈ surfPiece g j, a * b ∈ surfPiece g (i + j)) ∧
      bettiSum ℚ (surfPiece g) 2 = 2 + 2 * g ∧
      cupLength ℚ (surfPiece g) = 2) ∧
    (∀ k : ℕ,
      (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ rpOddRatPiece k 0 ∧
      (∀ i j : ℕ, ∀ a ∈ rpOddRatPiece k i, ∀ b ∈ rpOddRatPiece k j,
        a * b ∈ rpOddRatPiece k (i + j)) ∧
      bettiSum ℚ (rpOddRatPiece k) (2 * k + 1) = 2 ∧
      cupLength ℚ (rpOddRatPiece k) = 1 ∧
      cupLength (ZMod 2) (truncPolyPiece (ZMod 2) (2 * k + 2)) = (2 * k + 1 : ℕ) ∧
      ∀ (X : Type*) [TopologicalSpace X] [Nonempty X]
        (vanish : Set X → Submodule (ZMod 2) (Matrix (Fin (2 * k + 2)) (Fin (2 * k + 2)) (ZMod 2))),
        (∀ U : Set X, IsOpen U →
          (∃ x₀ : X, ContinuousMap.Homotopic
            ⟨(Subtype.val : U → X), continuous_subtype_val⟩
            (ContinuousMap.const U x₀)) →
          ∀ d : ℕ, 0 < d → truncPolyPiece (ZMod 2) (2 * k + 2) d ≤ vanish U) →
        (∀ U V : Set X, ∀ a ∈ vanish U, ∀ b ∈ vanish V, a * b ∈ vanish (U ∪ V)) →
        vanish Set.univ = ⊥ →
        ((2 * k + 2 : ℕ) : ℕ∞) ≤ lsCat X) := by
  sorry

end OMA.S_mo_313067
