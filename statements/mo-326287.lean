import Mathlib

/-!
# Generic representation of PGL(3)

Source: https://mathoverflow.net/questions/326287
Credit: @chenyangsu

Let `F` be a non-archimedean locally compact field with ring of integers `𝒪` and maximal
ideal `𝓟`, and let `G = PGL(3, F)`. For `n : ℕ` let `H_n ≤ GL(3, F)` be the set of invertible
matrices whose entries satisfy

* `H_{2n}`:   row 1 in `(𝒪ˣ, 𝒪, 𝒪)`, row 2 in `(𝓟, 𝒪ˣ, 𝒪)`, row 3 in `(𝓟^(n+1), 𝓟^(n+1), 𝒪ˣ)`;
* `H_{2n+1}`: row 1 in `(𝒪ˣ, 𝒪, 𝒪)`, row 2 in `(𝓟, 𝒪ˣ, 𝒪)`, row 3 in `(𝓟^(n+2), 𝓟^(n+1), 𝒪ˣ)`,

and let `H̃_n` be the image of `H_n` in `G`. Let `(π, V)` be a smooth irreducible generic
representation of `G` with `V^{H̃_0} = 0`. The question asks to prove:

1. there is an integer `n > 0` with `V^{H̃_n} ≠ 0`;
2. if `m > 0` satisfies `V^{H̃_m} = 0` and `V^{H̃_(m+1)} ≠ 0`, then `dim V^{H̃_(m+1)} = 1`.

The asker says that (1) follows from Jacquet, Piatetski-Shapiro and Shalika (1981), and that
(2) is the part they cannot prove. The theorem `main` below is the conjunction of (1) and (2),
the two propositions the question asks to prove.

## Conventions

* The field `F` is a `IsNonarchimedeanLocalField` (Mathlib): a topological field with a
  valuation (`ValuativeRel`) inducing its topology, locally compact and with nontrivial
  valuation. These are exactly the non-archimedean locally compact fields. `𝒪[F]` is its ring
  of integers and `𝓂[F]` the maximal ideal of `𝒪[F]`. An element `x : F` lies in `𝓟^k` when
  `x` is the image of an element of the ideal power `𝓂[F] ^ k`, and in `𝒪ˣ` when it is the
  image of a unit of `𝒪[F]`.
* Representations are on complex vector spaces, as usual for smooth representations of
  p-adic groups. A representation of `PGL(3, F) = GL(3, F) / center` is encoded as a
  representation `ρ` of `GL (Fin 3) F` on which the center of `GL (Fin 3) F` (the scalar
  matrices) acts trivially. The topology on `GL (Fin 3) F` is the Mathlib one (units of the
  matrix ring with the product topology), and `PGL(3, F)` carries the quotient topology, so `ρ`
  is smooth as a representation of `PGL(3, F)` if and only if every vector has an open
  stabilizer in `GL (Fin 3) F`. Since the center acts trivially, `V^{H̃_n}` is the space of
  vectors fixed by every element of `H_n`.
* Irreducible: `V ≠ 0` and the only `GL (Fin 3) F`-stable subspaces are `0` and `V`.
* Generic: for some nontrivial additive character `ψ` of `F` there is a nonzero linear form
  `ℓ` on `V` with `ℓ (ρ u v) = ψ (u₁₂ + u₂₃) * ℓ v` for every upper triangular unipotent `u`
  (a Whittaker functional). Any such `ψ` is automatically continuous (it is trivial on the
  open stabilizer of a vector `v` with `ℓ v ≠ 0`), and all nondegenerate characters of the
  unipotent radical are conjugate under the diagonal torus, so this is the usual notion.
* Matrix indices are `0, 1, 2` in Lean for the rows and columns `1, 2, 3` of the question.
* Dimension is `Module.finrank ℂ`; `finrank = 1` forces the space to be finite dimensional
  of dimension one.
-/

namespace OMA.S_mo_326287

open ValuativeRel

variable (F : Type) [Field F] [ValuativeRel F]

/-- `x` lies in the `k`-th power `𝓟^k` of the maximal ideal of the ring of integers. -/
def InIdealPow (k : ℕ) (x : F) : Prop :=
  ∃ y : 𝒪[F], y ∈ 𝓂[F] ^ k ∧ (y : F) = x

/-- `x` lies in the unit group `𝒪ˣ` of the ring of integers. -/
def IsIntUnit (x : F) : Prop :=
  ∃ u : (𝒪[F])ˣ, ((u : 𝒪[F]) : F) = x

/-- The matrices of `GL(3, F)` with entries in
`(𝒪ˣ, 𝒪, 𝒪; 𝓟, 𝒪ˣ, 𝒪; 𝓟^a, 𝓟^b, 𝒪ˣ)`. -/
def boxSet (a b : ℕ) : Set (GL (Fin 3) F) :=
  {g | IsIntUnit F ((g : Matrix (Fin 3) (Fin 3) F) 0 0) ∧
       (g : Matrix (Fin 3) (Fin 3) F) 0 1 ∈ 𝒪[F] ∧
       (g : Matrix (Fin 3) (Fin 3) F) 0 2 ∈ 𝒪[F] ∧
       InIdealPow F 1 ((g : Matrix (Fin 3) (Fin 3) F) 1 0) ∧
       IsIntUnit F ((g : Matrix (Fin 3) (Fin 3) F) 1 1) ∧
       (g : Matrix (Fin 3) (Fin 3) F) 1 2 ∈ 𝒪[F] ∧
       InIdealPow F a ((g : Matrix (Fin 3) (Fin 3) F) 2 0) ∧
       InIdealPow F b ((g : Matrix (Fin 3) (Fin 3) F) 2 1) ∧
       IsIntUnit F ((g : Matrix (Fin 3) (Fin 3) F) 2 2)}

/-- The subgroup `H_n` of the question: for `n = 2k` the exponents in the last row are
`(k+1, k+1)`, and for `n = 2k+1` they are `(k+2, k+1)`. -/
def Hsub (n : ℕ) : Set (GL (Fin 3) F) :=
  boxSet F (n / 2 + 1 + n % 2) (n / 2 + 1)

variable {F}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The subspace `V^S` of vectors fixed by every element of `S`. -/
def fixedSub (ρ : Representation ℂ (GL (Fin 3) F) V) (S : Set (GL (Fin 3) F)) :
    Submodule ℂ V :=
  ⨅ g ∈ S, LinearMap.ker (ρ g - LinearMap.id)

/-- Smoothness: the stabilizer of every vector is a neighbourhood of the identity. -/
def IsSmooth [TopologicalSpace F] (ρ : Representation ℂ (GL (Fin 3) F) V) : Prop :=
  ∀ v : V, {g : GL (Fin 3) F | ρ g v = v} ∈ nhds (1 : GL (Fin 3) F)

/-- Algebraic irreducibility: `V ≠ 0` and there is no stable subspace other than `0` and `V`. -/
def IsIrreducibleRep (ρ : Representation ℂ (GL (Fin 3) F) V) : Prop :=
  Nontrivial V ∧
    ∀ W : Submodule ℂ V, (∀ g : GL (Fin 3) F, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤

/-- `g` is an upper triangular unipotent matrix. -/
def IsUpperUnipotent (g : GL (Fin 3) F) : Prop :=
  (∀ i : Fin 3, (g : Matrix (Fin 3) (Fin 3) F) i i = 1) ∧
    ∀ i j : Fin 3, j < i → (g : Matrix (Fin 3) (Fin 3) F) i j = 0

/-- Genericity: existence of a nonzero Whittaker functional for a nondegenerate character
`u ↦ ψ (u₁₂ + u₂₃)` of the upper triangular unipotent subgroup. -/
def IsGeneric (ρ : Representation ℂ (GL (Fin 3) F) V) : Prop :=
  ∃ ψ : AddChar F ℂ, ψ ≠ 1 ∧ ∃ ℓ : V →ₗ[ℂ] ℂ, ℓ ≠ 0 ∧
    ∀ u : GL (Fin 3) F, IsUpperUnipotent u → ∀ v : V,
      ℓ (ρ u v) = ψ ((u : Matrix (Fin 3) (Fin 3) F) 0 1 + (u : Matrix (Fin 3) (Fin 3) F) 1 2) * ℓ v

theorem main :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin 3) F) V),
      IsSmooth ρ →
      (∀ g ∈ Subgroup.center (GL (Fin 3) F), ρ g = 1) →
      IsIrreducibleRep ρ →
      IsGeneric ρ →
      fixedSub ρ (Hsub F 0) = ⊥ →
      (∃ n : ℕ, 0 < n ∧ fixedSub ρ (Hsub F n) ≠ ⊥) ∧
      (∀ m : ℕ, 0 < m → fixedSub ρ (Hsub F m) = ⊥ → fixedSub ρ (Hsub F (m + 1)) ≠ ⊥ →
        Module.finrank ℂ (fixedSub ρ (Hsub F (m + 1))) = 1) := by
  sorry

end OMA.S_mo_326287
