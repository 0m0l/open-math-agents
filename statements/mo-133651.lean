import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Logic.Denumerable
import Mathlib.Data.Rat.Denumerable
import Mathlib.Tactic.Group
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A maximal irreducible infinite-index subfactor of finite depth
Source: https://mathoverflow.net/questions/133651/is-there-a-maximal-finite-depth-infinite-index-irreducible-subfactor
Credit: @Cameron-Lyons

An existence question. We give an example in the class of group
von Neumann algebras on their regular Hilbert spaces. Both algebras
are concrete von Neumann algebras. We ask for a trivial relative
commutant, no intermediate von Neumann algebras at all, a faithful
tracial vector state and infinite subgroup index. The infinite subgroup
makes even the smaller factor infinite dimensional.

We use finite depth in the sense of bounded generation level of
bimodules, as in the infinite-group example in the question. We give
the stronger condition of actual unitary stabilization of alternating
relative tensor powers. This does not require finite rank.

Here are the concrete index and fusion formulas used in the statement.
For N=L(H) in M=L(B), the right N-module ℓ²(B) is the orthogonal sum
of one copy of ℓ²(H) per left coset. Thus [M:N] = card (B/H).
The action identifies B/H with ℚ by gH ↦ π(g)(0).
For k+1 copies of ℓ²(B) fused over L(H), use the orthonormal basis
of the balanced product B ×_H ... ×_H B. Indeed the inner product
on group vectors uses E_N(λ_g) = 1_H(g) λ_g at each fusion.
The resulting basis labels are the total product b and the k left
cosets of the successive proper partial products. These are complete
invariants since one may insert h and h⁻¹ between any two factors.
Left multiplication acts on the product and every coset, right
multiplication only on the product. This gives the actions below.
A unitary intertwining them for k=4 and k=3 gives equality at
alternating lengths 8 and 6 on the M-M side. Tensoring and restricting
the endpoints gives eventual stabilization on all four sides.
-/

namespace OMA.S_mo_133651

open Set Function
open scoped Classical ComplexConjugate InnerProductSpace lp Topology

noncomputable section

abbrev Space (I : Type) := lp (fun _ : I => ℂ) 2
abbrev Op (I : Type) := Space I →L[ℂ] Space I

def delta {I : Type} (i : I) : Space I := lp.single 2 i (1 : ℂ)

variable {B : Type} [Group B]

def generators (H : Subgroup B) : Set (Op B) :=
  {T | ∃ h ∈ H, ∀ (v : Space B) x, T v x = v (h⁻¹ * x)}

def regular (H : Subgroup B) : Set (Op B) :=
  Set.centralizer (Set.centralizer (generators H))

def tr (T : Op B) : ℂ := T (delta 1) 1

abbrev Labels (B : Type) (k : ℕ) := B × (Fin k → ℚ)

def move {k : ℕ} (π : B →* Equiv.Perm ℚ) (a b : B) (x : Labels B k) : Labels B k :=
  (a * x.1 * b, fun j => π a (x.2 j))

def stabilizes (π : B →* Equiv.Perm ℚ) : Prop :=
  ∃ U : Space (Labels B 4) ≃ₗᵢ[ℂ] Space (Labels B 3),
    ∀ (a b : B) (v w : Space (Labels B 4)),
    (∀ x, w (move π a b x) = v x) → ∀ y, U w (move π a b y) = U v y

theorem main :
    ∃ (B : Type) (_ : Group B) (_ : Countable B)
      (π : B →* Equiv.Perm ℚ) (H : Subgroup B)
      (N M : VonNeumannAlgebra (Space B)),
      Infinite H ∧ Infinite (B ⧸ H) ∧
      (∀ b, b ∈ H ↔ π b 0 = 0) ∧ (∀ q, ∃ b, π b 0 = q) ∧
      (N : Set (Op B)) = regular H ∧ (M : Set (Op B)) = regular ⊤ ∧
      N < M ∧
      (∀ X ∈ M, ∀ Y ∈ M, tr (X * Y) = tr (Y * X)) ∧
      (∀ X ∈ M, tr (star X * X) = 0 → X = 0) ∧
      (∀ X ∈ M, (∀ Y ∈ N, X * Y = Y * X) → ∃ c : ℂ, X = c • (1 : Op B)) ∧
      (∀ P : VonNeumannAlgebra (Space B), N ≤ P → P ≤ M → P = N ∨ P = M) ∧
      stabilizes π := by
  sorry

end

end OMA.S_mo_133651
