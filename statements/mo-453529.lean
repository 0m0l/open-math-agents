import Mathlib

/-!
# MathOverflow 453529 — Schauder bases in nuclear Fréchet spaces

Source: https://mathoverflow.net/questions/453529

The question asks whether every nuclear Fréchet space has a Schauder basis.
The statement uses the characterization of nuclear Fréchet spaces over the
real or complex field as sequential projective limits of Banach spaces with
nuclear bonding maps. The projective limit is the submodule of compatible
families with the topology inherited from the product. The expansion of a
nuclear operator is a countable sum of rank-one terms with summable products
of functional and vector norms.

The Schauder basis is a sequence of vectors with continuous biorthogonal
coordinate functionals, and its partial sums converge for every vector.
A finite basis is represented by extending both families with zeros.

Already answered on MathOverflow in the comments, with no posted answer: one
comment says the answer is negative and cites Mitiagin and Zobin (1974), and
Dmitri Pavlov adds Djakov and Mitiagin (1976), a nuclear Fréchet space whose
product with any nuclear Fréchet space has no basis; the asker thanked both.
The disproof here is a self-contained example in the style of Vogt.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_453529

open Filter Topology
open scoped BigOperators

def NuclearMap {𝕜 X Y : Type} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) : Prop :=
  ∃ (I : Type) (_ : Countable I) (φ : I → X →L[𝕜] 𝕜) (v : I → Y),
    Summable (fun i => ‖φ i‖ * ‖v i‖) ∧
    ∀ x, HasSum (fun i => φ i x • v i) (T x)

def ProjectiveLimit {𝕜 : Type} [RCLike 𝕜] {X : ℕ → Type}
    [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace 𝕜 (X n)]
    (T : ∀ n, X (n + 1) →L[𝕜] X n) : Submodule 𝕜 (∀ n, X n) where
  carrier := {x | ∀ n, T n (x (n + 1)) = x n}
  zero_mem' := fun n => (T n).map_zero
  add_mem' := fun hx hy n => by
    change T n (_ + _) = _ + _
    rw [map_add, hx n, hy n]
  smul_mem' := by
    intro a x hx n
    change T n (a • _) = a • _
    rw [map_smul, hx n]

def HasSchauderBasis (𝕜 E : Type) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Prop := by
  classical
  exact ∃ (N : WithTop ℕ) (basis : ℕ → E) (coord : ℕ → E →L[𝕜] 𝕜),
    (∀ i : ℕ, (i : WithTop ℕ) ≥ N → basis i = 0 ∧ coord i = 0) ∧
    (∀ i j : ℕ, (i : WithTop ℕ) < N → (j : WithTop ℕ) < N →
      coord i (basis j) = if i = j then 1 else 0) ∧
    ∀ x, Tendsto (fun m => ∑ i ∈ Finset.range m, coord i x • basis i) atTop (𝓝 x)

theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (X : ℕ → Type)
      [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace 𝕜 (X n)] [∀ n, CompleteSpace (X n)]
      (T : ∀ n, X (n + 1) →L[𝕜] X n),
      (∀ n, NuclearMap (T n)) → HasSchauderBasis 𝕜 (ProjectiveLimit T) := by
  sorry

end OMA.S_mo_453529
