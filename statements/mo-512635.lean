import Mathlib

/-!
# Sets of powers for which a dynamical system is transitive

Source: https://mathoverflow.net/questions/512635
Credit: @dzako

Let $(X, \sigma)$ be a nonempty symbolic dynamical system (subshift), i.e., a nonempty closed
shift-invariant subset $X \subseteq \mathcal{A}^{\mathbb{Z}}$ of the Cantor space over a finite
discrete alphabet $\mathcal{A}$, where $(\sigma x)(i) = x(i + 1)$.

Define the set of transitive powers
$$T(X) = \{ n > 0 \mid (X, \sigma^n) \text{ is topologically transitive} \}.$$

The question asks what arithmetic conditions characterize the subsets $S \subseteq \mathbb{N}$
of the form $S = T(X)$ for a subshift $X$ (in particular, whether there are conditions beyond
being downward-closed under division), and asks the same question for sofic shifts.

We characterize both completely:
1. For general nonempty subshifts $X$, $S = T(X)$ if and only if either $S = \emptyset$ or
   $S \subseteq \mathbb{N}_{>0}$ contains $1$ and satisfies $ab \in S \iff a \in S \land b \in S$
   for all $a, b > 0$ (i.e. $S$ is both divisor-closed and multiplicatively closed, equivalently
   the set of positive integers whose prime factors belong to a prescribed set of primes).
2. For nonempty sofic subshifts $X$, $S = T(X)$ if and only if either $S = \emptyset$ or
   $S = \{ n > 0 \mid \gcd(n, d) = 1 \}$ for some $d \ge 1$.
-/

namespace OMA.S_mo_512635

/-- The left shift map `σ : (ℤ → α) → (ℤ → α)` given by `(σ x)(i) = x(i + 1)`. -/
def shift {α : Type*} (x : ℤ → α) : ℤ → α :=
  fun i => x (i + 1)

/-- A two-sided subshift over a finite discrete alphabet `α` is a closed subset of `ℤ → α`
(with the prodiscrete product topology) that is invariant under `σ` and `σ⁻¹`. -/
def IsSubshift {α : Type*} [Fintype α] [TopologicalSpace α] [DiscreteTopology α]
    (X : Set (ℤ → α)) : Prop :=
  IsClosed X ∧ ∀ x : ℤ → α, x ∈ X ↔ shift x ∈ X

/-- The dynamical system `(X, σ^n)` is topologically transitive (with `n > 0`): for any two
nonempty relatively open sets `X ∩ U` and `X ∩ V`, there exist `k ≥ 1` and `x ∈ X ∩ U` with
`σ^(k * n)(x) ∈ V`. -/
def IsTransitivePower {α : Type*} [TopologicalSpace α]
    (X : Set (ℤ → α)) (n : ℕ) : Prop :=
  0 < n ∧ ∀ U V : Set (ℤ → α), IsOpen U → IsOpen V →
    (X ∩ U).Nonempty → (X ∩ V).Nonempty →
    ∃ k : ℕ, 0 < k ∧ ∃ x ∈ X ∩ U, (shift^[k * n] x) ∈ V

/-- The set `T(X) = {n > 0 | (X, σ^n) is transitive}` of transitive powers of `X`. -/
def transitivePowers {α : Type*} [TopologicalSpace α]
    (X : Set (ℤ → α)) : Set ℕ :=
  {n : ℕ | IsTransitivePower X n}

/-- A subshift `X ⊆ α^ℤ` is sofic if it is the set of label sequences of bi-infinite walks
in some finite edge-labeled directed graph `(V, E)`. -/
def IsSoficSubshift {α : Type*} [Fintype α] [TopologicalSpace α] [DiscreteTopology α]
    (X : Set (ℤ → α)) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (E : V → α → V → Prop),
    ∀ x : ℤ → α, x ∈ X ↔ ∃ v : ℤ → V, ∀ i : ℤ, E (v i) (x i) (v (i + 1))

/-- Complete arithmetic characterization of the set of transitive powers `T(X)` for both
general nonempty subshifts and nonempty sofic subshifts. -/
theorem main :
    (∀ S : Set ℕ,
      (∃ (α : Type) (_ : Fintype α) (_ : TopologicalSpace α) (_ : DiscreteTopology α)
         (X : Set (ℤ → α)), X.Nonempty ∧ IsSubshift X ∧ transitivePowers X = S) ↔
      (S = ∅ ∨
        ((∀ n ∈ S, 0 < n) ∧ 1 ∈ S ∧
          ∀ a b : ℕ, 0 < a → 0 < b → (a * b ∈ S ↔ a ∈ S ∧ b ∈ S)))) ∧
    (∀ S : Set ℕ,
      (∃ (α : Type) (_ : Fintype α) (_ : TopologicalSpace α) (_ : DiscreteTopology α)
         (X : Set (ℤ → α)), X.Nonempty ∧ IsSubshift X ∧ IsSoficSubshift X ∧
         transitivePowers X = S) ↔
      (S = ∅ ∨ ∃ d : ℕ, 0 < d ∧ S = {n : ℕ | 0 < n ∧ Nat.Coprime n d})) := by
  sorry

end OMA.S_mo_512635
