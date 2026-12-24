import Mathlib

/-!
# A quasi-Stein space which is neither Stein nor affinoid
Source: https://mathoverflow.net/questions/476964
Credit: @asieke

Take the relative rigid affine line over the closed unit disc over ℚ_p.
Use the standard admissible presentation by closed polydiscs D_n of
polyradius (p^n, 1). In coordinates (p^n X, Y), the Banach space underlying
the Tate algebra is c₀ on pairs of exponents with its Gauss norm. We use
only the additive space of coefficients. Restriction D_{n+k} → D_n on
functions multiplies coefficient (i,j) by p^(k*i).

The point conditions express exhaustion, cofinality on bounded domains
and failure of quasi-compactness. Dense restriction is Kiehl's quasi-Stein
condition. For the Stein obstruction we allow *any* intervening affinoids.
A relatively compact inclusion induces a compact restriction on functions
(Emerton, Locally analytic vectors, Prop. 2.1.16). By cofinality, a Stein
exhaustion would put such a step between D_0 and some D_k. We rule out
even a factorization of the restriction through any compact linear map.
-/

namespace OMA.S_mo_476964
open Filter Topology Metric
open scoped ZeroAtInfty
universe u

def space (L : Type u) [NormedField L] : Set (L × L) := {z | ‖z.2‖ ≤ 1}

def stage (p n : ℕ) (L : Type u) [NormedField L] : Set (L × L) :=
  {z | ‖z.1‖ ≤ (p : ℝ)^n ∧ ‖z.2‖ ≤ 1}

abbrev Tate (p : ℕ) [Fact p.Prime] := C₀(ℕ × ℕ, ℚ_[p])

def CompactStep {p : ℕ} [Fact p.Prime] (r : Tate p →L[ℚ_[p]] Tate p) : Prop :=
  ∃ (V W : Type u) (_ : NormedAddCommGroup V) (_ : NormedAddCommGroup W)
    (_ : NormedSpace ℚ_[p] V) (_ : NormedSpace ℚ_[p] W)
    (a : Tate p →L[ℚ_[p]] V) (b : V →L[ℚ_[p]] W) (c : W →L[ℚ_[p]] Tate p),
    IsCompactOperator b ∧ ∀ x, r x = c (b (a x))

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      (∀ (L : Type u) [NormedField L],
        Monotone (fun n => stage p n L) ∧
        (⋃ n, stage p n L) = space L ∧
        ∀ U ⊆ space L, (∃ C : ℝ, ∀ z ∈ U, ‖z.1‖ ≤ C) → ∃ n, U ⊆ stage p n L) ∧
      (∀ s : Finset ℕ, ¬ space ℚ_[p] ⊆ ⋃ n ∈ s, stage p n ℚ_[p]) ∧
      ∃ r : ℕ → Tate p →L[ℚ_[p]] Tate p,
        (∀ k x i j, r k x (i,j) = (p : ℚ_[p]) ^ (k*i) * x (i,j)) ∧
        (∀ k l x, r k (r l x) = r (k+l) x) ∧
        (∀ k, DenseRange (r k)) ∧
        (∀ k, ¬ CompactStep.{u} (r k)) := by
  sorry

end OMA.S_mo_476964
