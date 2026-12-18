import FormalConjectures.ErdosProblems.«1201»

/-!
# Erdős Problem 1201: an integer core for the lower density `≥ 1 - η`

The target is an `EReal` `liminf` of real densities with a real tolerance `η`. `H2` is the
integer core with `η = 1/m`: for every `ε > 0` and `m ≥ 1` there are `k, X` such that
`(m - 1) x ≤ m · #{n < x : n ∈ S(ε, k)}` for all `x ≥ X`. `H1` is the bridge: choose `m` with
`1/m < η`; dividing gives `1 - η ≤ count/x` eventually, which bounds the `liminf` below.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1201_erdos_1201_R2

open Filter Nat

open scoped Classical in
/-- Bridge: integer density bounds with tolerance `1/m` give the real lower-density statement. -/
def H1 : Prop :=
  (∀ ε > (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ∃ k X : ℕ, ∀ x ≥ X,
      (m - 1) * x ≤ m * count (· ∈ Erdos1201.Erdos1201Set ε k) x) →
    ∀ ε > 0, ∀ η > 0, ∃ k : ℕ,
      atTop.liminf (fun x : ℕ ↦
        (((count (· ∈ Erdos1201.Erdos1201Set ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal)

open scoped Classical in
/-- Integer core: lower density at least `1 - 1/m`, in cleared-denominator form. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ∃ k X : ℕ, ∀ x ≥ X,
    (m - 1) * x ≤ m * count (· ∈ Erdos1201.Erdos1201Set ε k) x

theorem main : H1 → H2 → type_of% @Erdos1201.erdos_1201 := fun h1 h2 => h1 h2

end OMA.R_Erdos1201_erdos_1201_R2
