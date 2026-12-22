import FormalConjectures.ErdosProblems.«51»

/-!
# Erdős Problem 51: an integer core for `n_a / a → ∞`

The target asks for an infinite set `A` of totient values whose least preimages `n_a` satisfy
`n_a / a → ∞` over the reals. `H2` is the integer core, with the same `A` and `n`: for every `K`, eventually
(in `a ∈ A`) `K a ≤ n_a`. `H1` is the bridge: given a real bound `b`, take `K = ⌈b⌉`, and use that an
infinite `A` has elements beyond every bound, so eventually `b ≤ K ≤ n_a / a`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos51_erdos_51_R2

open Filter Asymptotics

open scoped Nat

/-- Bridge: the integer bounds `K a ≤ n_a` (eventually in `A`, for every `K`) give `n_a / a → ∞`. -/
def H1 : Prop :=
  (∃ A : Set ℕ, ∃ n : A → ℕ,
      A.Infinite ∧
      (∀ a : A, IsLeast (φ ⁻¹' {(a : ℕ)}) (n a)) ∧
      ∀ K : ℕ, ∃ N : ℕ, ∀ a : A, N ≤ (a : ℕ) → K * (a : ℕ) ≤ n a) →
    ∃ A : Set ℕ, ∃ n : A → ℕ,
      A.Infinite ∧
      (∀ a : A, IsLeast (φ ⁻¹' {(a : ℕ)}) (n a)) ∧
      Tendsto (fun a : A => (n a : ℝ) / (a : ℝ)) atTop atTop

/-- Integer core: an infinite `A` with least preimages `n_a` and, for every `K`, eventually `K a ≤ n_a`. -/
def H2 : Prop :=
  ∃ A : Set ℕ, ∃ n : A → ℕ,
      A.Infinite ∧
      (∀ a : A, IsLeast (φ ⁻¹' {(a : ℕ)}) (n a)) ∧
      ∀ K : ℕ, ∃ N : ℕ, ∀ a : A, N ≤ (a : ℕ) → K * (a : ℕ) ≤ n a

theorem main : H1 → H2 → type_of% @Erdos51.erdos_51 := fun h1 h2 => h1 h2

end OMA.R_Erdos51_erdos_51_R2
