import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The topological complexity of polytopes

Source: https://mathoverflow.net/questions/340124 (question body: counting Hamiltonian cycles on
`n` vertices in comparison with `n!`).
Credit: @yhay81

For `m : ℕ` (representing `n = m + 1` vertices in `Fin (m + 1)`), we define a directed Hamiltonian
cycle on `Fin (m + 1)` to be a permutation `σ : Equiv.Perm (Fin (m + 1))` whose orbit of `0`
visits every vertex (`∀ x : Fin (m + 1), ∃ k : Fin (m + 1), (σ ^ k.val) 0 = x`). We state:
1. The number of directed Hamiltonian cycles on `Fin (m + 1)` is `m.factorial` (`(n - 1)!`).
2. For `m ≥ 2` (i.e., `n ≥ 3`), reversal `σ ↦ σ⁻¹` preserves directed Hamiltonian cycles and has
   no fixed points (`σ⁻¹ ≠ σ`), so undirected Hamiltonian cycles pair up directed cycles in twos.

Not stated here: counting polytopes in `ℝ^3` with fewer than `λ n!` Hamiltonian cycles or
Kolmogorov/network entropy measures.
-/

namespace OMA.S_mo_340124

/-- A directed Hamiltonian cycle on `Fin (m + 1)` is a permutation whose `0`-orbit visits every
vertex. -/
def IsDirHamCycle (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) : Prop :=
  ∀ x : Fin (m + 1), ∃ k : Fin (m + 1), (σ ^ k.val) 0 = x

theorem main :
    ∀ (m : ℕ),
      Nat.card {σ : Equiv.Perm (Fin (m + 1)) // IsDirHamCycle m σ} = m.factorial ∧
      (2 ≤ m → ∀ σ : Equiv.Perm (Fin (m + 1)), IsDirHamCycle m σ →
        IsDirHamCycle m σ⁻¹ ∧ σ⁻¹ ≠ σ) := by
  sorry

end OMA.S_mo_340124
