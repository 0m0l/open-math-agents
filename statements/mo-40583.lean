import Mathlib

/-!
# A partition problem

Source: https://mathoverflow.net/questions/40583
Credit: @zarnab222-dev

The source generalises the symmetry omega_{d,n}(N) = omega_{n,d}(N) of a classical partition
count: for variables alpha_{i,j} indexed by 0 <= i + j <= d it lets omega_{d,n}(N_1, N_2) be the
number of non-negative integer solutions of sum i alpha_{i,j} = N_1, sum j alpha_{i,j} = N_2,
sum alpha_{i,j} = n, and asserts: In generally omega_{d,n}(N_1,N_1) is not equal to
omega_{n,d}(N_1,N_2) (the first pair of arguments is a typo for (N_1, N_2)). Stated here: the
two-dimensional symmetry fails, i.e. it is not true that omega_{d,n}(N_1,N_2) = omega_{n,d}(N_1,N_2)
for all natural numbers d, n, N_1, N_2. The index set is the set of pairs (i, j) of naturals
with i + j <= d (as a subtype of Fin (d+1) x Fin (d+1)), and the count is Set.ncard.
-/

namespace OMA.S_mo_40583

/-- The index set of pairs (i, j) with i + j <= d. -/
abbrev Cell (d : ℕ) : Type := {p : Fin (d + 1) × Fin (d + 1) // p.1.val + p.2.val ≤ d}

/-- Non-negative integer solutions alpha of the three equations of the source. -/
def Sol (d n N₁ N₂ : ℕ) : Set (Cell d → ℕ) :=
  {α | ∑ c, c.val.1.val * α c = N₁ ∧ ∑ c, c.val.2.val * α c = N₂ ∧ ∑ c, α c = n}

/-- omega_{d,n}(N_1, N_2), the number of solutions. -/
noncomputable def omega (d n N₁ N₂ : ℕ) : ℕ := (Sol d n N₁ N₂).ncard

theorem main : ¬ ∀ d n N₁ N₂ : ℕ, omega d n N₁ N₂ = omega n d N₁ N₂ := by
  sorry

end OMA.S_mo_40583
