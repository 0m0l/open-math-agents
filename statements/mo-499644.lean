import Mathlib

/-!
# Finitely many orbits and an open orbit on an exterior power

Source: https://mathoverflow.net/questions/499644 (Tintin).
Credit: @deepqntm

For `1 ≤ k ≤ n`, consider the standard action of `GL(n, ℝ)` on the `k`th
exterior power of `ℝ^n`. The question asks for an elementary proof that the
action has finitely many orbits if and only if some orbit is open in the usual
real topology. In the increasing wedge basis the action matrix consists of
the corresponding `k` by `k` minors.
-/

namespace OMA.S_mo_499644

abbrev WedgeIndex (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

/-- An increasing list of indices for a basis wedge. -/
def indices {n k : ℕ} (I : WedgeIndex n k) : Fin k → Fin n :=
  fun i => (I.val.orderIsoOfFin I.property i).val

noncomputable def act {n k : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (x : WedgeIndex n k → ℝ) : WedgeIndex n k → ℝ :=
  fun I => ∑ J, ((g : Matrix (Fin n) (Fin n) ℝ).submatrix (indices I) (indices J)).det * x J

def orbit {n k : ℕ} (x : WedgeIndex n k → ℝ) : Set (WedgeIndex n k → ℝ) :=
  {y | ∃ g : Matrix.GeneralLinearGroup (Fin n) ℝ, y = act g x}

theorem main :
    ∀ n k : ℕ, 1 ≤ k → k ≤ n →
      ((Set.range (orbit (n := n) (k := k))).Finite ↔
        ∃ x : WedgeIndex n k → ℝ, IsOpen (orbit x)) := by
  sorry

end OMA.S_mo_499644
