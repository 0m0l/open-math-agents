import OMAStatements.S_mo_164575

/-!
# Conjunction split of `mo-164575`

The target `main` is a conjunction of 2 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_mo_164575_R1

open Matrix
open OMA.S_mo_164575

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) (L : ℝ),
      (∀ z ∈ (A + diagonal (fun i => (d i : ℂ))).charpoly.roots, z.re ≤ L) →
      A.trace.re + ∑ i, d i ≤ n * L)

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ s M : ℝ, ∃ (d : Fin 2 → ℝ) (r : ℝ),
      (∑ i, d i) = s ∧ M < r ∧
      IsGreatest {t : ℝ | (base + diagonal d).charpoly.IsRoot t} r)

theorem main : H1 → H2 → type_of% @OMA.S_mo_164575.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_164575_R1
