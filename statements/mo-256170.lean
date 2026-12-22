import Mathlib

namespace OMA.S_mo_256170

/-- Abstract model of a consistent formal system `S` obeying Gödel's second incompleteness
theorem (it cannot prove its own consistency) and closed under entailment:
given any function `f : ℕ → ℕ` computed by a machine `M` with runtime `T`, there exists
a machine `M'` computing `f` with runtime `fun n => n + T n` (i.e. `O(n + Time(M))`)
such that `S` does not prove that `M'` computes `f`. -/
theorem main :
    ∀ (Prov : Prop → Prop) (HasProofOfBot : ℕ → Prop),
      (∀ n, ¬ HasProofOfBot n) →
      (¬ Prov (∀ n, ¬ HasProofOfBot n)) →
      (∀ P Q : Prop, (P → Q) → Prov P → Prov Q) →
      ∀ (f M T : ℕ → ℕ),
        (∀ x, M x = f x) →
        ∃ (M' T' : ℕ → ℕ),
          (∀ x, M' x = f x) ∧
          (∀ x, T' x = x + T x) ∧
          ¬ Prov (∀ x, M' x = f x) := by
  sorry

end OMA.S_mo_256170
