import Mathlib

/-!
# Polylogarithmic communication for two-server private information retrieval

Source: https://vaclavrozhon.github.io/TCS500/catalog.csv (TCS-7527)
Reference: https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupB/Combinatorics.lean#L52
Credit: @drdedge
-/

namespace OMA.S_tcs500_7527_polylogarithmic_communication_for_two_se

/-- With uniform randomness, the probability of a query string is the number
of seeds producing it divided by the same positive seed count for every index. -/
def PrivateQuery {n seeds : ℕ} (query : Fin n → Fin seeds → List Bool) : Prop :=
  ∀ (i j : Fin n) (message : List Bool),
    (Finset.univ.filter (fun r : Fin seeds => query i r = message)).card =
    (Finset.univ.filter (fun r : Fin seeds => query j r = message)).card

/-- Both queries use the same random seed. A server sees only its own query
and the database. The communication bound holds for every execution. -/
theorem main :
    ∃ (C : ℝ) (k : ℕ), C > 0 ∧ k ≥ 1 ∧
      ∀ n : ℕ, n ≥ 2 →
        ∃ seeds : ℕ, seeds ≥ 1 ∧
          ∃ (query₁ query₂ : Fin n → Fin seeds → List Bool)
            (reply₁ reply₂ : (Fin n → Bool) → List Bool → List Bool)
            (recover : Fin n → Fin seeds → List Bool → List Bool → Bool),
            PrivateQuery query₁ ∧ PrivateQuery query₂ ∧
            ∀ (db : Fin n → Bool) (i : Fin n) (r : Fin seeds),
              let q₁ := query₁ i r
              let q₂ := query₂ i r
              let a₁ := reply₁ db q₁
              let a₂ := reply₂ db q₂
              let bits := q₁.length + q₂.length + a₁.length + a₂.length
              recover i r a₁ a₂ = db i ∧
                (bits : ℝ) ≤ C * (Real.log (n : ℝ) / Real.log 2) ^ k := by
  sorry

end OMA.S_tcs500_7527_polylogarithmic_communication_for_two_se
