import OMAStatements.S_wp_hilbert_s_fifteenth_problem

namespace OMA.R_wp_hilbert_s_fifteenth_problem_R1

open MvPolynomial OMA.S_wp_hilbert_s_fifteenth_problem

/-- Trivial and projective-space Grassmannians (`k ≤ 1` or `n ≤ k + 1`): Hilbert's fifteenth
problem for points, projective spaces `ℙ^{n-1}`, and dual hyperplanes. -/
def H1 : Prop :=
  ∀ (n k m : ℕ), k ≤ n → (k ≤ 1 ∨ n ≤ k + 1) →
    ∀ lam : Fin m → Fin k → ℕ, (∀ j, InBox n k (lam j)) →
    ∑ j, ∑ i, lam j i = k * (n - k) →
    ∃ P : MvPolynomial (Fin m × Fin n × Fin n) ℂ, P ≠ 0 ∧
      ∀ g : Fin m → Matrix (Fin n) (Fin n) ℂ, (∀ j, (g j).det ≠ 0) →
        eval (fun t : Fin m × Fin n × Fin n => g t.1 t.2.1 t.2.2) P ≠ 0 →
        let S := {V : Submodule ℂ (Fin n → ℂ) |
          Module.finrank ℂ V = k ∧ ∀ j, SchubertCond k (lam j) (g j) V}
        S.Finite ∧ (S.ncard : ℤ) = schubertNumber n k m lam

/-- Non-projective Grassmannians (`2 ≤ k` and `k + 2 ≤ n`): generic Schubert intersection
transversality and enumerative count on `Gr(k, n)` starting at `Gr(2, 4)`. -/
def H2 : Prop :=
  ∀ (n k m : ℕ), 2 ≤ k → k + 2 ≤ n →
    ∀ lam : Fin m → Fin k → ℕ, (∀ j, InBox n k (lam j)) →
    ∑ j, ∑ i, lam j i = k * (n - k) →
    ∃ P : MvPolynomial (Fin m × Fin n × Fin n) ℂ, P ≠ 0 ∧
      ∀ g : Fin m → Matrix (Fin n) (Fin n) ℂ, (∀ j, (g j).det ≠ 0) →
        eval (fun t : Fin m × Fin n × Fin n => g t.1 t.2.1 t.2.2) P ≠ 0 →
        let S := {V : Submodule ℂ (Fin n → ℂ) |
          Module.finrank ℂ V = k ∧ ∀ j, SchubertCond k (lam j) (g j) V}
        S.Finite ∧ (S.ncard : ℤ) = schubertNumber n k m lam

theorem main : H1 → H2 → type_of% @OMA.S_wp_hilbert_s_fifteenth_problem.main := by
  intro hProj hGrass n k m hkn lam hbox hsum
  by_cases htriv : k ≤ 1 ∨ n ≤ k + 1
  · exact hProj n k m hkn htriv lam hbox hsum
  · exact hGrass n k m (by omega) (by omega) lam hbox hsum

end OMA.R_wp_hilbert_s_fifteenth_problem_R1
