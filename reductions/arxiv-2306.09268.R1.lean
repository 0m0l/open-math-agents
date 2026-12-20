-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2306_09268

namespace OMA.R_arxiv_2306_09268_R1

open MeasureTheory
open scoped BigOperators

/-- Resolved infinite families of Faifman-Vernicos-Walsh (arXiv:2306.09268):
(1) both the nonsymmetric simplex bound and the centrally symmetric Hanner bound
in dimension 1 for all compact convex bodies K with 0 in interior K and all r > 0;
(2) exact Funk volume equality for all centrally symmetric parallelotopes
L '' [-1, 1]^n in all dimensions n >= 1 and all r > 0. -/
def H1 : Prop :=
  (∀ (K : Set (Fin 1 → ℝ)), Convex ℝ K → IsCompact K → (0 : Fin 1 → ℝ) ∈ interior K →
    ∀ r : ℝ, 0 < r →
      (∫ x in (fun y : Fin 1 → ℝ =>
          (fun _ : Fin 1 => 1 / (((1 : ℕ) : ℝ) + 1)) +
            (1 - Real.exp (-r)) • (y - fun _ : Fin 1 => 1 / (((1 : ℕ) : ℝ) + 1))) ''
          {x : Fin 1 → ℝ | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1},
        (volume {y : Fin 1 → ℝ | ∀ z ∈ {x : Fin 1 → ℝ | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1},
          (∑ i, y i * (z - x) i) ≤ 1}).toReal) ≤
      (∫ x in (fun y : Fin 1 → ℝ => (0 : Fin 1 → ℝ) + (1 - Real.exp (-r)) • (y - 0)) '' K,
        (volume {y : Fin 1 → ℝ | ∀ z ∈ K, (∑ i, y i * (z - x) i) ≤ 1}).toReal) ∧
      ((∀ x : Fin 1 → ℝ, x ∈ K ↔ -x ∈ K) →
        (2 : ℝ) ^ 1 / ((1 : ℕ).factorial : ℝ) * (Real.log (2 * Real.exp r - 1)) ^ 1 ≤
        (∫ x in (fun y : Fin 1 → ℝ => (0 : Fin 1 → ℝ) + (1 - Real.exp (-r)) • (y - 0)) '' K,
          (volume {y : Fin 1 → ℝ | ∀ z ∈ K, (∑ i, y i * (z - x) i) ≤ 1}).toReal))) ∧
  (∀ n : ℕ, 0 < n → ∀ (L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)), ∀ r : ℝ, 0 < r →
    (2 : ℝ) ^ n / (n.factorial : ℝ) * (Real.log (2 * Real.exp r - 1)) ^ n =
      ∫ x in (fun y : Fin n → ℝ => (0 : Fin n → ℝ) + (1 - Real.exp (-r)) • (y - 0)) ''
          (L '' Set.pi Set.univ (fun _ : Fin n => Set.Icc (-1 : ℝ) 1)),
        (volume {y : Fin n → ℝ | ∀ z ∈ L '' Set.pi Set.univ (fun _ : Fin n => Set.Icc (-1 : ℝ) 1),
          (∑ i, y i * (z - x) i) ≤ 1}).toReal)

/-- Remaining open core of Faifman-Vernicos-Walsh (arXiv:2306.09268) in dimensions
n >= 2: the nonsymmetric simplex bound for all compact convex K with 0 in interior K,
and the centrally symmetric Hanner bound for centrally symmetric K that are not
linear images of the unit hypercube [-1, 1]^n. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (K : Set (Fin n → ℝ)), Convex ℝ K → IsCompact K →
    (0 : Fin n → ℝ) ∈ interior K → ∀ r : ℝ, 0 < r →
      (∫ x in (fun y : Fin n → ℝ =>
          (fun _ : Fin n => 1 / ((n : ℝ) + 1)) +
            (1 - Real.exp (-r)) • (y - fun _ : Fin n => 1 / ((n : ℝ) + 1))) ''
          {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1},
        (volume {y : Fin n → ℝ | ∀ z ∈ {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1},
          (∑ i, y i * (z - x) i) ≤ 1}).toReal) ≤
      (∫ x in (fun y : Fin n → ℝ => (0 : Fin n → ℝ) + (1 - Real.exp (-r)) • (y - 0)) '' K,
        (volume {y : Fin n → ℝ | ∀ z ∈ K, (∑ i, y i * (z - x) i) ≤ 1}).toReal) ∧
      ((∀ x : Fin n → ℝ, x ∈ K ↔ -x ∈ K) →
        (∀ L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ),
          K ≠ L '' Set.pi Set.univ (fun _ : Fin n => Set.Icc (-1 : ℝ) 1)) →
        (2 : ℝ) ^ n / (n.factorial : ℝ) * (Real.log (2 * Real.exp r - 1)) ^ n ≤
        (∫ x in (fun y : Fin n → ℝ => (0 : Fin n → ℝ) + (1 - Real.exp (-r)) • (y - 0)) '' K,
          (volume {y : Fin n → ℝ | ∀ z ∈ K, (∑ i, y i * (z - x) i) ≤ 1}).toReal))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2306_09268.main := by
  intro h1 h2 n hn K hconv hcomp hint r hr
  match n with
  | 0 => exact absurd hn (Nat.lt_irrefl 0)
  | 1 => exact h1.1 K hconv hcomp hint r hr
  | m + 2 =>
    have hcore := h2 (m + 2) (Nat.le_add_left 2 m) K hconv hcomp hint r hr
    refine ⟨hcore.1, fun hsym => ?_⟩
    by_cases hpar : ∃ L : (Fin (m + 2) → ℝ) ≃ₗ[ℝ] (Fin (m + 2) → ℝ),
        K = L '' Set.pi Set.univ (fun _ : Fin (m + 2) => Set.Icc (-1 : ℝ) 1)
    · rcases hpar with ⟨L, rfl⟩
      exact le_of_eq (h1.2 (m + 2) hn L r hr)
    · refine hcore.2 hsym ?_
      intro L hL
      exact hpar ⟨L, hL⟩

end OMA.R_arxiv_2306_09268_R1
