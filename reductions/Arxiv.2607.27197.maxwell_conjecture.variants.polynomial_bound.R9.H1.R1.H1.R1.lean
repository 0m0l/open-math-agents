import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1

/-! Split the prescribed-anchor transfer into generic force-direction
measurements on the old array and physical planting on a measured array. -/
namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_R1

open Arxiv.«2607.27197»

def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  ∀ n : ℕ, 0 < n →
    let grid (j : Fin (n / 2)) : E := EuclideanSpace.single 0 ((j.val : ℝ) + 1)
    let field (v : Fin n → ℝ) (c : Fin n → E) (x : E) : E :=
      ∑ i, v i • ((‖x - c i‖ ^ 3)⁻¹ • (x - c i))
    let measured (v : Fin n → ℝ) (c : Fin n → E) (U : Finset E) :=
      (∀ j i, grid j ≠ c i) ∧ (∀ x ∈ U, ∀ j, x ≠ grid j) ∧
      (∀ j, field v c (grid j) ≠ 0) ∧
      ∀ w, (∀ j, ∃ t : ℝ, field w c (grid j) = t • field v c (grid j)) → ∃ t : ℝ, w = t • v
    ∀ (q : Fin n → ℝ) (a : Fin n → E),
    Function.Injective a → (∀ i, q i ≠ 0) → ∀ T : Finset E,
    (∀ x ∈ T, x ∈ nondegenerateEquilibria q a) →
    ∃ (v : Fin n → ℝ) (c : Fin n → E) (U : Finset E), Function.Injective c ∧
      (∀ i, v i ≠ 0) ∧ (∀ x ∈ U, x ∈ nondegenerateEquilibria v c) ∧
      T.card ≤ U.card ∧ measured v c U

def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  ∀ n : ℕ, 0 < n →
    let grid (j : Fin (n / 2)) : E := EuclideanSpace.single 0 ((j.val : ℝ) + 1)
    let field (v : Fin n → ℝ) (c : Fin n → E) (x : E) : E :=
      ∑ i, v i • ((‖x - c i‖ ^ 3)⁻¹ • (x - c i))
    let measured (v : Fin n → ℝ) (c : Fin n → E) (U : Finset E) :=
      (∀ j i, grid j ≠ c i) ∧ (∀ x ∈ U, ∀ j, x ≠ grid j) ∧
      (∀ j, field v c (grid j) ≠ 0) ∧
      ∀ w, (∀ j, ∃ t : ℝ, field w c (grid j) = t • field v c (grid j)) → ∃ t : ℝ, w = t • v
    ∀ (q : Fin n → ℝ) (a : Fin n → E),
    Function.Injective a → (∀ i, q i ≠ 0) → ∀ T : Finset E,
    (∀ x ∈ T, x ∈ nondegenerateEquilibria q a) → measured q a T →
    let m := n / 2
    ∃ (p : Fin (n + m) → ℝ) (b : Fin (n + m) → E) (S : Finset E),
      Function.Injective b ∧ (∀ i, p i ≠ 0) ∧ (∀ j : Fin m, p (Fin.natAdd n j) = 1) ∧
      (∀ j, grid j ∈ nondegenerateEquilibria p b) ∧
      (∀ v : Fin (n + m) → ℝ, (∀ j, grid j ∈ equilibria v b) ↔ ∃ t : ℝ, v = t • p) ∧
      (∀ x ∈ S, x ∈ nondegenerateEquilibria p b) ∧ T.card + m ≤ S.card

theorem main : H1 → H2 → OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1.H1 := by
  intro generic plant n hn q a ha hq T hT
  obtain ⟨v, c, U, hc, hv, hU, hTU, hmeas⟩ := generic n hn q a ha hq T hT
  obtain ⟨p, b, S, hb, hp, hunit, hanchor, hker, hS, hsize⟩ := plant n hn v c hc hv U hU hmeas
  exact ⟨p, b, S, hb, hp, hunit, hanchor, hker, hS, by omega⟩

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1_H1_R1
