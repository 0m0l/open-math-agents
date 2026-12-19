import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9

/-! Transfer a Morse sample to arrays with prescribed axis anchors whose
joint force kernel is one-dimensional. -/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1

open Arxiv.«2607.27197»

/-- Place a cardinality-dominating sample in an array with rigid Morse anchors. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ i, q i ≠ 0) → ∀ T : Finset (EuclideanSpace ℝ (Fin 3)),
    (∀ x ∈ T, x ∈ nondegenerateEquilibria q a) →
    let m := n / 2
    let E := EuclideanSpace ℝ (Fin 3)
    let anchor (j : Fin m) : E := EuclideanSpace.single 0 ((j.val : ℝ) + 1)
    ∃ (p : Fin (n + m) → ℝ) (b : Fin (n + m) → E) (S : Finset E),
      Function.Injective b ∧ (∀ i, p i ≠ 0) ∧ (∀ j : Fin m, p (Fin.natAdd n j) = 1) ∧
      (∀ j, anchor j ∈ nondegenerateEquilibria p b) ∧
      (∀ v : Fin (n + m) → ℝ, (∀ j, anchor j ∈ equilibria v b) ↔ ∃ c : ℝ, v = c • p) ∧
      (∀ x ∈ S, x ∈ nondegenerateEquilibria p b) ∧ T.card ≤ S.card

/-- Bound arbitrary finite Morse samples in arrays with these rigid anchors. -/
def H2 : Prop :=
  ∃ C d : ℕ, ∀ n : ℕ, 0 < n →
    let m := n / 2
    let E := EuclideanSpace ℝ (Fin 3)
    let anchor (j : Fin m) : E := EuclideanSpace.single 0 ((j.val : ℝ) + 1)
    ∀ (p : Fin (n + m) → ℝ) (b : Fin (n + m) → E),
      Function.Injective b → (∀ i, p i ≠ 0) → (∀ j : Fin m, p (Fin.natAdd n j) = 1) →
      (∀ j, anchor j ∈ nondegenerateEquilibria p b) →
      (∀ v : Fin (n + m) → ℝ, (∀ j, anchor j ∈ equilibria v b) ↔ ∃ c : ℝ, v = c • p) →
      ∀ S : Finset E, (∀ x ∈ S, x ∈ nondegenerateEquilibria p b) →
        S.card ≤ C * (n + m) ^ d

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9.H1 := by
  rintro hTransfer ⟨C, d, hBound⟩
  refine ⟨C * 2 ^ d, d, ?_⟩
  intro n hn q a ha hq T hT _
  obtain ⟨p, b, S, hb, hp, hunit, hAnchors, hkernel, hS, hTS⟩ :=
    hTransfer n hn q a ha hq T hT
  have hsize : n + n / 2 ≤ 2 * n := by omega
  calc
    T.card ≤ S.card := hTS
    _ ≤ C * (n + n / 2) ^ d := hBound n hn p b hb hp hunit hAnchors hkernel S hS
    _ ≤ C * (2 * n) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize d)
    _ = (C * 2 ^ d) * n ^ d := by rw [mul_pow, mul_assoc]

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R1
