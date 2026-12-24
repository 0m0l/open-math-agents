import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9

/-! Count signed charges arranged as binomial translates of a single layer. -/
namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R2
open Arxiv.«2607.27197»

def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    let s := max n 6
    let E := EuclideanSpace ℝ (Fin 3)
    let stack (p : Fin ((n+1)*s) → ℝ) (a : Fin ((n+1)*s) → E) :=
      ∃ (d : ℝ) (q : Fin s → ℝ) (b : Fin s → E), 0 < d ∧ (∑ i, q i) ≠ 0 ∧
        ∀ (j : Fin (n+1)) (i : Fin s),
          p (finProdFinEquiv (j,i)) = (-1 : ℝ)^j.val * (n.choose j.val : ℝ) * q i ∧
          a (finProdFinEquiv (j,i)) = b i + EuclideanSpace.single 0 ((j.val : ℝ) * d)
    ∀ (v : Fin n → ℝ) (b : Fin n → E), Function.Injective b → (∀ i, v i ≠ 0) →
      ∀ T : Finset E, (∀ x ∈ T, x ∈ nondegenerateEquilibria v b) →
      ∃ (p : Fin ((n+1)*s) → ℝ) (a : Fin ((n+1)*s) → E) (S : Finset E),
        Function.Injective a ∧ (∀ i, p i ≠ 0) ∧ stack p a ∧
        (∀ x ∈ equilibria p a, HasNondegenerateHessianAt (potential p a) x) ∧
        (∀ x ∈ S, x ∈ nondegenerateEquilibria p a) ∧ (n+1)*T.card ≤ S.card

def H2 : Prop :=
  ∃ C d : ℕ, ∀ n : ℕ, 0 < n →
    let s := max n 6
    let E := EuclideanSpace ℝ (Fin 3)
    let stack (p : Fin ((n+1)*s) → ℝ) (a : Fin ((n+1)*s) → E) :=
      ∃ (d : ℝ) (q : Fin s → ℝ) (b : Fin s → E), 0 < d ∧ (∑ i, q i) ≠ 0 ∧
        ∀ (j : Fin (n+1)) (i : Fin s),
          p (finProdFinEquiv (j,i)) = (-1 : ℝ)^j.val * (n.choose j.val : ℝ) * q i ∧
          a (finProdFinEquiv (j,i)) = b i + EuclideanSpace.single 0 ((j.val : ℝ) * d)
    ∀ (p : Fin ((n+1)*s) → ℝ) (a : Fin ((n+1)*s) → E),
      Function.Injective a → (∀ i, p i ≠ 0) → stack p a →
      (∀ x ∈ equilibria p a, HasNondegenerateHessianAt (potential p a) x) →
      ∀ S : Finset E, (∀ x ∈ S, x ∈ nondegenerateEquilibria p a) → S.card ≤ C * s^d

theorem main : H1 → H2 → OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9.H1 := by
  rintro transfer ⟨C,d,bound⟩
  refine ⟨C * 6^d, d, ?_⟩
  intro n hn v b hb hv T hT _
  obtain ⟨p,a,S,ha,hp,hs,hm,hS,hcard⟩ := transfer n hn v b hb hv T hT
  have h1 : T.card ≤ (n+1)*T.card := by
    simpa only [one_mul] using Nat.mul_le_mul_right T.card (show 1 ≤ n+1 by omega)
  have h2 : max n 6 ≤ 6*n := by omega
  calc
    T.card ≤ S.card := h1.trans hcard
    _ ≤ C*(max n 6)^d := bound n hn p a ha hp hs hm S hS
    _ ≤ C*(6*n)^d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left h2 d)
    _ = (C*6^d)*n^d := by rw [mul_pow, Nat.mul_assoc]

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R2
