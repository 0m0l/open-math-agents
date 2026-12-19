import OMAStatements.S_arxiv_2504_19330
import Mathlib

open OMA.S_arxiv_2504_19330 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_19330.main := by
  intro n I w l
  have sos : ∀ p : MvPolynomial (Fin n) ℝ, IsSOS p → ∀ x, 0 ≤ MvPolynomial.eval x p := by
    rintro p ⟨k, s, rfl⟩ x
    rw [map_sum]
    apply Finset.sum_nonneg
    intro j _
    rw [map_pow]
    positivity
  have hsum : ∀ (p : Fin I → MvPolynomial (Fin n) ℝ), (∀ i, IsSOS (p i)) → ∀ x,
      (∀ i, 0 ≤ MvPolynomial.eval x (w i)) → 0 ≤ MvPolynomial.eval x (∑ i, p i * w i) := by
    intro p hp x hx
    rw [map_sum]
    apply Finset.sum_nonneg
    intro i _
    rw [map_mul]
    exact mul_nonneg (sos (p i) (hp i) x) (hx i)
  constructor
  · rintro ⟨p, hp, h⟩ x hx
    have h1 : 0 ≤ MvPolynomial.eval x (l - ∑ i, p i * w i) :=
      h.elim (fun h => h x) (fun h => sos _ h x)
    have h2 := hsum p hp x hx
    rw [map_sub] at h1
    linarith
  · rintro ⟨ε, p, hε, hp, h⟩ x hx
    have h1 : 0 ≤ MvPolynomial.eval x (l - MvPolynomial.C ε - ∑ i, p i * w i) :=
      h.elim (fun h => h x) (fun h => sos _ h x)
    have h2 := hsum p hp x hx
    rw [map_sub, map_sub, MvPolynomial.eval_C] at h1
    linarith
