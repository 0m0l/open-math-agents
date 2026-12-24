import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Univariate lifting plus splitting of value relations

Sub-reduction of `Bugeaud32.adamczewski_faverjon.R1.H2.R2.H3.R1.H1.R1.H1`, the full-basis
lifting step (B. Adamczewski and C. Faverjon, arXiv:2012.08283, Theorem 2.1) for a
block-diagonal Mahler system in separated variables at a regular admissible point.
1. `H1` (univariate lifting, P. Philippon, Groupes de Galois et nombres automatiques, 2015,
   applied to the system with the constant function adjoined): for one block regular along the
   forward orbit of a rational point, each rational relation among the basis values lifts to a
   functional relation in `(z, f (z))` whose specialization at the point is the relation.
2. `H2` (splitting of value relations, the multivariate content of AF Theorem 2.1): every
   rational relation among all the basis values lies in the ideal that the relations inside
   the single blocks generate.

`main` proves that the set of liftable relations is an ideal, that `H1` lifts each block
generator after a rename of variables, and so `H2` gives the lift for every relation.
-/

namespace OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1_H1_R1

open Polynomial Filter
open scoped BigOperators Topology

/-- Univariate lifting at a regular rational point (Philippon 2015). -/
def H1 : Prop :=
  ∀ (q : ℕ), 2 ≤ q →
    ∀ (n B' : ℕ) (β : ℚ) (c : Fin n → ℕ → ℕ) (Q : Polynomial ℚ)
      (A : Matrix (Fin n) (Fin n) (Polynomial ℚ)),
      0 < β → β < 1 →
      (∀ t l, c t l ≤ B') →
      (∀ P : Fin n → Polynomial ℚ,
        (∀ z : ℝ, |z| < 1 →
          ∑ t : Fin n, (Polynomial.aeval z (P t)) * (∑' l : ℕ, (c t l : ℝ) * z ^ l) = 0) →
        ∀ t : Fin n, P t = 0) →
      (∀ (t : Fin n) (z : ℝ), |z| < 1 →
        (Polynomial.aeval z Q) * (∑' l : ℕ, (c t l : ℝ) * z ^ l) =
          ∑ u : Fin n, (Polynomial.aeval z (A t u)) * (∑' l : ℕ, (c u l : ℝ) * (z ^ q) ^ l)) →
      (∀ l : ℕ,
        Polynomial.eval (β ^ (q ^ l)) Q ≠ 0 ∧
        Polynomial.eval (β ^ (q ^ l)) A.det ≠ 0) →
      ∀ U : MvPolynomial (Fin n) ℚ,
        MvPolynomial.aeval (fun t : Fin n => ∑' l : ℕ, (c t l : ℝ) * (β : ℝ) ^ l) U = 0 →
        ∃ T : MvPolynomial (Unit ⊕ Fin n) ℚ,
          (∀ x : ℝ, |x| < 1 →
            MvPolynomial.aeval (Sum.elim (fun _ => x)
              (fun t => ∑' l : ℕ, (c t l : ℝ) * x ^ l)) T = 0) ∧
          MvPolynomial.bind₁ (Sum.elim (fun _ => MvPolynomial.C β) MvPolynomial.X) T = U

/-- Splitting of value relations at a regular admissible point into blockwise relations. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (q : ℕ), 2 ≤ q →
    ∀ (n B' : ι → ℕ) (β : ι → ℚ)
      (c : ∀ i : ι, Fin (n i) → ℕ → ℕ)
      (Q : ι → Polynomial ℚ)
      (A : ∀ i : ι, Matrix (Fin (n i)) (Fin (n i)) (Polynomial ℚ)),
      (∀ i, 0 < β i ∧ β i < 1) →
      LinearIndependent ℚ (fun i => Real.log (β i : ℝ)) →
      (∀ (coeff : (ι → ℕ) → ℂ), (∃ e, coeff e ≠ 0) → ∀ L : ℕ,
        Summable (fun e : ι → ℕ => ‖coeff e‖ * (∏ i : ι, (β i : ℝ) ^ e i) ^ L) →
        ∀ᶠ l : ℕ in Filter.atTop,
          (∑' e : ι → ℕ, (∏ i : ι, (β i : ℝ) ^ e i) ^ (q ^ l) • coeff e) ≠ 0) →
      (∀ i t l, c i t l ≤ B' i) →
      (∀ i (P : Fin (n i) → Polynomial ℚ),
        (∀ z : ℝ, |z| < 1 →
          ∑ t : Fin (n i), (Polynomial.aeval z (P t)) * (∑' l : ℕ, (c i t l : ℝ) * z ^ l) = 0) →
        ∀ t : Fin (n i), P t = 0) →
      (∀ i (t : Fin (n i)) (z : ℝ), |z| < 1 →
        (Polynomial.aeval z (Q i)) * (∑' l : ℕ, (c i t l : ℝ) * z ^ l) =
          ∑ u : Fin (n i), (Polynomial.aeval z (A i t u)) * (∑' l : ℕ, (c i u l : ℝ) * (z ^ q) ^ l)) →
      (∀ i (l : ℕ),
        Polynomial.eval ((β i) ^ (q ^ l)) (Q i) ≠ 0 ∧
        Polynomial.eval ((β i) ^ (q ^ l)) (A i).det ≠ 0) →
      ∀ S : MvPolynomial (Σ i : ι, Fin (n i)) ℚ,
        MvPolynomial.aeval
          (fun p : Σ i : ι, Fin (n i) => ∑' l : ℕ, (c p.1 p.2 l : ℝ) * (β p.1 : ℝ) ^ l) S = 0 →
        S ∈ Ideal.span {S' | ∃ (i : ι) (U : MvPolynomial (Fin (n i)) ℚ),
          S' = MvPolynomial.rename (Sigma.mk i) U ∧
          MvPolynomial.aeval (fun t : Fin (n i) => ∑' l : ℕ, (c i t l : ℝ) * (β i : ℝ) ^ l) U = 0}

theorem main : H1 → H2 → OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1.H1 := by
  intro h1 h2 ι _ q hq n B' β c Q A hβ hlog horbit hbd hind hmah hreg S hS
  have hmem := h2 ι q hq n B' β c Q A hβ hlog horbit hbd hind hmah hreg S hS
  clear hS
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, U, rfl, hU⟩ := hx
    obtain ⟨T0, hT0, hσ0⟩ := h1 q hq (n i) (B' i) (β i) (c i) (Q i) (A i) (hβ i).1 (hβ i).2
      (hbd i) (hind i) (hmah i) (hreg i) U hU
    refine ⟨MvPolynomial.rename
      (Sum.elim (fun _ : Unit => (Sum.inl i : ι ⊕ Σ j : ι, Fin (n j))) (fun t => Sum.inr ⟨i, t⟩)) T0,
      fun z hz => ?_, ?_⟩
    · rw [MvPolynomial.aeval_rename]
      have hfun : (Sum.elim z (fun p : Σ i : ι, Fin (n i) =>
            ∑' l : ℕ, (c p.1 p.2 l : ℝ) * (z p.1) ^ l)) ∘
          (Sum.elim (fun _ : Unit => (Sum.inl i : ι ⊕ Σ j : ι, Fin (n j))) (fun t => Sum.inr ⟨i, t⟩)) =
          Sum.elim (fun _ : Unit => z i) (fun t => ∑' l : ℕ, (c i t l : ℝ) * (z i) ^ l) := by
        funext s
        cases s with
        | inl u => rfl
        | inr t => rfl
      rw [hfun]
      exact hT0 (z i) (hz i)
    · rw [← hσ0, MvPolynomial.bind₁_rename, MvPolynomial.rename_bind₁]
      refine congrArg (fun f => MvPolynomial.bind₁ f T0) ?_
      funext s
      cases s with
      | inl u => simp
      | inr t => simp
  | zero => exact ⟨0, fun z _ => by simp, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨T1, h1T, h1σ⟩ := ihx
    obtain ⟨T2, h2T, h2σ⟩ := ihy
    exact ⟨T1 + T2, fun z hz => by rw [map_add, h1T z hz, h2T z hz, add_zero],
      by rw [map_add, h1σ, h2σ]⟩
  | smul a x _ ihx =>
    obtain ⟨T1, h1T, h1σ⟩ := ihx
    refine ⟨MvPolynomial.rename Sum.inr a * T1, fun z hz => by rw [map_mul, h1T z hz, mul_zero], ?_⟩
    rw [map_mul, h1σ, smul_eq_mul, MvPolynomial.bind₁_rename, Sum.elim_comp_inr,
      MvPolynomial.bind₁_X_left]
    rfl

end OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1_H1_R1
