import OMAReductions.R_wp_stable_field_conjecture_R1

/-!
Sub-reduction of the characteristic-zero Stable Field Conjecture
(OMA.R_wp_stable_field_conjecture_R1.H1: every characteristic-zero stable field is
algebraically closed) isolating the three classical characteristic-zero obstructions
into H1 (proved unconditionally with zero sorries in the companion leaf proof) and
enriching the residual open regime H2 with all three structural consequences:

1. Finite algebraic closure degree (Artin-Schreier 1927 + Lagrange 8-square instability):
   any characteristic-zero stable field with FiniteDimensional K (AlgebraicClosure K) is
   algebraically closed.
2. Level bound <= 8 (Lagrange four-square instability):
   every characteristic-zero stable field satisfies exists z : Fin 8 -> K, sum (z i)^2 = -1,
   and in particular is not formally real (not IsFormallyReal K).
3. Additive connectedness (Macintyre 1971 / Baldwin-Saxton 1976):
   every Language.ring-definable finite-index additive subgroup of a characteristic-zero
   stable field equals top.

Unconditional structural lemmas established in this reduction:
- isSumSq_sum_sq: any finite sum of squares is IsSumSq.
- not_isFormallyReal_of_neg_one_eq_sum_eight_squares: level <= 8 implies not IsFormallyReal K.
- not_isAlgClosed_of_isFormallyReal: no formally real field is algebraically closed.
-/

open FirstOrder FirstOrder.Language OMA.S_wp_stable_field_conjecture

namespace OMA.R_wp_stable_field_conjecture_R1_H1_R1

private lemma isSumSq_sum_sq {K : Type} [Field K] {ι : Type*} (s : Finset ι) (f : ι → K) :
    IsSumSq (∑ i ∈ s, (f i) ^ 2) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a t hat ih
    rw [Finset.sum_insert hat, sq]
    exact IsSumSq.sq_add (f a) ih

private lemma not_isFormallyReal_of_neg_one_eq_sum_eight_squares (K : Type) [Field K]
    (hsq : ∃ z : Fin 8 → K, ∑ i : Fin 8, (z i) ^ 2 = -1) :
    ¬ IsFormallyReal K := by
  intro hfr
  rcases hsq with ⟨z, hz⟩
  have h1 : IsSumSq (1 : K) := by
    rw [← mul_one (1 : K)]
    exact IsSumSq.mul_self 1
  have hneg1 : IsSumSq (-1 : K) := by
    rw [← hz]
    exact isSumSq_sum_sq Finset.univ z
  exact one_ne_zero (IsFormallyReal.eq_zero_of_isSumSq_of_neg_isSumSq h1 hneg1)

private lemma not_isAlgClosed_of_isFormallyReal (K : Type) [Field K] [IsFormallyReal K] :
    ¬ IsAlgClosed K := by
  intro halg
  have hnat : (Polynomial.X ^ 2 + 1 : Polynomial K).natDegree = 2 := by
    compute_degree!
  have hne : (Polynomial.X ^ 2 + 1 : Polynomial K) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hnat
    omega
  have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial K).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hne, hnat]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + 1 : Polynomial K) hdeg
  have hr2 : r ^ 2 = -1 := by
    have heval : r ^ 2 + 1 = 0 := by
      simpa [Polynomial.IsRoot] using hr
    exact eq_neg_of_add_eq_zero_left heval
  have h1 : IsSumSq (1 : K) := by
    rw [← mul_one (1 : K)]
    exact IsSumSq.mul_self 1
  have hneg1 : IsSumSq (-1 : K) := by
    rw [← hr2, sq]
    exact IsSumSq.mul_self r
  exact one_ne_zero (IsFormallyReal.eq_zero_of_isSumSq_of_neg_isSumSq h1 hneg1)

def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], IsStableField K →
    (FiniteDimensional K (AlgebraicClosure K) ∨
     (¬ ∃ z : Fin 8 → K, ∑ i : Fin 8, (z i) ^ 2 = -1) ∨
     (∃ (m : ℕ) (φ : FirstOrder.Language.ring.Formula (Fin 1 ⊕ Fin m)) (p : Fin m → K)
        (H : AddSubgroup K),
        H ≠ ⊤ ∧ Finite (K ⧸ H) ∧
        letI := FirstOrder.Ring.compatibleRingOfRing K
        ∀ x : K, x ∈ H ↔ φ.Realize (Sum.elim (fun _ => x) p))) →
    IsAlgClosed K

def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], IsStableField K →
    ¬ FiniteDimensional K (AlgebraicClosure K) →
    ¬ IsFormallyReal K →
    (∃ z : Fin 8 → K, ∑ i : Fin 8, (z i) ^ 2 = -1) →
    (∀ (m : ℕ) (φ : FirstOrder.Language.ring.Formula (Fin 1 ⊕ Fin m)) (p : Fin m → K)
        (H : AddSubgroup K),
        Finite (K ⧸ H) →
        (letI := FirstOrder.Ring.compatibleRingOfRing K
         ∀ x : K, x ∈ H ↔ φ.Realize (Sum.elim (fun _ => x) p)) →
        H = ⊤) →
    IsAlgClosed K

theorem main : H1 → H2 → OMA.R_wp_stable_field_conjecture_R1.H1 := by
  intro h1 h2 K _ _ hstab
  by_cases hfin : FiniteDimensional K (AlgebraicClosure K)
  · exact h1 K hstab (Or.inl hfin)
  · by_cases hsq : ∃ z : Fin 8 → K, ∑ i : Fin 8, (z i) ^ 2 = -1
    · have hnfr : ¬ IsFormallyReal K :=
        not_isFormallyReal_of_neg_one_eq_sum_eight_squares K hsq
      by_cases hconn :
          ∀ (m : ℕ) (φ : FirstOrder.Language.ring.Formula (Fin 1 ⊕ Fin m)) (p : Fin m → K)
            (H : AddSubgroup K),
            Finite (K ⧸ H) →
            (letI := FirstOrder.Ring.compatibleRingOfRing K
             ∀ x : K, x ∈ H ↔ φ.Realize (Sum.elim (fun _ => x) p)) →
            H = ⊤
      · exact h2 K hstab hfin hnfr hsq hconn
      · push Not at hconn
        rcases hconn with ⟨m, φ, p, H, hHfin, hHdef, hHne⟩
        exact h1 K hstab (Or.inr (Or.inr ⟨m, φ, p, H, hHne, hHfin, hHdef⟩))
    · exact h1 K hstab (Or.inr (Or.inl hsq))

end OMA.R_wp_stable_field_conjecture_R1_H1_R1
