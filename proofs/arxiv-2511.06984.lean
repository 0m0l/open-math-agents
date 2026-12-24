import OMAStatements.S_arxiv_2511_06984
import Mathlib

namespace OMA_H_S
open Polynomial OMA.S_arxiv_2511_06984

lemma vira (m n : ℕ) (f : Polynomial ℂ) (h : 1 ≤ m + n) :
    viraOp m (viraOp n f) - viraOp n (viraOp m f) =
      ((m : ℂ) - (n : ℂ)) • viraOp (m + n - 1) f := by
  unfold viraOp
  simp only [derivative_neg, derivative_mul, derivative_X_pow, mul_neg, neg_neg, smul_eq_C_mul, map_sub, map_natCast]
  rcases m with _ | m <;> rcases n with _ | n
  · omega
  · have e : 0 + (n+1) - 1 = n := by omega
    rw [e]; push_cast; simp; ring
  · have e : m + 1 + 0 - 1 = m := by omega
    rw [e]; push_cast; simp; ring
  · have e : m + 1 + (n+1) - 1 = m + n + 1 := by omega
    rw [e]; simp only [Nat.add_sub_cancel]; push_cast; ring

lemma cn {R : Type} [Ring R] (p : Polynomial R) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1)^k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial n a =>
    have e : ((-X : Polynomial R))^n = C ((-1)^n) * X^n := by
      rw [neg_pow, map_pow, map_neg, map_one]
    rw [monomial_comp, e, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : k = n
    · subst h
      simp only [if_true]
      exact ((Commute.neg_one_left a).pow_left k).eq.symm
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

lemma ev (R : Type) [Ring R] [Algebra ℚ R] (A B : R) (m : ℕ) :
    (evenPolyOp A B m).comp (-Polynomial.X) = evenPolyOp A B m ∧
    (evenPolyOp A B m).eval 0 = A ^ m ∧
    (∀ k : ℕ, Odd k → (evenPolyOp A B m).coeff k = 0) ∧
    (evenPolyOp A B m).natDegree ≤ m ∧
    evenPolyOp A B m =
      ∑ j ∈ Finset.range (m / 2 + 1),
        Polynomial.C ((evenPolyOp A B m).coeff (2 * j)) * Polynomial.X ^ (2 * j) := by
  have h1 : (evenPolyOp A B m).comp (-Polynomial.X) = evenPolyOp A B m := by
    let φ : Polynomial R →+* Polynomial R :=
      eval₂RingHom' C (-X) (fun a => (commute_X (C a)).symm.neg_right)
    have hφ : ∀ p : Polynomial R, p.comp (-X) = φ p := fun p => rfl
    have hC : ∀ a : R, φ (C a) = C a := fun a => by rw [← hφ, C_comp]
    have hX : φ X = -X := by rw [← hφ, X_comp]
    unfold evenPolyOp
    rw [smul_comp, add_comp]
    congr 1
    rw [hφ, hφ, map_pow, map_pow, map_sub, map_add, map_mul, hC, hC, hX, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
  have h3 : ∀ k : ℕ, Odd k → (evenPolyOp A B m).coeff k = 0 := by
    intro k hk
    have h := cn (evenPolyOp A B m) k
    rw [h1, hk.neg_one_pow, neg_one_mul] at h
    generalize (evenPolyOp A B m).coeff k = c at h ⊢
    have h2 : c + c = 0 := by
      nth_rewrite 1 [h]
      exact neg_add_cancel c
    have : c = (1/2:ℚ) • ((2:ℚ) • c) := by
      rw [smul_smul]; norm_num
    rw [this, two_smul, h2, smul_zero]
  have h4 : (evenPolyOp A B m).natDegree ≤ m := by
    have hb : (C B * X : Polynomial R).natDegree ≤ 1 :=
      natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact natDegree_X_le)
    have hp : ∀ q : Polynomial R, q.natDegree ≤ 1 → (q^m).natDegree ≤ m := fun q hq =>
      natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left m hq)
    unfold evenPolyOp
    refine (natDegree_smul_le _ _).trans (natDegree_add_le_of_degree_le (hp _ ?_) (hp _ ?_))
    · exact (natDegree_sub_le _ _).trans (max_le (by simp) hb)
    · exact natDegree_add_le_of_degree_le (by simp) hb
  refine ⟨h1, ?_, h3, h4, ?_⟩
  · rw [← coeff_zero_eq_eval_zero]
    unfold evenPolyOp
    rw [coeff_smul, coeff_add, ← constantCoeff_apply, ← constantCoeff_apply, map_pow, map_pow]
    simp only [map_sub, map_add, map_mul, constantCoeff_apply, coeff_C_zero, coeff_X_zero, mul_zero, sub_zero, add_zero]
    rw [← two_smul ℚ (A^m), smul_smul]; norm_num
  · ext k
    rw [finset_sum_coeff]
    simp only [coeff_C_mul_X_pow]
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | hk
    · have e : ∀ j, (k = 2 * j) = (t = j) := fun j => propext (by omega)
      simp only [e]
      rw [Finset.sum_ite_eq]
      split_ifs with hm
      · congr 1; omega
      · rw [Finset.mem_range] at hm
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [h3 k hk, Finset.sum_eq_zero]
      intro j _
      rw [if_neg]
      intro h
      rw [h] at hk
      exact (Nat.not_odd_iff_even.2 (even_two_mul j)) hk

lemma mw {n : ℕ} (a b : (Fin n × ℕ) →₀ ℕ) : monoWeight (a+b) = monoWeight a + monoWeight b := by
  unfold monoWeight
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

lemma jet (n : ℕ) (R : Type) [CommRing R] (w : ℕ) (f : MvPolynomial (Fin n × ℕ) R)
    (hf : ∀ d ∈ f.support, monoWeight d = w) :
    ∀ e ∈ (jetDeriv n R f).support, monoWeight e = w + 1 := by
  classical
  intro e he
  rw [f.as_sum, map_sum] at he
  obtain ⟨d, hd, he⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum he)
  unfold jetDeriv at he
  rw [MvPolynomial.mkDerivation_monomial, Finsupp.sum] at he
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum (MvPolynomial.support_smul he))
  rw [smul_eq_mul, MvPolynomial.X, MvPolynomial.monomial_mul] at he
  have := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset he)
  have hd' : d - Finsupp.single i 1 + Finsupp.single i 1 = d := by
    apply tsub_add_cancel_of_le
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
  have hw := hf d hd
  rw [← hd', mw] at hw
  rw [this, mw, ← hw]
  simp [monoWeight, Finsupp.sum_single_index, add_assoc]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_06984.main :=
  ⟨OMA_H_S.vira, OMA_H_S.ev, OMA_H_S.jet⟩
