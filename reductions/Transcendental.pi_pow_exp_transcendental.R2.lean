import FormalConjectures.Wikipedia.Transcendental
import Mathlib

/-!
# Denominator-Clearing, X-Valuation Stripping, and Degree-1 vs. Degree-≥2 Reduction for `π ^ e`

Reduces `Transcendental.pi_pow_exp_transcendental` directly by unconditionally proving that any
nonzero rational polynomial annihilating an irrational real number `x` yields an integer
polynomial `Q : Polynomial ℤ` with `0 < Q.leadingCoeff`, `Q.coeff 0 ≠ 0`, `2 ≤ Q.natDegree`, and
`Polynomial.aeval x Q = 0`, separating irrationality of `π ^ e` (`H1`) from higher-degree
integer-polynomial nonvanishing (`H2`).
-/

open Real

namespace OMA.R_Transcendental_pi_pow_exp_transcendental_R2

private lemma exists_int_poly_aeval_zero {x : ℝ} {q : Polynomial ℚ}
    (hq : q ≠ 0) (hroot : Polynomial.aeval x q = 0) :
    ∃ P : Polynomial ℤ, P ≠ 0 ∧ Polynomial.aeval x P = 0 := by
  set D : ℕ := ∏ i ∈ q.support, (q.coeff i).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ => (q.coeff i).pos
  let P : Polynomial ℤ :=
    ∑ i ∈ q.support, Polynomial.monomial i ((q.coeff i).num * ((D / (q.coeff i).den : ℕ) : ℤ))
  have hmap : Polynomial.map (Int.castRingHom ℚ) P = Polynomial.C (D : ℚ) * q := by
    ext i
    simp only [P, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_C_mul, eq_intCast]
    by_cases hi : i ∈ q.support
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Int.cast_mul, Int.cast_natCast]
        have hdvd : (q.coeff i).den ∣ D := Finset.dvd_prod_of_mem _ hi
        have hmul : ((q.coeff i).den : ℚ) * ((D / (q.coeff i).den : ℕ) : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.mul_div_cancel' hdvd
        have hden_ne : ((q.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q.coeff i).pos.ne'
        have hrat : (q.coeff i) = ((q.coeff i).num : ℚ) / ((q.coeff i).den : ℚ) :=
          (Rat.num_div_den (q.coeff i)).symm
        conv_rhs => rw [hrat]
        rw [← hmul]
        field_simp [hden_ne]
      · intro j _ hji; simp [hji]
      · intro hnot; exact absurd hi hnot
    · rw [Polynomial.notMem_support_iff.mp hi, mul_zero]
      rw [Finset.sum_eq_zero fun j hj => ?_, Int.cast_zero]
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [hji]
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hmap
    rcases mul_eq_zero.mp hmap.symm with hC | hq0
    · exact hDpos.ne' (Nat.cast_eq_zero.mp (Polynomial.C_eq_zero.mp hC))
    · exact hq hq0
  have hProot : Polynomial.aeval x P = 0 := by
    have h1 : Polynomial.aeval x (Polynomial.map (Int.castRingHom ℚ) P) = Polynomial.aeval x P := by
      change Polynomial.aeval x (Polynomial.map (algebraMap ℤ ℚ) P) = Polynomial.aeval x P
      rw [Polynomial.aeval_map_algebraMap]
    rw [← h1, hmap, map_mul, Polynomial.aeval_C, hroot, mul_zero]
  exact ⟨P, hPne, hProot⟩

private lemma exists_reduced_int_poly {x : ℝ} (hx : x ≠ 0) :
    ∀ n : ℕ, ∀ P : Polynomial ℤ, P.natDegree ≤ n → P ≠ 0 → Polynomial.aeval x P = 0 →
      ∃ Q : Polynomial ℤ, 0 < Q.leadingCoeff ∧ Q.coeff 0 ≠ 0 ∧ Polynomial.aeval x Q = 0 := by
  intro n
  induction n with
  | zero =>
    intro P hdeg hne hroot
    have hP : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    have hc0 : P.coeff 0 ≠ 0 := fun h0 => hne (by rw [hP, h0, map_zero])
    rw [hP, Polynomial.aeval_C, eq_intCast] at hroot
    exact absurd (Int.cast_eq_zero.mp hroot) hc0
  | succ n ih =>
    intro P hdeg hne hroot
    by_cases hc0 : P.coeff 0 = 0
    · have hX : Polynomial.X * P.divX = P := by
        have h := Polynomial.X_mul_divX_add P
        rw [hc0, map_zero, add_zero] at h
        exact h
      have hdiv_ne : P.divX ≠ 0 := fun h0 => hne (by rw [h0, mul_zero] at hX; exact hX.symm)
      have hdiv_root : Polynomial.aeval x P.divX = 0 := by
        rw [← hX, map_mul, Polynomial.aeval_X] at hroot
        exact (mul_eq_zero.mp hroot).resolve_left hx
      have hdiv_deg : P.divX.natDegree ≤ n := by
        have hle : P.divX.natDegree + 1 = P.natDegree := by
          conv_rhs => rw [← hX, Polynomial.natDegree_X_mul hdiv_ne]
        omega
      exact ih P.divX hdiv_deg hdiv_ne hdiv_root
    · have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
      rcases lt_or_gt_of_ne hlc_ne with hneg | hpos
      · refine ⟨-P, ?_, ?_, ?_⟩
        · rw [Polynomial.leadingCoeff_neg]; omega
        · simp [hc0]
        · rw [map_neg, hroot, neg_zero]
      · exact ⟨P, hpos, hc0, hroot⟩

private lemma eq_rat_of_natDegree_one_aeval_zero {x : ℝ} {P : Polynomial ℤ}
    (hdeg : P.natDegree = 1) (hlc : 0 < P.leadingCoeff) (hroot : Polynomial.aeval x P = 0) :
    ∃ r : ℚ, (r : ℝ) = x := by
  have hP : P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X :=
    (Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg)).trans (by ring)
  have hc1 : P.coeff 1 = P.leadingCoeff := by rw [Polynomial.leadingCoeff, hdeg]
  have hc1_pos : (0 : ℝ) < (P.coeff 1 : ℝ) := by rw [hc1]; exact_mod_cast hlc
  rw [hP, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
    eq_intCast, eq_intCast] at hroot
  refine ⟨(-(P.coeff 0) : ℚ) / (P.coeff 1 : ℚ), ?_⟩
  push_cast
  field_simp [hc1_pos.ne']
  linarith

/-- Irrationality of `Real.pi ^ (Real.exp 1)` (degree-1 exclusion). -/
def H1 : Prop :=
  Irrational (π ^ (exp 1))

/-- Higher-degree exclusion (`2 ≤ P.natDegree`): no integer polynomial with positive leading
coefficient and nonzero constant term vanishes at `Real.pi ^ (Real.exp 1)`. -/
def H2 : Prop :=
  ∀ P : Polynomial ℤ, 2 ≤ P.natDegree → 0 < P.leadingCoeff → P.coeff 0 ≠ 0 →
    Polynomial.aeval (π ^ (exp 1)) P ≠ 0

theorem main : H1 → H2 → type_of% @Transcendental.pi_pow_exp_transcendental := by
  intro h1 h2 halg
  obtain ⟨q, hq_ne, hq_root⟩ := halg
  obtain ⟨P, hP_ne, hP_root⟩ := exists_int_poly_aeval_zero hq_ne hq_root
  obtain ⟨Q, hQ_lc, hQ_c0, hQ_root⟩ :=
    exists_reduced_int_poly h1.ne_zero P.natDegree P le_rfl hP_ne hP_root
  by_cases hdeg0 : Q.natDegree = 0
  · have hQ : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    rw [hQ, Polynomial.aeval_C, eq_intCast] at hQ_root
    exact hQ_c0 (Int.cast_eq_zero.mp hQ_root)
  · by_cases hdeg1 : Q.natDegree = 1
    · obtain ⟨r, hr⟩ := eq_rat_of_natDegree_one_aeval_zero hdeg1 hQ_lc hQ_root
      exact h1 ⟨r, hr⟩
    · exact h2 Q (by omega) hQ_lc hQ_c0 hQ_root

end OMA.R_Transcendental_pi_pow_exp_transcendental_R2
