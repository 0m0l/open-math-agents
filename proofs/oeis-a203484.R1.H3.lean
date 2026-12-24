import OMAReductions.R_oeis_a203484_R1

/-! First occurrence of an odd prime in the cubic generalized factorials of
Shevelev and Moses. Von Staudt–Clausen isolates the possible Bernoulli pole,
and p divides the binomial coefficient in front of it in every earlier
Faulhaber polynomial. The Newton identity then forces the first pole via the
leading coefficient of the last power sum. -/

namespace CubicFactorial
open Finset PowerSeries

noncomputable def geom (c : ℚ) : ℚ⟦X⟧ := PowerSeries.mk (fun n => c^n)

lemma geom_mul (c : ℚ) : geom c * (1 - C c * X) = 1 := by
  ext n
  rw [mul_sub, mul_one, ← mul_assoc]
  cases n with
  | zero => simp [geom]
  | succ j => simp [coeff_succ_mul_X, geom, pow_succ]

lemma geom_deriv (c : ℚ) : derivative ℚ (geom c) = C c * geom c * geom c := by
  have h := congrArg (derivative ℚ) (geom_mul c)
  simp [Derivation.leibniz, smul_eq_mul] at h
  linear_combination geom c * h - derivative ℚ (geom c) * geom_mul c

noncomputable def values (Q : ℕ → Polynomial ℚ) (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (Q n).eval k

noncomputable def moments (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ i ∈ Icc 1 k, ((i : ℚ)^3)^(n+1)

lemma values_step (Q : ℕ → Polynomial ℚ) (hQ : OMA.S_oeis_a203484.IsQ 3 Q) (k : ℕ) :
    values Q (k+1) = values Q k * geom (((k+1 : ℕ) : ℚ)^3) := by
  let c : ℚ := ((k+1 : ℕ) : ℚ)^3
  have h : values Q (k+1) * (1 - C c * X) = values Q k := by
    ext n
    rw [mul_sub, mul_one, ← mul_assoc]
    cases n with
    | zero => simp [values, hQ.1]
    | succ j =>
      simp only [map_sub, coeff_succ_mul_X, coeff_mul_C, values, coeff_mk]
      rw [hQ.2, hQ.2, sum_Icc_succ_top (by omega : 1 ≤ k+1)]
      dsimp [c]; ring
  change _ = _ * geom c
  rw [← h, mul_assoc, mul_comm (1 - C c * X), geom_mul, mul_one]

lemma moments_step (k : ℕ) :
    moments (k+1) = moments k + C (((k+1 : ℕ) : ℚ)^3) * geom (((k+1 : ℕ) : ℚ)^3) := by
  ext n
  simp only [map_add, coeff_C_mul, moments, geom, coeff_mk]
  rw [sum_Icc_succ_top (by omega : 1 ≤ k+1), pow_succ]; ring

theorem newton_series (Q : ℕ → Polynomial ℚ) (hQ : OMA.S_oeis_a203484.IsQ 3 Q) (k : ℕ) :
    derivative ℚ (values Q k) = values Q k * moments k := by
  induction k with
  | zero =>
    have h : values Q 0 = 1 := by
      ext n
      cases n with
      | zero => simp [values, hQ.1]
      | succ j => simpa [values] using hQ.2 j 0
    have hm : moments 0 = 0 := by ext; simp [moments]
    rw [h, hm, mul_zero, derivative_one]
  | succ k ih =>
    rw [values_step Q hQ, moments_step, Derivation.leibniz, ih, geom_deriv]
    simp only [smul_eq_mul]
    ring

noncomputable def powerSum (e : ℕ) : Polynomial ℚ :=
  ∑ i ∈ range (e+1), Polynomial.C (bernoulli' i * (e+1).choose i / (e+1)) *
    Polynomial.X^(e+1-i)

lemma eval_powerSum (k e : ℕ) : (powerSum e).eval (k : ℚ) = ∑ i ∈ Icc 1 k, (i : ℚ)^e := by
  have hset : Icc 1 k = Ico 1 (k+1) := by ext i; simp
  rw [hset, sum_Ico_pow]
  simp only [powerSum, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  apply sum_congr rfl; intro i hi; ring

theorem newton_poly (Q : ℕ → Polynomial ℚ) (hQ : OMA.S_oeis_a203484.IsQ 3 Q) (n : ℕ) :
    Q (n+1) * Polynomial.C (n+1 : ℚ) =
      ∑ ab ∈ antidiagonal n, Q ab.1 * powerSum (3*(ab.2+1)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  rintro _ ⟨k, rfl⟩
  have h := congrArg (PowerSeries.coeff n) (newton_series Q hQ k)
  rw [coeff_derivative, coeff_mul] at h
  simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, eval_powerSum]
  simpa only [values, moments, coeff_mk, ← pow_mul] using h

noncomputable def localPolys (p : ℕ) [Fact p.Prime] : Subring (Polynomial ℚ) :=
  (Polynomial.mapRingHom (Rat.padicValuation p).integer.subtype).range

lemma constant_local (p : ℕ) [Fact p.Prime] (a : ℚ)
    (ha : a ∈ (Rat.padicValuation p).integer) : Polynomial.C a ∈ localPolys p :=
  ⟨Polynomial.C ⟨a,ha⟩, by simp⟩

lemma x_local (p : ℕ) [Fact p.Prime] : Polynomial.X ∈ localPolys p :=
  ⟨Polynomial.X, by simp⟩

lemma local_coeff (p : ℕ) [Fact p.Prime] {P : Polynomial ℚ} (hP : P ∈ localPolys p) (i : ℕ) :
    P.coeff i ∈ (Rat.padicValuation p).integer := by
  obtain ⟨P, rfl⟩ := hP
  simp

lemma inv_local (p q : ℕ) [Fact p.Prime] (hq : ¬p ∣ q) :
    (q : ℚ)⁻¹ ∈ (Rat.padicValuation p).integer :=
  Rat.padicValuation_le_one_iff.2 (by rw [Rat.inv_natCast_den]; split_ifs <;> simp_all)

/-- Every power sum before the first pole has p-integral coefficients: by von Staudt–Clausen
only the Bernoulli number of index p - 1 can carry p, and p divides its binomial coefficient. -/
lemma before_powerSum (p d j : ℕ) [hP : Fact p.Prime] (hp : 5 ≤ p)
    (hd : 3*d+1=p ∨ 3*d+1=2*p) (hj : j < d) :
    powerSum (3*j) ∈ localPolys p := by
  let A := (Rat.padicValuation p).integer
  apply (localPolys p).sum_mem; intro i hi
  have hi := mem_range.1 hi
  apply (localPolys p).mul_mem _ ((localPolys p).pow_mem (x_local p) _)
  apply constant_local
  rw [div_eq_mul_inv]
  refine A.mul_mem ?_ (by exact_mod_cast inv_local p (3*j+1) fun h => absurd (Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega)) (by omega))
  rcases Nat.even_or_odd i with ⟨k,hk⟩ | ⟨_ | k, rfl⟩
  · obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
    rw [show i = 2*k by omega, bernoulli'_eq_bernoulli, pow_mul, neg_one_sq, one_pow, one_mul,
      eq_sub_of_add_eq hz.symm, sub_mul, sum_mul]
    refine A.sub_mem (A.mul_mem (intCast_mem A _) (natCast_mem A _)) (A.sum_mem fun q hq => ?_)
    rw [mem_filter, mem_range] at hq
    by_cases h : p ∣ q
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hP.out hq.2.1).1 h
      have := Nat.eq_of_dvd_of_lt_two_mul (by omega) hq.2.2 (by omega)
      obtain ⟨t, ht⟩ := hP.out.dvd_choose (a := 2*k) (b := 3*j+1) (by omega) (by omega) (by omega)
      rw [ht]
      simp [hP.out.ne_zero]
    · exact A.mul_mem (by rw [one_div]; exact inv_local p q h) (natCast_mem A _)
  · exact A.mul_mem (by simpa using inv_local p 2 (Nat.not_dvd_of_pos_of_lt two_pos (by omega)))
      (natCast_mem A _)
  · rw [bernoulli'_eq_zero_of_odd ⟨_, rfl⟩ (by omega), zero_mul]
    exact A.zero_mem

lemma local_before_Q (p d : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hd : 3*d+1=p ∨ 3*d+1=2*p) (Q : ℕ → Polynomial ℚ) (hQ : OMA.S_oeis_a203484.IsQ 3 Q)
    (k : ℕ) (hk : k<d) : Q k ∈ localPolys p := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [hQ.1]; exact (localPolys p).one_mem
    | succ k =>
      have hsum : Q (k+1) * Polynomial.C (k+1 : ℚ) ∈ localPolys p := by
        rw [newton_poly Q hQ]
        apply (localPolys p).sum_mem; intro ab hab
        have he : ab.1+ab.2=k := by simpa using hab
        exact (localPolys p).mul_mem (ih ab.1 (by omega) (by omega))
          (before_powerSum p d _ hp hd (by omega))
      have hh := (localPolys p).mul_mem hsum
        (constant_local p _ (inv_local p (k+1) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))))
      have hne : (k : ℚ)+1 ≠ 0 := by positivity
      simpa only [Nat.cast_add, Nat.cast_one, mul_assoc, ← map_mul, mul_inv_cancel₀ hne,
        map_one, mul_one] using hh

lemma top_powerSum (e : ℕ) : (powerSum e).coeff (e+1) = ((e+1 : ℕ) : ℚ)⁻¹ := by
  simp only [powerSum, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single 0]
  · simp [bernoulli'_zero, one_div]
  · intro i hi hne
    rw [if_neg (by omega : e+1 ≠ e+1-i), mul_zero]
  · simp

lemma local_iff_den (p : ℕ) [hP : Fact p.Prime] (P : Polynomial ℚ) :
    P ∈ localPolys p ↔ ¬p ∣ (range (P.natDegree+1)).lcm fun j => (P.coeff j).den := by
  refine ⟨fun h hb => ?_, fun h => ?_⟩
  · obtain ⟨i, -, hi⟩ := hP.out.prime.exists_mem_finset_dvd (hb.trans (lcm_dvd_prod _ _))
    exact Rat.padicValuation_le_one_iff.1 (local_coeff p h i) hi
  · rw [P.as_sum_support_C_mul_X_pow]
    exact (localPolys p).sum_mem fun i hi => (localPolys p).mul_mem
      (constant_local p _ (Rat.padicValuation_le_one_iff.2 fun hb => h (hb.trans
        (Finset.dvd_lcm (mem_range.2 (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi)))))))
      ((localPolys p).pow_mem (x_local p) i)

theorem first_odd_den : OMA.R_oeis_a203484_R1.H3 := by
  intro Q hQ p d hp hp5 hd
  have := Fact.mk hp
  have hprev := local_before_Q p d hp5 hd Q hQ
  refine ⟨?_, fun k hk => (local_iff_den p _).1 (hprev k hk)⟩
  by_contra hn
  obtain ⟨m, rfl⟩ : ∃ m, d = m+2 := ⟨d-2, by omega⟩
  have hrow := newton_poly Q hQ (m+1)
  rw [Nat.sum_antidiagonal_succ, hQ.1, one_mul] at hrow
  have h : powerSum (3*(m+2)) ∈ localPolys p := by
    rw [eq_sub_of_add_eq hrow.symm]
    exact (localPolys p).sub_mem ((localPolys p).mul_mem ((local_iff_den p _).2 hn)
      (constant_local p _ (by norm_cast; exact natCast_mem _ _)))
      ((localPolys p).sum_mem fun ab hab => (localPolys p).mul_mem
        (hprev _ (by simp at hab ⊢; omega)) (before_powerSum p _ _ hp5 hd (by simp at hab ⊢; omega)))
  have := Rat.padicValuation_le_one_iff.1 (local_coeff p h (3*(m+2)+1))
  rw [top_powerSum, Rat.inv_natCast_den, if_neg (by omega)] at this
  rcases hd with h | h <;> simp [h] at this

end CubicFactorial

theorem OMA.solution : OMA.R_oeis_a203484_R1.H3 := by
  exact CubicFactorial.first_odd_den
