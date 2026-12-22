import OMAStatements.S_arxiv_2510_00020

-- Reduction R1 of arxiv-2510.00020: Mirimanoff irreducibility conjecture for
-- residual Cauchy polynomials.
-- Unconditionally proves exact divisibility in Z[X] by
-- p * X * (X + 1) * (X^2 + X + 1)^cyclotomicMultiplicity(p) with monic quotient Q
-- for all primes p >= 11, and reduces Q[X]-irreducibility of E = p * Q to
-- Z[X]-irreducibility of Q via Gauss lemma.
-- Splits into H1 (primes 11 <= p <= 31) and H2 (primes p >= 37).
-- Credit: @dynamicwebpaige

namespace OMA.R_arxiv_2510_00020_R1

open Polynomial

private lemma dvd_sq_add_pow_succ {R : Type*} [CommRing R] (a b : R) :
    ∀ n : ℕ, a ^ 2 ∣ (a + b) ^ (n + 1) - b ^ (n + 1) - ((n + 1 : ℕ) : R) * a * b ^ n
  | 0 => by
    use 0
    ring
  | n + 1 => by
    rcases dvd_sq_add_pow_succ a b n with ⟨c, hc⟩
    use (a + b) * c + ((n + 1 : ℕ) : R) * b ^ n
    have hstep :
        (a + b) ^ (n + 2) - b ^ (n + 2) - ((n + 2 : ℕ) : R) * a * b ^ (n + 1) =
          (a + b) * ((a + b) ^ (n + 1) - b ^ (n + 1) - ((n + 1 : ℕ) : R) * a * b ^ n) +
            a ^ 2 * (((n + 1 : ℕ) : R) * b ^ n) := by
      push_cast
      ring
    rw [hstep, hc]
    ring

private lemma dvd_sq_add_one_pow {R : Type*} [CommRing R] (a : R) :
    ∀ m : ℕ, a ^ 2 ∣ (a + 1) ^ m - 1 - (m : R) * a
  | 0 => by
    use 0
    ring
  | m + 1 => by
    rcases dvd_sq_add_one_pow a m with ⟨c, hc⟩
    use (a + 1) * c + (m : R)
    have hstep :
        (a + 1) ^ (m + 1) - 1 - ((m + 1 : ℕ) : R) * a =
          (a + 1) * ((a + 1) ^ m - 1 - (m : R) * a) + a ^ 2 * (m : R) := by
      push_cast
      ring
    rw [hstep, hc]
    ring

private lemma cauchy_dvd_X (p : ℕ) (hp : 1 ≤ p) :
    (X : Polynomial ℤ) ∣ (X + 1) ^ p - X ^ p - 1 := by
  rw [X_dvd_iff]
  have hp0 : p ≠ 0 := by omega
  simp [coeff_zero_eq_eval_zero, zero_pow hp0]

private lemma cauchy_dvd_X_add_one (p : ℕ) (hodd : Odd p) :
    (X + 1 : Polynomial ℤ) ∣ (X + 1) ^ p - X ^ p - 1 := by
  have h1 : (X + 1 : Polynomial ℤ) = X - C (-1) := by simp [sub_neg_eq_add]
  rw [h1, dvd_iff_isRoot, IsRoot]
  have hpow : (-1 : ℤ) ^ p = -1 := hodd.neg_one_pow
  have hp0 : p ≠ 0 := by
    rcases hodd with ⟨k, rfl⟩
    omega
  simp [eval_sub, eval_pow, eval_add, eval_X, eval_one, zero_pow hp0, hpow]

private lemma phi_dvd_X_pow_three_mul_sub_one (m : ℕ) :
    (X ^ 2 + X + 1 : Polynomial ℤ) ∣ X ^ (3 * m) - 1 := by
  have h3 : (X ^ 2 + X + 1 : Polynomial ℤ) ∣ X ^ 3 - 1 := ⟨X - 1, by ring⟩
  have hpow : (X ^ 3 - 1 : Polynomial ℤ) ∣ (X ^ 3) ^ m - 1 ^ m := sub_dvd_pow_sub_pow (X ^ 3) 1 m
  rw [← pow_mul, one_pow] at hpow
  exact dvd_trans h3 hpow

private lemma phi_dvd_cauchy_of_mod_six_eq_one (k : ℕ) :
    (X ^ 2 + X + 1 : Polynomial ℤ) ^ 2 ∣
      (X + 1) ^ (6 * k + 1) - X ^ (6 * k + 1) - 1 := by
  set Φ : Polynomial ℤ := X ^ 2 + X + 1
  have h1 : Φ ^ 2 ∣ (Φ + -X ^ 2) ^ (6 * k + 1) - (-X ^ 2) ^ (6 * k + 1) -
      ((6 * k + 1 : ℕ) : Polynomial ℤ) * Φ * (-X ^ 2) ^ (6 * k) :=
    dvd_sq_add_pow_succ Φ (-X ^ 2) (6 * k)
  have hX1 : Φ + -X ^ 2 = X + 1 := by
    simp only [Φ]
    ring
  have hneg_even : (-X ^ 2 : Polynomial ℤ) ^ (6 * k) = X ^ (12 * k) := by
    calc (-X ^ 2 : Polynomial ℤ) ^ (6 * k)
        = ((-X ^ 2) ^ 2) ^ (3 * k) := by rw [← pow_mul]; ring_nf
      _ = (X ^ 4) ^ (3 * k) := by ring_nf
      _ = X ^ (12 * k) := by rw [← pow_mul]; ring_nf
  have hneg_odd : (-X ^ 2 : Polynomial ℤ) ^ (6 * k + 1) = -X ^ (12 * k + 2) := by
    rw [pow_succ, hneg_even]
    ring
  rw [hX1, hneg_even, hneg_odd] at h1
  have hX3 : (X - 1) * Φ + 1 = X ^ 3 := by
    simp only [Φ]
    ring
  have h_a_sq : Φ ^ 2 ∣ ((X - 1) * Φ) ^ 2 := ⟨(X - 1) ^ 2, by ring⟩
  have h_4k : Φ ^ 2 ∣ X ^ (12 * k) - 1 - ((4 * k : ℕ) : Polynomial ℤ) * ((X - 1) * Φ) := by
    have ht := dvd_trans h_a_sq (dvd_sq_add_one_pow ((X - 1) * Φ) (4 * k))
    have hx : ((X - 1) * Φ + 1) ^ (4 * k) = X ^ (12 * k) := by
      rw [hX3, ← pow_mul]
      ring_nf
    rwa [hx] at ht
  have h_2k : Φ ^ 2 ∣ X ^ (6 * k) - 1 - ((2 * k : ℕ) : Polynomial ℤ) * ((X - 1) * Φ) := by
    have ht := dvd_trans h_a_sq (dvd_sq_add_one_pow ((X - 1) * Φ) (2 * k))
    have hx : ((X - 1) * Φ + 1) ^ (2 * k) = X ^ (6 * k) := by
      rw [hX3, ← pow_mul]
      ring_nf
    rwa [hx] at ht
  have h_12k : Φ ∣ X ^ (12 * k) - 1 := by
    have := phi_dvd_X_pow_three_mul_sub_one (4 * k)
    have hmul : 3 * (4 * k) = 12 * k := by omega
    rwa [hmul] at this
  have h2 : Φ ^ 2 ∣ ((6 * k + 1 : ℕ) : Polynomial ℤ) * Φ * (X ^ (12 * k) - 1) := by
    rcases h_12k with ⟨c, hc⟩
    use ((6 * k + 1 : ℕ) : Polynomial ℤ) * c
    rw [hc]
    ring
  have h3 : Φ ^ 2 ∣ X ^ 2 * (X ^ (12 * k) - 1 - ((4 * k : ℕ) : Polynomial ℤ) * ((X - 1) * Φ)) :=
    dvd_mul_of_dvd_right h_4k (X ^ 2)
  have h4 : Φ ^ 2 ∣ X * (X ^ (6 * k) - 1 - ((2 * k : ℕ) : Polynomial ℤ) * ((X - 1) * Φ)) :=
    dvd_mul_of_dvd_right h_2k X
  have h5 : Φ ^ 2 ∣ ((2 * k : ℕ) : Polynomial ℤ) * Φ ^ 2 -
      ((4 * k : ℕ) : Polynomial ℤ) * (X - 1) * Φ ^ 2 :=
    ⟨((2 * k : ℕ) : Polynomial ℤ) - ((4 * k : ℕ) : Polynomial ℤ) * (X - 1), by ring⟩
  have hcomb :
      (X + 1) ^ (6 * k + 1) - X ^ (6 * k + 1) - 1 =
        ((X + 1) ^ (6 * k + 1) - -X ^ (12 * k + 2) -
          ((6 * k + 1 : ℕ) : Polynomial ℤ) * Φ * X ^ (12 * k)) +
        ((6 * k + 1 : ℕ) : Polynomial ℤ) * Φ * (X ^ (12 * k) - 1) -
        X ^ 2 * (X ^ (12 * k) - 1 - ((4 * k : ℕ) : Polynomial ℤ) * ((X - 1) * Φ)) -
        X * (X ^ (6 * k) - 1 - ((2 * k : ℕ) : Polynomial ℤ) * ((X - 1) * Φ)) +
        (((2 * k : ℕ) : Polynomial ℤ) * Φ ^ 2 -
          ((4 * k : ℕ) : Polynomial ℤ) * (X - 1) * Φ ^ 2) := by
    have hx12 : (X : Polynomial ℤ) ^ (12 * k + 2) = X ^ 2 * X ^ (12 * k) := by rw [pow_add]; ring
    have hx6 : (X : Polynomial ℤ) ^ (6 * k + 1) = X * X ^ (6 * k) := by rw [pow_succ]; ring
    rw [hx12, hx6]
    simp only [Φ]
    push_cast
    ring
  rw [hcomb]
  exact dvd_add (dvd_sub (dvd_sub (dvd_add h1 h2) h3) h4) h5

private lemma phi_dvd_cauchy_of_mod_six_eq_five (k : ℕ) :
    (X ^ 2 + X + 1 : Polynomial ℤ) ∣
      (X + 1) ^ (6 * k + 5) - X ^ (6 * k + 5) - 1 := by
  set Φ : Polynomial ℤ := X ^ 2 + X + 1
  have h1 : Φ ∣ (X + 1) ^ (6 * k + 5) - (-X ^ 2) ^ (6 * k + 5) := by
    have hdiff : Φ ∣ (X + 1) - (-X ^ 2) := ⟨1, by simp only [Φ]; ring⟩
    exact dvd_trans hdiff (sub_dvd_pow_sub_pow (X + 1) (-X ^ 2) (6 * k + 5))
  have hneg : (-X ^ 2 : Polynomial ℤ) ^ (6 * k + 5) = -X * X ^ (3 * (4 * k + 3)) := by
    have hodd : Odd (6 * k + 5) := ⟨3 * k + 2, by omega⟩
    rw [neg_pow, hodd.neg_one_pow, ← pow_mul]
    have hexp : 2 * (6 * k + 5) = 1 + 3 * (4 * k + 3) := by omega
    rw [hexp, pow_add, pow_one]
    ring
  have hx6 : (X : Polynomial ℤ) ^ (6 * k + 5) = X ^ 2 * X ^ (3 * (2 * k + 1)) := by
    have hexp : 6 * k + 5 = 2 + 3 * (2 * k + 1) := by omega
    rw [hexp, pow_add]
  have h2 : Φ ∣ X ^ (3 * (4 * k + 3)) - 1 := phi_dvd_X_pow_three_mul_sub_one (4 * k + 3)
  have h3 : Φ ∣ X ^ (3 * (2 * k + 1)) - 1 := phi_dvd_X_pow_three_mul_sub_one (2 * k + 1)
  have hcomb :
      (X + 1) ^ (6 * k + 5) - X ^ (6 * k + 5) - 1 =
        ((X + 1) ^ (6 * k + 5) - (-X ^ 2) ^ (6 * k + 5)) -
        X * (X ^ (3 * (4 * k + 3)) - 1) -
        X ^ 2 * (X ^ (3 * (2 * k + 1)) - 1) - Φ := by
    rw [hneg, hx6]
    simp only [Φ]
    ring
  rw [hcomb]
  exact dvd_sub (dvd_sub (dvd_sub h1 (dvd_mul_of_dvd_right h2 X))
    (dvd_mul_of_dvd_right h3 (X ^ 2))) dvd_rfl

private lemma cauchy_eq_p_mul_monic (p : ℕ) (hp : p.Prime) :
    ∃ F : Polynomial ℤ, F.Monic ∧
      ((X + 1) ^ p - X ^ p - 1 : Polynomial ℤ) = (p : Polynomial ℤ) * F := by
  have hp2 : 2 ≤ p := hp.two_le
  let F : Polynomial ℤ :=
    ∑ k ∈ Finset.Ico 1 p, C ((p.choose k / p : ℕ) : ℤ) * X ^ k
  have hmul : ((X + 1) ^ p - X ^ p - 1 : Polynomial ℤ) = (p : Polynomial ℤ) * F := by
    have hbin : (X + 1 : Polynomial ℤ) ^ p =
        ∑ k ∈ Finset.range (p + 1), C (p.choose k : ℤ) * X ^ k := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one, mul_comm, map_natCast]
    have hsplit : ∑ k ∈ Finset.range (p + 1), C (p.choose k : ℤ) * X ^ k =
        1 + (∑ k ∈ Finset.Ico 1 p, C (p.choose k : ℤ) * X ^ k) + X ^ p := by
      rw [Finset.sum_range_succ, Nat.choose_self]
      have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hrange, Finset.sum_insert (by simp)]
      simp
    have hsub : ((X + 1) ^ p - X ^ p - 1 : Polynomial ℤ) =
        ∑ k ∈ Finset.Ico 1 p, C (p.choose k : ℤ) * X ^ k := by
      rw [hbin, hsplit]
      ring
    rw [hsub]
    simp only [F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkp : k < p := (Finset.mem_Ico.mp hk).2
    have hdvd : p ∣ p.choose k := hp.dvd_choose_self (by omega) hkp
    have hcancel : p * (p.choose k / p) = p.choose k := Nat.mul_div_cancel' hdvd
    rw [← mul_assoc]
    have hC : (p : Polynomial ℤ) * C ((p.choose k / p : ℕ) : ℤ) = C (p.choose k : ℤ) := by
      rw [← C_eq_natCast, ← C_mul]
      congr 1
      exact_mod_cast hcancel
    rw [hC]
  have hcoeff : ∀ n : ℕ, F.coeff n =
      if 1 ≤ n ∧ n < p then ((p.choose n / p : ℕ) : ℤ) else 0 := by
    intro n
    simp only [F, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_Ico]
  have hdeg_le : F.natDegree ≤ p - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [hcoeff n, if_neg]
    omega
  have hlead : F.coeff (p - 1) = 1 := by
    rw [hcoeff (p - 1), if_pos (by omega)]
    have hch : p.choose (p - 1) = p := by
      rw [← Nat.choose_symm (by omega), Nat.sub_sub_self (by omega), Nat.choose_one_right]
    rw [hch, Nat.div_self (by omega)]
    rfl
  have hdeg : F.natDegree = p - 1 := by
    refine le_antisymm hdeg_le ?_
    refine le_natDegree_of_ne_zero ?_
    rw [hlead]
    exact one_ne_zero
  refine ⟨F, ?_, hmul⟩
  rw [Monic, leadingCoeff, hdeg, hlead]

private lemma monic_dvd_of_dvd_C_mul {D F : Polynomial ℤ} {c : ℤ}
    (hD : D.Monic) (hc : c ≠ 0) (hdvd : D ∣ C c * F) : D ∣ F := by
  by_cases hdeg : D.natDegree = 0
  · have hD1 : D = 1 := eq_one_of_monic_natDegree_zero hD hdeg
    rw [hD1]
    exact one_dvd F
  · have hdecomp : F %ₘ D + D * (F /ₘ D) = F := modByMonic_add_div F D
    have hmod_dvd : D ∣ C c * (F %ₘ D) := by
      have hsub : C c * (F %ₘ D) = C c * F - D * (C c * (F /ₘ D)) := by
        calc C c * (F %ₘ D)
            = C c * (F %ₘ D + D * (F /ₘ D)) - D * (C c * (F /ₘ D)) := by ring
          _ = C c * F - D * (C c * (F /ₘ D)) := by rw [hdecomp]
      rw [hsub]
      exact dvd_sub hdvd (dvd_mul_right D _)
    have hrem : F %ₘ D = 0 := by
      by_contra hne
      have hne' : C c * (F %ₘ D) ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hne
      have hle : D.degree ≤ (C c * (F %ₘ D)).degree := degree_le_of_dvd hmod_dvd hne'
      have heq : (C c * (F %ₘ D)).degree = (F %ₘ D).degree := degree_C_mul hc
      have hlt : (F %ₘ D).degree < D.degree := degree_modByMonic_lt F hD
      exact not_lt_of_ge (heq ▸ hle) hlt
    rw [hrem, zero_add] at hdecomp
    exact ⟨F /ₘ D, hdecomp.symm⟩

/-- Exact divisibility of the residual Cauchy polynomial in `ℤ[X]` for every prime `p ≥ 11`. -/
theorem cauchy_factor_int (p : ℕ) (hp : p.Prime) (hp11 : 11 ≤ p) :
    ∃ Q : Polynomial ℤ, Q.Monic ∧
      ((X + 1) ^ p - X ^ p - 1 : Polynomial ℤ) =
        (p : Polynomial ℤ) * X * (X + 1) *
          (X ^ 2 + X + 1) ^ OMA.S_arxiv_2510_00020.cyclotomicMultiplicity p * Q := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hnot3 : ¬ 3 ∣ p := by
    intro h3
    have h3eq : p = 3 := (hp.dvd_iff_eq (by decide)).mp h3
    omega
  have hmod6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have h2 : p % 2 = 1 := Nat.odd_iff.mp hodd
    have h3 : p % 3 ≠ 0 := fun h => hnot3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hdvdX : (X : Polynomial ℤ) ∣ (X + 1) ^ p - X ^ p - 1 := cauchy_dvd_X p (by omega)
  have hdvdX1 : (X + 1 : Polynomial ℤ) ∣ (X + 1) ^ p - X ^ p - 1 := cauchy_dvd_X_add_one p hodd
  set m := OMA.S_arxiv_2510_00020.cyclotomicMultiplicity p
  have hdvdPhi : (X ^ 2 + X + 1 : Polynomial ℤ) ^ m ∣ (X + 1) ^ p - X ^ p - 1 := by
    rcases hmod6 with h1 | h5
    · have hm : m = 2 := by
        simp only [m, OMA.S_arxiv_2510_00020.cyclotomicMultiplicity, if_pos h1]
      rw [hm]
      have hp_eq : p = 6 * (p / 6) + 1 := by omega
      rw [hp_eq]
      exact phi_dvd_cauchy_of_mod_six_eq_one (p / 6)
    · have hne1 : p % 6 ≠ 1 := by omega
      have hm : m = 1 := by
        simp only [m, OMA.S_arxiv_2510_00020.cyclotomicMultiplicity, if_neg hne1]
      rw [hm, pow_one]
      have hp_eq : p = 6 * (p / 6) + 5 := by omega
      rw [hp_eq]
      exact phi_dvd_cauchy_of_mod_six_eq_five (p / 6)
  have hcop1 : IsCoprime (X : Polynomial ℤ) (X + 1) := ⟨-1, 1, by ring⟩
  have hcop2 : IsCoprime (X : Polynomial ℤ) (X ^ 2 + X + 1) := ⟨-(X + 1), 1, by ring⟩
  have hcop3 : IsCoprime (X + 1 : Polynomial ℤ) (X ^ 2 + X + 1) := ⟨-X, 1, by ring⟩
  have hcop12 : IsCoprime (X * (X + 1) : Polynomial ℤ) ((X ^ 2 + X + 1) ^ m) :=
    (hcop2.mul_left hcop3).pow_right
  have hdvdD : (X * (X + 1) * (X ^ 2 + X + 1) ^ m : Polynomial ℤ) ∣
      (X + 1) ^ p - X ^ p - 1 :=
    hcop12.mul_dvd (hcop1.mul_dvd hdvdX hdvdX1) hdvdPhi
  have hmonicX : (X : Polynomial ℤ).Monic := monic_X
  have hmonicX1 : (X + 1 : Polynomial ℤ).Monic := monic_X_add_C 1
  have hmonicPhi : (X ^ 2 + X + 1 : Polynomial ℤ).Monic := by
    have hdeg : (X + 1 : Polynomial ℤ).degree < (X ^ 2 : Polynomial ℤ).degree := by
      compute_degree!
    have h1 : ((X ^ 2 : Polynomial ℤ) + (X + 1)).Monic :=
      (monic_X_pow 2).add_of_left hdeg
    rwa [← add_assoc] at h1
  have hmonicD : (X * (X + 1) * (X ^ 2 + X + 1) ^ m : Polynomial ℤ).Monic :=
    (hmonicX.mul hmonicX1).mul (hmonicPhi.pow m)
  rcases cauchy_eq_p_mul_monic p hp with ⟨F, hFmonic, hFeq⟩
  have hdvdF : (X * (X + 1) * (X ^ 2 + X + 1) ^ m : Polynomial ℤ) ∣ F := by
    apply monic_dvd_of_dvd_C_mul hmonicD (show (p : ℤ) ≠ 0 by omega)
    rw [C_eq_natCast, ← hFeq]
    exact hdvdD
  rcases hdvdF with ⟨Q, hQ⟩
  have hQmonic : Q.Monic := by
    have hlead : F.leadingCoeff =
        (X * (X + 1) * (X ^ 2 + X + 1) ^ m : Polynomial ℤ).leadingCoeff * Q.leadingCoeff := by
      rw [hQ, leadingCoeff_mul]
    rw [hFmonic.leadingCoeff, hmonicD.leadingCoeff, one_mul] at hlead
    exact hlead.symm
  refine ⟨Q, hQmonic, ?_⟩
  rw [hFeq, hQ]
  ring

/-- Lifting `ℤ[X]`-irreducibility of a monic residual Cauchy factor `Q` to `ℚ[X]`. -/
theorem irreducible_rat_of_monic_int (p : ℕ) (hp : p.Prime) (Q : Polynomial ℤ)
    (hQmonic : Q.Monic) (hQirred : Irreducible Q)
    (hfac : ((X + 1) ^ p - X ^ p - 1 : Polynomial ℤ) =
      (p : Polynomial ℤ) * X * (X + 1) *
        (X ^ 2 + X + 1) ^ OMA.S_arxiv_2510_00020.cyclotomicMultiplicity p * Q) :
    ∃ E : Polynomial ℚ, Irreducible E ∧
      (X + 1) ^ p - X ^ p - 1 =
        X * (X + 1) *
          (X ^ 2 + X + 1) ^ OMA.S_arxiv_2510_00020.cyclotomicMultiplicity p * E := by
  have hQrat : Irreducible (Q.map (Int.castRingHom ℚ)) := by
    have hprim : Q.IsPrimitive := hQmonic.isPrimitive
    have hirr := (IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hprim).mp hQirred
    simpa [Int.castRingHom] using hirr
  have hpne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpunit : IsUnit (C (p : ℚ) : Polynomial ℚ) := isUnit_C.mpr (IsUnit.mk0 (p : ℚ) hpne)
  have hEirred : Irreducible ((p : Polynomial ℚ) * Q.map (Int.castRingHom ℚ)) := by
    rw [← C_eq_natCast]
    exact (associated_unit_mul_left (Q.map (Int.castRingHom ℚ)) (C (p : ℚ)) hpunit).symm.irreducible
      hQrat
  refine ⟨(p : Polynomial ℚ) * Q.map (Int.castRingHom ℚ), hEirred, ?_⟩
  have hmap := congrArg (Polynomial.map (Int.castRingHom ℚ)) hfac
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_natCast] at hmap
  rw [hmap]
  ring

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → p ≤ 31 →
    ∀ Q : Polynomial ℤ, Q.Monic →
      ((Polynomial.X + 1) ^ p - Polynomial.X ^ p - 1 : Polynomial ℤ) =
        (p : Polynomial ℤ) * Polynomial.X * (Polynomial.X + 1) *
          (Polynomial.X ^ 2 + Polynomial.X + 1) ^
            OMA.S_arxiv_2510_00020.cyclotomicMultiplicity p * Q →
      Irreducible Q

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 37 ≤ p →
    ∀ Q : Polynomial ℤ, Q.Monic →
      ((Polynomial.X + 1) ^ p - Polynomial.X ^ p - 1 : Polynomial ℤ) =
        (p : Polynomial ℤ) * Polynomial.X * (Polynomial.X + 1) *
          (Polynomial.X ^ 2 + Polynomial.X + 1) ^
            OMA.S_arxiv_2510_00020.cyclotomicMultiplicity p * Q →
      Irreducible Q

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2510_00020.main := by
  intro h1 h2 p hp hp11
  rcases cauchy_factor_int p hp hp11 with ⟨Q, hQmonic, hfac⟩
  have hQirred : Irreducible Q := by
    by_cases hle : p ≤ 31
    · exact h1 p hp hp11 hle Q hQmonic hfac
    · have hp37 : 37 ≤ p := by
        by_contra hlt
        interval_cases p <;> norm_num at hp
      exact h2 p hp hp37 Q hQmonic hfac
  exact irreducible_rat_of_monic_int p hp Q hQmonic hQirred hfac

end OMA.R_arxiv_2510_00020_R1
