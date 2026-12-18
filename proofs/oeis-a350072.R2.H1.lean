import OMAReductions.R_oeis_a350072_R2

namespace OMA_Core

open Finset Polynomial

private lemma geom_sum_mul_pow_sub_one {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    (x - 1) * ∑ j ∈ range k, x ^ j = x ^ k - 1 := by
  simpa [mul_comm] using geom_sum_mul x k

/-- Lemma 1a: For `0 < s`, `2 ≤ k`, `r = s * k`, the cyclotomic polynomial `Φ_r` divides
`∑ j < k, (X^s)^j` in `ℤ[X]`. -/
lemma cyclotomic_dvd_geom_sum_poly {s k : ℕ} (hs : 0 < s) (hk : 2 ≤ k) :
    cyclotomic (s * k) ℤ ∣ ∑ j ∈ range k, ((X : ℤ[X]) ^ s) ^ j := by
  let r := s * k
  have hr : 0 < r := Nat.mul_pos hs (by omega)
  have hprod_r : ∏ d ∈ r.divisors, cyclotomic d ℤ = X ^ r - 1 :=
    prod_cyclotomic_eq_X_pow_sub_one hr ℤ
  have hprod_s : ∏ d ∈ s.divisors, cyclotomic d ℤ = X ^ s - 1 :=
    prod_cyclotomic_eq_X_pow_sub_one hs ℤ
  have hsub : s.divisors = r.divisors.filter (fun d => d ∣ s) := by
    ext d
    simp only [Nat.mem_divisors, mem_filter]
    constructor
    · rintro ⟨hds, hs0⟩
      exact ⟨⟨dvd_mul_of_dvd_left hds k, hr.ne'⟩, hds⟩
    · rintro ⟨⟨_, _⟩, hds⟩
      exact ⟨hds, hs.ne'⟩
  have hpart : ∏ d ∈ r.divisors, cyclotomic d ℤ =
      (∏ d ∈ r.divisors.filter (fun d => d ∣ s), cyclotomic d ℤ) *
        ∏ d ∈ r.divisors.filter (fun d => ¬ d ∣ s), cyclotomic d ℤ :=
    (prod_filter_mul_prod_filter_not r.divisors (fun d => d ∣ s) (fun d => cyclotomic d ℤ)).symm
  have hfac : (X ^ s - 1) * ∑ j ∈ range k, ((X : ℤ[X]) ^ s) ^ j = X ^ r - 1 := by
    rw [geom_sum_mul_pow_sub_one, ← pow_mul]
  have hfac2 : (X ^ s - 1) * ∑ j ∈ range k, ((X : ℤ[X]) ^ s) ^ j =
      (X ^ s - 1) * ∏ d ∈ r.divisors.filter (fun d => ¬ d ∣ s), cyclotomic d ℤ := by
    rw [hfac, ← hprod_r, hpart, ← hsub, hprod_s]
  have hne : (X : ℤ[X]) ^ s - 1 ≠ 0 := by
    intro h0
    have hcoeff : coeff ((X : ℤ[X]) ^ s - 1) s = coeff (0 : ℤ[X]) s := congrArg (fun p => coeff p s) h0
    simp only [coeff_sub, coeff_X_pow, if_pos rfl, coeff_one, if_neg hs.ne', coeff_zero] at hcoeff
    norm_num at hcoeff
  have hsum_eq : ∑ j ∈ range k, ((X : ℤ[X]) ^ s) ^ j =
      ∏ d ∈ r.divisors.filter (fun d => ¬ d ∣ s), cyclotomic d ℤ :=
    mul_left_cancel₀ hne hfac2
  rw [hsum_eq]
  refine dvd_prod_of_mem (fun d => cyclotomic d ℤ) ?_
  simp only [mem_filter, Nat.mem_divisors]
  refine ⟨⟨dvd_rfl, hr.ne'⟩, ?_⟩
  intro hdiv
  have hle : r ≤ s := Nat.le_of_dvd hs hdiv
  have hlt : s < s * k := lt_mul_of_one_lt_right hs (by omega)
  omega

/-- Lemma 1b: Evaluating `Φ_r` at `p : ℤ` yields `N := natAbs (Φ_r(p)) ∣ ∑ j < r, p^j` and
`Φ_r(p) ∣ p^r - 1`. -/
lemma natAbs_cyclotomic_dvd_geom_sum {p r : ℕ} (hr : 2 ≤ r) :
    (eval (p : ℤ) (cyclotomic r ℤ)).natAbs ∣ ∑ j ∈ range r, p ^ j := by
  have hdvd : eval (p : ℤ) (cyclotomic r ℤ) ∣ ∑ j ∈ range r, (p : ℤ) ^ j := by
    have hpoly := cyclotomic_dvd_geom_sum_poly (s := 1) (k := r) Nat.one_pos hr
    rw [one_mul] at hpoly
    have heval := eval_dvd (x := (p : ℤ)) hpoly
    simpa [eval_finset_sum, eval_pow, eval_X] using heval
  have hcast : ((∑ j ∈ range r, p ^ j : ℕ) : ℤ) = ∑ j ∈ range r, (p : ℤ) ^ j := by
    push_cast; rfl
  rw [← hcast] at hdvd
  exact Int.natAbs_dvd_natAbs.mpr hdvd

lemma cyclotomic_eval_dvd_geom_sum_split {p s k : ℕ} (hs : 0 < s) (hk : 2 ≤ k) :
    eval (p : ℤ) (cyclotomic (s * k) ℤ) ∣ ∑ j ∈ range k, ((p : ℤ) ^ s) ^ j := by
  have hpoly := cyclotomic_dvd_geom_sum_poly hs hk
  have heval := eval_dvd (x := (p : ℤ)) hpoly
  simpa [eval_finset_sum, eval_pow, eval_X] using heval

lemma cyclotomic_eval_dvd_pow_sub_one {p r : ℕ} (hr : 2 ≤ r) :
    eval (p : ℤ) (cyclotomic r ℤ) ∣ (p : ℤ) ^ r - 1 := by
  have h1 := cyclotomic_eval_dvd_geom_sum_split (p := p) (s := 1) (k := r) Nat.one_pos hr
  rw [one_mul] at h1
  have h2 : (∑ j ∈ range r, ((p : ℤ) ^ 1) ^ j) * ((p : ℤ) - 1) = (p : ℤ) ^ r - 1 := by
    simp only [pow_one]
    rw [mul_comm]
    exact geom_sum_mul_pow_sub_one (p : ℤ) r
  exact dvd_trans h1 ⟨(p : ℤ) - 1, h2.symm⟩

/-- Lemma 2 (via Mathlib `Cyclotomic.Eval`): for `n ≥ 2` and `x ≥ 2`,
`(x - 1)^φ(n) < natAbs (Φ_n(x)) ≤ (x + 1)^φ(n)`. -/
lemma cyclotomic_eval_bounds {n x : ℕ} (hn : 1 < n) (hx : 2 ≤ x) :
    (x - 1) ^ n.totient ≤ (eval (x : ℤ) (cyclotomic n ℤ)).natAbs ∧
      (eval (x : ℤ) (cyclotomic n ℤ)).natAbs ≤ (x + 1) ^ n.totient := by
  have hlo : (x - 1) ^ n.totient ≤ (eval (x : ℤ) (cyclotomic n ℤ)).natAbs :=
    (sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn (by omega)).le
  have hhi_real : eval (x : ℝ) (cyclotomic n ℝ) ≤ ((x : ℝ) + 1) ^ n.totient :=
    cyclotomic_eval_le_add_one_pow_totient (by exact_mod_cast (by omega : 1 < x)) n
  have hnonneg : (0 : ℤ) ≤ eval (x : ℤ) (cyclotomic n ℤ) :=
    (cyclotomic_pos_and_nonneg n (x : ℤ)).2 (by exact_mod_cast (by omega : 1 ≤ x))
  have heval_cast : eval (x : ℝ) (cyclotomic n ℝ) = ((eval (x : ℤ) (cyclotomic n ℤ) : ℤ) : ℝ) := by
    have h := cyclotomic.eval_apply (x : ℤ) n (algebraMap ℤ ℝ)
    simpa using h
  have hnat_cast : ((eval (x : ℤ) (cyclotomic n ℤ)).natAbs : ℝ) = eval (x : ℝ) (cyclotomic n ℝ) := by
    have hnatZ : ((eval (x : ℤ) (cyclotomic n ℤ)).natAbs : ℤ) = eval (x : ℤ) (cyclotomic n ℤ) :=
      Int.natAbs_of_nonneg hnonneg
    rw [heval_cast, ← hnatZ]
    simp
  have hhiR : ((eval (x : ℤ) (cyclotomic n ℤ)).natAbs : ℝ) ≤ (((x + 1) ^ n.totient : ℕ) : ℝ) := by
    rw [hnat_cast]
    simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hhi_real
  exact ⟨hlo, by exact_mod_cast hhiR⟩

private lemma lt_two_pow_sub_one {q : ℕ} (hq : 3 ≤ q) : q < 2 ^ (q - 1) := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, hpow]
    omega

private lemma prime_pow_lt_two_pow_totient {q k : ℕ} (hq : 3 ≤ q) (hk : 1 ≤ k) :
    q ^ k < 2 ^ (q ^ (k - 1) * (q - 1)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simpa using lt_two_pow_sub_one hq
  | succ m hm ih =>
    have hq_pos : 0 < q := by omega
    have hm1 : m + 1 ≤ q * m := by nlinarith
    have hpow1 : q ^ (m + 1) ≤ q ^ (q * m) := Nat.pow_le_pow_right hq_pos hm1
    have hpow2 : (q ^ m) ^ q < (2 ^ (q ^ (m - 1) * (q - 1))) ^ q :=
      Nat.pow_lt_pow_left ih (by omega)
    have hpow_eq1 : q ^ (q * m) = (q ^ m) ^ q := by rw [Nat.mul_comm, pow_mul]
    have hpow_eq2 : (2 ^ (q ^ (m - 1) * (q - 1))) ^ q = 2 ^ (q ^ m * (q - 1)) := by
      rw [← pow_mul]
      congr 1
      have hsub : q ^ m = q ^ (m - 1) * q := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
      rw [hsub]
      ring
    simp only [Nat.add_sub_cancel]
    omega

/-- Lemma 3: For every odd `m ≥ 1`, `m < 2 ^ φ(m)`. -/
lemma odd_lt_two_pow_totient (m : ℕ) (hm : 1 ≤ m) (hm_odd : Odd m) : m < 2 ^ m.totient := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_lt_of_le hm with rfl | hm1
    · norm_num
    · have hm_ge3 : 3 ≤ m := by
        rcases hm_odd with ⟨u, hu⟩
        omega
      let q := m.minFac
      have hq_prime : q.Prime := Nat.minFac_prime (by omega)
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      have hq_odd : Odd q := hm_odd.of_dvd_nat hq_dvd
      have hq_ge3 : 3 ≤ q := by
        rcases hq_odd with ⟨u, hu⟩
        have := hq_prime.two_le
        omega
      obtain ⟨k, t, hqt_ndvd, hmt⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) q hq_prime.one_lt.ne'
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        rw [hk_eq, pow_zero, one_mul] at hmt
        exact hqt_ndvd (hmt ▸ hq_dvd)
      have ht_odd : Odd t := hm_odd.of_dvd_nat ⟨q ^ k, by rw [hmt, mul_comm]⟩
      have ht_pos : 1 ≤ t := by
        by_contra ht0
        have : t = 0 := by omega
        rw [this, mul_zero] at hmt
        omega
      have hcop : Nat.Coprime (q ^ k) t :=
        Nat.Coprime.pow_left k (hq_prime.coprime_iff_not_dvd.mpr hqt_ndvd)
      have htot : m.totient = (q ^ k).totient * t.totient := by
        rw [hmt]
        exact Nat.totient_mul hcop
      have htot_q : (q ^ k).totient = q ^ (k - 1) * (q - 1) := by
        rw [Nat.totient_prime_pow hq_prime (by omega : 0 < k)]
      have hq_pow_lt : q ^ k < 2 ^ (q ^ k).totient := by
        rw [htot_q]
        exact prime_pow_lt_two_pow_totient hq_ge3 hk1
      rcases eq_or_lt_of_le ht_pos with rfl | ht1
      · rw [mul_one] at hmt
        rw [hmt]
        exact hq_pow_lt
      · have ht_lt_m : t < m := by
          have hq_pow_ge3 : 3 ≤ q ^ k := by
            have := Nat.le_self_pow (by omega : k ≠ 0) q
            omega
          rw [hmt]
          nlinarith
        have ht_lt : t < 2 ^ t.totient := ih t ht_lt_m ht_pos ht_odd
        have htot_q_ge2 : 2 ≤ (q ^ k).totient := by
          rw [htot_q]
          have : 1 ≤ q ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
          have hqsub : 2 ≤ q - 1 := by omega
          nlinarith
        have htot_t_ge2 : 2 ≤ t.totient := by
          have htp : ∃ r, r.Prime ∧ r ∣ t := Nat.exists_prime_and_dvd (by omega)
          rcases htp with ⟨r, hrp, hrd⟩
          have hro : Odd r := ht_odd.of_dvd_nat hrd
          have hr3 : 3 ≤ r := by
            rcases hro with ⟨u, hu⟩
            have := hrp.two_le
            omega
          have hdiv_tot : r - 1 ∣ t.totient := by
            rw [← Nat.totient_prime hrp]
            exact Nat.totient_dvd_of_dvd hrd
          have htot_pos : 0 < t.totient := Nat.totient_pos.2 (by omega)
          have := Nat.le_of_dvd htot_pos hdiv_tot
          omega
        have hadd_mul : (q ^ k).totient + t.totient ≤ (q ^ k).totient * t.totient := by nlinarith
        calc
          m = q ^ k * t := hmt
          _ < q ^ k * 2 ^ t.totient := Nat.mul_lt_mul_of_pos_left ht_lt (by positivity)
          _ < 2 ^ (q ^ k).totient * 2 ^ t.totient := Nat.mul_lt_mul_of_pos_right hq_pow_lt (by positivity)
          _ = 2 ^ ((q ^ k).totient + t.totient) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ ((q ^ k).totient * t.totient) := Nat.pow_le_pow_right (by omega) hadd_mul
          _ = 2 ^ m.totient := by rw [htot]

private lemma two_mul_le_two_pow_sub_one {q : ℕ} (hq : 3 ≤ q) : 2 * q ≤ 2 ^ q - 1 := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

private lemma six_mul_lt_two_pow_sub_one {q : ℕ} (hq : 5 ≤ q) : 6 * q < 2 ^ q - 1 := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

/-- Lemma 4: For all `p ≥ 2` and odd `r ≥ 3`, `r < natAbs (Φ_r(p))`. -/
lemma lt_natAbs_cyclotomic {p r : ℕ} (hp : 2 ≤ p) (hr : 3 ≤ r) (hr_odd : Odd r) :
    r < (eval (p : ℤ) (cyclotomic r ℤ)).natAbs := by
  by_cases hp3 : 3 ≤ p
  · have hlt : r < 2 ^ r.totient := odd_lt_two_pow_totient r (by omega) hr_odd
    have hpow : 2 ^ r.totient ≤ (p - 1) ^ r.totient := Nat.pow_le_pow_left (by omega) _
    have hbd := (cyclotomic_eval_bounds (n := r) (x := p) (by omega) (by omega : 2 ≤ p)).1
    omega
  · have hp2 : p = 2 := by omega
    subst hp2
    by_cases hpr : r.Prime
    · have : Fact r.Prime := ⟨hpr⟩
      have hcyc : cyclotomic r ℤ = ∑ i ∈ range r, (X : ℤ[X]) ^ i := cyclotomic_prime ℤ r
      have heval : eval (2 : ℤ) (cyclotomic r ℤ) = ∑ i ∈ range r, (2 : ℤ) ^ i := by
        rw [hcyc]; simp [eval_finsetSum]
      have hgeom : (2 : ℤ) ^ r - 1 = ∑ i ∈ range r, (2 : ℤ) ^ i := by
        have h := geom_sum_mul_pow_sub_one (2 : ℤ) r
        have h1 : (2 : ℤ) - 1 = 1 := by norm_num
        rw [h1, one_mul] at h
        exact h.symm
      have hnatAbs : (eval (2 : ℤ) (cyclotomic r ℤ)).natAbs = 2 ^ r - 1 := by
        have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ r - 1 := by
          have : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have hsub : ((eval (2 : ℤ) (cyclotomic r ℤ)).natAbs : ℤ) = (2 : ℤ) ^ r - 1 := by
          rw [heval, ← hgeom]
          exact Int.natAbs_of_nonneg hpos
        have h2ge1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
        have hcast : ((eval (2 : ℤ) (cyclotomic r ℤ)).natAbs : ℤ) = ((2 ^ r - 1 : ℕ) : ℤ) := by
          rw [hsub, Nat.cast_sub h2ge1]
          push_cast; rfl
        exact Int.ofNat.inj hcast
      have h2r_le : 2 * r ≤ 2 ^ r - 1 := two_mul_le_two_pow_sub_one hr
      have hnatAbs' : (eval ((2 : ℕ) : ℤ) (cyclotomic r ℤ)).natAbs = 2 ^ r - 1 := by
        simpa using hnatAbs
      rw [hnatAbs']
      omega
    · by_cases hsf : Squarefree r
      · have hsf_p := Nat.squarefree_iff_prime_squarefree.mp hsf
        let q₁ := r.minFac
        have hq₁_prime : q₁.Prime := Nat.minFac_prime (by omega)
        have hq₁_dvd : q₁ ∣ r := Nat.minFac_dvd r
        have hq₁_odd : Odd q₁ := hr_odd.of_dvd_nat hq₁_dvd
        have hq₁_ge3 : 3 ≤ q₁ := by
          rcases hq₁_odd with ⟨u, hu⟩
          have := hq₁_prime.two_le
          omega
        have hq₁_lt_r : q₁ < r := by
          rcases eq_or_lt_of_le (Nat.le_of_dvd (by omega) hq₁_dvd) with heq | hlt
          · exact False.elim (hpr (heq ▸ hq₁_prime))
          · exact hlt
        obtain ⟨k, hk⟩ := hq₁_dvd
        have hq₁_dvd' : q₁ ∣ r := ⟨k, hk⟩
        have hk_gt1 : 1 < k := by
          by_contra hk1
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl <;> omega
        have hk_ndvd_q₁ : ¬ q₁ ∣ k := by
          intro hdiv
          have hsq : q₁ * q₁ ∣ r := by
            rw [hk]
            exact mul_dvd_mul_left q₁ hdiv
          exact hsf_p q₁ hq₁_prime hsq
        let q := k.minFac
        have hq_prime : q.Prime := Nat.minFac_prime (by omega)
        have hq_dvd_k : q ∣ k := Nat.minFac_dvd k
        have hq_dvd_r : q ∣ r := dvd_trans hq_dvd_k ⟨q₁, by rw [hk, mul_comm]⟩
        have hq_ne_q₁ : q ≠ q₁ := by
          intro heq
          exact hk_ndvd_q₁ (heq ▸ hq_dvd_k)
        have hq_ge_q₁ : q₁ ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_r
        have hq_odd : Odd q := hr_odd.of_dvd_nat hq_dvd_r
        have hq_ge5 : 5 ≤ q := by
          rcases hq_odd with ⟨u, hu⟩
          omega
        let m := r / q
        have hr_eq : r = m * q := (Nat.div_mul_cancel hq_dvd_r).symm
        have hq_ndvd_m : ¬ q ∣ m := by
          intro hdiv
          have hsq : q * q ∣ r := by
            rw [hr_eq]
            exact mul_dvd_mul_right hdiv q
          exact hsf_p q hq_prime hsq
        have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd_r) hq_prime.pos
        have hm_odd : Odd m := hr_odd.of_dvd_nat ⟨q, hr_eq⟩
        have hq₁_dvd_m : q₁ ∣ m := by
          have : q₁ ∣ m * q := hr_eq ▸ hq₁_dvd'
          exact (hq₁_prime.dvd_mul.1 this).resolve_right fun h => hq_ne_q₁ ((Nat.prime_dvd_prime_iff_eq hq₁_prime hq_prime).1 h).symm
        have hm_ge3 : 3 ≤ m := by
          have := Nat.le_of_dvd hm_pos hq₁_dvd_m
          omega
        have hm_lt : m < 2 ^ m.totient := odd_lt_two_pow_totient m hm_pos hm_odd
        have hm_tot2 : 2 ≤ m.totient := by
          have : q₁ - 1 ∣ m.totient := by
            rw [← Nat.totient_prime hq₁_prime]
            exact Nat.totient_dvd_of_dvd hq₁_dvd_m
          have hpos := Nat.totient_pos.2 hm_pos
          have := Nat.le_of_dvd hpos this
          omega
        have hexp : expand ℤ q (cyclotomic m ℤ) = cyclotomic (m * q) ℤ * cyclotomic m ℤ :=
          cyclotomic_expand_eq_cyclotomic_mul hq_prime hq_ndvd_m ℤ
        have heval_eq : eval ((2 : ℤ) ^ q) (cyclotomic m ℤ) =
            eval (2 : ℤ) (cyclotomic r ℤ) * eval (2 : ℤ) (cyclotomic m ℤ) := by
          have hl : eval (2 : ℤ) (expand ℤ q (cyclotomic m ℤ)) =
              eval ((2 : ℤ) ^ q) (cyclotomic m ℤ) := expand_eval q (cyclotomic m ℤ) (2 : ℤ)
          have hr_eval : eval (2 : ℤ) (expand ℤ q (cyclotomic m ℤ)) =
              eval (2 : ℤ) (cyclotomic r ℤ) * eval (2 : ℤ) (cyclotomic m ℤ) := by
            rw [hexp, eval_mul, ← hr_eq]
          exact hl.symm.trans hr_eval
        have hnat_eq : (eval ((2 : ℤ) ^ q) (cyclotomic m ℤ)).natAbs =
            (eval (2 : ℤ) (cyclotomic r ℤ)).natAbs * (eval (2 : ℤ) (cyclotomic m ℤ)).natAbs := by
          rw [heval_eq, Int.natAbs_mul]
        have hbd_big := (cyclotomic_eval_bounds (n := m) (x := 2 ^ q) (by omega) (by
          have : 2 ^ 5 ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq_ge5
          omega)).1
        have hbd_small := (cyclotomic_eval_bounds (n := m) (x := 2) (by omega) le_rfl).2
        have h6q : 6 * q < 2 ^ q - 1 := six_mul_lt_two_pow_sub_one hq_ge5
        have hpow_strict : (6 * q) ^ m.totient < (2 ^ q - 1) ^ m.totient :=
          Nat.pow_lt_pow_left h6q (by omega)
        have h6q_split : (6 * q) ^ m.totient = 3 ^ m.totient * 2 ^ m.totient * q ^ m.totient := by
          rw [show 6 * q = 3 * 2 * q by ring, mul_pow, mul_pow]
        have hq_pow : q < q ^ m.totient := by
          calc
            q = q ^ 1 := (pow_one q).symm
            _ < q ^ m.totient := Nat.pow_lt_pow_right (by omega) hm_tot2
        have h3_pos : 0 < 3 ^ m.totient := pow_pos (by omega) _
        have hprod1 : 3 ^ m.totient * r < (2 ^ q - 1) ^ m.totient := by
          have hr_lt_mid : r < 2 ^ m.totient * q ^ m.totient := by
            calc
              r = m * q := hr_eq
              _ ≤ 2 ^ m.totient * q := Nat.mul_le_mul_right q hm_lt.le
              _ < 2 ^ m.totient * q ^ m.totient := Nat.mul_lt_mul_of_pos_left hq_pow (by positivity)
          calc
            3 ^ m.totient * r
                < 3 ^ m.totient * (2 ^ m.totient * q ^ m.totient) :=
                  Nat.mul_lt_mul_of_pos_left hr_lt_mid h3_pos
            _ = (6 * q) ^ m.totient := by rw [h6q_split]; ring
            _ < (2 ^ q - 1) ^ m.totient := hpow_strict
        have hchain1 : (2 ^ q - 1) ^ m.totient ≤ (eval (2 : ℤ) (cyclotomic r ℤ)).natAbs * 3 ^ m.totient := by
          calc
            (2 ^ q - 1) ^ m.totient ≤ (eval ((2 : ℤ) ^ q) (cyclotomic m ℤ)).natAbs := hbd_big
            _ = (eval (2 : ℤ) (cyclotomic r ℤ)).natAbs * (eval (2 : ℤ) (cyclotomic m ℤ)).natAbs := hnat_eq
            _ ≤ (eval (2 : ℤ) (cyclotomic r ℤ)).natAbs * 3 ^ m.totient :=
                  Nat.mul_le_mul_left _ (by simpa using hbd_small)
        have hlt_mul : r * 3 ^ m.totient < (eval (2 : ℤ) (cyclotomic r ℤ)).natAbs * 3 ^ m.totient := by
          linarith [hprod1, hchain1]
        exact Nat.lt_of_mul_lt_mul_right hlt_mul
      · rw [Nat.squarefree_iff_prime_squarefree] at hsf
        push Not at hsf
        rcases hsf with ⟨q, hq_prime, hsq_dvd⟩
        have hq_odd : Odd q := hr_odd.of_dvd_nat (dvd_trans ⟨q, rfl⟩ hsq_dvd)
        have hq_ge3 : 3 ≤ q := by
          rcases hq_odd with ⟨u, hu⟩
          have := hq_prime.two_le
          omega
        rcases hsq_dvd with ⟨t, ht⟩
        let s := q * t
        have hr_eq : r = s * q := by rw [ht]; ring
        have hqs_dvd : q ∣ s := ⟨t, rfl⟩
        have hs_odd : Odd s := hr_odd.of_dvd_nat ⟨q, hr_eq⟩
        have hs_pos : 0 < s := by
          by_contra hs0
          have : s = 0 := by omega
          rw [this, zero_mul] at hr_eq
          omega
        have hs_ge3 : 3 ≤ s := by
          have : q ≤ s := Nat.le_of_dvd hs_pos hqs_dvd
          omega
        have hs_lt : s < 2 ^ s.totient := odd_lt_two_pow_totient s hs_pos hs_odd
        have hs_tot2 : 2 ≤ s.totient := by
          have : q - 1 ∣ s.totient := by
            rw [← Nat.totient_prime hq_prime]
            exact Nat.totient_dvd_of_dvd hqs_dvd
          have hpos := Nat.totient_pos.2 hs_pos
          have := Nat.le_of_dvd hpos this
          omega
        have hexp : expand ℤ q (cyclotomic s ℤ) = cyclotomic (s * q) ℤ :=
          cyclotomic_expand_eq_cyclotomic hq_prime hqs_dvd ℤ
        have heval_eq : eval ((2 : ℤ) ^ q) (cyclotomic s ℤ) = eval (2 : ℤ) (cyclotomic r ℤ) := by
          have := congrArg (eval (2 : ℤ)) hexp
          rw [expand_eval q (cyclotomic s ℤ) (2 : ℤ), ← hr_eq] at this
          exact this
        have hbd := (cyclotomic_eval_bounds (n := s) (x := 2 ^ q) (by omega) (by
          have : 2 ^ 3 ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq_ge3
          omega)).1
        have heval_eq' : eval ((2 ^ q : ℕ) : ℤ) (cyclotomic s ℤ) = eval (2 : ℤ) (cyclotomic r ℤ) := by
          simpa using heval_eq
        rw [heval_eq'] at hbd
        have h2q := two_mul_le_two_pow_sub_one hq_ge3
        have hpow_le : (2 * q) ^ s.totient ≤ (2 ^ q - 1) ^ s.totient :=
          Nat.pow_le_pow_left h2q _
        have hsplit : (2 * q) ^ s.totient = 2 ^ s.totient * q ^ s.totient := mul_pow 2 q s.totient
        have hq_pow : q < q ^ s.totient := by
          calc
            q = q ^ 1 := (pow_one q).symm
            _ < q ^ s.totient := Nat.pow_lt_pow_right (by omega) hs_tot2
        have hr_lt : r < 2 ^ s.totient * q ^ s.totient := by
          calc
            r = s * q := hr_eq
            _ ≤ 2 ^ s.totient * q := Nat.mul_le_mul_right q hs_lt.le
            _ < 2 ^ s.totient * q ^ s.totient := Nat.mul_lt_mul_of_pos_left hq_pow (by positivity)
        calc
          r < 2 ^ s.totient * q ^ s.totient := hr_lt
          _ = (2 * q) ^ s.totient := hsplit.symm
          _ ≤ (2 ^ q - 1) ^ s.totient := hpow_le
          _ ≤ (eval (2 : ℤ) (cyclotomic r ℤ)).natAbs := hbd

private lemma two_mul_sum_range (n : ℕ) :
    2 * ∑ j ∈ range n, (j : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Lemma 5: Odd-prime LTE modulo `q^2`: if `q` is an odd prime and `q ∣ a - 1`, then
`¬ q^2 ∣ ∑ j < q, a^j` in `ℤ`. -/
lemma lte_geom_sum_not_dvd_sq {q : ℕ} (hq : q.Prime) (hq_odd : Odd q) {a : ℤ}
    (ha : (q : ℤ) ∣ a - 1) :
    ¬ ((q : ℤ) ^ 2 ∣ ∑ j ∈ range q, a ^ j) := by
  rcases ha with ⟨t, ht⟩
  have ha_eq : a = 1 + (q : ℤ) * t := by linarith
  have hpow : ∀ j : ℕ, (q : ℤ) ^ 2 ∣ a ^ j - (1 + (j : ℤ) * (q : ℤ) * t) := by
    intro j
    induction j with
    | zero => simp
    | succ k ih =>
      rcases ih with ⟨m, hm⟩
      refine ⟨a * m + (k : ℤ) * t ^ 2, ?_⟩
      have hk : a ^ k = 1 + (k : ℤ) * (q : ℤ) * t + (q : ℤ) ^ 2 * m := by linarith
      rw [pow_succ', hk, ha_eq]
      push_cast
      ring
  have hsum_dvd : (q : ℤ) ^ 2 ∣ (∑ j ∈ range q, a ^ j) - ∑ j ∈ range q, (1 + (j : ℤ) * (q : ℤ) * t) := by
    rw [← sum_sub_distrib]
    exact Finset.dvd_sum fun j _ => hpow j
  rcases hq_odd with ⟨u, hu⟩
  have hsum_j : ∑ j ∈ range q, (j : ℤ) = (u : ℤ) * (q : ℤ) := by
    have h2 := two_mul_sum_range q
    have hqZ : (q : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hu
    have h3 : (q : ℤ) * ((q : ℤ) - 1) = 2 * ((u : ℤ) * (q : ℤ)) := by
      conv_lhs => rhs; rw [hqZ]
      ring
    linarith
  have hlin_sum : ∑ j ∈ range q, (1 + (j : ℤ) * (q : ℤ) * t) = (q : ℤ) + (t * (u : ℤ)) * (q : ℤ) ^ 2 := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    have hpull : ∑ j ∈ range q, (j : ℤ) * (q : ℤ) * t = (∑ j ∈ range q, (j : ℤ)) * ((q : ℤ) * t) := by
      rw [sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull, hsum_j]
    ring
  intro hbad
  have hdiff := dvd_sub hbad hsum_dvd
  have hq2_dvd_q : (q : ℤ) ^ 2 ∣ (q : ℤ) := by
    have hsub : (∑ j ∈ range q, a ^ j) - ((∑ j ∈ range q, a ^ j) - ∑ j ∈ range q, (1 + (j : ℤ) * (q : ℤ) * t)) =
        (q : ℤ) + (t * (u : ℤ)) * (q : ℤ) ^ 2 := by
      rw [sub_sub_cancel, hlin_sum]
    have hd1 : (q : ℤ) ^ 2 ∣ (q : ℤ) + (t * (u : ℤ)) * (q : ℤ) ^ 2 := hsub ▸ hdiff
    have hd2 : (q : ℤ) ^ 2 ∣ (t * (u : ℤ)) * (q : ℤ) ^ 2 := ⟨t * (u : ℤ), by ring⟩
    simpa using dvd_sub hd1 hd2
  have hnat : q ^ 2 ∣ q := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hq2_dvd_q
  have := Nat.le_of_dvd hq.pos hnat
  have := hq.two_le
  nlinarith

/-- Theorem (Zsigmondy for odd exponents): for every prime `p` and odd `r > 1`, there exists
a prime `q ∣ ∑ j < r, p^j` with `orderOf (p : ZMod q) = r` and `r ∣ q - 1`. -/
theorem odd_zsigmondy :
    ∀ p r : ℕ, p.Prime → 1 < r → Odd r →
      ∃ q : ℕ, q.Prime ∧ q ∣ (∑ j ∈ range r, p ^ j) ∧
        orderOf (p : ZMod q) = r ∧ r ∣ q - 1 := by
  intro p r hp hr hr_odd
  have hr3 : 3 ≤ r := by
    rcases hr_odd with ⟨u, hu⟩
    omega
  let N := (eval (p : ℤ) (cyclotomic r ℤ)).natAbs
  have hN_gt : r < N := lt_natAbs_cyclotomic hp.two_le hr3 hr_odd
  have hN_dvd_sum : N ∣ ∑ j ∈ range r, p ^ j := natAbs_cyclotomic_dvd_geom_sum hr
  have hN_dvd_subZ : (N : ℤ) ∣ (p : ℤ) ^ r - 1 :=
    Int.natAbs_dvd.mpr (cyclotomic_eval_dvd_pow_sub_one hr)
  have hprop_dvd : ∀ q : ℕ, q.Prime → q ∣ N →
      orderOf (p : ZMod q) ∣ r ∧ orderOf (p : ZMod q) ∣ q - 1 ∧ 0 < orderOf (p : ZMod q) := by
    intro q hq hqN
    haveI : Fact q.Prime := ⟨hq⟩
    have hq_sub : (q : ℤ) ∣ (p : ℤ) ^ r - 1 := dvd_trans (Int.ofNat_dvd.mpr hqN) hN_dvd_subZ
    have hp_pow : (p : ZMod q) ^ r = 1 := by
      have hz : (((p : ℤ) ^ r - 1 : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hq_sub
      push_cast at hz
      exact sub_eq_zero.mp hz
    have hp_ne0 : (p : ZMod q) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega : r ≠ 0)] at hp_pow
      exact zero_ne_one hp_pow
    have hord_dvd_r : orderOf (p : ZMod q) ∣ r := orderOf_dvd_of_pow_eq_one hp_pow
    have hord_dvd_q1 : orderOf (p : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one hp_ne0
    have hord_pos : 0 < orderOf (p : ZMod q) := Nat.pos_of_dvd_of_pos hord_dvd_r (by omega)
    exact ⟨hord_dvd_r, hord_dvd_q1, hord_pos⟩
  have hnonprim_dvd_r : ∀ q : ℕ, q.Prime → q ∣ N → orderOf (p : ZMod q) < r → q ∣ r := by
    intro q hq hqN hord_lt
    haveI : Fact q.Prime := ⟨hq⟩
    obtain ⟨hord_dvd_r, _, hord_pos⟩ := hprop_dvd q hq hqN
    let d := orderOf (p : ZMod q)
    let k := r / d
    have hr_dk : r = d * k := (Nat.mul_div_cancel' hord_dvd_r).symm
    have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd (by omega) hord_dvd_r) hord_pos
    have hk_ne1 : k ≠ 1 := fun h => by
      have hd_eq : r = d := by rw [hr_dk, h, mul_one]
      exact hord_lt.ne hd_eq.symm
    have hk_ge2 : 2 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hk_pos hk_ne1.symm)
    have hsplit_dvd : eval (p : ℤ) (cyclotomic r ℤ) ∣ ∑ j ∈ range k, ((p : ℤ) ^ d) ^ j := by
      rw [hr_dk]
      exact cyclotomic_eval_dvd_geom_sum_split hord_pos hk_ge2
    have hN_abs : (N : ℤ) ∣ eval (p : ℤ) (cyclotomic r ℤ) := Int.natAbs_dvd.mpr dvd_rfl
    have hq_sum : (q : ℤ) ∣ ∑ j ∈ range k, ((p : ℤ) ^ d) ^ j :=
      dvd_trans (Int.ofNat_dvd.mpr hqN) (dvd_trans hN_abs hsplit_dvd)
    have hz : ((∑ j ∈ range k, ((p : ℤ) ^ d) ^ j : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hq_sum
    have hpd : (p : ZMod q) ^ d = 1 := pow_orderOf_eq_one _
    push_cast at hz
    simp only [hpd, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hz
    have hqk : q ∣ k := (ZMod.natCast_eq_zero_iff k q).1 hz
    exact dvd_trans hqk ⟨d, by rw [hr_dk, mul_comm]⟩
  have hunique_aux : ∀ q₁ q₂ : ℕ, q₁.Prime → q₂.Prime → q₁ ∣ N → q₂ ∣ N →
      orderOf (p : ZMod q₁) < r → orderOf (p : ZMod q₂) < r → q₁ < q₂ → False := by
    intro q₁ q₂ hq₁ hq₂ hq₁N hq₂N _ hlt₂ hlt
    have hq₂_dvd_r : q₂ ∣ r := hnonprim_dvd_r q₂ hq₂ hq₂N hlt₂
    let s := r / q₂
    have hr_sq₂ : r = s * q₂ := (Nat.div_mul_cancel hq₂_dvd_r).symm
    have hs_pos : 0 < s := Nat.div_pos (Nat.le_of_dvd (by omega) hq₂_dvd_r) hq₂.pos
    obtain ⟨hord₁_r, hord₁_q1, hord₁_pos⟩ := hprop_dvd q₁ hq₁ hq₁N
    have hq₁_two := hq₁.two_le
    have hord₁_le : orderOf (p : ZMod q₁) ≤ q₁ - 1 := Nat.le_of_dvd (by omega : 0 < q₁ - 1) hord₁_q1
    have hq₂_ndvd_ord₁ : ¬ q₂ ∣ orderOf (p : ZMod q₁) := fun hdiv => by
      have := Nat.le_of_dvd hord₁_pos hdiv
      omega
    have hcop₁ : Nat.Coprime (orderOf (p : ZMod q₁)) q₂ :=
      (hq₂.coprime_iff_not_dvd.mpr hq₂_ndvd_ord₁).symm
    have hord₁_s : orderOf (p : ZMod q₁) ∣ s := by
      have : orderOf (p : ZMod q₁) ∣ s * q₂ := hr_sq₂ ▸ hord₁_r
      exact hcop₁.dvd_of_dvd_mul_right this
    have hp₁_s : (p : ZMod q₁) ^ s = 1 :=
      orderOf_dvd_iff_pow_eq_one.1 hord₁_s
    have hsplit : eval (p : ℤ) (cyclotomic r ℤ) ∣ ∑ j ∈ range q₂, ((p : ℤ) ^ s) ^ j := by
      rw [hr_sq₂]
      exact cyclotomic_eval_dvd_geom_sum_split hs_pos hq₂.two_le
    have hN_abs : (N : ℤ) ∣ eval (p : ℤ) (cyclotomic r ℤ) := Int.natAbs_dvd.mpr dvd_rfl
    have hq₁_sum : (q₁ : ℤ) ∣ ∑ j ∈ range q₂, ((p : ℤ) ^ s) ^ j :=
      dvd_trans (Int.ofNat_dvd.mpr hq₁N) (dvd_trans hN_abs hsplit)
    haveI : Fact q₁.Prime := ⟨hq₁⟩
    have hz : ((∑ j ∈ range q₂, ((p : ℤ) ^ s) ^ j : ℤ) : ZMod q₁) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q₁).2 hq₁_sum
    push_cast at hz
    simp only [hp₁_s, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hz
    have hq₁_dvd_q₂ : q₁ ∣ q₂ := (ZMod.natCast_eq_zero_iff q₂ q₁).1 hz
    have := (Nat.prime_dvd_prime_iff_eq hq₁ hq₂).1 hq₁_dvd_q₂
    omega
  have hunique_nonprim : ∀ q₁ q₂ : ℕ, q₁.Prime → q₂.Prime → q₁ ∣ N → q₂ ∣ N →
      orderOf (p : ZMod q₁) < r → orderOf (p : ZMod q₂) < r → q₁ = q₂ := by
    intro q₁ q₂ hq₁ hq₂ hq₁N hq₂N hlt₁ hlt₂
    rcases lt_trichotomy q₁ q₂ with hlt | heq | hgt
    · exact False.elim (hunique_aux q₁ q₂ hq₁ hq₂ hq₁N hq₂N hlt₁ hlt₂ hlt)
    · exact heq
    · exact False.elim (hunique_aux q₂ q₁ hq₂ hq₁ hq₂N hq₁N hlt₂ hlt₁ hgt)
  have hsqfree_nonprim : ∀ q : ℕ, q.Prime → q ∣ N → orderOf (p : ZMod q) < r → ¬ q ^ 2 ∣ N := by
    intro q hq hqN hord_lt hsqN
    have hq_dvd_r : q ∣ r := hnonprim_dvd_r q hq hqN hord_lt
    have hq_odd : Odd q := hr_odd.of_dvd_nat hq_dvd_r
    let s := r / q
    have hr_sq : r = s * q := (Nat.div_mul_cancel hq_dvd_r).symm
    have hs_pos : 0 < s := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd_r) hq.pos
    obtain ⟨hord_r, hord_q1, hord_pos⟩ := hprop_dvd q hq hqN
    have hq_two := hq.two_le
    have hord_lt_q : orderOf (p : ZMod q) < q := by
      have := Nat.le_of_dvd (by omega : 0 < q - 1) hord_q1
      omega
    have hq_ndvd_ord : ¬ q ∣ orderOf (p : ZMod q) := fun hdiv => by
      have := Nat.le_of_dvd hord_pos hdiv
      omega
    have hcop : Nat.Coprime (orderOf (p : ZMod q)) q :=
      (hq.coprime_iff_not_dvd.mpr hq_ndvd_ord).symm
    have hord_s : orderOf (p : ZMod q) ∣ s := by
      have : orderOf (p : ZMod q) ∣ s * q := hr_sq ▸ hord_r
      exact hcop.dvd_of_dvd_mul_right this
    have hp_s : (p : ZMod q) ^ s = 1 := orderOf_dvd_iff_pow_eq_one.1 hord_s
    haveI : Fact q.Prime := ⟨hq⟩
    have hq_sub : (q : ℤ) ∣ (p : ℤ) ^ s - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hp_s, sub_self]
    have hsplit : eval (p : ℤ) (cyclotomic r ℤ) ∣ ∑ j ∈ range q, ((p : ℤ) ^ s) ^ j := by
      rw [hr_sq]
      exact cyclotomic_eval_dvd_geom_sum_split hs_pos hq.two_le
    have hq2_sum : (q : ℤ) ^ 2 ∣ ∑ j ∈ range q, ((p : ℤ) ^ s) ^ j := by
      have h1 : (q : ℤ) ^ 2 ∣ eval (p : ℤ) (cyclotomic r ℤ) := by
        have hz : ((q ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) := Int.ofNat_dvd.mpr hsqN
        have hN_abs : (N : ℤ) ∣ eval (p : ℤ) (cyclotomic r ℤ) := Int.natAbs_dvd.mpr dvd_rfl
        simpa [Nat.cast_pow] using dvd_trans hz hN_abs
      exact dvd_trans h1 hsplit
    exact lte_geom_sum_not_dvd_sq hq hq_odd hq_sub hq2_sum
  by_contra hnone
  push Not at hnone
  have hN_gt1 : 1 < N := by omega
  let q₀ := N.minFac
  have hq₀_prime : q₀.Prime := Nat.minFac_prime hN_gt1.ne'
  have hq₀_dvd : q₀ ∣ N := Nat.minFac_dvd N
  have hall_nonprim : ∀ q : ℕ, q.Prime → q ∣ N → orderOf (p : ZMod q) < r := by
    intro q hq hqN
    obtain ⟨hord_r, hord_q1, hord_pos⟩ := hprop_dvd q hq hqN
    have hle : orderOf (p : ZMod q) ≤ r := Nat.le_of_dvd (by omega) hord_r
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact False.elim (hnone q hq (dvd_trans hqN hN_dvd_sum) heq (heq ▸ hord_q1))
    · exact hlt
  have hq₀_nonprim : orderOf (p : ZMod q₀) < r := hall_nonprim q₀ hq₀_prime hq₀_dvd
  have hM_eq : N = q₀ * (N / q₀) := (Nat.mul_div_cancel' hq₀_dvd).symm
  have hM1 : N / q₀ = 1 := by
    by_contra hne1
    have hM_pos : 0 < N / q₀ := Nat.div_pos (Nat.le_of_dvd (by omega) hq₀_dvd) hq₀_prime.pos
    have hM_gt1 : 1 < N / q₀ := by omega
    let q' := (N / q₀).minFac
    have hq'_prime : q'.Prime := Nat.minFac_prime hM_gt1.ne'
    have hq'_dvd_M : q' ∣ N / q₀ := Nat.minFac_dvd _
    have hq'_dvd_N : q' ∣ N := dvd_trans hq'_dvd_M ⟨q₀, by rw [mul_comm, ← hM_eq]⟩
    have hq'_eq : q' = q₀ :=
      hunique_nonprim q' q₀ hq'_prime hq₀_prime hq'_dvd_N hq₀_dvd
        (hall_nonprim q' hq'_prime hq'_dvd_N) hq₀_nonprim
    have hsq : q₀ ^ 2 ∣ N := by
      rw [hM_eq, pow_two]
      exact mul_dvd_mul_left q₀ (hq'_eq ▸ hq'_dvd_M)
    exact hsqfree_nonprim q₀ hq₀_prime hq₀_dvd hq₀_nonprim hsq
  have hN_eq : N = q₀ := by rw [hM_eq, hM1, mul_one]
  have hq₀_dvd_r : q₀ ∣ r := hnonprim_dvd_r q₀ hq₀_prime hq₀_dvd hq₀_nonprim
  have hle_r : N ≤ r := by
    rw [hN_eq]
    exact Nat.le_of_dvd (by omega) hq₀_dvd_r
  omega

end OMA_Core

theorem OMA.solution : OMA.R_oeis_a350072_R2.H1 :=
  OMA_Core.odd_zsigmondy
