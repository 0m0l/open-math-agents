import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H1_R1

-- Reduction AgohGiuga.agoh_giuga.variants.giuga.R2.H1.R1.H1.R1.H1.R1 of step AgohGiuga.agoh_giuga.variants.giuga.R2.H1.R1.H1.R1.H1
-- Credit: @subham-n

/-!
# Reduction of Agoh-Giuga step R2.H1.R1.H1.R1.H1 (k = 2)

Splits `AgohGiuga.agoh_giuga.variants.giuga.R2.H1.R1.H1.R1.H1` into 4 strengthened subcases by:
1. Establishing the two-largest-prime cofactor package (`q = max P`, `p = max (P.erase q)`,
   `m = n / (p * q)`, `D = ∑ r ∈ m.primeFactors, m / r`, `A = m - D % m`,
   `L = m.primeFactors.lcm (fun r => (r - 1) / 2)`):
   `A * (p * q) + 1 = m * (p + q)`, `A % 12 = 5`, `17 ≤ A`, `D + A = 2 * m`,
   `2 * p < A ^ 2`, `2 * m < A ^ 3`, `7 * q < m`, `n < A ^ 8`, `m < A * p < 2 * m`,
   `10 ^ (P.card - 1) < n`, `12 * A * ((q - p) / 2) ^ 2 < m ^ 2`,
   `(A * p - m) * (A * q - m) = m ^ 2 - A`, `2 * L ∣ n - 1`, `2 ∣ L`, `¬ (3 ∣ L)`, `¬ (5 ∣ L)`,
   `(4397 : ℚ) / 750 < ∑ d ∈ L.divisors, (1 / (d : ℚ))`, and
   `(L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3))`.
2. Splitting `n % 900 = 705` into `n % 1800 = 705` vs `n % 1800 = 1605` (with `∀ r ∈ P, r % 8 ≠ 1`
   and `¬ (4 ∣ L)` in the `1605` branch), crossed with `p * q < 2 * m * L` (CRT uniqueness of `(p, q)`)
   vs `2 * m * L ≤ p * q` (`14 * L < p ∧ 28 * L < A ^ 2`).
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H1_R1_H1_R1

open scoped BigOperators

/- ## Section 1: Basic number-theoretic and chi_3 divisor-sum lemmas -/

private lemma prod_pf_of_sqf {n : ℕ} (hn : Squarefree n) (hn0 : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p = n := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hle : n.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one hn0).mp hn p
  have hpos : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd
    (Nat.prime_of_mem_primeFactors hp) hn0 (Nat.dvd_of_mem_primeFactors hp)
  have heq : n.factorization p = 1 := by omega
  simp [heq]

private lemma sum_div_eq_mul_add_one_loc {n k : ℕ} (hn0 : n ≠ 0)
    (hsum : ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) :
    ∑ p ∈ n.primeFactors, n / p = k * n + 1 := by
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hmul : ∑ p ∈ n.primeFactors, ((n / p : ℕ) : ℚ) = (k * n + 1 : ℕ) := by
    have h1 : (n : ℚ) * (∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ)) = (n : ℚ) * (k : ℚ) := by
      rw [hsum]
    rw [mul_sub, Finset.mul_sum, mul_one_div_cancel hnQ] at h1
    have h2 : ∑ p ∈ n.primeFactors, (n : ℚ) * (1 / (p : ℚ)) =
        ∑ p ∈ n.primeFactors, ((n / p : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      rw [mul_one_div, Nat.cast_div hdvd hp0]
    rw [h2] at h1
    push_cast
    linarith
  exact_mod_cast hmul

private lemma ten_pow_card_sub_one_lt {n : ℕ} (hn0 : n ≠ 0) (hsqf : Squarefree n)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (hcard10 : 10 ^ 10 ≤ n.primeFactors.card)
    (hprimes : ∀ p ∈ n.primeFactors, p = 3 ∨ p = 5 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29) :
    10 ^ (n.primeFactors.card - 1) < n := by
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hn0⟩
  have h5mem : 5 ∈ n.primeFactors.erase 3 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, h5, hn0⟩⟩
  let S := (n.primeFactors.erase 3).erase 5
  have hprod : ∏ p ∈ n.primeFactors, p = n := prod_pf_of_sqf hsqf hn0
  have hsplit : n = 15 * ∏ p ∈ S, p := by
    have h1 := (Finset.mul_prod_erase n.primeFactors (fun p => p) h3mem).symm
    have h2 := (Finset.mul_prod_erase (n.primeFactors.erase 3) (fun p => p) h5mem).symm
    rw [hprod] at h1
    rw [h1, h2]
    ring
  have hS_ge17 : ∀ p ∈ S, 17 ≤ p := fun p hp => by
    rcases Finset.mem_erase.mp hp with ⟨hp5, hp_er3⟩
    rcases Finset.mem_erase.mp hp_er3 with ⟨hp3, hpm⟩
    rcases hprimes p hpm with rfl | rfl | h17 | h23 | h29 <;>
      first | exact absurd rfl hp3 | exact absurd rfl hp5 | omega
  have hprod_ge : 10 ^ S.card ≤ ∏ p ∈ S, p := by
    calc 10 ^ S.card = ∏ _p ∈ S, 10 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun p hp => by have := hS_ge17 p hp; omega
  have hScard : S.card = n.primeFactors.card - 2 := by
    rw [Finset.card_erase_of_mem h5mem, Finset.card_erase_of_mem h3mem]
    omega
  have hcard2 : 2 ≤ n.primeFactors.card :=
    le_trans (by decide : 2 ≤ 10 ^ 1)
      (le_trans (Nat.pow_le_pow_right (by decide) (by decide : 1 ≤ 10)) hcard10)
  have hpow_eq : 10 ^ (n.primeFactors.card - 1) = 10 * 10 ^ (n.primeFactors.card - 2) := by
    calc 10 ^ (n.primeFactors.card - 1)
        = 10 ^ (1 + (n.primeFactors.card - 2)) := by congr 1; omega
      _ = 10 * 10 ^ (n.primeFactors.card - 2) := by rw [pow_add, pow_one]
  rw [hScard] at hprod_ge
  have hpos : 0 < 10 ^ (n.primeFactors.card - 2) := by positivity
  calc 10 ^ (n.primeFactors.card - 1)
      = 10 * 10 ^ (n.primeFactors.card - 2) := hpow_eq
    _ < 15 * 10 ^ (n.primeFactors.card - 2) := by nlinarith only [hpos]
    _ ≤ 15 * ∏ p ∈ S, p := Nat.mul_le_mul_left 15 hprod_ge
    _ = n := hsplit.symm

private lemma twice_halfKorseltLcm_dvd {s : Finset ℕ} {n : ℕ} (h3 : 3 ∈ s)
    (hodd : ∀ r ∈ s, Odd r) (hk : ∀ r ∈ s, r - 1 ∣ n - 1) :
    2 * (s.lcm fun r => (r - 1) / 2) ∣ n - 1 := by
  obtain ⟨w, hw⟩ := hk 3 h3
  change n - 1 = 2 * w at hw
  rw [hw]
  apply Nat.mul_dvd_mul_left
  refine Finset.lcm_dvd ?_
  intro r hr
  obtain ⟨x, hx⟩ := hk r hr
  obtain ⟨_, _⟩ := hodd r hr
  have hh : r - 1 = 2 * ((r - 1) / 2) := by omega
  rw [hh, mul_assoc] at hx
  exact ⟨x, Nat.eq_of_mul_eq_mul_left (by decide) (hw.symm.trans hx)⟩

private lemma cofactor_discriminant_square {m a p q L : ℤ}
    (h : a * (p * q) + 1 = m * (p + q)) (hK : L ∣ m * (p * q) - 1) :
    L ∣ (m ^ 2 * (q - p)) ^ 2 - ((a + m) ^ 2 - 4 * m ^ 3) := by
  obtain ⟨u, hu⟩ := hK
  have hsum : m ^ 2 * (p + q) = a + m + a * (L * u) := by
    linear_combination -m * h + a * hu
  have hv : m ^ 4 * (p * q) = m ^ 3 * (1 + L * u) := by
    linear_combination m ^ 3 * hu
  refine ⟨u * (a ^ 2 * (L * u) + 2 * a * (a + m) - 4 * m ^ 3), ?_⟩
  calc
    _ = (m ^ 2 * (p + q)) ^ 2 - 4 * (m ^ 4 * (p * q)) -
        ((a + m) ^ 2 - 4 * m ^ 3) := by ring
    _ = _ := by rw [hsum, hv]; ring

private lemma not_prime_dvd_finset_lcm {q : ℕ} (hq : q.Prime) (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ r ∈ s, ¬ (q ∣ f r)) : ¬ (q ∣ s.lcm f) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hq.not_dvd_one
  | @insert a s _ ih =>
    rw [Finset.lcm_insert]
    intro hdvd
    have hmul : q ∣ f a * s.lcm f := hdvd.trans (Nat.lcm_dvd_mul (f a) (s.lcm f))
    rcases hq.dvd_mul.mp hmul with ha | hs
    · exact hf a (Finset.mem_insert_self a s) ha
    · exact ih (fun r hr => hf r (Finset.mem_insert_of_mem hr)) hs

private lemma geom_alt_pos (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (e : ℕ) :
    0 < ∑ i ∈ Finset.range (e + 1), ((-1 : ℚ) ^ i / (ℓ : ℚ) ^ i) := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    match e with
    | 0 => simp
    | 1 =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hℓR : (2 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓ
      have hpos : (0 : ℚ) < (ℓ : ℚ) := by linarith
      have hinv : (1 : ℚ) / (ℓ : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hℓR
      have hterm : (-1 : ℚ) ^ 1 / (ℓ : ℚ) ^ 1 = -(1 / (ℓ : ℚ)) := by ring
      simp only [pow_zero, div_one, hterm]
      linarith
    | e' + 2 =>
      have hsplit : ∑ i ∈ Finset.range (e' + 2 + 1), ((-1 : ℚ) ^ i / (ℓ : ℚ) ^ i) =
          (1 - 1 / (ℓ : ℚ)) + (1 / (ℓ : ℚ) ^ 2) * ∑ j ∈ Finset.range (e' + 1), ((-1 : ℚ) ^ j / (ℓ : ℚ) ^ j) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hstep : ∑ x ∈ Finset.range (e' + 1), ((-1 : ℚ) ^ (x + 1 + 1) / (ℓ : ℚ) ^ (x + 1 + 1)) =
            (1 / (ℓ : ℚ) ^ 2) * ∑ j ∈ Finset.range (e' + 1), ((-1 : ℚ) ^ j / (ℓ : ℚ) ^ j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hℓ0 : (ℓ : ℚ) ≠ 0 := by positivity
          rw [pow_add, pow_add, pow_add, pow_add]
          field_simp [hℓ0]
        rw [hstep]
        simp only [pow_zero, div_one]
        ring
      rw [hsplit]
      have hℓR : (2 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓ
      have h1 : 0 < 1 - 1 / (ℓ : ℚ) := by
        have hinv : (1 : ℚ) / (ℓ : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hℓR
        linarith
      have h2 : 0 < (1 / (ℓ : ℚ) ^ 2) := by positivity
      have h3 := ih e' (by omega)
      nlinarith

private lemma sum_div_chi3_pos (x : ℕ) (hx0 : x ≠ 0) (hx3 : ¬ (3 ∣ x)) :
    0 < ∑ d ∈ x.divisors, (if d % 3 = 1 then (1 : ℚ) else if d % 3 = 2 then -1 else 0) / (d : ℚ) := by
  let chi3 : ℕ → ℚ := fun d => if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0
  have hchi_mul : ∀ a b : ℕ, chi3 (a * b) = chi3 a * chi3 b := by
    intro a b
    dsimp only [chi3]
    have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
      simp [Nat.mul_mod, ha, hb]
  change 0 < ∑ d ∈ x.divisors, chi3 d / (d : ℚ)
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases hx1 : x = 1
    · subst hx1; norm_num [chi3]
    · let ℓ := x.minFac
      have hℓ_pr : ℓ.Prime := Nat.minFac_prime hx1
      have hℓ_dvd : ℓ ∣ x := Nat.minFac_dvd x
      have hℓ_ne3 : ℓ ≠ 3 := fun h => hx3 (h ▸ hℓ_dvd)
      let e := x.factorization ℓ
      have he_pos : 1 ≤ e := hℓ_pr.factorization_pos_of_dvd hx0 hℓ_dvd
      have hpow_dvd : ℓ ^ e ∣ x := Nat.ordProj_dvd x ℓ
      let y := x / ℓ ^ e
      have hy0 : y ≠ 0 := by
        have hle : ℓ ^ e ≤ x := Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) hpow_dvd
        have hpos : 0 < ℓ ^ e := pow_pos hℓ_pr.pos e
        exact (Nat.div_pos hle hpos).ne'
      have hy3 : ¬ (3 ∣ y) := fun h3y => hx3 (h3y.trans (Nat.div_dvd_of_dvd hpow_dvd))
      have hylt : y < x := by
        have h1lt : 1 < ℓ ^ e := one_lt_pow₀ hℓ_pr.one_lt (by omega)
        exact Nat.div_lt_self (Nat.pos_of_ne_zero hx0) h1lt
      have hy_ndvd : ¬ (ℓ ∣ y) := by
        intro hdiv
        have hpow1 : ℓ ^ (e + 1) ∣ x := by
          have : ℓ ^ (e + 1) = ℓ ^ e * ℓ := pow_succ ℓ e
          rw [this]
          exact Nat.mul_dvd_of_dvd_div hpow_dvd hdiv
        have hle1 : e + 1 ≤ x.factorization ℓ := (hℓ_pr.pow_dvd_iff_le_factorization hx0).mp hpow1
        omega
      have hxy_eq : x = ℓ ^ e * y := (Nat.mul_div_cancel' hpow_dvd).symm
      have hdiv_prod : (∑ i ∈ Finset.range (e + 1), (chi3 ℓ) ^ i / (ℓ : ℚ) ^ i) *
            (∑ v ∈ y.divisors, chi3 v / (v : ℚ)) =
          ∑ d ∈ x.divisors, chi3 d / (d : ℚ) := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => ℓ ^ p.1 * p.2) ?_ ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hp
          rw [Nat.mem_divisors]
          refine ⟨?_, hx0⟩
          rw [hxy_eq]
          exact mul_dvd_mul (pow_dvd_pow ℓ (by omega)) hp.2.1
        · intro p1 hp1 p2 hp2 heq
          rw [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hp1 hp2
          have hv1_ndvd : ¬ (ℓ ∣ p1.2) := fun h => hy_ndvd (h.trans hp1.2.1)
          have hv2_ndvd : ¬ (ℓ ∣ p2.2) := fun h => hy_ndvd (h.trans hp2.2.1)
          have hi_eq : p1.1 = p2.1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hsub : ℓ ^ p1.1 * p1.2 = ℓ ^ p1.1 * (ℓ ^ (p2.1 - p1.1) * p2.2) := by
                rw [heq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
              have hcancel : p1.2 = ℓ ^ (p2.1 - p1.1) * p2.2 :=
                mul_left_cancel₀ (pow_pos hℓ_pr.pos p1.1).ne' hsub
              have hℓ_p1 : ℓ ∣ p1.2 := by
                rw [hcancel]
                exact dvd_mul_of_dvd_left (dvd_pow_self ℓ (by omega)) p2.2
              exact hv1_ndvd hℓ_p1
            · have hsub : ℓ ^ p2.1 * p2.2 = ℓ ^ p2.1 * (ℓ ^ (p1.1 - p2.1) * p1.2) := by
                rw [← heq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le]
              have hcancel : p2.2 = ℓ ^ (p1.1 - p2.1) * p1.2 :=
                mul_left_cancel₀ (pow_pos hℓ_pr.pos p2.1).ne' hsub
              have hℓ_p2 : ℓ ∣ p2.2 := by
                rw [hcancel]
                exact dvd_mul_of_dvd_left (dvd_pow_self ℓ (by omega)) p1.2
              exact hv2_ndvd hℓ_p2
          have hv_eq : p1.2 = p2.2 := mul_left_cancel₀ (pow_pos hℓ_pr.pos p1.1).ne' (hi_eq ▸ heq)
          exact Prod.ext hi_eq hv_eq
        · intro d hd
          rw [Nat.mem_divisors] at hd
          have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hx0 hd.1
          let i := d.factorization ℓ
          let v := d / ℓ ^ i
          have hiv : ℓ ^ i * v = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d ℓ)
          have hi_le : i ≤ e := (hℓ_pr.pow_dvd_iff_le_factorization hx0).mp ((Nat.ordProj_dvd d ℓ).trans hd.1)
          have hv_ndvd : ¬ (ℓ ∣ v) := by
            intro hdiv
            have hpow1 : ℓ ^ (i + 1) ∣ d := by
              rw [pow_succ]; exact Nat.mul_dvd_of_dvd_div (Nat.ordProj_dvd d ℓ) hdiv
            have hle1 : i + 1 ≤ d.factorization ℓ := (hℓ_pr.pow_dvd_iff_le_factorization hd0).mp hpow1
            omega
          have hv_dvd_y : v ∣ y := by
            have hv_dvd_x : v ∣ ℓ ^ e * y := hxy_eq ▸ (Nat.div_dvd_of_dvd (Nat.ordProj_dvd d ℓ)).trans hd.1
            have hcop_v : Nat.Coprime v (ℓ ^ e) := ((hℓ_pr.coprime_iff_not_dvd.mpr hv_ndvd).pow_left e).symm
            exact hcop_v.dvd_of_dvd_mul_left hv_dvd_x
          exact ⟨(i, v), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Nat.mem_divisors.mpr ⟨hv_dvd_y, hy0⟩⟩, hiv⟩
        · intro p _
          have hpow_chi : chi3 (ℓ ^ p.1) = (chi3 ℓ) ^ p.1 := by
            induction p.1 with
            | zero => simp [chi3]
            | succ j ih_pow => rw [pow_succ, hchi_mul, ih_pow, pow_succ]
          rw [hchi_mul, hpow_chi, Nat.cast_mul, Nat.cast_pow, mul_div_mul_comm]
      have hfactor1 : 0 < ∑ i ∈ Finset.range (e + 1), (chi3 ℓ) ^ i / (ℓ : ℚ) ^ i := by
        have hℓ3 : ℓ % 3 = 1 ∨ ℓ % 3 = 2 := by
          have : ¬ (3 ∣ ℓ) := fun h => hℓ_ne3 ((Nat.prime_dvd_prime_iff_eq (by decide) hℓ_pr).mp h).symm
          omega
        rcases hℓ3 with h1 | h2
        · have hchi1 : chi3 ℓ = 1 := by simp [chi3, h1]
          simp_rw [hchi1, one_pow]
          have hℓpos : (0 : ℚ) < (ℓ : ℚ) := by exact_mod_cast hℓ_pr.pos
          exact Finset.sum_pos (fun i _ => div_pos one_pos (pow_pos hℓpos i))
            ⟨0, Finset.mem_range.mpr (by omega)⟩
        · have hchi2 : chi3 ℓ = -1 := by simp [chi3, h2]
          simp_rw [hchi2]
          exact geom_alt_pos ℓ hℓ_pr.two_le e
      have hfactor2 : 0 < ∑ v ∈ y.divisors, chi3 v / (v : ℚ) := ih y hylt hy0 hy3
      rw [← hdiv_prod]
      exact mul_pos hfactor1 hfactor2

/- ## Section 2: Cofactor balance (k = 2), mod 12, size bounds, CRT uniqueness, and mod-1800 split -/

private lemma cofactor_balance_and_mod12 {p q m D A : ℕ}
    (hm_pos : 0 < m) (h3m : 3 ∣ m) (hn12 : (m * (p * q)) % 12 = 9)
    (hp_odd : p % 2 = 1) (hq_odd : q % 2 = 1) (hp3 : p % 3 = 2) (hq3 : q % 3 = 2)
    (hpq : p < q) (hp_gt2 : 2 ≤ p)
    (hA_def : A = m - D % m)
    (hsum_rel : 2 * m * (p * q) + 1 = m * (p + q) + p * q * D) :
    A * (p * q) + 1 = m * (p + q) ∧ D + A = 2 * m ∧ A * p < 2 * m ∧ A % 12 = 5 := by
  have hD_lt_2m : D < 2 * m := by
    have h1 : 1 ≤ m * (p + q) := by nlinarith
    by_contra hle
    have h2ml : 2 * m ≤ D := by omega
    have hmul : 2 * m * (p * q) ≤ D * (p * q) := Nat.mul_le_mul_right _ h2ml
    nlinarith
  let A' := 2 * m - D
  have hA'_bal : A' * (p * q) + 1 = m * (p + q) := by
    have hkD : A' + D = 2 * m := Nat.sub_add_cancel hD_lt_2m.le
    have hmul : (A' + D) * (p * q) = 2 * m * (p * q) := congrArg (· * (p * q)) hkD
    have hadd : (A' + D) * (p * q) = A' * (p * q) + p * q * D := by ring
    linarith
  have hA'_p : A' * p < 2 * m := by
    have hlt1 : A' * (p * q) < m * (p + q) := by omega
    have hlt2 : m * (p + q) < 2 * m * q := by nlinarith only [hm_pos, hpq]
    have hlt3 : A' * p * q < 2 * m * q := by linarith
    exact Nat.lt_of_mul_lt_mul_right hlt3
  have hA'_lt_m : A' < m := by
    have h2p : A' * 2 ≤ A' * p := Nat.mul_le_mul_left A' hp_gt2
    omega
  have hm_lt_D : m < D := by
    by_contra hle
    have hDm : D ≤ m := by omega
    have hm_le_A' : m ≤ A' := by omega
    omega
  have hD_div_m : D / m = 1 := by
    have hdm_lt2 : D / m < 2 := by
      have hdiv : D = m * (D / m) + D % m := (Nat.div_add_mod D m).symm
      by_contra hge
      have h2 : 2 ≤ D / m := by omega
      have hmul : m * 2 ≤ m * (D / m) := Nat.mul_le_mul_left m h2
      omega
    have hdm_ne0 : D / m ≠ 0 := by
      have hdiv : D = m * (D / m) + D % m := (Nat.div_add_mod D m).symm
      have hmod_lt : D % m < m := Nat.mod_lt D hm_pos
      intro h0
      rw [h0, mul_zero, zero_add] at hdiv
      omega
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp hdm_lt2) (Nat.pos_of_ne_zero hdm_ne0)
  have hDm_eq : D % m = D - m := by
    have hdiv : D = m * (D / m) + D % m := (Nat.div_add_mod D m).symm
    rw [hD_div_m, mul_one] at hdiv
    omega
  have hA'_eq : A' = A := by
    rw [hA_def, hDm_eq]
    dsimp only [A']
    omega
  have hbal : A * (p * q) + 1 = m * (p + q) := hA'_eq ▸ hA'_bal
  have hDA : D + A = 2 * m := by
    rw [← hA'_eq]
    dsimp only [A']
    omega
  have hAp_lt_2m : A * p < 2 * m := hA'_eq ▸ hA'_p
  have hA12 : A % 12 = 5 := by
    have hA3 : A % 3 = 2 := by
      have hm3 : m % 3 = 0 := Nat.mod_eq_zero_of_dvd h3m
      have hlhs3 := congrArg (· % 3) hbal
      rw [Nat.add_mod, Nat.mul_mod A (p * q), Nat.mul_mod p q, hp3, hq3,
        Nat.mul_mod m (p + q), Nat.add_mod p q, hp3, hq3, hm3] at hlhs3
      omega
    have hA4 : A % 4 = 1 := by
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
      have hm4_rel : (m * (p * q)) % 4 = 1 := by omega
      rw [Nat.mul_mod m (p * q), Nat.mul_mod p q] at hm4_rel
      have hm4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      have hlhs4 := congrArg (· % 4) hbal
      rw [Nat.add_mod, Nat.mul_mod A (p * q), Nat.mul_mod p q,
        Nat.mul_mod m (p + q), Nat.add_mod p q] at hlhs4
      rcases hp4 with hp4 | hp4 <;> rcases hq4 with hq4 | hq4 <;>
        rcases hm4 with hm4 | hm4 | hm4 | hm4 <;>
        simp [hp4, hq4, hm4] at hm4_rel hlhs4 <;> omega
    omega
  exact ⟨hbal, hDA, hAp_lt_2m, hA12⟩

private lemma cofactor_size_and_diff_bounds {n m p q A u t : ℕ}
    (hn9 : n % 9 = 3) (hn5 : n % 5 = 0)
    (hp_odd : p % 2 = 1) (hq_odd : q % 2 = 1) (hp3 : p % 3 = 2) (hq3 : q % 3 = 2)
    (hq5 : q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4)
    (hp_gt100 : 100 < p) (hpq : p < q)
    (hm_eq : m * (p * q) = n)
    (hbal : A * (p * q) + 1 = m * (p + q)) (hAp_lt_2m : A * p < 2 * m) (hA12 : A % 12 = 5)
    (hmp : m * p = q * (q - 1) * u + 1) (hmq : m * q = p * (p - 1) * t + 1) :
    (u % 45 = 7 ∨ u % 45 = 34) ∧ 7 ≤ u ∧ 7 * q < m ∧ 2 * u < A ∧ 17 ≤ A ∧
      m < A * p ∧ 2 * p < A ^ 2 ∧ 2 * m < A ^ 3 ∧ n < A ^ 8 ∧ 12 * A * ((q - p) / 2) ^ 2 < m ^ 2 := by
  have hq_gt100 : 100 < q := lt_trans hp_gt100 hpq
  have hm_pq : m * (p + q) = m * q + m * p := by ring
  have hAp_eq : A * p = m + (q - 1) * u := by
    have h1 : (A * p) * q = (m + (q - 1) * u) * q := by
      have hmul : A * (p * q) = m * q + q * (q - 1) * u := by linarith [hbal, hm_pq, hmp]
      calc (A * p) * q = A * (p * q) := by ring
        _ = m * q + q * (q - 1) * u := hmul
        _ = (m + (q - 1) * u) * q := by ring
    exact mul_right_cancel₀ (by omega : q ≠ 0) h1
  have hAq_eq : A * q = m + (p - 1) * t := by
    have h1 : (A * q) * p = (m + (p - 1) * t) * p := by
      have hmul : A * (p * q) = m * p + p * (p - 1) * t := by linarith [hbal, hm_pq, hmq]
      calc (A * q) * p = A * (p * q) := by ring
        _ = m * p + p * (p - 1) * t := hmul
        _ = (m + (p - 1) * t) * p := by ring
    exact mul_right_cancel₀ (by omega : p ≠ 0) h1
  have hnq : n = q * (q * (q - 1) * u + 1) := by
    rw [← hmp]
    calc n = m * (p * q) := hm_eq.symm
      _ = q * (m * p) := by ring
  have hu9 : u % 9 = 7 := by
    have h1 := congrArg (· % 9) hnq
    rw [hn9] at h1
    have hq9 : q % 9 = 2 ∨ q % 9 = 5 ∨ q % 9 = 8 := by omega
    rcases hq9 with hq9 | hq9 | hq9
    · have hq1_9 : (q - 1) % 9 = 1 := by omega
      rw [Nat.mul_mod q (q * (q - 1) * u + 1), Nat.add_mod,
        Nat.mul_mod (q * (q - 1)) u, Nat.mul_mod q (q - 1), hq9, hq1_9] at h1
      omega
    · have hq1_9 : (q - 1) % 9 = 4 := by omega
      rw [Nat.mul_mod q (q * (q - 1) * u + 1), Nat.add_mod,
        Nat.mul_mod (q * (q - 1)) u, Nat.mul_mod q (q - 1), hq9, hq1_9] at h1
      omega
    · have hq1_9 : (q - 1) % 9 = 7 := by omega
      rw [Nat.mul_mod q (q * (q - 1) * u + 1), Nat.add_mod,
        Nat.mul_mod (q * (q - 1)) u, Nat.mul_mod q (q - 1), hq9, hq1_9] at h1
      omega
  have hu5 : u % 5 = 2 ∨ u % 5 = 4 := by
    have h1 := congrArg (· % 5) hnq
    rw [hn5] at h1
    rcases hq5 with hq5 | hq5 | hq5
    · have hq1_5 : (q - 1) % 5 = 1 := by omega
      rw [Nat.mul_mod q (q * (q - 1) * u + 1), Nat.add_mod,
        Nat.mul_mod (q * (q - 1)) u, Nat.mul_mod q (q - 1), hq5, hq1_5] at h1
      omega
    · have hq1_5 : (q - 1) % 5 = 2 := by omega
      rw [Nat.mul_mod q (q * (q - 1) * u + 1), Nat.add_mod,
        Nat.mul_mod (q * (q - 1)) u, Nat.mul_mod q (q - 1), hq5, hq1_5] at h1
      omega
    · have hq1_5 : (q - 1) % 5 = 3 := by omega
      rw [Nat.mul_mod q (q * (q - 1) * u + 1), Nat.add_mod,
        Nat.mul_mod (q * (q - 1)) u, Nat.mul_mod q (q - 1), hq5, hq1_5] at h1
      omega
  have hu45 : u % 45 = 7 ∨ u % 45 = 34 := by omega
  have hu7 : 7 ≤ u := by omega
  have h7q_lt_m : 7 * q < m := by
    have h1 : 7 * (q * (q - 1)) ≤ u * (q * (q - 1)) := Nat.mul_le_mul_right _ hu7
    have hrew1 : 7 * (q * (q - 1)) = 7 * q * (q - 1) := by ring
    have hrew2 : u * (q * (q - 1)) = q * (q - 1) * u := by ring
    have hlt : 7 * q * (q - 1) < m * p := by linarith [hmp, h1, hrew1, hrew2]
    have h2 : 7 * q * p ≤ 7 * q * (q - 1) := Nat.mul_le_mul_left (7 * q) (by omega)
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h2 hlt)
  have h2u_lt_A : 2 * u < A := by
    have hqu_lt_m : (q - 1) * u < m := by omega
    have hrew : 2 * u * (q - 1) = 2 * ((q - 1) * u) := by ring
    have h1 : 2 * u * (q - 1) < A * p := by linarith [hAp_eq, hqu_lt_m, hrew]
    have h2 : A * p ≤ A * (q - 1) := Nat.mul_le_mul_left A (by omega)
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)
  have hA17 : 17 ≤ A := by omega
  have hm_lt_Ap : m < A * p := by
    have : 0 < (q - 1) * u := Nat.mul_pos (by omega) (by omega)
    omega
  have h2p_lt_A2 : 2 * p < A ^ 2 := by
    let d := Nat.gcd (p - 1) (q - 1)
    let x := (p - 1) / d
    let y := (q - 1) / d
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
    have hdx : d * x = p - 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hdy : d * y = q - 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hcop_xy : Nat.Coprime x y := Nat.coprime_div_gcd_div_gcd hd_pos
    have hd_dvd_A1 : d ∣ A - 1 := by
      have hd_dvd_Z : (d : ℤ) ∣ (A : ℤ) - 1 := by
        have hdp : (d : ℤ) ∣ (p : ℤ) - 1 := by
          have h := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left (p - 1) (q - 1))
          rwa [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h
        have hdq : (d : ℤ) ∣ (q : ℤ) - 1 := by
          have h := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (p - 1) (q - 1))
          rwa [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at h
        have hmpZ : (m : ℤ) * (p : ℤ) = (q : ℤ) * ((q : ℤ) - 1) * (u : ℤ) + 1 := by
          have h := hmp
          zify [show 1 ≤ q by omega] at h
          exact h
        have hApZ : (A : ℤ) * (p : ℤ) = (m : ℤ) + ((q : ℤ) - 1) * (u : ℤ) := by
          have h := hAp_eq
          zify [show 1 ≤ q by omega] at h
          exact h
        obtain ⟨ap, hap⟩ := hdp
        obtain ⟨aq, haq⟩ := hdq
        have hdm1 : (d : ℤ) ∣ (m : ℤ) - 1 := by
          refine ⟨(q : ℤ) * (u : ℤ) * aq - (m : ℤ) * ap, ?_⟩
          linear_combination hmpZ + (q : ℤ) * (u : ℤ) * haq - (m : ℤ) * hap
        obtain ⟨am, ham⟩ := hdm1
        refine ⟨(u : ℤ) * aq + am - (A : ℤ) * ap, ?_⟩
        linear_combination hApZ + (u : ℤ) * haq + ham - (A : ℤ) * hap
      have hd_nat : (d : ℤ) ∣ ((A - 1 : ℕ) : ℤ) := by
        rwa [Nat.cast_sub (by omega : 1 ≤ A), Nat.cast_one]
      exact Int.natCast_dvd_natCast.mp hd_nat
    have hdiff_eq : (A + u) * (q - 1) = (A + t) * (p - 1) := by
      have hAp_Z : (A : ℤ) * (p : ℤ) = (m : ℤ) + ((q : ℤ) - 1) * (u : ℤ) := by
        have h := hAp_eq
        zify [show 1 ≤ q by omega] at h
        exact h
      have hAq_Z : (A : ℤ) * (q : ℤ) = (m : ℤ) + ((p : ℤ) - 1) * (t : ℤ) := by
        have h := hAq_eq
        zify [show 1 ≤ p by omega] at h
        exact h
      have hZ : ((A + u : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) = ((A + t : ℕ) : ℤ) * ((p - 1 : ℕ) : ℤ) := by
        zify [show 1 ≤ q by omega, show 1 ≤ p by omega]
        linear_combination hAq_Z - hAp_Z
      exact_mod_cast hZ
    have hxy_eq : d * ((A + u) * y) = d * ((A + t) * x) := by
      calc d * ((A + u) * y) = (A + u) * (d * y) := by ring
        _ = (A + u) * (q - 1) := by rw [hdy]
        _ = (A + t) * (p - 1) := hdiff_eq
        _ = (A + t) * (d * x) := by rw [hdx]
        _ = d * ((A + t) * x) := by ring
    have hxy_cancel : (A + u) * y = (A + t) * x := mul_left_cancel₀ hd_pos.ne' hxy_eq
    have hx_dvd : x ∣ A + u := hcop_xy.dvd_of_dvd_mul_right ⟨A + t, by rw [hxy_cancel, mul_comm]⟩
    have hx3 : ¬ (3 ∣ x) := fun h3x => by
      have : 3 ∣ p - 1 := hdx ▸ dvd_mul_of_dvd_right h3x d
      omega
    have h3_dvd_Au : 3 ∣ A + u := Nat.dvd_of_mod_eq_zero (by omega)
    have h3x_dvd : 3 * x ∣ A + u :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr hx3).mul_dvd_of_dvd_of_dvd h3_dvd_Au hx_dvd
    have hd_le : d ≤ A - 1 := Nat.le_of_dvd (by omega) hd_dvd_A1
    have h3x_le : 3 * x ≤ A + u := Nat.le_of_dvd (by omega) h3x_dvd
    have h2x_lt : 2 * x < A := by omega
    have h2x_le : 2 * x ≤ A - 1 := by omega
    have hmul : d * (2 * x) ≤ (A - 1) * (A - 1) := Nat.mul_le_mul hd_le h2x_le
    have hp_eq : p = d * x + 1 := by omega
    have h2p_le : 2 * p ≤ (A - 1) * (A - 1) + 2 := by
      calc 2 * p = d * (2 * x) + 2 := by rw [hp_eq]; ring
        _ ≤ (A - 1) * (A - 1) + 2 := Nat.add_le_add_right hmul 2
    have hA_sq : (A - 1) * (A - 1) + 2 < A ^ 2 := by
      have hA1 : A - 1 + 1 = A := by omega
      nlinarith only [hA17, hA1]
    exact lt_of_le_of_lt h2p_le hA_sq
  have h2m_lt_A3 : 2 * m < A ^ 3 := by
    have h1 : 2 * m < A * (2 * p) := by
      calc 2 * m < 2 * (A * p) := by linarith [hm_lt_Ap]
        _ = A * (2 * p) := by ring
    have h2 : A * (2 * p) < A * A ^ 2 := Nat.mul_lt_mul_of_pos_left h2p_lt_A2 (by omega)
    linarith [h1, h2, show A * A ^ 2 = A ^ 3 by ring]
  have hn_lt_A8 : n < A ^ 8 := by
    have h2q_lt_A3 : 2 * q < A ^ 3 := by omega
    have h1 : (2 * p) * (2 * q) < A ^ 2 * A ^ 3 :=
      mul_lt_mul'' h2p_lt_A2 h2q_lt_A3 (by positivity) (by positivity)
    have h2 : (2 * m) * ((2 * p) * (2 * q)) < A ^ 3 * (A ^ 2 * A ^ 3) :=
      mul_lt_mul'' h2m_lt_A3 h1 (by positivity) (by positivity)
    have h8n : 8 * n = (2 * m) * ((2 * p) * (2 * q)) := by rw [← hm_eq]; ring
    have hA8 : A ^ 3 * (A ^ 2 * A ^ 3) = A ^ 8 := by ring
    omega
  have hdiff_bound : 12 * A * ((q - p) / 2) ^ 2 < m ^ 2 := by
    let s := (q - p) / 2
    have h2s : 2 * s = q - p := by dsimp only [s]; omega
    have h2s_lt : 2 * s < q := by omega
    have h4s2 : 4 * s ^ 2 < q ^ 2 := by nlinarith only [h2s_lt]
    have h6q2 : 6 * q ^ 2 < m * p := by
      have h1 : 6 * q < 7 * (q - 1) := by omega
      have h2 : 6 * q ^ 2 < 7 * q * (q - 1) := by nlinarith only [h1, (by omega : 0 < q)]
      have h3 : 7 * q * (q - 1) ≤ u * (q * (q - 1)) := by
        have := Nat.mul_le_mul_right (q * (q - 1)) hu7
        linarith [show 7 * (q * (q - 1)) = 7 * q * (q - 1) by ring]
      linarith [hmp, h2, h3, show u * (q * (q - 1)) = q * (q - 1) * u by ring]
    have h48 : 48 * A * p * s ^ 2 < 4 * m ^ 2 * p := by
      have hAp_pos : 0 < 12 * A * p := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
      calc 48 * A * p * s ^ 2 = 12 * A * p * (4 * s ^ 2) := by ring
        _ < 12 * A * p * q ^ 2 := Nat.mul_lt_mul_of_pos_left h4s2 hAp_pos
        _ = 2 * (A * p) * (6 * q ^ 2) := by ring
        _ < 2 * (2 * m) * (m * p) :=
            mul_lt_mul'' (by linarith [hAp_lt_2m]) h6q2 (by positivity) (by positivity)
        _ = 4 * m ^ 2 * p := by ring
    have hrew1 : 48 * A * p * s ^ 2 = (12 * A * s ^ 2) * (4 * p) := by ring
    have hrew2 : 4 * m ^ 2 * p = m ^ 2 * (4 * p) := by ring
    rw [hrew1, hrew2] at h48
    exact Nat.lt_of_mul_lt_mul_right h48
  exact ⟨hu45, hu7, h7q_lt_m, h2u_lt_A, hA17, hm_lt_Ap, h2p_lt_A2, h2m_lt_A3, hn_lt_A8, hdiff_bound⟩

private lemma cofactor_diff_prod_eq {m A p q : ℕ}
    (hm_lt_Ap : m < A * p) (hp_lt_q : p < q) (hp_2000 : 2000 < p)
    (hm_pos : 0 < m) (hAp_lt_2m : A * p < 2 * m)
    (hbal : A * (p * q) + 1 = m * (p + q)) :
    (A * p - m) * (A * q - m) = m ^ 2 - A := by
  have hAq : m < A * q := lt_of_lt_of_le hm_lt_Ap (Nat.mul_le_mul_left A hp_lt_q.le)
  have hAm : A ≤ m ^ 2 := by nlinarith only [hAp_lt_2m, hp_2000, hm_pos]
  have h1 : ((A * p - m : ℕ) : ℤ) = (A : ℤ) * (p : ℤ) - (m : ℤ) := by
    rw [Nat.cast_sub hm_lt_Ap.le, Nat.cast_mul]
  have h2 : ((A * q - m : ℕ) : ℤ) = (A : ℤ) * (q : ℤ) - (m : ℤ) := by
    rw [Nat.cast_sub hAq.le, Nat.cast_mul]
  have h3 : ((m ^ 2 - A : ℕ) : ℤ) = (m : ℤ) ^ 2 - (A : ℤ) := by
    rw [Nat.cast_sub hAm, Nat.cast_pow]
  have hbalZ : (A : ℤ) * ((p : ℤ) * (q : ℤ)) + 1 = (m : ℤ) * ((p : ℤ) + (q : ℤ)) := by
    exact_mod_cast hbal
  have hZ : ((A * p - m : ℕ) : ℤ) * ((A * q - m : ℕ) : ℤ) = ((m ^ 2 - A : ℕ) : ℤ) := by
    rw [h1, h2, h3]
    calc ((A : ℤ) * (p : ℤ) - (m : ℤ)) * ((A : ℤ) * (q : ℤ) - (m : ℤ))
        = (A : ℤ) ^ 2 * ((p : ℤ) * (q : ℤ)) - (A : ℤ) * ((m : ℤ) * ((p : ℤ) + (q : ℤ))) +
            (m : ℤ) ^ 2 := by ring
      _ = (A : ℤ) ^ 2 * ((p : ℤ) * (q : ℤ)) - (A : ℤ) * ((A : ℤ) * ((p : ℤ) * (q : ℤ)) + 1) +
            (m : ℤ) ^ 2 := by rw [← hbalZ]
      _ = (m : ℤ) ^ 2 - (A : ℤ) := by ring
  exact_mod_cast hZ

private lemma L_sum_divisors_gt {n m p q L : ℕ}
    (hn0 : n ≠ 0) (hq_mem : q ∈ n.primeFactors)
    (hp_er : p ∈ n.primeFactors.erase q)
    (hm_pf_eq : m.primeFactors = (n.primeFactors.erase q).erase p)
    (hm_pf_sub : m.primeFactors ⊆ n.primeFactors)
    (h3_in_m : 3 ∈ m.primeFactors) (h5_in_m : 5 ∈ m.primeFactors)
    (hprimes : ∀ r ∈ n.primeFactors, r = 3 ∨ r = 5 ∨ r % 30 = 17 ∨ r % 30 = 23 ∨ r % 30 = 29)
    (hp_2000 : 2000 < p) (hq_2000 : 2000 < q)
    (hsum : ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = 2)
    (hL_def : L = m.primeFactors.lcm (fun r => (r - 1) / 2))
    (hL0 : L ≠ 0) (hL3 : ¬ (3 ∣ L)) :
    (4397 : ℚ) / 750 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) := by
  let Sm := (m.primeFactors.erase 3).erase 5
  let f : ℕ → ℕ := fun r => (r - 1) / 2
  have hSm_res : ∀ r ∈ Sm, r % 6 = 5 := fun r hr => by
    rcases Finset.mem_erase.mp hr with ⟨hr5, hr_er3⟩
    rcases Finset.mem_erase.mp hr_er3 with ⟨hr3, hr_m⟩
    rcases hprimes r (hm_pf_sub hr_m) with rfl | rfl | h17 | h23 | h29 <;>
      first | exact absurd rfl hr3 | exact absurd rfl hr5 | omega
  let D2 := L.divisors.filter (fun d => d % 3 = 2)
  let D1 := L.divisors.filter (fun d => d % 3 = 1)
  have hmap : ∀ r ∈ Sm, f r ∈ D2 := fun r hr => by
    have hr6 := hSm_res r hr
    have hr_m : r ∈ m.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
    have hfdvd : f r ∣ L := by rw [hL_def]; exact Finset.dvd_lcm hr_m
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hfdvd, hL0⟩, by dsimp only [f]; omega⟩
  have hinj : ∀ r1 ∈ Sm, ∀ r2 ∈ Sm, f r1 = f r2 → r1 = r2 := fun r1 hr1 r2 hr2 heq => by
    have h1 := hSm_res r1 hr1
    have h2 := hSm_res r2 hr2
    dsimp only [f] at heq
    omega
  have hSm_le_D2 : ∑ r ∈ Sm, (1 / (r : ℚ)) ≤ (1 / 2 : ℚ) * ∑ d ∈ D2, (1 / (d : ℚ)) := by
    have hterm_le : ∑ r ∈ Sm, (1 / (r : ℚ)) ≤ ∑ r ∈ Sm, (1 / (2 * (f r : ℚ))) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr6 := hSm_res r hr
      have hf_pos : (0 : ℚ) < 2 * (f r : ℚ) := by
        have : 1 ≤ f r := by dsimp only [f]; omega
        positivity
      have hle : 2 * f r ≤ r := by dsimp only [f]; omega
      exact one_div_le_one_div_of_le hf_pos (by exact_mod_cast hle)
    have himg : ∑ r ∈ Sm, (1 / (2 * (f r : ℚ))) = (1 / 2 : ℚ) * ∑ d ∈ Sm.image f, (1 / (d : ℚ)) := by
      rw [Finset.mul_sum, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hsub : Sm.image f ⊆ D2 := fun d hd => by
      rcases Finset.mem_image.mp hd with ⟨r, hr, rfl⟩
      exact hmap r hr
    have hsum_img : ∑ d ∈ Sm.image f, (1 / (d : ℚ)) ≤ ∑ d ∈ D2, (1 / (d : ℚ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    linarith only [hterm_le, himg, hsum_img]
  have hchi_pos := sum_div_chi3_pos L hL0 hL3
  have hD_part : D1 ∪ D2 = L.divisors := by
    ext d
    simp only [D1, D2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    · intro hd
      have hd3 : ¬ (3 ∣ d) := fun h3d => hL3 (h3d.trans (Nat.dvd_of_mem_divisors hd))
      have : d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases this with h1 | h2 <;> [exact Or.inl ⟨hd, h1⟩; exact Or.inr ⟨hd, h2⟩]
  have hD_disj : Disjoint D1 D2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hchi_eq : ∑ d ∈ L.divisors, (if d % 3 = 1 then (1 : ℚ) else if d % 3 = 2 then -1 else 0) / (d : ℚ) =
      (∑ d ∈ D1, (1 / (d : ℚ))) - ∑ d ∈ D2, (1 / (d : ℚ)) := by
    rw [← hD_part, Finset.sum_union hD_disj]
    have hs1 : ∑ d ∈ D1, (if d % 3 = 1 then (1 : ℚ) else if d % 3 = 2 then -1 else 0) / (d : ℚ) =
        ∑ d ∈ D1, (1 / (d : ℚ)) := Finset.sum_congr rfl fun d hd => by
      rw [(Finset.mem_filter.mp hd).2]; simp
    have hs2 : ∑ d ∈ D2, (if d % 3 = 1 then (1 : ℚ) else if d % 3 = 2 then -1 else 0) / (d : ℚ) =
        - ∑ d ∈ D2, (1 / (d : ℚ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd2 := (Finset.mem_filter.mp hd).2
      simp [hd2, neg_div]
    rw [hs1, hs2, sub_eq_add_neg]
  have hsum_div_eq : ∑ d ∈ L.divisors, (1 / (d : ℚ)) =
      (∑ d ∈ D1, (1 / (d : ℚ))) + ∑ d ∈ D2, (1 / (d : ℚ)) := by
    rw [← hD_part, Finset.sum_union hD_disj]
  have hD2_half : ∑ d ∈ D2, (1 / (d : ℚ)) < (1 / 2 : ℚ) * ∑ d ∈ L.divisors, (1 / (d : ℚ)) := by
    linarith only [hchi_pos, hchi_eq, hsum_div_eq]
  have hSm_lt_quarter : ∑ r ∈ Sm, (1 / (r : ℚ)) < (1 / 4 : ℚ) * ∑ d ∈ L.divisors, (1 / (d : ℚ)) := by
    linarith only [hSm_le_D2, hD2_half]
  have h5_in_er3 : 5 ∈ m.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5_in_m⟩
  have hn_sum_split : ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) =
      1 / (3 : ℚ) + 1 / (5 : ℚ) + 1 / (p : ℚ) + 1 / (q : ℚ) + ∑ r ∈ Sm, (1 / (r : ℚ)) := by
    have h1 := (Finset.add_sum_erase n.primeFactors (fun r => (1 / (r : ℚ))) hq_mem).symm
    have h2 := (Finset.add_sum_erase (n.primeFactors.erase q) (fun r => (1 / (r : ℚ))) hp_er).symm
    rw [← hm_pf_eq] at h2
    have h3 := (Finset.add_sum_erase m.primeFactors (fun r => (1 / (r : ℚ))) h3_in_m).symm
    have h4 := (Finset.add_sum_erase (m.primeFactors.erase 3) (fun r => (1 / (r : ℚ))) h5_in_er3).symm
    push_cast at h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    ring
  have hsum_gt2 : (2 : ℚ) < ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) := by
    have hnpos : (0 : ℚ) < 1 / (n : ℚ) := one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))
    linarith only [hsum, hnpos]
  have hp_inv : 1 / (p : ℚ) < 1 / (2000 : ℚ) :=
    one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast hp_2000)
  have hq_inv : 1 / (q : ℚ) < 1 / (2000 : ℚ) :=
    one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast hq_2000)
  linarith only [hSm_lt_quarter, hn_sum_split, hsum_gt2, hp_inv, hq_inv]

private lemma two_largest_cofactor_package {n : ℕ}
    (hsqf : Squarefree n) (hodd : Odd n) (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (h900 : n % 900 = 705) (hcard10 : 10 ^ 10 ≤ n.primeFactors.card)
    (hprimes : ∀ p ∈ n.primeFactors, p = 3 ∨ p = 5 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29)
    (hdvd : ∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1))
    (hsum : ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = 2) :
    ∃ p q : ℕ, p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q) ∧ (∀ r ∈ n.primeFactors.erase q, r ≤ p) ∧
      let m := n / (p * q)
      let D := ∑ r ∈ m.primeFactors, m / r
      let A := m - D % m
      let L := m.primeFactors.lcm (fun r => (r - 1) / 2)
      A * (p * q) + 1 = m * (p + q) ∧ A % 12 = 5 ∧ 17 ≤ A ∧ D + A = 2 * m ∧
      2 * p < A ^ 2 ∧ 2 * m < A ^ 3 ∧ 7 * q < m ∧ n < A ^ 8 ∧ m < A * p ∧ A * p < 2 * m ∧
      10 ^ (n.primeFactors.card - 1) < n ∧ 12 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      2 * L ∣ n - 1 ∧ 2 ∣ L ∧ ¬ (3 ∣ L) ∧ ¬ (5 ∣ L) ∧
      (4397 : ℚ) / 750 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
      ((L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3))) := by
  have hn0 : n ≠ 0 := hsqf.ne_zero
  have hcard_ge2002 : 2002 ≤ n.primeFactors.card :=
    le_trans (by decide : 2002 ≤ 10 ^ 4)
      (le_trans (Nat.pow_le_pow_right (by decide) (by decide : 4 ≤ 10)) hcard10)
  have hnon : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let q := n.primeFactors.max' hnon
  have hq_mem : q ∈ n.primeFactors := Finset.max'_mem _ hnon
  have hq_max : ∀ r ∈ n.primeFactors, r ≤ q := fun r hr => Finset.le_max' _ r hr
  have hnon_er : (n.primeFactors.erase q).Nonempty := by
    have hcard_er : (n.primeFactors.erase q).card = n.primeFactors.card - 1 :=
      Finset.card_erase_of_mem hq_mem
    exact Finset.card_pos.mp (by omega)
  let p := (n.primeFactors.erase q).max' hnon_er
  have hp_er : p ∈ n.primeFactors.erase q := Finset.max'_mem _ hnon_er
  have hp_ne_q : p ≠ q := (Finset.mem_erase.mp hp_er).1
  have hp_mem : p ∈ n.primeFactors := (Finset.mem_erase.mp hp_er).2
  have hp_max : ∀ r ∈ n.primeFactors.erase q, r ≤ p := fun r hr => Finset.le_max' _ r hr
  have hp_lt_q : p < q := lt_of_le_of_ne (hq_max p hp_mem) hp_ne_q
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hp_2000 : 2000 < p := by
    have hsub : n.primeFactors.erase q ⊆ Finset.Icc 1 p := fun r hr => by
      have hr_mem : r ∈ n.primeFactors := (Finset.mem_erase.mp hr).2
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hr_mem).pos, hp_max r hr⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hq_mem, Nat.card_Icc] at hle
    omega
  have hq_2000 : 2000 < q := by omega
  have hp_mod30 : p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29 := by
    rcases hprimes p hp_mem with h3eq | h5eq | h17 | h23 | h29
    · omega
    · omega
    · exact Or.inl h17
    · exact Or.inr (Or.inl h23)
    · exact Or.inr (Or.inr h29)
  have hq_mod30 : q % 30 = 17 ∨ q % 30 = 23 ∨ q % 30 = 29 := by
    rcases hprimes q hq_mem with h3eq | h5eq | h17 | h23 | h29
    · omega
    · omega
    · exact Or.inl h17
    · exact Or.inr (Or.inl h23)
    · exact Or.inr (Or.inr h29)
  have hp_odd : p % 2 = 1 := by omega
  have hq_odd : q % 2 = 1 := by omega
  have hp3 : p % 3 = 2 := by omega
  have hq3 : q % 3 = 2 := by omega
  have hq5 : q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
  have hpq_cop : Nat.Coprime p q := (Nat.coprime_primes hp_pr hq_pr).mpr hp_ne_q
  have hpq_dvd : p * q ∣ n :=
    hpq_cop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp_mem)
      (Nat.dvd_of_mem_primeFactors hq_mem)
  let m := n / (p * q)
  have hm_eq : m * (p * q) = n := Nat.div_mul_cancel hpq_dvd
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpq_dvd)
    (Nat.mul_pos hp_pr.pos hq_pr.pos)
  have hm0 : m ≠ 0 := hm_pos.ne'
  have hm_pf_eq : m.primeFactors = (n.primeFactors.erase q).erase p := by
    have h1 : n.primeFactors = (m * p).primeFactors ∪ q.primeFactors := by
      rw [← hm_eq, ← mul_assoc, Nat.primeFactors_mul (mul_ne_zero hm0 hp_pr.ne_zero) hq_pr.ne_zero]
    have hmp_cop : Nat.Coprime (m * p) q := by
      have hsq_pq : Squarefree ((m * p) * q) := by rwa [mul_assoc, hm_eq]
      exact (Nat.squarefree_mul_iff.mp hsq_pq).1
    have hq_not_mp : q ∉ (m * p).primeFactors := fun hq_in =>
      (hq_pr.coprime_iff_not_dvd.mp hmp_cop.symm) (Nat.dvd_of_mem_primeFactors hq_in)
    have h2 : n.primeFactors.erase q = (m * p).primeFactors := by
      rw [h1, hq_pr.primeFactors, Finset.union_comm, Finset.singleton_union,
        Finset.erase_insert hq_not_mp]
    have hmp_sqf : Squarefree (m * p) :=
      hsqf.squarefree_of_dvd ⟨q, by rw [← hm_eq, mul_assoc]⟩
    have hm_p_cop : Nat.Coprime m p := (Nat.squarefree_mul_iff.mp hmp_sqf).1
    have hp_not_m : p ∉ m.primeFactors := fun hp_in =>
      (hp_pr.coprime_iff_not_dvd.mp hm_p_cop.symm) (Nat.dvd_of_mem_primeFactors hp_in)
    rw [h2, Nat.primeFactors_mul hm0 hp_pr.ne_zero, hp_pr.primeFactors, Finset.union_comm,
      Finset.singleton_union, Finset.erase_insert hp_not_m]
  have hm_pf_sub : m.primeFactors ⊆ n.primeFactors := fun r hr => by
    rw [hm_pf_eq] at hr
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
  have h3_in_m : 3 ∈ m.primeFactors := by
    rw [hm_pf_eq]
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega,
      Nat.mem_primeFactors.mpr ⟨by decide, h3, hn0⟩⟩⟩
  have h5_in_m : 5 ∈ m.primeFactors := by
    rw [hm_pf_eq]
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega,
      Nat.mem_primeFactors.mpr ⟨by decide, h5, hn0⟩⟩⟩
  have h3_dvd_m : 3 ∣ m := Nat.dvd_of_mem_primeFactors h3_in_m
  let D := ∑ r ∈ m.primeFactors, m / r
  let A := m - D % m
  have hint : ∑ r ∈ n.primeFactors, n / r = 2 * n + 1 := sum_div_eq_mul_add_one_loc hn0 hsum
  have hnq_eq : n / q = m * p := by
    rw [← hm_eq, ← mul_assoc, Nat.mul_div_cancel _ hq_pr.pos]
  have hnp_eq : n / p = m * q := by
    rw [← hm_eq, mul_comm p q, ← mul_assoc, Nat.mul_div_cancel _ hp_pr.pos]
  have hsum_rel : ∑ r ∈ n.primeFactors, n / r = m * (p + q) + p * q * D := by
    have h1 := (Finset.add_sum_erase n.primeFactors (fun r => n / r) hq_mem).symm
    have h2 := (Finset.add_sum_erase (n.primeFactors.erase q) (fun r => n / r) hp_er).symm
    rw [← hm_pf_eq] at h2
    have hm_terms : ∑ r ∈ m.primeFactors, n / r = p * q * D := by
      dsimp only [D]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_dvd : r ∣ m := Nat.dvd_of_mem_primeFactors hr
      calc n / r = (m * (p * q)) / r := by rw [hm_eq]
        _ = (p * q * m) / r := by rw [mul_comm m (p * q)]
        _ = p * q * (m / r) := Nat.mul_div_assoc (p * q) hr_dvd
    rw [h1, h2, hnq_eq, hnp_eq, hm_terms]
    ring
  have hbal_eq : 2 * m * (p * q) + 1 = m * (p + q) + p * q * D := by
    calc 2 * m * (p * q) + 1 = 2 * n + 1 := by rw [← hm_eq]; ring
      _ = ∑ r ∈ n.primeFactors, n / r := hint.symm
      _ = m * (p + q) + p * q * D := hsum_rel
  have hn12 : (m * (p * q)) % 12 = 9 := by rw [hm_eq]; omega
  obtain ⟨hbal, hDA, hAp_lt_2m, hA12⟩ := cofactor_balance_and_mod12 hm_pos h3_dvd_m hn12
    hp_odd hq_odd hp3 hq3 hp_lt_q (by omega) rfl hbal_eq
  obtain ⟨u, hu⟩ := hdvd q hq_mem
  rw [hnq_eq] at hu
  have hmp_pos : 1 ≤ m * p := Nat.mul_pos hm_pos hp_pr.pos
  have hmp_eq : m * p = q * (q - 1) * u + 1 := by omega
  obtain ⟨t, ht⟩ := hdvd p hp_mem
  rw [hnp_eq] at ht
  have hmq_pos : 1 ≤ m * q := Nat.mul_pos hm_pos hq_pr.pos
  have hmq_eq : m * q = p * (p - 1) * t + 1 := by omega
  obtain ⟨_, _, h7q_lt_m, _, hA17, hm_lt_Ap, h2p_lt_A2, h2m_lt_A3, hn_lt_A8, hdiff_bound⟩ :=
    cofactor_size_and_diff_bounds (by omega : n % 9 = 3) (by omega : n % 5 = 0)
      hp_odd hq_odd hp3 hq3 hq5 (by omega : 100 < p) hp_lt_q hm_eq hbal hAp_lt_2m hA12
      hmp_eq hmq_eq
  have hdiff_prod : (A * p - m) * (A * q - m) = m ^ 2 - A :=
    cofactor_diff_prod_eq hm_lt_Ap hp_lt_q hp_2000 hm_pos hAp_lt_2m hbal
  let L := m.primeFactors.lcm (fun r => (r - 1) / 2)
  have h2L_dvd : 2 * L ∣ n - 1 := by
    refine twice_halfKorseltLcm_dvd h3_in_m (fun r hr => ?_) (fun r hr => ?_)
    · have hr_mem : r ∈ n.primeFactors := hm_pf_sub hr
      have hr_dvd : r ∣ n := Nat.dvd_of_mem_primeFactors hr_mem
      have hr2 : r % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
        · have : n % 2 = 0 := by rw [← Nat.div_mul_cancel hr_dvd, Nat.mul_mod, h0]; simp
          have : n % 2 = 1 := Nat.odd_iff.mp hodd
          omega
        · exact h1
      exact Nat.odd_iff.mpr hr2
    · have hr_mem : r ∈ n.primeFactors := hm_pf_sub hr
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
      have hr_dvd : r ∣ n := Nat.dvd_of_mem_primeFactors hr_mem
      have hr1_np : r - 1 ∣ n / r - 1 := (dvd_mul_left (r - 1) r).trans (hdvd r hr_mem)
      have hn_pos : 1 ≤ n := by omega
      have hnp_pos : 1 ≤ n / r := Nat.div_pos (Nat.le_of_dvd hn_pos hr_dvd) hr_pr.pos
      have hid : n - 1 = r * (n / r - 1) + (r - 1) := by
        have hmul : r * (n / r) = n := Nat.mul_div_cancel' hr_dvd
        have hmul_sub : r * (n / r - 1) + r = n := by
          calc r * (n / r - 1) + r = r * (n / r - 1 + 1) := by ring
            _ = r * (n / r) := by rw [Nat.sub_add_cancel hnp_pos]
            _ = n := hmul
        have hr1 : 1 ≤ r := hr_pr.one_lt.le
        omega
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_right hr1_np r) (dvd_refl _)
  have h2L : 2 ∣ L := dvd_trans (by decide : 2 ∣ (5 - 1) / 2) (Finset.dvd_lcm h5_in_m)
  have hL3 : ¬ (3 ∣ L) := by
    refine not_prime_dvd_finset_lcm Nat.prime_three m.primeFactors (fun r => (r - 1) / 2) ?_
    intro r hr
    by_cases hr3 : r = 3
    · subst hr3; decide
    · have hr_mem : r ∈ n.primeFactors := hm_pf_sub hr
      rcases hprimes r hr_mem with h | rfl | h17 | h23 | h29 <;> first | exact absurd h hr3 | omega
  have hL5 : ¬ (5 ∣ L) := by
    refine not_prime_dvd_finset_lcm (by decide : Nat.Prime 5) m.primeFactors (fun r => (r - 1) / 2) ?_
    intro r hr
    have hr_mem : r ∈ n.primeFactors := hm_pf_sub hr
    rcases hprimes r hr_mem with rfl | rfl | h17 | h23 | h29 <;> first | decide | omega
  have hL0 : L ≠ 0 := by
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    rcases h0 with ⟨r, hr, hr0⟩
    have hr3 : 3 ≤ r := by
      have hr_mem := hm_pf_sub hr
      rcases hprimes r hr_mem with rfl | rfl | h17 | h23 | h29 <;> omega
    omega
  have hL_sum : (4397 : ℚ) / 750 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) :=
    L_sum_divisors_gt hn0 hq_mem hp_er hm_pf_eq hm_pf_sub h3_in_m h5_in_m hprimes
      hp_2000 hq_2000 hsum rfl hL0 hL3
  have hdisc : (L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3)) := by
    have hbalZ : (A : ℤ) * ((p : ℤ) * q) + 1 = m * ((p : ℤ) + q) := by exact_mod_cast hbal
    have hKZ : (L : ℤ) ∣ (m : ℤ) * ((p : ℤ) * q) - 1 := by
      have hL_dvd_n1 : L ∣ n - 1 := (dvd_mul_left L 2).trans h2L_dvd
      have hn_pos : 1 ≤ n := by omega
      have h1Z : (L : ℤ) ∣ ((n - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hL_dvd_n1
      rw [Nat.cast_sub hn_pos, Nat.cast_one] at h1Z
      have hnm : (n : ℤ) = (m : ℤ) * ((p : ℤ) * q) := by exact_mod_cast hm_eq.symm
      rwa [← hnm]
    exact cofactor_discriminant_square hbalZ hKZ
  exact ⟨p, q, hp_mem, hq_mem, hp_lt_q, hq_max, hp_max,
    hbal, hA12, hA17, hDA, h2p_lt_A2, h2m_lt_A3, h7q_lt_m, hn_lt_A8, hm_lt_Ap, hAp_lt_2m,
    ten_pow_card_sub_one_lt hn0 hsqf h3 h5 hcard10 hprimes, hdiff_bound, hdiff_prod,
    h2L_dvd, h2L, hL3, hL5, hL_sum, hdisc⟩

private lemma crt_uniqueness_of_lt {n m p q A L : ℕ}
    (hodd_m : Odd m) (hm1 : 1 < m) (hm_eq : m * (p * q) = n)
    (hpq : p < q) (hp_pos : 0 < p) (hq_pos : 0 < q)
    (hbal : A * (p * q) + 1 = m * (p + q))
    (hL_dvd : 2 * L ∣ n - 1) (hlt : p * q < 2 * m * L) :
    ∀ p' q' : ℕ, p' < q' → p' * q' < 2 * m * L → A * (p' * q') + 1 = m * (p' + q') →
      2 * L ∣ m * (p' * q') - 1 → p' = p ∧ q' = q := by
  intro p' q' hpq' hlt' hbal' hL'
  have hcop_mA : Nat.Coprime m A := by
    refine Nat.coprime_of_dvd fun k hk hkm hkA => ?_
    have hk_lhs : k ∣ m * (p + q) := hkm.mul_right (p + q)
    have hk_a : k ∣ A * (p * q) := hkA.mul_right (p * q)
    rw [← hbal] at hk_lhs
    exact hk.not_dvd_one ((Nat.dvd_add_right hk_a).mp hk_lhs)
  have hpq_pos : 1 ≤ p * q := Nat.mul_pos hp_pos hq_pos
  have hmpq_pos : 1 ≤ m * (p * q) := Nat.mul_pos (by omega) hpq_pos
  have hpq'_pos : 1 ≤ p' * q' := by
    by_contra h0
    have hz : p' * q' = 0 := by omega
    rw [hz, mul_zero, zero_add] at hbal'
    have hmdvd1 : m ∣ 1 := ⟨p' + q', hbal'⟩
    have := Nat.le_of_dvd (by decide) hmdvd1
    omega
  have hmpq'_pos : 1 ≤ m * (p' * q') := Nat.mul_pos (by omega) hpq'_pos
  have hL_pos : 0 < L := by
    by_contra h0
    have hz : L = 0 := by omega
    rw [hz, mul_zero] at hlt
    omega
  have hcop_Lm : Nat.Coprime L m := by
    refine Nat.coprime_of_dvd fun k hk hkL hkm => ?_
    have hk_n1 : k ∣ n - 1 := hkL.trans ((dvd_mul_left L 2).trans hL_dvd)
    have hk_n : k ∣ n := by rw [← hm_eq]; exact hkm.mul_right (p * q)
    have hn1 : 1 ≤ n := hm_eq ▸ hmpq_pos
    have hk1 : k ∣ 1 := by
      have := Nat.dvd_sub hk_n hk_n1
      rwa [Nat.sub_sub_self hn1] at this
    exact hk.not_dvd_one hk1
  have hcop_2m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2m => by
    obtain ⟨t, ht⟩ := h2m
    obtain ⟨s, hs⟩ := hodd_m
    omega
  have hcop_2Lm : Nat.Coprime (2 * L) m := hcop_2m.mul_left hcop_Lm
  have hm_dvd_diff : (m : ℤ) ∣ (p' * q' : ℤ) - (p * q : ℤ) := by
    have hdvd_A : (m : ℤ) ∣ (A : ℤ) * ((p' * q' : ℤ) - (p * q : ℤ)) := by
      refine ⟨(p' + q' : ℤ) - (p + q : ℤ), ?_⟩
      have hb1 : (A : ℤ) * (p * q : ℤ) + 1 = (m : ℤ) * (p + q : ℤ) := by exact_mod_cast hbal
      have hb2 : (A : ℤ) * (p' * q' : ℤ) + 1 = (m : ℤ) * (p' + q' : ℤ) := by exact_mod_cast hbal'
      linarith
    have hcopZ : IsCoprime (m : ℤ) (A : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop_mA
    exact hcopZ.dvd_of_dvd_mul_left hdvd_A
  have h2L_dvd_diff : ((2 * L : ℕ) : ℤ) ∣ (p' * q' : ℤ) - (p * q : ℤ) := by
    have hdvd_m : ((2 * L : ℕ) : ℤ) ∣ (m : ℤ) * ((p' * q' : ℤ) - (p * q : ℤ)) := by
      have h1 : 2 * L ∣ m * (p * q) - 1 := by rwa [hm_eq]
      have h1z : ((2 * L : ℕ) : ℤ) ∣ (m : ℤ) * (p * q : ℤ) - 1 := by
        have h := Int.natCast_dvd_natCast.mpr h1
        rwa [Nat.cast_sub hmpq_pos, Nat.cast_mul, Nat.cast_one] at h
      have h2z : ((2 * L : ℕ) : ℤ) ∣ (m : ℤ) * (p' * q' : ℤ) - 1 := by
        have h := Int.natCast_dvd_natCast.mpr hL'
        rwa [Nat.cast_sub hmpq'_pos, Nat.cast_mul, Nat.cast_one] at h
      obtain ⟨u, hu⟩ := h2z
      obtain ⟨v, hv⟩ := h1z
      refine ⟨u - v, ?_⟩
      linear_combination hu - hv
    have hcopZ : IsCoprime ((2 * L : ℕ) : ℤ) (m : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop_2Lm
    exact hcopZ.dvd_of_dvd_mul_left hdvd_m
  have h2mL_dvd_diff : ((m * (2 * L) : ℕ) : ℤ) ∣ (p' * q' : ℤ) - (p * q : ℤ) := by
    have hcopZ : IsCoprime (m : ℤ) ((2 * L : ℕ) : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop_2Lm.symm
    rw [Nat.cast_mul]
    exact hcopZ.mul_dvd hm_dvd_diff h2L_dvd_diff
  have hprod_eq : p' * q' = p * q := by
    obtain ⟨k, hk⟩ := h2mL_dvd_diff
    have hpq_nn : (0 : ℤ) ≤ (p * q : ℤ) := Int.natCast_nonneg _
    have hpq'_nn : (0 : ℤ) ≤ (p' * q' : ℤ) := Int.natCast_nonneg _
    have hlt_Z : (p' * q' : ℤ) < (m * (2 * L) : ℕ) := by
      have : p' * q' < m * (2 * L) := by linarith
      exact_mod_cast this
    have hlt_Z2 : (p * q : ℤ) < (m * (2 * L) : ℕ) := by
      have : p * q < m * (2 * L) := by linarith
      exact_mod_cast this
    have hk0 : k = 0 := by nlinarith
    have heqZ : (p' * q' : ℤ) = (p * q : ℤ) := by rw [hk0, mul_zero] at hk; linarith
    exact_mod_cast heqZ
  have hsum_eq : p' + q' = p + q := by
    have hmul : m * (p' + q') = m * (p + q) := by
      rw [← hbal', ← hbal, hprod_eq]
    exact mul_left_cancel₀ (by omega : m ≠ 0) hmul
  have hdiff_sq : ((q' : ℤ) - (p' : ℤ)) ^ 2 = ((q : ℤ) - (p : ℤ)) ^ 2 := by
    have hs : (p' : ℤ) + (q' : ℤ) = (p : ℤ) + (q : ℤ) := by exact_mod_cast hsum_eq
    have hp : (p' : ℤ) * (q' : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hprod_eq
    calc ((q' : ℤ) - (p' : ℤ)) ^ 2
        = ((p' : ℤ) + (q' : ℤ)) ^ 2 - 4 * ((p' : ℤ) * (q' : ℤ)) := by ring
      _ = ((p : ℤ) + (q : ℤ)) ^ 2 - 4 * ((p : ℤ) * (q : ℤ)) := by rw [hs, hp]
      _ = ((q : ℤ) - (p : ℤ)) ^ 2 := by ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdiff_sq with heq | hneg
  · exact ⟨by omega, by omega⟩
  · exfalso; omega

private lemma small_L_bounds_of_le {m p q A L : ℕ}
    (hL_pos : 0 < L) (h7q : 7 * q < m) (h2p : 2 * p < A ^ 2)
    (hle : 2 * m * L ≤ p * q) :
    14 * L < p ∧ 28 * L < A ^ 2 := by
  have h1 : 14 * L * q < 2 * m * L := by
    have h7 : (7 * q) * (2 * L) < m * (2 * L) := Nat.mul_lt_mul_of_pos_right h7q (by omega)
    linarith [show 14 * L * q = 7 * q * (2 * L) by ring, show 2 * m * L = m * (2 * L) by ring]
  have h2 : 14 * L * q < p * q := lt_of_lt_of_le h1 hle
  have h14L : 14 * L < p := Nat.lt_of_mul_lt_mul_right h2
  have h28L : 28 * L < A ^ 2 := by omega
  exact ⟨h14L, h28L⟩

private lemma mod_1800_split {n : ℕ} (h900 : n % 900 = 705) :
    n % 1800 = 705 ∨ n % 1800 = 1605 := by omega

private lemma not_mod8_1_and_not_4_dvd_L {n L : ℕ}
    (hn1800 : n % 1800 = 1605)
    (hdvd : ∀ r ∈ n.primeFactors, r * (r - 1) ∣ (n / r - 1))
    (h2L_dvd : 2 * L ∣ n - 1) :
    (∀ r ∈ n.primeFactors, r % 8 ≠ 1) ∧ ¬ (4 ∣ L) := by
  have hn1 : 1 ≤ n := by omega
  refine ⟨fun r hr hr8 => ?_, fun h4 => ?_⟩
  · have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ n := Nat.dvd_of_mem_primeFactors hr
    have hr1_np : r - 1 ∣ n / r - 1 := (dvd_mul_left (r - 1) r).trans (hdvd r hr)
    have hnp_pos : 1 ≤ n / r := Nat.div_pos (Nat.le_of_dvd hn1 hr_dvd) hr_pr.pos
    have hid : n - 1 = r * (n / r - 1) + (r - 1) := by
      have hmul : r * (n / r) = n := Nat.mul_div_cancel' hr_dvd
      have hmul_sub : r * (n / r - 1) + r = n := by
        calc r * (n / r - 1) + r = r * (n / r - 1 + 1) := by ring
          _ = r * (n / r) := by rw [Nat.sub_add_cancel hnp_pos]
          _ = n := hmul
      have hr1 : 1 ≤ r := hr_pr.one_lt.le
      omega
    have hr1_n1 : r - 1 ∣ n - 1 := by
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_right hr1_np r) (dvd_refl _)
    have h8_r1 : 8 ∣ r - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have h8_n1 : 8 ∣ n - 1 := h8_r1.trans hr1_n1
    omega
  · have h8_n1 : 8 ∣ n - 1 :=
      (show 8 = 2 * 4 by rfl) ▸ (Nat.mul_dvd_mul_left 2 h4).trans h2L_dvd
    omega

/- ## Section 3: Reduction hypotheses and main theorem -/

def H1 : Prop :=
  ∀ n : ℕ, let P := n.primeFactors;
  n.Composite → Squarefree n → Odd n → 3 ∣ n → 5 ∣ n →
  n % 1800 = 705 →
  10 ^ 10 ≤ P.card →
  4 ∣ (P.filter (fun p => p % 4 = 3)).card →
  4 ≤ (P.filter (fun p => p % 4 = 3)).card →
  (∀ p ∈ P, p = 3 ∨ p = 5 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29) →
  (∀ p ∈ P, p * (p - 1) ∣ (n / p - 1)) →
  (∀ p ∈ P, ∀ q ∈ P, ¬ (p ∣ (q - 1))) →
  P.card % 8 = 3 →
  (P.filter (fun p => p % 4 = 1)).card % 4 = 3 →
  n % 27 = (9 * (P.card + 1) + 3) % 27 →
  ((P.filter (fun p => p % 30 = 17)).card + 3 * (P.filter (fun p => p % 30 = 23)).card + 2 * (P.filter (fun p => p % 30 = 29)).card) % 4 = 1 →
  2 ∣ (P.filter (fun p => p % 30 = 29)).card →
  n % 125 = (25 * (2 * (P.filter (fun p => p % 30 = 17)).card + 3 * (P.filter (fun p => p % 30 = 23)).card + (P.filter (fun p => p % 30 = 29)).card) + 5) % 125 →
  ∑ p ∈ P, (1 / (p : ℚ)) - 1 / (n : ℚ) = 2 →
  (∃ p q : ℕ, p ∈ P ∧ q ∈ P ∧ p < q ∧ (∀ r ∈ P, r ≤ q) ∧ (∀ r ∈ P.erase q, r ≤ p) ∧
    let m := n / (p * q); let D := ∑ r ∈ m.primeFactors, m / r; let A := m - D % m; let L := m.primeFactors.lcm (fun r => (r - 1) / 2);
    A * (p * q) + 1 = m * (p + q) ∧ A % 12 = 5 ∧ 17 ≤ A ∧ D + A = 2 * m ∧
    2 * p < A ^ 2 ∧ 2 * m < A ^ 3 ∧ 7 * q < m ∧ n < A ^ 8 ∧ m < A * p ∧ A * p < 2 * m ∧
    10 ^ (P.card - 1) < n ∧ 12 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧ (A * p - m) * (A * q - m) = m ^ 2 - A ∧
    2 * L ∣ n - 1 ∧ 2 ∣ L ∧ ¬ (3 ∣ L) ∧ ¬ (5 ∣ L) ∧ (4397 : ℚ) / 750 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
    ((L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3))) ∧
    p * q < 2 * m * L ∧
    ∀ p' q' : ℕ, p' < q' → p' * q' < 2 * m * L → A * (p' * q') + 1 = m * (p' + q') → 2 * L ∣ m * (p' * q') - 1 → p' = p ∧ q' = q) →
  False

def H2 : Prop :=
  ∀ n : ℕ, let P := n.primeFactors;
  n.Composite → Squarefree n → Odd n → 3 ∣ n → 5 ∣ n →
  n % 1800 = 705 →
  10 ^ 10 ≤ P.card →
  4 ∣ (P.filter (fun p => p % 4 = 3)).card →
  4 ≤ (P.filter (fun p => p % 4 = 3)).card →
  (∀ p ∈ P, p = 3 ∨ p = 5 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29) →
  (∀ p ∈ P, p * (p - 1) ∣ (n / p - 1)) →
  (∀ p ∈ P, ∀ q ∈ P, ¬ (p ∣ (q - 1))) →
  P.card % 8 = 3 →
  (P.filter (fun p => p % 4 = 1)).card % 4 = 3 →
  n % 27 = (9 * (P.card + 1) + 3) % 27 →
  ((P.filter (fun p => p % 30 = 17)).card + 3 * (P.filter (fun p => p % 30 = 23)).card + 2 * (P.filter (fun p => p % 30 = 29)).card) % 4 = 1 →
  2 ∣ (P.filter (fun p => p % 30 = 29)).card →
  n % 125 = (25 * (2 * (P.filter (fun p => p % 30 = 17)).card + 3 * (P.filter (fun p => p % 30 = 23)).card + (P.filter (fun p => p % 30 = 29)).card) + 5) % 125 →
  ∑ p ∈ P, (1 / (p : ℚ)) - 1 / (n : ℚ) = 2 →
  (∃ p q : ℕ, p ∈ P ∧ q ∈ P ∧ p < q ∧ (∀ r ∈ P, r ≤ q) ∧ (∀ r ∈ P.erase q, r ≤ p) ∧
    let m := n / (p * q); let D := ∑ r ∈ m.primeFactors, m / r; let A := m - D % m; let L := m.primeFactors.lcm (fun r => (r - 1) / 2);
    A * (p * q) + 1 = m * (p + q) ∧ A % 12 = 5 ∧ 17 ≤ A ∧ D + A = 2 * m ∧
    2 * p < A ^ 2 ∧ 2 * m < A ^ 3 ∧ 7 * q < m ∧ n < A ^ 8 ∧ m < A * p ∧ A * p < 2 * m ∧
    10 ^ (P.card - 1) < n ∧ 12 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧ (A * p - m) * (A * q - m) = m ^ 2 - A ∧
    2 * L ∣ n - 1 ∧ 2 ∣ L ∧ ¬ (3 ∣ L) ∧ ¬ (5 ∣ L) ∧ (4397 : ℚ) / 750 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
    ((L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3))) ∧
    2 * m * L ≤ p * q ∧ 14 * L < p ∧ 28 * L < A ^ 2) →
  False

def H3 : Prop :=
  ∀ n : ℕ, let P := n.primeFactors;
  n.Composite → Squarefree n → Odd n → 3 ∣ n → 5 ∣ n →
  n % 1800 = 1605 →
  10 ^ 10 ≤ P.card →
  4 ∣ (P.filter (fun p => p % 4 = 3)).card →
  4 ≤ (P.filter (fun p => p % 4 = 3)).card →
  (∀ p ∈ P, p = 3 ∨ p = 5 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29) →
  (∀ p ∈ P, p * (p - 1) ∣ (n / p - 1)) →
  (∀ p ∈ P, ∀ q ∈ P, ¬ (p ∣ (q - 1))) →
  P.card % 8 = 3 →
  (P.filter (fun p => p % 4 = 1)).card % 4 = 3 →
  n % 27 = (9 * (P.card + 1) + 3) % 27 →
  ((P.filter (fun p => p % 30 = 17)).card + 3 * (P.filter (fun p => p % 30 = 23)).card + 2 * (P.filter (fun p => p % 30 = 29)).card) % 4 = 1 →
  2 ∣ (P.filter (fun p => p % 30 = 29)).card →
  n % 125 = (25 * (2 * (P.filter (fun p => p % 30 = 17)).card + 3 * (P.filter (fun p => p % 30 = 23)).card + (P.filter (fun p => p % 30 = 29)).card) + 5) % 125 →
  ∑ p ∈ P, (1 / (p : ℚ)) - 1 / (n : ℚ) = 2 →
  (∀ r ∈ P, r % 8 ≠ 1) →
  (∃ p q : ℕ, p ∈ P ∧ q ∈ P ∧ p < q ∧ (∀ r ∈ P, r ≤ q) ∧ (∀ r ∈ P.erase q, r ≤ p) ∧
    let m := n / (p * q); let D := ∑ r ∈ m.primeFactors, m / r; let A := m - D % m; let L := m.primeFactors.lcm (fun r => (r - 1) / 2);
    A * (p * q) + 1 = m * (p + q) ∧ A % 12 = 5 ∧ 17 ≤ A ∧ D + A = 2 * m ∧
    2 * p < A ^ 2 ∧ 2 * m < A ^ 3 ∧ 7 * q < m ∧ n < A ^ 8 ∧ m < A * p ∧ A * p < 2 * m ∧
    10 ^ (P.card - 1) < n ∧ 12 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧ (A * p - m) * (A * q - m) = m ^ 2 - A ∧
    2 * L ∣ n - 1 ∧ 2 ∣ L ∧ ¬ (3 ∣ L) ∧ ¬ (4 ∣ L) ∧ ¬ (5 ∣ L) ∧ (4397 : ℚ) / 750 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
    ((L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3))) ∧
    p * q < 2 * m * L ∧
    ∀ p' q' : ℕ, p' < q' → p' * q' < 2 * m * L → A * (p' * q') + 1 = m * (p' + q') → 2 * L ∣ m * (p' * q') - 1 → p' = p ∧ q' = q) →
  False

def H4 : Prop :=
  ∀ n : ℕ, let P := n.primeFactors;
  n.Composite → Squarefree n → Odd n → 3 ∣ n → 5 ∣ n →
  n % 1800 = 1605 →
  10 ^ 10 ≤ P.card →
  4 ∣ (P.filter (fun p => p % 4 = 3)).card →
  4 ≤ (P.filter (fun p => p % 4 = 3)).card →
  (∀ p ∈ P, p = 3 ∨ p = 5 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29) →
  (∀ p ∈ P, p * (p - 1) ∣ (n / p - 1)) →
  (∀ p ∈ P, ∀ q ∈ P, ¬ (p ∣ (q - 1))) →
  P.card % 8 = 3 →
  (P.filter (fun p => p % 4 = 1)).card % 4 = 3 →
  n % 27 = (9 * (P.card + 1) + 3) % 27 →
  ((P.filter (fun p => p % 30 = 17)).card + 3 * (P.filter (fun p => p % 30 = 23)).card + 2 * (P.filter (fun p => p % 30 = 29)).card) % 4 = 1 →
  2 ∣ (P.filter (fun p => p % 30 = 29)).card →
  n % 125 = (25 * (2 * (P.filter (fun p => p % 30 = 17)).card + 3 * (P.filter (fun p => p % 30 = 23)).card + (P.filter (fun p => p % 30 = 29)).card) + 5) % 125 →
  ∑ p ∈ P, (1 / (p : ℚ)) - 1 / (n : ℚ) = 2 →
  (∀ r ∈ P, r % 8 ≠ 1) →
  (∃ p q : ℕ, p ∈ P ∧ q ∈ P ∧ p < q ∧ (∀ r ∈ P, r ≤ q) ∧ (∀ r ∈ P.erase q, r ≤ p) ∧
    let m := n / (p * q); let D := ∑ r ∈ m.primeFactors, m / r; let A := m - D % m; let L := m.primeFactors.lcm (fun r => (r - 1) / 2);
    A * (p * q) + 1 = m * (p + q) ∧ A % 12 = 5 ∧ 17 ≤ A ∧ D + A = 2 * m ∧
    2 * p < A ^ 2 ∧ 2 * m < A ^ 3 ∧ 7 * q < m ∧ n < A ^ 8 ∧ m < A * p ∧ A * p < 2 * m ∧
    10 ^ (P.card - 1) < n ∧ 12 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧ (A * p - m) * (A * q - m) = m ^ 2 - A ∧
    2 * L ∣ n - 1 ∧ 2 ∣ L ∧ ¬ (3 ∣ L) ∧ ¬ (4 ∣ L) ∧ ¬ (5 ∣ L) ∧ (4397 : ℚ) / 750 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
    ((L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3))) ∧
    2 * m * L ≤ p * q ∧ 14 * L < p ∧ 28 * L < A ^ 2) →
  False

lemma main_core {n p q m D A L : ℕ}
    (hm_def : m = n / (p * q)) (hD_def : D = ∑ r ∈ m.primeFactors, m / r)
    (hA_def : A = m - D % m) (hL_def : L = m.primeFactors.lcm (fun r => (r - 1) / 2))
    (hcomp : n.Composite) (hsqf : Squarefree n) (hodd : Odd n) (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (h900 : n % 900 = 705) (hcard10 : 10 ^ 10 ≤ n.primeFactors.card)
    (h4r3 : 4 ∣ (n.primeFactors.filter (fun p => p % 4 = 3)).card)
    (h4le : 4 ≤ (n.primeFactors.filter (fun p => p % 4 = 3)).card)
    (hprimes : ∀ p ∈ n.primeFactors, p = 3 ∨ p = 5 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29)
    (hdvd : ∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1))
    (hnorm : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1)))
    (hcard8 : n.primeFactors.card % 8 = 3)
    (hr1_4 : (n.primeFactors.filter (fun p => p % 4 = 1)).card % 4 = 3)
    (hn27 : n % 27 = (9 * (n.primeFactors.card + 1) + 3) % 27)
    (hmod4 : ((n.primeFactors.filter (fun p => p % 30 = 17)).card +
      3 * (n.primeFactors.filter (fun p => p % 30 = 23)).card +
      2 * (n.primeFactors.filter (fun p => p % 30 = 29)).card) % 4 = 1)
    (hc29 : 2 ∣ (n.primeFactors.filter (fun p => p % 30 = 29)).card)
    (h125 : n % 125 = (25 * (2 * (n.primeFactors.filter (fun p => p % 30 = 17)).card +
      3 * (n.primeFactors.filter (fun p => p % 30 = 23)).card +
      (n.primeFactors.filter (fun p => p % 30 = 29)).card) + 5) % 125)
    (hsum : ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = 2)
    (hp_mem : p ∈ n.primeFactors) (hq_mem : q ∈ n.primeFactors) (hpq : p < q)
    (hq_max : ∀ r ∈ n.primeFactors, r ≤ q) (hp_max : ∀ r ∈ n.primeFactors.erase q, r ≤ p)
    (hbal : A * (p * q) + 1 = m * (p + q)) (hA12 : A % 12 = 5) (hA17 : 17 ≤ A)
    (hDA : D + A = 2 * m) (h2p_lt_A2 : 2 * p < A ^ 2) (h2m_lt_A3 : 2 * m < A ^ 3)
    (h7q_lt_m : 7 * q < m) (hn_lt_A8 : n < A ^ 8) (hm_lt_Ap : m < A * p) (hAp_lt_2m : A * p < 2 * m)
    (hpow : 10 ^ (n.primeFactors.card - 1) < n) (hdiff_bound : 12 * A * ((q - p) / 2) ^ 2 < m ^ 2)
    (hdiff_prod : (A * p - m) * (A * q - m) = m ^ 2 - A)
    (h2L_dvd : 2 * L ∣ n - 1) (h2L : 2 ∣ L) (hL3 : ¬ (3 ∣ L)) (hL5 : ¬ (5 ∣ L))
    (hL_sum : (4397 : ℚ) / 750 < ∑ d ∈ L.divisors, (1 / (d : ℚ)))
    (hdisc : (L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3)))
    (hH1 : H1) (hH2 : H2) (hH3 : H3) (hH4 : H4) : False := by
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hp_pos : 0 < p := hp_pr.pos
  have hq_pos : 0 < q := hq_pr.pos
  have hpq_cop : Nat.Coprime p q := (Nat.coprime_primes hp_pr hq_pr).mpr hpq.ne
  have hpq_dvd : p * q ∣ n :=
    hpq_cop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp_mem)
      (Nat.dvd_of_mem_primeFactors hq_mem)
  have hm_eq : m * (p * q) = n := by rw [hm_def]; exact Nat.div_mul_cancel hpq_dvd
  have hodd_m : Odd m := (Nat.odd_mul.mp (hm_eq.symm ▸ hodd)).1
  have hm1 : 1 < m := by
    have : 7 ≤ 7 * q := by omega
    omega
  have hL_pos : 0 < L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    rw [hL0] at h2L_dvd
    have : n - 1 = 0 := zero_dvd_iff.mp (by simpa using h2L_dvd)
    omega
  rcases mod_1800_split h900 with h705 | h1605
  · rcases lt_or_ge (p * q) (2 * m * L) with hlt | hge
    · have hcrt := crt_uniqueness_of_lt hodd_m hm1 hm_eq hpq hp_pos hq_pos hbal h2L_dvd hlt
      subst hL_def hA_def hD_def hm_def
      exact hH1 n hcomp hsqf hodd h3 h5 h705 hcard10 h4r3 h4le hprimes hdvd hnorm
        hcard8 hr1_4 hn27 hmod4 hc29 h125 hsum
        ⟨p, q, hp_mem, hq_mem, hpq, hq_max, hp_max,
          hbal, hA12, hA17, hDA, h2p_lt_A2, h2m_lt_A3, h7q_lt_m, hn_lt_A8, hm_lt_Ap, hAp_lt_2m,
          hpow, hdiff_bound, hdiff_prod, h2L_dvd, h2L, hL3, hL5, hL_sum, hdisc, hlt, hcrt⟩
    · obtain ⟨h14L, h28L⟩ := small_L_bounds_of_le hL_pos h7q_lt_m h2p_lt_A2 hge
      subst hL_def hA_def hD_def hm_def
      exact hH2 n hcomp hsqf hodd h3 h5 h705 hcard10 h4r3 h4le hprimes hdvd hnorm
        hcard8 hr1_4 hn27 hmod4 hc29 h125 hsum
        ⟨p, q, hp_mem, hq_mem, hpq, hq_max, hp_max,
          hbal, hA12, hA17, hDA, h2p_lt_A2, h2m_lt_A3, h7q_lt_m, hn_lt_A8, hm_lt_Ap, hAp_lt_2m,
          hpow, hdiff_bound, hdiff_prod, h2L_dvd, h2L, hL3, hL5, hL_sum, hdisc, hge, h14L, h28L⟩
  · obtain ⟨hno8_1, hL4⟩ := not_mod8_1_and_not_4_dvd_L h1605 hdvd h2L_dvd
    rcases lt_or_ge (p * q) (2 * m * L) with hlt | hge
    · have hcrt := crt_uniqueness_of_lt hodd_m hm1 hm_eq hpq hp_pos hq_pos hbal h2L_dvd hlt
      subst hL_def hA_def hD_def hm_def
      exact hH3 n hcomp hsqf hodd h3 h5 h1605 hcard10 h4r3 h4le hprimes hdvd hnorm
        hcard8 hr1_4 hn27 hmod4 hc29 h125 hsum hno8_1
        ⟨p, q, hp_mem, hq_mem, hpq, hq_max, hp_max,
          hbal, hA12, hA17, hDA, h2p_lt_A2, h2m_lt_A3, h7q_lt_m, hn_lt_A8, hm_lt_Ap, hAp_lt_2m,
          hpow, hdiff_bound, hdiff_prod, h2L_dvd, h2L, hL3, hL4, hL5, hL_sum, hdisc, hlt, hcrt⟩
    · obtain ⟨h14L, h28L⟩ := small_L_bounds_of_le hL_pos h7q_lt_m h2p_lt_A2 hge
      subst hL_def hA_def hD_def hm_def
      exact hH4 n hcomp hsqf hodd h3 h5 h1605 hcard10 h4r3 h4le hprimes hdvd hnorm
        hcard8 hr1_4 hn27 hmod4 hc29 h125 hsum hno8_1
        ⟨p, q, hp_mem, hq_mem, hpq, hq_max, hp_max,
          hbal, hA12, hA17, hDA, h2p_lt_A2, h2m_lt_A3, h7q_lt_m, hn_lt_A8, hm_lt_Ap, hAp_lt_2m,
          hpow, hdiff_bound, hdiff_prod, h2L_dvd, h2L, hL3, hL4, hL5, hL_sum, hdisc, hge, h14L, h28L⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H1_R1.H1 := by
  intro hH1 hH2 hH3 hH4 n hcomp hsqf hodd h3 h5 h900 hcard10 h4r3 h4le hprimes hdvd hnorm
    hcard8 hr1_4 hn27 hmod4 hc29 h125 hsum
  obtain ⟨p, q, hp_mem, hq_mem, hpq, hq_max, hp_max,
    hbal, hA12, hA17, hDA, h2p_lt_A2, h2m_lt_A3, h7q_lt_m, hn_lt_A8, hm_lt_Ap, hAp_lt_2m,
    hpow, hdiff_bound, hdiff_prod, h2L_dvd, h2L, hL3, hL5, hL_sum, hdisc⟩ :=
    two_largest_cofactor_package hsqf hodd h3 h5 h900 hcard10 hprimes hdvd hsum
  exact main_core rfl rfl rfl rfl hcomp hsqf hodd h3 h5 h900 hcard10 h4r3 h4le hprimes hdvd hnorm
    hcard8 hr1_4 hn27 hmod4 hc29 h125 hsum hp_mem hq_mem hpq hq_max hp_max
    hbal hA12 hA17 hDA h2p_lt_A2 h2m_lt_A3 h7q_lt_m hn_lt_A8 hm_lt_Ap hAp_lt_2m
    hpow hdiff_bound hdiff_prod h2L_dvd h2L hL3 hL5 hL_sum hdisc hH1 hH2 hH3 hH4

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H1_R1_H1_R1
