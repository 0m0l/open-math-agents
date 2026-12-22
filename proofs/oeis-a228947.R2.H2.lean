import OMAReductions.R_oeis_a228947_R2
import Mathlib

namespace OMA.P_oeis_a228947_R2_H2

open ArithmeticFunction

noncomputable def S (p a : ℕ) : ℚ :=
  (sigma 1 (p ^ (2 * a)) : ℚ) / (p ^ (2 * a) : ℚ)

lemma S_eq_geom {p : ℕ} (hp : p.Prime) (a : ℕ) :
    S p a = ∑ i ∈ Finset.range (2 * a + 1), ((p : ℚ)⁻¹) ^ i := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  unfold S
  rw [sigma_one_apply_prime_pow hp, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_bij (fun j _ => 2 * a - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_range] at hj₁ hj₂; omega
  · intro i hi
    refine ⟨2 * a - i, ?_, by rw [Finset.mem_range] at hi; omega⟩
    rw [Finset.mem_range] at hi ⊢; omega
  · intro j hj
    rw [Finset.mem_range] at hj
    have hsplit : 2 * a = j + (2 * a - j) := by omega
    push_cast
    conv_lhs => rw [hsplit, pow_add]
    rw [inv_pow]
    field_simp [hp0]

lemma S_mono {p : ℕ} (hp : p.Prime) {a b : ℕ} (hab : a ≤ b) : S p a ≤ S p b := by
  rw [S_eq_geom hp a, S_eq_geom hp b]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) ?_
  intro i _ _
  positivity

lemma S_pos {p : ℕ} (hp : p.Prime) (a : ℕ) : 0 < S p a := by
  have hp0 : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
  have h1 : (1 : ℚ) ≤ S p a := by
    calc (1 : ℚ) = S p 0 := by rw [S_eq_geom hp 0]; simp
      _ ≤ S p a := S_mono hp (Nat.zero_le a)
  linarith

lemma S_one {p : ℕ} (hp : p.Prime) :
    S p 1 = ((p : ℚ) ^ 2 + p + 1) / (p : ℚ) ^ 2 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [S_eq_geom hp 1]
  simp only [mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one, inv_pow]
  field_simp [hp0]

lemma S_two {p : ℕ} (hp : p.Prime) :
    S p 2 = ((p : ℚ) ^ 4 + p ^ 3 + p ^ 2 + p + 1) / (p : ℚ) ^ 4 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [S_eq_geom hp 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one, inv_pow]
  field_simp [hp0]
  ring

lemma S_three_3 : S 3 3 = 1093 / 729 := by
  rw [S_eq_geom Nat.prime_three 3]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

lemma S_lt {p : ℕ} (hp : p.Prime) (a : ℕ) : S p a < (p : ℚ) / (p - 1) := by
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  have hpm1 : (0 : ℚ) < p - 1 := by linarith
  rw [S_eq_geom hp a]
  have hgeom : (∑ i ∈ Finset.range (2 * a + 1), ((p : ℚ)⁻¹) ^ i) * ((p : ℚ)⁻¹ - 1) =
      ((p : ℚ)⁻¹) ^ (2 * a + 1) - 1 := geom_sum_mul ((p : ℚ)⁻¹) (2 * a + 1)
  have hpos : (0 : ℚ) < ((p : ℚ)⁻¹) ^ (2 * a + 1) := by positivity
  have h1 : (1 - (p : ℚ)⁻¹) * (∑ i ∈ Finset.range (2 * a + 1), ((p : ℚ)⁻¹) ^ i) < 1 := by
    linarith
  have h2 : (1 - (p : ℚ)⁻¹) = (p - 1 : ℚ) / p := by field_simp [hp0]
  rw [h2] at h1
  rw [lt_div_iff₀ hpm1]
  have h3 : (p : ℚ) * ((p - 1 : ℚ) / p * ∑ i ∈ Finset.range (2 * a + 1), ((p : ℚ)⁻¹) ^ i) < p * 1 :=
    mul_lt_mul_of_pos_left h1 (by linarith)
  have h4 : (p : ℚ) * ((p - 1 : ℚ) / p * ∑ i ∈ Finset.range (2 * a + 1), ((p : ℚ)⁻¹) ^ i) =
      (∑ i ∈ Finset.range (2 * a + 1), ((p : ℚ)⁻¹) ^ i) * (p - 1) := by field_simp [hp0]
  linarith

lemma div_sub_mono {x y : ℚ} (hx : 1 < x) (hxy : x ≤ y) :
    (x - 1) / x ≤ (y - 1) / y := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma div_sub_antimono {x y : ℚ} (hx : 1 < x) (hxy : x ≤ y) :
    y / (y - 1) ≤ x / (x - 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma quad_antimono {x y : ℚ} (hx : 0 < x) (hxy : x ≤ y) :
    (y ^ 2 + y + 1) / y ^ 2 ≤ (x ^ 2 + x + 1) / x ^ 2 := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (by positivity : 0 ≤ x * y + x + y)]

lemma sort_three {u v w : ℕ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ p q r : ℕ, p < q ∧ q < r ∧ ({u, v, w} : Finset ℕ) = {p, q, r} := by
  rcases lt_or_gt_of_ne huv with h1 | h1
  · rcases lt_or_gt_of_ne hvw with h2 | h2
    · exact ⟨u, v, w, h1, h2, rfl⟩
    · rcases lt_or_gt_of_ne huw with h3 | h3
      · exact ⟨u, w, v, h3, h2, by ext x; simp; tauto⟩
      · exact ⟨w, u, v, h3, h1, by ext x; simp; tauto⟩
  · rcases lt_or_gt_of_ne huw with h2 | h2
    · exact ⟨v, u, w, h1, h2, by ext x; simp; tauto⟩
    · rcases lt_or_gt_of_ne hvw with h3 | h3
      · exact ⟨v, w, u, h3, h2, by ext x; simp; tauto⟩
      · exact ⟨w, v, u, h3, h1, by ext x; simp; tauto⟩

lemma decomp_three_odd_primes {m : ℕ} (hodd : Odd m) (hcard : m.primeFactors.card = 3) :
    ∃ p q r a b c : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      3 ≤ p ∧ p < q ∧ q < r ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ m = p ^ a * q ^ b * r ^ c := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ Odd (0 : ℕ)) hodd
  obtain ⟨u, v, w, huv, huw, hvw, hset0⟩ := Finset.card_eq_three.mp hcard
  obtain ⟨p, q, r, hpq, hqr, hsort⟩ := sort_three huv huw hvw
  have hset : m.primeFactors = {p, q, r} := hset0.trans hsort
  have hp_mem : p ∈ m.primeFactors := by rw [hset]; simp
  have hq_mem : q ∈ m.primeFactors := by rw [hset]; simp
  have hr_mem : r ∈ m.primeFactors := by rw [hset]; simp
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have ha : 1 ≤ m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  have hb : 1 ≤ m.factorization q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  have hc : 1 ≤ m.factorization r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    have hne2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp_mem))
    omega
  have hprod : m = p ^ (m.factorization p) * q ^ (m.factorization q) * r ^ (m.factorization r) := by
    have h := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization, hset] at h
    have hp_not : p ∉ ({q, r} : Finset ℕ) := by simp; omega
    have hq_not : q ∉ ({r} : Finset ℕ) := by simp; omega
    rw [Finset.prod_insert hp_not, Finset.prod_insert hq_not, Finset.prod_singleton] at h
    calc m = p ^ m.factorization p * (q ^ m.factorization q * r ^ m.factorization r) := h.symm
      _ = p ^ m.factorization p * q ^ m.factorization q * r ^ m.factorization r := by ring
  exact ⟨p, q, r, m.factorization p, m.factorization q, m.factorization r,
    hp, hq, hr, hp3, hpq, hqr, ha, hb, hc, hprod⟩

lemma eq_rat {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (heq : sigma 1 ((p ^ a * q ^ b * r ^ c) ^ 2) =
      (p ^ a * q ^ b * r ^ c) ^ 2 + Nat.totient ((p ^ a * q ^ b * r ^ c) ^ 2)) :
    S p a * S q b * S r c =
      1 + ((p - 1 : ℚ) / p) * ((q - 1 : ℚ) / q) * ((r - 1 : ℚ) / r) := by
  have hpq_ne : p ≠ q := ne_of_lt hpq
  have hpr_ne : p ≠ r := ne_of_lt (lt_trans hpq hqr)
  have hqr_ne : q ≠ r := ne_of_lt hqr
  have hcop_pq : Nat.Coprime (p ^ (2 * a)) (q ^ (2 * b)) :=
    ((Nat.coprime_primes hp hq).mpr hpq_ne).pow _ _
  have hcop_pr : Nat.Coprime (p ^ (2 * a)) (r ^ (2 * c)) :=
    ((Nat.coprime_primes hp hr).mpr hpr_ne).pow _ _
  have hcop_qr : Nat.Coprime (q ^ (2 * b)) (r ^ (2 * c)) :=
    ((Nat.coprime_primes hq hr).mpr hqr_ne).pow _ _
  have hcop_pqr : Nat.Coprime (p ^ (2 * a) * q ^ (2 * b)) (r ^ (2 * c)) :=
    hcop_pr.mul_left hcop_qr
  have hsq : (p ^ a * q ^ b * r ^ c) ^ 2 = p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c) := by ring
  rw [hsq] at heq
  have hsig : sigma 1 (p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c)) =
      sigma 1 (p ^ (2 * a)) * sigma 1 (q ^ (2 * b)) * sigma 1 (r ^ (2 * c)) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_pqr,
      isMultiplicative_sigma.map_mul_of_coprime hcop_pq]
  have htot : Nat.totient (p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c)) =
      p ^ (2 * a - 1) * (p - 1) * (q ^ (2 * b - 1) * (q - 1)) * (r ^ (2 * c - 1) * (r - 1)) := by
    rw [Nat.totient_mul hcop_pqr, Nat.totient_mul hcop_pq,
      Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hq (by omega),
      Nat.totient_prime_pow hr (by omega)]
  have htot_rat : (Nat.totient (p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c)) : ℚ) /
      ((p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c) : ℕ) : ℚ) =
      ((p - 1 : ℚ) / p) * ((q - 1 : ℚ) / q) * ((r - 1 : ℚ) / r) := by
    rw [htot]
    have hp1 : p * p ^ (2 * a - 1) = p ^ (2 * a) := by
      rw [← pow_succ', show 2 * a - 1 + 1 = 2 * a by omega]
    have hq1 : q * q ^ (2 * b - 1) = q ^ (2 * b) := by
      rw [← pow_succ', show 2 * b - 1 + 1 = 2 * b by omega]
    have hr1 : r * r ^ (2 * c - 1) = r ^ (2 * c) := by
      rw [← pow_succ', show 2 * c - 1 + 1 = 2 * c by omega]
    have hpm1 : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by rw [Nat.cast_sub hp.one_le]; simp
    have hqm1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by rw [Nat.cast_sub hq.one_le]; simp
    have hrm1 : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by rw [Nat.cast_sub hr.one_le]; simp
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
    have hpa : (p : ℚ) ^ (2 * a - 1) ≠ 0 := pow_ne_zero _ hp0
    have hqb : (q : ℚ) ^ (2 * b - 1) ≠ 0 := pow_ne_zero _ hq0
    have hrc : (r : ℚ) ^ (2 * c - 1) ≠ 0 := pow_ne_zero _ hr0
    have hp1q : (p : ℚ) ^ (2 * a) = p * p ^ (2 * a - 1) := by exact_mod_cast hp1.symm
    have hq1q : (q : ℚ) ^ (2 * b) = q * q ^ (2 * b - 1) := by exact_mod_cast hq1.symm
    have hr1q : (r : ℚ) ^ (2 * c) = r * r ^ (2 * c - 1) := by exact_mod_cast hr1.symm
    push_cast
    rw [hpm1, hqm1, hrm1, hp1q, hq1q, hr1q]
    field_simp [hp0, hq0, hr0, hpa, hqb, hrc]
  have hden : ((p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c) : ℕ) : ℚ) ≠ 0 := by
    have : 0 < p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c) :=
      mul_pos (mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) (pow_pos hr.pos _)
    exact_mod_cast this.ne'
  have hrat : (sigma 1 (p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c)) : ℚ) /
      ((p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c) : ℕ) : ℚ) =
      1 + (Nat.totient (p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c)) : ℚ) /
      ((p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c) : ℕ) : ℚ) := by
    rw [heq, Nat.cast_add, add_div, div_self hden]
  rw [htot_rat, hsig] at hrat
  rw [← hrat]
  unfold S
  push_cast
  ring

lemma prod3_lt {a₁ a₂ a₃ b₁ b₂ b₃ : ℚ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (h1 : a₁ < b₁) (h2 : a₂ < b₂) (h3 : a₃ < b₃) :
    a₁ * a₂ * a₃ < b₁ * b₂ * b₃ :=
  mul_lt_mul'' (mul_lt_mul'' h1 h2 ha₁.le ha₂.le) h3 (mul_pos ha₁ ha₂).le ha₃.le

lemma prod3_le {a₁ a₂ a₃ b₁ b₂ b₃ : ℚ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) :
    a₁ * a₂ * a₃ ≤ b₁ * b₂ * b₃ :=
  mul_le_mul (mul_le_mul h1 h2 ha₂ (le_trans ha₁ h1)) h3 ha₃ (mul_nonneg (le_trans ha₁ h1) (le_trans ha₂ h2))

lemma kill_upper_triple {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (p0 q0 r0 : ℚ) (hp0 : 1 < p0) (hq0 : 1 < q0) (hr0 : 1 < r0)
    (hple : p0 ≤ p) (hqle : q0 ≤ q) (hrle : r0 ≤ r)
    (hEq : S p a * S q b * S r c = 1 + ((p - 1 : ℚ) / p) * ((q - 1 : ℚ) / q) * ((r - 1 : ℚ) / r))
    (hcheck : (p0 / (p0 - 1)) * (q0 / (q0 - 1)) * (r0 / (r0 - 1)) ≤
      1 + ((p0 - 1) / p0) * ((q0 - 1) / q0) * ((r0 - 1) / r0)) : False := by
  have h1 : S p a < p0 / (p0 - 1) := lt_of_lt_of_le (S_lt hp a) (div_sub_antimono hp0 hple)
  have h2 : S q b < q0 / (q0 - 1) := lt_of_lt_of_le (S_lt hq b) (div_sub_antimono hq0 hqle)
  have h3 : S r c < r0 / (r0 - 1) := lt_of_lt_of_le (S_lt hr c) (div_sub_antimono hr0 hrle)
  have hlhs : S p a * S q b * S r c < (p0 / (p0 - 1)) * (q0 / (q0 - 1)) * (r0 / (r0 - 1)) :=
    prod3_lt (S_pos hp a) (S_pos hq b) (S_pos hr c) h1 h2 h3
  have hrhs : 1 + ((p0 - 1) / p0) * ((q0 - 1) / q0) * ((r0 - 1) / r0) ≤
      1 + ((p - 1 : ℚ) / p) * ((q - 1 : ℚ) / q) * ((r - 1 : ℚ) / r) := by
    have m1 := div_sub_mono hp0 hple
    have m2 := div_sub_mono hq0 hqle
    have m3 := div_sub_mono hr0 hrle
    have := prod3_le (by positivity : 0 ≤ (p0 - 1) / p0)
      (by positivity : 0 ≤ (q0 - 1) / q0) (by positivity : 0 ≤ (r0 - 1) / r0) m1 m2 m3
    linarith
  linarith

lemma kill_upper_3 {q r a b c : ℕ} (hq : q.Prime) (hr : r.Prime)
    (U3 : ℚ) (hU3 : S 3 a ≤ U3) (r0 : ℚ) (hr0 : 1 < r0) (hrle : r0 ≤ r)
    (hEq : S 3 a * S q b * S r c = 1 + (2 / 3 : ℚ) * ((q - 1 : ℚ) / q) * ((r - 1 : ℚ) / r))
    (hcheck : U3 * ((q : ℚ) / (q - 1)) * (r0 / (r0 - 1)) ≤
      1 + (2 / 3 : ℚ) * ((q - 1 : ℚ) / q) * ((r0 - 1) / r0)) : False := by
  have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
  have h2 : S q b < (q : ℚ) / (q - 1) := S_lt hq b
  have h3 : S r c < r0 / (r0 - 1) := lt_of_lt_of_le (S_lt hr c) (div_sub_antimono hr0 hrle)
  have h12 : S 3 a * S q b < U3 * ((q : ℚ) / (q - 1)) := by
    have hU3p : 0 < U3 := lt_of_lt_of_le (S_pos Nat.prime_three a) hU3
    calc S 3 a * S q b ≤ U3 * S q b := mul_le_mul_of_nonneg_right hU3 (S_pos hq b).le
      _ < U3 * ((q : ℚ) / (q - 1)) := mul_lt_mul_of_pos_left h2 hU3p
  have hlhs : S 3 a * S q b * S r c < U3 * ((q : ℚ) / (q - 1)) * (r0 / (r0 - 1)) :=
    mul_lt_mul'' h12 h3 (mul_pos (S_pos Nat.prime_three a) (S_pos hq b)).le (S_pos hr c).le
  have hrhs : 1 + (2 / 3 : ℚ) * ((q - 1 : ℚ) / q) * ((r0 - 1) / r0) ≤
      1 + (2 / 3 : ℚ) * ((q - 1 : ℚ) / q) * ((r - 1 : ℚ) / r) := by
    have m3 := div_sub_mono hr0 hrle
    have hcoeff : 0 ≤ (2 / 3 : ℚ) * ((q - 1 : ℚ) / q) := by
      have : (0 : ℚ) ≤ q - 1 := by linarith
      positivity
    nlinarith
  linarith

lemma kill_lower_3 {q r a b c : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (L3 : ℚ) (hL3p : 0 ≤ L3) (hL3 : L3 ≤ S 3 a)
    (r1 : ℚ) (hr1 : 1 < r1) (hrle : (r : ℚ) ≤ r1)
    (hEq : S 3 a * S q b * S r c = 1 + (2 / 3 : ℚ) * ((q - 1 : ℚ) / q) * ((r - 1 : ℚ) / r))
    (hcheck : 1 + (2 / 3 : ℚ) * ((q - 1 : ℚ) / q) * ((r1 - 1) / r1) <
      L3 * (((q : ℚ) ^ 2 + q + 1) / (q : ℚ) ^ 2) * ((r1 ^ 2 + r1 + 1) / r1 ^ 2)) : False := by
  have hq0 : (0 : ℚ) < q := Nat.cast_pos.mpr hq.pos
  have hr0 : (1 : ℚ) < r := by
    have : (2 : ℚ) ≤ r := by exact_mod_cast hr.two_le
    linarith
  have h2 : ((q : ℚ) ^ 2 + q + 1) / (q : ℚ) ^ 2 ≤ S q b := by
    rw [← S_one hq]; exact S_mono hq hb
  have h3 : (r1 ^ 2 + r1 + 1) / r1 ^ 2 ≤ S r c := by
    calc (r1 ^ 2 + r1 + 1) / r1 ^ 2 ≤ ((r : ℚ) ^ 2 + r + 1) / (r : ℚ) ^ 2 :=
          quad_antimono (by linarith) hrle
      _ = S r 1 := (S_one hr).symm
      _ ≤ S r c := S_mono hr hc
  have hlhs : L3 * (((q : ℚ) ^ 2 + q + 1) / (q : ℚ) ^ 2) * ((r1 ^ 2 + r1 + 1) / r1 ^ 2) ≤
      S 3 a * S q b * S r c :=
    prod3_le hL3p (by positivity) (by positivity) hL3 h2 h3
  have hrhs : 1 + (2 / 3 : ℚ) * ((q - 1 : ℚ) / q) * ((r - 1 : ℚ) / r) ≤
      1 + (2 / 3 : ℚ) * ((q - 1 : ℚ) / q) * ((r1 - 1) / r1) := by
    have m3 := div_sub_mono hr0 hrle
    have hcoeff : 0 ≤ (2 / 3 : ℚ) * ((q - 1 : ℚ) / q) := by
      have : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
      have : (0 : ℚ) ≤ q - 1 := by linarith
      positivity
    nlinarith
  linarith


lemma case_q17 {r a b c : ℕ} (hr : r.Prime) (hqr : 17 < r) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hEq : S 3 a * S 17 b * S r c = 1 + ((3 - 1 : ℚ) / 3) * ((17 - 1 : ℚ) / 17) * ((r - 1 : ℚ) / r)) :
    False := by
  have hq : Nat.Prime 17 := by decide
  have hEq3 : S 3 a * S 17 b * S r c =
      1 + (2 / 3 : ℚ) * ((17 - 1 : ℚ) / 17) * ((r - 1 : ℚ) / r) := by
    simpa [show (3 - 1 : ℚ) / 3 = 2 / 3 by norm_num] using hEq
  have hS3_1 : (13 / 9 : ℚ) ≤ S 3 a := by
    calc (13 / 9 : ℚ) = S 3 1 := by rw [S_one Nat.prime_three]; norm_num
      _ ≤ S 3 a := S_mono Nat.prime_three ha
  have hS3_2 : 2 ≤ a → (121 / 81 : ℚ) ≤ S 3 a := fun ha2 => by
    calc (121 / 81 : ℚ) = S 3 2 := by rw [S_two Nat.prime_three]; norm_num
      _ ≤ S 3 a := S_mono Nat.prime_three ha2
  have hS3_3 : 3 ≤ a → (1093 / 729 : ℚ) ≤ S 3 a := fun ha3 => by
    calc (1093 / 729 : ℚ) = S 3 3 := S_three_3.symm
      _ ≤ S 3 a := S_mono Nat.prime_three ha3
  have hS3_le1 : a = 1 → S 3 a ≤ 13 / 9 := fun ha1 => by
    subst ha1; rw [S_one Nat.prime_three]; norm_num
  have hS3_le2 : a ≤ 2 → S 3 a ≤ 121 / 81 := fun ha2 => by
    calc S 3 a ≤ S 3 2 := S_mono Nat.prime_three ha2
      _ = 121 / 81 := by rw [S_two Nat.prime_three]; norm_num
  by_cases hr67 : 67 ≤ r
  · exact kill_upper_triple Nat.prime_three hq hr 3 17 67 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by exact_mod_cast hr67) hEq (by norm_num)
  · by_cases hr23 : r ≤ 23
    · exact kill_lower_3 hq hr hb hc (13 / 9) (by norm_num) hS3_1 23 (by norm_num)
        (by exact_mod_cast hr23) hEq3 (by norm_num)
    · by_cases hr53 : r ≤ 53
      · have hr29 : 29 ≤ r := by
          by_contra hlt; push Not at hlt
          interval_cases r <;> exact absurd hr (by decide)
        rcases eq_or_lt_of_le ha with rfl | ha2
        · exact kill_upper_3 hq hr (13 / 9) (hS3_le1 rfl) 29 (by norm_num)
            (by exact_mod_cast hr29) hEq3 (by norm_num)
        · exact kill_lower_3 hq hr hb hc (121 / 81) (by norm_num) (hS3_2 (by omega)) 53 (by norm_num)
            (by exact_mod_cast hr53) hEq3 (by norm_num)
      · have hr59_61 : 59 ≤ r ∧ r ≤ 61 := by
          constructor
          · by_contra hlt; push Not at hlt
            interval_cases r <;> exact absurd hr (by decide)
          · by_contra hgt; push Not at hgt
            interval_cases r <;> exact absurd hr (by decide)
        by_cases ha2 : a ≤ 2
        · exact kill_upper_3 hq hr (121 / 81) (hS3_le2 ha2) 59 (by norm_num)
            (by exact_mod_cast hr59_61.1) hEq3 (by norm_num)
        · exact kill_lower_3 hq hr hb hc (1093 / 729) (by norm_num) (hS3_3 (by omega)) 61 (by norm_num)
            (by exact_mod_cast hr59_61.2) hEq3 (by norm_num)

lemma case_q19 {r a b c : ℕ} (hr : r.Prime) (hqr : 19 < r) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hEq : S 3 a * S 19 b * S r c = 1 + ((3 - 1 : ℚ) / 3) * ((19 - 1 : ℚ) / 19) * ((r - 1 : ℚ) / r)) :
    False := by
  have hq : Nat.Prime 19 := by decide
  have hEq3 : S 3 a * S 19 b * S r c =
      1 + (2 / 3 : ℚ) * ((19 - 1 : ℚ) / 19) * ((r - 1 : ℚ) / r) := by
    simpa [show (3 - 1 : ℚ) / 3 = 2 / 3 by norm_num] using hEq
  have hS3_2 : 2 ≤ a → (121 / 81 : ℚ) ≤ S 3 a := fun ha2 => by
    calc (121 / 81 : ℚ) = S 3 2 := by rw [S_two Nat.prime_three]; norm_num
      _ ≤ S 3 a := S_mono Nat.prime_three ha2
  have hS3_3 : 3 ≤ a → (1093 / 729 : ℚ) ≤ S 3 a := fun ha3 => by
    calc (1093 / 729 : ℚ) = S 3 3 := S_three_3.symm
      _ ≤ S 3 a := S_mono Nat.prime_three ha3
  have hS3_le1 : a = 1 → S 3 a ≤ 13 / 9 := fun ha1 => by
    subst ha1; rw [S_one Nat.prime_three]; norm_num
  have hS3_le2 : a ≤ 2 → S 3 a ≤ 121 / 81 := fun ha2 => by
    calc S 3 a ≤ S 3 2 := S_mono Nat.prime_three ha2
      _ = 121 / 81 := by rw [S_two Nat.prime_three]; norm_num
  by_cases hr47 : 47 ≤ r
  · exact kill_upper_triple Nat.prime_three hq hr 3 19 47 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by exact_mod_cast hr47) hEq (by norm_num)
  · by_cases hr37 : r ≤ 37
    · have hr23 : 23 ≤ r := by
        by_contra hlt; push Not at hlt
        interval_cases r <;> exact absurd hr (by decide)
      rcases eq_or_lt_of_le ha with rfl | ha2
      · exact kill_upper_3 hq hr (13 / 9) (hS3_le1 rfl) 23 (by norm_num)
          (by exact_mod_cast hr23) hEq3 (by norm_num)
      · exact kill_lower_3 hq hr hb hc (121 / 81) (by norm_num) (hS3_2 (by omega)) 37 (by norm_num)
          (by exact_mod_cast hr37) hEq3 (by norm_num)
    · have hr41_43 : r = 41 ∨ r = 43 := by
        interval_cases r <;> first | exact absurd hr (by decide) | tauto
      rcases hr41_43 with rfl | rfl
      · rcases eq_or_lt_of_le ha with rfl | ha2
        · exact kill_upper_3 hq hr (13 / 9) (hS3_le1 rfl) 41 (by norm_num) (by norm_num) hEq3 (by norm_num)
        · rcases eq_or_lt_of_le (show 2 ≤ a by omega) with rfl | ha3
          · have hS3eq : S 3 2 = 121 / 81 := by rw [S_two Nat.prime_three]; norm_num
            rcases eq_or_lt_of_le hb with rfl | hb2
            · have hS19eq : S 19 1 = 381 / 361 := by rw [S_one hq]; norm_num
              have hSrlt : S 41 c < 41 / 40 := by
                have h := S_lt hr c; norm_num at h; exact h
              rw [hS3eq, hS19eq] at hEq3
              norm_num at hEq3
              linarith
            · have hS19ge : ((19 : ℚ) ^ 4 + 19 ^ 3 + 19 ^ 2 + 19 + 1) / 19 ^ 4 ≤ S 19 b := by
                calc _ = S 19 2 := by rw [S_two hq]; norm_num
                  _ ≤ S 19 b := S_mono hq (by omega)
              have hSrge : ((41 : ℚ) ^ 2 + 41 + 1) / 41 ^ 2 ≤ S 41 c := by
                calc _ = S 41 1 := by rw [S_one hr]; norm_num
                  _ ≤ S 41 c := S_mono hr hc
              have hlhs : (121 / 81 : ℚ) * (((19 : ℚ) ^ 4 + 19 ^ 3 + 19 ^ 2 + 19 + 1) / 19 ^ 4) *
                  (((41 : ℚ) ^ 2 + 41 + 1) / 41 ^ 2) ≤ S 3 2 * S 19 b * S 41 c :=
                prod3_le (by norm_num) (by norm_num) (by norm_num) (by rw [hS3eq]) hS19ge hSrge
              norm_num at hEq3 hlhs
              linarith
          · exact kill_lower_3 hq hr hb hc (1093 / 729) (by norm_num) (hS3_3 (by omega))
              41 (by norm_num) (by norm_num) hEq3 (by norm_num)
      · by_cases ha2 : a ≤ 2
        · exact kill_upper_3 hq hr (121 / 81) (hS3_le2 ha2) 43 (by norm_num) (by norm_num) hEq3 (by norm_num)
        · exact kill_lower_3 hq hr hb hc (1093 / 729) (by norm_num) (hS3_3 (by omega))
            43 (by norm_num) (by norm_num) hEq3 (by norm_num)

lemma case_q23 {r a b c : ℕ} (hr : r.Prime) (hqr : 23 < r) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hEq : S 3 a * S 23 b * S r c = 1 + ((3 - 1 : ℚ) / 3) * ((23 - 1 : ℚ) / 23) * ((r - 1 : ℚ) / r)) :
    False := by
  have hq : Nat.Prime 23 := by decide
  have hEq3 : S 3 a * S 23 b * S r c =
      1 + (2 / 3 : ℚ) * ((23 - 1 : ℚ) / 23) * ((r - 1 : ℚ) / r) := by
    simpa [show (3 - 1 : ℚ) / 3 = 2 / 3 by norm_num] using hEq
  have hS3_2 : 2 ≤ a → (121 / 81 : ℚ) ≤ S 3 a := fun ha2 => by
    calc (121 / 81 : ℚ) = S 3 2 := by rw [S_two Nat.prime_three]; norm_num
      _ ≤ S 3 a := S_mono Nat.prime_three ha2
  have hS3_3 : 3 ≤ a → (1093 / 729 : ℚ) ≤ S 3 a := fun ha3 => by
    calc (1093 / 729 : ℚ) = S 3 3 := S_three_3.symm
      _ ≤ S 3 a := S_mono Nat.prime_three ha3
  have hS3_le1 : a = 1 → S 3 a ≤ 13 / 9 := fun ha1 => by
    subst ha1; rw [S_one Nat.prime_three]; norm_num
  have hS3_le2 : a ≤ 2 → S 3 a ≤ 121 / 81 := fun ha2 => by
    calc S 3 a ≤ S 3 2 := S_mono Nat.prime_three ha2
      _ = 121 / 81 := by rw [S_two Nat.prime_three]; norm_num
  by_cases hr37 : 37 ≤ r
  · exact kill_upper_triple Nat.prime_three hq hr 3 23 37 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by exact_mod_cast hr37) hEq (by norm_num)
  · have hr29_31 : r = 29 ∨ r = 31 := by
      interval_cases r <;> first | exact absurd hr (by decide) | tauto
    rcases hr29_31 with rfl | rfl
    · rcases eq_or_lt_of_le ha with rfl | ha2
      · exact kill_upper_3 hq hr (13 / 9) (hS3_le1 rfl) 29 (by norm_num) (by norm_num) hEq3 (by norm_num)
      · exact kill_lower_3 hq hr hb hc (121 / 81) (by norm_num) (hS3_2 (by omega))
          29 (by norm_num) (by norm_num) hEq3 (by norm_num)
    · by_cases ha2 : a ≤ 2
      · exact kill_upper_3 hq hr (121 / 81) (hS3_le2 ha2) 31 (by norm_num) (by norm_num) hEq3 (by norm_num)
      · exact kill_lower_3 hq hr hb hc (1093 / 729) (by norm_num) (hS3_3 (by omega))
          31 (by norm_num) (by norm_num) hEq3 (by norm_num)

end OMA.P_oeis_a228947_R2_H2

open ArithmeticFunction OMA.P_oeis_a228947_R2_H2 in
theorem OMA.solution : OMA.R_oeis_a228947_R2.H2 := by
  intro m hodd hcard heq
  obtain ⟨p, q, r, a, b, c, hp, hq, hr, hp3, hpq, hqr, ha, hb, hc, rfl⟩ :=
    decomp_three_odd_primes hodd hcard
  have hEq := eq_rat hp hq hr hpq hqr ha hb hc heq
  by_cases hp5 : 5 ≤ p
  · have hq7 : 7 ≤ q := by
      have : q ≠ 6 := by rintro rfl; exact absurd hq (by decide)
      omega
    have hr11 : 11 ≤ r := by
      have h8 : r ≠ 8 := by rintro rfl; exact absurd hr (by decide)
      have h9 : r ≠ 9 := by rintro rfl; exact absurd hr (by decide)
      have h10 : r ≠ 10 := by rintro rfl; exact absurd hr (by decide)
      omega
    exact kill_upper_triple hp hq hr 5 7 11 (by norm_num) (by norm_num) (by norm_num)
      (by exact_mod_cast hp5) (by exact_mod_cast hq7) (by exact_mod_cast hr11) hEq (by norm_num)
  · have hp_eq : p = 3 := by
      have : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
      omega
    subst hp_eq
    have hEq3 : S 3 a * S q b * S r c =
        1 + (2 / 3 : ℚ) * ((q - 1 : ℚ) / q) * ((r - 1 : ℚ) / r) := by
      simpa [show ((3 : ℕ) : ℚ) = 3 by norm_num, show (3 - 1 : ℚ) / 3 = 2 / 3 by norm_num] using hEq
    by_cases hq29 : 29 ≤ q
    · have hr31 : 31 ≤ r := by
        have : r ≠ 30 := by rintro rfl; exact absurd hr (by decide)
        omega
      exact kill_upper_triple Nat.prime_three hq hr 3 29 31 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by exact_mod_cast hq29) (by exact_mod_cast hr31) hEq (by norm_num)
    · have hq_cases : q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 := by
        interval_cases q <;> first | exact absurd hq (by decide) | tauto
      have hS3_1 : (13 / 9 : ℚ) ≤ S 3 a := by
        calc (13 / 9 : ℚ) = S 3 1 := by rw [S_one Nat.prime_three]; norm_num
          _ ≤ S 3 a := S_mono Nat.prime_three ha
      have hS3_2 : 2 ≤ a → (121 / 81 : ℚ) ≤ S 3 a := fun ha2 => by
        calc (121 / 81 : ℚ) = S 3 2 := by rw [S_two Nat.prime_three]; norm_num
          _ ≤ S 3 a := S_mono Nat.prime_three ha2
      have hS3_3 : 3 ≤ a → (1093 / 729 : ℚ) ≤ S 3 a := fun ha3 => by
        calc (1093 / 729 : ℚ) = S 3 3 := S_three_3.symm
          _ ≤ S 3 a := S_mono Nat.prime_three ha3
      have hS3_le1 : a = 1 → S 3 a ≤ 13 / 9 := fun ha1 => by
        subst ha1; rw [S_one Nat.prime_three]; norm_num
      have hS3_le2 : a ≤ 2 → S 3 a ≤ 121 / 81 := fun ha2 => by
        calc S 3 a ≤ S 3 2 := S_mono Nat.prime_three ha2
          _ = 121 / 81 := by rw [S_two Nat.prime_three]; norm_num
      have hSrc_ge1 : (1 : ℚ) ≤ S r c := by
        calc (1 : ℚ) = S r 0 := by rw [S_eq_geom hr 0]; simp
          _ ≤ S r c := S_mono hr (Nat.zero_le c)
      have hrrat_le1 : ((r - 1 : ℚ) / r) ≤ 1 := by
        have hr0 : (0 : ℚ) < r := Nat.cast_pos.mpr hr.pos
        rw [div_le_one hr0]; linarith
      rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- q = 5: 15 ∣ m
        have hm0 : 3 ^ a * 5 ^ b * r ^ c ≠ 0 := by
          have : 0 < 3 ^ a * 5 ^ b * r ^ c :=
            mul_pos (mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) (pow_pos hr.pos _)
          exact this.ne'
        have h15 : 15 ∣ 3 ^ a * 5 ^ b * r ^ c := by
          have h3d : 3 ∣ 3 ^ a := dvd_pow_self 3 (by omega)
          have h5d : 5 ∣ 5 ^ b := dvd_pow_self 5 (by omega)
          obtain ⟨k1, hk1⟩ := h3d
          obtain ⟨k2, hk2⟩ := h5d
          refine ⟨k1 * k2 * r ^ c, ?_⟩
          rw [hk1, hk2]; ring
        exact OMA.R_oeis_a228947_R2.no_fifteen hm0 h15 heq
      · -- q = 7: LHS >= (13/9)*(57/49)*1 > 1 + (2/3)*(6/7)*1 >= RHS
        have hS7 : (57 / 49 : ℚ) ≤ S 7 b := by
          calc (57 / 49 : ℚ) = S 7 1 := by rw [S_one Nat.prime_seven]; norm_num
            _ ≤ S 7 b := S_mono Nat.prime_seven hb
        have hlhs : (13 / 9 : ℚ) * (57 / 49) * 1 ≤ S 3 a * S 7 b * S r c :=
          prod3_le (by norm_num) (by norm_num) (by norm_num) hS3_1 hS7 hSrc_ge1
        norm_num at hEq3
        linarith
      · -- q = 11
        rcases eq_or_lt_of_le ha with rfl | ha2
        · -- a = 1
          by_cases hr113 : r ≤ 113
          · exact kill_lower_3 hq hr hb hc (13 / 9) (by norm_num) hS3_1 113 (by norm_num)
              (by exact_mod_cast hr113) hEq3 (by norm_num)
          · by_cases hr131 : 131 ≤ r
            · exact kill_upper_3 hq hr (13 / 9) (hS3_le1 rfl) 131 (by norm_num)
                (by exact_mod_cast hr131) hEq3 (by norm_num)
            · have hr127 : r = 127 := by
                interval_cases r <;> first | exact absurd hr (by decide) | rfl
              subst hr127
              have hS3eq : S 3 1 = 13 / 9 := by rw [S_one Nat.prime_three]; norm_num
              rcases eq_or_lt_of_le hb with rfl | hb2
              · have hS11eq : S 11 1 = 133 / 121 := by rw [S_one hq]; norm_num
                have hSrlt : S 127 c < 127 / 126 := by
                  have h := S_lt hr c; norm_num at h; exact h
                rw [hS3eq, hS11eq] at hEq3
                norm_num at hEq3
                linarith
              · have hS11ge : ((11 : ℚ) ^ 4 + 11 ^ 3 + 11 ^ 2 + 11 + 1) / 11 ^ 4 ≤ S 11 b := by
                  calc _ = S 11 2 := by rw [S_two hq]; norm_num
                    _ ≤ S 11 b := S_mono hq (by omega)
                have hSrge : ((127 : ℚ) ^ 2 + 127 + 1) / 127 ^ 2 ≤ S 127 c := by
                  calc _ = S 127 1 := by rw [S_one hr]; norm_num
                    _ ≤ S 127 c := S_mono hr hc
                have hlhs : (13 / 9 : ℚ) * (((11 : ℚ) ^ 4 + 11 ^ 3 + 11 ^ 2 + 11 + 1) / 11 ^ 4) *
                    (((127 : ℚ) ^ 2 + 127 + 1) / 127 ^ 2) ≤ S 3 1 * S 11 b * S 127 c :=
                  prod3_le (by norm_num) (by norm_num) (by norm_num) (by rw [hS3eq]) hS11ge hSrge
                norm_num at hEq3 hlhs
                linarith
        · -- a >= 2: LHS >= (121/81)*(133/121)*1 > 1 + (2/3)*(10/11)*1 >= RHS
          have hS11 : (133 / 121 : ℚ) ≤ S 11 b := by
            calc (133 / 121 : ℚ) = S 11 1 := by rw [S_one hq]; norm_num
              _ ≤ S 11 b := S_mono hq hb
          have hlhs : (121 / 81 : ℚ) * (133 / 121) * 1 ≤ S 3 a * S 11 b * S r c :=
            prod3_le (by norm_num) (by norm_num) (by norm_num) (hS3_2 (by omega)) hS11 hSrc_ge1
          norm_num at hEq3
          linarith
      · -- q = 13
        rcases eq_or_lt_of_le ha with rfl | ha2
        · by_cases hr43 : r ≤ 43
          · exact kill_lower_3 hq hr hb hc (13 / 9) (by norm_num) hS3_1 43 (by norm_num)
              (by exact_mod_cast hr43) hEq3 (by norm_num)
          · by_cases hr47 : 47 ≤ r
            · exact kill_upper_3 hq hr (13 / 9) (hS3_le1 rfl) 47 (by norm_num)
                (by exact_mod_cast hr47) hEq3 (by norm_num)
            · interval_cases r <;> exact absurd hr (by decide)
        · have hS13 : (183 / 169 : ℚ) ≤ S 13 b := by
            calc (183 / 169 : ℚ) = S 13 1 := by rw [S_one hq]; norm_num
              _ ≤ S 13 b := S_mono hq hb
          have hlhs : (121 / 81 : ℚ) * (183 / 169) * 1 ≤ S 3 a * S 13 b * S r c :=
            prod3_le (by norm_num) (by norm_num) (by norm_num) (hS3_2 (by omega)) hS13 hSrc_ge1
          norm_num at hEq3
          linarith
      · -- q = 17
        exact case_q17 hr hqr ha hb hc (by simpa using hEq)
      · -- q = 19
        exact case_q19 hr hqr ha hb hc (by simpa using hEq)
      · -- q = 23
        exact case_q23 hr hqr ha hb hc (by simpa using hEq)
