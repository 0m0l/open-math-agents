import OMAReductions.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R2

/-!
# No odd harmonic divisor number with two prime factors

We prove hypothesis `H1` of reduction `OeisA1599.eq_one_of_odd_of_a.R1.H2.R2`:
for distinct odd primes `p, q` and exponents `a, b ≥ 1` with `1 < a ∨ 1 < b`,
`(∑ i ≤ a, p^i) * (∑ j ≤ b, q^j)` never divides `p^a * q^b * ((a + 1) * (b + 1))`.

Factoring out `q^s = gcd(σ(p^a), q^b)` and `p^r = gcd(σ(q^b), p^a)` writes
`σ(p^a) = k * q^s`, `σ(q^b) = m * p^r` with `k * m ∣ (a + 1) * (b + 1)` and
`p^u * q^v < k * m < (15 / 8) * p^u * q^v` where `u = a - r` and `v = b - s`.
Eliminating `q^s` and `p^r` between the two geometric-series identities yields
`p^r * Δ = q^(v + 1) + k * (p - 1)` and `q^s * Δ = p^(u + 1) + m * (q - 1)` for
`Δ = p^(u + 1) * q^(v + 1) - (p - 1) * (q - 1) * (k * m) ≥ 1`, which forces
`max a b ≤ 16` and reduces all three remaining subcases to tiny finite checks.
-/

namespace OMA.Proof_OeisA1599_R1_H2_R2_H1

private def geom (p a : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (a + 1), p ^ i

private lemma geom_mul_sub {p : ℕ} (hp : 1 ≤ p) (a : ℕ) :
    (p - 1) * geom p a + 1 = p ^ (a + 1) := by
  induction a with
  | zero =>
    simp only [geom, Finset.sum_range_one, pow_zero, mul_one, zero_add, pow_one]
    omega
  | succ a ih =>
    have hstep : geom p (a + 1) = geom p a + p ^ (a + 1) := by
      simp [geom, Finset.sum_range_succ]
    rw [hstep, mul_add, add_right_comm, ih, pow_succ]
    have hmul : p ^ (a + 1) + (p - 1) * p ^ (a + 1) = p ^ (a + 1) * p := by
      calc
        p ^ (a + 1) + (p - 1) * p ^ (a + 1) = (1 + (p - 1)) * p ^ (a + 1) := by ring
        _ = p * p ^ (a + 1) := by rw [Nat.add_sub_of_le hp]
        _ = p ^ (a + 1) * p := mul_comm _ _
    exact hmul

private lemma pow_lt_geom {p a : ℕ} (ha : 0 < a) : p ^ a < geom p a := by
  cases a with
  | zero => omega
  | succ a =>
    have hstep : geom p (a + 1) = geom p a + p ^ (a + 1) := by
      simp [geom, Finset.sum_range_succ]
    have hpos : 0 < geom p a := by
      have h0 : 0 ∈ Finset.range (a + 1) := Finset.mem_range.mpr (Nat.succ_pos a)
      have hle : p ^ 0 ≤ geom p a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
      simp only [pow_zero] at hle
      omega
    omega

private lemma mul_geom_lt_pow {p : ℕ} (hp : 1 ≤ p) (a : ℕ) :
    (p - 1) * geom p a < p ^ (a + 1) := by
  have := geom_mul_sub hp a
  omega

private lemma coprime_geom_base {p : ℕ} (hp : 1 ≤ p) (a : ℕ) :
    Nat.Coprime (geom p a) p := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd (geom p a) p
  have hd1 : d ∣ geom p a := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ p := Nat.gcd_dvd_right _ _
  have hd3 : d ∣ (p - 1) * geom p a := dvd_mul_of_dvd_right hd1 (p - 1)
  have hd4 : d ∣ p ^ (a + 1) := dvd_trans hd2 (dvd_pow_self p (Nat.succ_ne_zero a))
  rw [← geom_mul_sub hp a] at hd4
  have hd5 : d ∣ 1 := (Nat.dvd_add_right hd3).mp hd4
  exact Nat.eq_one_of_dvd_one hd5

private lemma odd_prime_ge_three {p : ℕ} (hp : p.Prime) (ho : Odd p) : 3 ≤ p := by
  have h2 := hp.two_le
  obtain ⟨t, ht⟩ := ho
  omega

private lemma distinct_odd_primes_ratio {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hpo : Odd p) (hqo : Odd q) (hne : p ≠ q) :
    8 * (p * q) ≤ 15 * ((p - 1) * (q - 1)) := by
  obtain ⟨tp, htp⟩ := hpo
  obtain ⟨tq, htq⟩ := hqo
  have h5 : 5 ≤ p ∨ 5 ≤ q := by omega
  rcases h5 with h5 | h5
  · have h1 : p - 1 ≥ 4 := by omega
    have h2 : q - 1 ≥ 2 := by omega
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega]
    nlinarith
  · zify [show 1 ≤ p by omega, show 1 ≤ q by omega]
    nlinarith

private lemma geom_eq_div {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    geom p a = (p ^ (a + 1) - 1) / (p - 1) := by
  have h := geom_mul_sub (show 1 ≤ p by omega) a
  have hsub : p ^ (a + 1) - 1 = (p - 1) * geom p a := by omega
  rw [hsub, Nat.mul_div_cancel_left _ (by omega)]

private lemma pow_three_ge_case1 {a : ℕ} (ha : 6 ≤ a) :
    4 * (a + 1) ^ 2 ≤ 3 ^ (a - 1) := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    have hstep : 4 * (a + 1 + 1) ^ 2 ≤ 3 * (4 * (a + 1) ^ 2) := by nlinarith
    have hpow : 3 ^ (a + 1 - 1) = 3 * 3 ^ (a - 1) := by
      have : a + 1 - 1 = (a - 1) + 1 := by omega
      rw [this, pow_succ']
    omega

private lemma pow_three_ge_case2 {M : ℕ} (hM : 17 ≤ M) :
    3 * (M + 1) ^ 6 ≤ 3 ^ M := by
  induction M, hM using Nat.le_induction with
  | base => decide
  | succ M hM ih =>
    have hstep : (M + 2) ^ 6 ≤ 3 * (M + 1) ^ 6 := by
      have h2 : 5 * (M + 2) ≤ 6 * (M + 1) := by omega
      have h3 : (5 * (M + 2)) ^ 6 ≤ (6 * (M + 1)) ^ 6 := Nat.pow_le_pow_left h2 6
      have h5 : 15625 * (M + 2) ^ 6 ≤ 46656 * (M + 1) ^ 6 := by
        simpa [mul_pow] using h3
      omega
    have hpow : 3 ^ (M + 1) = 3 * 3 ^ M := pow_succ' 3 M
    rw [show M + 1 + 1 = M + 2 by omega, hpow]
    omega

private lemma pow_three_ge_case3 {M : ℕ} (hM : 15 ≤ M) :
    4 * (M + 1) ^ 6 ≤ 9 * 3 ^ M := by
  induction M, hM using Nat.le_induction with
  | base => decide
  | succ M hM ih =>
    have hstep : (M + 2) ^ 6 ≤ 3 * (M + 1) ^ 6 := by
      have h2 : 5 * (M + 2) ≤ 6 * (M + 1) := by omega
      have h3 : (5 * (M + 2)) ^ 6 ≤ (6 * (M + 1)) ^ 6 := Nat.pow_le_pow_left h2 6
      have h5 : 15625 * (M + 2) ^ 6 ≤ 46656 * (M + 1) ^ 6 := by
        simpa [mul_pow] using h3
      omega
    have hpow : 3 ^ (M + 1) = 3 * 3 ^ M := pow_succ' 3 M
    rw [show M + 1 + 1 = M + 2 by omega, hpow]
    omega

private def allBelow (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => f k && allBelow k f

private lemma allBelow_spec {n : ℕ} {f : ℕ → Bool}
    (h : allBelow n f = true) {x : ℕ} (hx : x < n) : f x = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private lemma of_if_true_else {P : Prop} [Decidable P] {b : Bool}
    (h : (if P then true else b) = true) (hP : ¬ P) : b = true := by
  rw [if_neg hP] at h; exact h

set_option maxHeartbeats 2000000 in
private theorem checkSubcase1_true :
    allBelow 6 (fun a =>
      if a < 2 then true else
      let P := 2 * (a + 1)
      allBelow (P + 1) (fun km =>
        if km < 4 ∨ P % km ≠ 0 then true else
        allBelow km (fun p =>
          if p < 3 ∨ p % 2 = 0 then true else
          let A := (p ^ (a + 1) - 1) / (p - 1)
          allBelow (a + 1) (fun u =>
            if u = 0 then true else
            let pu := p ^ u
            if ¬ (pu < km ∧ 8 * km < 15 * pu) then true else
            let pr := p ^ (a - u)
            allBelow (km + 1) (fun k =>
              if k = 0 ∨ km % k ≠ 0 then true else
              if A % k ≠ 0 then true else
              let q := A / k
              let m := km / k
              decide (m * pr ≠ q + 1)))))) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem checkSubcase2_true :
    allBelow 17 (fun a =>
      if a = 0 then true else
      allBelow 17 (fun b =>
        if b < 2 then true else
        let P := (a + 1) * (b + 1)
        if ¬ (3 ^ b < 2 * P ^ 2 ∧ 3 ^ a < 2 * P ^ 2 + P ^ 3) then true else
        allBelow P (fun p =>
          if p < 3 ∨ p % 2 = 0 then true else
          if ¬ (p ^ a < 2 * P ^ 2 + P ^ 3) then true else
          let A := (p ^ (a + 1) - 1) / (p - 1)
          allBelow (a + 1) (fun u =>
            if u = 0 then true else
            let pu := p ^ u
            if pu ≥ P then true else
            let hi := min P ((15 * pu - 1) / 8)
            allBelow (hi + 1) (fun km =>
              if km ≤ pu ∨ P % km ≠ 0 then true else
              let pr := p ^ (a - u)
              allBelow (km + 1) (fun k =>
                if k = 0 ∨ km % k ≠ 0 then true else
                if A % k ≠ 0 then true else
                let qb := A / k
                let m := km / k
                let mpr := m * pr
                if mpr ≤ qb then true else
                let diff := mpr - qb
                if (mpr - 1) % diff ≠ 0 then true else
                let q := (mpr - 1) / diff
                decide (¬ (3 ≤ q ∧ q ^ b = qb)))))))) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem checkSubcase3_true :
    allBelow 15 (fun a =>
      if a = 0 then true else
      allBelow 15 (fun b =>
        if b = 0 then true else
        let P := (a + 1) * (b + 1)
        if ¬ (15 < P ∧ 9 * 3 ^ a < 3 * P ^ 2 + P ^ 3 ∧ 9 * 5 ^ b < 3 * P ^ 2 + P ^ 3) then true else
        allBelow (P / 5 + 1) (fun p =>
          if p < 3 ∨ p % 2 = 0 then true else
          allBelow (a + 1) (fun u =>
            if u = 0 then true else
            let pu := p ^ u
            if 5 * pu ≥ P then true else
            allBelow (P / pu + 1) (fun q =>
              if q ≤ p ∨ q % 2 = 0 then true else
              allBelow (b + 1) (fun v =>
                if v = 0 then true else
                let qv := q ^ v
                let puqv := pu * qv
                if puqv ≥ P then true else
                let hi := min P ((15 * puqv - 1) / 8)
                allBelow (hi + 1) (fun km =>
                  if km ≤ puqv ∨ P % km ≠ 0 then true else
                  let lhs := (pu * p) * (qv * q)
                  let rhs := km * ((p - 1) * (q - 1))
                  if lhs ≤ rhs then true else
                  let Δ := lhs - rhs
                  let prD := p ^ (a - u) * Δ
                  let qsD := q ^ (b - v) * Δ
                  let qv1 := qv * q
                  let pu1 := pu * p
                  if prD ≤ qv1 ∨ qsD ≤ pu1 then true else
                  if (prD - qv1) % (p - 1) ≠ 0 ∨ (qsD - pu1) % (q - 1) ≠ 0 then true else
                  let k := (prD - qv1) / (p - 1)
                  let m := (qsD - pu1) / (q - 1)
                  decide (k * m ≠ km)))))))) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private lemma no_subcase3_ordered {p q a b r s u v k m : ℕ}
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpo : Odd p) (hqo : Odd q) (hpq : p < q)
    (ha : 0 < a) (hb : 0 < b) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hru : r + u = a) (hsv : s + v = b)
    (hk : 0 < k) (hm : 0 < m)
    (hA : geom p a = k * q ^ s) (hB : geom q b = m * p ^ r)
    (hdvd : k * m ∣ (a + 1) * (b + 1))
    (hlo : p ^ u * q ^ v < k * m)
    (hhi : (p - 1) * (q - 1) * (k * m) < p ^ (u + 1) * q ^ (v + 1))
    (h8 : 8 * (k * m) < 15 * (p ^ u * q ^ v)) : False := by
  set P := (a + 1) * (b + 1)
  set km := k * m
  have hPpos : 0 < P := Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)
  have hkm_le : km ≤ P := Nat.le_of_dvd hPpos hdvd
  have hq5 : 5 ≤ q := by
    obtain ⟨tp, htp⟩ := hpo
    obtain ⟨tq, htq⟩ := hqo
    omega
  have hpu_ge : p ≤ p ^ u := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ u := Nat.pow_le_pow_right (by omega) hu
  have hqv_ge : q ≤ q ^ v := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ v := Nat.pow_le_pow_right (by omega) hv
  have hpq_lt_P : p * q < P := by
    have h1 : p * q ≤ p ^ u * q ^ v := Nat.mul_le_mul hpu_ge hqv_ge
    omega
  have hP15 : 15 < P := by nlinarith only [hp3, hq5, hpq_lt_P]
  have hpu_qv_lt : p ^ u * q ^ v < P := lt_of_lt_of_le hlo hkm_le
  set Δ := p ^ (u + 1) * q ^ (v + 1) - (p - 1) * (q - 1) * km
  have hΔ_pos : 1 ≤ Δ := by omega
  have hΔeq : Δ + (p - 1) * (q - 1) * (k * m) = p ^ (u + 1) * q ^ (v + 1) :=
    Nat.sub_add_cancel hhi.le
  have hElim1 : p ^ r * Δ = q ^ (v + 1) + k * (p - 1) := by
    have h1 := geom_mul_sub (show 1 ≤ p by omega) a
    have h2 := geom_mul_sub (show 1 ≤ q by omega) b
    rw [hA] at h1
    rw [hB] at h2
    have hpa : p ^ (a + 1) = p ^ (u + 1) * p ^ r := by
      rw [← pow_add]; congr 1; omega
    have hqb : q ^ (b + 1) = q ^ (v + 1) * q ^ s := by
      rw [← pow_add]; congr 1; omega
    rw [hpa] at h1
    rw [hqb] at h2
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega] at h1 h2 hΔeq ⊢
    linear_combination
      -(q : ℤ) ^ (v + 1) * h1 - ((p : ℤ) - 1) * (k : ℤ) * h2 + (p : ℤ) ^ r * hΔeq
  have hElim2 : q ^ s * Δ = p ^ (u + 1) + m * (q - 1) := by
    have h1 := geom_mul_sub (show 1 ≤ p by omega) a
    have h2 := geom_mul_sub (show 1 ≤ q by omega) b
    rw [hA] at h1
    rw [hB] at h2
    have hpa : p ^ (a + 1) = p ^ (u + 1) * p ^ r := by
      rw [← pow_add]; congr 1; omega
    have hqb : q ^ (b + 1) = q ^ (v + 1) * q ^ s := by
      rw [← pow_add]; congr 1; omega
    rw [hpa] at h1
    rw [hqb] at h2
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega] at h1 h2 hΔeq ⊢
    linear_combination
      -(p : ℤ) ^ (u + 1) * h2 - ((q : ℤ) - 1) * (m : ℤ) * h1 + (q : ℤ) ^ s * hΔeq
  have hpr_le : p ^ r ≤ q ^ (v + 1) + k * (p - 1) := by
    calc p ^ r = p ^ r * 1 := (mul_one _).symm
      _ ≤ p ^ r * Δ := Nat.mul_le_mul_left _ hΔ_pos
      _ = q ^ (v + 1) + k * (p - 1) := hElim1
  have hqs_le : q ^ s ≤ p ^ (u + 1) + m * (q - 1) := by
    calc q ^ s = q ^ s * 1 := (mul_one _).symm
      _ ≤ q ^ s * Δ := Nat.mul_le_mul_left _ hΔ_pos
      _ = p ^ (u + 1) + m * (q - 1) := hElim2
  have hk_le : k ≤ P := by
    have : k ≤ k * m := Nat.le_mul_of_pos_right k hm
    omega
  have hm_le : m ≤ P := by
    have : m ≤ k * m := Nat.le_mul_of_pos_left m hk
    omega
  have h3p : 3 * p ^ u < P := by
    have : 3 * p ^ u ≤ p ^ u * q ^ v := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left (p ^ u) (hq3.trans hqv_ge)
    omega
  have h3q : 3 * q ^ v < P := by
    have : 3 * q ^ v ≤ p ^ u * q ^ v := Nat.mul_le_mul_right (q ^ v) (hp3.trans hpu_ge)
    omega
  have h9pa : 9 * p ^ a < 3 * P ^ 2 + P ^ 3 := by
    have h1 : p ^ a = p ^ u * p ^ r := by rw [← pow_add]; congr 1; omega
    have h2 : p ^ a ≤ p ^ u * q ^ (v + 1) + p ^ u * (k * (p - 1)) := by
      rw [h1]
      calc p ^ u * p ^ r ≤ p ^ u * (q ^ (v + 1) + k * (p - 1)) := Nat.mul_le_mul_left _ hpr_le
        _ = p ^ u * q ^ (v + 1) + p ^ u * (k * (p - 1)) := mul_add _ _ _
    have h3 : p ^ u * q ^ (v + 1) = (p ^ u * q ^ v) * q := by rw [pow_succ]; ring
    have h4 : 9 * (p ^ u * q ^ (v + 1)) < 3 * P ^ 2 := by
      rw [h3]
      have h3q' : 3 * q < P := by nlinarith only [hp3, hpq_lt_P]
      nlinarith only [hpu_qv_lt, h3q', hPpos]
    have h5 : 9 * (p ^ u * (k * (p - 1))) < P ^ 3 := by
      have h3p' : 3 * (p - 1) < P := by omega
      have hmul : (3 * p ^ u) * (3 * (p - 1)) < P * P :=
        Nat.mul_lt_mul_of_lt_of_lt h3p h3p'
      calc 9 * (p ^ u * (k * (p - 1))) = k * ((3 * p ^ u) * (3 * (p - 1))) := by ring
        _ ≤ P * ((3 * p ^ u) * (3 * (p - 1))) := Nat.mul_le_mul_right _ hk_le
        _ < P * (P * P) := Nat.mul_lt_mul_of_pos_left hmul hPpos
        _ = P ^ 3 := by ring
    omega
  have h9qb : 9 * q ^ b < 3 * P ^ 2 + P ^ 3 := by
    have h1 : q ^ b = q ^ v * q ^ s := by rw [← pow_add]; congr 1; omega
    have h2 : q ^ b ≤ q ^ v * p ^ (u + 1) + q ^ v * (m * (q - 1)) := by
      rw [h1]
      calc q ^ v * q ^ s ≤ q ^ v * (p ^ (u + 1) + m * (q - 1)) := Nat.mul_le_mul_left _ hqs_le
        _ = q ^ v * p ^ (u + 1) + q ^ v * (m * (q - 1)) := mul_add _ _ _
    have h3 : q ^ v * p ^ (u + 1) = (p ^ u * q ^ v) * p := by rw [pow_succ]; ring
    have h4 : 9 * (q ^ v * p ^ (u + 1)) < 3 * P ^ 2 := by
      rw [h3]
      have h3p' : 3 * p < P := by nlinarith only [hq3, hpq_lt_P]
      nlinarith only [hpu_qv_lt, h3p', hPpos]
    have h5 : 9 * (q ^ v * (m * (q - 1))) < P ^ 3 := by
      have h3q' : 3 * (q - 1) < P := by omega
      have hmul : (3 * q ^ v) * (3 * (q - 1)) < P * P :=
        Nat.mul_lt_mul_of_lt_of_lt h3q h3q'
      calc 9 * (q ^ v * (m * (q - 1))) = m * ((3 * q ^ v) * (3 * (q - 1))) := by ring
        _ ≤ P * ((3 * q ^ v) * (3 * (q - 1))) := Nat.mul_le_mul_right _ hm_le
        _ < P * (P * P) := Nat.mul_lt_mul_of_pos_left hmul hPpos
        _ = P ^ 3 := by ring
    omega
  have h93a : 9 * 3 ^ a < 3 * P ^ 2 + P ^ 3 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hp3 a)) h9pa
  have h95b : 9 * 5 ^ b < 3 * P ^ 2 + P ^ 3 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hq5 b)) h9qb
  have hMlt : max a b < 15 := by
    by_contra hge
    push Not at hge
    set M := max a b
    have hPM : P ≤ (M + 1) ^ 2 := by
      have haM : a + 1 ≤ M + 1 := Nat.add_le_add_right (le_max_left a b) 1
      have hbM : b + 1 ≤ M + 1 := Nat.add_le_add_right (le_max_right a b) 1
      calc P = (a + 1) * (b + 1) := rfl
        _ ≤ (M + 1) * (M + 1) := Nat.mul_le_mul haM hbM
        _ = (M + 1) ^ 2 := (sq _).symm
    have h9M : 9 * 3 ^ M < 3 * P ^ 2 + P ^ 3 := by
      rcases le_total a b with hab | hba
      · have hMb : M = b := max_eq_right hab
        rw [hMb]
        have : 3 ^ b ≤ 5 ^ b := Nat.pow_le_pow_left (by decide) b
        omega
      · have hMa : M = a := max_eq_left hba
        rw [hMa]
        exact h93a
    have hP3 : 3 * P ^ 2 + P ^ 3 ≤ 4 * (M + 1) ^ 6 := by
      have h1 : P ^ 2 ≤ (M + 1) ^ 4 := by
        calc P ^ 2 ≤ ((M + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hPM 2
          _ = (M + 1) ^ 4 := by ring
      have h2 : P ^ 3 ≤ (M + 1) ^ 6 := by
        calc P ^ 3 ≤ ((M + 1) ^ 2) ^ 3 := Nat.pow_le_pow_left hPM 3
          _ = (M + 1) ^ 6 := by ring
      have h3 : (M + 1) ^ 4 ≤ (M + 1) ^ 6 :=
        Nat.pow_le_pow_right (Nat.succ_pos M) (by decide)
      omega
    have hbig := pow_three_ge_case3 hge
    omega
  have ha15 : a < 15 := lt_of_le_of_lt (le_max_left a b) hMlt
  have hb15 : b < 15 := lt_of_le_of_lt (le_max_right a b) hMlt
  have h5pu : 5 * p ^ u < P := by
    have : 5 * p ^ u ≤ p ^ u * q ^ v := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left (p ^ u) (hq5.trans hqv_ge)
    omega
  have hp_bound : p < P / 5 + 1 := by
    have : 5 * p < P := by nlinarith only [h5pu, hpu_ge]
    omega
  have hq_bound : q < P / p ^ u + 1 := by
    have hpuq : p ^ u * q < P := lt_of_le_of_lt (Nat.mul_le_mul_left (p ^ u) hqv_ge) hpu_qv_lt
    have hpu_pos : 0 < p ^ u := by positivity
    have hle : q ≤ P / p ^ u := by
      rw [Nat.le_div_iff_mul_le hpu_pos]
      nlinarith only [hpuq]
    omega
  have hkm_hi : km < min ((a + 1) * (b + 1)) ((15 * (p ^ u * q ^ v) - 1) / 8) + 1 := by omega
  have hp_odd : p % 2 ≠ 0 := by obtain ⟨t, ht⟩ := hpo; omega
  have hq_odd : q % 2 ≠ 0 := by obtain ⟨t, ht⟩ := hqo; omega
  have hPmod : (a + 1) * (b + 1) % km = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
  have h5pu' : 5 * p ^ u < (a + 1) * (b + 1) := h5pu
  have hpu_qv_lt' : p ^ u * q ^ v < (a + 1) * (b + 1) := hpu_qv_lt
  have h1 := of_if_true_else (allBelow_spec checkSubcase3_true ha15) (by omega)
  have h2 := of_if_true_else (allBelow_spec h1 hb15) (by omega)
  have h2' := of_if_true_else h2 (not_not.mpr ⟨hP15, h93a, h95b⟩)
  have h3 := of_if_true_else (allBelow_spec h2' hp_bound) (by omega)
  have h4 := of_if_true_else (allBelow_spec h3 (by omega : u < a + 1)) (by omega)
  have h4' := of_if_true_else h4 (by omega)
  have h5 := of_if_true_else (allBelow_spec h4' hq_bound) (by omega)
  have h6 := of_if_true_else (allBelow_spec h5 (by omega : v < b + 1)) (by omega)
  have h6' := of_if_true_else h6 (by omega)
  have h7 := of_if_true_else (allBelow_spec h6' hkm_hi) (by omega)
  have hlhs_eq : p ^ u * p * (q ^ v * q) = p ^ (u + 1) * q ^ (v + 1) := by
    rw [pow_succ, pow_succ]
  have hrhs_eq : km * ((p - 1) * (q - 1)) = (p - 1) * (q - 1) * km := mul_comm _ _
  have h7' := of_if_true_else h7 (by rw [hlhs_eq, hrhs_eq]; omega)
  have hΔ_eq : p ^ u * p * (q ^ v * q) - km * ((p - 1) * (q - 1)) = Δ := by
    rw [hlhs_eq, hrhs_eq]
  have hpr_eq : p ^ (a - u) * (p ^ u * p * (q ^ v * q) - km * ((p - 1) * (q - 1))) =
      q ^ (v + 1) + k * (p - 1) := by
    rw [hΔ_eq, show a - u = r by omega, hElim1]
  have hqs_eq : q ^ (b - v) * (p ^ u * p * (q ^ v * q) - km * ((p - 1) * (q - 1))) =
      p ^ (u + 1) + m * (q - 1) := by
    rw [hΔ_eq, show b - v = s by omega, hElim2]
  have hqv1 : q ^ v * q = q ^ (v + 1) := (pow_succ q v).symm
  have hpu1 : p ^ u * p = p ^ (u + 1) := (pow_succ p u).symm
  have h7'' := of_if_true_else h7' (by
    rw [hpr_eq, hqs_eq, hqv1, hpu1]
    have hkp : 0 < k * (p - 1) := Nat.mul_pos hk (by omega)
    have hmq : 0 < m * (q - 1) := Nat.mul_pos hm (by omega)
    omega)
  have h7''' := of_if_true_else h7'' (by
    rw [hpr_eq, hqs_eq, hqv1, hpu1, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
      Nat.mul_mod_left, Nat.mul_mod_left]
    simp)
  have hfinal := of_decide_eq_true h7'''
  rw [hpr_eq, hqs_eq, hqv1, hpu1,
    Nat.add_sub_cancel_left (q ^ (v + 1)) (k * (p - 1)),
    Nat.add_sub_cancel_left (p ^ (u + 1)) (m * (q - 1)),
    Nat.mul_div_cancel k (show 0 < p - 1 by omega),
    Nat.mul_div_cancel m (show 0 < q - 1 by omega)] at hfinal
  exact hfinal rfl

set_option maxHeartbeats 1000000 in
private lemma no_solution_of_u_pos {p q a b r s u v k m : ℕ}
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpo : Odd p) (hqo : Odd q) (hne : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) (hab : 1 < a ∨ 1 < b) (hu : 1 ≤ u)
    (hru : r + u = a) (hsv : s + v = b)
    (hk : 0 < k) (hm : 0 < m)
    (hA : geom p a = k * q ^ s) (hB : geom q b = m * p ^ r)
    (hdvd : k * m ∣ (a + 1) * (b + 1))
    (hlo : p ^ u * q ^ v < k * m)
    (hhi : (p - 1) * (q - 1) * (k * m) < p ^ (u + 1) * q ^ (v + 1))
    (h8 : 8 * (k * m) < 15 * (p ^ u * q ^ v)) : False := by
  by_cases hv : 1 ≤ v
  · rcases lt_or_gt_of_ne hne with hpq | hqp
    · exact no_subcase3_ordered hp3 hq3 hpo hqo hpq ha hb hu hv hru hsv hk hm hA hB hdvd hlo hhi h8
    · exact no_subcase3_ordered hq3 hp3 hqo hpo hqp hb ha hv hu hsv hru hm hk hB hA
        (by simpa [mul_comm] using hdvd)
        (by simpa [mul_comm] using hlo)
        (by
          have h1 : (q - 1) * (p - 1) * (m * k) = (p - 1) * (q - 1) * (k * m) := by ring
          have h2 : q ^ (v + 1) * p ^ (u + 1) = p ^ (u + 1) * q ^ (v + 1) := mul_comm _ _
          omega)
        (by
          have h1 : 8 * (m * k) = 8 * (k * m) := by ring
          have h2 : 15 * (q ^ v * p ^ u) = 15 * (p ^ u * q ^ v) := by ring
          omega)
  · have hv0 : v = 0 := by omega
    subst hv0
    have hsb : s = b := by omega
    subst s
    simp only [pow_zero, mul_one] at hlo h8
    set P := (a + 1) * (b + 1)
    set km := k * m
    have hPpos : 0 < P := Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)
    have hkm_le : km ≤ P := Nat.le_of_dvd hPpos hdvd
    have hpu_ge : p ≤ p ^ u := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ u := Nat.pow_le_pow_right (by omega) hu
    have hp_lt_km : p < km := lt_of_le_of_lt hpu_ge hlo
    have hp_lt_P : p < P := lt_of_lt_of_le hp_lt_km hkm_le
    by_cases hb1 : b = 1
    · subst hb1
      have ha2 : 2 ≤ a := by omega
      have hP2 : P = 2 * (a + 1) := by dsimp [P]; ring
      have hB1 : m * p ^ r = q + 1 := by
        have hgb : geom q 1 = 1 + q := by simp [geom, Finset.sum_range_succ]
        omega
      have hpr_dvd : p ^ r ∣ k * (p - 1) - 1 := by
        have h1 := geom_mul_sub (show 1 ≤ p by omega) a
        rw [hA, pow_one] at h1
        have hpa : p ^ (a + 1) = p ^ r * p ^ (u + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpa] at h1
        have hkp : 1 ≤ k * (p - 1) := Nat.mul_pos hk (by omega)
        have hmul : p ^ r * (m * (p - 1) * k) = p ^ r * p ^ (u + 1) + (k * (p - 1) - 1) := by
          have hq1 : (p - 1) * (k * (q + 1)) = (p - 1) * (k * q) + k * (p - 1) := by ring
          have hq2 : (p - 1) * (k * (q + 1)) = p ^ r * (m * (p - 1) * k) := by
            rw [← hB1]; ring
          omega
        exact (Nat.dvd_add_right (dvd_mul_right (p ^ r) (p ^ (u + 1)))).mp
          ⟨m * (p - 1) * k, hmul.symm⟩
      have hkp_pos : 0 < k * (p - 1) - 1 := by
        have h1 : 1 * 2 ≤ k * (p - 1) := Nat.mul_le_mul hk (by omega)
        omega
      have hpr_lt : p ^ r < k * p := by
        have hle := Nat.le_of_dvd hkp_pos hpr_dvd
        have : k * (p - 1) < k * p := Nat.mul_lt_mul_of_pos_left (by omega) hk
        omega
      have h3a : 3 ^ (a - 1) < 4 * (a + 1) ^ 2 := by
        have hpa1 : 3 ^ (a - 1) ≤ p ^ (a - 1) := Nat.pow_le_pow_left hp3 (a - 1)
        have hbound : p ^ (a - 1) < 4 * (a + 1) ^ 2 := by
          by_cases hr0 : r = 0
          · have hau : a = u := by omega
            have hle : p ^ (a - 1) ≤ p ^ u := Nat.pow_le_pow_right (by omega) (by omega)
            have h1 : p ^ u < 2 * (a + 1) := by omega
            nlinarith only [hle, h1]
          · have hr1 : 1 ≤ r := by omega
            have hpr1 : p ^ (r - 1) < k := by
              have hsplit : p ^ r = p ^ (r - 1) * p := by
                rw [← pow_succ]; congr 1; omega
              rw [hsplit] at hpr_lt
              exact Nat.lt_of_mul_lt_mul_right hpr_lt
            have hsplit2 : p ^ (a - 1) = p ^ (r - 1) * p ^ u := by
              rw [← pow_add]; congr 1; omega
            have hk_le2 : k ≤ 2 * (a + 1) := by
              have : k ≤ km := Nat.le_mul_of_pos_right k hm
              omega
            have hpu_lt2 : p ^ u < 2 * (a + 1) := by omega
            rw [hsplit2]
            calc p ^ (r - 1) * p ^ u < k * (2 * (a + 1)) := Nat.mul_lt_mul_of_lt_of_lt hpr1 hpu_lt2
              _ ≤ 2 * (a + 1) * (2 * (a + 1)) := Nat.mul_le_mul_right _ hk_le2
              _ = 4 * (a + 1) ^ 2 := by ring
        omega
      have ha6 : a < 6 := by
        by_contra hge
        push Not at hge
        have := pow_three_ge_case1 hge
        omega
      have hp_odd : p % 2 ≠ 0 := by obtain ⟨t, ht⟩ := hpo; omega
      have hPmod : 2 * (a + 1) % km = 0 := Nat.dvd_iff_mod_eq_zero.mp (hP2 ▸ hdvd)
      have hk_le_km : k ≤ km := Nat.le_mul_of_pos_right k hm
      have hk_dvd_km : km % k = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_right k m)
      have hAeq : (p ^ (a + 1) - 1) / (p - 1) = k * q := by
        rw [← geom_eq_div (by omega) a, hA, pow_one]
      have h1 := of_if_true_else (allBelow_spec checkSubcase1_true ha6) (by omega)
      have h2 := of_if_true_else (allBelow_spec h1 (by omega : km < 2 * (a + 1) + 1)) (by omega)
      have h3 := of_if_true_else (allBelow_spec h2 hp_lt_km) (by omega)
      have h4 := of_if_true_else (allBelow_spec h3 (by omega : u < a + 1)) (by omega)
      have h4' := of_if_true_else h4 (not_not.mpr ⟨hlo, h8⟩)
      have h5 := of_if_true_else (allBelow_spec h4' (by omega : k < km + 1)) (by omega)
      have h5' := of_if_true_else h5 (by rw [hAeq, Nat.mul_mod_right]; simp)
      have hfinal := of_decide_eq_true h5'
      rw [hAeq, Nat.mul_div_cancel_left q hk, Nat.mul_div_cancel_left m hk,
        show a - u = r by omega] at hfinal
      exact hfinal hB1
    · have hb2 : 2 ≤ b := by omega
      have hhi' : (p - 1) * (q - 1) * km < p ^ (u + 1) * q := by simpa using hhi
      set Δ := p ^ (u + 1) * q - (p - 1) * (q - 1) * km
      have hΔ_pos : 1 ≤ Δ := by omega
      have hΔeq : Δ + (p - 1) * (q - 1) * (k * m) = p ^ (u + 1) * q :=
        Nat.sub_add_cancel hhi'.le
      have hElim1 : p ^ r * Δ = q + k * (p - 1) := by
        have h1 := geom_mul_sub (show 1 ≤ p by omega) a
        have h2 := geom_mul_sub (show 1 ≤ q by omega) b
        rw [hA] at h1
        rw [hB] at h2
        have hpa : p ^ (a + 1) = p ^ (u + 1) * p ^ r := by
          rw [← pow_add]; congr 1; omega
        have hqb : q ^ (b + 1) = q * q ^ b := pow_succ' q b
        rw [hpa] at h1
        rw [hqb] at h2
        zify [show 1 ≤ p by omega, show 1 ≤ q by omega] at h1 h2 hΔeq ⊢
        linear_combination
          -(q : ℤ) * h1 - ((p : ℤ) - 1) * (k : ℤ) * h2 + (p : ℤ) ^ r * hΔeq
      have hElim2 : q ^ b * Δ = p ^ (u + 1) + m * (q - 1) := by
        have h1 := geom_mul_sub (show 1 ≤ p by omega) a
        have h2 := geom_mul_sub (show 1 ≤ q by omega) b
        rw [hA] at h1
        rw [hB] at h2
        have hpa : p ^ (a + 1) = p ^ (u + 1) * p ^ r := by
          rw [← pow_add]; congr 1; omega
        have hqb : q ^ (b + 1) = q * q ^ b := pow_succ' q b
        rw [hpa] at h1
        rw [hqb] at h2
        zify [show 1 ≤ p by omega, show 1 ≤ q by omega] at h1 h2 hΔeq ⊢
        linear_combination
          -(p : ℤ) ^ (u + 1) * h2 - ((q : ℤ) - 1) * (m : ℤ) * h1 + (q : ℤ) ^ b * hΔeq
      have hk_le : k ≤ P := by
        have : k ≤ km := Nat.le_mul_of_pos_right k hm
        omega
      have hm_le : m ≤ P := by
        have : m ≤ km := Nat.le_mul_of_pos_left m hk
        omega
      have hpu_lt_P : p ^ u < P := lt_of_lt_of_le hlo hkm_le
      have hqb_lt : q ^ b < P ^ 2 + P * q := by
        have h1 : q ^ b ≤ p ^ (u + 1) + m * (q - 1) := by
          calc q ^ b = q ^ b * 1 := (mul_one _).symm
            _ ≤ q ^ b * Δ := Nat.mul_le_mul_left _ hΔ_pos
            _ = p ^ (u + 1) + m * (q - 1) := hElim2
        have h2 : p ^ (u + 1) < P ^ 2 := by
          rw [pow_succ]
          calc p ^ u * p < P * P := Nat.mul_lt_mul_of_lt_of_lt hpu_lt_P hp_lt_P
            _ = P ^ 2 := (sq P).symm
        have h3 : m * (q - 1) ≤ P * q := Nat.mul_le_mul hm_le (Nat.sub_le q 1)
        omega
      have hq_lt_2P : q < 2 * P := by
        by_contra hge
        push Not at hge
        have hq2 : q ^ 2 ≤ q ^ b := Nat.pow_le_pow_right (by omega) hb2
        have h1 : 2 * (P * q) ≤ q ^ 2 := by nlinarith only [hge]
        have h2 : P ^ 2 < P * q := by nlinarith only [hge, hPpos]
        omega
      have h3b : 3 ^ b < 2 * P ^ 2 := by
        have hP6 : 6 ≤ P := by
          have ha1 : 2 ≤ a + 1 := by omega
          have hb1' : 3 ≤ b + 1 := by omega
          exact Nat.mul_le_mul ha1 hb1'
        by_cases hhalf : 2 * (P * q) ≤ q ^ b
        · have h3le : 3 ^ b ≤ q ^ b := Nat.pow_le_pow_left hq3 b
          omega
        · push Not at hhalf
          have hqb_split : q ^ b = q ^ (b - 1) * q := by
            rw [← pow_succ]; congr 1; omega
          rw [hqb_split] at hhalf
          have hqb1 : q ^ (b - 1) < 2 * P := by nlinarith only [hhalf, hq3]
          have h3b1 : 3 ^ (b - 1) ≤ q ^ (b - 1) := Nat.pow_le_pow_left hq3 (b - 1)
          have h3split : 3 ^ b = 3 * 3 ^ (b - 1) := by
            rw [← pow_succ']; congr 1; omega
          nlinarith only [hP6, hqb1, h3b1, h3split]
      have hpa_lt : p ^ a < 2 * P ^ 2 + P ^ 3 := by
        have h1 : p ^ r ≤ q + k * (p - 1) := by
          calc p ^ r = p ^ r * 1 := (mul_one _).symm
            _ ≤ p ^ r * Δ := Nat.mul_le_mul_left _ hΔ_pos
            _ = q + k * (p - 1) := hElim1
        have h2 : p ^ a = p ^ u * p ^ r := by rw [← pow_add]; congr 1; omega
        rw [h2]
        have h3 : p ^ u * q < 2 * P ^ 2 := by nlinarith only [hpu_lt_P, hq_lt_2P, hPpos]
        have h4 : p ^ u * (k * (p - 1)) < P ^ 3 := by
          have hkp1 : k * (p - 1) < P ^ 2 := by
            calc k * (p - 1) ≤ P * (p - 1) := Nat.mul_le_mul_right _ hk_le
              _ < P * P := Nat.mul_lt_mul_of_pos_left (by omega) hPpos
              _ = P ^ 2 := (sq P).symm
          calc p ^ u * (k * (p - 1)) < P * P ^ 2 := Nat.mul_lt_mul_of_lt_of_lt hpu_lt_P hkp1
            _ = P ^ 3 := by ring
        calc p ^ u * p ^ r ≤ p ^ u * (q + k * (p - 1)) := Nat.mul_le_mul_left _ h1
          _ = p ^ u * q + p ^ u * (k * (p - 1)) := mul_add _ _ _
          _ < 2 * P ^ 2 + P ^ 3 := by omega
      have h3a : 3 ^ a < 2 * P ^ 2 + P ^ 3 :=
        lt_of_le_of_lt (Nat.pow_le_pow_left hp3 a) hpa_lt
      have hMlt : max a b < 17 := by
        by_contra hge
        push Not at hge
        set M := max a b
        have hPM : P ≤ (M + 1) ^ 2 := by
          have haM : a + 1 ≤ M + 1 := Nat.add_le_add_right (le_max_left a b) 1
          have hbM : b + 1 ≤ M + 1 := Nat.add_le_add_right (le_max_right a b) 1
          calc P = (a + 1) * (b + 1) := rfl
            _ ≤ (M + 1) * (M + 1) := Nat.mul_le_mul haM hbM
            _ = (M + 1) ^ 2 := (sq _).symm
        have h3M : 3 ^ M < 2 * P ^ 2 + P ^ 3 := by
          rcases le_total a b with hab | hba
          · have hMb : M = b := max_eq_right hab
            rw [hMb]; omega
          · have hMa : M = a := max_eq_left hba
            rw [hMa]; exact h3a
        have hP3 : 2 * P ^ 2 + P ^ 3 ≤ 3 * (M + 1) ^ 6 := by
          have h1 : P ^ 2 ≤ (M + 1) ^ 4 := by
            calc P ^ 2 ≤ ((M + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hPM 2
              _ = (M + 1) ^ 4 := by ring
          have h2 : P ^ 3 ≤ (M + 1) ^ 6 := by
            calc P ^ 3 ≤ ((M + 1) ^ 2) ^ 3 := Nat.pow_le_pow_left hPM 3
              _ = (M + 1) ^ 6 := by ring
          have h3 : (M + 1) ^ 4 ≤ (M + 1) ^ 6 :=
            Nat.pow_le_pow_right (Nat.succ_pos M) (by decide)
          omega
        have hbig := pow_three_ge_case2 hge
        omega
      have ha17 : a < 17 := lt_of_le_of_lt (le_max_left a b) hMlt
      have hb17 : b < 17 := lt_of_le_of_lt (le_max_right a b) hMlt
      have hkm_hi : km < min ((a + 1) * (b + 1)) ((15 * p ^ u - 1) / 8) + 1 := by omega
      have hp_odd : p % 2 ≠ 0 := by obtain ⟨t, ht⟩ := hpo; omega
      have hPmod : (a + 1) * (b + 1) % km = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
      have hpu_lt_P' : p ^ u < (a + 1) * (b + 1) := hpu_lt_P
      have hk_le_km : k ≤ km := Nat.le_mul_of_pos_right k hm
      have hk_dvd_km : km % k = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_right k m)
      have hAeq : (p ^ (a + 1) - 1) / (p - 1) = k * q ^ b := by
        rw [← geom_eq_div (by omega) a, hA]
      have hm_eq : km / k = m := Nat.mul_div_cancel_left m hk
      have hr_eq : a - u = r := by omega
      have hmpr_gt : q ^ b < m * p ^ r := by
        rw [← hB]
        exact pow_lt_geom hb
      have hdiff_mul : (m * p ^ r - q ^ b) * q = m * p ^ r - 1 := by
        have hgb := geom_mul_sub (show 1 ≤ q by omega) b
        rw [hB, pow_succ] at hgb
        zify [show q ^ b ≤ m * p ^ r by omega, show 1 ≤ m * p ^ r by omega, show 1 ≤ q by omega]
        zify [show 1 ≤ q by omega] at hgb
        linear_combination hgb
      have hdiff_pos : 0 < m * p ^ r - q ^ b := by omega
      have hmod_zero : (m * p ^ r - 1) % (m * p ^ r - q ^ b) = 0 := by
        rw [← hdiff_mul, Nat.mul_mod_right]
      have hdiv_q : (m * p ^ r - 1) / (m * p ^ r - q ^ b) = q := by
        rw [← hdiff_mul, Nat.mul_div_cancel_left q hdiff_pos]
      have h1 := of_if_true_else (allBelow_spec checkSubcase2_true ha17) (by omega)
      have h2 := of_if_true_else (allBelow_spec h1 hb17) (by omega)
      have h2' := of_if_true_else h2 (not_not.mpr ⟨h3b, h3a⟩)
      have h3 := of_if_true_else (allBelow_spec h2' hp_lt_P) (by omega)
      have h3' := of_if_true_else h3 (not_not.mpr hpa_lt)
      have h4 := of_if_true_else (allBelow_spec h3' (by omega : u < a + 1)) (by omega)
      have h4' := of_if_true_else h4 (by omega)
      have h5 := of_if_true_else (allBelow_spec h4' hkm_hi) (by omega)
      have h6 := of_if_true_else (allBelow_spec h5 (by omega : k < km + 1)) (by omega)
      have h6' := of_if_true_else h6 (by rw [hAeq, Nat.mul_mod_right]; simp)
      have h6'' := of_if_true_else h6' (by
        rw [hAeq, Nat.mul_div_cancel_left (q ^ b) hk, hm_eq, hr_eq]; omega)
      have h6''' := of_if_true_else h6'' (by
        rw [hAeq, Nat.mul_div_cancel_left (q ^ b) hk, hm_eq, hr_eq, hmod_zero]; simp)
      have hfinal := of_decide_eq_true h6'''
      rw [hAeq, Nat.mul_div_cancel_left (q ^ b) hk, hm_eq, hr_eq, hdiv_q] at hfinal
      exact hfinal ⟨hq3, rfl⟩

end OMA.Proof_OeisA1599_R1_H2_R2_H1

theorem OMA.solution : OMA.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R2.H1 := by
  intro p q a b hp hq hpq hpo hqo ha hb hab hdvd
  open OMA.Proof_OeisA1599_R1_H2_R2_H1 in
  have hp3 : 3 ≤ p := odd_prime_ge_three hp hpo
  have hq3 : 3 ≤ q := odd_prime_ge_three hq hqo
  change geom p a * geom q b ∣ p ^ a * q ^ b * ((a + 1) * (b + 1)) at hdvd
  obtain ⟨s, hs_le, hs_eq⟩ :=
    (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_right (geom p a) (q ^ b))
  obtain ⟨r, hr_le, hr_eq⟩ :=
    (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right (geom q b) (p ^ a))
  have hqs_dvd : q ^ s ∣ geom p a := hs_eq ▸ Nat.gcd_dvd_left (geom p a) (q ^ b)
  have hpr_dvd : p ^ r ∣ geom q b := hr_eq ▸ Nat.gcd_dvd_left (geom q b) (p ^ a)
  obtain ⟨k, hk_eq⟩ := hqs_dvd
  obtain ⟨m, hm_eq⟩ := hpr_dvd
  have hA : geom p a = k * q ^ s := by rw [hk_eq, mul_comm]
  have hB : geom q b = m * p ^ r := by rw [hm_eq, mul_comm]
  have hApos : 0 < geom p a := lt_of_le_of_lt (Nat.zero_le _) (pow_lt_geom ha)
  have hBpos : 0 < geom q b := lt_of_le_of_lt (Nat.zero_le _) (pow_lt_geom hb)
  have hkpos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this, zero_mul] at hA
    omega
  have hmpos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this, zero_mul] at hB
    omega
  set u := a - r
  set v := b - s
  have hru : r + u = a := by omega
  have hsv : s + v = b := by omega
  have hcop_km : Nat.Coprime (k * m) (p ^ u * q ^ v) := by
    have hkp : Nat.Coprime k p :=
      (coprime_geom_base (show 1 ≤ p by omega) a).coprime_dvd_left ⟨q ^ s, hA⟩
    have hmq : Nat.Coprime m q :=
      (coprime_geom_base (show 1 ≤ q by omega) b).coprime_dvd_left ⟨p ^ r, hB⟩
    have hkq : Nat.Coprime k (q ^ v) := by
      by_cases hv0 : v = 0
      · simp [hv0]
      · apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm]
        apply hq.coprime_iff_not_dvd.mpr
        intro hqk
        have hd1 : q ^ (s + 1) ∣ geom p a := by
          obtain ⟨t, ht⟩ := hqk
          refine ⟨t, ?_⟩
          rw [hA, ht, pow_succ]
          ring
        have hd2 : q ^ (s + 1) ∣ q ^ b := Nat.pow_dvd_pow q (by omega)
        have hd3 : q ^ (s + 1) ∣ q ^ s := hs_eq ▸ Nat.dvd_gcd hd1 hd2
        have hle := Nat.le_of_dvd (pow_pos hq.pos s) hd3
        have hlt : q ^ s < q ^ (s + 1) := Nat.pow_lt_pow_right hq.one_lt (Nat.lt_succ_self s)
        omega
    have hmp : Nat.Coprime m (p ^ u) := by
      by_cases hu0 : u = 0
      · simp [hu0]
      · apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm]
        apply hp.coprime_iff_not_dvd.mpr
        intro hpm
        have hd1 : p ^ (r + 1) ∣ geom q b := by
          obtain ⟨t, ht⟩ := hpm
          refine ⟨t, ?_⟩
          rw [hB, ht, pow_succ]
          ring
        have hd2 : p ^ (r + 1) ∣ p ^ a := Nat.pow_dvd_pow p (by omega)
        have hd3 : p ^ (r + 1) ∣ p ^ r := hr_eq ▸ Nat.dvd_gcd hd1 hd2
        have hle := Nat.le_of_dvd (pow_pos hp.pos r) hd3
        have hlt : p ^ r < p ^ (r + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self r)
        omega
    exact ((hkp.pow_right u).mul_right hkq).mul_left (hmp.mul_right (hmq.pow_right v))
  have hkm_dvd : k * m ∣ (a + 1) * (b + 1) := by
    have hrew : (p ^ r * q ^ s) * (k * m) ∣
        (p ^ r * q ^ s) * (p ^ u * q ^ v * ((a + 1) * (b + 1))) := by
      have h1 : geom p a * geom q b = (p ^ r * q ^ s) * (k * m) := by rw [hA, hB]; ring
      have h2 : p ^ a * q ^ b * ((a + 1) * (b + 1)) =
          (p ^ r * q ^ s) * (p ^ u * q ^ v * ((a + 1) * (b + 1))) := by
        have hpa : p ^ a = p ^ r * p ^ u := by rw [← pow_add, hru]
        have hqb : q ^ b = q ^ s * q ^ v := by rw [← pow_add, hsv]
        rw [hpa, hqb]; ring
      rwa [← h1, ← h2]
    have hcancel : k * m ∣ p ^ u * q ^ v * ((a + 1) * (b + 1)) :=
      (mul_dvd_mul_iff_left (Nat.mul_pos (pow_pos hp.pos r) (pow_pos hq.pos s)).ne').mp hrew
    exact hcop_km.dvd_of_dvd_mul_left hcancel
  have hlo : p ^ u * q ^ v < k * m := by
    have hlt : p ^ a * q ^ b < geom p a * geom q b :=
      Nat.mul_lt_mul_of_lt_of_lt (pow_lt_geom ha) (pow_lt_geom hb)
    have h1 : p ^ a * q ^ b = (p ^ r * q ^ s) * (p ^ u * q ^ v) := by
      have hpa : p ^ a = p ^ r * p ^ u := by rw [← pow_add, hru]
      have hqb : q ^ b = q ^ s * q ^ v := by rw [← pow_add, hsv]
      rw [hpa, hqb]; ring
    have h2 : geom p a * geom q b = (p ^ r * q ^ s) * (k * m) := by rw [hA, hB]; ring
    rw [h1, h2] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hhi : (p - 1) * (q - 1) * (k * m) < p ^ (u + 1) * q ^ (v + 1) := by
    have hlt : (p - 1) * geom p a * ((q - 1) * geom q b) < p ^ (a + 1) * q ^ (b + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt (mul_geom_lt_pow (by omega) a) (mul_geom_lt_pow (by omega) b)
    have h1 : (p - 1) * geom p a * ((q - 1) * geom q b) =
        (p ^ r * q ^ s) * ((p - 1) * (q - 1) * (k * m)) := by rw [hA, hB]; ring
    have h2 : p ^ (a + 1) * q ^ (b + 1) = (p ^ r * q ^ s) * (p ^ (u + 1) * q ^ (v + 1)) := by
      have hpa : p ^ (a + 1) = p ^ r * p ^ (u + 1) := by rw [← pow_add]; congr 1; omega
      have hqb : q ^ (b + 1) = q ^ s * q ^ (v + 1) := by rw [← pow_add]; congr 1; omega
      rw [hpa, hqb]; ring
    rw [h1, h2] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have h8 : 8 * (k * m) < 15 * (p ^ u * q ^ v) := by
    have hrat := distinct_odd_primes_ratio hp3 hq3 hpo hqo hpq
    have h1 : 8 * (p * q) * (k * m) < 15 * (p ^ (u + 1) * q ^ (v + 1)) := by
      calc 8 * (p * q) * (k * m) ≤ 15 * ((p - 1) * (q - 1)) * (k * m) :=
            Nat.mul_le_mul_right _ hrat
        _ = 15 * ((p - 1) * (q - 1) * (k * m)) := by ring
        _ < 15 * (p ^ (u + 1) * q ^ (v + 1)) := Nat.mul_lt_mul_of_pos_left hhi (by decide)
    have h2 : 15 * (p ^ (u + 1) * q ^ (v + 1)) = (p * q) * (15 * (p ^ u * q ^ v)) := by
      rw [pow_succ, pow_succ]; ring
    have h3 : 8 * (p * q) * (k * m) = (p * q) * (8 * (k * m)) := by ring
    rw [h2, h3] at h1
    exact Nat.lt_of_mul_lt_mul_left h1
  by_cases hu1 : 1 ≤ u
  · exact no_solution_of_u_pos hp3 hq3 hpo hqo hpq ha hb hab hu1 hru hsv hkpos hmpos
      hA hB hkm_dvd hlo hhi h8
  · have hu0 : u = 0 := by omega
    by_cases hv1 : 1 ≤ v
    · exact no_solution_of_u_pos hq3 hp3 hqo hpo hpq.symm hb ha hab.symm hv1 hsv hru hmpos hkpos
        hB hA (by simpa [mul_comm] using hkm_dvd)
        (by simpa [mul_comm] using hlo)
        (by
          have h1 : (q - 1) * (p - 1) * (m * k) = (p - 1) * (q - 1) * (k * m) := by ring
          have h2 : q ^ (v + 1) * p ^ (u + 1) = p ^ (u + 1) * q ^ (v + 1) := mul_comm _ _
          omega)
        (by
          have h1 : 8 * (m * k) = 8 * (k * m) := by ring
          have h2 : 15 * (q ^ v * p ^ u) = 15 * (p ^ u * q ^ v) := by ring
          omega)
    · have hv0 : v = 0 := by omega
      rw [hu0, hv0, pow_zero, pow_zero, mul_one] at hlo h8
      omega
