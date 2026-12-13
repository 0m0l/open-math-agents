import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H2_R1

/-!
Proof of `H1`: for `a ≥ 2`, there is no odd square `m > 1` with exactly two
distinct prime factors satisfying `1 + (2^(a+1) - 1) * σ 1 m = 2 * (2^a * m)`.

Write `t = 2^(a+1) ≥ 8` and `m = p^(2r) * q^(2s)` with odd primes `p < q` and
`r, s ≥ 1`. We show in succession:
1. `p ≥ t + 1` and `(p - t) * (q - t) < t * (t - 1)`, whence `p < 2t` and `q < t^2`.
2. `r = 1` (if `r ≥ 2`, then `(t - 1) p A + (t - 1) q B < A B`, contradicting the
   cross-multiplied identity).
3. `s = 1` (subtracting `M = t p^2 - K q` from `M B = t p^2 - K - (q - 1)` gives
   `M * (q^(2s) - 1) / (q - 1) = (p - t) * (p + 1) < p^3`, forcing `s = 1`).
4. Writing `c = p - t`, `g = gcd c M`, `c = g c₁`, `M = g M₁`, `p + 1 = M₁ u`,
   `q + 1 = c₁ u`, the equation `M (q^2 + q + 1) + q = t p^2` forces `u ∣ g (M₁ + c₁)`.
   Setting `g (M₁ + c₁) = d u` yields `1 ≤ d < M₁`, `c₁ + d = λ M₁` with `λ ≥ 2`,
   `V = M₁^2 - c₁ d ≥ 1`, and a quadratic in `u` whose exact divisibility by
   `S = (M₁ + c₁) / gcd (λ + 1) d` gives a contradiction for both `λ = 2` and `λ ≥ 3`.
-/

namespace AlmostPerfectR1H1R1H2R1H1Proof

open scoped ArithmeticFunction.sigma
open OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H2_R1

private lemma two_prime_square_decomp {m : ℕ} (hm_odd : Odd m) (hm1 : 1 < m)
    (hsq : IsSquare m) (hcard : m.primeFactors.card = 2) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p < q ∧ 1 ≤ r ∧ 1 ≤ s ∧
      m = p ^ (2 * r) * q ^ (2 * s) := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨b, hb⟩ := hsq
  have hmb : m = b ^ 2 := by rw [hb, sq]
  obtain ⟨p₀, q₀, hpq₀, hpf₀⟩ := Finset.card_eq_two.mp hcard
  have hordered : ∃ p q : ℕ, p < q ∧ m.primeFactors = {p, q} := by
    rcases lt_or_gt_of_ne hpq₀ with hlt | hgt
    · exact ⟨p₀, q₀, hlt, hpf₀⟩
    · refine ⟨q₀, p₀, hgt, ?_⟩
      rw [hpf₀, Finset.pair_comm]
  obtain ⟨p, q, hpq_lt, hpf⟩ := hordered
  have hpq_ne : p ≠ q := ne_of_lt hpq_lt
  have hp_mem : p ∈ m.primeFactors := by rw [hpf]; simp
  have hq_mem : q ∈ m.primeFactors := by rw [hpf]; simp
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
  have hq_dvd : q ∣ m := Nat.dvd_of_mem_primeFactors hq_mem
  have hp_odd : Odd p := Odd.of_dvd_nat hm_odd hp_dvd
  have hq_odd : Odd q := Odd.of_dvd_nat hm_odd hq_dvd
  have hm_prod : m = p ^ (m.factorization p) * q ^ (m.factorization q) := by
    have h1 := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hpq_ne] at h1
    exact h1.symm
  have hfp : m.factorization p = 2 * b.factorization p := by
    rw [hmb, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hfq : m.factorization q = 2 * b.factorization q := by
    rw [hmb, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hfp_pos : 0 < m.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp_mem))
  have hfq_pos : 0 < m.factorization q :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hq_mem))
  refine ⟨p, q, b.factorization p, b.factorization q, hp, hq, hp_odd, hq_odd, hpq_lt, ?_, ?_, ?_⟩
  · omega
  · omega
  · rw [hm_prod, hfp, hfq]

private lemma sigma_prime_pow_ge {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    p ^ (2 * r - 2) * (p ^ 2 + p + 1) ≤ σ 1 (p ^ (2 * r)) := by
  have hp1 : 1 < p := hp.one_lt
  have hZ : ((p : ℤ) - 1) * (σ 1 (p ^ (2 * r)) : ℤ) = (p : ℤ) ^ (2 * r + 1) - 1 :=
    sigma_prime_pow_int hp
  have hexp : 2 * r + 1 = (2 * r - 2) + 3 := by omega
  have hge1 : (1 : ℤ) ≤ (p : ℤ) ^ (2 * r - 2) := by
    exact_mod_cast Nat.one_le_pow (2 * r - 2) p hp.pos
  have hZ_le : ((p : ℤ) - 1) * ((p : ℤ) ^ (2 * r - 2) * ((p : ℤ) ^ 2 + p + 1)) ≤
      ((p : ℤ) - 1) * (σ 1 (p ^ (2 * r)) : ℤ) := by
    rw [hZ, hexp, pow_add]
    have hmul : ((p : ℤ) - 1) * ((p : ℤ) ^ (2 * r - 2) * ((p : ℤ) ^ 2 + p + 1)) =
        (p : ℤ) ^ (2 * r - 2) * (p : ℤ) ^ 3 - (p : ℤ) ^ (2 * r - 2) := by ring
    linarith only [hmul, hge1]
  have hp_sub_pos : (0 : ℤ) < (p : ℤ) - 1 := by omega
  have hZ_cancel : (p : ℤ) ^ (2 * r - 2) * ((p : ℤ) ^ 2 + p + 1) ≤ (σ 1 (p ^ (2 * r)) : ℤ) :=
    le_of_mul_le_mul_left hZ_le hp_sub_pos
  exact_mod_cast hZ_cancel

private lemma sigma_prime_pow_gt {q s : ℕ} (hq : q.Prime) (hs : 1 ≤ s) :
    q ^ (2 * s) < σ 1 (q ^ (2 * s)) := by
  have hq1 : 1 < q := hq.one_lt
  have hZ : ((q : ℤ) - 1) * (σ 1 (q ^ (2 * s)) : ℤ) = (q : ℤ) ^ (2 * s + 1) - 1 :=
    sigma_prime_pow_int hq
  have hB_gt1 : (1 : ℤ) < (q : ℤ) ^ (2 * s) := by
    have : 1 < q ^ (2 * s) := one_lt_pow' hq.one_lt (by omega)
    exact_mod_cast this
  have hlt : ((q : ℤ) - 1) * (q : ℤ) ^ (2 * s) < ((q : ℤ) - 1) * (σ 1 (q ^ (2 * s)) : ℤ) := by
    rw [hZ, pow_succ]
    linarith only [hB_gt1]
  have hq_sub_pos : (0 : ℤ) < (q : ℤ) - 1 := by omega
  have hZ_cancel : (q : ℤ) ^ (2 * s) < (σ 1 (q ^ (2 * s)) : ℤ) :=
    lt_of_mul_lt_mul_left hlt (le_of_lt hq_sub_pos)
  exact_mod_cast hZ_cancel

private lemma quad_impossible {M₁ c₁ d lam g u : ℕ}
    (hM₁_ge3 : 3 ≤ M₁) (hc₁_ge5 : 5 ≤ c₁) (hM₁_odd : Odd M₁) (hc₁_odd : Odd c₁)
    (hcop_cM : Nat.Coprime c₁ M₁) (hd_pos : 1 ≤ d) (hd_lt_M₁ : d < M₁)
    (hu_ge2 : 2 ≤ u) (hlam_ge2 : 2 ≤ lam) (hlam_eq : c₁ + d = M₁ * lam)
    (hd_eq : g * (M₁ + c₁) = u * d)
    (hquad : ((M₁ : ℤ) + c₁) * ((M₁ : ℤ) ^ 2 - (c₁ : ℤ) * d) * (u : ℤ) ^ 2
      - 3 * (((M₁ : ℤ) ^ 2 - (c₁ : ℤ) * d) + (M₁ : ℤ) * c₁) * (u : ℤ)
      + (3 - (lam : ℤ)) * ((M₁ : ℤ) + c₁) = 0) : False := by
  have hM₁Z_ge3 : (3 : ℤ) ≤ M₁ := by exact_mod_cast hM₁_ge3
  have hc₁Z_ge5 : (5 : ℤ) ≤ c₁ := by exact_mod_cast hc₁_ge5
  have huZ_ge2 : (2 : ℤ) ≤ u := by exact_mod_cast hu_ge2
  have hlamZ_ge2 : (2 : ℤ) ≤ lam := by exact_mod_cast hlam_ge2
  have hcd_lt : c₁ * d < M₁ ^ 2 := by
    by_contra hlt
    have hle : M₁ ^ 2 ≤ c₁ * d := Nat.le_of_not_lt hlt
    set W : ℤ := (c₁ : ℤ) * d - (M₁ : ℤ) ^ 2
    have hW_nonneg : 0 ≤ W := by
      have : (M₁ : ℤ) ^ 2 ≤ (c₁ : ℤ) * d := by exact_mod_cast hle
      linarith only [this]
    have hquadW :
        W * ((M₁ : ℤ) + c₁) * (u : ℤ) ^ 2 - 3 * W * (u : ℤ) + 3 * (M₁ : ℤ) * c₁ * (u : ℤ)
          = (3 - (lam : ℤ)) * ((M₁ : ℤ) + c₁) := by
      have hW_def : (M₁ : ℤ) ^ 2 - (c₁ : ℤ) * d = -W := by simp [W]
      rw [hW_def] at hquad
      linarith only [hquad]
    have hterm1 : 0 ≤ W * ((M₁ : ℤ) + c₁) * (u : ℤ) ^ 2 - 3 * W * (u : ℤ) := by
      have h1 : (0 : ℤ) ≤ W * (u : ℤ) := mul_nonneg hW_nonneg (by linarith only [huZ_ge2])
      have h2 : (0 : ℤ) ≤ ((M₁ : ℤ) + c₁) * (u : ℤ) - 3 := by
        nlinarith only [hM₁Z_ge3, hc₁Z_ge5, huZ_ge2]
      have hmul := mul_nonneg h1 h2
      have hexp : W * (u : ℤ) * (((M₁ : ℤ) + c₁) * (u : ℤ) - 3) =
          W * ((M₁ : ℤ) + c₁) * (u : ℤ) ^ 2 - 3 * W * (u : ℤ) := by ring
      linarith only [hmul, hexp]
    have hterm2 : (3 - (lam : ℤ)) * ((M₁ : ℤ) + c₁) < 3 * (M₁ : ℤ) * c₁ * (u : ℤ) := by
      have h1 : (3 - (lam : ℤ)) * ((M₁ : ℤ) + c₁) ≤ (M₁ : ℤ) + c₁ := by
        nlinarith only [hlamZ_ge2, hM₁Z_ge3, hc₁Z_ge5]
      have hMc : (M₁ : ℤ) + c₁ < 3 * (M₁ : ℤ) * c₁ := by nlinarith only [hM₁Z_ge3, hc₁Z_ge5]
      have h2 : (M₁ : ℤ) + c₁ < 3 * (M₁ : ℤ) * c₁ * (u : ℤ) := by
        have hpos : (0 : ℤ) < 3 * (M₁ : ℤ) * c₁ := by nlinarith only [hM₁Z_ge3, hc₁Z_ge5]
        nlinarith only [hMc, hpos, huZ_ge2]
      linarith only [h1, h2]
    linarith only [hquadW, hterm1, hterm2]
  set V := M₁ ^ 2 - c₁ * d
  have hV_pos : 1 ≤ V := by omega
  have hVZ : (V : ℤ) = (M₁ : ℤ) ^ 2 - (c₁ : ℤ) * d :=
    Nat.cast_sub (le_of_lt hcd_lt)
  have hquadV :
      ((M₁ : ℤ) + c₁) * (V : ℤ) * (u : ℤ) ^ 2
        - 3 * ((V : ℤ) + (M₁ : ℤ) * c₁) * (u : ℤ)
        + (3 - (lam : ℤ)) * ((M₁ : ℤ) + c₁) = 0 := by
    rwa [← hVZ] at hquad
  have hcop_Md : Nat.Coprime M₁ d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set e := Nat.gcd M₁ d
    have heM : e ∣ M₁ := Nat.gcd_dvd_left M₁ d
    have hed : e ∣ d := Nat.gcd_dvd_right M₁ d
    have hec : e ∣ c₁ := by
      have hsum : e ∣ c₁ + d := by
        rw [hlam_eq]
        exact dvd_mul_of_dvd_left heM lam
      exact (Nat.dvd_add_left hed).mp hsum
    have hedvd : e ∣ Nat.gcd c₁ M₁ := Nat.dvd_gcd hec heM
    rw [hcop_cM.gcd_eq_one] at hedvd
    exact Nat.dvd_one.mp hedvd
  set h := Nat.gcd (lam + 1) d
  have hh_pos : 1 ≤ h := Nat.gcd_pos_of_pos_left d (by omega)
  have hh_dvd_lam : h ∣ lam + 1 := Nat.gcd_dvd_left (lam + 1) d
  have hh_dvd_d : h ∣ d := Nat.gcd_dvd_right (lam + 1) d
  set a₀ := (lam + 1) / h
  set b₀ := d / h
  have ha₀_eq : h * a₀ = lam + 1 := Nat.mul_div_cancel' hh_dvd_lam
  have hb₀_eq : h * b₀ = d := Nat.mul_div_cancel' hh_dvd_d
  have ha₀_pos : 1 ≤ a₀ := by
    by_contra h0
    have : a₀ = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
    rw [this, mul_zero] at ha₀_eq
    omega
  have hb₀_pos : 1 ≤ b₀ := by
    by_contra h0
    have : b₀ = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
    rw [this, mul_zero] at hb₀_eq
    omega
  have hcop_ab : Nat.Coprime a₀ b₀ := Nat.coprime_div_gcd_div_gcd (by omega)
  have hcop_Mb : Nat.Coprime M₁ b₀ := hcop_Md.coprime_dvd_right ⟨h, by rw [← hb₀_eq]; ring⟩
  have hcop_aMb : Nat.Coprime (a₀ * M₁) b₀ := hcop_ab.mul_left hcop_Mb
  have hb₀_lt_aM : b₀ < a₀ * M₁ := by
    have h1 : h * b₀ < h * (a₀ * M₁) := by
      calc h * b₀ = d := hb₀_eq
        _ < M₁ := hd_lt_M₁
        _ ≤ (lam + 1) * M₁ := Nat.le_mul_of_pos_left M₁ (by omega)
        _ = h * (a₀ * M₁) := by rw [← ha₀_eq]; ring
    exact Nat.lt_of_mul_lt_mul_left h1
  set S := a₀ * M₁ - b₀
  have hS_pos : 1 ≤ S := by omega
  have hS_add : S + b₀ = a₀ * M₁ := Nat.sub_add_cancel (le_of_lt hb₀_lt_aM)
  have hhS_eq : h * S = M₁ + c₁ := by
    have h1 : h * S + h * b₀ = (lam + 1) * M₁ := by
      calc h * S + h * b₀ = h * (S + b₀) := by ring
        _ = h * (a₀ * M₁) := by rw [hS_add]
        _ = (h * a₀) * M₁ := by ring
        _ = (lam + 1) * M₁ := by rw [ha₀_eq]
    have h2 : M₁ + c₁ + d = (lam + 1) * M₁ := by
      calc M₁ + c₁ + d = M₁ + (c₁ + d) := by ring
        _ = M₁ + M₁ * lam := by rw [hlam_eq]
        _ = (lam + 1) * M₁ := by ring
    omega
  have hcop_Sb : Nat.Coprime S b₀ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set e := Nat.gcd S b₀
    have heS : e ∣ S := Nat.gcd_dvd_left S b₀
    have heb : e ∣ b₀ := Nat.gcd_dvd_right S b₀
    have heaM : e ∣ a₀ * M₁ := by
      rw [← hS_add]
      exact dvd_add heS heb
    have hedvd : e ∣ Nat.gcd (a₀ * M₁) b₀ := Nat.dvd_gcd heaM heb
    rw [hcop_aMb.gcd_eq_one] at hedvd
    exact Nat.dvd_one.mp hedvd
  have hS_dvd_u : S ∣ u := by
    have h1 : h * (u * b₀) = h * (g * S) := by
      calc h * (u * b₀) = u * (h * b₀) := by ring
        _ = u * d := by rw [hb₀_eq]
        _ = g * (M₁ + c₁) := hd_eq.symm
        _ = g * (h * S) := by rw [hhS_eq]
        _ = h * (g * S) := by ring
    have h2 : u * b₀ = g * S := Nat.eq_of_mul_eq_mul_left (by omega) h1
    have h3 : S ∣ u * b₀ := ⟨g, by rw [h2, mul_comm]⟩
    exact hcop_Sb.dvd_of_dvd_mul_right h3
  obtain ⟨k, hk_eq⟩ := hS_dvd_u
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have : k = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
    rw [this, mul_zero] at hk_eq
    omega
  have hhSZ : (M₁ : ℤ) + c₁ = (h : ℤ) * S := by exact_mod_cast hhS_eq.symm
  have hkZ : (u : ℤ) = (S : ℤ) * k := by exact_mod_cast hk_eq
  have hdag :
      (h : ℤ) * V * (k : ℤ) ^ 2 * (S : ℤ) ^ 2
        - 3 * (k : ℤ) * ((V : ℤ) + (M₁ : ℤ) * c₁)
        + (3 - (lam : ℤ)) * (h : ℤ) = 0 := by
    have h1 : (S : ℤ) * ((h : ℤ) * V * (k : ℤ) ^ 2 * (S : ℤ) ^ 2
        - 3 * (k : ℤ) * ((V : ℤ) + (M₁ : ℤ) * c₁)
        + (3 - (lam : ℤ)) * (h : ℤ)) = 0 := by
      rw [hhSZ, hkZ] at hquadV
      linear_combination hquadV
    rcases Int.mul_eq_zero.mp h1 with hS0 | hrest
    · omega
    · exact hrest
  have hk1Z : (1 : ℤ) ≤ k := by exact_mod_cast hk_pos
  have hV1Z : (1 : ℤ) ≤ V := by exact_mod_cast hV_pos
  have hh1Z : (1 : ℤ) ≤ h := by exact_mod_cast hh_pos
  have hS1Z : (1 : ℤ) ≤ S := by exact_mod_cast hS_pos
  rcases eq_or_lt_of_le hlam_ge2 with hlam2 | hlam3
  · -- Case lam = 2
    have hlamZ : (c₁ : ℤ) + d = 2 * (M₁ : ℤ) := by
      have : c₁ + d = M₁ * 2 := by rwa [← hlam2] at hlam_eq
      have : (c₁ : ℤ) + d = (M₁ : ℤ) * 2 := by exact_mod_cast this
      linarith only [this]
    have hd_odd : Odd d := by
      rcases hc₁_odd with ⟨kc, hkc⟩
      rcases hM₁_odd with ⟨km, hkm⟩
      have hcd2 : c₁ + d = 2 * M₁ := by rw [hlam_eq, ← hlam2]; ring
      refine ⟨2 * km - kc, ?_⟩
      omega
    have hMd_ge2 : (2 : ℤ) ≤ (M₁ : ℤ) - d := by
      rcases hM₁_odd with ⟨km, hkm⟩
      rcases hd_odd with ⟨kd, hkd⟩
      omega
    have hV_eq_sq : (V : ℤ) = ((M₁ : ℤ) - d) ^ 2 := by
      have hc1_eq : (c₁ : ℤ) = 2 * (M₁ : ℤ) - d := by linarith only [hlamZ]
      rw [hVZ, hc1_eq]; ring
    have hV4Z : (4 : ℤ) ≤ V := by
      rw [hV_eq_sq]; nlinarith only [hMd_ge2]
    have hh_le3 : h ≤ 3 := by
      have : h ∣ 3 := by rwa [← hlam2] at hh_dvd_lam
      exact Nat.le_of_dvd (by decide) this
    have hh3Z : (h : ℤ) ≤ 3 := by exact_mod_cast hh_le3
    have hlt_dag : (h : ℤ) * V * (k : ℤ) * (S : ℤ) ^ 2 < 3 * ((V : ℤ) + (M₁ : ℤ) * c₁) := by
      have hlam2Z : (3 - (lam : ℤ)) * (h : ℤ) = (h : ℤ) := by
        have : (lam : ℤ) = 2 := by exact_mod_cast hlam2.symm
        rw [this]; ring
      rw [hlam2Z] at hdag
      have hmul : (k : ℤ) * ((h : ℤ) * V * (k : ℤ) * (S : ℤ) ^ 2 - 3 * ((V : ℤ) + (M₁ : ℤ) * c₁)) = -(h : ℤ) := by
        linarith only [hdag]
      nlinarith only [hmul, hk1Z, hh1Z]
    have h3S_ge : (M₁ : ℤ) + c₁ ≤ 3 * (S : ℤ) := by
      rw [hhSZ]; nlinarith only [hh3Z, hS1Z]
    have hV_sq_lt : (V : ℤ) * ((M₁ : ℤ) + c₁) ^ 2 < 9 * ((V : ℤ) + (M₁ : ℤ) * c₁) := by
      have h2 : (V : ℤ) * ((M₁ : ℤ) + c₁) * (S : ℤ) ≤ (h : ℤ) * V * (k : ℤ) * (S : ℤ) ^ 2 := by
        rw [hhSZ]
        have hnn : (0 : ℤ) ≤ (h : ℤ) * V * (S : ℤ) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hk1Z hnn
        linarith only [hmul]
      have h1 : (V : ℤ) * ((M₁ : ℤ) + c₁) * (3 * (S : ℤ)) < 9 * ((V : ℤ) + (M₁ : ℤ) * c₁) := by
        linarith only [h2, hlt_dag]
      have hnn : (0 : ℤ) ≤ (V : ℤ) * ((M₁ : ℤ) + c₁) := by positivity
      have h3 : (V : ℤ) * ((M₁ : ℤ) + c₁) * ((M₁ : ℤ) + c₁) ≤
          (V : ℤ) * ((M₁ : ℤ) + c₁) * (3 * (S : ℤ)) :=
        mul_le_mul_of_nonneg_left h3S_ge hnn
      linarith only [h1, h3]
    have hsq_nn : (0 : ℤ) ≤ ((M₁ : ℤ) - c₁) ^ 2 := sq_nonneg _
    have hMc_sq : (9 : ℤ) < ((M₁ : ℤ) + c₁) ^ 2 := by nlinarith only [hM₁Z_ge3, hc₁Z_ge5]
    have h4step : 4 * (((M₁ : ℤ) + c₁) ^ 2 - 9) ≤ (V : ℤ) * (((M₁ : ℤ) + c₁) ^ 2 - 9) :=
      mul_le_mul_of_nonneg_right hV4Z (by linarith only [hMc_sq])
    nlinarith only [hV_sq_lt, h4step, hsq_nn, hM₁Z_ge3, hc₁Z_ge5]
  · -- Case lam >= 3
    have hlam_ge3 : 3 ≤ lam := hlam3
    have hlam3Z : (3 : ℤ) ≤ lam := by exact_mod_cast hlam_ge3
    have h2M_lt_c : 2 * M₁ < c₁ := by
      have : 3 * M₁ ≤ M₁ * lam := by
        have := Nat.mul_le_mul_left M₁ hlam_ge3
        linarith only [this]
      omega
    have h2McZ : 2 * (M₁ : ℤ) < c₁ := by exact_mod_cast h2M_lt_c
    set P := k * a₀ * V
    have hP_ge3 : 3 ≤ P := by
      by_contra hlt3
      have hP2Z : (P : ℤ) ≤ 2 := by
        have : P ≤ 2 := by omega
        exact_mod_cast this
      have hrhs_ge0 : (0 : ℤ) ≤ ((lam : ℤ) - 3) * (h : ℤ) :=
        mul_nonneg (by linarith only [hlam3Z]) (by linarith only [hh1Z])
      have hlhs_ge : 3 * ((V : ℤ) + (M₁ : ℤ) * c₁) ≤ (h : ℤ) * V * (k : ℤ) * (S : ℤ) ^ 2 := by
        have hk_eq0 : (k : ℤ) * ((h : ℤ) * V * (k : ℤ) * (S : ℤ) ^ 2 - 3 * ((V : ℤ) + (M₁ : ℤ) * c₁))
            = ((lam : ℤ) - 3) * (h : ℤ) := by linarith only [hdag]
        nlinarith only [hk_eq0, hrhs_ge0, hk1Z]
      have hS_lt : (S : ℤ) < (a₀ : ℤ) * M₁ := by
        have : S < a₀ * M₁ := by omega
        exact_mod_cast this
      have hbound : (h : ℤ) * V * (k : ℤ) * (S : ℤ) ^ 2 < ((M₁ : ℤ) + c₁) * (P : ℤ) * M₁ := by
        have h1 : (h : ℤ) * V * (k : ℤ) * (S : ℤ) ^ 2 = ((M₁ : ℤ) + c₁) * ((k : ℤ) * V) * (S : ℤ) := by
          rw [hhSZ]; ring
        have h2 : ((M₁ : ℤ) + c₁) * ((k : ℤ) * V) * ((a₀ : ℤ) * M₁) = ((M₁ : ℤ) + c₁) * (P : ℤ) * M₁ := by
          have : (P : ℤ) = (k : ℤ) * a₀ * V := by exact_mod_cast rfl
          rw [this]; ring
        have hpos : (0 : ℤ) < ((M₁ : ℤ) + c₁) * ((k : ℤ) * V) := by positivity
        rw [h1, ← h2]
        exact mul_lt_mul_of_pos_left hS_lt hpos
      have hPstep : ((M₁ : ℤ) + c₁) * (P : ℤ) * M₁ ≤ 2 * ((M₁ : ℤ) + c₁) * M₁ := by
        have hnn : (0 : ℤ) ≤ ((M₁ : ℤ) + c₁) * (M₁ : ℤ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hP2Z hnn
        linarith only [hmul]
      nlinarith only [hlhs_ge, hbound, hPstep, h2McZ, hV1Z, hM₁Z_ge3]
    have hSZ : (S : ℤ) = (a₀ : ℤ) * M₁ - b₀ :=
      Nat.cast_sub (le_of_lt hb₀_lt_aM)
    have hPZ : (P : ℤ) = (k : ℤ) * a₀ * V := by exact_mod_cast rfl
    have ha₀hZ : (a₀ : ℤ) * h = (lam : ℤ) + 1 := by
      have : a₀ * h = lam + 1 := by rw [mul_comm, ha₀_eq]
      exact_mod_cast this
    have hb₀hZ : (b₀ : ℤ) * h = d := by
      have : b₀ * h = d := by rw [mul_comm, hb₀_eq]
      exact_mod_cast this
    have hMsqZ : (M₁ : ℤ) ^ 2 = (V : ℤ) + (c₁ : ℤ) * b₀ * h := by
      rw [hVZ, ← hb₀hZ]; ring
    have hid :
        (h : ℤ) * V * (k : ℤ) * (S : ℤ) ^ 2 - 3 * ((V : ℤ) + (M₁ : ℤ) * c₁)
          = ((P : ℤ) - 3) * ((M₁ : ℤ) * c₁ + V)
            + (k : ℤ) * V * b₀ * ((lam : ℤ) * c₁ - M₁) := by
      have h1 : (h : ℤ) * V * (k : ℤ) * (S : ℤ) ^ 2 = ((M₁ : ℤ) + c₁) * (k : ℤ) * V * ((a₀ : ℤ) * M₁ - b₀) := by
        rw [hhSZ, hSZ]; ring
      rw [h1, hPZ]
      linear_combination (k : ℤ) * a₀ * V * hMsqZ + (k : ℤ) * V * b₀ * c₁ * ha₀hZ
    have hfin :
        (k : ℤ) * (((P : ℤ) - 3) * ((M₁ : ℤ) * c₁ + V)
            + (k : ℤ) * V * b₀ * ((lam : ℤ) * c₁ - M₁))
          = ((lam : ℤ) - 3) * (h : ℤ) := by
      linear_combination hdag - (k : ℤ) * hid
    have hP3Z : (3 : ℤ) ≤ P := by exact_mod_cast hP_ge3
    have hb1Z : (1 : ℤ) ≤ b₀ := by exact_mod_cast hb₀_pos
    have hh_lt_M : (h : ℤ) < M₁ := by
      have h1 : h ≤ d := Nat.le_of_dvd (by omega) hh_dvd_d
      have h2 : h < M₁ := lt_of_le_of_lt h1 hd_lt_M₁
      exact_mod_cast h2
    have hterm_a : (0 : ℤ) ≤ ((P : ℤ) - 3) * ((M₁ : ℤ) * c₁ + V) :=
      mul_nonneg (by linarith only [hP3Z]) (by positivity)
    have hlamc_ge : (0 : ℤ) ≤ (lam : ℤ) * c₁ - M₁ := by
      nlinarith only [hlam3Z, h2McZ, hM₁Z_ge3]
    have hkVb_ge1 : (1 : ℤ) ≤ (k : ℤ) * V * b₀ := by
      have h1 : (1 : ℤ) ≤ (k : ℤ) * V := by nlinarith only [hk1Z, hV1Z]
      nlinarith only [h1, hb1Z]
    have hterm_b : (lam : ℤ) * c₁ - M₁ ≤ (k : ℤ) * V * b₀ * ((lam : ℤ) * c₁ - M₁) := by
      have := mul_le_mul_of_nonneg_right hkVb_ge1 hlamc_ge
      linarith only [this]
    have hsum_ge : (lam : ℤ) * c₁ - M₁ ≤
        ((P : ℤ) - 3) * ((M₁ : ℤ) * c₁ + V) + (k : ℤ) * V * b₀ * ((lam : ℤ) * c₁ - M₁) := by
      linarith only [hterm_a, hterm_b]
    have hkmul_ge : (lam : ℤ) * c₁ - M₁ ≤
        (k : ℤ) * (((P : ℤ) - 3) * ((M₁ : ℤ) * c₁ + V) + (k : ℤ) * V * b₀ * ((lam : ℤ) * c₁ - M₁)) := by
      have h1 := mul_le_mul_of_nonneg_right hk1Z (le_trans hlamc_ge hsum_ge)
      linarith only [h1, hsum_ge]
    have hgt : ((lam : ℤ) - 3) * (h : ℤ) < (lam : ℤ) * c₁ - M₁ := by
      nlinarith only [hlam3Z, h2McZ, hh_lt_M, hh1Z, hM₁Z_ge3]
    linarith only [hfin, hkmul_ge, hgt]

private lemma p_sq_q_sq_impossible {t p q c M : ℕ}
    (ht_even : Even t) (hp_odd : Odd p) (hq_odd : Odd q)
    (hc_eq : p = t + c) (hc_pos : 1 ≤ c) (hc_lt_t : c < t)
    (hM_pos : 1 ≤ M) (hM_lt_c : M < c)
    (heq1 : M * (q + 1) = c * (p + 1))
    (heq2 : M * (q ^ 2 + q + 1) + q = t * p ^ 2) : False := by
  have hc_odd : Odd c := by
    rcases ht_even with ⟨k, hk⟩
    rcases hp_odd with ⟨l, hl⟩
    refine ⟨l - k, ?_⟩
    omega
  have hM_odd : Odd M := by
    rcases ht_even with ⟨kt, hkt⟩
    rcases hq_odd with ⟨kq, hkq⟩
    have hrhs_odd : Odd (M * (q ^ 2 + q + 1)) := by
      have h1 : M * (q ^ 2 + q + 1) + q = 2 * (kt * p ^ 2) := by
        rw [heq2, hkt]; ring
      refine ⟨kt * p ^ 2 - kq - 1, ?_⟩
      omega
    exact (Nat.odd_mul.mp hrhs_odd).1
  set g := Nat.gcd c M
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left M (by omega)
  have hg_dvd_c : g ∣ c := Nat.gcd_dvd_left c M
  have hg_dvd_M : g ∣ M := Nat.gcd_dvd_right c M
  set c₁ := c / g
  set M₁ := M / g
  have hc_fac : c = g * c₁ := (Nat.mul_div_cancel' hg_dvd_c).symm
  have hM_fac : M = g * M₁ := (Nat.mul_div_cancel' hg_dvd_M).symm
  have hcop_cM : Nat.Coprime c₁ M₁ := Nat.coprime_div_gcd_div_gcd (by omega)
  have hM₁_pos : 1 ≤ M₁ := by
    by_contra h
    have : M₁ = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h)
    rw [this, mul_zero] at hM_fac
    omega
  have hM₁_lt_c₁ : M₁ < c₁ := by
    have : g * M₁ < g * c₁ := by rw [← hM_fac, ← hc_fac]; exact hM_lt_c
    exact Nat.lt_of_mul_lt_mul_left this
  have hc₁_odd : Odd c₁ := (Nat.odd_mul.mp (hc_fac ▸ hc_odd)).2
  have hM₁_odd : Odd M₁ := (Nat.odd_mul.mp (hM_fac ▸ hM_odd)).2
  have heq1_red : M₁ * (q + 1) = c₁ * (p + 1) := by
    have h1 : g * (M₁ * (q + 1)) = g * (c₁ * (p + 1)) := by
      calc g * (M₁ * (q + 1)) = (g * M₁) * (q + 1) := by ring
        _ = M * (q + 1) := by rw [← hM_fac]
        _ = c * (p + 1) := heq1
        _ = (g * c₁) * (p + 1) := by rw [hc_fac]
        _ = g * (c₁ * (p + 1)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1
  have hM₁_dvd : M₁ ∣ p + 1 := by
    have h1 : M₁ ∣ c₁ * (p + 1) := ⟨q + 1, heq1_red.symm⟩
    exact hcop_cM.symm.dvd_of_dvd_mul_left h1
  obtain ⟨u, hu_eq⟩ := hM₁_dvd
  have hu_pos : 1 ≤ u := by
    by_contra h
    have : u = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h)
    rw [this, mul_zero] at hu_eq
    omega
  have hq_u : q + 1 = c₁ * u := by
    have h1 : M₁ * (q + 1) = M₁ * (c₁ * u) := by
      rw [heq1_red, hu_eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1
  have hu_even : Even u := by
    have hp1_even : Even (p + 1) := hp_odd.add_one
    rw [hu_eq] at hp1_even
    rcases Nat.even_mul.mp hp1_even with hM1e | hue
    · exfalso
      exact (Nat.not_even_iff_odd.mpr hM₁_odd) hM1e
    · exact hue
  have hu_ge2 : 2 ≤ u := by
    rcases hu_even with ⟨ku, hku⟩
    omega
  have hpZ : (p : ℤ) = (M₁ : ℤ) * u - 1 := by
    have : (p : ℤ) + 1 = (M₁ : ℤ) * u := by exact_mod_cast hu_eq
    linarith only [this]
  have hqZ : (q : ℤ) = (c₁ : ℤ) * u - 1 := by
    have : (q : ℤ) + 1 = (c₁ : ℤ) * u := by exact_mod_cast hq_u
    linarith only [this]
  have htZ : (t : ℤ) = (M₁ : ℤ) * u - 1 - (g : ℤ) * c₁ := by
    have h1 : (p : ℤ) = (t : ℤ) + (c : ℤ) := by exact_mod_cast hc_eq
    have h2 : (c : ℤ) = (g : ℤ) * c₁ := by exact_mod_cast hc_fac
    linarith only [h1, h2, hpZ]
  have hMZ : (M : ℤ) = (g : ℤ) * M₁ := by exact_mod_cast hM_fac
  have heq2Z : (M : ℤ) * ((q : ℤ) ^ 2 + q + 1) + q = (t : ℤ) * (p : ℤ) ^ 2 := by
    exact_mod_cast heq2
  have hpolyZ :
      (M₁ : ℤ) ^ 3 * (u : ℤ) ^ 3
        - (3 * (M₁ : ℤ) ^ 2 + (g : ℤ) * M₁ * c₁ * ((M₁ : ℤ) + c₁)) * (u : ℤ) ^ 2
        + (3 * (M₁ : ℤ) - c₁ + 3 * (g : ℤ) * M₁ * c₁) * (u : ℤ)
        - (g : ℤ) * ((M₁ : ℤ) + c₁) = 0 := by
    have hsub : (t : ℤ) * (p : ℤ) ^ 2 - ((M : ℤ) * ((q : ℤ) ^ 2 + q + 1) + q) = 0 := by
      linarith only [heq2Z]
    rw [htZ, hpZ, hMZ, hqZ] at hsub
    linarith only [hsub]
  have hu_dvd_gMc : u ∣ g * (M₁ + c₁) := by
    have hu_dvdZ : (u : ℤ) ∣ (g : ℤ) * ((M₁ : ℤ) + c₁) := by
      refine ⟨(M₁ : ℤ) ^ 3 * (u : ℤ) ^ 2
        - (3 * (M₁ : ℤ) ^ 2 + (g : ℤ) * M₁ * c₁ * ((M₁ : ℤ) + c₁)) * (u : ℤ)
        + (3 * (M₁ : ℤ) - c₁ + 3 * (g : ℤ) * M₁ * c₁), ?_⟩
      linarith only [hpolyZ]
    exact_mod_cast hu_dvdZ
  obtain ⟨d, hd_eq⟩ := hu_dvd_gMc
  have hd_pos : 1 ≤ d := by
    by_contra h
    have : d = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h)
    rw [this, mul_zero] at hd_eq
    have : 0 < g * (M₁ + c₁) := Nat.mul_pos (by omega) (by omega)
    omega
  have hd_lt_M₁ : d < M₁ := by
    have h1 : u * d < u * M₁ := by
      have h2 : g * (M₁ + c₁) = M + c := by rw [hM_fac, hc_fac]; ring
      have h3 : M + c < p + 1 := by omega
      have h4 : u * d = M + c := by rw [← hd_eq, h2]
      have h5 : u * M₁ = p + 1 := by rw [mul_comm, ← hu_eq]
      omega
    exact Nat.lt_of_mul_lt_mul_left h1
  have hM₁_ge3 : 3 ≤ M₁ := by
    rcases hM₁_odd with ⟨km, hkm⟩
    omega
  have hc₁_ge5 : 5 ≤ c₁ := by
    rcases hc₁_odd with ⟨kc, hkc⟩
    omega
  have hdZ : (g : ℤ) * ((M₁ : ℤ) + c₁) = (u : ℤ) * d := by exact_mod_cast hd_eq
  have hpoly2 :
      (M₁ : ℤ) * ((M₁ : ℤ) ^ 2 - (c₁ : ℤ) * d) * (u : ℤ) ^ 2
        - 3 * (M₁ : ℤ) ^ 2 * (u : ℤ)
        + 3 * (g : ℤ) * M₁ * c₁ + (3 * (M₁ : ℤ) - c₁ - d) = 0 := by
    have h1 : (u : ℤ) * ((M₁ : ℤ) * ((M₁ : ℤ) ^ 2 - (c₁ : ℤ) * d) * (u : ℤ) ^ 2
        - 3 * (M₁ : ℤ) ^ 2 * (u : ℤ)
        + 3 * (g : ℤ) * M₁ * c₁ + (3 * (M₁ : ℤ) - c₁ - d)) = 0 := by
      have h2 : (g : ℤ) * M₁ * c₁ * ((M₁ : ℤ) + c₁) = (M₁ : ℤ) * c₁ * ((u : ℤ) * d) := by
        calc (g : ℤ) * M₁ * c₁ * ((M₁ : ℤ) + c₁)
            = (M₁ : ℤ) * c₁ * ((g : ℤ) * ((M₁ : ℤ) + c₁)) := by ring
          _ = (M₁ : ℤ) * c₁ * ((u : ℤ) * d) := by rw [hdZ]
      linear_combination hpolyZ + h2 * (u : ℤ) ^ 2 + hdZ
    rcases Int.mul_eq_zero.mp h1 with hu0 | hrest
    · omega
    · exact hrest
  have hM₁_dvd_cd : M₁ ∣ c₁ + d := by
    have hZ : (M₁ : ℤ) ∣ (c₁ : ℤ) + d := by
      refine ⟨((M₁ : ℤ) ^ 2 - (c₁ : ℤ) * d) * (u : ℤ) ^ 2
        - 3 * (M₁ : ℤ) * (u : ℤ) + 3 * (g : ℤ) * c₁ + 3, ?_⟩
      linarith only [hpoly2]
    exact_mod_cast hZ
  obtain ⟨lam, hlam_eq⟩ := hM₁_dvd_cd
  have hlam_ge2 : 2 ≤ lam := by
    have h1 : M₁ * 1 < M₁ * lam := by rw [← hlam_eq]; omega
    exact Nat.lt_of_mul_lt_mul_left h1
  have hlamZ : (c₁ : ℤ) + d = (M₁ : ℤ) * lam := by exact_mod_cast hlam_eq
  have hquad :
      ((M₁ : ℤ) + c₁) * ((M₁ : ℤ) ^ 2 - (c₁ : ℤ) * d) * (u : ℤ) ^ 2
        - 3 * (((M₁ : ℤ) ^ 2 - (c₁ : ℤ) * d) + (M₁ : ℤ) * c₁) * (u : ℤ)
        + (3 - (lam : ℤ)) * ((M₁ : ℤ) + c₁) = 0 := by
    have h1 : (M₁ : ℤ) * (((M₁ : ℤ) + c₁) * ((M₁ : ℤ) ^ 2 - (c₁ : ℤ) * d) * (u : ℤ) ^ 2
        - 3 * (((M₁ : ℤ) ^ 2 - (c₁ : ℤ) * d) + (M₁ : ℤ) * c₁) * (u : ℤ)
        + (3 - (lam : ℤ)) * ((M₁ : ℤ) + c₁)) = 0 := by
      have h2 : 3 * (g : ℤ) * M₁ * c₁ * ((M₁ : ℤ) + c₁) = 3 * (M₁ : ℤ) * c₁ * ((u : ℤ) * d) := by
        calc 3 * (g : ℤ) * M₁ * c₁ * ((M₁ : ℤ) + c₁)
            = 3 * (M₁ : ℤ) * c₁ * ((g : ℤ) * ((M₁ : ℤ) + c₁)) := by ring
          _ = 3 * (M₁ : ℤ) * c₁ * ((u : ℤ) * d) := by rw [hdZ]
      linear_combination ((M₁ : ℤ) + c₁) * hpoly2 - h2 + ((M₁ : ℤ) + c₁) * hlamZ
    rcases Int.mul_eq_zero.mp h1 with hM0 | hrest
    · omega
    · exact hrest
  exact quad_impossible hM₁_ge3 hc₁_ge5 hM₁_odd hc₁_odd hcop_cM hd_pos hd_lt_M₁
    hu_ge2 hlam_ge2 hlam_eq hd_eq hquad

private lemma r_eq_one_aux {t p q A B : ℕ}
    (hp9 : 9 ≤ p) (ht_lt_p : t + 1 ≤ p) (hq_ge_p2 : p + 2 ≤ q) (hq_lt_t2 : q < t ^ 2)
    (hA_ge_p4 : p ^ 4 ≤ A) (hB_ge_q2 : q ^ 2 ≤ B)
    (hAB_lt : (A : ℤ) * (B : ℤ) < ((t : ℤ) - 1) * (p : ℤ) * (A : ℤ) + ((t : ℤ) - 1) * (q : ℤ) * (B : ℤ)) :
    False := by
  have hp9Z : (9 : ℤ) ≤ p := by exact_mod_cast hp9
  have ht_lt_pZ : (t : ℤ) + 1 ≤ p := by exact_mod_cast ht_lt_p
  have hq_ge_p2Z : (p : ℤ) + 2 ≤ q := by exact_mod_cast hq_ge_p2
  have hq_lt_t2Z : (q : ℤ) < (t : ℤ) ^ 2 := by exact_mod_cast hq_lt_t2
  have hA4Z : (p : ℤ) ^ 4 ≤ A := by exact_mod_cast hA_ge_p4
  have hBq2Z : (q : ℤ) ^ 2 ≤ B := by exact_mod_cast hB_ge_q2
  have hp_posZ : (0 : ℤ) < p := by linarith only [hp9Z]
  have hq_posZ : (0 : ℤ) < q := by linarith only [hp9Z, hq_ge_p2Z]
  have hp3_pos : (0 : ℤ) < (p : ℤ) ^ 3 := pow_pos hp_posZ 3
  have hp_mul_p3 : (p : ℤ) * (p : ℤ) ^ 3 = (p : ℤ) ^ 4 := by ring
  have hmain_lt : (p : ℤ) ^ 4 * (q : ℤ) ^ 2 < ((t : ℤ) - 1) * (p : ℤ) ^ 5 + ((t : ℤ) - 1) * (q : ℤ) ^ 3 := by
    have h1 : ((A : ℤ) - ((t : ℤ) - 1) * (q : ℤ)) * ((B : ℤ) - ((t : ℤ) - 1) * (p : ℤ))
        < (((t : ℤ) - 1) ^ 2) * (p : ℤ) * (q : ℤ) := by linarith only [hAB_lt]
    have h2 : (0 : ℤ) ≤ (p : ℤ) ^ 4 - ((t : ℤ) - 1) * (q : ℤ) := by
      have ht2_lt : (t : ℤ) ^ 2 < (p : ℤ) ^ 2 := by nlinarith only [ht_lt_pZ, hp9Z]
      have hq_lt_p2 : (q : ℤ) < (p : ℤ) ^ 2 := lt_trans hq_lt_t2Z ht2_lt
      have htp : ((t : ℤ) - 1) * (q : ℤ) < (p : ℤ) ^ 3 := by nlinarith only [ht_lt_pZ, hq_lt_p2, hp9Z]
      have hp3_le_p4 : (p : ℤ) ^ 3 ≤ (p : ℤ) ^ 4 := by
        have := mul_le_mul_of_nonneg_right (by linarith only [hp9Z] : (1 : ℤ) ≤ p) (le_of_lt hp3_pos)
        linarith only [this, hp_mul_p3]
      linarith only [htp, hp3_le_p4]
    have h3 : (0 : ℤ) ≤ (q : ℤ) ^ 2 - ((t : ℤ) - 1) * (p : ℤ) := by
      nlinarith only [ht_lt_pZ, hq_ge_p2Z, hp9Z]
    have h4 : ((p : ℤ) ^ 4 - ((t : ℤ) - 1) * (q : ℤ)) * ((q : ℤ) ^ 2 - ((t : ℤ) - 1) * (p : ℤ))
        ≤ ((A : ℤ) - ((t : ℤ) - 1) * (q : ℤ)) * ((B : ℤ) - ((t : ℤ) - 1) * (p : ℤ)) :=
      mul_le_mul (by linarith only [hA4Z]) (by linarith only [hBq2Z]) h3 (by linarith only [h2, hA4Z])
    linarith only [h1, h4]
  by_cases hq2p : 2 * p ≤ q
  · have hq2pZ : 2 * (p : ℤ) ≤ q := by exact_mod_cast hq2p
    have hp4_pos : (0 : ℤ) < (p : ℤ) ^ 4 := pow_pos hp_posZ 4
    have hq2_pos : (0 : ℤ) < (q : ℤ) ^ 2 := pow_pos hq_posZ 2
    have h1 : 4 * (((t : ℤ) - 1) * (p : ℤ) ^ 5) < (p : ℤ) ^ 4 * (q : ℤ) ^ 2 := by
      have hpq4 : 4 * (p : ℤ) ^ 2 ≤ (q : ℤ) ^ 2 := by nlinarith only [hq2pZ, hp9Z]
      have htp : ((t : ℤ) - 1) * (p : ℤ) < (p : ℤ) ^ 2 := by nlinarith only [ht_lt_pZ, hp9Z]
      have hm1 : 4 * (((t : ℤ) - 1) * (p : ℤ)) < (q : ℤ) ^ 2 := by linarith only [hpq4, htp]
      have hm2 := mul_lt_mul_of_pos_left hm1 hp4_pos
      linarith only [hm2]
    have h2 : 4 * (((t : ℤ) - 1) * (q : ℤ) ^ 3) < (p : ℤ) ^ 4 * (q : ℤ) ^ 2 := by
      have ht2_lt : (t : ℤ) ^ 2 < (p : ℤ) ^ 2 := by nlinarith only [ht_lt_pZ, hp9Z]
      have hq_lt_p2 : (q : ℤ) < (p : ℤ) ^ 2 := lt_trans hq_lt_t2Z ht2_lt
      have htq : 4 * (((t : ℤ) - 1) * (q : ℤ)) < (p : ℤ) ^ 4 := by
        have h3 : ((t : ℤ) - 1) * (q : ℤ) < (p : ℤ) ^ 3 := by nlinarith only [ht_lt_pZ, hq_lt_p2, hp9Z]
        have h4p3 : 4 * (p : ℤ) ^ 3 ≤ (p : ℤ) ^ 4 := by
          have := mul_le_mul_of_nonneg_right (by linarith only [hp9Z] : (4 : ℤ) ≤ p) (le_of_lt hp3_pos)
          linarith only [this, hp_mul_p3]
        linarith only [h3, h4p3]
      have hm2 := mul_lt_mul_of_pos_right htq hq2_pos
      linarith only [hm2]
    have hpos : (0 : ℤ) < (p : ℤ) ^ 4 * (q : ℤ) ^ 2 := mul_pos hp4_pos hq2_pos
    linarith only [hmain_lt, h1, h2, hpos]
  · have hq_lt_2pZ : (q : ℤ) < 2 * (p : ℤ) := by omega
    have hgap : 6 * (p : ℤ) + 4 ≤ (q : ℤ) ^ 2 - ((t : ℤ) - 1) * (p : ℤ) := by
      nlinarith only [hq_ge_p2Z, ht_lt_pZ, hp9Z]
    have h1 : (p : ℤ) ^ 4 * (6 * (p : ℤ) + 4) ≤ (p : ℤ) ^ 4 * ((q : ℤ) ^ 2 - ((t : ℤ) - 1) * (p : ℤ)) :=
      mul_le_mul_of_nonneg_left hgap (by positivity)
    have h2 : ((t : ℤ) - 1) * (q : ℤ) ^ 3 < 8 * (p : ℤ) ^ 4 := by
      have hq3 : (q : ℤ) ^ 3 < 8 * (p : ℤ) ^ 3 := by
        have hq2_lt : (q : ℤ) ^ 2 < 4 * (p : ℤ) ^ 2 := by nlinarith only [hq_lt_2pZ, hq_ge_p2Z, hp9Z]
        nlinarith only [hq2_lt, hq_lt_2pZ, hq_ge_p2Z, hp9Z]
      have ht_lt_p : (t : ℤ) - 1 < (p : ℤ) := by linarith only [ht_lt_pZ]
      have hq3_pos : (0 : ℤ) < (q : ℤ) ^ 3 := pow_pos hq_posZ 3
      have hm1 : ((t : ℤ) - 1) * (q : ℤ) ^ 3 < (p : ℤ) * (q : ℤ) ^ 3 :=
        mul_lt_mul_of_pos_right ht_lt_p hq3_pos
      have hm2 : (p : ℤ) * (q : ℤ) ^ 3 < (p : ℤ) * (8 * (p : ℤ) ^ 3) :=
        mul_lt_mul_of_pos_left hq3 hp_posZ
      linarith only [hm1, hm2]
    have h3 : 8 * (p : ℤ) ^ 4 ≤ (p : ℤ) ^ 4 * (6 * (p : ℤ) + 4) := by
      have : (8 : ℤ) ≤ 6 * (p : ℤ) + 4 := by linarith only [hp9Z]
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℤ) ≤ (p : ℤ) ^ 4)
      linarith only [this]
    linarith only [hmain_lt, h1, h2, h3]

private theorem target_proof :
    ∀ a m : ℕ, 2 ≤ a → Odd m → 1 < m → IsSquare m → m.primeFactors.card = 2 →
      ¬ (1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m)) := by
  intro a m ha hm_odd hm1 hsq hcard heq
  obtain ⟨p, q, r, s, hp, hq, hp_odd, hq_odd, hpq_lt, hr1, hs1, hm_eq⟩ :=
    two_prime_square_decomp hm_odd hm1 hsq hcard
  set t := 2 ^ (a + 1)
  have ht8 : 8 ≤ t := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have ht_even : Even t := ⟨2 ^ a, by
    change 2 ^ (a + 1) = 2 ^ a + 2 ^ a
    rw [pow_succ, mul_comm, two_mul]⟩
  set A := p ^ (2 * r)
  set B := q ^ (2 * s)
  have hcop_AB : Nat.Coprime A B :=
    ((Nat.coprime_primes hp hq).mpr (ne_of_lt hpq_lt)).pow (2 * r) (2 * s)
  have hsig_m : σ 1 m = σ 1 A * σ 1 B := by
    rw [hm_eq]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_AB
  have heqNat : 1 + (t - 1) * (σ 1 A * σ 1 B) = t * (A * B) := by
    have h1 : 1 + (t - 1) * σ 1 m = t * m := by rwa [two_mul_two_pow] at heq
    rwa [hsig_m, hm_eq] at h1
  have hA_pos : 1 ≤ A := Nat.one_le_pow (2 * r) p hp.pos
  have hB_pos : 1 ≤ B := Nat.one_le_pow (2 * s) q hq.pos
  have hA_ge_p2 : p ^ 2 ≤ A := Nat.pow_le_pow_right hp.pos (by omega)
  have hB_ge_q2 : q ^ 2 ≤ B := Nat.pow_le_pow_right hq.pos (by omega)
  -- Step 1: p >= t + 1
  have hp_ge_t1 : t + 1 ≤ p := by
    have hsigA : p ^ (2 * r - 2) * (p ^ 2 + p + 1) ≤ σ 1 A := sigma_prime_pow_ge hp hr1
    have hsigB : B < σ 1 B := sigma_prime_pow_gt hq hs1
    have hA_split : A = p ^ (2 * r - 2) * p ^ 2 := by
      change p ^ (2 * r) = p ^ (2 * r - 2) * p ^ 2
      rw [← pow_add]
      congr 1; omega
    have hlt_prod : (t - 1) * (p ^ (2 * r - 2) * (p ^ 2 + p + 1)) * B < t * (A * B) := by
      have h1 : (t - 1) * (p ^ (2 * r - 2) * (p ^ 2 + p + 1)) * B ≤ (t - 1) * σ 1 A * B := by
        have := Nat.mul_le_mul_left (t - 1) hsigA
        exact Nat.mul_le_mul_right B this
      have h2 : (t - 1) * σ 1 A * B < (t - 1) * σ 1 A * σ 1 B := by
        have hpos_sigA : 0 < σ 1 A :=
          lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos hp.pos) (by positivity)) hsigA
        exact Nat.mul_lt_mul_of_pos_left hsigB (Nat.mul_pos (by omega) hpos_sigA)
      have h3 : (t - 1) * σ 1 A * σ 1 B < t * (A * B) := by
        have : (t - 1) * (σ 1 A * σ 1 B) < t * (A * B) := by omega
        rwa [← mul_assoc] at this
      exact lt_of_le_of_lt h1 (lt_trans h2 h3)
    have hlt_p2 : (t - 1) * (p ^ 2 + p + 1) < t * p ^ 2 := by
      have h1 : (p ^ (2 * r - 2) * B) * ((t - 1) * (p ^ 2 + p + 1)) <
          (p ^ (2 * r - 2) * B) * (t * p ^ 2) := by
        calc (p ^ (2 * r - 2) * B) * ((t - 1) * (p ^ 2 + p + 1))
            = (t - 1) * (p ^ (2 * r - 2) * (p ^ 2 + p + 1)) * B := by ring
          _ < t * (A * B) := hlt_prod
          _ = (p ^ (2 * r - 2) * B) * (t * p ^ 2) := by rw [hA_split]; ring
      exact Nat.lt_of_mul_lt_mul_left h1
    have hp_ne_t : p ≠ t := by
      intro hpt
      exact (Nat.not_even_iff_odd.mpr hp_odd) (hpt ▸ ht_even)
    by_contra hlt
    have hple : p ≤ t - 1 := by omega
    have htp : t * p ^ 2 = (t - 1) * p ^ 2 + p ^ 2 := by
      have ht_eq : t = (t - 1) + 1 := by omega
      conv_lhs => rw [ht_eq]
      ring
    have hp2_le : p ^ 2 ≤ (t - 1) * p := by nlinarith only [hple]
    have hsum : (t - 1) * (p ^ 2 + p + 1) = (t - 1) * p ^ 2 + (t - 1) * p + (t - 1) := by ring
    omega
  have hp_ge9 : 9 ≤ p := by omega
  have hq_ge_p2 : p + 2 ≤ q := by
    rcases hp_odd with ⟨kp, hkp⟩
    rcases hq_odd with ⟨kq, hkq⟩
    omega
  -- Step 2: Cross-multiplied identity in Z
  have heqZ : ((t : ℤ) - 1) * (σ 1 A : ℤ) * (σ 1 B : ℤ) = (t : ℤ) * (A : ℤ) * (B : ℤ) - 1 := by
    have h1 : (1 : ℤ) + ((t - 1 : ℕ) : ℤ) * ((σ 1 A : ℤ) * (σ 1 B : ℤ)) = (t : ℤ) * ((A : ℤ) * (B : ℤ)) := by
      exact_mod_cast heqNat
    have ht1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := Nat.cast_sub (by omega)
    rw [ht1] at h1
    linarith only [h1]
  have hsigAZ : ((p : ℤ) - 1) * (σ 1 A : ℤ) = (p : ℤ) * (A : ℤ) - 1 := by
    have h1 := sigma_prime_pow_int (k := 2 * r) hp
    change ((p : ℤ) - 1) * (σ 1 A : ℤ) = (p : ℤ) ^ (2 * r + 1) - 1 at h1
    rw [pow_succ'] at h1
    simpa [A] using h1
  have hsigBZ : ((q : ℤ) - 1) * (σ 1 B : ℤ) = (q : ℤ) * (B : ℤ) - 1 := by
    have h1 := sigma_prime_pow_int (k := 2 * s) hq
    change ((q : ℤ) - 1) * (σ 1 B : ℤ) = (q : ℤ) ^ (2 * s + 1) - 1 at h1
    rw [pow_succ'] at h1
    simpa [B] using h1
  set D : ℤ := (t : ℤ) * ((t : ℤ) - 1) - ((p : ℤ) - t) * ((q : ℤ) - t)
  have hcrossZ :
      D * (A : ℤ) * (B : ℤ) + ((p : ℤ) - 1) * ((q : ℤ) - 1) + ((t : ℤ) - 1)
        = ((t : ℤ) - 1) * (p : ℤ) * (A : ℤ) + ((t : ℤ) - 1) * (q : ℤ) * (B : ℤ) := by
    have hmul : ((t : ℤ) - 1) * ((p : ℤ) * (A : ℤ) - 1) * ((q : ℤ) * (B : ℤ) - 1)
        = ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((t : ℤ) * (A : ℤ) * (B : ℤ) - 1) := by
      calc ((t : ℤ) - 1) * ((p : ℤ) * (A : ℤ) - 1) * ((q : ℤ) * (B : ℤ) - 1)
          = ((t : ℤ) - 1) * (((p : ℤ) - 1) * (σ 1 A : ℤ)) * (((q : ℤ) - 1) * (σ 1 B : ℤ)) := by
            rw [hsigAZ, hsigBZ]
        _ = ((p : ℤ) - 1) * ((q : ℤ) - 1) * (((t : ℤ) - 1) * (σ 1 A : ℤ) * (σ 1 B : ℤ)) := by ring
        _ = ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((t : ℤ) * (A : ℤ) * (B : ℤ) - 1) := by rw [heqZ]
    dsimp only [D]
    linarith only [hmul]
  have ht8Z : (8 : ℤ) ≤ t := by exact_mod_cast ht8
  have hp_t1Z : (t : ℤ) + 1 ≤ p := by exact_mod_cast hp_ge_t1
  have hq_p2Z : (p : ℤ) + 2 ≤ q := by exact_mod_cast hq_ge_p2
  have hD_ge1 : 1 ≤ D := by
    by_contra hle
    have hD0 : D ≤ 0 := by omega
    have hAB_nn : (0 : ℤ) ≤ (A : ℤ) * (B : ℤ) := by positivity
    have hDAB : D * (A : ℤ) * (B : ℤ) ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hD0 hAB_nn
      linarith only [this]
    have hB_q2Z : (q : ℤ) ^ 2 ≤ B := by exact_mod_cast hB_ge_q2
    have hq_big : ((p : ℤ) - 1) * ((q : ℤ) - 1) + ((t : ℤ) - 1) < ((t : ℤ) - 1) * (q : ℤ) * (B : ℤ) := by
      have h1 : (q : ℤ) ^ 3 ≤ (q : ℤ) * (B : ℤ) := by
        have := mul_le_mul_of_nonneg_left hB_q2Z (by positivity : (0 : ℤ) ≤ q)
        linarith only [this]
      have h2 : (q : ℤ) ^ 2 < (q : ℤ) ^ 3 := by nlinarith only [ht8Z, hp_t1Z, hq_p2Z]
      have h3 : ((p : ℤ) - 1) * ((q : ℤ) - 1) + ((t : ℤ) - 1) < ((t : ℤ) - 1) * (q : ℤ) ^ 2 := by
        nlinarith only [ht8Z, hp_t1Z, hq_p2Z]
      have h4 : ((t : ℤ) - 1) * (q : ℤ) ^ 2 < ((t : ℤ) - 1) * ((q : ℤ) * (B : ℤ)) :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le h2 h1) (by linarith only [ht8Z])
      linarith only [h3, h4]
    have hA_nn : (0 : ℤ) ≤ ((t : ℤ) - 1) * (p : ℤ) * (A : ℤ) :=
      mul_nonneg (mul_nonneg (by linarith only [ht8Z]) (by positivity)) (by positivity)
    linarith only [hcrossZ, hDAB, hq_big, hA_nn]
  set c := p - t
  have hc_eq : p = t + c := by omega
  have hc_pos : 1 ≤ c := by omega
  have hc_lt_t : c < t := by
    have h1 : ((p : ℤ) - t) * ((q : ℤ) - t) < (t : ℤ) * ((t : ℤ) - 1) := by
      dsimp only [D] at hD_ge1; linarith only [hD_ge1]
    have h2 : (c : ℤ) = (p : ℤ) - t := Nat.cast_sub (by omega)
    have h3 : (c : ℤ) + 2 ≤ (q : ℤ) - t := by linarith only [h2, hq_p2Z]
    have h4 : (c : ℤ) * ((c : ℤ) + 2) < (t : ℤ) * ((t : ℤ) - 1) := by
      nlinarith only [h1, h2, h3, hp_t1Z]
    have h5 : (c : ℤ) < t := by nlinarith only [h4, ht8Z]
    exact_mod_cast h5
  have hq_lt_t2 : q < t ^ 2 := by
    have h1 : ((p : ℤ) - t) * ((q : ℤ) - t) < (t : ℤ) * ((t : ℤ) - 1) := by
      dsimp only [D] at hD_ge1; linarith only [hD_ge1]
    have h2 : (1 : ℤ) ≤ (p : ℤ) - t := by linarith only [hp_t1Z]
    have h3 : (q : ℤ) - t < (t : ℤ) * ((t : ℤ) - 1) := by
      nlinarith only [h1, h2, hq_p2Z, hp_t1Z]
    have h4 : (q : ℤ) < (t : ℤ) ^ 2 := by nlinarith only [h3]
    exact_mod_cast h4
  -- Step 3: r = 1
  have hr_eq1 : r = 1 := by
    by_contra hr_ne1
    have hA_ge_p4 : p ^ 4 ≤ A := Nat.pow_le_pow_right hp.pos (by omega)
    have hAB_lt : (A : ℤ) * (B : ℤ) < ((t : ℤ) - 1) * (p : ℤ) * (A : ℤ) + ((t : ℤ) - 1) * (q : ℤ) * (B : ℤ) := by
      have h1 : (A : ℤ) * (B : ℤ) ≤ D * (A : ℤ) * (B : ℤ) := by
        have := mul_le_mul_of_nonneg_right hD_ge1 (by positivity : (0 : ℤ) ≤ (A : ℤ) * (B : ℤ))
        linarith only [this]
      have h2 : (0 : ℤ) < ((p : ℤ) - 1) * ((q : ℤ) - 1) + ((t : ℤ) - 1) := by
        nlinarith only [ht8Z, hp_t1Z, hq_p2Z]
      linarith only [hcrossZ, h1, h2]
    exact r_eq_one_aux hp_ge9 hp_ge_t1 hq_ge_p2 hq_lt_t2 hA_ge_p4 hB_ge_q2 hAB_lt
  -- Step 4: r = 1, prove s = 1 and get the (M, c, p, q) system
  have hA_eq : A = p ^ 2 := by
    change p ^ (2 * r) = p ^ 2
    rw [hr_eq1]
  have hsigA_eq : σ 1 A = p ^ 2 + p + 1 := by
    have h1 : ((p : ℤ) - 1) * (σ 1 A : ℤ) = ((p : ℤ) - 1) * ((p : ℤ) ^ 2 + p + 1) := by
      rw [hsigAZ, hA_eq]; push_cast; ring
    have h2 : (σ 1 A : ℤ) = (p : ℤ) ^ 2 + p + 1 :=
      mul_left_cancel₀ (by linarith only [ht8Z, hp_t1Z] : ((p : ℤ) - 1) ≠ 0) h1
    exact_mod_cast h2
  set K := c * (p + 1) + 1
  have hKZ : ((t : ℤ) - 1) * ((p : ℤ) ^ 2 + p + 1) = (t : ℤ) * (p : ℤ) ^ 2 - (K : ℤ) := by
    have hcZ : (c : ℤ) = (p : ℤ) - t := Nat.cast_sub (by omega)
    have h1 : (K : ℤ) = ((p : ℤ) - t) * ((p : ℤ) + 1) + 1 := by
      dsimp only [K]; push_cast; rw [hcZ]
    linarith only [h1]
  have hMB_id :
      ((t : ℤ) * (p : ℤ) ^ 2 - (K : ℤ) * (q : ℤ)) * (B : ℤ)
        = (t : ℤ) * (p : ℤ) ^ 2 - (K : ℤ) - ((q : ℤ) - 1) := by
    have hmul : ((t : ℤ) - 1) * ((p : ℤ) ^ 2 + p + 1) * ((q : ℤ) * (B : ℤ) - 1)
        = ((q : ℤ) - 1) * ((t : ℤ) * (p : ℤ) ^ 2 * (B : ℤ) - 1) := by
      calc ((t : ℤ) - 1) * ((p : ℤ) ^ 2 + p + 1) * ((q : ℤ) * (B : ℤ) - 1)
          = ((t : ℤ) - 1) * (σ 1 A : ℤ) * (((q : ℤ) - 1) * (σ 1 B : ℤ)) := by
            rw [hsigA_eq, hsigBZ]; push_cast; rfl
        _ = ((q : ℤ) - 1) * (((t : ℤ) - 1) * (σ 1 A : ℤ) * (σ 1 B : ℤ)) := by ring
        _ = ((q : ℤ) - 1) * ((t : ℤ) * (p : ℤ) ^ 2 * (B : ℤ) - 1) := by
            rw [heqZ, hA_eq]; push_cast; rfl
    rw [hKZ] at hmul
    linarith only [hmul]
  have hKq_lt : K * q < t * p ^ 2 := by
    have hrhs_pos : (0 : ℤ) < (t : ℤ) * (p : ℤ) ^ 2 - (K : ℤ) - ((q : ℤ) - 1) := by
      rw [← hKZ]
      have hq_t2Z : (q : ℤ) < (t : ℤ) ^ 2 := by exact_mod_cast hq_lt_t2
      have ht2_lt_p2 : (t : ℤ) ^ 2 < (p : ℤ) ^ 2 := by nlinarith only [ht8Z, hp_t1Z]
      nlinarith only [ht8Z, hq_t2Z, ht2_lt_p2, hp_t1Z]
    have hB_posZ : (0 : ℤ) < (B : ℤ) := by positivity
    have hM_posZ : (0 : ℤ) < (t : ℤ) * (p : ℤ) ^ 2 - (K : ℤ) * (q : ℤ) := by
      nlinarith only [hMB_id, hrhs_pos, hB_posZ]
    have : (K : ℤ) * (q : ℤ) < (t : ℤ) * (p : ℤ) ^ 2 := by linarith only [hM_posZ]
    exact_mod_cast this
  set M := t * p ^ 2 - K * q
  have hM_pos : 1 ≤ M := by omega
  have hMZ : (M : ℤ) = (t : ℤ) * (p : ℤ) ^ 2 - (K : ℤ) * (q : ℤ) :=
    Nat.cast_sub (le_of_lt hKq_lt)
  have hMB_sub : (M : ℤ) * ((B : ℤ) - 1) = (c : ℤ) * ((p : ℤ) + 1) * ((q : ℤ) - 1) := by
    have hKsub : (K : ℤ) - 1 = (c : ℤ) * ((p : ℤ) + 1) := by dsimp only [K]; push_cast; ring
    linear_combination ((B : ℤ) - 1) * hMZ + hMB_id + ((q : ℤ) - 1) * hKsub
  have hs_eq1 : s = 1 := by
    by_contra hs_ne1
    have hB_ge_q4 : q ^ 4 ≤ B := Nat.pow_le_pow_right hq.pos (by omega)
    have hq4Z : (q : ℤ) ^ 4 ≤ B := by exact_mod_cast hB_ge_q4
    have hM1Z : (1 : ℤ) ≤ M := by exact_mod_cast hM_pos
    have hB1Z : (1 : ℤ) ≤ B := by exact_mod_cast hB_pos
    have hc_lt_pZ : (c : ℤ) < p := by omega
    have hq_ge11 : (11 : ℤ) ≤ q := by linarith only [ht8Z, hp_t1Z, hq_p2Z]
    have hq2_ge11 : (11 : ℤ) ≤ (q : ℤ) ^ 2 := by nlinarith only [hq_ge11]
    have hB_sub_ge : ((q : ℤ) - 1) * (q : ℤ) ^ 3 < (B : ℤ) - 1 := by
      have hq3_gt1 : (1 : ℤ) < (q : ℤ) ^ 3 := by nlinarith only [hq_ge11, hq2_ge11]
      have hexp : ((q : ℤ) - 1) * (q : ℤ) ^ 3 = (q : ℤ) ^ 4 - (q : ℤ) ^ 3 := by ring
      linarith only [hq4Z, hq3_gt1, hexp]
    have hq3_gt : (c : ℤ) * ((p : ℤ) + 1) < (q : ℤ) ^ 3 := by
      have h1 : (c : ℤ) * ((p : ℤ) + 1) < (p : ℤ) * (q : ℤ) := by
        nlinarith only [hc_lt_pZ, hq_p2Z, hp_t1Z, ht8Z]
      have h2 : (p : ℤ) * (q : ℤ) < (q : ℤ) ^ 3 := by
        have hq2 : (p : ℤ) < (q : ℤ) ^ 2 := by nlinarith only [hq_p2Z, hq_ge11]
        nlinarith only [hq2, hq_ge11]
      linarith only [h1, h2]
    have hmul1 : ((q : ℤ) - 1) * ((c : ℤ) * ((p : ℤ) + 1)) < ((q : ℤ) - 1) * (q : ℤ) ^ 3 :=
      mul_lt_mul_of_pos_left hq3_gt (by linarith only [hq_ge11])
    have hmul2 : ((q : ℤ) - 1) * (q : ℤ) ^ 3 < (M : ℤ) * ((B : ℤ) - 1) := by
      have h1 : (B : ℤ) - 1 ≤ (M : ℤ) * ((B : ℤ) - 1) := by
        have := mul_le_mul_of_nonneg_right hM1Z (by linarith only [hB1Z] : (0 : ℤ) ≤ (B : ℤ) - 1)
        linarith only [this]
      linarith only [hB_sub_ge, h1]
    linarith only [hMB_sub, hmul1, hmul2]
  have hB_eq : B = q ^ 2 := by
    change q ^ (2 * s) = q ^ 2
    rw [hs_eq1]
  have heq1 : M * (q + 1) = c * (p + 1) := by
    have h1 : ((q : ℤ) - 1) * ((M : ℤ) * ((q : ℤ) + 1)) =
        ((q : ℤ) - 1) * ((c : ℤ) * ((p : ℤ) + 1)) := by
      have hB2 : (B : ℤ) - 1 = ((q : ℤ) - 1) * ((q : ℤ) + 1) := by
        rw [hB_eq]; push_cast; ring
      linear_combination hMB_sub - (M : ℤ) * hB2
    have h2 : (M : ℤ) * ((q : ℤ) + 1) = (c : ℤ) * ((p : ℤ) + 1) :=
      mul_left_cancel₀ (by linarith only [ht8Z, hp_t1Z, hq_p2Z] : ((q : ℤ) - 1) ≠ 0) h1
    exact_mod_cast h2
  have hM_lt_c : M < c := by
    have h1 : M * (q + 1) < c * (q + 1) := by
      rw [heq1]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact Nat.lt_of_mul_lt_mul_right h1
  have heq2 : M * (q ^ 2 + q + 1) + q = t * p ^ 2 := by
    have h1 : (M : ℤ) * ((q : ℤ) ^ 2 + q + 1) + q = (t : ℤ) * (p : ℤ) ^ 2 := by
      have h2 : (M : ℤ) * ((q : ℤ) + 1) = (c : ℤ) * ((p : ℤ) + 1) := by exact_mod_cast heq1
      have h3 : (K : ℤ) = (c : ℤ) * ((p : ℤ) + 1) + 1 := by dsimp only [K]; push_cast; ring
      linear_combination (q : ℤ) * h2 + hMZ - (q : ℤ) * h3
    exact_mod_cast h1
  exact p_sq_q_sq_impossible ht_even hp_odd hq_odd hc_eq hc_pos hc_lt_t
    hM_pos hM_lt_c heq1 heq2

end AlmostPerfectR1H1R1H2R1H1Proof

theorem OMA.solution :
    OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H2_R1.H1 :=
  AlmostPerfectR1H1R1H2R1H1Proof.target_proof
