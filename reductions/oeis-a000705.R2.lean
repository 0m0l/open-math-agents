import OMAStatements.S_oeis_a000705

-- Reduction oeis-a000705.R2. Source contributions are credited at the reused lemmas.
namespace OMA.R_oeis_a000705_R2

-- The common-support and rational-exponent arguments are from Gallium71's merged R1.
/-- Adjacent supported points with increasing horizontal coordinates share a support line. -/
theorem adjacent_common_support (A B : ℕ → ℝ)
    (hB : ∀ i j : ℕ, 1 ≤ i → i < j → B i < B j)
    {m n : ℕ} (hmpos : 1 ≤ m) (hnpos : 1 ≤ n) (hmn : m < n)
    (hm : ∃ α : ℝ, 0 < α ∧ ∀ k : ℕ, 1 ≤ k →
      A k - α * B k ≤ A m - α * B m)
    (hn : ∃ β : ℝ, 0 < β ∧ ∀ k : ℕ, 1 ≤ k →
      A k - β * B k ≤ A n - β * B n)
    (hnext : ∀ j : ℕ, m < j → j < n →
      ¬ (∃ t : ℝ, 0 < t ∧ ∀ k : ℕ, 1 ≤ k →
        A k - t * B k ≤ A j - t * B j)) :
    ∃ t : ℝ, 0 < t ∧
      (∀ k : ℕ, 1 ≤ k → A k - t * B k ≤ A m - t * B m) ∧
      (∀ k : ℕ, 1 ≤ k → A k - t * B k ≤ A n - t * B n) := by
  classical
  obtain ⟨α, hαpos, hα⟩ := hm
  obtain ⟨β, hβpos, hβ⟩ := hn
  have hD : 0 < B n - B m := sub_pos.mpr (hB m n hmpos hmn)
  let t := (A n - A m) / (B n - B m)
  have hβt : β ≤ t := by
    apply (le_div_iff₀ hD).mpr
    have := hβ m hmpos
    nlinarith
  have htα : t ≤ α := by
    apply (div_le_iff₀ hD).mpr
    have := hα n hnpos
    nlinarith
  have htpos : 0 < t := lt_of_lt_of_le hβpos hβt
  have heq : A m - t * B m = A n - t * B n := by
    have hx : t * (B n - B m) = A n - A m :=
      div_mul_cancel₀ _ (ne_of_gt hD)
    nlinarith
  have hleft (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
      A k - t * B k ≤ A m - t * B m := by
    have hBk : B k ≤ B m := by
      rcases lt_or_eq_of_le hkm with hlt | rfl
      · exact le_of_lt (hB k m hk hlt)
      · exact le_rfl
    have := hα k hk
    nlinarith [mul_nonneg (sub_nonneg.mpr htα) (sub_nonneg.mpr hBk)]
  have hright (k : ℕ) (hnk : n ≤ k) :
      A k - t * B k ≤ A n - t * B n := by
    have hBk : B n ≤ B k := by
      rcases lt_or_eq_of_le hnk with hlt | rfl
      · exact le_of_lt (hB n k hnpos hlt)
      · exact le_rfl
    have := hβ k (hnpos.trans hnk)
    nlinarith [mul_nonneg (sub_nonneg.mpr hβt) (sub_nonneg.mpr hBk)]
  obtain ⟨j, hj, hmax⟩ := (Finset.Icc 1 n).exists_max_image
    (fun k => A k - t * B k) ⟨n, Finset.mem_Icc.mpr ⟨hnpos, le_rfl⟩⟩
  have hjpos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  have hnj := hmax n (Finset.mem_Icc.mpr ⟨hnpos, le_rfl⟩)
  have hjmax (k : ℕ) (hk : 1 ≤ k) :
      A k - t * B k ≤ A j - t * B j := by
    by_cases hkn : k ≤ n
    · exact hmax k (Finset.mem_Icc.mpr ⟨hk, hkn⟩)
    · exact (hright k (by omega)).trans hnj
  have hjm : A j - t * B j ≤ A m - t * B m := by
    by_cases h : j ≤ m
    · exact hleft j hjpos h
    · have hj_eq : j = n := by
        by_contra hne
        exact hnext j (by omega) (by omega) ⟨t, htpos, hjmax⟩
      simpa [hj_eq] using le_of_eq heq.symm
  refine ⟨t, htpos, ?_, ?_⟩
  · intro k hk
    exact (hjmax k hk).trans hjm
  · intro k hk
    exact ((hjmax k hk).trans hjm).trans (le_of_eq heq)

/-- Taking logarithms converts the divisor objective into an affine score. -/
theorem log_score_le_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (ε : ℝ) :
    Real.log (m.divisors.card : ℝ) - ε * Real.log (m : ℝ) ≤
      Real.log (n.divisors.card : ℝ) - ε * Real.log (n : ℝ) ↔
    (m.divisors.card : ℝ) / (m : ℝ) ^ ε ≤
      (n.divisors.card : ℝ) / (n : ℝ) ^ ε := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmd : 0 < (m.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (Nat.nonempty_divisors.mpr (by omega : m ≠ 0)))
  have hnd : 0 < (n.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (Nat.nonempty_divisors.mpr (by omega : n ≠ 0)))
  have hmp := Real.rpow_pos_of_pos hm0 ε
  have hnp := Real.rpow_pos_of_pos hn0 ε
  rw [← Real.log_le_log_iff (div_pos hmd hmp) (div_pos hnd hnp),
    Real.log_div (ne_of_gt hmd) (ne_of_gt hmp),
    Real.log_div (ne_of_gt hnd) (ne_of_gt hnp),
    Real.log_rpow hm0, Real.log_rpow hn0]

open OMA.S_oeis_a000705

/-- Consecutive SHC integers share a positive maximizing exponent. -/
theorem shc_common_exponent (m n : ℕ) (hm : IsSHC m) (hn : IsSHC n)
    (hmn : m < n) (hnext : ∀ k, m < k → k < n → ¬ IsSHC k) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ k : ℕ, 1 ≤ k →
        (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤
          (m.divisors.card : ℝ) / (m : ℝ) ^ ε) ∧
      (∀ k : ℕ, 1 ≤ k →
        (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤
          (n.divisors.card : ℝ) / (n : ℝ) ^ ε) := by
  have hB (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
      Real.log (i : ℝ) < Real.log (j : ℝ) :=
    Real.log_lt_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast hij)
  have hm' : ∃ α : ℝ, 0 < α ∧ ∀ k : ℕ, 1 ≤ k →
      Real.log (k.divisors.card : ℝ) - α * Real.log (k : ℝ) ≤
        Real.log (m.divisors.card : ℝ) - α * Real.log (m : ℝ) := by
    obtain ⟨α, hα, hmax⟩ := hm.2
    exact ⟨α, hα, fun k hk => (log_score_le_iff hk hm.1 α).mpr (hmax k hk)⟩
  have hn' : ∃ β : ℝ, 0 < β ∧ ∀ k : ℕ, 1 ≤ k →
      Real.log (k.divisors.card : ℝ) - β * Real.log (k : ℝ) ≤
        Real.log (n.divisors.card : ℝ) - β * Real.log (n : ℝ) := by
    obtain ⟨β, hβ, hmax⟩ := hn.2
    exact ⟨β, hβ, fun k hk => (log_score_le_iff hk hn.1 β).mpr (hmax k hk)⟩
  have hnext' (j : ℕ) (hmj : m < j) (hjn : j < n) :
      ¬ (∃ t : ℝ, 0 < t ∧ ∀ k : ℕ, 1 ≤ k →
        Real.log (k.divisors.card : ℝ) - t * Real.log (k : ℝ) ≤
          Real.log (j.divisors.card : ℝ) - t * Real.log (j : ℝ)) := by
    rintro ⟨t, ht, hmax⟩
    apply hnext j hmj hjn
    have hj : 1 ≤ j := by omega
    exact ⟨hj, t, ht, fun k hk => (log_score_le_iff hk hj t).mp (hmax k hk)⟩
  obtain ⟨t, ht, hmt, hnt⟩ := adjacent_common_support
    (fun k => Real.log (k.divisors.card : ℝ)) (fun k => Real.log (k : ℝ))
    hB hm.1 hn.1 hmn hm' hn' hnext'
  exact ⟨t, ht, fun k hk => (log_score_le_iff hk hm.1 t).mp (hmt k hk),
    fun k hk => (log_score_le_iff hk hn.1 t).mp (hnt k hk)⟩

/-- The integer equation obtained by clearing a rational exponent is rigid. -/
theorem threshold_power_equation {p a r s : ℕ} (hp : p.Prime)
    (hr : 0 < r) (hs : 0 < s)
    (h : p ^ r * a ^ s = (a + 1) ^ s) :
    p = 2 ∧ a = 1 ∧ r = s := by
  have hcop : Nat.Coprime a (a + 1) := by simp
  have had : a ^ s ∣ (a + 1) ^ s :=
    ⟨p ^ r, by simpa [Nat.mul_comm] using h.symm⟩
  have ha : a = 1 := Nat.eq_one_of_dvd_coprimes (hcop.pow_right s)
    dvd_rfl ((dvd_pow_self a (Nat.ne_of_gt hs)).trans had)
  have heq : p ^ r = 2 ^ s := by simpa [ha] using h
  have hpdiv : p ∣ 2 := hp.dvd_of_dvd_pow
    (heq ▸ dvd_pow_self p (Nat.ne_of_gt hr))
  have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hpdiv).resolve_left hp.ne_one
  refine ⟨hp2, ha, ?_⟩
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) (hp2 ▸ heq)

/-- At a positive rational exponent the only threshold is p=2, a=1, epsilon=1. -/
theorem rational_threshold_unique {p a r s : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hr : 0 < r) (hs : 0 < s)
    (h : (p : ℝ) ^ ((r : ℝ) / (s : ℝ)) = ((a : ℝ) + 1) / (a : ℝ)) :
    p = 2 ∧ a = 1 ∧ r = s := by
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have ha0 : (a : ℝ) ≠ 0 := by positivity
  have hpow := congrArg (fun x : ℝ => x ^ s) h
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p), div_mul_cancel₀ _ hs0,
    Real.rpow_natCast, div_pow] at hpow
  have hreal : (p : ℝ) ^ r * (a : ℝ) ^ s = ((a : ℝ) + 1) ^ s :=
    (eq_div_iff (pow_ne_zero s ha0)).mp hpow
  have hnat : p ^ r * a ^ s = (a + 1) ^ s := by exact_mod_cast hreal
  exact threshold_power_equation hp hr hs hnat

/-- Distinct primes cannot have simultaneous ties at a positive rational exponent. -/
theorem no_rational_threshold_collision {p q a b r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : 0 < s)
    (hpa : (p : ℝ) ^ ((r : ℝ) / (s : ℝ)) = ((a : ℝ) + 1) / (a : ℝ)) :
    (q : ℝ) ^ ((r : ℝ) / (s : ℝ)) ≠ ((b : ℝ) + 1) / (b : ℝ) := by
  intro hqb
  have hp2 := (rational_threshold_unique hp ha hr hs hpa).1
  have hq2 := (rational_threshold_unique hq hb hr hs hqb).1
  exact hpq (hp2.trans hq2.symm)


open Finset

-- Local optimality proof from DPS0340, proofs/oeis-a000705.R1.H1.lean.
theorem local_shape :
∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m < n →
    ∀ ε : ℝ, 0 < ε →
    (∀ k : ℕ, 1 ≤ k →
      (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤
        (m.divisors.card : ℝ) / (m : ℝ) ^ ε) →
    (∀ k : ℕ, 1 ≤ k →
      (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤
        (n.divisors.card : ℝ) / (n : ℝ) ^ ε) →
    (∃ p : ℕ, p.Prime ∧ n = p * m) ∨
      ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
        0 < a ∧ 0 < b ∧
        (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) ∧
        (q : ℝ) ^ ε = ((b : ℝ) + 1) / (b : ℝ) := by
  classical
  intro m n hm hn hmn ε hε hmax_m hmax_n
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  -- For any x ≥ 1 and prime p with e = x.factorization p:
  -- d(p * x) / (p * x)^ε ≤ d(x) / x^ε gives (e + 2) / (e + 1) ≤ p^ε
  -- and if 1 ≤ e, d(x / p) / (x / p)^ε ≤ d(x) / x^ε gives p^ε ≤ (e + 1) / e.
  have hlocal : ∀ {x : ℕ} (hx : 1 ≤ x)
      (hmax : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤ (x.divisors.card : ℝ) / (x : ℝ) ^ ε)
      {p : ℕ} (hp : p.Prime),
      let e := x.factorization p
      ((e : ℝ) + 2) / ((e : ℝ) + 1) ≤ (p : ℝ) ^ ε ∧
      (1 ≤ e → (p : ℝ) ^ ε ≤ ((e : ℝ) + 1) / (e : ℝ)) := by
    intro x hx hmax p hp
    have hx0 : x ≠ 0 := by omega
    let e := x.factorization p
    let y := x / p ^ e
    have hdvd : p ^ e ∣ x := Nat.ordProj_dvd x p
    have hxy : p ^ e * y = x := Nat.mul_div_cancel' hdvd
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hxy; exact hx0 hxy.symm
    have hndvd : ¬ p ∣ y := Nat.not_dvd_ordCompl hp hx0
    have hcop_pe : Nat.Coprime (p ^ e) y := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
    have hcop_pe1 : Nat.Coprime (p ^ (e + 1)) y := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left (e + 1)
    have hdx : x.divisors.card = (e + 1) * y.divisors.card := by
      rw [← hxy, hcop_pe.card_divisors_mul, Nat.divisors_prime_pow hp, card_map, card_range]
    have hdy_pos : (0 : ℝ) < (y.divisors.card : ℝ) := by
      exact_mod_cast card_pos.mpr (Nat.nonempty_divisors.mpr hy0)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hpε_pos : (0 : ℝ) < (p : ℝ) ^ ε := Real.rpow_pos_of_pos hp_pos ε
    have hxε_pos : (0 : ℝ) < (x : ℝ) ^ ε := Real.rpow_pos_of_pos hx_pos ε
    constructor
    · -- Compare p * x with x
      have hpx_ge1 : 1 ≤ p * x := Nat.mul_pos hp.pos (by omega)
      have hpx_eq : p * x = p ^ (e + 1) * y := by rw [← hxy, pow_succ']; ring
      have hdpx : (p * x).divisors.card = (e + 2) * y.divisors.card := by
        rw [hpx_eq, hcop_pe1.card_divisors_mul, Nat.divisors_prime_pow hp, card_map, card_range]
      have hle := hmax (p * x) hpx_ge1
      rw [hdpx, hdx, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Real.mul_rpow hp_pos.le hx_pos.le] at hle
      have h1 : (((e + 2 : ℕ) : ℝ) * (y.divisors.card : ℝ)) / ((p : ℝ) ^ ε * (x : ℝ) ^ ε) ≤
          (((e + 1 : ℕ) : ℝ) * (y.divisors.card : ℝ)) / (x : ℝ) ^ ε := hle
      have h2 : ((e + 2 : ℕ) : ℝ) / (p : ℝ) ^ ε ≤ ((e + 1 : ℕ) : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right h1 (div_pos hxε_pos hdy_pos).le
        have hlhs : ((((e + 2 : ℕ) : ℝ) * (y.divisors.card : ℝ)) / ((p : ℝ) ^ ε * (x : ℝ) ^ ε)) *
            ((x : ℝ) ^ ε / (y.divisors.card : ℝ)) = ((e + 2 : ℕ) : ℝ) / (p : ℝ) ^ ε := by
          field_simp [hpε_pos.ne', hxε_pos.ne', hdy_pos.ne']
        have hrhs : ((((e + 1 : ℕ) : ℝ) * (y.divisors.card : ℝ)) / (x : ℝ) ^ ε) *
            ((x : ℝ) ^ ε / (y.divisors.card : ℝ)) = ((e + 1 : ℕ) : ℝ) := by
          field_simp [hxε_pos.ne', hdy_pos.ne']
        linarith
      rw [div_le_iff₀ hpε_pos] at h2
      rw [div_le_iff₀ (by positivity)]
      push_cast at h2 ⊢
      linarith
    · -- Compare x / p with x when 1 ≤ e
      intro he1
      have hcop_em1 : Nat.Coprime (p ^ (e - 1)) y :=
        (hp.coprime_iff_not_dvd.mpr hndvd).pow_left (e - 1)
      let x' := p ^ (e - 1) * y
      have hx'_mul : p * x' = x := by
        dsimp [x']
        rw [← hxy, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel he1]
      have hx'_ge1 : 1 ≤ x' := Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pos_of_ne_zero hy0)
      have hx'_pos : (0 : ℝ) < (x' : ℝ) := by exact_mod_cast (show 0 < x' by omega)
      have hx'ε_pos : (0 : ℝ) < (x' : ℝ) ^ ε := Real.rpow_pos_of_pos hx'_pos ε
      have hdx' : x'.divisors.card = e * y.divisors.card := by
        dsimp [x']
        rw [hcop_em1.card_divisors_mul, Nat.divisors_prime_pow hp, card_map, card_range,
          Nat.sub_add_cancel he1]
      have hle := hmax x' hx'_ge1
      rw [hdx', hdx, ← hx'_mul] at hle
      rw [Nat.cast_mul e, Nat.cast_mul (e + 1), Nat.cast_mul p x',
        Real.mul_rpow hp_pos.le hx'_pos.le] at hle
      have h1 : ((e : ℝ) * (y.divisors.card : ℝ)) / (x' : ℝ) ^ ε ≤
          (((e + 1 : ℕ) : ℝ) * (y.divisors.card : ℝ)) / ((p : ℝ) ^ ε * (x' : ℝ) ^ ε) := hle
      have h2 : (e : ℝ) ≤ ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ ε := by
        have hmul := mul_le_mul_of_nonneg_right h1 (div_pos hx'ε_pos hdy_pos).le
        have hlhs : (((e : ℝ) * (y.divisors.card : ℝ)) / (x' : ℝ) ^ ε) *
            ((x' : ℝ) ^ ε / (y.divisors.card : ℝ)) = (e : ℝ) := by
          field_simp [hx'ε_pos.ne', hdy_pos.ne']
        have hrhs : ((((e + 1 : ℕ) : ℝ) * (y.divisors.card : ℝ)) / ((p : ℝ) ^ ε * (x' : ℝ) ^ ε)) *
            ((x' : ℝ) ^ ε / (y.divisors.card : ℝ)) = ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ ε := by
          field_simp [hpε_pos.ne', hx'ε_pos.ne', hdy_pos.ne']
        linarith
      rw [le_div_iff₀ hpε_pos] at h2
      have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
      rw [le_div_iff₀ he_pos]
      push_cast at h2 ⊢
      linarith
  -- Whenever two maximizers differ at a prime p, their exponents differ by 1 and p^ε = (a+1)/a
  have hdiff : ∀ {p : ℕ}, p.Prime → m.factorization p ≠ n.factorization p →
      (n.factorization p = m.factorization p + 1 ∨ m.factorization p = n.factorization p + 1) ∧
      ∃ a : ℕ, 0 < a ∧ (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) := by
    intro p hp hne
    have hm_loc := hlocal hm hmax_m hp
    have hn_loc := hlocal hn hmax_n hp
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have he2_ge1 : 1 ≤ n.factorization p := by omega
      have hlo : ((m.factorization p : ℝ) + 2) / ((m.factorization p : ℝ) + 1) ≤ (p : ℝ) ^ ε := hm_loc.1
      have hhi : (p : ℝ) ^ ε ≤ ((n.factorization p : ℝ) + 1) / (n.factorization p : ℝ) := hn_loc.2 he2_ge1
      have hstep : ((n.factorization p : ℝ) + 1) / (n.factorization p : ℝ) ≤
          ((m.factorization p : ℝ) + 2) / ((m.factorization p : ℝ) + 1) := by
        have hm1_pos : (0 : ℝ) < (m.factorization p : ℝ) + 1 := by positivity
        have hn_pos : (0 : ℝ) < (n.factorization p : ℝ) := by exact_mod_cast (show 0 < n.factorization p by omega)
        have hle_R : (m.factorization p : ℝ) + 1 ≤ (n.factorization p : ℝ) := by exact_mod_cast hlt
        rw [div_le_div_iff₀ hn_pos hm1_pos]
        nlinarith
      have hpeq : (p : ℝ) ^ ε = ((m.factorization p : ℝ) + 2) / ((m.factorization p : ℝ) + 1) := by
        linarith
      have hfrac_eq : ((n.factorization p : ℝ) + 1) / (n.factorization p : ℝ) =
          ((m.factorization p : ℝ) + 2) / ((m.factorization p : ℝ) + 1) := by linarith
      have hm1_pos : (0 : ℝ) < (m.factorization p : ℝ) + 1 := by positivity
      have hn_pos : (0 : ℝ) < (n.factorization p : ℝ) := by exact_mod_cast (show 0 < n.factorization p by omega)
      have hcross := (div_eq_div_iff hn_pos.ne' hm1_pos.ne').mp hfrac_eq
      have heq_R : (n.factorization p : ℝ) = (m.factorization p : ℝ) + 1 := by nlinarith
      have heq : n.factorization p = m.factorization p + 1 := by exact_mod_cast heq_R
      refine ⟨Or.inl heq, m.factorization p + 1, by omega, ?_⟩
      rw [hpeq]; push_cast; ring
    · have he1_ge1 : 1 ≤ m.factorization p := by omega
      have hlo : ((n.factorization p : ℝ) + 2) / ((n.factorization p : ℝ) + 1) ≤ (p : ℝ) ^ ε := hn_loc.1
      have hhi : (p : ℝ) ^ ε ≤ ((m.factorization p : ℝ) + 1) / (m.factorization p : ℝ) := hm_loc.2 he1_ge1
      have hstep : ((m.factorization p : ℝ) + 1) / (m.factorization p : ℝ) ≤
          ((n.factorization p : ℝ) + 2) / ((n.factorization p : ℝ) + 1) := by
        have hn1_pos : (0 : ℝ) < (n.factorization p : ℝ) + 1 := by positivity
        have hm_pos : (0 : ℝ) < (m.factorization p : ℝ) := by exact_mod_cast (show 0 < m.factorization p by omega)
        have hle_R : (n.factorization p : ℝ) + 1 ≤ (m.factorization p : ℝ) := by exact_mod_cast hgt
        rw [div_le_div_iff₀ hm_pos hn1_pos]
        nlinarith
      have hpeq : (p : ℝ) ^ ε = ((n.factorization p : ℝ) + 2) / ((n.factorization p : ℝ) + 1) := by
        linarith
      have hfrac_eq : ((m.factorization p : ℝ) + 1) / (m.factorization p : ℝ) =
          ((n.factorization p : ℝ) + 2) / ((n.factorization p : ℝ) + 1) := by linarith
      have hn1_pos : (0 : ℝ) < (n.factorization p : ℝ) + 1 := by positivity
      have hm_pos : (0 : ℝ) < (m.factorization p : ℝ) := by exact_mod_cast (show 0 < m.factorization p by omega)
      have hcross := (div_eq_div_iff hm_pos.ne' hn1_pos.ne').mp hfrac_eq
      have heq_R : (m.factorization p : ℝ) = (n.factorization p : ℝ) + 1 := by nlinarith
      have heq : m.factorization p = n.factorization p + 1 := by exact_mod_cast heq_R
      refine ⟨Or.inr heq, n.factorization p + 1, by omega, ?_⟩
      rw [hpeq]; push_cast; ring
  let D := (m.primeFactors ∪ n.primeFactors).filter fun p => m.factorization p ≠ n.factorization p
  have hD_prime : ∀ p ∈ D, p.Prime := by
    intro p hp
    rcases mem_union.mp (mem_filter.mp hp).1 with h | h
    · exact (Nat.mem_primeFactors.mp h).1
    · exact (Nat.mem_primeFactors.mp h).1
  have hD_nonempty : D.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hfeq : m.factorization = n.factorization := by
      ext p
      by_contra hne
      have hmem : p ∈ m.primeFactors ∪ n.primeFactors := by
        by_cases hm_p : m.factorization p = 0
        · have hn_p : n.factorization p ≠ 0 := by omega
          exact mem_union_right _ (Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hn_p |> fun h => by
              rwa [Nat.support_factorization] at h),
              Nat.dvd_of_factorization_pos hn_p, hn0⟩)
        · exact mem_union_left _ (Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hm_p |> fun h => by
              rwa [Nat.support_factorization] at h),
              Nat.dvd_of_factorization_pos hm_p, hm0⟩)
      have : p ∈ D := mem_filter.mpr ⟨hmem, hne⟩
      rw [hemp] at this
      exact notMem_empty p this
    have heq : m = n := Nat.factorization_inj hm0 hn0 hfeq
    omega
  by_cases hcard : 1 < D.card
  · right
    obtain ⟨p, hpD, q, hqD, hpq⟩ := one_lt_card.mp hcard
    have hp := hD_prime p hpD
    have hq := hD_prime q hqD
    obtain ⟨_, a, ha, hpa⟩ := hdiff hp (mem_filter.mp hpD).2
    obtain ⟨_, b, hb, hqb⟩ := hdiff hq (mem_filter.mp hqD).2
    exact ⟨p, q, a, b, hp, hq, hpq, ha, hb, hpa, hqb⟩
  · left
    have hcard1 : D.card = 1 := by
      have := card_pos.mpr hD_nonempty
      omega
    obtain ⟨p, hpD⟩ := card_eq_one.mp hcard1
    have hp_in : p ∈ D := by rw [hpD]; exact mem_singleton_self p
    have hp := hD_prime p hp_in
    have hp_ne := (mem_filter.mp hp_in).2
    have hother : ∀ q, q ≠ p → m.factorization q = n.factorization q := by
      intro q hqp
      by_contra hne
      have hmem : q ∈ m.primeFactors ∪ n.primeFactors := by
        by_cases hmq : m.factorization q = 0
        · have hnq : n.factorization q ≠ 0 := by omega
          exact mem_union_right _ (by
            have h1 : q ∈ n.factorization.support := Finsupp.mem_support_iff.mpr hnq
            rwa [Nat.support_factorization] at h1)
        · exact mem_union_left _ (by
            have h1 : q ∈ m.factorization.support := Finsupp.mem_support_iff.mpr hmq
            rwa [Nat.support_factorization] at h1)
      have hqD : q ∈ D := mem_filter.mpr ⟨hmem, hne⟩
      rw [hpD] at hqD
      exact hqp (mem_singleton.mp hqD)
    rcases (hdiff hp hp_ne).1 with hinc | hdec
    · refine ⟨p, hp, ?_⟩
      apply Nat.factorization_inj hn0 (Nat.mul_ne_zero hp.ne_zero hm0)
      ext q
      rw [Nat.factorization_mul hp.ne_zero hm0, Finsupp.add_apply, hp.factorization]
      by_cases hqp : q = p
      · subst hqp; simp [hinc]; omega
      · rw [Finsupp.single_eq_of_ne hqp, zero_add, hother q hqp]
    · exfalso
      have hmeq : m = p * n := by
        apply Nat.factorization_inj hm0 (Nat.mul_ne_zero hp.ne_zero hn0)
        ext q
        rw [Nat.factorization_mul hp.ne_zero hn0, Finsupp.add_apply, hp.factorization]
        by_cases hqp : q = p
        · subst hqp; simp [hdec]; omega
        · rw [Finsupp.single_eq_of_ne hqp, zero_add, hother q hqp]
      have hp2 := hp.two_le
      nlinarith


theorem ratio_antitone {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : (((b : ℝ) + 1) / b) ≤ (((a : ℝ) + 1) / a) := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℝ) := by exact_mod_cast lt_of_lt_of_le ha hab
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ hb' ha']
  linarith

theorem threshold_bounds {N A p a : ℕ} {ε : ℝ} (hN : 0 < N) (hp : p.Prime)
    (ha : 0 < a) (he : 1 / (N : ℝ) ≤ ε) (ht : (p : ℝ)^ε = (((a : ℝ) + 1) / a))
    (hend : (A+2)^N < 2*(A+1)^N) :
    a ≤ A ∧ p ≤ (a+1)^N / a^N := by
  have hmono := Real.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ p by exact_mod_cast hp.one_lt.le) he
  rw [ht, one_div] at hmono
  have hm := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hmono N
  rw [Real.rpow_inv_natCast_pow (by positivity) hN.ne'] at hm
  constructor
  · by_contra! hh
    have hR := pow_le_pow_left₀ (show 0 ≤ (((a : ℝ) + 1) / a) by positivity)
      (ratio_antitone (a := A+1) (by omega) hh) N
    have H := (show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le).trans (hm.trans hR)
    simp only [div_pow, Nat.cast_add, Nat.cast_one] at H
    rw [le_div_iff₀ (by positivity)] at H
    have bad : (A+1+1)^N < 2*(A+1)^N := hend
    exact (not_lt_of_ge H) (by exact_mod_cast bad)
  · apply (Nat.le_div_iff_mul_le (Nat.pow_pos ha)).mpr
    rw [div_pow, le_div_iff₀ (by positivity)] at hm
    exact_mod_cast hm

theorem compare_powers {a b p q u v : ℕ} {ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (he : 0 < ε)
    (hp : (p : ℝ)^ε = (((a : ℝ) + 1) / a)) (hq : (q : ℝ)^ε = (((b : ℝ) + 1) / b))
    (h : (a+1)^u * b^v < a^u * (b+1)^v) : p^u < q^v := by
  have hr : ((((a : ℝ) + 1) / a))^u < ((((b : ℝ) + 1) / b))^v := by
    rw [div_pow, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [mul_comm (((b : ℝ)+1)^v)]
    exact_mod_cast h
  have swap (x k : ℕ) : ((x^k : ℕ) : ℝ)^ε = ((x : ℝ)^ε)^k := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ x) k ε,
      ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ x) ε k, mul_comm]
  have hcast : ((p^u : ℕ) : ℝ) < ((q^v : ℕ) : ℝ) :=
    (Real.rpow_lt_rpow_iff (by positivity) (by positivity) he).mp
      (by rw [swap, swap, hp, hq]; exact hr)
  exact_mod_cast hcast

theorem table_excludes {a b p q L : ℕ} {ε : ℝ}
    (tab : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (valid : tab.all (fun (b',p',k,u,v,w,z) => decide (
      (a+1)^u * b'^v < a^u * (b'+1)^v ∧ k^v < p'^u ∧
      (b'+1)^z * a^w < b'^z * (a+1)^w ∧ p'^w < (k+1)^z)) = true)
    (covers : ∀ i : Fin a, 0 < i.val → ∀ j : Fin (L+1), j.val.Prime →
      tab.any (fun s => s.1 == i.val && s.2.1 == j.val) = true)
    (hba : b < a) (hb : 0 < b) (hp : p.Prime) (hpL : p ≤ L) (he : 0 < ε)
    (htp : (p : ℝ)^ε = ((a : ℝ)+1)/a) (htq : (q : ℝ)^ε = ((b : ℝ)+1)/b) : False := by
  obtain ⟨⟨bb,pp,k,u,v,w,z⟩, hm, hi⟩ := List.any_eq_true.mp
    (covers ⟨b,hba⟩ hb ⟨p,by omega⟩ hp)
  simp only [Bool.and_eq_true, beq_iff_eq] at hi
  obtain ⟨rfl,rfl⟩ := hi
  have H := of_decide_eq_true ((List.all_eq_true.mp valid) _ hm)
  have ha := lt_trans hb hba
  have low := H.2.1.trans (compare_powers ha hb he htp htq H.1)
  have high := (compare_powers hb ha he htq htp H.2.2.1).trans H.2.2.2
  have lo : k < q := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h _)) low
  have hi : q < k+1 := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h _)) high
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem ordered_separation {a b p q : ℕ} {ε : ℝ}
    (hp : p.Prime) (hb : 0 < b) (hba : b < a)
    (heps : 1/(16 : ℝ) ≤ ε)
    (htp : (p:ℝ)^ε = ((a:ℝ)+1)/a) (htq : (q:ℝ)^ε = ((b:ℝ)+1)/b) : False := by
  have he : 0 < ε := lt_of_lt_of_le (by norm_num) heps
  have ha : 0 < a := by omega
  have hA := threshold_bounds (N:=16) (A:=22) (by decide) hp ha
    (by simpa only [Nat.cast_ofNat] using heps) htp (by decide)
  obtain ⟨hau,hpL⟩ := hA
  have hal : 2 ≤ a := by omega
  interval_cases a
  · exact table_excludes (L := 656) [
      (1,2,3,5,3,7,4),
      (1,3,6,5,3,7,4),
      (1,5,15,17,10,12,7),
      (1,7,27,17,10,53,31),
      (1,11,60,41,24,12,7),
      (1,13,80,94,55,53,31),
      (1,17,126,41,24,53,31),
      (1,19,153,94,55,53,31),
      (1,23,212,94,55,53,31),
      (1,29,316,200,117,53,31),
      (1,31,354,147,86,53,31),
      (1,37,479,147,86,53,31),
      (1,41,571,147,86,53,31),
      (1,43,620,306,179,53,31),
      (1,47,721,147,86,359,210),
      (1,53,886,200,117,359,210),
      (1,59,1064,200,117,359,210),
      (1,61,1127,253,148,359,210),
      (1,67,1323,253,148,359,210),
      (1,71,1461,253,148,359,210),
      (1,73,1532,253,148,359,210),
      (1,79,1753,200,117,665,389),
      (1,83,1908,253,148,359,210),
      (1,89,2150,306,179,359,210),
      (1,97,2491,306,179,359,210),
      (1,101,2669,306,179,359,210),
      (1,103,2760,306,179,359,210),
      (1,107,2946,971,568,359,210),
      (1,109,3040,253,148,665,389),
      (1,113,3234,971,568,359,210),
      (1,127,3948,306,179,665,389),
      (1,131,4163,306,179,665,389),
      (1,137,4495,971,568,359,210),
      (1,139,4607,306,179,665,389),
      (1,149,5189,2966,1735,359,210),
      (1,151,5308,306,179,665,389),
      (1,157,5674,971,568,359,210),
      (1,163,6050,2301,1346,359,210),
      (1,167,6306,2301,1346,359,210),
      (1,173,6698,971,568,359,210),
      (1,179,7100,971,568,359,210),
      (1,181,7236,971,568,359,210),
      (1,191,7933,971,568,359,210),
      (1,193,8075,306,179,665,389),
      (1,197,8364,4296,2513,359,210),
      (1,199,8509,306,179,665,389),
      (1,211,9405,971,568,665,389),
      (1,223,10338,971,568,665,389),
      (1,227,10657,971,568,665,389),
      (1,229,10818,971,568,665,389),
      (1,233,11143,971,568,665,389),
      (1,239,11638,971,568,665,389),
      (1,241,11805,971,568,665,389),
      (1,251,12655,1636,957,665,389),
      (1,257,13176,971,568,665,389),
      (1,263,13706,971,568,665,389),
      (1,269,14245,971,568,665,389),
      (1,271,14427,971,568,665,389),
      (1,277,14977,971,568,665,389),
      (1,281,15349,971,568,665,389),
      (1,283,15536,971,568,665,389),
      (1,293,16486,971,568,665,389),
      (1,307,17856,1636,957,665,389),
      (1,311,18255,971,568,665,389),
      (1,313,18457,14271,8348,665,389),
      (1,317,18862,5626,3291,665,389),
      (1,331,20308,1636,957,665,389),
      (1,337,20941,971,568,665,389),
      (1,347,22015,2966,1735,665,389),
      (1,349,22232,1636,957,665,389),
      (1,353,22669,971,568,665,389),
      (1,359,23332,1636,957,665,389),
      (1,367,24228,1636,957,665,389),
      (1,373,24909,1636,957,665,389),
      (1,379,25598,1636,957,665,389),
      (1,383,26061,971,568,16266,9515),
      (1,389,26763,971,568,665,389),
      (1,397,27711,1636,957,665,389),
      (1,401,28190,1636,957,665,389),
      (1,409,29158,971,568,665,389),
      (1,419,30388,4296,2513,665,389),
      (1,421,30636,1636,957,665,389),
      (1,431,31891,9616,5625,665,389),
      (1,433,32144,2301,1346,665,389),
      (1,439,32909,1636,957,665,389),
      (1,443,33423,971,568,665,389),
      (1,449,34201,2301,1346,665,389),
      (1,457,35249,1636,957,665,389),
      (1,461,35778,1636,957,665,389),
      (1,463,36044,1636,957,665,389),
      (1,467,36578,1636,957,665,389),
      (1,479,38200,10281,6014,665,389),
      (1,487,39297,4961,2902,665,389),
      (1,491,39850,2301,1346,665,389),
      (1,499,40966,1636,957,665,389),
      (1,503,41529,1636,957,665,389),
      (1,509,42380,2966,1735,665,389),
      (1,521,44102,2301,1346,665,389),
      (1,523,44392,2301,1346,665,389),
      (1,541,47036,6291,3680,665,389),
      (1,547,47931,2966,1735,665,389),
      (1,557,49439,8286,4847,665,389),
      (1,563,50352,1636,957,16266,9515),
      (1,569,51273,1636,957,665,389),
      (1,571,51582,4296,2513,665,389),
      (1,577,52512,3631,2124,665,389),
      (1,587,54077,2301,1346,665,389),
      (1,593,55026,10946,6403,665,389),
      (1,599,55981,4961,2902,665,389),
      (1,601,56301,6291,3680,665,389),
      (1,607,57265,3631,2124,665,389),
      (1,613,58236,2966,1735,665,389),
      (1,617,58887,2301,1346,665,389),
      (1,619,59214,4296,2513,665,389),
      (1,631,61190,6291,3680,665,389),
      (1,641,62857,4961,2902,665,389),
      (1,643,63192,2301,1346,16266,9515),
      (1,647,63866,3631,2124,665,389),
      (1,653,64882,5626,3291,665,389)] (by decide +kernel) (by decide +kernel) hba hb hp hpL he htp htq
  · exact table_excludes (L := 99) [
      (1,2,5,7,3,5,2),
      (2,2,2,4,3,3,2),
      (1,3,14,53,22,17,7),
      (2,3,4,4,3,10,7),
      (1,5,48,53,22,29,12),
      (2,5,9,7,5,10,7),
      (1,7,108,53,22,94,39),
      (2,7,15,7,5,17,12),
      (1,11,322,53,22,306,127),
      (2,11,29,31,22,17,12),
      (1,13,483,665,276,147,61),
      (2,13,37,31,22,17,12),
      (1,17,921,53,22,306,127),
      (2,17,54,31,22,24,17),
      (1,19,1205,359,149,200,83),
      (2,19,63,31,22,24,17),
      (1,23,1909,359,149,306,127),
      (2,23,83,210,149,24,17),
      (1,29,3338,359,149,306,127),
      (2,29,115,210,149,55,39),
      (1,31,3920,665,276,306,127),
      (2,31,126,31,22,55,39),
      (1,37,6004,665,276,306,127),
      (2,37,162,31,22,55,39),
      (1,41,7689,665,276,306,127),
      (2,41,187,31,22,86,61),
      (1,43,8624,665,276,306,127),
      (2,43,200,31,22,86,61),
      (1,47,10685,665,276,971,403),
      (2,47,227,31,22,86,61),
      (1,53,14272,665,276,1636,679),
      (2,53,269,210,149,86,61),
      (1,59,18481,665,276,971,403),
      (2,59,313,210,149,86,61),
      (1,61,20026,665,276,2966,1231),
      (2,61,328,210,149,86,61),
      (1,67,25106,665,276,1636,679),
      (2,67,374,31,22,148,105),
      (1,71,28870,665,276,6956,2887),
      (2,71,406,31,22,148,105),
      (1,73,30869,665,276,2301,955),
      (2,73,422,31,22,179,127),
      (1,79,37340,665,276,3631,1507),
      (2,79,472,210,149,148,105),
      (1,83,42059,665,276,4961,2059),
      (2,83,506,31,22,148,105),
      (1,89,49762,665,276,2966,1231),
      (2,89,559,210,149,117,83),
      (1,97,61230,665,276,5626,2335),
      (2,97,631,210,149,117,83)] (by decide +kernel) (by decide +kernel) hba hb hp hpL he htp htq
  · exact table_excludes (L := 35) [
      (1,2,8,31,10,19,6),
      (2,2,3,5,3,11,6),
      (3,2,2,5,4,3,2),
      (1,3,30,31,10,25,8),
      (2,3,7,9,5,11,6),
      (3,3,4,9,7,4,3),
      (1,5,148,59,19,87,28),
      (2,5,18,9,5,20,11),
      (3,5,7,5,4,31,24),
      (1,7,421,205,66,146,47),
      (2,7,34,29,16,20,11),
      (3,7,12,9,7,13,10),
      (1,11,1717,497,160,146,47),
      (2,11,78,129,71,20,11),
      (3,11,22,107,83,13,10),
      (1,13,2885,497,160,789,254),
      (2,13,105,49,27,149,82),
      (3,13,27,9,7,22,17),
      (1,17,6639,643,207,789,254),
      (2,17,172,129,71,20,11),
      (3,17,38,9,7,31,24),
      (1,19,9379,643,207,789,254),
      (2,19,210,89,49,149,82),
      (3,19,44,9,7,31,24),
      (1,23,16979,4647,1496,789,254),
      (2,23,298,278,153,149,82),
      (3,23,56,9,7,156,121),
      (1,29,34883,643,207,2718,875),
      (2,29,454,278,153,149,82),
      (3,29,76,58,45,49,38),
      (1,31,42913,4647,1496,2075,668),
      (2,31,512,109,60,149,82),
      (3,31,83,58,45,49,38)] (by decide +kernel) (by decide +kernel) hba hb hp hpL he htp htq
  · exact table_excludes (L := 18) [
      (1,2,13,15,4,118,31),
      (2,2,4,11,5,9,4),
      (3,2,2,3,2,19,12),
      (4,2,2,6,5,3,2),
      (1,3,65,19,5,61,16),
      (2,3,11,11,5,9,4),
      (3,3,5,3,2,8,5),
      (4,3,3,6,5,5,4),
      (1,5,454,441,116,289,76),
      (2,5,35,20,9,69,31),
      (3,5,12,11,7,19,12),
      (4,5,7,11,9,5,4),
      (1,7,1632,441,116,403,106),
      (2,7,75,20,9,89,40),
      (3,7,21,11,7,19,12),
      (4,7,10,6,5,16,13),
      (1,11,9102,1285,338,422,111),
      (2,11,206,20,9,1023,460),
      (3,11,43,11,7,101,64),
      (4,11,18,11,9,27,22),
      (1,13,17177,863,227,9801,2578),
      (2,13,300,149,67,89,40),
      (3,13,57,41,26,30,19),
      (4,13,23,82,67,16,13),
      (1,17,47632,3836,1009,2129,560),
      (2,17,545,19577,8803,109,49),
      (3,17,87,41,26,30,19),
      (4,17,32,82,67,16,13)] (by decide +kernel) (by decide +kernel) hba hb hp hpL he htp htq
  · exact table_excludes (L := 11) [
      (1,2,22,58,13,9,2),
      (2,2,6,13,5,8,3),
      (3,2,3,5,3,15,8),
      (4,2,2,4,3,3,2),
      (5,2,2,7,6,3,2),
      (1,3,139,274,61,661,147),
      (2,3,17,13,5,121,46),
      (3,3,7,9,5,15,8),
      (4,3,4,4,3,16,11),
      (5,3,3,7,6,5,4),
      (1,5,1389,598,133,661,147),
      (2,5,68,21,8,121,46),
      (3,5,20,41,22,15,8),
      (4,5,10,13,9,16,11),
      (5,5,6,7,6,6,5),
      (1,7,6310,7181,1597,661,147),
      (2,7,167,192,73,50,19),
      (3,7,37,13,7,28,15),
      (4,7,16,10,7,16,11),
      (5,7,9,7,6,84,71),
      (1,11,48159,7181,1597,3269,727),
      (2,11,548,192,73,121,46),
      (3,11,87,41,22,28,15),
      (4,11,32,55,38,16,11),
      (5,11,17,13,11,6,5)] (by decide +kernel) (by decide +kernel) hba hb hp hpL he htp htq
  · exact table_excludes (L := 8) [
      (1,2,36,57,11,26,5),
      (2,2,8,85,28,19,6),
      (3,2,4,15,7,9,4),
      (4,2,3,5,3,7,4),
      (5,2,2,4,3,3,2),
      (6,2,2,8,7,3,2),
      (1,3,299,109,21,244,47),
      (2,3,28,85,28,49,16),
      (3,3,10,15,7,13,6),
      (4,3,6,5,3,7,4),
      (5,3,4,4,3,7,5),
      (6,3,3,8,7,5,4),
      (1,5,4248,680,131,2964,571),
      (2,5,132,85,28,79,26),
      (3,5,32,28,13,13,6),
      (4,5,14,5,3,37,22),
      (5,5,9,157,115,7,5),
      (6,5,6,8,7,6,5),
      (1,7,24367,1822,351,2964,571),
      (2,7,368,167,55,82,27),
      (3,7,66,28,13,41,19),
      (4,7,25,5,3,77,46),
      (5,7,14,15,11,11,8),
      (6,7,9,8,7,7,6)] (by decide +kernel) (by decide +kernel) hba hb hp hpL he htp htq
  · exact table_excludes (L := 6) [
      (1,2,59,153,26,53,9),
      (2,2,10,10,3,31,9),
      (3,2,5,7,3,5,2),
      (4,2,3,5,3,19,10),
      (5,2,2,3,2,11,7),
      (6,2,2,5,4,3,2),
      (7,2,2,9,8,3,2),
      (1,3,642,153,26,206,35),
      (2,3,43,24,7,31,9),
      (3,3,14,17,7,22,9),
      (4,3,8,53,28,19,10),
      (5,3,5,3,2,8,5),
      (6,3,4,9,7,4,3),
      (7,3,3,9,8,5,4),
      (1,5,12983,1483,252,665,113),
      (2,5,254,117,34,210,61),
      (3,5,50,39,16,149,61),
      (4,5,21,53,28,19,10),
      (5,5,12,17,11,11,7),
      (6,5,8,13,10,4,3),
      (7,5,6,9,8,6,5)] (by decide +kernel) (by decide +kernel) hba hb hp hpL he htp htq
  · exact table_excludes (L := 5) [
      (1,2,95,46,7,79,12),
      (2,2,14,23,6,27,7),
      (3,2,6,8,3,11,4),
      (4,2,4,19,9,9,4),
      (5,2,3,5,3,7,4),
      (6,2,2,4,3,3,2),
      (7,2,2,5,4,3,2),
      (8,2,2,10,9,3,2),
      (1,3,1376,546,83,2671,406),
      (2,3,68,50,13,77,20),
      (3,3,20,30,11,11,4),
      (4,3,10,19,9,13,6),
      (5,3,6,5,3,7,4),
      (6,3,4,4,3,41,28),
      (7,3,4,19,15,4,3),
      (8,3,3,10,9,5,4),
      (1,5,39663,2421,368,2671,406),
      (2,5,489,177,46,127,33),
      (3,5,81,314,115,41,15),
      (4,5,30,36,17,17,8),
      (5,5,16,19,11,7,4),
      (6,5,10,13,9,22,15),
      (7,5,7,5,4,9,7),
      (8,5,6,19,17,6,5)] (by decide +kernel) (by decide +kernel) hba hb hp hpL he htp htq
  · exact table_excludes (L := 4) [
      (1,2,154,189,26,80,11),
      (2,2,19,17,4,30,7),
      (3,2,8,166,55,19,6),
      (4,2,5,7,3,5,2),
      (5,2,3,5,3,23,12),
      (6,2,3,8,5,5,3),
      (7,2,2,4,3,3,2),
      (8,2,2,6,5,3,2),
      (9,2,2,11,10,3,2),
      (1,3,2950,2109,290,3549,488),
      (2,3,107,268,63,98,23),
      (3,3,27,166,55,94,31),
      (4,3,13,103,44,12,5),
      (5,3,8,19,10,23,12),
      (6,3,5,3,2,13,8),
      (7,3,4,4,3,10,7),
      (8,3,3,6,5,5,4),
      (9,3,3,11,10,5,4)] (by decide +kernel) (by decide +kernel) hba hb hp hpL he htp htq
  · exact table_excludes (L := 4) [
      (1,2,250,470,59,239,30),
      (2,2,25,79,17,14,3),
      (3,2,9,13,4,43,13),
      (4,2,5,5,2,18,7),
      (5,2,4,23,11,9,4),
      (6,2,3,5,3,9,5),
      (7,2,2,3,2,11,7),
      (8,2,2,4,3,3,2),
      (9,2,2,6,5,3,2),
      (10,2,2,12,11,3,2),
      (1,3,6321,470,59,1179,148),
      (2,3,167,205,44,233,50),
      (3,3,37,33,10,43,13),
      (4,3,16,23,9,18,7),
      (5,3,9,23,11,153,73),
      (6,3,7,62,35,9,5),
      (7,3,5,3,2,8,5),
      (8,3,4,4,3,7,5),
      (9,3,3,6,5,5,4),
      (10,3,3,12,11,5,4)] (by decide +kernel) (by decide +kernel) hba hb hp hpL he htp htq
  · exact table_excludes (L := 3) [
      (1,2,404,355,41,433,50),
      (2,2,33,81,16,61,12),
      (3,2,12,61,17,11,3),
      (4,2,6,8,3,14,5),
      (5,2,4,9,4,16,7),
      (6,2,3,5,3,27,14),
      (7,2,3,5,3,7,4),
      (8,2,2,4,3,3,2),
      (9,2,2,5,4,3,2),
      (10,2,2,7,6,3,2),
      (11,2,2,13,12,3,2),
      (1,3,13543,1654,191,1247,144),
      (2,3,261,233,46,76,15),
      (3,3,51,43,12,133,37),
      (4,3,21,25,9,14,5),
      (5,3,12,25,11,7,3),
      (6,3,8,19,10,27,14),
      (7,3,6,5,3,7,4),
      (8,3,5,22,15,3,2),
      (9,3,4,9,7,4,3),
      (10,3,3,7,6,5,4),
      (11,3,3,13,12,5,4)] (by decide +kernel) (by decide +kernel) hba hb hp hpL he htp htq
  · exact table_excludes (L := 3) [
      (1,2,654,2198,235,290,31),
      (2,2,44,71,13,104,19),
      (3,2,14,23,6,35,9),
      (4,2,8,274,91,19,6),
      (5,2,5,7,3,5,2),
      (6,2,4,27,13,9,4),
      (7,2,3,5,3,11,6),
      (8,2,3,27,17,5,3),
      (9,2,2,4,3,3,2),
      (10,2,2,5,4,3,2),
      (11,2,2,7,6,3,2),
      (12,2,2,14,13,3,2),
      (1,3,29014,4237,453,2039,218),
      (2,3,407,93,17,383,70),
      (3,3,71,163,42,35,9),
      (4,3,27,274,91,94,31),
      (5,3,14,17,7,32,13),
      (6,3,9,27,13,23,11),
      (7,3,7,9,5,11,6),
      (8,3,5,3,2,8,5),
      (9,3,4,4,3,10,7),
      (10,3,4,9,7,4,3),
      (11,3,3,7,6,5,4),
      (12,3,3,14,13,5,4)] (by decide +kernel) (by decide +kernel) hba hb hp hpL he htp htq
  · exact table_excludes (L := 3) [
      (1,2,1057,432,43,643,64),
      (2,2,58,47,8,100,17),
      (3,2,17,25,6,221,53),
      (4,2,9,16,5,13,4),
      (5,2,6,13,5,8,3),
      (6,2,4,11,5,9,4),
      (7,2,3,5,3,31,16),
      (8,2,3,5,3,7,4),
      (9,2,2,3,2,11,7),
      (10,2,2,4,3,3,2),
      (11,2,2,5,4,3,2),
      (12,2,2,8,7,3,2),
      (13,2,2,15,14,3,2),
      (1,3,62154,15291,1522,4953,493),
      (2,3,636,429,73,335,57),
      (3,3,97,25,6,121,29),
      (4,3,34,29,9,55,17),
      (5,3,18,29,11,8,3),
      (6,3,11,11,5,9,4),
      (7,3,8,19,10,31,16),
      (8,3,6,5,3,7,4),
      (9,3,5,3,2,8,5),
      (10,3,4,4,3,7,5),
      (11,3,3,5,4,82,65),
      (12,3,3,8,7,5,4),
      (13,3,3,15,14,5,4)] (by decide +kernel) (by decide +kernel) hba hb hp hpL he htp htq
  · exact table_excludes (L := 2) [
      (1,2,1710,537,50,827,77),
      (2,2,77,69,11,289,46),
      (3,2,21,22,5,107,24),
      (4,2,10,10,3,83,24),
      (5,2,7,31,11,17,6),
      (6,2,5,7,3,5,2),
      (7,2,4,31,15,9,4),
      (8,2,3,5,3,11,6),
      (9,2,3,8,5,5,3),
      (10,2,2,4,3,3,2),
      (11,2,2,4,3,3,2),
      (12,2,2,6,5,3,2),
      (13,2,2,8,7,3,2),
      (14,2,2,16,15,3,2)] (by decide +kernel) (by decide +kernel) hba hb hp hpL he htp htq
  · exact table_excludes (L := 2) [
      (1,2,2765,343,30,1635,143),
      (2,2,103,107,16,67,10),
      (3,2,26,33,7,19,4),
      (4,2,12,11,3,37,10),
      (5,2,8,409,136,19,6),
      (6,2,5,5,2,18,7),
      (7,2,4,11,5,9,4),
      (8,2,3,5,3,35,18),
      (9,2,3,5,3,7,4),
      (10,2,2,3,2,19,12),
      (11,2,2,4,3,3,2),
      (12,2,2,5,4,3,2),
      (13,2,2,6,5,3,2),
      (14,2,2,9,8,3,2),
      (15,2,2,17,16,3,2)] (by decide +kernel) (by decide +kernel) hba hb hp hpL he htp htq
  · exact table_excludes (L := 2) [
      (1,2,4472,861,71,764,63),
      (2,2,136,78,11,149,21),
      (3,2,32,156,31,116,23),
      (4,2,14,23,6,82,21),
      (5,2,9,35,11,13,4),
      (6,2,6,8,3,11,4),
      (7,2,5,7,3,5,2),
      (8,2,4,35,17,9,4),
      (9,2,3,5,3,13,7),
      (10,2,3,5,3,7,4),
      (11,2,2,3,2,11,7),
      (12,2,2,4,3,3,2),
      (13,2,2,5,4,3,2),
      (14,2,2,6,5,3,2),
      (15,2,2,9,8,3,2),
      (16,2,2,18,17,3,2)] (by decide +kernel) (by decide +kernel) hba hb hp hpL he htp htq
  · exact table_excludes (L := 2) [
      (1,2,7231,641,50,1782,139),
      (2,2,180,472,63,5197,693),
      (3,2,39,37,7,149,28),
      (4,2,17,33,8,25,6),
      (5,2,10,10,3,17,5),
      (6,2,7,17,6,20,7),
      (7,2,5,7,3,5,2),
      (8,2,4,13,6,9,4),
      (9,2,3,5,3,39,20),
      (10,2,3,5,3,9,5),
      (11,2,3,8,5,5,3),
      (12,2,2,4,3,3,2),
      (13,2,2,4,3,3,2),
      (14,2,2,5,4,3,2),
      (15,2,2,7,6,3,2),
      (16,2,2,10,9,3,2),
      (17,2,2,19,18,3,2)] (by decide +kernel) (by decide +kernel) hba hb hp hpL he htp htq
  · exact table_excludes (L := 2) [
      (1,2,11693,2527,187,3527,261),
      (2,2,239,166,21,253,32),
      (3,2,48,28,5,101,18),
      (4,2,20,13,3,35,8),
      (5,2,11,7,2,25,7),
      (6,2,8,571,190,19,6),
      (7,2,6,13,5,8,3),
      (8,2,4,9,4,23,10),
      (9,2,4,39,19,9,4),
      (10,2,3,5,3,15,8),
      (11,2,3,5,3,7,4),
      (12,2,2,3,2,11,7),
      (13,2,2,4,3,3,2),
      (14,2,2,4,3,3,2),
      (15,2,2,5,4,3,2),
      (16,2,2,7,6,3,2),
      (17,2,2,10,9,3,2),
      (18,2,2,20,19,3,2)] (by decide +kernel) (by decide +kernel) hba hb hp hpL he htp htq
  · exact table_excludes (L := 2) [
      (1,2,18907,2131,150,2543,179),
      (2,2,317,241,29,133,16),
      (3,2,59,53,9,59,10),
      (4,2,23,32,7,55,12),
      (5,2,13,26,7,15,4),
      (6,2,8,22,7,19,6),
      (7,2,6,8,3,11,4),
      (8,2,5,7,3,5,2),
      (9,2,4,15,7,9,4),
      (10,2,3,5,3,43,22),
      (11,2,3,5,3,9,5),
      (12,2,3,8,5,5,3),
      (13,2,2,3,2,11,7),
      (14,2,2,4,3,3,2),
      (15,2,2,5,4,3,2),
      (16,2,2,6,5,3,2),
      (17,2,2,7,6,3,2),
      (18,2,2,11,10,3,2),
      (19,2,2,21,20,3,2)] (by decide +kernel) (by decide +kernel) hba hb hp hpL he htp htq
  · exact table_excludes (L := 2) [
      (1,2,30573,50645,3399,149,10),
      (2,2,420,61,7,401,46),
      (3,2,72,68,11,99,16),
      (4,2,27,43,9,24,5),
      (5,2,15,43,11,51,13),
      (6,2,9,13,4,63,19),
      (7,2,7,17,6,23,8),
      (8,2,5,5,2,18,7),
      (9,2,4,9,4,16,7),
      (10,2,4,43,21,9,4),
      (11,2,3,5,3,15,8),
      (12,2,3,5,3,7,4),
      (13,2,3,27,17,5,3),
      (14,2,2,4,3,3,2),
      (15,2,2,4,3,3,2),
      (16,2,2,5,4,3,2),
      (17,2,2,6,5,3,2),
      (18,2,2,8,7,3,2),
      (19,2,2,11,10,3,2),
      (20,2,2,22,21,3,2)] (by decide +kernel) (by decide +kernel) hba hb hp hpL he htp htq
  · exact table_excludes (L := 2) [
      (1,2,49434,920,59,22158,1421),
      (2,2,556,228,25,976,107),
      (3,2,88,84,13,123,19),
      (4,2,32,256,51,116,23),
      (5,2,17,41,10,25,6),
      (6,2,11,45,13,7,2),
      (7,2,8,760,253,19,6),
      (8,2,6,13,5,8,3),
      (9,2,5,7,3,5,2),
      (10,2,4,15,7,9,4),
      (11,2,3,5,3,47,24),
      (12,2,3,5,3,11,6),
      (13,2,3,5,3,7,4),
      (14,2,2,3,2,11,7),
      (15,2,2,4,3,3,2),
      (16,2,2,4,3,3,2),
      (17,2,2,5,4,3,2),
      (18,2,2,6,5,3,2),
      (19,2,2,8,7,3,2),
      (20,2,2,12,11,3,2),
      (21,2,2,23,22,3,2)] (by decide +kernel) (by decide +kernel) hba hb hp hpL he htp htq



/-- Boundary case: the larger prime is entering the factorization for the first time. -/
def H1 : Prop :=
  ∀ (p q a : ℕ), p.Prime → q.Prime → p < q → 1 < a →
    ∀ ε : ℝ, 0 < ε → ε < 1/16 → Irrational ε →
    (p : ℝ)^ε = ((a : ℝ)+1)/a → (q : ℝ)^ε ≠ 2

/-- Interior case: both prime exponents increase from positive values. -/
def H2 : Prop :=
  ∀ (p q a b : ℕ), p.Prime → q.Prime → p < q → 1 < b → b < a →
    ∀ ε : ℝ, 0 < ε → ε < 1/16 → Irrational ε →
    (p : ℝ)^ε = ((a : ℝ)+1)/a → (q : ℝ)^ε ≠ ((b : ℝ)+1)/b

theorem ordered_collision_impossible (h1 : H1) (h2 : H2)
    {p q a b : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < ε)
    (htp : (p : ℝ)^ε = ((a : ℝ)+1)/a) (htq : (q : ℝ)^ε = ((b : ℝ)+1)/b) : False := by
  have hlt := Real.rpow_lt_rpow (show (0:ℝ) ≤ p by positivity)
    (show (p:ℝ) < q by exact_mod_cast hpq) he
  rw [htp, htq] at hlt
  have hba : b < a := by
    by_contra! hab
    exact (not_lt_of_ge (ratio_antitone ha hab)) hlt
  by_cases hbig : 1 / (16 : ℝ) ≤ ε
  · exact ordered_separation hp hb hba hbig htp htq
  have hsmall := lt_of_not_ge hbig
  have hi : Irrational ε := by
    by_contra h
    obtain ⟨r, rfl⟩ := exists_rat_of_not_irrational h
    have hr : 0 < r := by exact_mod_cast he
    have hnum : 0 < r.num := Rat.num_pos.mpr hr
    have hpos : 0 < r.num.toNat := by omega
    have heq : (r:ℝ) = (r.num.toNat:ℝ) / (r.den:ℝ) := by
      rw [Rat.cast_def]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg hnum.le).symm
    rw [heq] at htp htq
    exact no_rational_threshold_collision hp hq hpq.ne ha hb hpos r.den_pos htp htq
  by_cases hone : b = 1
  · subst b
    exact h1 p q a hp hq hpq hba ε he hsmall hi htp (htq.trans (by norm_num))
  · exact h2 p q a b hp hq hpq (by omega) hba ε he hsmall hi htp htq

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000705.main := by
  intro h1 h2 m n hm hn hmn hnext
  obtain ⟨ε, he, hmaxm, hmaxn⟩ := shc_common_exponent m n hm hn hmn hnext
  rcases local_shape m n hm.1 hn.1 hmn ε he hmaxm hmaxn with h | h
  · exact h
  obtain ⟨p,q,a,b,hp,hq,hpq,ha,hb,htp,htq⟩ := h
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · exact (ordered_collision_impossible h1 h2 hp hq hlt ha hb he htp htq).elim
  · exact (ordered_collision_impossible h1 h2 hq hp hlt hb ha he htq htp).elim

end OMA.R_oeis_a000705_R2
