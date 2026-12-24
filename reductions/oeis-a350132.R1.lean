import OMAStatements.S_oeis_a350132

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma tau_one : OMA.S_oeis_a350132.tau 1 = 1 := by
  decide

private lemma tau_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    OMA.S_oeis_a350132.tau (p ^ k) = k + 1 := by
  unfold OMA.S_oeis_a350132.tau
  rw [Nat.divisors_prime_pow hp k, Finset.card_map, Finset.card_range]

private lemma tau_prime {p : ℕ} (hp : p.Prime) :
    OMA.S_oeis_a350132.tau p = 2 := by
  simpa using tau_prime_pow hp 1

private lemma tau_mul_coprime {a b : ℕ} (hab : a.Coprime b) :
    OMA.S_oeis_a350132.tau (a * b) =
      OMA.S_oeis_a350132.tau a * OMA.S_oeis_a350132.tau b := by
  unfold OMA.S_oeis_a350132.tau
  rw [hab.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product]

private lemma extract_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, 1 ≤ m → ∃ e r : ℕ, m = p ^ e * r ∧ ¬ p ∣ r := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1
    by_cases hdvd : p ∣ m
    · obtain ⟨m', rfl⟩ := hdvd
      have hp2 : 2 ≤ p := hp.two_le
      have hm'1 : 1 ≤ m' := by nlinarith
      have hm'_lt : m' < p * m' := by nlinarith
      obtain ⟨e', r, heq, hndvd⟩ := ih m' hm'_lt hm'1
      exact ⟨e' + 1, r, by rw [heq, pow_succ']; ring, hndvd⟩
    · exact ⟨0, m, by simp, hdvd⟩

private lemma prime_pow_eq_unique {p e₁ e₂ r₁ r₂ : ℕ} (hp : p.Prime)
    (hr₁ : ¬ p ∣ r₁) (hr₂ : ¬ p ∣ r₂) (heq : p ^ e₁ * r₁ = p ^ e₂ * r₂) :
    e₁ = e₂ ∧ r₁ = r₂ := by
  wlog hle : e₁ ≤ e₂ generalizing e₁ e₂ r₁ r₂
  · obtain ⟨he, hr⟩ := this hr₂ hr₁ heq.symm (by omega)
    exact ⟨he.symm, hr.symm⟩
  obtain ⟨d, rfl⟩ : ∃ d, e₂ = e₁ + d := ⟨e₂ - e₁, by omega⟩
  have hp_pos : 0 < p ^ e₁ := by have := hp.pos; positivity
  have hrew : p ^ (e₁ + d) * r₂ = p ^ e₁ * (p ^ d * r₂) := by ring
  rw [hrew] at heq
  have hr_eq : r₁ = p ^ d * r₂ := Nat.eq_of_mul_eq_mul_left hp_pos heq
  rcases d with _ | d'
  · simp at hr_eq
    exact ⟨rfl, hr_eq⟩
  · exfalso
    apply hr₁
    rw [hr_eq, pow_succ']
    exact ⟨p ^ d' * r₂, by ring⟩

private lemma odd_tau_iff_isSquare :
    ∀ m : ℕ, 1 ≤ m → (Odd (OMA.S_oeis_a350132.tau m) ↔ IsSquare m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1
    rcases eq_or_lt_of_le hm1 with rfl | hm_gt1
    · rw [tau_one]
      exact ⟨fun _ => ⟨1, rfl⟩, fun _ => odd_one⟩
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      obtain ⟨e, r, hmer, hndvd⟩ := extract_prime_pow hp m hm1
      have he1 : 1 ≤ e := by
        rcases e with _ | e'
        · simp at hmer
          exact False.elim (hndvd (hmer ▸ hp_dvd))
        · omega
      have hr1 : 1 ≤ r := by
        rcases r with _ | r'
        · simp at hmer; omega
        · omega
      have hr_lt : r < m := by
        rw [hmer]
        have hpe_gt1 : 1 < p ^ e := by
          calc 1 < 2 := by omega
            _ ≤ p ^ 1 := by rw [pow_one]; exact hp.two_le
            _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he1
        nlinarith
      have hcop : (p ^ e).Coprime r := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
      have htau_eq : OMA.S_oeis_a350132.tau m = (e + 1) * OMA.S_oeis_a350132.tau r := by
        rw [hmer, tau_mul_coprime hcop, tau_prime_pow hp]
      rw [htau_eq, Nat.odd_mul, ih r hr_lt hr1]
      constructor
      · rintro ⟨he_odd, ⟨s, rfl⟩⟩
        rw [Nat.odd_iff] at he_odd
        obtain ⟨c, rfl⟩ : ∃ c, e = 2 * c := ⟨e / 2, by omega⟩
        exact ⟨p ^ c * s, by rw [hmer]; ring⟩
      · rintro ⟨x, hx⟩
        have hx1 : 1 ≤ x := by nlinarith
        obtain ⟨c, y, hxy, hndvd_y⟩ := extract_prime_pow hp x hx1
        have hndvd_yy : ¬ p ∣ y * y := by
          intro hd
          rcases hp.dvd_mul.mp hd with h1 | h2 <;> exact hndvd_y ‹_›
        have heq : p ^ e * r = p ^ (2 * c) * (y * y) := by
          rw [← hmer, hx, hxy]
          ring
        obtain ⟨he_eq, hr_eq⟩ := prime_pow_eq_unique hp hndvd hndvd_yy heq
        refine ⟨?_, ⟨y, hr_eq⟩⟩
        rw [Nat.odd_iff, he_eq]
        omega

private lemma not_isSquare_triple {n m : ℕ} (hn : 2 ≤ n) (hm : 1 < m)
    (htau_sub : OMA.S_oeis_a350132.tau (m - 1) = OMA.S_oeis_a350132.tau m ^ n)
    (htau_add : OMA.S_oeis_a350132.tau (m + 1) = OMA.S_oeis_a350132.tau m ^ n) :
    ¬ IsSquare (m - 1) ∧ ¬ IsSquare m ∧ ¬ IsSquare (m + 1) := by
  have hnsq_m : ¬ IsSquare m := by
    intro hsq
    have hodd_m : Odd (OMA.S_oeis_a350132.tau m) :=
      (odd_tau_iff_isSquare m (by omega)).mpr hsq
    have hodd_pow : Odd (OMA.S_oeis_a350132.tau m ^ n) := Odd.pow hodd_m
    rw [← htau_add] at hodd_pow
    have hsq1 : IsSquare (m + 1) :=
      (odd_tau_iff_isSquare (m + 1) (by omega)).mp hodd_pow
    rcases hsq with ⟨a, rfl⟩
    rcases hsq1 with ⟨b, hb⟩
    have ha1 : 1 ≤ a := by nlinarith
    have hab : a < b := by nlinarith
    have hab1 : a + 1 ≤ b := by omega
    nlinarith
  have hev_tau : ¬ Odd (OMA.S_oeis_a350132.tau m) :=
    fun ho => hnsq_m ((odd_tau_iff_isSquare m (by omega)).mp ho)
  have hev_pow : ¬ Odd (OMA.S_oeis_a350132.tau m ^ n) := by
    intro ho_pow
    rw [Nat.odd_iff] at hev_tau ho_pow
    have h0 : OMA.S_oeis_a350132.tau m % 2 = 0 := by omega
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ', Nat.mul_mod, h0, zero_mul] at ho_pow
    omega
  have hnsq_sub : ¬ IsSquare (m - 1) := by
    intro hsq
    have ho : Odd (OMA.S_oeis_a350132.tau (m - 1)) :=
      (odd_tau_iff_isSquare (m - 1) (by omega)).mpr hsq
    rw [htau_sub] at ho
    exact hev_pow ho
  have hnsq_add : ¬ IsSquare (m + 1) := by
    intro hsq
    have ho : Odd (OMA.S_oeis_a350132.tau (m + 1)) :=
      (odd_tau_iff_isSquare (m + 1) (by omega)).mpr hsq
    rw [htau_add] at ho
    exact hev_pow ho
  exact ⟨hnsq_sub, hnsq_m, hnsq_add⟩

private lemma tau_ge_four_of_composite_nonSquare {m : ℕ}
    (hm1 : 1 < m) (hnp : ¬ m.Prime) (hnsq : ¬ IsSquare m) :
    4 ≤ OMA.S_oeis_a350132.tau m := by
  set d := m.minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_gt1 : 1 < d := hd_prime.one_lt
  obtain ⟨q, hmq⟩ : d ∣ m := Nat.minFac_dvd m
  have hq_gt1 : 1 < q := by
    rcases q with _ | _ | q'
    · omega
    · have hm_eq : m = d := by omega
      exact False.elim (hnp (hm_eq ▸ hd_prime))
    · omega
  have hd_ne_q : d ≠ q := by
    rintro rfl
    exact hnsq ⟨d, hmq⟩
  have hmf_q_prime : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_q_dvd_m : q.minFac ∣ m := by
    rw [hmq]
    exact dvd_mul_of_dvd_right (Nat.minFac_dvd q) d
  have hd_le_q : d ≤ q :=
    le_trans (Nat.minFac_le_of_dvd hmf_q_prime.two_le hmf_q_dvd_m) (Nat.minFac_le (by omega))
  have hd_lt_q : d < q := by omega
  have hq_lt_m : q < m := by nlinarith
  unfold OMA.S_oeis_a350132.tau
  let s : Finset ℕ := {1, d, q, m}
  have hsub : s ⊆ m.divisors := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_divisors]
    have hm_ne0 : m ≠ 0 := by omega
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨one_dvd m, hm_ne0⟩
    · exact ⟨⟨q, hmq⟩, hm_ne0⟩
    · exact ⟨⟨d, by linarith [mul_comm d x]⟩, hm_ne0⟩
    · exact ⟨dvd_refl x, hm_ne0⟩
  have hcard_le : s.card ≤ m.divisors.card := Finset.card_le_card hsub
  have hcard_s : s.card = 4 := by
    simp only [s]
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_singleton]
  omega

private lemma tau_le_two_mul_sqrt (x : ℕ) (hx1 : 1 ≤ x) :
    OMA.S_oeis_a350132.tau x ≤ 2 * x.sqrt := by
  unfold OMA.S_oeis_a350132.tau
  let low := x.divisors.filter (fun d => d ≤ x.sqrt)
  let high := x.divisors.filter (fun d => ¬ d ≤ x.sqrt)
  have hsplit : x.divisors.card = low.card + high.card :=
    (Finset.card_filter_add_card_filter_not (fun d => d ≤ x.sqrt)).symm
  have hlow_sub : low ⊆ Finset.Icc 1 x.sqrt := by
    intro d hd
    simp only [low, Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_Icc]
    have hd_pos : 1 ≤ d := by
      rcases d with _ | d'
      · have := zero_dvd_iff.mp hd.1.1
        omega
      · omega
    exact ⟨hd_pos, hd.2⟩
  have hlow_le : low.card ≤ x.sqrt := by
    have hcard : (Finset.Icc 1 x.sqrt).card = x.sqrt := by simp
    linarith [Finset.card_le_card hlow_sub]
  have hhigh_img : high.image (fun d => x / d) ⊆ Finset.Icc 1 x.sqrt := by
    intro y hy
    simp only [Finset.mem_image, high, Finset.mem_filter, Nat.mem_divisors] at hy
    rcases hy with ⟨d, ⟨⟨⟨q, hxq⟩, _⟩, hgt⟩, rfl⟩
    have hd_pos : 0 < d := by nlinarith
    have hdiv_eq : (d * q) / d = q := Nat.mul_div_right q hd_pos
    rw [hxq, hdiv_eq, Finset.mem_Icc]
    have hq_pos : 1 ≤ q := by nlinarith
    have hq_le : q ≤ (d * q).sqrt := by
      by_contra hq_gt
      rw [hxq] at hgt
      have hd_ge : (d * q).sqrt.succ ≤ d := by omega
      have hq_ge : (d * q).sqrt.succ ≤ q := by omega
      have hmul_le : (d * q).sqrt.succ * (d * q).sqrt.succ ≤ d * q :=
        Nat.mul_le_mul hd_ge hq_ge
      have hlt := Nat.lt_succ_sqrt (d * q)
      omega
    exact ⟨hq_pos, hq_le⟩
  have hinj : Set.InjOn (fun d => x / d) (high : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    dsimp at heq
    simp only [Finset.mem_coe, high, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
    have hd₁_eq : d₁ * (x / d₁) = x := Nat.mul_div_cancel' hd₁.1.1
    have hd₂_eq : d₂ * (x / d₂) = x := Nat.mul_div_cancel' hd₂.1.1
    have hx_div_pos : 0 < x / d₁ := by
      rcases eq_or_lt_of_le (Nat.zero_le (x / d₁)) with h0 | hpos
      · rw [← h0, mul_zero] at hd₁_eq; omega
      · exact hpos
    rw [heq] at hd₁_eq hx_div_pos
    exact Nat.eq_of_mul_eq_mul_right hx_div_pos (hd₁_eq.trans hd₂_eq.symm)
  have hhigh_le : high.card ≤ x.sqrt := by
    rw [← Finset.card_image_of_injOn hinj]
    have hcard : (Finset.Icc 1 x.sqrt).card = x.sqrt := by simp
    linarith [Finset.card_le_card hhigh_img]
  omega

private lemma composite_triple_bounds {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 < m)
    (hnp : ¬ m.Prime)
    (htau_sub : OMA.S_oeis_a350132.tau (m - 1) = OMA.S_oeis_a350132.tau m ^ n)
    (htau_add : OMA.S_oeis_a350132.tau (m + 1) = OMA.S_oeis_a350132.tau m ^ n) :
    4 ≤ OMA.S_oeis_a350132.tau m ∧ 2 ^ (4 * n - 2) + 1 ≤ m := by
  have hnsq : ¬ IsSquare m := (not_isSquare_triple hn hm1 htau_sub htau_add).2.1
  have htau4 : 4 ≤ OMA.S_oeis_a350132.tau m :=
    tau_ge_four_of_composite_nonSquare hm1 hnp hnsq
  have hpow4 : 2 ^ (2 * n) ≤ OMA.S_oeis_a350132.tau (m - 1) := by
    have h4 : 2 ^ (2 * n) = 4 ^ n := by
      rw [pow_mul]
      norm_num
    rw [h4, htau_sub]
    exact Nat.pow_le_pow_left htau4 n
  have hle_sqrt := tau_le_two_mul_sqrt (m - 1) (by omega)
  have h2pow_sqrt : 2 ^ (2 * n - 1) ≤ (m - 1).sqrt := by
    have hexp : 2 ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by
      have hsub : 2 * n = (2 * n - 1) + 1 := by omega
      conv_lhs => rw [hsub, pow_succ']
    omega
  have hsq_le : 2 ^ (2 * n - 1) * 2 ^ (2 * n - 1) ≤ (m - 1).sqrt * (m - 1).sqrt :=
    Nat.mul_le_mul h2pow_sqrt h2pow_sqrt
  have hexp2 : 2 ^ (2 * n - 1) * 2 ^ (2 * n - 1) = 2 ^ (4 * n - 2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hexp2] at hsq_le
  have hle_m1 : 2 ^ (4 * n - 2) ≤ m - 1 := le_trans hsq_le (Nat.sqrt_le (m - 1))
  exact ⟨htau4, by omega⟩

private lemma exists_prime_witness_le_six {n : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6) :
    ∃ p : ℕ, p < 2 ^ (4 * n - 2) + 1 ∧ p.Prime ∧
      OMA.S_oeis_a350132.tau (p - 1) = 2 ^ n ∧
      OMA.S_oeis_a350132.tau (p + 1) = 2 ^ n := by
  rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl
  · refine ⟨7, by norm_num, by norm_num, ?_, ?_⟩
    · rw [show 7 - 1 = 2 * 3 by norm_num, tau_mul_coprime (by norm_num),
        tau_prime (by norm_num), tau_prime (by norm_num)]; norm_num
    · rw [show 7 + 1 = 2 ^ 3 by norm_num, tau_prime_pow (by norm_num) 3]; norm_num
  · refine ⟨41, by norm_num, by norm_num, ?_, ?_⟩
    · rw [show 41 - 1 = 2 ^ 3 * 5 by norm_num, tau_mul_coprime (by norm_num),
        tau_prime_pow (by norm_num) 3, tau_prime (by norm_num)]; norm_num
    · rw [show 41 + 1 = (2 * 3) * 7 by norm_num,
        tau_mul_coprime (by norm_num), tau_mul_coprime (by norm_num),
        tau_prime (by norm_num), tau_prime (by norm_num), tau_prime (by norm_num)]; norm_num
  · refine ⟨919, by norm_num, by norm_num, ?_, ?_⟩
    · rw [show 919 - 1 = (2 * 3 ^ 3) * 17 by norm_num,
        tau_mul_coprime (by norm_num), tau_mul_coprime (by norm_num),
        tau_prime (by norm_num), tau_prime_pow (by norm_num) 3, tau_prime (by norm_num)]; norm_num
    · rw [show 919 + 1 = (2 ^ 3 * 5) * 23 by norm_num,
        tau_mul_coprime (by norm_num), tau_mul_coprime (by norm_num),
        tau_prime_pow (by norm_num) 3, tau_prime (by norm_num), tau_prime (by norm_num)]; norm_num
  · refine ⟨18089, by norm_num, by norm_num, ?_, ?_⟩
    · rw [show 18089 - 1 = ((2 ^ 3 * 7) * 17) * 19 by norm_num,
        tau_mul_coprime (by norm_num), tau_mul_coprime (by norm_num), tau_mul_coprime (by norm_num),
        tau_prime_pow (by norm_num) 3, tau_prime (by norm_num),
        tau_prime (by norm_num), tau_prime (by norm_num)]; norm_num
    · rw [show 18089 + 1 = ((2 * 3 ^ 3) * 5) * 67 by norm_num,
        tau_mul_coprime (by norm_num), tau_mul_coprime (by norm_num), tau_mul_coprime (by norm_num),
        tau_prime (by norm_num), tau_prime_pow (by norm_num) 3,
        tau_prime (by norm_num), tau_prime (by norm_num)]; norm_num
  · refine ⟨446081, by norm_num, by norm_num, ?_, ?_⟩
    · rw [show 446081 - 1 = ((2 ^ 7 * 5) * 17) * 41 by norm_num,
        tau_mul_coprime (by norm_num), tau_mul_coprime (by norm_num), tau_mul_coprime (by norm_num),
        tau_prime_pow (by norm_num) 7, tau_prime (by norm_num),
        tau_prime (by norm_num), tau_prime (by norm_num)]; norm_num
    · rw [show 446081 + 1 = ((((2 * 3) * 7) * 13) * 19) * 43 by norm_num,
        tau_mul_coprime (by norm_num), tau_mul_coprime (by norm_num), tau_mul_coprime (by norm_num),
        tau_mul_coprime (by norm_num), tau_mul_coprime (by norm_num),
        tau_prime (by norm_num), tau_prime (by norm_num), tau_prime (by norm_num),
        tau_prime (by norm_num), tau_prime (by norm_num), tau_prime (by norm_num)]; norm_num

private lemma main_from_hyps
    (h1 : ∀ n m : ℕ, 7 ≤ n → n % 2 = 1 →
      ¬ m.Prime → 4 ≤ OMA.S_oeis_a350132.tau m →
      2 ^ (4 * n - 2) + 1 ≤ m →
      OMA.S_oeis_a350132.tau (m - 1) = OMA.S_oeis_a350132.tau m ^ n →
      OMA.S_oeis_a350132.tau (m + 1) = OMA.S_oeis_a350132.tau m ^ n →
      ∃ p : ℕ, p < m ∧ p.Prime ∧
        OMA.S_oeis_a350132.tau (p - 1) = 2 ^ n ∧
        OMA.S_oeis_a350132.tau (p + 1) = 2 ^ n)
    (h2 : ∀ n m : ℕ, 8 ≤ n → n % 2 = 0 →
      ¬ m.Prime → 4 ≤ OMA.S_oeis_a350132.tau m →
      2 ^ (4 * n - 2) + 1 ≤ m →
      OMA.S_oeis_a350132.tau (m - 1) = OMA.S_oeis_a350132.tau m ^ n →
      OMA.S_oeis_a350132.tau (m + 1) = OMA.S_oeis_a350132.tau m ^ n →
      ∃ p : ℕ, p < m ∧ p.Prime ∧
        OMA.S_oeis_a350132.tau (p - 1) = 2 ^ n ∧
        OMA.S_oeis_a350132.tau (p + 1) = 2 ^ n) :
    type_of% @OMA.S_oeis_a350132.main := by
  intro n m hn2 hm_least
  by_contra hnp
  rcases hm_least.1 with ⟨hm1, hsub, hadd⟩
  obtain ⟨htau4, hpow_le⟩ := composite_triple_bounds hn2 hm1 hnp hsub hadd
  by_cases hn6 : n ≤ 6
  · obtain ⟨p, hp_lt, hp_prime, hp_sub, hp_add⟩ := exists_prime_witness_le_six hn2 hn6
    have hp_mem : p ∈ {x : ℕ | 1 < x ∧
        OMA.S_oeis_a350132.tau (x - 1) = OMA.S_oeis_a350132.tau x ^ n ∧
        OMA.S_oeis_a350132.tau (x + 1) = OMA.S_oeis_a350132.tau x ^ n} := by
      refine ⟨hp_prime.one_lt, ?_, ?_⟩
      · rw [hp_sub, tau_prime hp_prime]
      · rw [hp_add, tau_prime hp_prime]
    have hm_le_p := hm_least.2 hp_mem
    omega
  · have hex_p : ∃ p : ℕ, p < m ∧ p.Prime ∧
        OMA.S_oeis_a350132.tau (p - 1) = 2 ^ n ∧
        OMA.S_oeis_a350132.tau (p + 1) = 2 ^ n := by
      rcases (show n % 2 = 1 ∨ n % 2 = 0 by omega) with hodd | hev
      · exact h1 n m (by omega) hodd hnp htau4 hpow_le hsub hadd
      · exact h2 n m (by omega) hev hnp htau4 hpow_le hsub hadd
    obtain ⟨p, hp_lt, hp_prime, hp_sub, hp_add⟩ := hex_p
    have hp_mem : p ∈ {x : ℕ | 1 < x ∧
        OMA.S_oeis_a350132.tau (x - 1) = OMA.S_oeis_a350132.tau x ^ n ∧
        OMA.S_oeis_a350132.tau (x + 1) = OMA.S_oeis_a350132.tau x ^ n} := by
      refine ⟨hp_prime.one_lt, ?_, ?_⟩
      · rw [hp_sub, tau_prime hp_prime]
      · rw [hp_add, tau_prime hp_prime]
    have hm_le_p := hm_least.2 hp_mem
    omega

namespace OMA.R_oeis_a350132_R1

/-- Strict prime-witness dominance below any composite candidate m ≥ 2^(4n - 2) + 1 for odd n ≥ 7. -/
def H1 : Prop :=
  ∀ n m : ℕ, 7 ≤ n → n % 2 = 1 →
    ¬ m.Prime → 4 ≤ OMA.S_oeis_a350132.tau m →
    2 ^ (4 * n - 2) + 1 ≤ m →
    OMA.S_oeis_a350132.tau (m - 1) = OMA.S_oeis_a350132.tau m ^ n →
    OMA.S_oeis_a350132.tau (m + 1) = OMA.S_oeis_a350132.tau m ^ n →
    ∃ p : ℕ, p < m ∧ p.Prime ∧
      OMA.S_oeis_a350132.tau (p - 1) = 2 ^ n ∧
      OMA.S_oeis_a350132.tau (p + 1) = 2 ^ n

/-- Strict prime-witness dominance below any composite candidate m ≥ 2^(4n - 2) + 1 for even n ≥ 8. -/
def H2 : Prop :=
  ∀ n m : ℕ, 8 ≤ n → n % 2 = 0 →
    ¬ m.Prime → 4 ≤ OMA.S_oeis_a350132.tau m →
    2 ^ (4 * n - 2) + 1 ≤ m →
    OMA.S_oeis_a350132.tau (m - 1) = OMA.S_oeis_a350132.tau m ^ n →
    OMA.S_oeis_a350132.tau (m + 1) = OMA.S_oeis_a350132.tau m ^ n →
    ∃ p : ℕ, p < m ∧ p.Prime ∧
      OMA.S_oeis_a350132.tau (p - 1) = 2 ^ n ∧
      OMA.S_oeis_a350132.tau (p + 1) = 2 ^ n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350132.main :=
  main_from_hyps

private lemma necessity_aux
    (hmain : type_of% @OMA.S_oeis_a350132.main)
    {n m : ℕ} (hn2 : 2 ≤ n) (hm1 : 1 < m) (hnp : ¬ m.Prime)
    (hsub : OMA.S_oeis_a350132.tau (m - 1) = OMA.S_oeis_a350132.tau m ^ n)
    (hadd : OMA.S_oeis_a350132.tau (m + 1) = OMA.S_oeis_a350132.tau m ^ n) :
    ∃ p : ℕ, p < m ∧ p.Prime ∧
      OMA.S_oeis_a350132.tau (p - 1) = 2 ^ n ∧
      OMA.S_oeis_a350132.tau (p + 1) = 2 ^ n := by
  let S : Set ℕ := {x : ℕ | 1 < x ∧
    OMA.S_oeis_a350132.tau (x - 1) = OMA.S_oeis_a350132.tau x ^ n ∧
    OMA.S_oeis_a350132.tau (x + 1) = OMA.S_oeis_a350132.tau x ^ n}
  have hm_mem : m ∈ S := ⟨hm1, hsub, hadd⟩
  set p := sInf S
  have hp_mem : p ∈ S := Nat.sInf_mem ⟨m, hm_mem⟩
  have hp_least : IsLeast S p := ⟨hp_mem, fun x hx => Nat.sInf_le hx⟩
  have hp_prime : p.Prime := hmain n p hn2 hp_least
  have hp_le_m : p ≤ m := Nat.sInf_le hm_mem
  have hp_ne_m : p ≠ m := fun heq => hnp (heq ▸ hp_prime)
  rcases hp_mem with ⟨_, hp_sub, hp_add⟩
  rw [tau_prime hp_prime] at hp_sub hp_add
  exact ⟨p, by omega, hp_prime, hp_sub, hp_add⟩

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a350132.main) :
    H1 ∧ H2 := by
  refine ⟨?_, ?_⟩
  · intro n m hn9 _ hnp _ hpow_le hsub hadd
    have hm1 : 1 < m := by
      have : 1 ≤ 2 ^ (4 * n - 2) := Nat.one_le_pow _ _ (by omega)
      omega
    exact necessity_aux hmain (by omega) hm1 hnp hsub hadd
  · intro n m hn10 _ hnp _ hpow_le hsub hadd
    have hm1 : 1 < m := by
      have : 1 ≤ 2 ^ (4 * n - 2) := Nat.one_le_pow _ _ (by omega)
      omega
    exact necessity_aux hmain (by omega) hm1 hnp hsub hadd

end OMA.R_oeis_a350132_R1
