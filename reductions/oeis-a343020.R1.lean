import OMAStatements.S_oeis_a343020

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma tau_one : OMA.S_oeis_a343020.tau 1 = 1 := by
  decide

private lemma tau_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    OMA.S_oeis_a343020.tau (p ^ k) = k + 1 := by
  unfold OMA.S_oeis_a343020.tau
  rw [Nat.divisors_prime_pow hp k, Finset.card_map, Finset.card_range]

private lemma tau_prime {p : ℕ} (hp : p.Prime) :
    OMA.S_oeis_a343020.tau p = 2 := by
  simpa using tau_prime_pow hp 1

private lemma tau_mul_coprime {a b : ℕ} (hab : a.Coprime b) :
    OMA.S_oeis_a343020.tau (a * b) =
      OMA.S_oeis_a343020.tau a * OMA.S_oeis_a343020.tau b := by
  unfold OMA.S_oeis_a343020.tau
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
    ∀ m : ℕ, 1 ≤ m → (Odd (OMA.S_oeis_a343020.tau m) ↔ IsSquare m) := by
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
          obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
          rw [pow_succ]
          have : 1 ≤ p ^ d := Nat.one_le_pow _ _ hp.pos
          have := hp.two_le
          nlinarith
        nlinarith
      have hcop : (p ^ e).Coprime r := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
      have htau_eq : OMA.S_oeis_a343020.tau m = (e + 1) * OMA.S_oeis_a343020.tau r := by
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

private lemma not_isSquare_of_tau_eq {n m : ℕ} (_hn : 1 ≤ n) (hm : 1 ≤ m)
    (htau : OMA.S_oeis_a343020.tau (m + 1) = OMA.S_oeis_a343020.tau m ^ n) :
    ¬ IsSquare m := by
  intro hsq
  have hodd_m : Odd (OMA.S_oeis_a343020.tau m) := (odd_tau_iff_isSquare m hm).mpr hsq
  have hodd_pow : Odd (OMA.S_oeis_a343020.tau m ^ n) := Odd.pow hodd_m
  rw [← htau] at hodd_pow
  have hsq1 : IsSquare (m + 1) := (odd_tau_iff_isSquare (m + 1) (by omega)).mp hodd_pow
  rcases hsq with ⟨a, rfl⟩
  rcases hsq1 with ⟨b, hb⟩
  have ha1 : 1 ≤ a := by nlinarith
  have hab : a < b := by nlinarith
  have hab1 : a + 1 ≤ b := by omega
  nlinarith

private lemma tau_ge_four_of_composite_nonSquare {m : ℕ}
    (hm1 : 1 < m) (hnp : ¬ m.Prime) (hnsq : ¬ IsSquare m) :
    4 ≤ OMA.S_oeis_a343020.tau m := by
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
  unfold OMA.S_oeis_a343020.tau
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
    OMA.S_oeis_a343020.tau x ≤ 2 * x.sqrt := by
  unfold OMA.S_oeis_a343020.tau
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
      · obtain ⟨_, h0⟩ := hd.1
        have := zero_dvd_iff.mp hd.1.1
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

private lemma composite_sol_bounds {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m)
    (hnp : ¬ m.Prime)
    (htau : OMA.S_oeis_a343020.tau (m + 1) = OMA.S_oeis_a343020.tau m ^ n) :
    4 ≤ m ∧ 4 ≤ OMA.S_oeis_a343020.tau m ∧ 2 ^ (4 * n - 2) ≤ m + 1 := by
  have hnsq : ¬ IsSquare m := not_isSquare_of_tau_eq hn hm1 htau
  have hm_ne1 : m ≠ 1 := fun h => hnsq (h ▸ ⟨1, rfl⟩)
  have hm_ge4 : 4 ≤ m := by
    by_contra hlt4
    rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl <;> exact hnp (by norm_num)
  have htau4 : 4 ≤ OMA.S_oeis_a343020.tau m :=
    tau_ge_four_of_composite_nonSquare (by omega) hnp hnsq
  have hpow4 : 2 ^ (2 * n) ≤ OMA.S_oeis_a343020.tau (m + 1) := by
    have h4 : 2 ^ (2 * n) = 4 ^ n := by
      rw [pow_mul]
      norm_num
    rw [h4, htau]
    exact Nat.pow_le_pow_left htau4 n
  have hle_sqrt := tau_le_two_mul_sqrt (m + 1) (by omega)
  have h2pow_sqrt : 2 ^ (2 * n - 1) ≤ (m + 1).sqrt := by
    have hexp : 2 ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by
      have hsub : 2 * n = (2 * n - 1) + 1 := by omega
      conv_lhs => rw [hsub, pow_succ']
    omega
  have hsq_le : 2 ^ (2 * n - 1) * 2 ^ (2 * n - 1) ≤ (m + 1).sqrt * (m + 1).sqrt :=
    Nat.mul_le_mul h2pow_sqrt h2pow_sqrt
  have hexp2 : 2 ^ (2 * n - 1) * 2 ^ (2 * n - 1) = 2 ^ (4 * n - 2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hexp2] at hsq_le
  exact ⟨hm_ge4, htau4, le_trans hsq_le (Nat.sqrt_le (m + 1))⟩

private lemma prime_witness_le_six {n p : ℕ} (hn1 : 1 ≤ n) (hn6 : n ≤ 6)
    (hp_least : IsLeast {q : ℕ | q.Prime ∧ OMA.S_oeis_a343020.tau (q + 1) = 2 ^ n} p) :
    p + 1 < 2 ^ (4 * n - 2) := by
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
  · have hw : (2 : ℕ) ∈ {q : ℕ | q.Prime ∧ OMA.S_oeis_a343020.tau (q + 1) = 2 ^ 1} :=
      ⟨by norm_num, by simpa using tau_prime (p := 3) (by norm_num)⟩
    have := hp_least.2 hw
    omega
  · have htau6 : OMA.S_oeis_a343020.tau 6 = 4 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, tau_mul_coprime (by decide),
        tau_prime (by norm_num), tau_prime (by norm_num)]
    have hw : (5 : ℕ) ∈ {q : ℕ | q.Prime ∧ OMA.S_oeis_a343020.tau (q + 1) = 2 ^ 2} :=
      ⟨by norm_num, htau6⟩
    have := hp_least.2 hw
    omega
  · have htau24 : OMA.S_oeis_a343020.tau 24 = 8 := by
      rw [show (24 : ℕ) = 2 ^ 3 * 3 from rfl, tau_mul_coprime (by decide),
        tau_prime_pow (by norm_num) 3, tau_prime (by norm_num)]
    have hw : (23 : ℕ) ∈ {q : ℕ | q.Prime ∧ OMA.S_oeis_a343020.tau (q + 1) = 2 ^ 3} :=
      ⟨by norm_num, htau24⟩
    have := hp_least.2 hw
    omega
  · have htau168 : OMA.S_oeis_a343020.tau 168 = 16 := by
      rw [show (168 : ℕ) = (2 ^ 3 * 3) * 7 from rfl, tau_mul_coprime (by decide),
        show (2 ^ 3 * 3 : ℕ) = 2 ^ 3 * 3 from rfl, tau_mul_coprime (by decide),
        tau_prime_pow (by norm_num) 3, tau_prime (by norm_num), tau_prime (by norm_num)]
    have hw : (167 : ℕ) ∈ {q : ℕ | q.Prime ∧ OMA.S_oeis_a343020.tau (q + 1) = 2 ^ 4} :=
      ⟨by norm_num, htau168⟩
    have := hp_least.2 hw
    omega
  · have htau840 : OMA.S_oeis_a343020.tau 840 = 32 := by
      rw [show (840 : ℕ) = ((2 ^ 3 * 3) * 5) * 7 from rfl,
        tau_mul_coprime (by decide), tau_mul_coprime (by decide), tau_mul_coprime (by decide),
        tau_prime_pow (by norm_num) 3, tau_prime (by norm_num),
        tau_prime (by norm_num), tau_prime (by norm_num)]
    have hw : (839 : ℕ) ∈ {q : ℕ | q.Prime ∧ OMA.S_oeis_a343020.tau (q + 1) = 2 ^ 5} :=
      ⟨by norm_num, htau840⟩
    have := hp_least.2 hw
    omega
  · have htau7560 : OMA.S_oeis_a343020.tau 7560 = 64 := by
      rw [show (7560 : ℕ) = ((2 ^ 3 * 3 ^ 3) * 5) * 7 from rfl,
        tau_mul_coprime (by decide), tau_mul_coprime (by decide), tau_mul_coprime (by decide),
        tau_prime_pow (by norm_num) 3, tau_prime_pow (by norm_num) 3,
        tau_prime (by norm_num), tau_prime (by norm_num)]
    have hw : (7559 : ℕ) ∈ {q : ℕ | q.Prime ∧ OMA.S_oeis_a343020.tau (q + 1) = 2 ^ 6} :=
      ⟨by norm_num, htau7560⟩
    have := hp_least.2 hw
    omega

private lemma main_from_hyps
    (h1 : ∀ n p : ℕ, 7 ≤ n → n % 2 = 1 →
      IsLeast {q : ℕ | q.Prime ∧ OMA.S_oeis_a343020.tau (q + 1) = 2 ^ n} p →
      ∀ m : ℕ, 4 ≤ m → ¬ m.Prime → 4 ≤ OMA.S_oeis_a343020.tau m →
        2 ^ (4 * n - 2) ≤ m + 1 →
        OMA.S_oeis_a343020.tau (m + 1) = OMA.S_oeis_a343020.tau m ^ n → p ≤ m)
    (h2 : ∀ n p : ℕ, 8 ≤ n → n % 2 = 0 →
      IsLeast {q : ℕ | q.Prime ∧ OMA.S_oeis_a343020.tau (q + 1) = 2 ^ n} p →
      ∀ m : ℕ, 4 ≤ m → ¬ m.Prime → 4 ≤ OMA.S_oeis_a343020.tau m →
        2 ^ (4 * n - 2) ≤ m + 1 →
        OMA.S_oeis_a343020.tau (m + 1) = OMA.S_oeis_a343020.tau m ^ n → p ≤ m) :
    type_of% @OMA.S_oeis_a343020.main := by
  intro n p hn1 hp_least
  rcases hp_least.1 with ⟨hp_prime, hp_tau⟩
  refine ⟨⟨le_of_lt hp_prime.one_lt, ?_⟩, ?_⟩
  · rw [hp_tau, tau_prime hp_prime]
  · rintro m ⟨hm1, hm_tau⟩
    by_cases hmp : m.Prime
    · rw [tau_prime hmp] at hm_tau
      exact hp_least.2 ⟨hmp, hm_tau⟩
    · obtain ⟨hm4, htau4, hpow_le⟩ := composite_sol_bounds hn1 hm1 hmp hm_tau
      by_cases hn6 : n ≤ 6
      · have hlt := prime_witness_le_six hn1 hn6 hp_least
        omega
      · by_cases hodd : n % 2 = 1
        · exact h1 n p (by omega) hodd hp_least m hm4 hmp htau4 hpow_le hm_tau
        · exact h2 n p (by omega) (by omega) hp_least m hm4 hmp htau4 hpow_le hm_tau

namespace OMA.R_oeis_a343020_R1

/-- Lower-bound dominance for odd exponents n ≥ 7 against composite non-square candidates m ≥ 4
with tau(m) ≥ 4 and m + 1 ≥ 2^(4n - 2). -/
def H1 : Prop :=
  ∀ n p : ℕ, 7 ≤ n → n % 2 = 1 →
    IsLeast {q : ℕ | q.Prime ∧ OMA.S_oeis_a343020.tau (q + 1) = 2 ^ n} p →
    ∀ m : ℕ, 4 ≤ m → ¬ m.Prime → 4 ≤ OMA.S_oeis_a343020.tau m →
      2 ^ (4 * n - 2) ≤ m + 1 →
      OMA.S_oeis_a343020.tau (m + 1) = OMA.S_oeis_a343020.tau m ^ n → p ≤ m

/-- Lower-bound dominance for even exponents n ≥ 8 against composite non-square candidates m ≥ 4
with tau(m) ≥ 4 and m + 1 ≥ 2^(4n - 2). -/
def H2 : Prop :=
  ∀ n p : ℕ, 8 ≤ n → n % 2 = 0 →
    IsLeast {q : ℕ | q.Prime ∧ OMA.S_oeis_a343020.tau (q + 1) = 2 ^ n} p →
    ∀ m : ℕ, 4 ≤ m → ¬ m.Prime → 4 ≤ OMA.S_oeis_a343020.tau m →
      2 ^ (4 * n - 2) ≤ m + 1 →
      OMA.S_oeis_a343020.tau (m + 1) = OMA.S_oeis_a343020.tau m ^ n → p ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343020.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a343020.main) :
    H1 ∧ H2 := by
  refine ⟨?_, ?_⟩
  · intro n p hn7 _ hp_least m hm4 _ _ _ hm_tau
    exact (hmain n p (by omega) hp_least).2 ⟨by omega, hm_tau⟩
  · intro n p hn8 _ hp_least m hm4 _ _ _ hm_tau
    exact (hmain n p (by omega) hp_least).2 ⟨by omega, hm_tau⟩

end OMA.R_oeis_a343020_R1
