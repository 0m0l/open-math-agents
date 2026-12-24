import OMAReductions.R_oeis_a192628_R1_H3_R1

-- Proof of oeis-a192628.R1.H3.R1.H1
-- Credit: @GusEllerm

namespace OMA.P_oeis_a192628_R1_H3_R1_H1

open OMA.S_oeis_a192628 PowerSeries Finset
open scoped Classical

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

private lemma ps_add_self (f : PowerSeries (ZMod 2)) : f + f = 0 := by
  ext n
  simp [zmod2_add_self]

private lemma ps_add_pow_two (f g : PowerSeries (ZMod 2)) : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
  have h : (f + g) ^ 2 = f ^ 2 + (f * g + f * g) + g ^ 2 := by ring
  rw [h, ps_add_self, add_zero]

private lemma coeff_sq_even (f : PowerSeries (ZMod 2)) (k : ℕ) :
    PowerSeries.coeff (2 * k) (f ^ 2) = PowerSeries.coeff k f := by
  rw [sq, PowerSeries.coeff_mul]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.HasAntidiagonal.antidiagonal (2 * k))
    (fun p => p.1 = p.2) (fun p => PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f)).symm
  rw [hsplit]
  have hdiag : ((Finset.HasAntidiagonal.antidiagonal (2 * k)).filter (fun p => p.1 = p.2)) = {(k, k)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have hoff : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (2 * k)).filter (fun p => ¬ p.1 = p.2),
      PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f = 0 := by
    let S := (Finset.HasAntidiagonal.antidiagonal (2 * k)).filter (fun p => ¬ p.1 = p.2)
    have hsplit2 := (Finset.sum_filter_add_sum_filter_not S (fun p => p.1 < p.2)
      (fun p => PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f)).symm
    rw [hsplit2]
    have hbij : ∑ p ∈ S.filter (fun p => p.1 < p.2),
        PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f =
      ∑ p ∈ S.filter (fun p => ¬ p.1 < p.2),
        PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
        omega
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro ⟨a, b⟩ hp
        simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        refine ⟨(b, a), ?_, rfl⟩
        simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        omega
      · intro ⟨a, b⟩ _
        exact mul_comm _ _
    rw [hbij, zmod2_add_self]
  rw [hdiag, hoff, add_zero, Finset.sum_singleton, zmod2_mul_self]

private lemma coeff_sq_odd (f : PowerSeries (ZMod 2)) (k : ℕ) :
    PowerSeries.coeff (2 * k + 1) (f ^ 2) = 0 := by
  rw [sq, PowerSeries.coeff_mul]
  let S := Finset.HasAntidiagonal.antidiagonal (2 * k + 1)
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun p => p.1 < p.2)
    (fun p => PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f)).symm
  rw [hsplit]
  have hbij : ∑ p ∈ S.filter (fun p => p.1 < p.2),
      PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f =
    ∑ p ∈ S.filter (fun p => ¬ p.1 < p.2),
      PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      omega
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro ⟨a, b⟩ hp
      simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      refine ⟨(b, a), ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    · intro ⟨a, b⟩ _
      exact mul_comm _ _
  rw [hbij, zmod2_add_self]

private lemma coeff_pow_two_eq (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (f ^ 2) = if 2 ∣ n then PowerSeries.coeff (n / 2) f else 0 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp [coeff_sq_even]
  · have hnd : ¬ 2 ∣ (2 * k + 1) := by omega
    simp [hnd, coeff_sq_odd]

private lemma coeff_pow_four_eq (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (f ^ 4) = if 4 ∣ n then PowerSeries.coeff (n / 4) f else 0 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, coeff_pow_two_eq]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2, coeff_pow_two_eq]
    obtain ⟨k, rfl⟩ := h2
    simp only [Nat.mul_div_right k (by norm_num : 0 < 2)]
    by_cases hk : 2 ∣ k
    · obtain ⟨m, rfl⟩ := hk
      have h4 : 4 ∣ 2 * (2 * m) := ⟨m, by ring⟩
      have hdiv : 2 * (2 * m) / 4 = m := by omega
      simp [h4, hdiv]
    · have h4 : ¬ 4 ∣ 2 * k := by omega
      simp [hk, h4]
  · have h4 : ¬ 4 ∣ n := by omega
    simp [h2, h4]

private lemma coeff_pow_eight_eq (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (f ^ 8) = if 8 ∣ n then PowerSeries.coeff (n / 8) f else 0 := by
  rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, coeff_pow_two_eq]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2, coeff_pow_four_eq]
    obtain ⟨k, rfl⟩ := h2
    simp only [Nat.mul_div_right k (by norm_num : 0 < 2)]
    by_cases hk : 4 ∣ k
    · obtain ⟨m, rfl⟩ := hk
      have h8 : 8 ∣ 2 * (4 * m) := ⟨m, by ring⟩
      have hdiv : 2 * (4 * m) / 8 = m := by omega
      simp [h8, hdiv]
    · have h8 : ¬ 8 ∣ 2 * k := by omega
      simp [hk, h8]
  · have h8 : ¬ 8 ∣ n := by omega
    simp [h2, h8]

private lemma coeff_pow_sixteen_eq (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (f ^ 16) = if 16 ∣ n then PowerSeries.coeff (n / 16) f else 0 := by
  rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, coeff_pow_two_eq]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2, coeff_pow_eight_eq]
    obtain ⟨k, rfl⟩ := h2
    simp only [Nat.mul_div_right k (by norm_num : 0 < 2)]
    by_cases hk : 8 ∣ k
    · obtain ⟨m, rfl⟩ := hk
      have h16 : 16 ∣ 2 * (8 * m) := ⟨m, by ring⟩
      have hdiv : 2 * (8 * m) / 16 = m := by omega
      simp [h16, hdiv]
    · have h16 : ¬ 16 ∣ 2 * k := by omega
      simp [hk, h16]
  · have h16 : ¬ 16 ∣ n := by omega
    simp [h2, h16]

private noncomputable def ψ : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun k => if ∃ m : ℕ, m * (m + 1) / 2 = k then 1 else 0

private noncomputable def E : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun k => if ∃ m : ℕ, m * (m + 1) / 2 = 2 * k then 1 else 0

private noncomputable def O : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun k => if ∃ m : ℕ, m * (m + 1) / 2 = 2 * k + 1 then 1 else 0

private lemma ψ_eq : ψ = E ^ 2 + PowerSeries.X * O ^ 2 := by
  ext n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp only [map_add, coeff_sq_even,       show ∀ m, PowerSeries.coeff (2 * m) (PowerSeries.X * O ^ 2) = 0 by
        intro m
        cases m with
        | zero => simp
        | succ m' =>
          rw [show 2 * (m' + 1) = (2 * m' + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
            coeff_sq_odd]]
    simp [ψ, E]
  · simp only [map_add, coeff_sq_odd, zero_add, PowerSeries.coeff_succ_X_mul, coeff_sq_even]
    simp [ψ, O]

private lemma odd_sigma_odd_iff (u : ℕ) (hu : Odd u) :
    ((ArithmeticFunction.sigma 1 u : ℕ) : ZMod 2) = 1 ↔ IsSquare u := by
  have hu_pos : 0 < u := hu.pos
  have hsum_mod : ((ArithmeticFunction.sigma 1 u : ℕ) : ZMod 2) = (u.divisors.card : ZMod 2) := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro d hd
    have hdu : d ∣ u := (Nat.mem_divisors.mp hd).1
    have hd_odd : Odd d := hu.of_dvd_nat hdu
    obtain ⟨m, rfl⟩ := hd_odd
    push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp [h2]
  rw [hsum_mod]
  have hcard : (u.divisors.card : ZMod 2) =
      ((u.divisors.filter (fun d => d * d = u)).card : ZMod 2) := by
    have hsplit := (Finset.card_filter_add_card_filter_not (s := u.divisors) (p := fun d => d * d = u)).symm
    have heven : ((u.divisors.filter (fun d => ¬ d * d = u)).card : ZMod 2) = 0 := by
      let S := u.divisors.filter (fun d => ¬ d * d = u)
      have hsplit2 := (Finset.card_filter_add_card_filter_not (s := S) (p := fun d => d < u / d)).symm
      have hbij : (S.filter (fun d => d < u / d)).card = (S.filter (fun d => ¬ d < u / d)).card := by
        refine Finset.card_bij (fun d _ => u / d) ?_ ?_ ?_
        · intro d hd
          simp only [S, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
          obtain ⟨⟨⟨hdvd, hne⟩, hnsq⟩, hlt⟩ := hd
          have hmul : d * (u / d) = u := Nat.mul_div_cancel' hdvd
          have hq_pos : 0 < u / d := by nlinarith
          have hq_dvd : u / d ∣ u := ⟨d, by linarith⟩
          have hdiv_back : u / (u / d) = d := by
            calc u / (u / d) = (d * (u / d)) / (u / d) := by rw [hmul]
              _ = d := Nat.mul_div_cancel d hq_pos
          refine ⟨⟨⟨hq_dvd, hne⟩, ?_⟩, ?_⟩
          · intro hqsq; apply hnsq; nlinarith
          · rw [hdiv_back]; omega
        · intro d₁ hd₁ d₂ hd₂ heq
          simp only [S, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
          have h1 := Nat.mul_div_cancel' hd₁.1.1.1
          have h2 := Nat.mul_div_cancel' hd₂.1.1.1
          have hpos : 0 < u / d₁ := by nlinarith
          rw [heq] at h1
          exact Nat.eq_of_mul_eq_mul_right (by rw [← heq]; exact hpos) (h1.trans h2.symm)
        · intro d hd
          simp only [S, Finset.mem_filter, Nat.mem_divisors] at hd
          obtain ⟨⟨⟨hdvd, hne⟩, hnsq⟩, hge⟩ := hd
          have hmul : d * (u / d) = u := Nat.mul_div_cancel' hdvd
          have hq_pos : 0 < u / d := by nlinarith
          have hq_dvd : u / d ∣ u := ⟨d, by linarith⟩
          have hdiv_back : u / (u / d) = d := by
            calc u / (u / d) = (d * (u / d)) / (u / d) := by rw [hmul]
              _ = d := Nat.mul_div_cancel d hq_pos
          have hne_q : u / d ≠ d := by intro h; apply hnsq; nlinarith
          refine ⟨u / d, ?_, hdiv_back⟩
          simp only [S, Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨⟨hq_dvd, hne⟩, fun hqsq => hnsq (by nlinarith)⟩, by rw [hdiv_back]; omega⟩
      rw [hsplit2, Nat.cast_add, hbij, zmod2_add_self]
    rw [hsplit, Nat.cast_add, heven, add_zero]
  rw [hcard]
  by_cases hsq : IsSquare u
  · obtain ⟨r, rfl⟩ := hsq
    have hset : (r * r).divisors.filter (fun d => d * d = r * r) = {r} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hdd⟩; nlinarith
      · rintro rfl; exact ⟨⟨⟨_, rfl⟩, hu_pos.ne'⟩, rfl⟩
    rw [hset]
    simp only [Finset.card_singleton, Nat.cast_one, true_iff]
    exact ⟨r, rfl⟩
  · have hset : u.divisors.filter (fun d => d * d = u) = ∅ := by
      ext d
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, hdd⟩
      exact hsq ⟨d, hdd.symm⟩
    rw [hset]
    simp [hsq]

private lemma sigma_mod2_iff (n : ℕ) (hn : 0 < n) :
    ((ArithmeticFunction.sigma 1 n : ℕ) : ZMod 2) = 1 ↔ ∃ s : ℕ, 0 < s ∧ (n = s ^ 2 ∨ n = 2 * s ^ 2) := by
  obtain ⟨a, u, hu_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hcop : (2 ^ a).Coprime u :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h; obtain ⟨m, hm⟩ := hu_odd; obtain ⟨k, hk⟩ := h; omega)).pow_left a
  have hmul : ArithmeticFunction.sigma 1 (2 ^ a * u) =
      ArithmeticFunction.sigma 1 (2 ^ a) * ArithmeticFunction.sigma 1 u :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hpow : ((ArithmeticFunction.sigma 1 (2 ^ a) : ℕ) : ZMod 2) = 1 := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.divisors_prime_pow Nat.prime_two,
      Finset.sum_map, Function.Embedding.coeFn_mk]
    have hgeom : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), 2 ^ i = 2 ^ (m + 1) - 1 := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
        omega
    rw [hgeom a]
    have hodd : Odd (2 ^ (a + 1) - 1) := by
      refine ⟨2 ^ a - 1, ?_⟩
      have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      have h2 : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
      omega
    obtain ⟨m, hm⟩ := hodd
    rw [hm]; push_cast; have h2 : (2 : ZMod 2) = 0 := rfl
    simp [h2]
  rw [hmul, Nat.cast_mul, hpow, one_mul, odd_sigma_odd_iff u hu_odd]
  constructor
  · rintro ⟨r, hr⟩
    have hr_pos : 0 < r := by
      by_contra h0; have : r = 0 := by omega
      subst this; simp at hr; exact hu_odd.pos.ne' hr
    rcases Nat.even_or_odd' a with ⟨b, rfl | rfl⟩
    · refine ⟨2 ^ b * r, by positivity, Or.inl ?_⟩
      rw [hr]; ring
    · refine ⟨2 ^ b * r, by positivity, Or.inr ?_⟩
      rw [hr]; ring
  · rintro ⟨s, hs, hsq | h2sq⟩
    · obtain ⟨b, t, ht_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hs.ne'
      have heq : 2 ^ a * u = 2 ^ (2 * b) * (t * t) := by
        rw [hsq]; ring
      have ht2_odd : Odd (t * t) := ht_odd.mul ht_odd
      have h2eq : a = 2 * b := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hdvd : 2 ∣ u := by
            have : 2 ^ a * u = 2 ^ a * (2 ^ (2 * b - a) * (t * t)) := by
              rw [heq]
              rw [← mul_assoc (2 ^ a), ← pow_add, Nat.add_sub_of_le (by omega)]
            have hu_eq : u = 2 ^ (2 * b - a) * (t * t) :=
              Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) this
            rw [hu_eq]
            exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
          obtain ⟨m, hm⟩ := hu_odd; obtain ⟨k, hk⟩ := hdvd; omega
        · have hdvd : 2 ∣ t * t := by
            have : 2 ^ (2 * b) * (2 ^ (a - 2 * b) * u) = 2 ^ (2 * b) * (t * t) := by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega), heq]
            have ht_eq : t * t = 2 ^ (a - 2 * b) * u :=
              (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (2 * b)) this).symm
            rw [ht_eq]
            exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
          obtain ⟨m, hm⟩ := ht2_odd; obtain ⟨k, hk⟩ := hdvd; omega
      rw [h2eq] at heq
      exact ⟨t, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (2 * b)) heq⟩
    · obtain ⟨b, t, ht_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hs.ne'
      have heq : 2 ^ a * u = 2 ^ (2 * b + 1) * (t * t) := by
        rw [h2sq]; ring
      have ht2_odd : Odd (t * t) := ht_odd.mul ht_odd
      have h2eq : a = 2 * b + 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hdvd : 2 ∣ u := by
            have : 2 ^ a * u = 2 ^ a * (2 ^ (2 * b + 1 - a) * (t * t)) := by
              rw [heq]
              rw [← mul_assoc (2 ^ a), ← pow_add, Nat.add_sub_of_le (by omega)]
            have hu_eq : u = 2 ^ (2 * b + 1 - a) * (t * t) :=
              Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) this
            rw [hu_eq]
            exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
          obtain ⟨m, hm⟩ := hu_odd; obtain ⟨k, hk⟩ := hdvd; omega
        · have hdvd : 2 ∣ t * t := by
            have : 2 ^ (2 * b + 1) * (2 ^ (a - (2 * b + 1)) * u) = 2 ^ (2 * b + 1) * (t * t) := by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega), heq]
            have ht_eq : t * t = 2 ^ (a - (2 * b + 1)) * u :=
              (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (2 * b + 1)) this).symm
            rw [ht_eq]
            exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
          obtain ⟨m, hm⟩ := ht2_odd; obtain ⟨k, hk⟩ := hdvd; omega
      rw [h2eq] at heq
      exact ⟨t, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (2 * b + 1)) heq⟩

private lemma zmod2_eq_iff (a b : ZMod 2) : a = b ↔ (a = 1 ↔ b = 1) := by
  have ha : a = 0 ∨ a = 1 := by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hb : b = 0 ∨ b = 1 := by
    fin_cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private lemma sigma_add_sq : S_oeis_a192628.Sigma + S_oeis_a192628.Sigma ^ 2 = PowerSeries.X * ψ ^ 8 := by
  ext n
  rcases n with _ | n
  · simp [S_oeis_a192628.Sigma, zmod2_add_self]
  · rcases Nat.even_or_odd' (n + 1) with ⟨k, hk | hk⟩
    · have hk_pos : 0 < k := by omega
      have hnd : ¬ 8 ∣ (2 * k - 1) := by omega
      have hrhs : PowerSeries.coeff (2 * k) (PowerSeries.X * ψ ^ 8) = 0 := by
        rw [show 2 * k = (2 * k - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
          coeff_pow_eight_eq, if_neg hnd]
      rw [hk, map_add, coeff_sq_even, hrhs]
      have hsame : PowerSeries.coeff (2 * k) S_oeis_a192628.Sigma = PowerSeries.coeff k S_oeis_a192628.Sigma := by
        rw [zmod2_eq_iff]
        simp only [S_oeis_a192628.Sigma, PowerSeries.coeff_mk, show 2 * k ≠ 0 by omega, hk_pos.ne', if_false,
          sigma_mod2_iff (2 * k) (by omega), sigma_mod2_iff k hk_pos]
        constructor
        · rintro ⟨s, hs, hsq | h2sq⟩
          · have h2s : 2 ∣ s := by
              have : 2 ∣ s ^ 2 := ⟨k, hsq.symm⟩
              exact Nat.prime_two.dvd_of_dvd_pow this
            obtain ⟨t, rfl⟩ := h2s
            exact ⟨t, by omega, Or.inr (by nlinarith)⟩
          · exact ⟨s, hs, Or.inl (by omega)⟩
        · rintro ⟨s, hs, hsq | h2sq⟩
          · exact ⟨s, hs, Or.inr (by omega)⟩
          · exact ⟨2 * s, by omega, Or.inl (by nlinarith)⟩
      rw [hsame, zmod2_add_self]
    · rw [hk, map_add, coeff_sq_odd, add_zero, PowerSeries.coeff_succ_X_mul, coeff_pow_eight_eq]
      rw [zmod2_eq_iff]
      simp only [S_oeis_a192628.Sigma, ψ, PowerSeries.coeff_mk, show 2 * k + 1 ≠ 0 by omega, if_false,
        sigma_mod2_iff (2 * k + 1) (by omega)]
      constructor
      · rintro ⟨s, hs, hsq | h2sq⟩
        · have hs_odd : Odd s := by
            by_contra he
            rw [Nat.not_odd_iff_even] at he
            obtain ⟨t, rfl⟩ := he
            have : (t + t) ^ 2 = 4 * (t * t) := by ring
            omega
          obtain ⟨m, rfl⟩ := hs_odd
          have h2k : 2 * k = 4 * (m * (m + 1)) := by nlinarith
          have h2dvd : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
          have h8 : 8 ∣ 2 * k := by
            obtain ⟨t, ht⟩ := h2dvd
            exact ⟨t, by omega⟩
          rw [if_pos h8]
          have hm : m * (m + 1) / 2 = 2 * k / 8 := by
            obtain ⟨t, ht⟩ := h2dvd
            omega
          rw [if_pos ⟨m, hm⟩]
        · omega
      · intro h
        split_ifs at h with h8 hex
        · obtain ⟨m, hm⟩ := hex
          refine ⟨2 * m + 1, by omega, Or.inl ?_⟩
          have h2dvd : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
          obtain ⟨t, ht⟩ := h2dvd
          have : m * (m + 1) / 2 = t := by omega
          have : 2 * k = 8 * t := by omega
          nlinarith
        · exact absurd h zero_ne_one
        · exact absurd h zero_ne_one

private lemma tri_even_bij (n : ℕ) :
    (∃ m : ℕ, m * (m + 1) / 2 = 2 * n) ↔ ∃ a : ℤ, a * (4 * a + 1) = (n : ℤ) := by
  constructor
  · rintro ⟨m, hm⟩
    have h2 : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
    have hmul : m * (m + 1) = 4 * n := by omega
    have hmod : m % 4 = 0 ∨ m % 4 = 3 := by
      have : (m % 4) * ((m + 1) % 4) % 4 = 0 := by
        rw [← Nat.mul_mod, hmul]; omega
      have hlt : m % 4 < 4 := Nat.mod_lt m (by omega)
      interval_cases h : m % 4 <;> omega
    rcases hmod with h0 | h3
    · set q := m / 4
      refine ⟨(q : ℕ), ?_⟩
      have hm4 : m = 4 * q := by omega
      zify at hmul hm4
      rw [hm4] at hmul
      linarith
    · set q := m / 4
      refine ⟨-((q + 1 : ℕ) : ℤ), ?_⟩
      have hm4 : m = 4 * q + 3 := by omega
      zify at hmul hm4
      rw [hm4] at hmul
      push_cast
      linarith
  · rintro ⟨a, ha⟩
    by_cases h0 : 0 ≤ a
    · refine ⟨(4 * a).toNat, ?_⟩
      have h1 : ((4 * a).toNat : ℤ) = 4 * a := Int.toNat_of_nonneg (by omega)
      have hmul : (4 * a).toNat * ((4 * a).toNat + 1) = 4 * n := by
        zify; rw [h1]; nlinarith
      omega
    · refine ⟨(-4 * a - 1).toNat, ?_⟩
      have h1 : ((-4 * a - 1).toNat : ℤ) = -4 * a - 1 := Int.toNat_of_nonneg (by omega)
      have hmul : (-4 * a - 1).toNat * ((-4 * a - 1).toNat + 1) = 4 * n := by
        zify; rw [h1]; nlinarith
      omega

private lemma tri_odd_bij (n : ℕ) :
    (∃ m : ℕ, m * (m + 1) / 2 = 2 * n + 1) ↔ ∃ b : ℤ, b * (4 * b + 3) = (n : ℤ) := by
  constructor
  · rintro ⟨m, hm⟩
    have h2 : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
    have hmul : m * (m + 1) = 4 * n + 2 := by omega
    have hmod : m % 4 = 1 ∨ m % 4 = 2 := by
      have : (m % 4) * ((m + 1) % 4) % 4 = 2 := by
        rw [← Nat.mul_mod, hmul]; omega
      have hlt : m % 4 < 4 := Nat.mod_lt m (by omega)
      interval_cases h : m % 4 <;> omega
    rcases hmod with h1 | h2
    · set q := m / 4
      refine ⟨(q : ℕ), ?_⟩
      have hm4 : m = 4 * q + 1 := by omega
      zify at hmul hm4
      rw [hm4] at hmul
      linarith
    · set q := m / 4
      refine ⟨-((q + 1 : ℕ) : ℤ), ?_⟩
      have hm4 : m = 4 * q + 2 := by omega
      zify at hmul hm4
      rw [hm4] at hmul
      push_cast
      linarith
  · rintro ⟨b, hb⟩
    by_cases h0 : 0 ≤ b
    · refine ⟨(4 * b + 1).toNat, ?_⟩
      have h1 : ((4 * b + 1).toNat : ℤ) = 4 * b + 1 := Int.toNat_of_nonneg (by omega)
      have hmul : (4 * b + 1).toNat * ((4 * b + 1).toNat + 1) = 4 * n + 2 := by
        zify; rw [h1]; nlinarith
      omega
    · refine ⟨(-4 * b - 2).toNat, ?_⟩
      have h1 : ((-4 * b - 2).toNat : ℤ) = -4 * b - 2 := Int.toNat_of_nonneg (by omega)
      have hmul : (-4 * b - 2).toNat * ((-4 * b - 2).toNat + 1) = 4 * n + 2 := by
        zify; rw [h1]; nlinarith
      omega

private lemma quad_a_inj {a₁ a₂ : ℤ} (h : a₁ * (4 * a₁ + 1) = a₂ * (4 * a₂ + 1)) : a₁ = a₂ := by
  have hf : (a₁ - a₂) * (4 * (a₁ + a₂) + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hf with h1 | h2
  · omega
  · omega

private lemma quad_b_inj {b₁ b₂ : ℤ} (h : b₁ * (4 * b₁ + 3) = b₂ * (4 * b₂ + 3)) : b₁ = b₂ := by
  have hf : (b₁ - b₂) * (4 * (b₁ + b₂) + 3) = 0 := by linarith
  rcases mul_eq_zero.mp hf with h1 | h2
  · omega
  · omega

private lemma tri_inj {r₁ r₂ : ℕ} (h : r₁ * (r₁ + 1) / 2 = r₂ * (r₂ + 1) / 2) : r₁ = r₂ := by
  have h1 : 2 ∣ r₁ * (r₁ + 1) := Nat.even_mul_succ_self r₁ |>.two_dvd
  have h2 : 2 ∣ r₂ * (r₂ + 1) := Nat.even_mul_succ_self r₂ |>.two_dvd
  have heq : r₁ * (r₁ + 1) = r₂ * (r₂ + 1) := by omega
  nlinarith

private lemma quad_ab_bounds {a b : ℤ} {n : ℕ}
    (h : a * (4 * a + 1) + b * (4 * b + 3) = (n : ℤ)) :
    (-(n : ℤ) - 1 ≤ a ∧ a ≤ (n : ℤ) + 1) ∧ (-(n : ℤ) - 1 ≤ b ∧ b ≤ (n : ℤ) + 1) := by
  have ha0 : 0 ≤ a * (4 * a + 1) := by nlinarith [sq_nonneg a]
  have hb0 : 0 ≤ b * (4 * b + 3) := by rcases le_or_gt 0 b with h' | h' <;> nlinarith
  have ha_le : a * (4 * a + 1) ≤ (n : ℤ) := by omega
  have hb_le : b * (4 * b + 3) ≤ (n : ℤ) := by omega
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

private lemma card_L_eq_card_R (n : ℕ) :
    (((Finset.Icc (-(n : ℤ) - 1) (n + 1)) ×ˢ (Finset.Icc (-(n : ℤ) - 1) (n + 1))).filter
      (fun p => p.1 * (4 * p.1 + 1) + p.2 * (4 * p.2 + 3) = (n : ℤ))).card =
    (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
      (fun p => p.1 * (p.1 + 1) / 2 + 2 * (p.2 * (p.2 + 1)) = n)).card := by
  refine Finset.card_bij
    (fun p _ => (((4 * (p.1 - p.2) - 1).natAbs - 1) / 2, ((2 * (p.1 + p.2) + 1).natAbs - 1) / 2))
    ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    set x : ℤ := 4 * (a - b) - 1
    set y : ℤ := 2 * (a + b) + 1
    set r : ℕ := (x.natAbs - 1) / 2
    set s : ℕ := (y.natAbs - 1) / 2
    have hx_odd : x.natAbs % 2 = 1 := by
      have : x % 2 = 1 := by omega
      omega
    have hy_odd : y.natAbs % 2 = 1 := by
      have : y % 2 = 1 := by omega
      omega
    have hr_eq : (2 * r + 1 : ℤ) = (x.natAbs : ℤ) := by omega
    have hs_eq : (2 * s + 1 : ℤ) = (y.natAbs : ℤ) := by omega
    have hsq_eq : ((2 * r + 1 : ℤ) ^ 2 + 4 * (2 * s + 1 : ℤ) ^ 2) = 8 * (n : ℤ) + 5 := by
      rw [hr_eq, hs_eq, Int.natAbs_sq, Int.natAbs_sq]
      dsimp only [x, y]
      nlinarith [hp.2]
    have h2r : 2 ∣ r * (r + 1) := Nat.even_mul_succ_self r |>.two_dvd
    obtain ⟨t, ht⟩ := h2r
    have hdiv : r * (r + 1) / 2 = t := by omega
    have hsum_rs : r * (r + 1) / 2 + 2 * (s * (s + 1)) = n := by
      have hcast : 8 * ((r * (r + 1) / 2 + 2 * (s * (s + 1)) : ℕ) : ℤ) + 5 = 8 * (n : ℤ) + 5 := by
        rw [hdiv]
        push_cast
        have htz : (r : ℤ) * ((r : ℤ) + 1) = 2 * (t : ℤ) := by exact_mod_cast ht
        nlinarith [hsq_eq, htz]
      omega
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have hrle : r ≤ t := by nlinarith
    have hsle : s ≤ 2 * (s * (s + 1)) := by nlinarith
    exact ⟨⟨by omega, by omega⟩, hsum_rs⟩
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    set x₁ : ℤ := 4 * (a₁ - b₁) - 1
    set x₂ : ℤ := 4 * (a₂ - b₂) - 1
    set y₁ : ℤ := 2 * (a₁ + b₁) + 1
    set y₂ : ℤ := 2 * (a₂ + b₂) + 1
    have hx_abs : x₁.natAbs = x₂.natAbs := by
      have : x₁ % 2 = 1 := by omega
      have : x₂ % 2 = 1 := by omega
      omega
    have hy_abs : y₁.natAbs = y₂.natAbs := by
      have : y₁ % 2 = 1 := by omega
      have : y₂ % 2 = 1 := by omega
      omega
    have hx_eq : x₁ = x₂ := by
      rcases Int.natAbs_eq_natAbs_iff.mp hx_abs with h | h
      · exact h
      · omega
    have hy_eq : y₁ = y₂ := by
      rcases Int.natAbs_eq_natAbs_iff.mp hy_abs with h | h
      · exact h
      · omega
    exact Prod.ext (by omega) (by omega)
  · intro ⟨r, s⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    set X : ℤ := 2 * (r : ℤ) + 1
    set Y : ℤ := 2 * (s : ℤ) + 1
    set x : ℤ := if X % 4 = 3 then X else -X
    have hx_mod : x % 4 = 3 := by dsimp only [x, X]; omega
    have hx_abs : x.natAbs = 2 * r + 1 := by
      dsimp only [x, X]
      split_ifs <;> omega
    set d : ℤ := (x + 1) / 4
    have hd_eq : 4 * d - 1 = x := by dsimp only [d]; omega
    set y : ℤ := if (s : ℤ) % 2 = d % 2 then Y else -Y
    have hy_abs : y.natAbs = 2 * s + 1 := by
      dsimp only [y, Y]
      split_ifs <;> omega
    set e : ℤ := (y - 1) / 2
    have he_eq : 2 * e + 1 = y := by dsimp only [e, y, Y]; split_ifs <;> omega
    have hed : e % 2 = d % 2 := by dsimp only [e, y, Y]; split_ifs <;> omega
    set a : ℤ := (e + d) / 2
    set b : ℤ := (e - d) / 2
    have hab_sum : a + b = e := by dsimp only [a, b]; omega
    have hab_sub : a - b = d := by dsimp only [a, b]; omega
    have h2r : 2 ∣ r * (r + 1) := Nat.even_mul_succ_self r |>.two_dvd
    have hsum_ab : a * (4 * a + 1) + b * (4 * b + 3) = (n : ℤ) := by
      have hx2 : x ^ 2 = X ^ 2 := by dsimp only [x]; split_ifs <;> ring
      have hy2 : y ^ 2 = Y ^ 2 := by dsimp only [y]; split_ifs <;> ring
      have hquad : x ^ 2 + 4 * y ^ 2 = 8 * (a * (4 * a + 1) + b * (4 * b + 3)) + 5 := by
        rw [← hd_eq, ← he_eq, ← hab_sum, ← hab_sub]; ring
      obtain ⟨t, ht⟩ := h2r
      have hdiv : r * (r + 1) / 2 = t := by omega
      have htz : (r : ℤ) * ((r : ℤ) + 1) = 2 * (t : ℤ) := by exact_mod_cast ht
      have hnz : (t : ℤ) + 2 * ((s : ℤ) * ((s : ℤ) + 1)) = (n : ℤ) := by
        have := hp.2; rw [hdiv] at this; exact_mod_cast this
      have hXY : X ^ 2 + 4 * Y ^ 2 = 8 * (n : ℤ) + 5 := by
        dsimp only [X, Y]; nlinarith [htz, hnz]
      linarith
    refine ⟨(a, b), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨quad_ab_bounds hsum_ab, hsum_ab⟩
    · simp only [Prod.mk.injEq]
      have hx' : 4 * (a - b) - 1 = x := by rw [hab_sub, hd_eq]
      have hy' : 2 * (a + b) + 1 = y := by rw [hab_sum, he_eq]
      rw [hx', hy', hx_abs, hy_abs]
      omega

private lemma E_mul_O_eq : E * O = ψ ^ 5 := by
  rw [show (5 : ℕ) = 1 + 4 by norm_num, pow_add, pow_one]
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  let L := ((Finset.Icc (-(n : ℤ) - 1) (n + 1)) ×ˢ (Finset.Icc (-(n : ℤ) - 1) (n + 1))).filter
    (fun p => p.1 * (4 * p.1 + 1) + p.2 * (4 * p.2 + 3) = (n : ℤ))
  let R := ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    (fun p => p.1 * (p.1 + 1) / 2 + 2 * (p.2 * (p.2 + 1)) = n)
  have hL : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff p.1 E * PowerSeries.coeff p.2 O =
      (L.card : ZMod 2) := by
    have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff p.1 E * PowerSeries.coeff p.2 O =
        (((Finset.HasAntidiagonal.antidiagonal n).filter
          (fun p => (∃ a : ℤ, a * (4 * a + 1) = (p.1 : ℤ)) ∧
                    (∃ b : ℤ, b * (4 * b + 3) = (p.2 : ℤ)))).card : ZMod 2) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl ?_
      intro ⟨i, j⟩ _
      simp only [E, O, PowerSeries.coeff_mk, tri_even_bij, tri_odd_bij]
      by_cases h1 : ∃ a : ℤ, a * (4 * a + 1) = (i : ℤ) <;>
      by_cases h2 : ∃ b : ℤ, b * (4 * b + 3) = (j : ℤ) <;>
      simp [h1, h2]
    rw [hsum]
    congr 1
    symm
    refine Finset.card_bij (fun p _ => ((p.1 * (4 * p.1 + 1)).toNat, (p.2 * (4 * p.2 + 3)).toNat))
      ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [L, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      have ha0 : 0 ≤ a * (4 * a + 1) := by nlinarith [sq_nonneg a]
      have hb0 : 0 ≤ b * (4 * b + 3) := by
        rcases le_or_gt 0 b with h | h
        · nlinarith
        · nlinarith
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      refine ⟨?_, ⟨a, Int.toNat_of_nonneg ha0 |>.symm⟩, ⟨b, Int.toNat_of_nonneg hb0 |>.symm⟩⟩
      zify
      rw [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0]
      exact hp.2
    · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      simp only [Prod.mk.injEq] at heq
      have ha1 : 0 ≤ a₁ * (4 * a₁ + 1) := by nlinarith [sq_nonneg a₁]
      have ha2 : 0 ≤ a₂ * (4 * a₂ + 1) := by nlinarith [sq_nonneg a₂]
      have hb1 : 0 ≤ b₁ * (4 * b₁ + 3) := by rcases le_or_gt 0 b₁ with h | h <;> nlinarith
      have hb2 : 0 ≤ b₂ * (4 * b₂ + 3) := by rcases le_or_gt 0 b₂ with h | h <;> nlinarith
      have hza : a₁ * (4 * a₁ + 1) = a₂ * (4 * a₂ + 1) := by
        rw [← Int.toNat_of_nonneg ha1, ← Int.toNat_of_nonneg ha2, heq.1]
      have hzb : b₁ * (4 * b₁ + 3) = b₂ * (4 * b₂ + 3) := by
        rw [← Int.toNat_of_nonneg hb1, ← Int.toNat_of_nonneg hb2, heq.2]
      exact Prod.ext (quad_a_inj hza) (quad_b_inj hzb)
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      obtain ⟨hij, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hp
      refine ⟨(a, b), ?_, ?_⟩
      · simp only [L, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
        · nlinarith
        · nlinarith
        · nlinarith
        · nlinarith
        · omega
      · ext <;> simp [ha, hb]
  have hR : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff p.1 ψ * PowerSeries.coeff p.2 (ψ ^ 4) =
      (R.card : ZMod 2) := by
    have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff p.1 ψ * PowerSeries.coeff p.2 (ψ ^ 4) =
        (((Finset.HasAntidiagonal.antidiagonal n).filter
          (fun p => (∃ r : ℕ, r * (r + 1) / 2 = p.1) ∧
                    (∃ s : ℕ, 2 * (s * (s + 1)) = p.2))).card : ZMod 2) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl ?_
      intro ⟨i, j⟩ _
      rw [coeff_pow_four_eq]
      simp only [ψ, PowerSeries.coeff_mk]
      have hiff : (4 ∣ j ∧ ∃ s : ℕ, s * (s + 1) / 2 = j / 4) ↔ ∃ s : ℕ, 2 * (s * (s + 1)) = j := by
        constructor
        · rintro ⟨⟨k, rfl⟩, s, hs⟩
          have h2 : 2 ∣ s * (s + 1) := Nat.even_mul_succ_self s |>.two_dvd
          exact ⟨s, by omega⟩
        · rintro ⟨s, rfl⟩
          have h2 : 2 ∣ s * (s + 1) := Nat.even_mul_succ_self s |>.two_dvd
          obtain ⟨t, ht⟩ := h2
          exact ⟨⟨t, by omega⟩, s, by omega⟩
      by_cases h1 : ∃ r : ℕ, r * (r + 1) / 2 = i <;>
      by_cases h2 : ∃ s : ℕ, 2 * (s * (s + 1)) = j
      · have h2' := hiff.mpr h2
        simp [h1, h2, h2'.1, h2'.2]
      · have h2' : ¬ (4 ∣ j ∧ ∃ s : ℕ, s * (s + 1) / 2 = j / 4) := fun hh => h2 (hiff.mp hh)
        by_cases h4 : 4 ∣ j
        · have hns : ¬ ∃ s : ℕ, s * (s + 1) / 2 = j / 4 := fun hs => h2' ⟨h4, hs⟩
          simp [h1, h2, h4, hns]
        · simp [h1, h2, h4]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [hsum]
    congr 1
    symm
    refine Finset.card_bij (fun p _ => (p.1 * (p.1 + 1) / 2, 2 * (p.2 * (p.2 + 1)))) ?_ ?_ ?_
    · intro ⟨r, s⟩ hp
      simp only [R, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨hp.2, ⟨r, rfl⟩, ⟨s, rfl⟩⟩
    · intro ⟨r₁, s₁⟩ _ ⟨r₂, s₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (tri_inj heq.1) (by nlinarith)
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      obtain ⟨hij, ⟨r, rfl⟩, ⟨s, rfl⟩⟩ := hp
      refine ⟨(r, s), ?_, rfl⟩
      simp only [R, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      have h2r : 2 ∣ r * (r + 1) := Nat.even_mul_succ_self r |>.two_dvd
      obtain ⟨t, ht⟩ := h2r
      have hdiv : r * (r + 1) / 2 = t := by omega
      have hrle : r ≤ t := by nlinarith
      have hsle : s ≤ 2 * (s * (s + 1)) := by nlinarith
      exact ⟨⟨by omega, by omega⟩, hij⟩
  rw [hL, hR]
  congr 1
  exact card_L_eq_card_R n

private lemma unique_add_sq {f g : PowerSeries (ZMod 2)}
    (heq : f + f ^ 2 = g + g ^ 2) (h0 : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) :
    f = g := by
  have hh : (f + g) + (f + g) ^ 2 = 0 := by
    rw [ps_add_pow_two]
    calc
      f + g + (f ^ 2 + g ^ 2) = (f + f ^ 2) + (g + g ^ 2) := by ring
      _ = (g + g ^ 2) + (g + g ^ 2) := by rw [heq]
      _ = 0 := ps_add_self _
  have hzero : f + g = 0 := by
    ext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hcoeff : PowerSeries.coeff n (f + g) + PowerSeries.coeff n ((f + g) ^ 2) = 0 := by
        rw [← map_add, hh, map_zero]
      have heq_sq : PowerSeries.coeff n (f + g) = PowerSeries.coeff n ((f + g) ^ 2) := by
        have h1 := congrArg (· + PowerSeries.coeff n ((f + g) ^ 2)) hcoeff
        rw [add_assoc, zmod2_add_self, add_zero, zero_add] at h1
        exact h1
      rw [heq_sq]
      cases n with
      | zero =>
        rw [coeff_sq_even (f + g) 0, PowerSeries.coeff_zero_eq_constantCoeff, map_add, h0,
          zmod2_add_self, map_zero]
      | succ m =>
        rcases Nat.even_or_odd' (m + 1) with ⟨k, hk | hk⟩
        · rw [hk, coeff_sq_even, ih k (by omega), map_zero, map_zero]
        · rw [hk, coeff_sq_odd, map_zero]
  have hfg : f = g := by
    have h1 := congrArg (· + g) hzero
    rw [add_assoc, ps_add_self, add_zero, zero_add] at h1
    exact h1
  exact hfg

private lemma isUnit_of_const_one {f : PowerSeries (ZMod 2)}
    (h : PowerSeries.constantCoeff f = 1) : IsUnit f := by
  rw [PowerSeries.isUnit_iff_constantCoeff, h]
  exact isUnit_one

private lemma const_ψ : PowerSeries.constantCoeff ψ = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [ψ, PowerSeries.coeff_mk]
  rw [if_pos ⟨0, by omega⟩]

private lemma const_E : PowerSeries.constantCoeff E = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [E, PowerSeries.coeff_mk]
  rw [if_pos ⟨0, by omega⟩]

private lemma const_O : PowerSeries.constantCoeff O = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [O, PowerSeries.coeff_mk]
  rw [if_pos ⟨1, by omega⟩]

private lemma const_Sigma : PowerSeries.constantCoeff S_oeis_a192628.Sigma = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [S_oeis_a192628.Sigma]

private lemma O_mul_Sigma : O * S_oeis_a192628.Sigma = E * ψ ^ 4 := by
  have hOO : O * O⁻¹ = 1 := PowerSeries.mul_inv_cancel O (by rw [const_O]; exact one_ne_zero)
  let S' : PowerSeries (ZMod 2) := E * ψ ^ 4 * O⁻¹
  have hS'_eq : S' + S' ^ 2 = PowerSeries.X * ψ ^ 8 := by
    have hmul : O ^ 2 * (S' + S' ^ 2) = O ^ 2 * (PowerSeries.X * ψ ^ 8) := by
      have h1 : O ^ 2 * S' = O * (E * ψ ^ 4) := by
        dsimp only [S']
        calc
          O ^ 2 * (E * ψ ^ 4 * O⁻¹) = O * (E * ψ ^ 4) * (O * O⁻¹) := by ring
          _ = O * (E * ψ ^ 4) * 1 := by rw [hOO]
          _ = O * (E * ψ ^ 4) := mul_one _
      have h2 : O ^ 2 * S' ^ 2 = E ^ 2 * ψ ^ 8 := by
        dsimp only [S']
        calc
          O ^ 2 * (E * ψ ^ 4 * O⁻¹) ^ 2 = (E ^ 2 * ψ ^ 8) * (O * O⁻¹) ^ 2 := by ring
          _ = (E ^ 2 * ψ ^ 8) * 1 ^ 2 := by rw [hOO]
          _ = E ^ 2 * ψ ^ 8 := by ring
      rw [mul_add, h1, h2]
      have hEO : O * (E * ψ ^ 4) = ψ * ψ ^ 8 := by
        calc
          O * (E * ψ ^ 4) = (E * O) * ψ ^ 4 := by ring
          _ = ψ ^ 5 * ψ ^ 4 := by rw [E_mul_O_eq]
          _ = ψ * ψ ^ 8 := by ring
      rw [hEO, ← add_mul, ψ_eq]
      have hcancel : (E ^ 2 + PowerSeries.X * O ^ 2) + E ^ 2 = PowerSeries.X * O ^ 2 := by
        calc
          (E ^ 2 + PowerSeries.X * O ^ 2) + E ^ 2 = (E ^ 2 + E ^ 2) + PowerSeries.X * O ^ 2 := by ring
          _ = 0 + PowerSeries.X * O ^ 2 := by rw [ps_add_self]
          _ = PowerSeries.X * O ^ 2 := zero_add _
      rw [hcancel]
      ring
    have hO2 : O ^ 2 * (O⁻¹) ^ 2 = 1 := by
      calc O ^ 2 * (O⁻¹) ^ 2 = (O * O⁻¹) ^ 2 := by ring
        _ = 1 := by rw [hOO, one_pow]
    calc
      S' + S' ^ 2 = (O ^ 2 * (O⁻¹) ^ 2) * (S' + S' ^ 2) := by rw [hO2, one_mul]
      _ = (O⁻¹) ^ 2 * (O ^ 2 * (S' + S' ^ 2)) := by ring
      _ = (O⁻¹) ^ 2 * (O ^ 2 * (PowerSeries.X * ψ ^ 8)) := by rw [hmul]
      _ = (O ^ 2 * (O⁻¹) ^ 2) * (PowerSeries.X * ψ ^ 8) := by ring
      _ = PowerSeries.X * ψ ^ 8 := by rw [hO2, one_mul]
  have hconst_Oinv : PowerSeries.constantCoeff O⁻¹ = 1 := by
    have h := congrArg PowerSeries.constantCoeff hOO
    rw [map_mul, map_one, const_O, one_mul] at h
    exact h
  have hconst_S' : PowerSeries.constantCoeff S' = 1 := by
    dsimp only [S']
    simp [const_E, const_ψ, hconst_Oinv]
  have hSigma_eq : S_oeis_a192628.Sigma = S' :=
    unique_add_sq (sigma_add_sq.trans hS'_eq.symm) (const_Sigma.trans hconst_S'.symm)
  rw [hSigma_eq]
  dsimp only [S']
  calc
    O * (E * ψ ^ 4 * O⁻¹) = (E * ψ ^ 4) * (O * O⁻¹) := by ring
    _ = E * ψ ^ 4 := by rw [hOO, mul_one]

private lemma ψ_mul_Sigma : ψ * S_oeis_a192628.Sigma = E ^ 2 := by
  have h : ψ ^ 4 * (ψ * S_oeis_a192628.Sigma) = ψ ^ 4 * E ^ 2 := by
    calc
      ψ ^ 4 * (ψ * S_oeis_a192628.Sigma) = ψ ^ 5 * S_oeis_a192628.Sigma := by ring
      _ = (E * O) * S_oeis_a192628.Sigma := by rw [E_mul_O_eq]
      _ = E * (O * S_oeis_a192628.Sigma) := by ring
      _ = E * (E * ψ ^ 4) := by rw [O_mul_Sigma]
      _ = ψ ^ 4 * E ^ 2 := by ring
  have hψinv : ψ * ψ⁻¹ = 1 := PowerSeries.mul_inv_cancel ψ (by rw [const_ψ]; exact one_ne_zero)
  have h4 : ψ ^ 4 * (ψ⁻¹) ^ 4 = 1 := by
    calc ψ ^ 4 * (ψ⁻¹) ^ 4 = (ψ * ψ⁻¹) ^ 4 := by ring
      _ = 1 := by rw [hψinv, one_pow]
  calc
    ψ * S_oeis_a192628.Sigma = (ψ ^ 4 * (ψ⁻¹) ^ 4) * (ψ * S_oeis_a192628.Sigma) := by rw [h4, one_mul]
    _ = (ψ⁻¹) ^ 4 * (ψ ^ 4 * (ψ * S_oeis_a192628.Sigma)) := by ring
    _ = (ψ⁻¹) ^ 4 * (ψ ^ 4 * E ^ 2) := by rw [h]
    _ = (ψ ^ 4 * (ψ⁻¹) ^ 4) * E ^ 2 := by ring
    _ = E ^ 2 := by rw [h4, one_mul]

theorem proof : OMA.R_oeis_a192628_R1_H3_R1.H1 := by
  intro k
  change PowerSeries.coeff (16 * k + 7) S_oeis_a192628.Sigma⁻¹ ≠ 0 ↔ PowerSeries.coeff k (ψ ^ 4 * E⁻¹) ≠ 0
  have hSinv : S_oeis_a192628.Sigma * S_oeis_a192628.Sigma⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel S_oeis_a192628.Sigma (by rw [const_Sigma]; exact one_ne_zero)
  have hEinv : E * E⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel E (by rw [const_E]; exact one_ne_zero)
  have hrec : S_oeis_a192628.Sigma⁻¹ = 1 + PowerSeries.X * ψ ^ 8 * (S_oeis_a192628.Sigma⁻¹) ^ 2 := by
    have hmul2 := congrArg (fun z => z * (S_oeis_a192628.Sigma⁻¹) ^ 2) sigma_add_sq
    have hlhs2 : (S_oeis_a192628.Sigma + S_oeis_a192628.Sigma ^ 2) * (S_oeis_a192628.Sigma⁻¹) ^ 2 = S_oeis_a192628.Sigma⁻¹ + 1 := by
      calc
        (S_oeis_a192628.Sigma + S_oeis_a192628.Sigma ^ 2) * (S_oeis_a192628.Sigma⁻¹) ^ 2
          = (S_oeis_a192628.Sigma * S_oeis_a192628.Sigma⁻¹) * S_oeis_a192628.Sigma⁻¹ + (S_oeis_a192628.Sigma * S_oeis_a192628.Sigma⁻¹) ^ 2 := by ring
        _ = 1 * S_oeis_a192628.Sigma⁻¹ + 1 ^ 2 := by rw [hSinv]
        _ = S_oeis_a192628.Sigma⁻¹ + 1 := by ring
    rw [hlhs2] at hmul2
    have hadd := congrArg (· + 1) hmul2
    rw [add_assoc, show (1 : PowerSeries (ZMod 2)) + 1 = 0 from ps_add_self 1, add_zero, add_comm] at hadd
    exact hadd
  have hrec2 : (S_oeis_a192628.Sigma⁻¹) ^ 2 = 1 + PowerSeries.X ^ 2 * ψ ^ 16 * (S_oeis_a192628.Sigma⁻¹) ^ 4 := by
    conv_lhs => rw [hrec]
    rw [ps_add_pow_two, one_pow]
    ring
  have hrec4 : (S_oeis_a192628.Sigma⁻¹) ^ 4 = 1 + PowerSeries.X ^ 4 * ψ ^ 32 * (S_oeis_a192628.Sigma⁻¹) ^ 8 := by
    have : (S_oeis_a192628.Sigma⁻¹) ^ 4 = ((S_oeis_a192628.Sigma⁻¹) ^ 2) ^ 2 := by ring
    rw [this, hrec2, ps_add_pow_two, one_pow]
    ring
  have hTsq : ψ ^ 7 * S_oeis_a192628.Sigma⁻¹ = (ψ ^ 4 * E⁻¹) ^ 2 := by
    have hmul : (ψ * S_oeis_a192628.Sigma) * (ψ ^ 7 * S_oeis_a192628.Sigma⁻¹) = (ψ * S_oeis_a192628.Sigma) * (ψ ^ 4 * E⁻¹) ^ 2 := by
      have hl : (ψ * S_oeis_a192628.Sigma) * (ψ ^ 7 * S_oeis_a192628.Sigma⁻¹) = ψ ^ 8 := by
        calc
          (ψ * S_oeis_a192628.Sigma) * (ψ ^ 7 * S_oeis_a192628.Sigma⁻¹) = ψ ^ 8 * (S_oeis_a192628.Sigma * S_oeis_a192628.Sigma⁻¹) := by ring
          _ = ψ ^ 8 := by rw [hSinv, mul_one]
      have hr : (ψ * S_oeis_a192628.Sigma) * (ψ ^ 4 * E⁻¹) ^ 2 = ψ ^ 8 := by
        rw [ψ_mul_Sigma]
        calc
          E ^ 2 * (ψ ^ 4 * E⁻¹) ^ 2 = ψ ^ 8 * (E * E⁻¹) ^ 2 := by ring
          _ = ψ ^ 8 := by rw [hEinv, one_pow, mul_one]
      rw [hl, hr]
    have hψinv : ψ * ψ⁻¹ = 1 := PowerSeries.mul_inv_cancel ψ (by rw [const_ψ]; exact one_ne_zero)
    have hunit : (ψ * S_oeis_a192628.Sigma) * (ψ⁻¹ * S_oeis_a192628.Sigma⁻¹) = 1 := by
      calc (ψ * S_oeis_a192628.Sigma) * (ψ⁻¹ * S_oeis_a192628.Sigma⁻¹) = (ψ * ψ⁻¹) * (S_oeis_a192628.Sigma * S_oeis_a192628.Sigma⁻¹) := by ring
        _ = 1 := by rw [hψinv, hSinv, mul_one]
    calc
      ψ ^ 7 * S_oeis_a192628.Sigma⁻¹ = ((ψ * S_oeis_a192628.Sigma) * (ψ⁻¹ * S_oeis_a192628.Sigma⁻¹)) * (ψ ^ 7 * S_oeis_a192628.Sigma⁻¹) := by rw [hunit, one_mul]
      _ = (ψ⁻¹ * S_oeis_a192628.Sigma⁻¹) * ((ψ * S_oeis_a192628.Sigma) * (ψ ^ 7 * S_oeis_a192628.Sigma⁻¹)) := by ring
      _ = (ψ⁻¹ * S_oeis_a192628.Sigma⁻¹) * ((ψ * S_oeis_a192628.Sigma) * (ψ ^ 4 * E⁻¹) ^ 2) := by rw [hmul]
      _ = ((ψ * S_oeis_a192628.Sigma) * (ψ⁻¹ * S_oeis_a192628.Sigma⁻¹)) * (ψ ^ 4 * E⁻¹) ^ 2 := by ring
      _ = (ψ ^ 4 * E⁻¹) ^ 2 := by rw [hunit, one_mul]
  have hexpand : S_oeis_a192628.Sigma⁻¹ = 1 + PowerSeries.X * ψ ^ 8 + PowerSeries.X ^ 3 * (ψ ^ 3) ^ 8 +
      PowerSeries.X ^ 7 * (ψ ^ 4 * E⁻¹) ^ 16 := by
    calc
      S_oeis_a192628.Sigma⁻¹ = 1 + PowerSeries.X * ψ ^ 8 * (1 + PowerSeries.X ^ 2 * ψ ^ 16 *
          (1 + PowerSeries.X ^ 4 * ψ ^ 32 * (S_oeis_a192628.Sigma⁻¹) ^ 8)) := by
        rw [← hrec4, ← hrec2, ← hrec]
      _ = 1 + PowerSeries.X * ψ ^ 8 + PowerSeries.X ^ 3 * (ψ ^ 3) ^ 8 +
          PowerSeries.X ^ 7 * (ψ ^ 7 * S_oeis_a192628.Sigma⁻¹) ^ 8 := by ring
      _ = 1 + PowerSeries.X * ψ ^ 8 + PowerSeries.X ^ 3 * (ψ ^ 3) ^ 8 +
          PowerSeries.X ^ 7 * (ψ ^ 4 * E⁻¹) ^ 16 := by rw [hTsq]; ring
  have hcoeff : PowerSeries.coeff (16 * k + 7) S_oeis_a192628.Sigma⁻¹ = PowerSeries.coeff k (ψ ^ 4 * E⁻¹) := by
    rw [hexpand]
    simp only [map_add]
    have c1 : PowerSeries.coeff (16 * k + 7) (1 : PowerSeries (ZMod 2)) = 0 := by
      rw [PowerSeries.coeff_one, if_neg (by omega)]
    have c2 : PowerSeries.coeff (16 * k + 7) (PowerSeries.X * ψ ^ 8) = 0 := by
      rw [show 16 * k + 7 = (16 * k + 6) + 1 by omega, PowerSeries.coeff_succ_X_mul,
        coeff_pow_eight_eq, if_neg (by omega)]
    have c3 : PowerSeries.coeff (16 * k + 7) (PowerSeries.X ^ 3 * (ψ ^ 3) ^ 8) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega),
        show 16 * k + 7 - 3 = 16 * k + 4 by omega, coeff_pow_eight_eq, if_neg (by omega)]
    have c4 : PowerSeries.coeff (16 * k + 7) (PowerSeries.X ^ 7 * (ψ ^ 4 * E⁻¹) ^ 16) =
        PowerSeries.coeff k (ψ ^ 4 * E⁻¹) := by
      rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega),
        show 16 * k + 7 - 7 = 16 * k by omega, coeff_pow_sixteen_eq, if_pos ⟨k, rfl⟩,
        Nat.mul_div_right k (by omega : 0 < 16)]
    rw [c1, c2, c3, c4]
    simp
  rw [hcoeff]

end OMA.P_oeis_a192628_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a192628_R1_H3_R1.H1 :=
  OMA.P_oeis_a192628_R1_H3_R1_H1.proof
