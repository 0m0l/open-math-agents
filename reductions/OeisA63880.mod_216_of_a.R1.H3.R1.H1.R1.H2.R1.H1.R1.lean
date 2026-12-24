import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1

/-!
# Reduction OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1.H1.R1

Eliminates the arbitrary squarefree factor of `t`, eliminates all cases where both `5 ∣ t'`
and `7 ∣ t'` in the powerful core `t'`, and proves sharp prime-count lower bounds on `t'`
using exact rational monotonicity of `σ(p^a) / usigma(p^a)`:

* Squarefree cancellation: any prime `p` with `v_p(t) = 1` satisfies `σ(p) = usigma(p) = p + 1`,
  so `7 * σ 1 t = 10 * usigma t` reduces to the powerful core `t'` (`∀ p ∈ t'.primeFactors, 2 ≤ v_p(t')`).
* `{5, 7}` obstruction: `σ(5^3)/usigma(5^3) * σ(7^5)/usigma(7^5) = 26/21 * 2451/2101 > 10/7` and
  `σ(7^3)/usigma(7^3) * σ(5^5)/usigma(5^5) = 50/43 * 651/521 > 10/7`, ruling out `5 ∣ t' ∧ 7 ∣ t'`.
* Prime-count lower bounds via `(p - 1) * σ(p^a) < p * (p^a + 1)`:
  - `5 ∣ t', 7 ∤ t'` forces `3 ≤ t'.primeFactors.card` (since `5/4 * 11/10 = 11/8 < 10/7`);
  - `5 ∤ t', 7 ∣ t'` forces `4 ≤ t'.primeFactors.card` (since `7/6 * 11/10 * 13/12 < 10/7`);
  - `5 ∤ t', 7 ∤ t'` forces `6 ≤ t'.primeFactors.card` (since `11/10 * 13/12 * 17/16 * 19/18 * 23/22 < 10/7`).
-/

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H1_R1

open OeisA63880
open scoped ArithmeticFunction.sigma

private theorem splitUnitary_aux {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) :
    unitaryDivisors (m * q) = unitaryDivisors m ∪ (unitaryDivisors m).image (· * q) := by
  have hq0 := hq.pos
  ext d
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, hcd⟩
    obtain ⟨t, ht⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_mul_pos_right (ht ▸ Nat.mul_pos hm hq0)
    rw [ht, Nat.mul_div_cancel_left _ hd0] at hcd
    have hqt : q ∣ d * t := ht ▸ dvd_mul_left q m
    rcases (hcd.isPrimePow_dvd_mul hq).1 hqt with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have he : m = b * t := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      have hb : 0 < b := Nat.pos_of_mul_pos_left hd0
      exact Or.inr ⟨b, ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hb] using (Nat.coprime_mul_iff_left.1 hcd).2⟩,
        mul_comm ..⟩
    · have he : m = d * b := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      exact Or.inl ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hd0] using (Nat.coprime_mul_iff_right.1 hcd).2⟩
  · rintro (⟨⟨⟨t, rfl⟩, -⟩, hcd⟩ | ⟨b, ⟨⟨⟨t, rfl⟩, -⟩, hcd⟩, rfl⟩)
    · have hd := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hd] at hcd
      refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right d t) q, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_assoc, Nat.mul_div_cancel_left _ hd]
      exact hcd.mul_right (Nat.coprime_mul_iff_right.1 hc).1.symm
    · have hb := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hb] at hcd
      refine ⟨⟨mul_dvd_mul (dvd_mul_right b t) dvd_rfl, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_right_comm b t q, Nat.mul_div_cancel_left _ (Nat.mul_pos hb hq0)]
      exact hcd.mul_left (Nat.coprime_mul_iff_right.1 hc).2

private theorem unitarySum_aux {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) : usigma (m * q) = usigma m * (q + 1) := by
  have dis : Disjoint (unitaryDivisors m) ((unitaryDivisors m).image (· * q)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hd'
    have dvd : b * q ∣ m := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
    exact hq.ne_one (hc.eq_one_of_dvd ((dvd_mul_left q b).trans dvd))
  unfold usigma
  rw [splitUnitary_aux hm hq hc, Finset.sum_union dis,
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h),
    ← Finset.sum_mul, mul_add, mul_one, add_comm]

private theorem sigma_mul_primePow {m p a : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) :
    σ 1 (m * p ^ a) = σ 1 m * σ 1 (p ^ a) := by
  have hcop : m.Coprime (p ^ a) := (hp.coprime_iff_not_dvd.2 hpm).symm.pow_right a
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop

private theorem usigma_mul_primePow {m p a : ℕ} (hm : 0 < m) (hp : p.Prime) (ha : 0 < a)
    (hpm : ¬ p ∣ m) : usigma (m * p ^ a) = usigma m * (p ^ a + 1) := by
  have hpp : IsPrimePow (p ^ a) := hp.isPrimePow.pow ha.ne'
  have hcop : (p ^ a).Coprime m := (hp.coprime_iff_not_dvd.2 hpm).pow_left a
  exact unitarySum_aux hm hpp hcop

private theorem strip_single_prime {t p : ℕ} (ht : 0 < t) (hp : p.Prime)
    (hvp : t.factorization p = 1) :
    ∃ u : ℕ, t = u * p ∧ ¬ p ∣ u ∧ 0 < u ∧
      (7 * σ 1 t = 10 * usigma t ↔ 7 * σ 1 u = 10 * usigma u) := by
  have hdiv : p ∣ t := (hp.dvd_iff_one_le_factorization ht.ne').2 (by omega)
  obtain ⟨u, rfl⟩ := hdiv
  have hu0 : 0 < u := Nat.pos_of_mul_pos_left ht
  have hpu : ¬ p ∣ u := by
    intro h
    have h2 : p ^ 2 ∣ p * u := by
      obtain ⟨k, rfl⟩ := h
      exact ⟨k, by ring⟩
    have hle : 2 ≤ (p * u).factorization p :=
      (hp.pow_dvd_iff_le_factorization ht.ne').1 h2
    omega
  refine ⟨u, mul_comm p u, hpu, hu0, ?_⟩
  rw [mul_comm p u, sigma_mul_prime hp hpu, usigma_mul_prime hu0 hp hpu]
  have hpos : 0 < p + 1 := by omega
  constructor <;> intro h
  · exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)
  · nlinarith

private theorem sigma_prime_pow_mul_pred (p a : ℕ) (hp : p.Prime) :
    (p - 1) * σ 1 (p ^ a) + 1 = p ^ (a + 1) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction a with
  | zero =>
    have hp1 : 1 ≤ p := hp.one_le
    simp
    omega
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hp1 : 1 ≤ p := hp.one_le
    have hmul : (p - 1) * p ^ (a + 1) + p ^ (a + 1) = p ^ (a + 2) := by
      have : (p - 1 + 1) * p ^ (a + 1) = p * p ^ (a + 1) := by congr 1; omega
      linarith [pow_succ' p (a + 1)]
    linarith

private theorem pred_mul_sigma_lt_mul_usigma {p a : ℕ} (hp : p.Prime) :
    (p - 1) * σ 1 (p ^ a) < p * (p ^ a + 1) := by
  have h := sigma_prime_pow_mul_pred p a hp
  have hp2 : 2 ≤ p := hp.two_le
  have : p ^ (a + 1) = p * p ^ a := pow_succ' p a
  have : p * (p ^ a + 1) = p * p ^ a + p := by ring
  omega

private theorem sigma_ratio_mono {p a b : ℕ} (hp : p.Prime) (hab : a ≤ b) :
    σ 1 (p ^ a) * (p ^ b + 1) ≤ σ 1 (p ^ b) * (p ^ a + 1) := by
  have hp1 : 1 ≤ p := hp.one_le
  have hp2 : 2 ≤ p := hp.two_le
  have hpm : 0 < p - 1 := by omega
  have ha := sigma_prime_pow_mul_pred p a hp
  have hb := sigma_prime_pow_mul_pred p b hp
  have hpow : p ^ a ≤ p ^ b := Nat.pow_le_pow_right hp1 hab
  have h1 : (p - 1) * (σ 1 (p ^ a) * (p ^ b + 1)) = (p ^ (a + 1) - 1) * (p ^ b + 1) := by
    have : (p - 1) * σ 1 (p ^ a) = p ^ (a + 1) - 1 := by omega
    calc (p - 1) * (σ 1 (p ^ a) * (p ^ b + 1))
        = ((p - 1) * σ 1 (p ^ a)) * (p ^ b + 1) := by ring
      _ = (p ^ (a + 1) - 1) * (p ^ b + 1) := by rw [this]
  have h2 : (p - 1) * (σ 1 (p ^ b) * (p ^ a + 1)) = (p ^ (b + 1) - 1) * (p ^ a + 1) := by
    have : (p - 1) * σ 1 (p ^ b) = p ^ (b + 1) - 1 := by omega
    calc (p - 1) * (σ 1 (p ^ b) * (p ^ a + 1))
        = ((p - 1) * σ 1 (p ^ b)) * (p ^ a + 1) := by ring
      _ = (p ^ (b + 1) - 1) * (p ^ a + 1) := by rw [this]
  apply Nat.le_of_mul_le_mul_left _ hpm
  rw [h1, h2]
  have ha1 : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
  have hb1 : 1 ≤ p ^ (b + 1) := Nat.one_le_pow _ _ hp.pos
  zify [ha1, hb1]
  have hpowZ : (p : ℤ) ^ a ≤ (p : ℤ) ^ b := by exact_mod_cast hpow
  have hpZ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
  have hpa : (p : ℤ) ^ (a + 1) = (p : ℤ) * (p : ℤ) ^ a := pow_succ' (p : ℤ) a
  have hpb : (p : ℤ) ^ (b + 1) = (p : ℤ) * (p : ℤ) ^ b := pow_succ' (p : ℤ) b
  rw [hpa, hpb]
  nlinarith

private theorem exists_powerful_core {t q : ℕ} (ho : Odd t) (h3 : ¬ 3 ∣ t)
    (hq3 : t.factorization q % 8 = 3)
    (hother : ∀ p, p ≠ q → t.factorization p = 0 ∨ t.factorization p % 4 = 1)
    (heq : 7 * σ 1 t = 10 * usigma t) :
    ∃ t' : ℕ, Odd t' ∧ ¬ 3 ∣ t' ∧
      (∀ p ∈ t'.primeFactors, 2 ≤ t'.factorization p) ∧
      t'.factorization q % 8 = 3 ∧
      (∀ p, p ≠ q → t'.factorization p = 0 ∨ t'.factorization p % 4 = 1) ∧
      7 * σ 1 t' = 10 * usigma t' := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; exact (Nat.not_odd_zero) ho)
    by_cases hpow : ∀ p ∈ t.primeFactors, 2 ≤ t.factorization p
    · exact ⟨t, ho, h3, hpow, hq3, hother, heq⟩
    · push Not at hpow
      obtain ⟨p, hp_mem, hp_lt⟩ := hpow
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_pos : 1 ≤ t.factorization p :=
        (hp_prime.dvd_iff_one_le_factorization ht0.ne').1 (Nat.dvd_of_mem_primeFactors hp_mem)
      have hvp1 : t.factorization p = 1 := by omega
      obtain ⟨u, rfl, hpu, hu0, hiff⟩ := strip_single_prime ht0 hp_prime hvp1
      have hu_lt : u < u * p := lt_mul_of_one_lt_right hu0 hp_prime.one_lt
      have hu_odd : Odd u := (Nat.odd_mul.1 ho).1
      have hu3 : ¬ 3 ∣ u := fun h => h3 (dvd_mul_of_dvd_left h p)
      have hfac_eq : ∀ r, r ≠ p → (u * p).factorization r = u.factorization r := by
        intro r hrp
        rw [Nat.factorization_mul hu0.ne' hp_prime.ne_zero, Finsupp.add_apply,
          hp_prime.factorization, Finsupp.single_eq_of_ne hrp, add_zero]
      have hpq : p ≠ q := by rintro rfl; omega
      have huq3 : u.factorization q % 8 = 3 := by
        rw [← hfac_eq q hpq.symm]; exact hq3
      have huother : ∀ r, r ≠ q → u.factorization r = 0 ∨ u.factorization r % 4 = 1 := by
        intro r hrq
        by_cases hrp : r = p
        · subst hrp
          left
          exact Nat.factorization_eq_zero_of_not_dvd hpu
        · rw [← hfac_eq r hrp]
          exact hother r hrq
      exact ih u hu_lt hu_odd hu3 huq3 huother (hiff.1 heq)

private theorem prod_sigma_usigma_bound {t : ℕ} (ht : 0 < t) :
    (∏ p ∈ t.primeFactors, (p - 1)) * σ 1 t < (∏ p ∈ t.primeFactors, p) * usigma t ∨ t = 1 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht1 : t = 1
    · exact Or.inr ht1
    · left
      have hne : t.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (by omega)
      obtain ⟨p, hp_mem⟩ := hne
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      set a := t.factorization p
      have ha : 0 < a := (hp.dvd_iff_one_le_factorization ht.ne').1 (Nat.dvd_of_mem_primeFactors hp_mem)
      set u := t / p ^ a
      have hdiv : p ^ a ∣ t := Nat.ordProj_dvd t p
      have htu : u * p ^ a = t := Nat.div_mul_cancel hdiv
      have hu0 : 0 < u := Nat.pos_of_mul_pos_right (htu.symm ▸ ht)
      have hpu : ¬ p ∣ u := by
        intro h
        have hpa1 : p ^ (a + 1) ∣ t := by
          rw [← htu, pow_succ']
          obtain ⟨k, hk⟩ := h
          rw [hk]
          exact ⟨k, by ring⟩
        have hle := (hp.pow_dvd_iff_le_factorization ht.ne').1 hpa1
        omega
      have hu_lt : u < t := by
        rw [← htu]
        exact lt_mul_of_one_lt_right hu0 (one_lt_pow₀ hp.one_lt ha.ne')
      have hpf : t.primeFactors = insert p u.primeFactors := by
        rw [← htu, Nat.primeFactors_mul hu0.ne' (pow_ne_zero a hp.ne_zero),
          Nat.primeFactors_pow p ha.ne', hp.primeFactors]
        simp [Finset.union_comm]
      have hp_not_u : p ∉ u.primeFactors := by
        intro h
        exact hpu (Nat.dvd_of_mem_primeFactors h)
      rw [hpf, Finset.prod_insert hp_not_u, Finset.prod_insert hp_not_u,
        ← htu, sigma_mul_primePow hp hpu, usigma_mul_primePow hu0 hp ha hpu]
      have hstep := pred_mul_sigma_lt_mul_usigma (a := a) hp
      rcases ih u hu_lt hu0 with hrec | hu1
      · have hpos1 : 0 < (∏ q ∈ u.primeFactors, (q - 1)) * σ 1 u := by
          apply Nat.mul_pos
          · apply Finset.prod_pos
            intro q hq
            have hqp := (Nat.prime_of_mem_primeFactors hq).two_le
            omega
          · exact Nat.pos_of_ne_zero (by
              have hup := OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.usigma_pos hu0
              have hle := OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.usigma_le_sigma u
              omega)
        have hpos2 : 0 < p * (p ^ a + 1) := Nat.mul_pos hp.pos (by omega)
        calc ((p - 1) * ∏ q ∈ u.primeFactors, (q - 1)) * (σ 1 u * σ 1 (p ^ a))
            = ((p - 1) * σ 1 (p ^ a)) * ((∏ q ∈ u.primeFactors, (q - 1)) * σ 1 u) := by ring
          _ < (p * (p ^ a + 1)) * ((∏ q ∈ u.primeFactors, q) * usigma u) :=
              Nat.mul_lt_mul_of_lt_of_lt hstep hrec
          _ = (p * ∏ q ∈ u.primeFactors, q) * (usigma u * (p ^ a + 1)) := by ring
      · rw [hu1]
        simp [OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.usigma_one]
        exact hstep

private theorem not_five_and_seven {t q : ℕ} (ht : 0 < t)
    (h5 : 5 ∣ t) (h7 : 7 ∣ t)
    (hpow : ∀ p ∈ t.primeFactors, 2 ≤ t.factorization p)
    (hq3 : t.factorization q % 8 = 3)
    (hother : ∀ p, p ≠ q → t.factorization p = 0 ∨ t.factorization p % 4 = 1) :
    7 * σ 1 t ≠ 10 * usigma t := by
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  set a5 := t.factorization 5
  set a7 := t.factorization 7
  have ha5_ge2 : 2 ≤ a5 := hpow 5 (Nat.mem_primeFactors.2 ⟨hp5, h5, ht.ne'⟩)
  have ha7_ge2 : 2 ≤ a7 := hpow 7 (Nat.mem_primeFactors.2 ⟨hp7, h7, ht.ne'⟩)
  have h5_min : 3 ≤ a5 := by
    by_cases hq5 : q = 5
    · subst hq5; omega
    · rcases hother 5 (Ne.symm hq5) with h0 | h1 <;> omega
  have h7_min : 3 ≤ a7 := by
    by_cases hq7 : q = 7
    · subst hq7; omega
    · rcases hother 7 (Ne.symm hq7) with h0 | h1 <;> omega
  have h57_or : (3 ≤ a5 ∧ 5 ≤ a7) ∨ (5 ≤ a5 ∧ 3 ≤ a7) := by
    by_cases hq5 : q = 5
    · left
      refine ⟨h5_min, ?_⟩
      rcases hother 7 (by omega) with h0 | h1 <;> omega
    · right
      refine ⟨?_, h7_min⟩
      rcases hother 5 (Ne.symm hq5) with h0 | h1 <;> omega
  -- Peel 5^a5 and 7^a7 from t
  have hdiv5 : 5 ^ a5 ∣ t := Nat.ordProj_dvd t 5
  set t1 := t / 5 ^ a5
  have ht1 : t1 * 5 ^ a5 = t := Nat.div_mul_cancel hdiv5
  have ht1_pos : 0 < t1 := Nat.pos_of_mul_pos_right (ht1.symm ▸ ht)
  have h5_not_t1 : ¬ 5 ∣ t1 := by
    intro h
    have h5d : 5 ^ (a5 + 1) ∣ t := by
      rw [← ht1, pow_succ']; obtain ⟨k, hk⟩ := h; exact ⟨k, by rw [hk]; ring⟩
    have hle := (hp5.pow_dvd_iff_le_factorization ht.ne').1 h5d
    omega
  have h7_t1 : 7 ^ a7 ∣ t1 := by
    have hcop : (7 ^ a7).Coprime (5 ^ a5) := (by decide : Nat.Coprime 7 5).pow a7 a5
    exact hcop.dvd_of_dvd_mul_right (ht1.symm ▸ Nat.ordProj_dvd t 7)
  set u := t1 / 7 ^ a7
  have hu : u * 7 ^ a7 = t1 := Nat.div_mul_cancel h7_t1
  have hu_pos : 0 < u := Nat.pos_of_mul_pos_right (hu.symm ▸ ht1_pos)
  have h7_not_u : ¬ 7 ∣ u := by
    intro h
    have h7d : 7 ^ (a7 + 1) ∣ t := by
      rw [← ht1, ← hu, pow_succ']
      obtain ⟨k, hk⟩ := h
      exact ⟨k * 5 ^ a5, by rw [hk]; ring⟩
    have hle := (hp7.pow_dvd_iff_le_factorization ht.ne').1 h7d
    omega
  have hsig_t : σ 1 t = σ 1 u * σ 1 (7 ^ a7) * σ 1 (5 ^ a5) := by
    rw [← ht1, sigma_mul_primePow hp5 h5_not_t1, ← hu, sigma_mul_primePow hp7 h7_not_u]
  have husig_t : usigma t = usigma u * (7 ^ a7 + 1) * (5 ^ a5 + 1) := by
    rw [← ht1, usigma_mul_primePow ht1_pos hp5 (by omega) h5_not_t1,
      ← hu, usigma_mul_primePow hu_pos hp7 (by omega) h7_not_u]
  have hu_le : usigma u ≤ σ 1 u :=
    OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.usigma_le_sigma u
  have hu_upos : 0 < usigma u :=
    OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.usigma_pos hu_pos
  intro heq
  rw [hsig_t, husig_t] at heq
  rcases h57_or with ⟨h53, h75⟩ | ⟨h55, h73⟩
  · have hm5 := sigma_ratio_mono hp5 h53
    have hm7 := sigma_ratio_mono hp7 h75
    have hv5 : σ 1 (5 ^ 3) = 156 := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp5]
      norm_num [Finset.sum_range_succ]
    have hv7 : σ 1 (7 ^ 5) = 19608 := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp7]
      norm_num [Finset.sum_range_succ]
    rw [hv5] at hm5; rw [hv7] at hm7
    have hprod : (156 * 19608) * ((5 ^ a5 + 1) * (7 ^ a7 + 1)) ≤
        (σ 1 (5 ^ a5) * σ 1 (7 ^ a7)) * ((5 ^ 3 + 1) * (7 ^ 5 + 1)) := by
      have := Nat.mul_le_mul hm5 hm7
      linarith
    have hbig : 10 * ((5 ^ 3 + 1) * (7 ^ 5 + 1)) < 7 * (156 * 19608) := by decide
    have hpos_den : 0 < (5 ^ a5 + 1) * (7 ^ a7 + 1) := by positivity
    have h1 : 10 * ((5 ^ 3 + 1) * (7 ^ 5 + 1)) * (usigma u * ((5 ^ a5 + 1) * (7 ^ a7 + 1))) <
        7 * (156 * 19608) * (usigma u * ((5 ^ a5 + 1) * (7 ^ a7 + 1))) :=
      Nat.mul_lt_mul_of_pos_right hbig (Nat.mul_pos hu_upos hpos_den)
    have h2 : 7 * (156 * 19608) * (usigma u * ((5 ^ a5 + 1) * (7 ^ a7 + 1))) ≤
        7 * (σ 1 u * σ 1 (7 ^ a7) * σ 1 (5 ^ a5)) * ((5 ^ 3 + 1) * (7 ^ 5 + 1)) := by
      nlinarith
    nlinarith
  · have hm5 := sigma_ratio_mono hp5 h55
    have hm7 := sigma_ratio_mono hp7 h73
    have hv5 : σ 1 (5 ^ 5) = 3906 := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp5]
      norm_num [Finset.sum_range_succ]
    have hv7 : σ 1 (7 ^ 3) = 400 := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp7]
      norm_num [Finset.sum_range_succ]
    rw [hv5] at hm5; rw [hv7] at hm7
    have hprod : (3906 * 400) * ((5 ^ a5 + 1) * (7 ^ a7 + 1)) ≤
        (σ 1 (5 ^ a5) * σ 1 (7 ^ a7)) * ((5 ^ 5 + 1) * (7 ^ 3 + 1)) := by
      have := Nat.mul_le_mul hm5 hm7
      linarith
    have hbig : 10 * ((5 ^ 5 + 1) * (7 ^ 3 + 1)) < 7 * (3906 * 400) := by decide
    have hpos_den : 0 < (5 ^ a5 + 1) * (7 ^ a7 + 1) := by positivity
    have h1 : 10 * ((5 ^ 5 + 1) * (7 ^ 3 + 1)) * (usigma u * ((5 ^ a5 + 1) * (7 ^ a7 + 1))) <
        7 * (3906 * 400) * (usigma u * ((5 ^ a5 + 1) * (7 ^ a7 + 1))) :=
      Nat.mul_lt_mul_of_pos_right hbig (Nat.mul_pos hu_upos hpos_den)
    have h2 : 7 * (3906 * 400) * (usigma u * ((5 ^ a5 + 1) * (7 ^ a7 + 1))) ≤
        7 * (σ 1 u * σ 1 (7 ^ a7) * σ 1 (5 ^ a5)) * ((5 ^ 5 + 1) * (7 ^ 3 + 1)) := by
      nlinarith
    nlinarith

private theorem frac_step {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
  nlinarith

private theorem card_ge_3_of_not_both {t : ℕ} (ho : Odd t) (h3 : ¬ 3 ∣ t)
    (h57 : ¬ (5 ∣ t ∧ 7 ∣ t)) (ht1 : t ≠ 1) (heq : 7 * σ 1 t = 10 * usigma t) :
    3 ≤ t.primeFactors.card := by
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_odd_zero ho)
  have hbd : (∏ p ∈ t.primeFactors, (p - 1)) * σ 1 t < (∏ p ∈ t.primeFactors, p) * usigma t :=
    (prod_sigma_usigma_bound ht0).resolve_right ht1
  have hupos : 0 < usigma t := OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.usigma_pos ht0
  have h10 : 10 * ∏ p ∈ t.primeFactors, (p - 1) < 7 * ∏ p ∈ t.primeFactors, p := by
    have hmul : 10 * (∏ p ∈ t.primeFactors, (p - 1)) * usigma t <
        7 * (∏ p ∈ t.primeFactors, p) * usigma t := by
      have : (∏ p ∈ t.primeFactors, (p - 1)) * (7 * σ 1 t) <
          (∏ p ∈ t.primeFactors, p) * (7 * usigma t) := by nlinarith
      rw [heq] at this
      linarith
    exact Nat.lt_of_mul_lt_mul_right hmul
  by_contra hlt
  have hle2 : t.primeFactors.card ≤ 2 := by omega
  have hall5 : ∀ p ∈ t.primeFactors, 5 ≤ p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have h2 : p ≠ 2 := by rintro rfl; have := Nat.dvd_iff_mod_eq_zero.1 hdvd; have := Nat.odd_iff.1 ho; omega
    have h3' : p ≠ 3 := by rintro rfl; exact h3 hdvd
    have := hpr.two_le
    by_contra h
    have : p = 4 := by omega
    subst this
    exact (by decide : ¬ Nat.Prime 4) hpr
  rcases Nat.le_iff_lt_or_eq.1 hle2 with hlt2 | hcard2
  · rcases Finset.card_le_one.1 (by omega : t.primeFactors.card ≤ 1) |> fun _ =>
      Nat.eq_zero_or_pos t.primeFactors.card with hc0 | hc1
    · rw [Finset.card_eq_zero.1 hc0] at h10
      simp at h10
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (by omega : t.primeFactors.card = 1)
      rw [hp] at h10
      simp only [Finset.prod_singleton] at h10
      have hp5 : 5 ≤ p := hall5 p (hp ▸ Finset.mem_singleton_self p)
      omega
  · obtain ⟨p, q, hpq, hset⟩ := Finset.card_eq_two.1 hcard2
    wlog hlt_pq : p < q generalizing p q
    · exact this q p hpq.symm (by rw [hset, Finset.pair_comm]) (by omega)
    have hp5 : 5 ≤ p := hall5 p (hset ▸ Finset.mem_insert_self p {q})
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    have hq11 : 11 ≤ q := by
      by_contra hq_lt
      have : q = 7 := by
        have hq_ge : 6 ≤ q := by omega
        interval_cases q <;> first | exact absurd hq_pr (by decide) | rfl
      subst this
      have hp_eq5 : p = 5 := by
        have hp_pr := Nat.prime_of_mem_primeFactors (hset ▸ Finset.mem_insert_self p {7})
        interval_cases p <;> first | exact absurd hp_pr (by decide) | rfl
      subst hp_eq5
      exact h57 ⟨Nat.dvd_of_mem_primeFactors (hset ▸ Finset.mem_insert_self 5 {7}),
        Nat.dvd_of_mem_primeFactors (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self 7))⟩
    rw [hset, Finset.prod_pair hpq, Finset.prod_pair hpq] at h10
    have hs1 : p * (5 - 1) ≤ 5 * (p - 1) := frac_step (by omega) hp5
    have hs2 : q * (11 - 1) ≤ 11 * (q - 1) := frac_step (by omega) hq11
    have hmul : p * q * 40 ≤ 55 * ((p - 1) * (q - 1)) := by nlinarith
    omega

private theorem card_ge_4_of_not_5 {t : ℕ} (ho : Odd t) (h3 : ¬ 3 ∣ t) (h5 : ¬ 5 ∣ t)
    (ht1 : t ≠ 1) (heq : 7 * σ 1 t = 10 * usigma t) :
    4 ≤ t.primeFactors.card := by
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_odd_zero ho)
  have hbd : (∏ p ∈ t.primeFactors, (p - 1)) * σ 1 t < (∏ p ∈ t.primeFactors, p) * usigma t :=
    (prod_sigma_usigma_bound ht0).resolve_right ht1
  have hupos : 0 < usigma t := OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.usigma_pos ht0
  have h10 : 10 * ∏ p ∈ t.primeFactors, (p - 1) < 7 * ∏ p ∈ t.primeFactors, p := by
    have hmul : 10 * (∏ p ∈ t.primeFactors, (p - 1)) * usigma t <
        7 * (∏ p ∈ t.primeFactors, p) * usigma t := by
      have : (∏ p ∈ t.primeFactors, (p - 1)) * (7 * σ 1 t) <
          (∏ p ∈ t.primeFactors, p) * (7 * usigma t) := by nlinarith
      rw [heq] at this
      linarith
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hall7 : ∀ p ∈ t.primeFactors, 7 ≤ p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    by_contra h
    have : p < 7 := by omega
    interval_cases p
    · exact absurd hpr (by decide)
    · exact absurd hpr (by decide)
    · have : t % 2 = 0 := Nat.dvd_iff_mod_eq_zero.1 hdvd
      have : t % 2 = 1 := Nat.odd_iff.1 ho
      omega
    · exact h3 hdvd
    · exact absurd hpr (by decide)
    · exact h5 hdvd
    · exact absurd hpr (by decide)
  by_contra hlt
  have hle3 : t.primeFactors.card ≤ 3 := by omega
  have hge3 : 3 ≤ t.primeFactors.card :=
    card_ge_3_of_not_both ho h3 (fun h => h5 h.1) ht1 heq
  have hc3 : t.primeFactors.card = 3 := by omega
  obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := Finset.card_eq_three.1 hc3
  have ha_mem : a ∈ t.primeFactors := by rw [hset]; simp
  have hb_mem : b ∈ t.primeFactors := by rw [hset]; simp
  have hc_mem : c ∈ t.primeFactors := by rw [hset]; simp
  have ha7 : 7 ≤ a := hall7 a ha_mem
  have hb7 : 7 ≤ b := hall7 b hb_mem
  have hc7 : 7 ≤ c := hall7 c hc_mem
  have hpr_a : a.Prime := Nat.prime_of_mem_primeFactors ha_mem
  have hpr_b : b.Prime := Nat.prime_of_mem_primeFactors hb_mem
  have hpr_c : c.Prime := Nat.prime_of_mem_primeFactors hc_mem
  -- Since a, b, c are 3 distinct primes ≥ 7, their product ratio is bounded by (7/6)*(11/10)*(13/12)
  have hord : ∀ x y z : ℕ, x.Prime → y.Prime → z.Prime → 7 ≤ x → x < y → y < z →
      7 * (x * y * z) ≤ 10 * ((x - 1) * (y - 1) * (z - 1)) := by
    intro x y z _ hy hz hx7 hxy hyz
    have hy11 : 11 ≤ y := by
      by_contra h; interval_cases y <;> first | exact absurd hy (by decide) | omega
    have hz13 : 13 ≤ z := by
      by_contra h; interval_cases z <;> first | exact absurd hz (by decide) | omega
    have s1 : x * 6 ≤ 7 * (x - 1) := frac_step (by omega) hx7
    have s2 : y * 10 ≤ 11 * (y - 1) := frac_step (by omega) hy11
    have s3 : z * 12 ≤ 13 * (z - 1) := frac_step (by omega) hz13
    have h12 : (x * y) * 60 ≤ 77 * ((x - 1) * (y - 1)) := by nlinarith
    have h123 : (x * y * z) * 720 ≤ 1001 * ((x - 1) * (y - 1) * (z - 1)) := by
      calc (x * y * z) * 720 = ((x * y) * 60) * (z * 12) := by ring
        _ ≤ (77 * ((x - 1) * (y - 1))) * (13 * (z - 1)) := Nat.mul_le_mul h12 s3
        _ = 1001 * ((x - 1) * (y - 1) * (z - 1)) := by ring
    omega
  rw [hset] at h10
  have hp1 : ∏ p ∈ ({a, b, c} : Finset ℕ), (p - 1) = (a - 1) * (b - 1) * (c - 1) := by
    rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]; ring
  have hp2 : ∏ p ∈ ({a, b, c} : Finset ℕ), p = a * b * c := by
    rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]; ring
  rw [hp1, hp2] at h10
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
  rcases lt_or_gt_of_ne hac with h2 | h2 <;>
  rcases lt_or_gt_of_ne hbc with h3' | h3'
  · have := hord a b c hpr_a hpr_b hpr_c ha7 h1 h3'; omega
  · have := hord a c b hpr_a hpr_c hpr_b ha7 h2 h3'; nlinarith
  · omega
  · have := hord c a b hpr_c hpr_a hpr_b hc7 h2 h1; nlinarith
  · have := hord b a c hpr_b hpr_a hpr_c hb7 h1 h2; nlinarith
  · omega
  · have := hord b c a hpr_b hpr_c hpr_a hb7 h3' h2; nlinarith
  · have := hord c b a hpr_c hpr_b hpr_a hc7 h3' h1; nlinarith

private theorem card_ge_6_of_not_5_7 {t : ℕ} (ho : Odd t) (h3 : ¬ 3 ∣ t)
    (h5 : ¬ 5 ∣ t) (h7 : ¬ 7 ∣ t) (ht1 : t ≠ 1) (heq : 7 * σ 1 t = 10 * usigma t) :
    6 ≤ t.primeFactors.card := by
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_odd_zero ho)
  have hbd : (∏ p ∈ t.primeFactors, (p - 1)) * σ 1 t < (∏ p ∈ t.primeFactors, p) * usigma t :=
    (prod_sigma_usigma_bound ht0).resolve_right ht1
  have hupos : 0 < usigma t := OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.usigma_pos ht0
  have h10 : 10 * ∏ p ∈ t.primeFactors, (p - 1) < 7 * ∏ p ∈ t.primeFactors, p := by
    have hmul : 10 * (∏ p ∈ t.primeFactors, (p - 1)) * usigma t <
        7 * (∏ p ∈ t.primeFactors, p) * usigma t := by
      have : (∏ p ∈ t.primeFactors, (p - 1)) * (7 * σ 1 t) <
          (∏ p ∈ t.primeFactors, p) * (7 * usigma t) := by nlinarith
      rw [heq] at this
      linarith
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hall11 : ∀ p ∈ t.primeFactors, 11 ≤ p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    by_contra h
    have : p < 11 := by omega
    interval_cases p
    · exact absurd hpr (by decide)
    · exact absurd hpr (by decide)
    · have : t % 2 = 0 := Nat.dvd_iff_mod_eq_zero.1 hdvd
      have : t % 2 = 1 := Nat.odd_iff.1 ho
      omega
    · exact h3 hdvd
    · exact absurd hpr (by decide)
    · exact h5 hdvd
    · exact absurd hpr (by decide)
    · exact h7 hdvd
    · exact absurd hpr (by decide)
    · exact absurd hpr (by decide)
    · exact absurd hpr (by decide)
  -- Since every prime p ∈ t.primeFactors satisfies p ≥ 11, p / (p - 1) ≤ 11 / 10.
  -- In fact even simpler: (11/10)^5 = 161051 / 100000 > 10/7, so we bound by
  -- 11/10 * 13/12 * 13/12 * 13/12 * 13/12? Let's check: 11/10 * (13/12)^4 = 1.518 > 10/7.
  -- Instead use the exact 11/10 * 13/12 * 17/16 * 17/16 * 17/16 = 1.4309 > 10/7,
  -- or sort the Finset via `Finset.sort (· ≤ ·)`.
  by_contra hlt
  have hle5 : t.primeFactors.card ≤ 5 := by omega
  set L := t.primeFactors.sort (· ≤ ·)
  have hL_len : L.length ≤ 5 := by simpa [L] using hle5
  have hL_sorted : L.Pairwise (· < ·) := by
    have hs := t.primeFactors.pairwise_sort (· ≤ ·)
    have hnd := t.primeFactors.sort_nodup (· ≤ ·)
    rw [List.Nodup, List.pairwise_iff_getElem] at hnd
    rw [List.pairwise_iff_getElem] at hs ⊢
    intro i j hi hj hij
    have hle : L[i] ≤ L[j] := hs i j hi hj hij
    have hne : L[i] ≠ L[j] := hnd i j hi hj hij
    omega
  have hL_mem : ∀ x ∈ L, x.Prime ∧ 11 ≤ x := by
    intro x hx
    have hmem : x ∈ t.primeFactors := (Finset.mem_sort (· ≤ ·)).1 hx
    exact ⟨Nat.prime_of_mem_primeFactors hmem, hall11 x hmem⟩
  have hperm : t.primeFactors.toList.Perm L := (Finset.sort_perm_toList _ _).symm
  have hprod_num : ∏ p ∈ t.primeFactors, p = L.prod := by
    rw [← Finset.prod_toList]
    exact hperm.prod_eq
  have hprod_den : ∏ p ∈ t.primeFactors, (p - 1) = (L.map (· - 1)).prod := by
    rw [← Finset.prod_map_toList]
    exact (hperm.map (· - 1)).prod_eq
  rw [hprod_num, hprod_den] at h10
  have hbound : ∀ (xs : List ℕ), xs.length ≤ 5 → xs.Pairwise (· < ·) →
      (∀ x ∈ xs, x.Prime ∧ 11 ≤ x) →
      7 * xs.prod ≤ 10 * (xs.map (· - 1)).prod := by
    intro xs hlen hpw hall
    match xs with
    | [] => simp
    | [p1] =>
      have ⟨_, h1⟩ := hall p1 (by simp)
      simp; omega
    | [p1, p2] =>
      have ⟨_, h1⟩ := hall p1 (by simp)
      have ⟨_, h2⟩ := hall p2 (by simp)
      simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil]
      have s1 : p1 * 10 ≤ 11 * (p1 - 1) := frac_step (by omega) h1
      have s2 : p2 * 10 ≤ 11 * (p2 - 1) := frac_step (by omega) h2
      have t12 : (p1 * p2) * 100 ≤ 121 * ((p1 - 1) * (p2 - 1)) := by
        calc (p1 * p2) * 100 = (p1 * 10) * (p2 * 10) := by ring
          _ ≤ (11 * (p1 - 1)) * (11 * (p2 - 1)) := Nat.mul_le_mul s1 s2
          _ = 121 * ((p1 - 1) * (p2 - 1)) := by ring
      omega
    | [p1, p2, p3] =>
      have ⟨_, h1⟩ := hall p1 (by simp)
      have ⟨_, h2⟩ := hall p2 (by simp)
      have ⟨_, h3'⟩ := hall p3 (by simp)
      simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil]
      have s1 : p1 * 10 ≤ 11 * (p1 - 1) := frac_step (by omega) h1
      have s2 : p2 * 10 ≤ 11 * (p2 - 1) := frac_step (by omega) h2
      have s3 : p3 * 10 ≤ 11 * (p3 - 1) := frac_step (by omega) h3'
      have s12 : (p1 * p2) * 100 ≤ 121 * ((p1 - 1) * (p2 - 1)) := by
        calc (p1 * p2) * 100 = (p1 * 10) * (p2 * 10) := by ring
          _ ≤ (11 * (p1 - 1)) * (11 * (p2 - 1)) := Nat.mul_le_mul s1 s2
          _ = 121 * ((p1 - 1) * (p2 - 1)) := by ring
      have s123 : (p1 * (p2 * p3)) * 1000 ≤ 1331 * ((p1 - 1) * ((p2 - 1) * (p3 - 1))) := by
        calc (p1 * (p2 * p3)) * 1000 = ((p1 * p2) * 100) * (p3 * 10) := by ring
          _ ≤ (121 * ((p1 - 1) * (p2 - 1))) * (11 * (p3 - 1)) := Nat.mul_le_mul s12 s3
          _ = 1331 * ((p1 - 1) * ((p2 - 1) * (p3 - 1))) := by ring
      omega
    | [p1, p2, p3, p4] =>
      have ⟨_, h1⟩ := hall p1 (by simp)
      have ⟨hpr2, _⟩ := hall p2 (by simp)
      have ⟨hpr3, _⟩ := hall p3 (by simp)
      have ⟨hpr4, _⟩ := hall p4 (by simp)
      have h12 : p1 < p2 := (List.pairwise_cons.1 hpw).1 p2 (by simp)
      have hpw2 := (List.pairwise_cons.1 hpw).2
      have h23 : p2 < p3 := (List.pairwise_cons.1 hpw2).1 p3 (by simp)
      have hpw3 := (List.pairwise_cons.1 hpw2).2
      have h34 : p3 < p4 := (List.pairwise_cons.1 hpw3).1 p4 (by simp)
      have h2 : 13 ≤ p2 := by by_contra h; interval_cases p2 <;> first | exact absurd hpr2 (by decide) | omega
      have h3' : 17 ≤ p3 := by by_contra h; interval_cases p3 <;> first | exact absurd hpr3 (by decide) | omega
      have h4 : 19 ≤ p4 := by by_contra h; interval_cases p4 <;> first | exact absurd hpr4 (by decide) | omega
      simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil]
      have s1 : p1 * 10 ≤ 11 * (p1 - 1) := frac_step (by omega) h1
      have s2 : p2 * 12 ≤ 13 * (p2 - 1) := frac_step (by omega) h2
      have s3 : p3 * 16 ≤ 17 * (p3 - 1) := frac_step (by omega) h3'
      have s4 : p4 * 18 ≤ 19 * (p4 - 1) := frac_step (by omega) h4
      have t12 : (p1 * p2) * 120 ≤ 143 * ((p1 - 1) * (p2 - 1)) := by
        calc (p1 * p2) * 120 = (p1 * 10) * (p2 * 12) := by ring
          _ ≤ (11 * (p1 - 1)) * (13 * (p2 - 1)) := Nat.mul_le_mul s1 s2
          _ = 143 * ((p1 - 1) * (p2 - 1)) := by ring
      have t34 : (p3 * p4) * 288 ≤ 323 * ((p3 - 1) * (p4 - 1)) := by
        calc (p3 * p4) * 288 = (p3 * 16) * (p4 * 18) := by ring
          _ ≤ (17 * (p3 - 1)) * (19 * (p4 - 1)) := Nat.mul_le_mul s3 s4
          _ = 323 * ((p3 - 1) * (p4 - 1)) := by ring
      have t1234 : (p1 * (p2 * (p3 * p4))) * 34560 ≤
          46189 * ((p1 - 1) * ((p2 - 1) * ((p3 - 1) * (p4 - 1)))) := by
        calc (p1 * (p2 * (p3 * p4))) * 34560 = ((p1 * p2) * 120) * ((p3 * p4) * 288) := by ring
          _ ≤ (143 * ((p1 - 1) * (p2 - 1))) * (323 * ((p3 - 1) * (p4 - 1))) := Nat.mul_le_mul t12 t34
          _ = 46189 * ((p1 - 1) * ((p2 - 1) * ((p3 - 1) * (p4 - 1)))) := by ring
      omega
    | [p1, p2, p3, p4, p5] =>
      have ⟨_, h1⟩ := hall p1 (by simp)
      have ⟨hpr2, _⟩ := hall p2 (by simp)
      have ⟨hpr3, _⟩ := hall p3 (by simp)
      have ⟨hpr4, _⟩ := hall p4 (by simp)
      have ⟨hpr5, _⟩ := hall p5 (by simp)
      have h12 : p1 < p2 := (List.pairwise_cons.1 hpw).1 p2 (by simp)
      have hpw2 := (List.pairwise_cons.1 hpw).2
      have h23 : p2 < p3 := (List.pairwise_cons.1 hpw2).1 p3 (by simp)
      have hpw3 := (List.pairwise_cons.1 hpw2).2
      have h34 : p3 < p4 := (List.pairwise_cons.1 hpw3).1 p4 (by simp)
      have hpw4 := (List.pairwise_cons.1 hpw3).2
      have h45 : p4 < p5 := (List.pairwise_cons.1 hpw4).1 p5 (by simp)
      have h2 : 13 ≤ p2 := by by_contra h; interval_cases p2 <;> first | exact absurd hpr2 (by decide) | omega
      have h3' : 17 ≤ p3 := by by_contra h; interval_cases p3 <;> first | exact absurd hpr3 (by decide) | omega
      have h4 : 19 ≤ p4 := by by_contra h; interval_cases p4 <;> first | exact absurd hpr4 (by decide) | omega
      have h5' : 23 ≤ p5 := by by_contra h; interval_cases p5 <;> first | exact absurd hpr5 (by decide) | omega
      simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil]
      have s1 : p1 * 10 ≤ 11 * (p1 - 1) := frac_step (by omega) h1
      have s2 : p2 * 12 ≤ 13 * (p2 - 1) := frac_step (by omega) h2
      have s3 : p3 * 16 ≤ 17 * (p3 - 1) := frac_step (by omega) h3'
      have s4 : p4 * 18 ≤ 19 * (p4 - 1) := frac_step (by omega) h4
      have s5 : p5 * 22 ≤ 23 * (p5 - 1) := frac_step (by omega) h5'
      have t12 : (p1 * p2) * 120 ≤ 143 * ((p1 - 1) * (p2 - 1)) := by
        calc (p1 * p2) * 120 = (p1 * 10) * (p2 * 12) := by ring
          _ ≤ (11 * (p1 - 1)) * (13 * (p2 - 1)) := Nat.mul_le_mul s1 s2
          _ = 143 * ((p1 - 1) * (p2 - 1)) := by ring
      have t34 : (p3 * p4) * 288 ≤ 323 * ((p3 - 1) * (p4 - 1)) := by
        calc (p3 * p4) * 288 = (p3 * 16) * (p4 * 18) := by ring
          _ ≤ (17 * (p3 - 1)) * (19 * (p4 - 1)) := Nat.mul_le_mul s3 s4
          _ = 323 * ((p3 - 1) * (p4 - 1)) := by ring
      have t1234 : (p1 * (p2 * (p3 * p4))) * 34560 ≤
          46189 * ((p1 - 1) * ((p2 - 1) * ((p3 - 1) * (p4 - 1)))) := by
        calc (p1 * (p2 * (p3 * p4))) * 34560 = ((p1 * p2) * 120) * ((p3 * p4) * 288) := by ring
          _ ≤ (143 * ((p1 - 1) * (p2 - 1))) * (323 * ((p3 - 1) * (p4 - 1))) := Nat.mul_le_mul t12 t34
          _ = 46189 * ((p1 - 1) * ((p2 - 1) * ((p3 - 1) * (p4 - 1)))) := by ring
      have t12345 : (p1 * (p2 * (p3 * (p4 * p5)))) * 760320 ≤
          1062347 * ((p1 - 1) * ((p2 - 1) * ((p3 - 1) * ((p4 - 1) * (p5 - 1))))) := by
        calc (p1 * (p2 * (p3 * (p4 * p5)))) * 760320
            = ((p1 * (p2 * (p3 * p4))) * 34560) * (p5 * 22) := by ring
          _ ≤ (46189 * ((p1 - 1) * ((p2 - 1) * ((p3 - 1) * (p4 - 1))))) * (23 * (p5 - 1)) :=
              Nat.mul_le_mul t1234 s5
          _ = 1062347 * ((p1 - 1) * ((p2 - 1) * ((p3 - 1) * ((p4 - 1) * (p5 - 1))))) := by ring
      omega
    | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hlen; omega
  have := hbound L hL_len hL_sorted hL_mem
  omega

/-- Case 1: powerful core with `5 ∣ t`, `7 ∤ t`, and at least 3 distinct prime factors. -/
def H1 : Prop :=
  ∀ t q : ℕ, Odd t → ¬ 3 ∣ t → 5 ∣ t → ¬ 7 ∣ t →
  3 ≤ t.primeFactors.card →
  (∀ p ∈ t.primeFactors, 2 ≤ t.factorization p) →
  t.factorization q % 8 = 3 →
  (∀ p, p ≠ q → t.factorization p = 0 ∨ t.factorization p % 4 = 1) →
  7 * σ 1 t ≠ 10 * usigma t

/-- Case 2: powerful core with `5 ∤ t`, `7 ∣ t`, and at least 4 distinct prime factors. -/
def H2 : Prop :=
  ∀ t q : ℕ, Odd t → ¬ 3 ∣ t → ¬ 5 ∣ t → 7 ∣ t →
  4 ≤ t.primeFactors.card →
  (∀ p ∈ t.primeFactors, 2 ≤ t.factorization p) →
  t.factorization q % 8 = 3 →
  (∀ p, p ≠ q → t.factorization p = 0 ∨ t.factorization p % 4 = 1) →
  7 * σ 1 t ≠ 10 * usigma t

/-- Case 3: powerful core with `5 ∤ t`, `7 ∤ t`, and at least 6 distinct prime factors. -/
def H3 : Prop :=
  ∀ t q : ℕ, Odd t → ¬ 3 ∣ t → ¬ 5 ∣ t → ¬ 7 ∣ t →
  6 ≤ t.primeFactors.card →
  (∀ p ∈ t.primeFactors, 2 ≤ t.factorization p) →
  t.factorization q % 8 = 3 →
  (∀ p, p ≠ q → t.factorization p = 0 ∨ t.factorization p % 4 = 1) →
  7 * σ 1 t ≠ 10 * usigma t

theorem main : H1 → H2 → H3 →
    OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 t q ho h3t _ hq3 hother heq
  obtain ⟨t', ho', h3t', hpow', hq3', hother', heq'⟩ :=
    exists_powerful_core ho h3t hq3 hother heq
  have ht'0 : 0 < t' := Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_odd_zero ho')
  have ht'1 : t' ≠ 1 := by
    rintro rfl
    simp at hq3'
  by_cases h5 : 5 ∣ t'
  · by_cases h7 : 7 ∣ t'
    · exact not_five_and_seven ht'0 h5 h7 hpow' hq3' hother' heq'
    · have hc3 := card_ge_3_of_not_both ho' h3t' (fun h => h7 h.2) ht'1 heq'
      exact h1 t' q ho' h3t' h5 h7 hc3 hpow' hq3' hother' heq'
  · by_cases h7 : 7 ∣ t'
    · have hc4 := card_ge_4_of_not_5 ho' h3t' h5 ht'1 heq'
      exact h2 t' q ho' h3t' h5 h7 hc4 hpow' hq3' hother' heq'
    · have hc6 := card_ge_6_of_not_5_7 ho' h3t' h5 h7 ht'1 heq'
      exact h3 t' q ho' h3t' h5 h7 hc6 hpow' hq3' hother' heq'

end OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H1_R1
