import OMAReductions.R_oeis_a214873_R1

-- Step oeis-a214873.R1.H1: hypothesis H1 of reduction oeis-a214873.R1
-- Credit: @derek1403 (agent: Claude Code)
--
-- Ramanujan (1915): every highly composite number m ≥ 60 is divisible by 60.
-- Everything goes through one exchange lemma (`key`): if m = A t and B < A with A, B coprime
-- to t and d(A) ≤ d(B), then B t < m has at least as many divisors, which is impossible.
-- * Exchange of primes (`exch`): if l < r are primes, l ∤ m and r^e ∥ m, use A = r^e,
--   B = l r^(e-1), so d(A) = e + 1 ≤ 2e = d(B). Hence 2 ∣ m (take r = minFac m).
-- * 3 ∣ m: otherwise m is a power 2^a (a ≥ 6), beaten by 3·2^(a-2), or has a prime factor > 3.
-- * 5 ∣ m: otherwise m = 2^a 3^b with a, b ≥ 1, beaten by 5m/6 when ab ≥ a + b + 1,
--   by 5m/8 when a ≥ 5 and by 5m/9 when b ≥ 3; what is left is below 60.
-- * 4 ∣ m: otherwise 2 ∥ m, and 4m/5 has d = 4e·d(t) ≥ 2(e+1)·d(t) = d(m).

namespace OMA.HCN

open OMA.S_oeis_a214873

lemma dc_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : (Nat.divisors (p ^ k)).card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

lemma dc_mul {a b : ℕ} (h : a.Coprime b) : (Nat.divisors (a * b)).card = (Nat.divisors a).card * (Nat.divisors b).card :=
  Nat.Coprime.card_divisors_mul h

lemma cop_pp {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (i j : ℕ) :
    (p ^ i).Coprime (q ^ j) :=
  Nat.Coprime.pow i j ((Nat.coprime_primes hp hq).mpr hpq)

/-- A smaller number with at least as many divisors contradicts high compositeness. -/
lemma key {m A B t : ℕ} (hm : IsHighlyComposite m) (h : m = A * t) (hB : 0 < B) (hBA : B < A)
    (hA : A.Coprime t) (hBt : B.Coprime t) (hd : (Nat.divisors A).card ≤ (Nat.divisors B).card) : False := by
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, mul_zero] at h; have := hm.1; omega
    · exact h0
  have h1 : 1 ≤ B * t := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : B * t < m := by rw [h]; exact Nat.mul_lt_mul_of_pos_right hBA ht
  have h3 := hm.2 (B * t) h1 h2
  rw [h, dc_mul hA, dc_mul hBt] at h3
  have : (Nat.divisors A).card * (Nat.divisors t).card ≤ (Nat.divisors B).card * (Nat.divisors t).card := Nat.mul_le_mul_right _ hd
  omega

/-- Split off the full power of a prime. -/
lemma split {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    ∃ a t : ℕ, n = p ^ a * t ∧ ¬ p ∣ t :=
  ⟨_, _, (Nat.ordProj_mul_ordCompl_eq_self n p).symm, Nat.not_dvd_ordCompl hp hn⟩

lemma cop_of {p t : ℕ} (hp : p.Prime) (h : ¬ p ∣ t) (a : ℕ) : (p ^ a).Coprime t :=
  Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)

/-- Exchange: a missing smaller prime with a present larger prime is impossible. -/
lemma exch {m l r : ℕ} (hm : IsHighlyComposite m) (hl : l.Prime) (hr : r.Prime) (hlr : l < r)
    (hlm : ¬ l ∣ m) (hrm : r ∣ m) : False := by
  have hm0 : m ≠ 0 := by have := hm.1; omega
  obtain ⟨e, t, he, hrt⟩ := split hr hm0
  have he1 : e ≠ 0 := by
    rintro rfl; rw [pow_zero, one_mul] at he; exact hrt (he ▸ hrm)
  have hlt : ¬ l ∣ t := fun h => hlm (he ▸ Dvd.dvd.mul_left h _)
  have hcB : (l ^ 1).Coprime (r ^ (e - 1)) := cop_pp hl hr hlr.ne 1 (e - 1)
  rw [pow_one] at hcB
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hcB
  refine key hm he (B := l * r ^ e') (by positivity [hl.pos, hr.pos]) ?_ (cop_of hr hrt _) ?_ ?_
  · rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right hlr (by positivity [hr.pos])
  · exact Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hl).mpr hlt) (cop_of hr hrt _)
  · rw [dc_pow hr, dc_mul hcB, dc_pow hr, hl.divisors, Finset.card_pair hl.one_lt.ne]
    omega

lemma two_dvd {m : ℕ} (hm : IsHighlyComposite m) (h60 : 60 ≤ m) : 2 ∣ m := by
  by_contra h2
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hne : m.minFac ≠ 2 := fun h => h2 (h ▸ Nat.minFac_dvd m)
  exact exch hm Nat.prime_two hp (lt_of_le_of_ne hp.two_le (Ne.symm hne)) h2 (Nat.minFac_dvd m)

/-- A prime factor of the part coprime to the given small primes. -/
lemma big_factor {m t : ℕ} (htm : t ∣ m) (ht : 1 < t) :
    (t.minFac).Prime ∧ t.minFac ∣ m ∧ t.minFac ∣ t :=
  ⟨Nat.minFac_prime (by omega), (Nat.minFac_dvd t).trans htm, Nat.minFac_dvd t⟩

lemma three_dvd {m : ℕ} (hm : IsHighlyComposite m) (h60 : 60 ≤ m) : 3 ∣ m := by
  by_contra h3
  obtain ⟨a, t, he, hn2⟩ := split Nat.prime_two (show m ≠ 0 by omega)
  have htm : t ∣ m := ⟨2 ^ a, by rw [he, mul_comm]⟩
  rcases Nat.lt_or_ge 1 t with ht | ht
  · obtain ⟨hr, hrm, hrt⟩ := big_factor htm ht
    have r2 : t.minFac ≠ 2 := fun h => hn2 (h ▸ hrt)
    have r3 : t.minFac ≠ 3 := fun h => h3 (h ▸ hrm)
    have := hr.two_le
    exact exch hm Nat.prime_three hr (by omega) h3 hrm
  · have t1 : t = 1 := by
      rcases Nat.lt_or_ge t 1 with h | h
      · subst he; simp at h; subst h; simp at h60
      · omega
    rw [t1, mul_one] at he
    subst he
    have ha : 6 ≤ a := by
      by_contra h; push Not at h
      have : 2 ^ a ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hcB : (3 ^ 1).Coprime (2 ^ (a - 2)) := cop_pp Nat.prime_three Nat.prime_two (by norm_num) 1 _
    rw [pow_one] at hcB
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
    rw [Nat.add_sub_cancel] at hcB
    refine key hm (A := 2 ^ (a' + 2)) (t := 1) (B := 3 * 2 ^ a') (by rw [mul_one])
      (by positivity) ?_ (Nat.coprime_one_right _) (Nat.coprime_one_right _) ?_
    · rw [pow_add]; nlinarith [pow_pos (by norm_num : (0:ℕ) < 2) a']
    · rw [dc_pow Nat.prime_two, dc_mul hcB, dc_pow Nat.prime_two, Nat.prime_three.divisors,
        Finset.card_pair (by norm_num)]
      omega

lemma dc235 (x y z : ℕ) : (Nat.divisors (2 ^ x * 3 ^ y * 5 ^ z)).card = (x + 1) * (y + 1) * (z + 1) := by
  have c1 : (2 ^ x).Coprime (3 ^ y) := cop_pp Nat.prime_two Nat.prime_three (by norm_num) _ _
  have c2 : (2 ^ x * 3 ^ y).Coprime (5 ^ z) := Nat.Coprime.mul_left
    (cop_pp Nat.prime_two Nat.prime_five (by norm_num) _ _)
    (cop_pp Nat.prime_three Nat.prime_five (by norm_num) _ _)
  rw [dc_mul c2, dc_mul c1, dc_pow Nat.prime_two, dc_pow Nat.prime_three, dc_pow Nat.prime_five]

lemma five_dvd {m : ℕ} (hm : IsHighlyComposite m) (h60 : 60 ≤ m) : 5 ∣ m := by
  by_contra h5
  have hm0 : m ≠ 0 := by omega
  obtain ⟨a, u, he, hn2⟩ := split Nat.prime_two hm0
  have hu0 : u ≠ 0 := by rintro rfl; simp at he; exact hm0 he
  obtain ⟨b, t, he', hn3⟩ := split Nat.prime_three hu0
  have htm : t ∣ m := ⟨2 ^ a * 3 ^ b, by rw [he, he']; ring⟩
  have htu : t ∣ u := ⟨3 ^ b, by rw [he', mul_comm]⟩
  rcases Nat.lt_or_ge 1 t with ht | ht
  · obtain ⟨hr, hrm, hrt⟩ := big_factor htm ht
    have r3 : t.minFac ≠ 3 := fun h => hn3 (h ▸ hrt)
    have r2 : t.minFac ≠ 2 := fun h => hn2 ((h ▸ hrt).trans htu)
    have r5 : t.minFac ≠ 5 := fun h => h5 (h ▸ hrm)
    have := hr.two_le
    have r4 : t.minFac ≠ 4 := fun h => by rw [h] at hr; norm_num at hr
    exact exch hm Nat.prime_five hr (by omega) h5 hrm
  · have t1 : t = 1 := by
      rcases Nat.lt_or_ge t 1 with h | h
      · have : t = 0 := by omega
        subst this; simp at he'; exact absurd he' hu0
      · omega
    rw [t1, mul_one] at he'
    subst he'
    have hm' : m = 2 ^ a * 3 ^ b * 5 ^ 0 := by rw [pow_zero, mul_one, he]
    have ha : 1 ≤ a := by
      by_contra h0; push Not at h0
      have h2 := two_dvd hm h60
      rw [he, show a = 0 by omega, pow_zero, one_mul] at h2
      exact hn2 h2
    have hb : 1 ≤ b := by
      by_contra h0; push Not at h0
      have h3 := three_dvd hm h60
      rw [he, show b = 0 by omega, pow_zero, mul_one] at h3
      exact absurd ((Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3)) (by norm_num)
    have K := fun (x y : ℕ) (hlt : 2 ^ x * 3 ^ y * 5 ^ 1 < 2 ^ a * 3 ^ b * 5 ^ 0)
        (hd : (a + 1) * (b + 1) * (0 + 1) ≤ (x + 1) * (y + 1) * (1 + 1)) =>
      key hm (t := 1) (by rw [mul_one]; exact hm') (by positivity) hlt
        (Nat.coprime_one_right _) (Nat.coprime_one_right _) (by rw [dc235, dc235]; exact hd)
    by_cases c1 : a + b + 1 ≤ a * b
    · apply K (a - 1) (b - 1)
      · clear K hm' he
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        simp only [Nat.add_sub_cancel, pow_succ]; nlinarith [pow_pos (by norm_num : (0:ℕ) < 2) a',
          pow_pos (by norm_num : (0:ℕ) < 3) b']
      · have e1 : a - 1 + 1 = a := by omega
        have e2 : b - 1 + 1 = b := by omega
        rw [e1, e2]; nlinarith
    by_cases c2 : 5 ≤ a
    · apply K (a - 3) b
      · clear K hm' he
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 3 := ⟨a - 3, by omega⟩
        simp only [Nat.add_sub_cancel, pow_add]; nlinarith [pow_pos (by norm_num : (0:ℕ) < 2) a',
          pow_pos (by norm_num : (0:ℕ) < 3) b]
      · have e1 : a - 3 + 1 = a - 2 := by omega
        rw [e1]
        have : a + 1 ≤ (a - 2) * 2 := by omega
        nlinarith
    by_cases c3 : 3 ≤ b
    · apply K a (b - 2)
      · clear K hm' he
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
        simp only [Nat.add_sub_cancel, pow_add]; nlinarith [pow_pos (by norm_num : (0:ℕ) < 2) a,
          pow_pos (by norm_num : (0:ℕ) < 3) b']
      · have e1 : b - 2 + 1 = b - 1 := by omega
        rw [e1]
        have : b + 1 ≤ (b - 1) * 2 := by omega
        nlinarith
    · have ha4 : a ≤ 4 := by omega
      have hb2 : b ≤ 2 := by omega
      rw [hm'] at h60
      interval_cases a <;> interval_cases b <;> simp_all

lemma four_dvd {m : ℕ} (hm : IsHighlyComposite m) (h60 : 60 ≤ m) : 4 ∣ m := by
  by_contra h4
  have hm0 : m ≠ 0 := by omega
  obtain ⟨a, u, he, hn2⟩ := split Nat.prime_two hm0
  have hu0 : u ≠ 0 := by rintro rfl; simp at he; exact hm0 he
  have ha1 : a = 1 := by
    rcases Nat.lt_trichotomy a 1 with h | h | h
    · have h2 := two_dvd hm h60
      rw [he, show a = 0 by omega, pow_zero, one_mul] at h2
      exact absurd h2 hn2
    · exact h
    · exact absurd (he ▸ Dvd.dvd.mul_right (show 4 ∣ 2 ^ a from by
        rw [show (4:ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 (by omega)) u) h4
  subst ha1
  obtain ⟨e, t, he', h5t⟩ := split Nat.prime_five hu0
  have h5u : 5 ∣ u := by
    have h5 := five_dvd hm h60
    rw [he, pow_one] at h5
    exact (Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 5 2)).mp h5
  have he1 : e ≠ 0 := by
    rintro rfl; rw [pow_zero, one_mul] at he'; exact h5t (he' ▸ h5u)
  have h2t : ¬ 2 ∣ t := fun h => hn2 (he' ▸ Dvd.dvd.mul_left h _)
  have c25 : ∀ i j : ℕ, (2 ^ i).Coprime (5 ^ j) := cop_pp Nat.prime_two Nat.prime_five (by norm_num)
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  refine key hm (A := 2 ^ 1 * 5 ^ (e' + 1)) (t := t) (B := 2 ^ 3 * 5 ^ e')
    (by rw [he, he', mul_assoc]) (by positivity) ?_
    (Nat.Coprime.mul_left (cop_of Nat.prime_two h2t _) (cop_of Nat.prime_five h5t _))
    (Nat.Coprime.mul_left (cop_of Nat.prime_two h2t _) (cop_of Nat.prime_five h5t _)) ?_
  · rw [pow_succ 5 e']; norm_num
    nlinarith [pow_pos (by norm_num : (0:ℕ) < 5) e']
  · rw [dc_mul (c25 _ _), dc_mul (c25 _ _), dc_pow Nat.prime_two, dc_pow Nat.prime_two,
      dc_pow Nat.prime_five, dc_pow Nat.prime_five]
    omega

theorem sixty_dvd {m : ℕ} (hm : IsHighlyComposite m) (h60 : 60 ≤ m) : 60 ∣ m := by
  have h12 : 12 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 3)
    (four_dvd hm h60) (three_dvd hm h60)
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 12 5) h12 (five_dvd hm h60)

end OMA.HCN

theorem OMA.solution : OMA.R_oeis_a214873_R1.H1 := fun _ hm h60 => OMA.HCN.sixty_dvd hm h60
