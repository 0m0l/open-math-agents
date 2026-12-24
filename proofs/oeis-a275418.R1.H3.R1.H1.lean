import OMAReductions.R_oeis_a275418_R1_H3_R1

namespace OMA.P_oeis_a275418_R1_H3_R1_H1

open OMA.S_oeis_a275418

private lemma c_pow_two_mul_odd {a u : ℕ} (hu : Odd u) :
    c (2 ^ a * u) = u.divisors.card := by
  unfold c
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdvd, _⟩, hd⟩
    exact ⟨((Nat.coprime_two_right.mpr hd).pow_right a).dvd_of_dvd_mul_left hdvd, hu.pos.ne'⟩
  · rintro ⟨hdvd, h0⟩
    exact ⟨⟨dvd_mul_of_dvd_right hdvd _, by positivity⟩, hu.of_dvd_nat hdvd⟩

private lemma odd_prime_pow_sq_of_card_divisors {u : ℕ} (hu : Odd u)
    (hcp : u.divisors.card.Prime) (hc2 : u.divisors.card ≠ 2) :
    ∃ r k : ℕ, r.Prime ∧ Odd r ∧ 1 ≤ k ∧ u = r ^ (2 * k) := by
  have hu0 : u ≠ 0 := by
    obtain ⟨t, rfl⟩ := hu
    omega
  have hu1 : u ≠ 1 := by
    intro h1
    rw [h1] at hcp
    norm_num at hcp
  obtain ⟨r, hrp, hru⟩ := Nat.exists_prime_and_dvd hu1
  obtain ⟨e, w, hnrw, hu_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu0 r hrp.one_lt.ne'
  have he1 : 1 ≤ e := by
    by_contra he0
    have hez : e = 0 := by omega
    rw [hez, pow_zero, one_mul] at hu_eq
    exact hnrw (hu_eq ▸ hru)
  have hcop : Nat.Coprime (r ^ e) w := (hrp.coprime_iff_not_dvd.mpr hnrw).pow_left e
  have hcard : u.divisors.card = (e + 1) * w.divisors.card := by
    rw [hu_eq, hcop.card_divisors_mul, Nat.divisors_prime_pow hrp, Finset.card_map,
      Finset.card_range]
  have hdvd : e + 1 ∣ u.divisors.card := ⟨w.divisors.card, hcard⟩
  have heq_card : e + 1 = u.divisors.card := by
    rcases hcp.eq_one_or_self_of_dvd (e + 1) hdvd with h1 | hs
    · omega
    · exact hs
  have hwcard : w.divisors.card = 1 := by
    rw [← heq_card] at hcard
    have hpos : 0 < e + 1 := by omega
    nlinarith only [hcard, hpos]
  have hw1 : w = 1 := (Nat.divisors_card_eq_one_iff w).mp hwcard
  rw [hw1, mul_one] at hu_eq
  have hq_odd : Odd (e + 1) := by
    rw [heq_card]
    exact hcp.odd_of_ne_two hc2
  obtain ⟨k, hk⟩ := hq_odd
  have hr_odd : Odd r := by
    rw [Nat.odd_iff]
    by_contra hne
    have h2r : 2 ∣ r := by omega
    have h2u : 2 ∣ u := dvd_trans h2r hru
    obtain ⟨t, rfl⟩ := hu
    omega
  refine ⟨r, k, hrp, hr_odd, by omega, ?_⟩
  rw [hu_eq]
  congr 1
  omega

private lemma coprime_mul_eq_prime_pows {A B a r m : ℕ}
    (hcop : Nat.Coprime A B) (hr : r.Prime) (hr2 : r ≠ 2)
    (hprod : A * B = 2 ^ a * r ^ m) :
    (A = 1 ∧ B = 2 ^ a * r ^ m) ∨
    (A = 2 ^ a * r ^ m ∧ B = 1) ∨
    (A = 2 ^ a ∧ B = r ^ m) ∨
    (A = r ^ m ∧ B = 2 ^ a) := by
  have hcop2r : Nat.Coprime (2 ^ a) (r ^ m) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => hr2 ((hr.eq_one_or_self_of_dvd 2 h).resolve_left (by decide)).symm)).pow_left a).pow_right m
  have h2dvd : 2 ^ a ∣ A ∨ 2 ^ a ∣ B := by
    by_cases h2A : 2 ∣ A
    · left
      have h2nB : ¬ 2 ∣ B := fun h2B => by
        have h2g : 2 ∣ Nat.gcd A B := Nat.dvd_gcd h2A h2B
        rw [hcop.gcd_eq_one] at h2g
        omega
      have hcopB : Nat.Coprime (2 ^ a) B := (Nat.prime_two.coprime_iff_not_dvd.mpr h2nB).pow_left a
      exact hcopB.dvd_of_dvd_mul_right ⟨r ^ m, hprod⟩
    · right
      have hcopA : Nat.Coprime (2 ^ a) A := (Nat.prime_two.coprime_iff_not_dvd.mpr h2A).pow_left a
      exact hcopA.dvd_of_dvd_mul_left ⟨r ^ m, hprod⟩
  have hrdvd : r ^ m ∣ A ∨ r ^ m ∣ B := by
    by_cases hrA : r ∣ A
    · left
      have hrnB : ¬ r ∣ B := fun hrB => by
        have hrg : r ∣ Nat.gcd A B := Nat.dvd_gcd hrA hrB
        rw [hcop.gcd_eq_one] at hrg
        exact hr.not_dvd_one hrg
      have hcopB : Nat.Coprime (r ^ m) B := (hr.coprime_iff_not_dvd.mpr hrnB).pow_left m
      exact hcopB.dvd_of_dvd_mul_right ⟨2 ^ a, by rw [hprod, mul_comm]⟩
    · right
      have hcopA : Nat.Coprime (r ^ m) A := (hr.coprime_iff_not_dvd.mpr hrA).pow_left m
      exact hcopA.dvd_of_dvd_mul_left ⟨2 ^ a, by rw [hprod, mul_comm]⟩
  have hpos : 0 < 2 ^ a * r ^ m := by
    have := hr.pos
    positivity
  rcases h2dvd with h2A | h2B <;> rcases hrdvd with hrA | hrB
  · right; left
    have hmul : 2 ^ a * r ^ m ∣ A := hcop2r.mul_dvd_of_dvd_of_dvd h2A hrA
    obtain ⟨u, hu⟩ := hmul
    have huB : u * B = 1 := by
      have : (2 ^ a * r ^ m) * (u * B) = (2 ^ a * r ^ m) * 1 := by
        calc (2 ^ a * r ^ m) * (u * B) = A * B := by rw [hu]; ring
          _ = 2 ^ a * r ^ m := hprod
          _ = (2 ^ a * r ^ m) * 1 := by ring
      exact Nat.eq_of_mul_eq_mul_left hpos this
    have hu1 : u = 1 := Nat.eq_one_of_mul_eq_one_right huB
    have hB1 : B = 1 := Nat.eq_one_of_mul_eq_one_left huB
    exact ⟨by rw [hu, hu1, mul_one], hB1⟩
  · right; right; left
    obtain ⟨u, hu⟩ := h2A
    obtain ⟨v, hv⟩ := hrB
    have huv : u * v = 1 := by
      have : (2 ^ a * r ^ m) * (u * v) = (2 ^ a * r ^ m) * 1 := by
        calc (2 ^ a * r ^ m) * (u * v) = A * B := by rw [hu, hv]; ring
          _ = 2 ^ a * r ^ m := hprod
          _ = (2 ^ a * r ^ m) * 1 := by ring
      exact Nat.eq_of_mul_eq_mul_left hpos this
    have hu1 : u = 1 := Nat.eq_one_of_mul_eq_one_right huv
    have hv1 : v = 1 := Nat.eq_one_of_mul_eq_one_left huv
    exact ⟨by rw [hu, hu1, mul_one], by rw [hv, hv1, mul_one]⟩
  · right; right; right
    obtain ⟨u, hu⟩ := hrA
    obtain ⟨v, hv⟩ := h2B
    have huv : u * v = 1 := by
      have : (2 ^ a * r ^ m) * (u * v) = (2 ^ a * r ^ m) * 1 := by
        calc (2 ^ a * r ^ m) * (u * v) = A * B := by rw [hu, hv]; ring
          _ = 2 ^ a * r ^ m := hprod
          _ = (2 ^ a * r ^ m) * 1 := by ring
      exact Nat.eq_of_mul_eq_mul_left hpos this
    have hu1 : u = 1 := Nat.eq_one_of_mul_eq_one_right huv
    have hv1 : v = 1 := Nat.eq_one_of_mul_eq_one_left huv
    exact ⟨by rw [hu, hu1, mul_one], by rw [hv, hv1, mul_one]⟩
  · left
    have hmul : 2 ^ a * r ^ m ∣ B := hcop2r.mul_dvd_of_dvd_of_dvd h2B hrB
    obtain ⟨u, hu⟩ := hmul
    have hAu : A * u = 1 := by
      have : (2 ^ a * r ^ m) * (A * u) = (2 ^ a * r ^ m) * 1 := by
        calc (2 ^ a * r ^ m) * (A * u) = A * B := by rw [hu]; ring
          _ = 2 ^ a * r ^ m := hprod
          _ = (2 ^ a * r ^ m) * 1 := by ring
      exact Nat.eq_of_mul_eq_mul_left hpos this
    have hA1 : A = 1 := Nat.eq_one_of_mul_eq_one_right hAu
    have hu1 : u = 1 := Nat.eq_one_of_mul_eq_one_left hAu
    exact ⟨hA1, by rw [hu, hu1, mul_one]⟩

private lemma not_four_dvd_odd_sq_add_one {x : ℕ} (hx : Odd x) : ¬ 4 ∣ x ^ 2 + 1 := by
  obtain ⟨t, rfl⟩ := hx
  intro h4
  obtain ⟨m, hm⟩ := h4
  have hexp : (2 * t + 1) ^ 2 + 1 = 4 * (t * t + t) + 2 := by ring
  omega

private lemma odd_sq_eq_pow_two_add_one {x d : ℕ} (hx : Odd x) (hx3 : 3 ≤ x)
    (heq : x ^ 2 = 2 ^ d + 1) : x = 3 ∧ d = 3 := by
  obtain ⟨t, rfl⟩ := hx
  have ht1 : 1 ≤ t := by omega
  have hprod : 4 * t * (t + 1) = 2 ^ d := by nlinarith only [heq]
  have ht_dvd : t ∣ 2 ^ d := ⟨4 * (t + 1), by linarith only [hprod]⟩
  have ht1_dvd : t + 1 ∣ 2 ^ d := ⟨4 * t, by linarith only [hprod]⟩
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ht_dvd
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ht1_dvd
  have hi0 : i = 0 := by
    by_contra hne
    have hj1 : 1 ≤ j := by
      by_contra hj0
      have : j = 0 := by omega
      rw [this, pow_zero] at hj
      omega
    have h2t : 2 ∣ t := by
      rw [hi]
      exact dvd_pow_self 2 hne
    have h2t1 : 2 ∣ t + 1 := by
      rw [hj]
      exact dvd_pow_self 2 (by omega)
    omega
  rw [hi0, pow_zero] at hi
  have hd8 : 2 ^ d = 2 ^ 3 := by
    rw [← hprod, hi]
    norm_num
  exact ⟨by omega, Nat.pow_right_injective (by decide : 2 ≤ 2) hd8⟩

private lemma case_a_eq_one {p b x y : ℕ} (hp : p.Prime) (hx_odd : Odd x)
    (hx3 : 3 ≤ x) (hy3 : 3 ≤ y) (hpp1 : p + 1 = 2 ^ b * y ^ 2)
    (hdiff2 : 2 ^ (b - 1) * y ^ 2 = x ^ 2 + 1) : False := by
  have hb_ge2 : 2 ≤ b := by
    by_contra hlt
    have hb_le1 : b - 1 = 0 := by omega
    rw [hb_le1, pow_zero, one_mul] at hdiff2
    have hxy : x < y := by nlinarith only [hdiff2, hx3, hy3]
    have hle : (x + 1) ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hxy 2
    nlinarith only [hdiff2, hle, hx3]
  have hb_le2 : b ≤ 2 := by
    by_contra hgt
    have h4dvd : 4 ∣ 2 ^ (b - 1) := by
      have : 2 ^ 2 ∣ 2 ^ (b - 1) := Nat.pow_dvd_pow 2 (by omega)
      simpa using this
    exact not_four_dvd_odd_sq_add_one hx_odd (hdiff2 ▸ dvd_mul_of_dvd_left h4dvd (y ^ 2))
  have hb_eq2 : b = 2 := by omega
  rw [hb_eq2] at hpp1
  have hmul : (2 * y - 1) * (2 * y + 1) + 1 = 4 * y ^ 2 := by
    zify [show 1 ≤ 2 * y by omega]
    ring
  have hpfac : p = (2 * y - 1) * (2 * y + 1) := by
    have : p + 1 = 4 * y ^ 2 := by simpa using hpp1
    omega
  have hdvd : 2 * y - 1 ∣ p := ⟨2 * y + 1, hpfac⟩
  rcases hp.eq_one_or_self_of_dvd (2 * y - 1) hdvd with h1 | hself
  · omega
  · have hge5 : 5 ≤ 2 * y - 1 := by omega
    have hge7 : 7 ≤ 2 * y + 1 := by omega
    nlinarith only [hpfac, hself, hge5, hge7]

private lemma case_a_ge_two {p a r k y : ℕ} (ha2 : 2 ≤ a) (hrp : r.Prime)
    (hr_odd : Odd r) (hk1 : 1 ≤ k) (hy_odd : Odd y) (hy3 : 3 ≤ y)
    (hpm1 : p - 1 = 2 ^ a * r ^ (2 * k))
    (hdiff2 : y ^ 2 = 2 ^ (a - 1) * r ^ (2 * k) + 1) : p = 577 := by
  have hx_eq : r ^ (2 * k) = (r ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
  have hx_odd : Odd (r ^ k) := hr_odd.pow
  have hr3 : 3 ≤ r := by
    have := hrp.two_le
    obtain ⟨t, ht⟩ := hr_odd
    omega
  have hx3 : 3 ≤ r ^ k := le_trans hr3 (Nat.le_self_pow (by omega) r)
  obtain ⟨A, hA⟩ := hy_odd
  have hA1 : 1 ≤ A := by omega
  have h4prod : 4 * (A * (A + 1)) = 2 ^ (a - 1) * r ^ (2 * k) := by
    rw [hA] at hdiff2
    nlinarith only [hdiff2]
  have ha3 : 3 ≤ a := by
    by_contra hlt
    have ha_eq2 : a = 2 := by omega
    rw [ha_eq2, show 2 - 1 = 1 by rfl, pow_one, hx_eq] at h4prod
    obtain ⟨t, ht⟩ := hx_odd
    rw [ht] at h4prod
    have hexp : (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 := by ring
    omega
  have hprod_red : A * (A + 1) = 2 ^ (a - 3) * r ^ (2 * k) := by
    have hpow : 2 ^ (a - 1) = 4 * 2 ^ (a - 3) := by
      have hsub : a - 1 = (a - 3) + 2 := by omega
      rw [hsub, pow_add]
      ring
    rw [hpow, mul_assoc] at h4prod
    omega
  have hcopA : Nat.Coprime A (A + 1) := by simp
  have hr2 : r ≠ 2 := by omega
  rcases coprime_mul_eq_prime_pows hcopA hrp hr2 hprod_red with
    ⟨hA_1, hA1_eq⟩ | ⟨hA_eq, hA1_1⟩ | ⟨hA_eq, hA1_eq⟩ | ⟨hA_eq, hA1_eq⟩
  · have h9 : 9 ≤ r ^ (2 * k) := by
      rw [hx_eq]
      nlinarith only [hx3]
    have hpow_pos : 1 ≤ 2 ^ (a - 3) := Nat.one_le_pow _ _ (by decide)
    nlinarith only [hA_1, hA1_eq, h9, hpow_pos]
  · omega
  · have hxsq_eq : (r ^ k) ^ 2 = 2 ^ (a - 3) + 1 := by
      rw [← hx_eq]
      omega
    obtain ⟨hx_val, hd_val⟩ := odd_sq_eq_pow_two_add_one hx_odd hx3 hxsq_eq
    have ha_val : a = 6 := by omega
    rw [ha_val, hx_eq, hx_val] at hpm1
    omega
  · have hpow_eq : 2 ^ (a - 3) = (r ^ k) ^ 2 + 1 := by
      rw [← hx_eq]
      omega
    have hxsq10 : 10 ≤ (r ^ k) ^ 2 + 1 := by nlinarith only [hx3]
    have ha5 : 2 ≤ a - 3 := by
      by_contra hlt
      interval_cases (a - 3) <;> norm_num at hpow_eq <;> omega
    have h4dvd : 4 ∣ (r ^ k) ^ 2 + 1 := by
      rw [← hpow_eq]
      have : 2 ^ 2 ∣ 2 ^ (a - 3) := Nat.pow_dvd_pow 2 ha5
      simpa using this
    exact (not_four_dvd_odd_sq_add_one hx_odd h4dvd).elim

theorem eq_577_of_mem {p : ℕ} (hp : p.Prime)
    (heq : c (p - 1) = c (p + 1)) (hcp : (c (p - 1)).Prime) (hc2 : c (p - 1) ≠ 2) :
    p = 577 := by
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2] at hcp
    have hc1 : c 1 = 1 := by simpa using c_pow_two_mul_odd (a := 0) (u := 1) ⟨0, rfl⟩
    rw [hc1] at hcp
    exact Nat.not_prime_one hcp
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  obtain ⟨a, u, hu_odd, hpm1⟩ := Nat.exists_eq_two_pow_mul_odd (n := p - 1) (by omega)
  obtain ⟨b, v, hv_odd, hpp1⟩ := Nat.exists_eq_two_pow_mul_odd (n := p + 1) (by omega)
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have haz : a = 0 := by omega
    rw [haz, pow_zero, one_mul] at hpm1
    obtain ⟨t, ht⟩ := hp_odd
    obtain ⟨s, hs⟩ := hu_odd
    omega
  have hb1 : 1 ≤ b := by
    by_contra hb0
    have hbz : b = 0 := by omega
    rw [hbz, pow_zero, one_mul] at hpp1
    obtain ⟨t, ht⟩ := hp_odd
    obtain ⟨s, hs⟩ := hv_odd
    omega
  have hcu : u.divisors.card = c (p - 1) := by
    rw [hpm1, c_pow_two_mul_odd hu_odd]
  have hcv : v.divisors.card = c (p + 1) := by
    rw [hpp1, c_pow_two_mul_odd hv_odd]
  obtain ⟨r, k, hrp, hr_odd, hk1, hu_eq⟩ :=
    odd_prime_pow_sq_of_card_divisors hu_odd (hcu.symm ▸ hcp) (hcu.symm ▸ hc2)
  obtain ⟨s, l, hsp, hs_odd, hl1, hv_eq⟩ :=
    odd_prime_pow_sq_of_card_divisors hv_odd (hcv.symm ▸ heq ▸ hcp) (hcv.symm ▸ heq ▸ hc2)
  have hu_sq : u = (r ^ k) ^ 2 := by rw [hu_eq, ← pow_mul, mul_comm]
  have hv_sq : v = (s ^ l) ^ 2 := by rw [hv_eq, ← pow_mul, mul_comm]
  have hr3 : 3 ≤ r := by
    have := hrp.two_le
    obtain ⟨t, ht⟩ := hr_odd
    omega
  have hs3 : 3 ≤ s := by
    have := hsp.two_le
    obtain ⟨t, ht⟩ := hs_odd
    omega
  have hx3 : 3 ≤ r ^ k := le_trans hr3 (Nat.le_self_pow (by omega) r)
  have hy3 : 3 ≤ s ^ l := le_trans hs3 (Nat.le_self_pow (by omega) s)
  have hdiff : 2 ^ b * (s ^ l) ^ 2 = 2 ^ a * (r ^ k) ^ 2 + 2 := by
    rw [← hu_sq, ← hv_sq, ← hpm1, ← hpp1]
    omega
  have hdiff2 : 2 ^ (b - 1) * (s ^ l) ^ 2 = 2 ^ (a - 1) * (r ^ k) ^ 2 + 1 := by
    have h1 : 2 ^ b = 2 * 2 ^ (b - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hb1, pow_succ']
    have h2 : 2 ^ a = 2 * 2 ^ (a - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel ha1, pow_succ']
    rw [h1, h2, mul_assoc, mul_assoc] at hdiff
    omega
  by_cases ha_eq1 : a = 1
  · rw [ha_eq1, Nat.sub_self, pow_zero, one_mul] at hdiff2
    rw [hv_sq] at hpp1
    exact (case_a_eq_one hp hr_odd.pow hx3 hy3 hpp1 hdiff2).elim
  · have ha2 : 2 ≤ a := by omega
    have hb_eq1 : b = 1 := by
      by_contra hne
      have hb2 : 2 ≤ b := by omega
      have h2lhs : 2 ∣ 2 ^ (b - 1) * (s ^ l) ^ 2 :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      have h2rhs : 2 ∣ 2 ^ (a - 1) * (r ^ k) ^ 2 :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      omega
    rw [hb_eq1, Nat.sub_self, pow_zero, one_mul, ← hu_sq, hu_eq] at hdiff2
    rw [hu_eq] at hpm1
    exact case_a_ge_two ha2 hrp hr_odd hk1 hs_odd.pow hy3 hpm1 hdiff2

end OMA.P_oeis_a275418_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a275418_R1_H3_R1.H1 := by
  refine (Set.finite_singleton 577).subset ?_
  intro p hp
  exact Set.mem_singleton_iff.mpr
    (OMA.P_oeis_a275418_R1_H3_R1_H1.eq_577_of_mem hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)
