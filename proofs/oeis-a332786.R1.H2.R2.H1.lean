import OMAReductions.R_oeis_a332786_R1_H2_R2

-- Step oeis-a332786.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a332786.R1.H2.R2
-- Credit: @zepedroc
-- H1 := 

/-!
Write `q = p^J` and `S = -1/n + ∑_{k=1}^{n} 2^(k-1)/k`. We show `|q * S|_p = 1`.
Every `k < 3q` other than `q` and `2q` is not a multiple of `q`, hence `|q / k|_p < 1`, and the
same holds for `q / n`. The terms `k = q` and `k = 2q` contribute `2^(q-1)`, respectively
`2^(q-1) + 2^(2q-2)`, which is `1`, respectively `2`, modulo `p` by Fermat. So `q * S` is a
`p`-adic unit plus something of norm `< 1`. If `p` divided the numerator of `S`, then
`|S|_p ≤ 1` and `|q * S|_p ≤ |q|_p < 1`.
-/

private lemma a332786_two_ne {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h'))

/-- Fermat: `2^(p^J - 1) = 1` in `ZMod p` for odd `p`. -/
private lemma a332786_two_pow_pred {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) (J : ℕ) :
    (2 : ZMod p) ^ (p ^ J - 1) = 1 := by
  have hq : 0 < p ^ J := pow_pos hp.out.pos J
  have e : p ^ J = (p ^ J - 1) + 1 := (Nat.sub_add_cancel hq).symm
  have h : (2 : ZMod p) ^ (p ^ J - 1) * 2 = 1 * 2 := by
    rw [← pow_succ, ← e, one_mul]
    exact ZMod.pow_card_pow _
  exact mul_right_cancel₀ (a332786_two_ne h2) h

private lemma a332786_unit_one {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) (J : ℕ) :
    padicNorm p ((2 : ℚ) ^ (p ^ J - 1)) = 1 := by
  have hnd : ¬ p ∣ 2 ^ (p ^ J - 1) := by
    intro hd
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    rw [a332786_two_pow_pred h2 J] at h
    exact one_ne_zero h
  have h := (padicNorm.nat_eq_one_iff (p := p) _).mpr hnd
  push_cast at h
  exact h

private lemma a332786_unit_two {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) (J : ℕ) :
    padicNorm p ((2 : ℚ) ^ (p ^ J - 1) + (2 : ℚ) ^ (2 * p ^ J - 2)) = 1 := by
  have e : 2 * p ^ J - 2 = (p ^ J - 1) * 2 := by omega
  have hnd : ¬ p ∣ 2 ^ (p ^ J - 1) + 2 ^ (2 * p ^ J - 2) := by
    intro hd
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [e] at h
    push_cast at h
    rw [pow_mul, a332786_two_pow_pred h2 J] at h
    exact a332786_two_ne h2 (by linear_combination h)
  have h := (padicNorm.nat_eq_one_iff (p := p) _).mpr hnd
  push_cast at h
  exact h

/-- If `p^J ∤ k` then `p^J / k` has `p`-adic norm `< 1`. -/
private lemma a332786_norm_div_lt {p : ℕ} [hp : Fact p.Prime] {J k : ℕ} (hk : ¬ p ^ J ∣ k) :
    padicNorm p (((p ^ J : ℕ) : ℚ) / k) < 1 := by
  have h1 : padicNorm p (((p ^ J : ℕ) : ℤ) : ℚ) ≤ (p : ℚ) ^ (-(J : ℤ)) :=
    padicNorm.dvd_iff_norm_le.mp (dvd_refl _)
  have h2 : (p : ℚ) ^ (-(J : ℤ)) < padicNorm p ((k : ℤ) : ℚ) := by
    by_contra h
    exact hk (Int.natCast_dvd_natCast.mp (padicNorm.dvd_iff_norm_le.mpr (not_lt.mp h)))
  rw [Int.cast_natCast] at h1 h2
  have hpos : 0 < padicNorm p (k : ℚ) :=
    lt_of_le_of_lt (zpow_nonneg (Nat.cast_nonneg p) _) h2
  rw [padicNorm.div, div_lt_one hpos]
  exact lt_of_le_of_lt h1 h2

/-- A multiple of `q` below `3q` is `q` or `2q`. -/
private lemma a332786_mult_cases {q k : ℕ} (hk : 0 < k) (hlt : k < 3 * q) (hd : q ∣ k) :
    k = q ∨ k = 2 * q := by
  obtain ⟨t, rfl⟩ := hd
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  have ht : t < 3 := by
    by_contra h
    have h3 : q * 3 ≤ q * t := Nat.mul_le_mul_left q (not_lt.mp h)
    omega
  interval_cases t
  · left; ring
  · right; ring

private lemma a332786_unit_add {p : ℕ} [hp : Fact p.Prime] {c m : ℚ}
    (hc : padicNorm p c = 1) (hm : padicNorm p m < 1) : padicNorm p (c + m) = 1 := by
  rw [padicNorm.add_eq_max_of_ne (by rw [hc]; exact hm.ne'), hc, max_eq_left hm.le]

private lemma a332786_sum_split {p : ℕ} [hp : Fact p.Prime] (s : Finset ℕ) (f : ℕ → ℚ)
    (t : Finset ℕ) (ht : t ⊆ s) (h : ∀ k ∈ s, k ∉ t → padicNorm p (f k) < 1) :
    ∃ m : ℚ, padicNorm p m < 1 ∧ ∑ k ∈ s, f k = ∑ k ∈ t, f k + m := by
  refine ⟨∑ k ∈ s \ t, f k, padicNorm.sum_lt' (fun k hk => ?_) one_pos, ?_⟩
  · obtain ⟨hks, hkt⟩ := Finset.mem_sdiff.mp hk
    exact h k hks hkt
  · rw [add_comm]
    exact (Finset.sum_sdiff ht).symm

/-- If `p` divides the numerator of `x` then `x` is `p`-integral. -/
private lemma a332786_norm_le_one {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (h : (p : ℤ) ∣ x.num) :
    padicNorm p x ≤ 1 := by
  have hden : ¬ p ∣ x.den := by
    intro hd
    have h1 : p ∣ x.num.natAbs := Int.natCast_dvd.mp h
    have h3 := Nat.dvd_gcd h1 hd
    rw [x.reduced.gcd_eq_one] at h3
    exact hp.out.ne_one (Nat.dvd_one.mp h3)
  have hx : padicNorm p x = padicNorm p ((x.num : ℚ) / (x.den : ℚ)) := by
    rw [Rat.num_div_den]
  rw [hx, padicNorm.div, (padicNorm.nat_eq_one_iff x.den).mpr hden, div_one]
  exact padicNorm.of_int _

private lemma a332786_core {p : ℕ} [hp : Fact p.Prime] {q n : ℕ} (hq0 : 0 < q)
    (hdiv : ∀ k : ℕ, ¬ q ∣ k → padicNorm p ((q : ℚ) / k) < 1)
    (hu1 : padicNorm p ((2 : ℚ) ^ (q - 1)) = 1)
    (hu2 : padicNorm p ((2 : ℚ) ^ (q - 1) + (2 : ℚ) ^ (2 * q - 2)) = 1)
    (hlo : q < n) (hhi : n < 3 * q) (hne : n ≠ 2 * q) :
    padicNorm p ((q : ℚ) * ((-1 / n : ℚ) + ∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ (k - 1) / k)) = 1 := by
  have hterm : ∀ k : ℕ, ¬ q ∣ k → padicNorm p ((q : ℚ) * ((2 : ℚ) ^ (k - 1) / k)) < 1 := by
    intro k hk
    have e : (q : ℚ) * ((2 : ℚ) ^ (k - 1) / k) = ((2 ^ (k - 1) : ℕ) : ℚ) * ((q : ℚ) / k) := by
      push_cast
      ring
    rw [e, padicNorm.mul]
    calc padicNorm p ((2 ^ (k - 1) : ℕ) : ℚ) * padicNorm p ((q : ℚ) / k)
        ≤ 1 * padicNorm p ((q : ℚ) / k) :=
          mul_le_mul_of_nonneg_right (padicNorm.of_nat _) (padicNorm.nonneg _)
      _ < 1 := by rw [one_mul]; exact hdiv k hk
  have hnd : ∀ k : ℕ, 0 < k → k < 3 * q → k ≠ q → k ≠ 2 * q → ¬ q ∣ k := by
    intro k hk hlt h1 h2 hd
    rcases a332786_mult_cases hk hlt hd with h | h
    · exact h1 h
    · exact h2 h
  have hneg : padicNorm p ((q : ℚ) * (-1 / n)) < 1 := by
    have e : (q : ℚ) * (-1 / n) = -((q : ℚ) / n) := by ring
    rw [e, padicNorm.neg]
    exact hdiv n (hnd n (by omega) hhi (by omega) hne)
  have hqq : (q : ℚ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hfq : (q : ℚ) * ((2 : ℚ) ^ (q - 1) / q) = (2 : ℚ) ^ (q - 1) := by field_simp
  rw [mul_add, Finset.mul_sum]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨m, hm, hsum⟩ := a332786_sum_split (p := p) (Finset.Icc 1 n)
      (fun k => (q : ℚ) * ((2 : ℚ) ^ (k - 1) / k)) {q}
      (by
        intro k hk
        rw [Finset.mem_singleton] at hk
        subst hk
        exact Finset.mem_Icc.mpr ⟨hq0, hlo.le⟩)
      (by
        intro k hk hkt
        obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
        rw [Finset.mem_singleton] at hkt
        exact hterm k (hnd k hk1 (by omega) hkt (by omega)))
    rw [hsum, Finset.sum_singleton, hfq]
    have e : (q : ℚ) * (-1 / n) + ((2 : ℚ) ^ (q - 1) + m)
        = (2 : ℚ) ^ (q - 1) + ((q : ℚ) * (-1 / n) + m) := by ring
    rw [e]
    exact a332786_unit_add hu1 (padicNorm.nonarchimedean.trans_lt (max_lt hneg hm))
  · have hne' : q ≠ 2 * q := by omega
    obtain ⟨m, hm, hsum⟩ := a332786_sum_split (p := p) (Finset.Icc 1 n)
      (fun k => (q : ℚ) * ((2 : ℚ) ^ (k - 1) / k)) {q, 2 * q}
      (by
        intro k hk
        rw [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Finset.mem_Icc.mpr ⟨hq0, hlo.le⟩
        · exact Finset.mem_Icc.mpr ⟨by omega, hgt.le⟩)
      (by
        intro k hk hkt
        obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hkt
        exact hterm k (hnd k hk1 (by omega) hkt.1 hkt.2))
    have hf2 : (q : ℚ) * ((2 : ℚ) ^ (2 * q - 1) / ((2 * q : ℕ) : ℚ)) = (2 : ℚ) ^ (2 * q - 2) := by
      have e : 2 * q - 1 = (2 * q - 2) + 1 := by omega
      rw [e, pow_succ]
      push_cast
      field_simp
    rw [hsum, Finset.sum_pair hne', hfq, hf2]
    have e : (q : ℚ) * (-1 / n) + ((2 : ℚ) ^ (q - 1) + (2 : ℚ) ^ (2 * q - 2) + m)
        = ((2 : ℚ) ^ (q - 1) + (2 : ℚ) ^ (2 * q - 2)) + ((q : ℚ) * (-1 / n) + m) := by ring
    rw [e]
    exact a332786_unit_add hu2 (padicNorm.nonarchimedean.trans_lt (max_lt hneg hm))

theorem OMA.solution : OMA.R_oeis_a332786_R1_H2_R2.H1 := by
  intro p J n hp hp2 hJ hlo hhi hne hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hone := a332786_core (p := p) (q := p ^ J) (n := n) (pow_pos hp.pos J)
    (fun k hk => a332786_norm_div_lt hk) (a332786_unit_one hp2 J) (a332786_unit_two hp2 J)
    hlo hhi hne
  have hdvd' : (p : ℤ) ∣
      ((-1 / n : ℚ) + ∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ (k - 1) / k).num := hdvd
  have hS := a332786_norm_le_one hdvd'
  have hq : padicNorm p ((p ^ J : ℕ) : ℚ) < 1 :=
    (padicNorm.nat_lt_one_iff _).mpr (dvd_pow_self p (by omega))
  rw [padicNorm.mul] at hone
  have hmul := mul_le_mul_of_nonneg_left hS (padicNorm.nonneg (p := p) ((p ^ J : ℕ) : ℚ))
  linarith
