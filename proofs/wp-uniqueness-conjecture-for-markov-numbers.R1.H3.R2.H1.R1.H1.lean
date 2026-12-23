import OMAReductions.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R2_H1_R1

/-!
# Proof of Fibonacci-Branch Small-Cofactor Prime-Power Uniqueness (`R1.H3.R2.H1.R1.H1`)

We prove `OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R2_H1_R1.H1`:
for any Fibonacci-branch normalized Markov triple `(1, b, c)` with `610 ≤ c` and any competing
normalized Markov triple `(a', b', c)` with `2 ≤ a'`, neither `3 * c + 2` nor `3 * c - 2` can
have an odd prime-power divisor `q^e` with small cofactor `d` satisfying
`(75 * a' + 86) * d ≤ 39 * (15 * a' - 1)` (plus case) or
`5 * (5 * a' + 4) * d ≤ 13 * (15 * a' - 1)` (minus case).

Key ingredients:
1. Sharp Fibonacci-branch convergent bound `610 * b ≤ 233 * c` for `610 ≤ c`, giving the
   homogeneous bound `13 * (b + 1) < 5 * c` (and `13 * b < 5 * c`).
2. Vieta-descent companion ratio bound `5 * a' ≤ 2 * b'` for every normalized Markov triple
   `(a', b', c)` with `2 ≤ a'`, sharpening the companion inequality to `(15 * a' - 1) * b' ≤ 5 * c`.
3. Odd prime-power quadratic congruence matching on `((b ± 1)^2 + c^2)` and `((b' ± a')^2 + c^2)`
   modulo `q^e`, forcing `a' = 1` and contradicting `2 ≤ a'`.
-/

namespace OMA.P_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R2_H1_R1_H1

open OMA.S_wp_uniqueness_conjecture_for_markov_numbers

private theorem fib_bound_610 {b c : ℕ} (h : IsNormalizedMarkovTriple 1 b c)
    (hc : 610 ≤ c) : 610 * (b : ℤ) ≤ 233 * (c : ℤ) := by
  have hcZ : (610 : ℤ) ≤ c := by exact_mod_cast hc
  have hbc : (b : ℤ) ≤ c := by exact_mod_cast h.2.2.1
  have heq : (1 : ℤ) + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * (b : ℤ) * (c : ℤ) := by
    have hraw : (1 : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * (1 : ℤ) * b * c := by
      exact_mod_cast h.2.2.2
    linarith
  have hfac : (610 * (b : ℤ) - 233 * c) * (610 * b - 1597 * c) = (c : ℤ) ^ 2 - 610 ^ 2 := by
    nlinarith only [heq]
  have hnonneg : 0 ≤ (c : ℤ) ^ 2 - 610 ^ 2 := by nlinarith only [hcZ]
  have hneg : 610 * (b : ℤ) - 1597 * c < 0 := by nlinarith only [hbc, hcZ]
  nlinarith only [hfac, hnonneg, hneg]

private theorem fib_plus_one_bound {b c : ℕ} (h : IsNormalizedMarkovTriple 1 b c)
    (hc : 610 ≤ c) : 13 * ((b : ℤ) + 1) < 5 * (c : ℤ) := by
  have h610 := fib_bound_610 h hc
  have hcZ : (610 : ℤ) ≤ c := by exact_mod_cast hc
  linarith only [h610, hcZ]

private theorem companion_bound {a b c : ℕ} (h : IsNormalizedMarkovTriple a b c)
    (ha : 2 ≤ a) : (3 * (a : ℤ) - 1) * (b : ℤ) < (c : ℤ) := by
  have haZ : (2 : ℤ) ≤ a := by exact_mod_cast ha
  have hab : (a : ℤ) ≤ b := by exact_mod_cast h.2.1
  have hbc : (b : ℤ) ≤ c := by exact_mod_cast h.2.2.1
  have heq : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * a * b * c := by
    exact_mod_cast h.2.2.2
  have hsq : (a : ℤ) ^ 2 ≤ (b : ℤ) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ (b : ℤ) + a by omega)]
  have hlt : (b : ℤ) ^ 2 < (3 * (a : ℤ) - 2) * (b : ℤ) ^ 2 := by
    simpa only [one_mul] using
      mul_lt_mul_of_pos_right (show (1 : ℤ) < 3 * (a : ℤ) - 2 by omega)
        (pow_pos (show (0 : ℤ) < b by omega) 2)
  have hfactor : ((c : ℤ) - b) * ((c : ℤ) - (3 * (a : ℤ) - 1) * b) =
      (3 * (a : ℤ) - 2) * (b : ℤ) ^ 2 - (a : ℤ) ^ 2 := by
    nlinarith only [heq]
  by_contra! hn
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbc) (sub_nonpos.mpr hn)
  linarith only [hfactor, hnonpos, hsq, hlt]

private theorem companion_ratio_bound {a b c : ℕ} (h : IsNormalizedMarkovTriple a b c)
    (ha : 2 ≤ a) : 5 * (a : ℤ) ≤ 2 * (b : ℤ) := by
  have haZ : (2 : ℤ) ≤ a := by exact_mod_cast ha
  have hab : (a : ℤ) ≤ b := by exact_mod_cast h.2.1
  have hbc : (b : ℤ) ≤ c := by exact_mod_cast h.2.2.1
  have heq : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * a * b * c := by
    exact_mod_cast h.2.2.2
  have hcb := companion_bound h ha
  have h5bc : 5 * (b : ℤ) < (c : ℤ) := by nlinarith only [hcb, haZ, hab]
  have hc_lt : c < 3 * a * b := by
    have : (c : ℤ) ^ 2 < 3 * a * b * c := by nlinarith only [heq, haZ, hab]
    have : (c : ℤ) < 3 * a * b := by nlinarith only [this, h5bc, hab, haZ]
    exact_mod_cast this
  let c' : ℕ := 3 * a * b - c
  have hc'pos : 0 < c' := by dsimp [c']; omega
  have hc'Z : (c' : ℤ) = 3 * (a : ℤ) * b - c := by
    dsimp [c']
    rw [Nat.cast_sub hc_lt.le]
    push_cast
    ring
  have hcc' : (c : ℤ) * c' = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
    nlinarith only [heq, hc'Z]
  have hc'ltb : c' < b := by
    have : (c : ℤ) * c' < (c : ℤ) * b := by nlinarith only [hcc', h5bc, haZ, hab]
    have : (c' : ℤ) < b := by nlinarith only [this, h5bc, haZ, hab]
    exact_mod_cast this
  have heq' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c' : ℤ) ^ 2 = 3 * a * b * c' := by
    nlinarith only [hcc', hc'Z]
  by_cases hac' : a ≤ c'
  · have ht' : IsNormalizedMarkovTriple a c' b := by
      refine ⟨by omega, hac', hc'ltb.le, ?_⟩
      have hN : (a : ℤ) ^ 2 + (c' : ℤ) ^ 2 + (b : ℤ) ^ 2 = 3 * a * c' * b := by
        linarith only [heq']
      exact_mod_cast hN
    have hcb' := companion_bound ht' ha
    have hac'Z : (a : ℤ) ≤ c' := by exact_mod_cast hac'
    nlinarith only [hcb', haZ, hac'Z]
  · have hc'lea : c' ≤ a := by omega
    have ht' : IsNormalizedMarkovTriple c' a b := by
      refine ⟨hc'pos, hc'lea, h.2.1, ?_⟩
      have hN : (c' : ℤ) ^ 2 + (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = 3 * c' * a * b := by
        linarith only [heq']
      exact_mod_cast hN
    by_cases hc'2 : 2 ≤ c'
    · have hcb' := companion_bound ht' hc'2
      have hc'2Z : (2 : ℤ) ≤ c' := by exact_mod_cast hc'2
      nlinarith only [hcb', hc'2Z, haZ]
    · have hc'1 : c' = 1 := by omega
      have hfib : (1 : ℤ) + (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = 3 * a * b := by
        have h1Z : (c' : ℤ) = 1 := by exact_mod_cast hc'1
        rw [h1Z] at heq'
        linarith only [heq']
      have hfac : (2 * (b : ℤ) - 5 * a) * (2 * b - a) = (a : ℤ) ^ 2 - 4 := by
        nlinarith only [hfib]
      have hnonneg : 0 ≤ (a : ℤ) ^ 2 - 4 := by nlinarith only [haZ]
      have hpos : 0 < 2 * (b : ℤ) - a := by linarith only [haZ, hab]
      nlinarith only [hfac, hnonneg, hpos]

private theorem sharp_companion_bound {a b c : ℕ} (h : IsNormalizedMarkovTriple a b c)
    (ha : 2 ≤ a) : (15 * (a : ℤ) - 1) * (b : ℤ) ≤ 5 * (c : ℤ) := by
  have haZ : (2 : ℤ) ≤ a := by exact_mod_cast ha
  have hab : (a : ℤ) ≤ b := by exact_mod_cast h.2.1
  have hbc : (b : ℤ) ≤ c := by exact_mod_cast h.2.2.1
  have heq : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * a * b * c := by
    exact_mod_cast h.2.2.2
  have hrat := companion_ratio_bound h ha
  have hsq : 25 * (a : ℤ) ^ 2 ≤ 4 * (b : ℤ) ^ 2 := by
    nlinarith only [hrat, haZ, hab]
  have hge4 : 4 * (b : ℤ) ^ 2 ≤ (15 * (a : ℤ) - 26) * (b : ℤ) ^ 2 := by
    have hb2 : 0 ≤ (b : ℤ) ^ 2 := sq_nonneg (b : ℤ)
    nlinarith only [haZ, hb2]
  have hfac : (5 * (c : ℤ) - b) * (5 * c - (15 * (a : ℤ) - 1) * b) =
      (15 * (a : ℤ) - 26) * (b : ℤ) ^ 2 - 25 * (a : ℤ) ^ 2 := by
    nlinarith only [heq]
  have hpos : 0 < 5 * (c : ℤ) - b := by linarith only [haZ, hab, hbc]
  nlinarith only [hfac, hsq, hge4, hpos]

private theorem prime_not_dvd_two {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬ (q : ℤ) ∣ 2 := by
  intro hd
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (by exact_mod_cast hd))

private theorem eq_of_sq_sub_dvd {q e : ℕ} {x y : ℤ}
    (hq : q.Prime) (hq2 : q ≠ 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hlt : x + y < (q : ℤ) ^ e) (hqx : ¬ (q : ℤ) ∣ x)
    (hd : (q : ℤ) ^ e ∣ x ^ 2 - y ^ 2) : x = y := by
  have hp := Nat.prime_iff_prime_int.mp hq
  rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring] at hd
  have hdiff : |x - y| < (q : ℤ) ^ e := abs_lt.mpr ⟨by omega, by omega⟩
  have hsum : |x + y| < (q : ℤ) ^ e := by rwa [abs_of_nonneg (add_nonneg hx hy)]
  by_cases hm : (q : ℤ) ∣ x - y
  · have hn : ¬ (q : ℤ) ∣ x + y := by
      intro hs
      have htwo : (q : ℤ) ∣ 2 * x := by
        rw [show 2 * x = (x - y) + (x + y) by ring]
        exact dvd_add hm hs
      exact hqx ((hp.dvd_or_dvd htwo).resolve_left (prime_not_dvd_two hq hq2))
    have hz := Int.eq_zero_of_abs_lt_dvd (hp.pow_dvd_of_dvd_mul_right e hn hd) hdiff
    omega
  · have hz := Int.eq_zero_of_abs_lt_dvd (hp.pow_dvd_of_dvd_mul_left e hm hd) hsum
    omega

private theorem matching_companions {q e : ℕ} {c offset x y : ℤ}
    (hq : q.Prime) (hq2 : q ≠ 2) (he : e ≠ 0) (hoffset : offset = 2 ∨ offset = -2)
    (hn : (q : ℤ) ^ e ∣ 3 * c + offset)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hlt : x + y < (q : ℤ) ^ e)
    (hxdiv : (q : ℤ) ^ e ∣ x ^ 2 + c ^ 2) (hydiv : (q : ℤ) ^ e ∣ y ^ 2 + c ^ 2) :
    x = y := by
  have hqpow : (q : ℤ) ∣ (q : ℤ) ^ e := dvd_pow_self _ he
  have hqc : ¬ (q : ℤ) ∣ c := by
    intro hc
    have h : (q : ℤ) ∣ (3 * c + offset) - 3 * c :=
      dvd_sub (hqpow.trans hn) (dvd_mul_of_dvd_right hc 3)
    rw [add_sub_cancel_left] at h
    rcases hoffset with ho | ho
    · exact prime_not_dvd_two hq hq2 (ho ▸ h)
    · exact prime_not_dvd_two hq hq2 (dvd_neg.mp (ho ▸ h))
  have hqx : ¬ (q : ℤ) ∣ x := by
    intro hxd
    have h : (q : ℤ) ∣ (x ^ 2 + c ^ 2) - x ^ 2 :=
      dvd_sub (hqpow.trans hxdiv) (dvd_trans hxd (dvd_pow_self _ (by decide)))
    rw [add_sub_cancel_left] at h
    exact hqc ((Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow h)
  apply eq_of_sq_sub_dvd hq hq2 hx hy hlt hqx
  rw [show x ^ 2 - y ^ 2 = (x ^ 2 + c ^ 2) - (y ^ 2 + c ^ 2) by ring]
  exact dvd_sub hxdiv hydiv

private theorem equal_of_match {a b c a' b' : ℕ} {s : ℤ}
    (h : IsNormalizedMarkovTriple a b c) (h' : IsNormalizedMarkovTriple a' b' c)
    (hs : s = 1 ∨ s = -1)
    (hm : (b : ℤ) + s * a = (b' : ℤ) + s * a') : a = a' ∧ b = b' := by
  have ha : (0 : ℤ) < a := by exact_mod_cast h.1
  have ha' : (0 : ℤ) < a' := by exact_mod_cast h'.1
  have hab : (a : ℤ) ≤ b := by exact_mod_cast h.2.1
  have hab' : (a' : ℤ) ≤ b' := by exact_mod_cast h'.2.1
  have hbc : (b : ℤ) ≤ c := by exact_mod_cast h.2.2.1
  have heq : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * a * b * c := by
    exact_mod_cast h.2.2.2
  have heq' : (a' : ℤ) ^ 2 + (b' : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * a' * b' * c := by
    exact_mod_cast h'.2.2.2
  have hprod : (a : ℤ) * b = (a' : ℤ) * b' := by
    apply mul_left_cancel₀ (show 3 * (c : ℤ) + 2 * s ≠ 0 by rcases hs with rfl | rfl <;> omega)
    have hsq := congrArg (fun z : ℤ => z ^ 2) hm
    rcases hs with rfl | rfl <;> nlinarith only [heq, heq', hsq]
  have hf : ((a : ℤ) - a') * ((a : ℤ) - s * b') = 0 := by
    have hm' := congrArg (fun z : ℤ => (a : ℤ) * z) hm
    rcases hs with rfl | rfl <;> nlinarith only [hprod, hm']
  rcases mul_eq_zero.mp hf with hf | hf
  · have haeq : a = a' := by omega
    subst a'
    exact ⟨rfl, by omega⟩
  · rcases hs with rfl | rfl
    · simp only [one_mul] at hf hm
      exact ⟨by omega, by omega⟩
    · simp only [neg_mul, one_mul, sub_neg_eq_add] at hf
      omega

private theorem matching_under_bound {a b c a' b' q e : ℕ} {s : ℤ}
    (h : IsNormalizedMarkovTriple a b c) (h' : IsNormalizedMarkovTriple a' b' c)
    (hs : s = 1 ∨ s = -1) (hq : q.Prime) (hq2 : q ≠ 2) (he : e ≠ 0)
    (hd : (q : ℤ) ^ e ∣ 3 * (c : ℤ) + 2 * s)
    (hlt : ((b : ℤ) + s * a) + ((b' : ℤ) + s * a') < (q : ℤ) ^ e) :
    a = a' ∧ b = b' := by
  have hab : (a : ℤ) ≤ b := by exact_mod_cast h.2.1
  have hab' : (a' : ℤ) ≤ b' := by exact_mod_cast h'.2.1
  have heq : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * a * b * c := by
    exact_mod_cast h.2.2.2
  have heq' : (a' : ℤ) ^ 2 + (b' : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * a' * b' * c := by
    exact_mod_cast h'.2.2.2
  have hx : ((b : ℤ) + s * a) ^ 2 + (c : ℤ) ^ 2 = (3 * (c : ℤ) + 2 * s) * (a * b) := by
    rcases hs with rfl | rfl <;> nlinarith only [heq]
  have hy : ((b' : ℤ) + s * a') ^ 2 + (c : ℤ) ^ 2 = (3 * (c : ℤ) + 2 * s) * (a' * b') := by
    rcases hs with rfl | rfl <;> nlinarith only [heq']
  apply equal_of_match h h' hs
  have ho : 2 * s = 2 ∨ 2 * s = -2 := by rcases hs with rfl | rfl <;> norm_num
  have hx0 : 0 ≤ (b : ℤ) + s * a := by
    rcases hs with rfl | rfl <;> simp only [one_mul, neg_mul] <;> omega
  have hy0 : 0 ≤ (b' : ℤ) + s * a' := by
    rcases hs with rfl | rfl <;> simp only [one_mul, neg_mul] <;> omega
  exact matching_companions hq hq2 he ho hd hx0 hy0 hlt
    (hx ▸ dvd_mul_of_dvd_left hd _) (hy ▸ dvd_mul_of_dvd_left hd _)

private theorem contradiction_of_plus_factor {b c a' b' q e d : ℕ}
    (h : IsNormalizedMarkovTriple 1 b c) (h' : IsNormalizedMarkovTriple a' b' c)
    (ha' : 2 ≤ a') (hc : 610 ≤ c)
    (hq : q.Prime) (hq2 : q ≠ 2) (he : e ≠ 0)
    (hd : 3 * (c : ℤ) + 2 = (d : ℤ) * (q : ℤ) ^ e)
    (hcof : (75 * (a' : ℤ) + 86) * (d : ℤ) ≤ 39 * (15 * (a' : ℤ) - 1)) : False := by
  let x : ℤ := ((b : ℤ) + 1) + ((b' : ℤ) + a')
  let k : ℤ := 15 * (a' : ℤ) - 1
  have ha'Z : (2 : ℤ) ≤ a' := by exact_mod_cast ha'
  have hkpos : 0 < k := by dsimp [k]; omega
  have hfib : 13 * ((b : ℤ) + 1) < 5 * (c : ℤ) := fib_plus_one_bound h hc
  have hrat : 5 * (a' : ℤ) ≤ 2 * (b' : ℤ) := companion_ratio_bound h' ha'
  have hsharp : k * (b' : ℤ) ≤ 5 * (c : ℤ) := sharp_companion_bound h' ha'
  have hcomp : k * ((b' : ℤ) + a') ≤ 7 * (c : ℤ) := by
    have h5 : 5 * (k * ((b' : ℤ) + a')) ≤ 7 * (k * (b' : ℤ)) := by
      have : 5 * ((b' : ℤ) + a') ≤ 7 * (b' : ℤ) := by linarith only [hrat]
      nlinarith only [this, hkpos]
    linarith only [h5, hsharp]
  have hsum : 13 * k * x < (75 * (a' : ℤ) + 86) * (c : ℤ) := by
    have h1 : k * (13 * ((b : ℤ) + 1)) < k * (5 * (c : ℤ)) :=
      mul_lt_mul_of_pos_left hfib hkpos
    dsimp [x, k] at h1 hcomp ⊢
    linarith only [h1, hcomp]
  have hdpos : (0 : ℤ) < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · simp at hd
      omega
    · exact_mod_cast hd0
  have hlt : x < (q : ℤ) ^ e := by
    by_contra! hbad
    have hdx : (d : ℤ) * (q : ℤ) ^ e ≤ (d : ℤ) * x :=
      mul_le_mul_of_nonneg_left hbad hdpos.le
    have h1 : 13 * k * ((d : ℤ) * x) < ((75 * (a' : ℤ) + 86) * (d : ℤ)) * (c : ℤ) := by
      have := mul_lt_mul_of_pos_left hsum hdpos
      linarith only [this]
    have h2 : ((75 * (a' : ℤ) + 86) * (d : ℤ)) * (c : ℤ) ≤ 39 * k * (c : ℤ) := by
      have := mul_le_mul_of_nonneg_right hcof (show (0 : ℤ) ≤ c by omega)
      dsimp [k]
      linarith only [this]
    have h3 : 13 * k * (3 * (c : ℤ) + 2) ≤ 13 * k * ((d : ℤ) * x) := by
      rw [hd]
      exact mul_le_mul_of_nonneg_left hdx (by linarith only [hkpos])
    linarith only [h1, h2, h3, hkpos]
  have hdvd : (q : ℤ) ^ e ∣ 3 * (c : ℤ) + 2 * (1 : ℤ) := by
    rw [mul_one, hd, mul_comm]
    exact dvd_mul_right _ _
  have heq := matching_under_bound h h' (Or.inl rfl) hq hq2 he hdvd (by
    simpa only [one_mul, Nat.cast_one] using hlt)
  omega

private theorem contradiction_of_minus_factor {b c a' b' q e d : ℕ}
    (h : IsNormalizedMarkovTriple 1 b c) (h' : IsNormalizedMarkovTriple a' b' c)
    (ha' : 2 ≤ a') (hc : 610 ≤ c)
    (hq : q.Prime) (hq2 : q ≠ 2) (he : e ≠ 0)
    (hd : 3 * (c : ℤ) - 2 = (d : ℤ) * (q : ℤ) ^ e)
    (hcof : 5 * (5 * (a' : ℤ) + 4) * (d : ℤ) ≤ 13 * (15 * (a' : ℤ) - 1)) : False := by
  let x : ℤ := ((b : ℤ) - 1) + ((b' : ℤ) - a')
  let k : ℤ := 15 * (a' : ℤ) - 1
  have ha'Z : (2 : ℤ) ≤ a' := by exact_mod_cast ha'
  have hkpos : 0 < k := by dsimp [k]; omega
  have hfib : 13 * (b : ℤ) < 5 * (c : ℤ) := by
    have := fib_plus_one_bound h hc
    linarith only [this]
  have hsharp : k * (b' : ℤ) ≤ 5 * (c : ℤ) := sharp_companion_bound h' ha'
  have hcomp : k * ((b' : ℤ) - a') ≤ 5 * (c : ℤ) - 2 * k := by
    have : 2 * k ≤ k * (a' : ℤ) := by nlinarith only [ha'Z, hkpos]
    linarith only [hsharp, this]
  have hsum : 13 * k * x < (75 * (a' : ℤ) + 60) * (c : ℤ) - 39 * k := by
    have h1 : k * (13 * (b : ℤ) - 13) < k * (5 * (c : ℤ) - 13) :=
      mul_lt_mul_of_pos_left (by linarith only [hfib]) hkpos
    dsimp [x, k] at h1 hcomp ⊢
    linarith only [h1, hcomp]
  have hdpos : (0 : ℤ) < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · simp at hd
      omega
    · exact_mod_cast hd0
  have hdge1 : (1 : ℤ) ≤ d := by omega
  have hlt : x < (q : ℤ) ^ e := by
    by_contra! hbad
    have hdx : (d : ℤ) * (q : ℤ) ^ e ≤ (d : ℤ) * x :=
      mul_le_mul_of_nonneg_left hbad hdpos.le
    have h1 : 13 * k * ((d : ℤ) * x) <
        ((75 * (a' : ℤ) + 60) * (d : ℤ)) * (c : ℤ) - 39 * (d : ℤ) * k := by
      have := mul_lt_mul_of_pos_left hsum hdpos
      linarith only [this]
    have h2 : ((75 * (a' : ℤ) + 60) * (d : ℤ)) * (c : ℤ) ≤ 39 * k * (c : ℤ) := by
      have hcof3 : (75 * (a' : ℤ) + 60) * (d : ℤ) ≤ 39 * k := by
        dsimp [k]
        linarith only [hcof]
      have := mul_le_mul_of_nonneg_right hcof3 (show (0 : ℤ) ≤ c by omega)
      linarith only [this]
    have h3 : 39 * k ≤ 39 * (d : ℤ) * k := by nlinarith only [hdge1, hkpos]
    have h4 : 13 * k * (3 * (c : ℤ) - 2) ≤ 13 * k * ((d : ℤ) * x) := by
      rw [hd]
      exact mul_le_mul_of_nonneg_left hdx (by linarith only [hkpos])
    linarith only [h1, h2, h3, h4, hkpos]
  have hdvd : (q : ℤ) ^ e ∣ 3 * (c : ℤ) + 2 * (-1 : ℤ) := by
    rw [show 3 * (c : ℤ) + 2 * (-1 : ℤ) = 3 * (c : ℤ) - 2 by ring, hd, mul_comm]
    exact dvd_mul_right _ _
  have heq := matching_under_bound h h' (Or.inr rfl) hq hq2 he hdvd (by
    simpa only [neg_mul, one_mul, Nat.cast_one, ← sub_eq_add_neg] using hlt)
  omega

end OMA.P_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R2_H1_R1_H1

theorem OMA.solution :
    OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R2_H1_R1.H1 := by
  intro b c a' b' h h' ha' hc hcase
  rcases hcase with ⟨q, e, d, hq, hq2, he, hd, hcof⟩ | ⟨q, e, d, hq, hq2, he, hd, hcof⟩
  · exact OMA.P_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R2_H1_R1_H1.contradiction_of_plus_factor
      h h' ha' hc hq hq2 he hd hcof
  · exact OMA.P_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R2_H1_R1_H1.contradiction_of_minus_factor
      h h' ha' hc hq hq2 he hd hcof
