import OMAReductions.R_oeis_a076043_R1

/-!
Proof of `oeis-a076043.R1.H1`: existence of the greedy squarefree-sum sequence `a : ℕ → ℕ`
(`IsGreedy a`). At every step from a squarefree term `a > 1` and finite forbidden set `used`,
we show there exists a squarefree `m > 1`, `m ∉ used`, with `a + m` a perfect square, by
sieving `k = 30 * t + k0` over `t ∈ [T + 1, 2 * T]`:
1. `k0 < 30` avoids divisibility of `k^2 - a` by `2, 3, 5`.
2. Small primes `7 ≤ p ≤ T / 4` each eliminate at most `2 * (T / p^2 + 1)` values of `t`,
   summing to at most `(9 / 20) * T` via telescoping `2 / (2j + 1)^2 ≤ 1/(2j - 1) - 1/(2j + 1)`.
3. Large primes `p > T / 4` give `k^2 - m * p^2 = a` with `1 ≤ m ≤ 60000`, and for each fixed `m`
   any two solutions satisfy `6 * a * (p2 - p1) > T`, yielding at most `366 * a + 1` solutions.
-/

open OMA.S_oeis_a076043

private lemma exists_k0_mod30 (a : ℕ) :
    ∃ k0 < 30, (k0 ^ 2) % 2 ≠ a % 2 ∧ (k0 ^ 2) % 3 ≠ a % 3 ∧ (k0 ^ 2) % 5 ≠ a % 5 := by
  have hfin : ∀ r < 30, ∃ k0 < 30,
      (k0 ^ 2) % 2 ≠ r % 2 ∧ (k0 ^ 2) % 3 ≠ r % 3 ∧ (k0 ^ 2) % 5 ≠ r % 5 := by
    decide
  obtain ⟨k0, hk0, h2, h3, h5⟩ := hfin (a % 30) (Nat.mod_lt a (by decide))
  refine ⟨k0, hk0, ?_, ?_, ?_⟩
  · simpa [Nat.mod_mod_of_dvd a (by decide : 2 ∣ 30)] using h2
  · simpa [Nat.mod_mod_of_dvd a (by decide : 3 ∣ 30)] using h3
  · simpa [Nat.mod_mod_of_dvd a (by decide : 5 ∣ 30)] using h5

private lemma not_dvd_sub_of_mod_ne {a k0 t p : ℕ} (hp : p ∣ 30)
    (hne : (k0 ^ 2) % p ≠ a % p) (hle : a ≤ (30 * t + k0) ^ 2) :
    ¬ p ∣ (30 * t + k0) ^ 2 - a := by
  intro hdvd
  have hadd : ((30 * t + k0) ^ 2 - a) + a = (30 * t + k0) ^ 2 := Nat.sub_add_cancel hle
  have hmod1 : ((30 * t + k0) ^ 2) % p = a % p := by
    rw [← hadd, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod]
  have hmod2 : (30 * t + k0) % p = k0 % p := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp t), zero_add, Nat.mod_mod]
  have hmod3 : ((30 * t + k0) ^ 2) % p = (k0 ^ 2) % p := by
    rw [sq, sq, Nat.mul_mod, hmod2, ← Nat.mul_mod]
  exact hne (hmod3.symm.trans hmod1)

private lemma exists_prime_sq_dvd {m : ℕ} (hm : 0 < m) (hns : ¬ Squarefree m) :
    ∃ p : ℕ, p.Prime ∧ p * p ∣ m := by
  simp only [Squarefree, not_forall, _root_.not_imp] at hns
  obtain ⟨x, hxdvd, hxu⟩ := hns
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hxdvd
    have := Nat.eq_zero_of_zero_dvd hxdvd; omega
  have hx1 : x ≠ 1 := by
    intro h1; exact hxu (by rw [h1]; exact isUnit_one)
  refine ⟨x.minFac, Nat.minFac_prime hx1, ?_⟩
  exact dvd_trans (mul_dvd_mul (Nat.minFac_dvd x) (Nat.minFac_dvd x)) hxdvd

private lemma card_le_two_of_triple {S : Finset ℕ}
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x = y ∨ x = z ∨ y = z) : S.card ≤ 2 := by
  by_cases h0 : S.Nonempty
  · obtain ⟨x, hx⟩ := h0
    by_cases h1 : (S.erase x).Nonempty
    · obtain ⟨y, hy⟩ := h1
      have hyS : y ∈ S := Finset.mem_of_mem_erase hy
      have hsub : S ⊆ {x, y} := by
        intro z hz
        rcases h x hx y hyS z hz with hxy | hxz | hyz
        · exact absurd hxy.symm (Finset.ne_of_mem_erase hy)
        · simp [hxz]
        · simp [hyz]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    · rw [Finset.not_nonempty_iff_eq_empty] at h1
      have hsub : S ⊆ {x} := by
        intro z hz
        by_contra hzx
        simp only [Finset.mem_singleton] at hzx
        have : z ∈ S.erase x := Finset.mem_erase.mpr ⟨hzx, hz⟩
        rw [h1] at this; exact Finset.notMem_empty z this
      exact (Finset.card_le_card hsub).trans (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty] at h0
    simp [h0]

private lemma card_Icc_mod_eq_le (T q r : ℕ) (hq : 0 < q) :
    ((Finset.Icc (T + 1) (2 * T)).filter (fun t => t % q = r)).card ≤ T / q + 1 := by
  let S := (Finset.Icc (T + 1) (2 * T)).filter (fun t => t % q = r)
  have hle : S.card ≤ (Finset.range (T / q + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun t => (t - (T + 1)) / q) ?_ ?_
    · intro t ht
      simp only [S, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Icc] at ht
      simp only [Finset.mem_coe, Finset.mem_range]
      have h1 : t - (T + 1) ≤ T := by omega
      have h2 : (t - (T + 1)) / q ≤ T / q := Nat.div_le_div_right h1
      omega
    · intro t1 ht1 t2 ht2 heq
      simp only [S, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Icc] at ht1 ht2
      simp only at heq
      have hmod : (t1 - (T + 1)) % q = (t2 - (T + 1)) % q := by
        have h1 : (t1 - (T + 1)) + (T + 1) = t1 := by omega
        have h2 : (t2 - (T + 1)) + (T + 1) = t2 := by omega
        have hc : (t1 - (T + 1)) + (T + 1) ≡ (t2 - (T + 1)) + (T + 1) [MOD q] := by
          change ((t1 - (T + 1)) + (T + 1)) % q = ((t2 - (T + 1)) + (T + 1)) % q
          rw [h1, h2, ht1.2, ht2.2]
        exact Nat.ModEq.add_right_cancel' (T + 1) hc
      have heq_sub : t1 - (T + 1) = t2 - (T + 1) := by
        rw [← Nat.div_add_mod (t1 - (T + 1)) q, ← Nat.div_add_mod (t2 - (T + 1)) q, heq, hmod]
      omega
  simpa only [Finset.card_range] using hle

private lemma int_dvd_sq_or {p x y : ℤ} (hp : Prime p) (hdvd : p * p ∣ x * y)
    (hnot : ¬ (p ∣ x ∧ p ∣ y)) : p * p ∣ x ∨ p * p ∣ y := by
  have hp1 : p ∣ x * y := dvd_trans (dvd_mul_right p p) hdvd
  rcases hp.dvd_or_dvd hp1 with ⟨c, hc⟩ | ⟨c, hc⟩
  · left
    have hny : ¬ p ∣ y := fun hy => hnot ⟨⟨c, hc⟩, hy⟩
    rw [hc, mul_assoc] at hdvd
    have hd2 : p ∣ c * y := (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd
    rcases hp.dvd_or_dvd hd2 with ⟨d, hd⟩ | hy
    · exact ⟨d, by rw [hc, hd, mul_assoc]⟩
    · exact absurd hy hny
  · right
    have hnx : ¬ p ∣ x := fun hx => hnot ⟨hx, ⟨c, hc⟩⟩
    rw [hc, mul_left_comm] at hdvd
    have hd2 : p ∣ x * c := (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd
    rcases hp.dvd_or_dvd hd2 with hx | ⟨d, hd⟩
    · exact absurd hx hnx
    · exact ⟨d, by rw [hc, hd, mul_assoc]⟩

private lemma card_bad_prime {a k0 T p : ℕ} (ha : Squarefree a) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hle : a ≤ (30 * (T + 1) + k0) ^ 2) :
    ((Finset.Icc (T + 1) (2 * T)).filter (fun t => p * p ∣ (30 * t + k0) ^ 2 - a)).card ≤
      2 * (T / (p * p) + 1) := by
  set I := Finset.Icc (T + 1) (2 * T)
  set B := I.filter (fun t => p * p ∣ (30 * t + k0) ^ 2 - a)
  set q := p * p
  have hqpos : 0 < q := Nat.mul_pos hp.pos hp.pos
  by_cases hpa : p ∣ a
  · have hBempty : B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      simp only [B, I, Finset.mem_filter, Finset.mem_Icc] at ht
      have hkt : a ≤ (30 * t + k0) ^ 2 :=
        le_trans hle (Nat.pow_le_pow_left (by omega) 2)
      have hpk2 : p ∣ (30 * t + k0) ^ 2 := by
        have h1 : p ∣ (30 * t + k0) ^ 2 - a := dvd_trans (dvd_mul_right p p) ht.2
        have := dvd_add h1 hpa
        rwa [Nat.sub_add_cancel hkt] at this
      have hpk : p ∣ 30 * t + k0 := hp.dvd_of_dvd_pow hpk2
      have hppk2 : p * p ∣ (30 * t + k0) ^ 2 := by
        rw [sq]; exact mul_dvd_mul hpk hpk
      have hppa : p * p ∣ a := by
        have h1 : p * p ∣ (30 * t + k0) ^ 2 - ((30 * t + k0) ^ 2 - a) :=
          Nat.dvd_sub hppk2 ht.2
        rwa [Nat.sub_sub_self hkt] at h1
      exact hp.ne_one (Nat.isUnit_iff.mp (ha p hppa))
    simp [hBempty]
  · have hcop30 : Nat.Coprime q 30 := by
      have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
      have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
      have h5 : ¬ p ∣ 5 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
      have hc2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr h2
      have hc3 : Nat.Coprime p 3 := hp.coprime_iff_not_dvd.mpr h3
      have hc5 : Nat.Coprime p 5 := hp.coprime_iff_not_dvd.mpr h5
      have hc30 : Nat.Coprime p 30 := by
        have : (30 : ℕ) = 2 * 3 * 5 := by decide
        rw [this]
        exact (hc2.mul_right hc3).mul_right hc5
      exact hc30.mul_left hc30
    have hres_eq : ∀ {t1 t2 : ℕ}, (q : ℤ) ∣ 30 * ((t1 : ℤ) - (t2 : ℤ)) → t1 % q = t2 % q := by
      intro t1 t2 hdvd
      have hcopZ : IsCoprime (q : ℤ) 30 := Nat.isCoprime_iff_coprime.mpr hcop30
      have hd : (q : ℤ) ∣ (t1 : ℤ) - (t2 : ℤ) := hcopZ.dvd_of_dvd_mul_left hdvd
      have hmod : (t1 : ℤ) % (q : ℤ) = (t2 : ℤ) % (q : ℤ) := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
      exact_mod_cast hmod
    have hpair : ∀ t1 ∈ B, ∀ t2 ∈ B,
        (q : ℤ) ∣ ((30 * t1 + k0 : ℕ) : ℤ) - ((30 * t2 + k0 : ℕ) : ℤ) ∨
        (q : ℤ) ∣ ((30 * t1 + k0 : ℕ) : ℤ) + ((30 * t2 + k0 : ℕ) : ℤ) := by
      intro t1 ht1 t2 ht2
      simp only [B, I, Finset.mem_filter, Finset.mem_Icc] at ht1 ht2
      set k1 := 30 * t1 + k0
      set k2 := 30 * t2 + k0
      have h1 : a ≤ k1 ^ 2 := le_trans hle (Nat.pow_le_pow_left (by omega) 2)
      have h2 : a ≤ k2 ^ 2 := le_trans hle (Nat.pow_le_pow_left (by omega) 2)
      have hz1 : (q : ℤ) ∣ (k1 : ℤ) ^ 2 - (a : ℤ) := by
        have : ((k1 ^ 2 - a : ℕ) : ℤ) = (k1 : ℤ) ^ 2 - (a : ℤ) := by rw [Nat.cast_sub h1, Nat.cast_pow]
        rw [← this]; exact_mod_cast ht1.2
      have hz2 : (q : ℤ) ∣ (k2 : ℤ) ^ 2 - (a : ℤ) := by
        have : ((k2 ^ 2 - a : ℕ) : ℤ) = (k2 : ℤ) ^ 2 - (a : ℤ) := by rw [Nat.cast_sub h2, Nat.cast_pow]
        rw [← this]; exact_mod_cast ht2.2
      have hdiff : (p : ℤ) * (p : ℤ) ∣ ((k1 : ℤ) - (k2 : ℤ)) * ((k1 : ℤ) + (k2 : ℤ)) := by
        have hsub := dvd_sub hz1 hz2
        have hrew : ((k1 : ℤ) ^ 2 - (a : ℤ)) - ((k2 : ℤ) ^ 2 - (a : ℤ)) =
            ((k1 : ℤ) - (k2 : ℤ)) * ((k1 : ℤ) + (k2 : ℤ)) := by ring
        rw [hrew] at hsub
        simpa [q, Nat.cast_mul] using hsub
      have hnot : ¬ ((p : ℤ) ∣ (k1 : ℤ) - (k2 : ℤ) ∧ (p : ℤ) ∣ (k1 : ℤ) + (k2 : ℤ)) := by
        rintro ⟨hd1, hd2⟩
        have h2k : (p : ℤ) ∣ 2 * (k1 : ℤ) := by
          have := dvd_add hd1 hd2
          rwa [show ((k1 : ℤ) - (k2 : ℤ)) + ((k1 : ℤ) + (k2 : ℤ)) = 2 * (k1 : ℤ) by ring] at this
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have hpk1 : (p : ℤ) ∣ (k1 : ℤ) := by
          rcases hpZ.dvd_or_dvd h2k with h2p | hk1p
          · have : p ∣ 2 := by exact_mod_cast h2p
            have := Nat.le_of_dvd (by decide) this; omega
          · exact hk1p
        have hpk1N : p ∣ k1 := by exact_mod_cast hpk1
        have hpka : p ∣ k1 ^ 2 - a := dvd_trans (dvd_mul_right p p) ht1.2
        have hpa' : p ∣ a := by
          have : p ∣ k1 ^ 2 - (k1 ^ 2 - a) := Nat.dvd_sub (dvd_pow hpk1N (by decide)) hpka
          rwa [Nat.sub_sub_self h1] at this
        exact hpa hpa'
      have hor := int_dvd_sq_or (Nat.prime_iff_prime_int.mp hp) hdiff hnot
      simpa [q, Nat.cast_mul] using hor
    have himg : (B.image (· % q)).card ≤ 2 := by
      apply card_le_two_of_triple
      intro r1 hr1 r2 hr2 r3 hr3
      obtain ⟨t1, ht1, rfl⟩ := Finset.mem_image.mp hr1
      obtain ⟨t2, ht2, rfl⟩ := Finset.mem_image.mp hr2
      obtain ⟨t3, ht3, rfl⟩ := Finset.mem_image.mp hr3
      rcases hpair t1 ht1 t2 ht2 with hd12 | hs12
      · left
        apply hres_eq
        have hrew : ((30 * t1 + k0 : ℕ) : ℤ) - ((30 * t2 + k0 : ℕ) : ℤ) =
            30 * ((t1 : ℤ) - (t2 : ℤ)) := by push_cast; ring
        rwa [← hrew]
      · rcases hpair t1 ht1 t3 ht3 with hd13 | hs13
        · right; left
          apply hres_eq
          have hrew : ((30 * t1 + k0 : ℕ) : ℤ) - ((30 * t3 + k0 : ℕ) : ℤ) =
              30 * ((t1 : ℤ) - (t3 : ℤ)) := by push_cast; ring
          rwa [← hrew]
        · right; right
          apply hres_eq
          have hd23 := dvd_sub hs12 hs13
          have hrew : (((30 * t1 + k0 : ℕ) : ℤ) + ((30 * t2 + k0 : ℕ) : ℤ)) -
              (((30 * t1 + k0 : ℕ) : ℤ) + ((30 * t3 + k0 : ℕ) : ℤ)) =
              30 * ((t2 : ℤ) - (t3 : ℤ)) := by push_cast; ring
          rwa [← hrew]
    have hsub : B ⊆ (B.image (· % q)).biUnion (fun r => I.filter (fun t => t % q = r)) := by
      intro t ht
      refine Finset.mem_biUnion.mpr ⟨t % q, Finset.mem_image_of_mem _ ht, ?_⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, rfl⟩
    calc B.card
        ≤ ((B.image (· % q)).biUnion (fun r => I.filter (fun t => t % q = r))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ r ∈ B.image (· % q), (I.filter (fun t => t % q = r)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ B.image (· % q), (T / q + 1) :=
          Finset.sum_le_sum (fun r _ => card_Icc_mod_eq_le T q r hqpos)
      _ = (B.image (· % q)).card * (T / q + 1) := by simp
      _ ≤ 2 * (T / q + 1) := Nat.mul_le_mul_right _ himg

private lemma telescope_odd_sum (M : ℕ) :
    ∑ j ∈ Finset.Icc 3 M, ((1 : ℚ) / (2 * (j : ℚ) - 1) - 1 / (2 * (j : ℚ) + 1)) ≤ 1 / 5 := by
  induction M with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < 2
    · have hemp : Finset.Icc 3 (m + 1) = ∅ := by
        rw [Finset.Icc_eq_empty]; omega
      simp [hemp]
    · by_cases hm2 : m = 2
      · subst hm2
        norm_num
      · have hm3 : 3 ≤ m + 1 := by omega
        have hstep : ∀ n : ℕ, 3 ≤ n →
            ∑ j ∈ Finset.Icc 3 n, ((1 : ℚ) / (2 * (j : ℚ) - 1) - 1 / (2 * (j : ℚ) + 1)) =
            1 / 5 - 1 / (2 * (n : ℚ) + 1) := by
          intro n hn
          induction n with
          | zero => omega
          | succ k ihk =>
            by_cases hk : k = 2
            · subst hk; norm_num
            · have hk3 : 3 ≤ k := by omega
              rw [show Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
              rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ihk hk3]
              push_cast
              ring
        rw [hstep (m + 1) hm3]
        have hpos : (0 : ℚ) ≤ 1 / (2 * ((m + 1 : ℕ) : ℚ) + 1) := by positivity
        linarith

private lemma sum_small_primes_le (T : ℕ) :
    ((∑ j ∈ Finset.Icc 3 (T / 8), 2 * (T / ((2 * j + 1) * (2 * j + 1)) + 1) : ℕ) : ℚ) ≤
      (9 : ℚ) / 20 * (T : ℚ) := by
  push_cast
  have hterm : ∀ j ∈ Finset.Icc 3 (T / 8),
      (2 : ℚ) * (((T / ((2 * j + 1) * (2 * j + 1)) : ℕ) : ℚ) + 1) ≤
      (T : ℚ) * (1 / (2 * (j : ℚ) - 1) - 1 / (2 * (j : ℚ) + 1)) + 2 := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hdiv : ((T / ((2 * j + 1) * (2 * j + 1)) : ℕ) : ℚ) ≤
        (T : ℚ) / ((2 * (j : ℚ) + 1) * (2 * (j : ℚ) + 1)) := by
      have h1 : (T / ((2 * j + 1) * (2 * j + 1))) * ((2 * j + 1) * (2 * j + 1)) ≤ T :=
        Nat.div_mul_le_self T _
      have h1Q : ((T / ((2 * j + 1) * (2 * j + 1)) : ℕ) : ℚ) *
          ((2 * (j : ℚ) + 1) * (2 * (j : ℚ) + 1)) ≤ (T : ℚ) := by
        exact_mod_cast h1
      have hpos : (0 : ℚ) < (2 * (j : ℚ) + 1) * (2 * (j : ℚ) + 1) := by positivity
      exact (le_div_iff₀ hpos).mpr h1Q
    have hden1 : (0 : ℚ) < 2 * (j : ℚ) - 1 := by
      have : (3 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj.1
      linarith
    have hden2 : (0 : ℚ) < 2 * (j : ℚ) + 1 := by positivity
    have hle_den : (2 * (j : ℚ) - 1) * (2 * (j : ℚ) + 1) ≤
        (2 * (j : ℚ) + 1) * (2 * (j : ℚ) + 1) := by nlinarith
    have hfrac : (2 : ℚ) / ((2 * (j : ℚ) + 1) * (2 * (j : ℚ) + 1)) ≤
        1 / (2 * (j : ℚ) - 1) - 1 / (2 * (j : ℚ) + 1) := by
      have heq : 1 / (2 * (j : ℚ) - 1) - 1 / (2 * (j : ℚ) + 1) =
          2 / ((2 * (j : ℚ) - 1) * (2 * (j : ℚ) + 1)) := by
        field_simp; ring
      rw [heq]
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hden1 hden2) hle_den
    have hT0 : (0 : ℚ) ≤ (T : ℚ) := Nat.cast_nonneg T
    calc (2 : ℚ) * (((T / ((2 * j + 1) * (2 * j + 1)) : ℕ) : ℚ) + 1)
        ≤ 2 * ((T : ℚ) / ((2 * (j : ℚ) + 1) * (2 * (j : ℚ) + 1)) + 1) := by linarith
      _ = (T : ℚ) * (2 / ((2 * (j : ℚ) + 1) * (2 * (j : ℚ) + 1))) + 2 := by ring
      _ ≤ (T : ℚ) * (1 / (2 * (j : ℚ) - 1) - 1 / (2 * (j : ℚ) + 1)) + 2 := by nlinarith
  calc ∑ j ∈ Finset.Icc 3 (T / 8), (2 : ℚ) * (((T / ((2 * j + 1) * (2 * j + 1)) : ℕ) : ℚ) + 1)
      ≤ ∑ j ∈ Finset.Icc 3 (T / 8),
          ((T : ℚ) * (1 / (2 * (j : ℚ) - 1) - 1 / (2 * (j : ℚ) + 1)) + 2) :=
        Finset.sum_le_sum hterm
    _ = (T : ℚ) * (∑ j ∈ Finset.Icc 3 (T / 8), (1 / (2 * (j : ℚ) - 1) - 1 / (2 * (j : ℚ) + 1))) +
        ((Finset.Icc 3 (T / 8)).card : ℚ) * 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (T : ℚ) * (1 / 5) + ((T / 8 : ℕ) : ℚ) * 2 := by
        have htel := telescope_odd_sum (T / 8)
        have hT0 : (0 : ℚ) ≤ (T : ℚ) := Nat.cast_nonneg T
        have hcard : (Finset.Icc 3 (T / 8)).card ≤ T / 8 := by
          rw [Nat.card_Icc]; omega
        have hcardQ : ((Finset.Icc 3 (T / 8)).card : ℚ) ≤ ((T / 8 : ℕ) : ℚ) := by
          exact_mod_cast hcard
        nlinarith
    _ ≤ (T : ℚ) * (1 / 5) + ((T : ℚ) / 8) * 2 := by
        have h8 : ((T / 8 : ℕ) : ℚ) * 8 ≤ (T : ℚ) := by exact_mod_cast Nat.div_mul_le_self T 8
        linarith
    _ = (9 : ℚ) / 20 * (T : ℚ) := by ring

private lemma pell_gap {a m k1 p1 k2 p2 T : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m)
    (hp1 : T < 4 * p1) (hp2 : T < 4 * p2) (h12 : p1 < p2)
    (heq1 : k1 ^ 2 = m * p1 ^ 2 + a) (heq2 : k2 ^ 2 = m * p2 ^ 2 + a) :
    T < 6 * a * (p2 - p1) := by
  have hk1 : p1 ≤ k1 := by nlinarith
  have hk2 : p2 ≤ k2 := by nlinarith
  have hid : (k1 * p2) ^ 2 = (k2 * p1) ^ 2 + a * (p2 ^ 2 - p1 ^ 2) := by
    have hsub : p1 ^ 2 ≤ p2 ^ 2 := Nat.pow_le_pow_left (le_of_lt h12) 2
    have hmul : (k1 * p2) ^ 2 = m * (p1 * p2) ^ 2 + a * p2 ^ 2 := by
      calc (k1 * p2) ^ 2 = k1 ^ 2 * p2 ^ 2 := by ring
        _ = (m * p1 ^ 2 + a) * p2 ^ 2 := by rw [heq1]
        _ = m * (p1 * p2) ^ 2 + a * p2 ^ 2 := by ring
    have hmul2 : (k2 * p1) ^ 2 = m * (p1 * p2) ^ 2 + a * p1 ^ 2 := by
      calc (k2 * p1) ^ 2 = k2 ^ 2 * p1 ^ 2 := by ring
        _ = (m * p2 ^ 2 + a) * p1 ^ 2 := by rw [heq2]
        _ = m * (p1 * p2) ^ 2 + a * p1 ^ 2 := by ring
    have hdist : a * (p2 ^ 2 - p1 ^ 2) + a * p1 ^ 2 = a * p2 ^ 2 := by
      rw [← mul_add, Nat.sub_add_cancel hsub]
    omega
  have hgt : k2 * p1 < k1 * p2 := by
    have hpos : 0 < a * (p2 ^ 2 - p1 ^ 2) := by
      have : p1 ^ 2 < p2 ^ 2 := Nat.pow_lt_pow_left h12 (by decide)
      exact Nat.mul_pos (by omega) (by omega)
    by_contra hcon
    push_neg at hcon
    have := Nat.pow_le_pow_left hcon 2
    omega
  have hfac : (k1 * p2 - k2 * p1) * (k1 * p2 + k2 * p1) = a * (p2 - p1) * (p2 + p1) := by
    have h1 : (k1 * p2 - k2 * p1) * (k1 * p2 + k2 * p1) = (k1 * p2) ^ 2 - (k2 * p1) ^ 2 := by
      zify [le_of_lt hgt, Nat.pow_le_pow_left (le_of_lt hgt) 2]; ring
    have h2 : (p2 - p1) * (p2 + p1) = p2 ^ 2 - p1 ^ 2 := by
      zify [le_of_lt h12, Nat.pow_le_pow_left (le_of_lt h12) 2]; ring
    rw [h1, hid, Nat.add_sub_cancel_left, ← h2, mul_assoc]
  have hge1 : 1 ≤ k1 * p2 - k2 * p1 := by omega
  have hbound : 2 * p1 * p2 ≤ a * (p2 - p1) * (p2 + p1) := by
    have hsum : 2 * p1 * p2 ≤ k1 * p2 + k2 * p1 := by nlinarith
    have hmul1 : k1 * p2 + k2 * p1 ≤ (k1 * p2 - k2 * p1) * (k1 * p2 + k2 * p1) :=
      Nat.le_mul_of_pos_left _ hge1
    omega
  by_cases hbig : 2 * p1 < p2
  · have : p1 < p2 - p1 := by omega
    have : 4 * p1 ≤ 6 * a * (p2 - p1) := by nlinarith
    omega
  · have hsum3 : p2 + p1 ≤ 3 * p1 := by omega
    have h3 : 2 * p1 * p2 ≤ a * (p2 - p1) * (3 * p1) :=
      le_trans hbound (Nat.mul_le_mul_left _ hsum3)
    have hp1pos : 0 < p1 := by omega
    have h4 : 2 * p2 ≤ 3 * a * (p2 - p1) := by
      have : p1 * (2 * p2) ≤ p1 * (3 * a * (p2 - p1)) := by nlinarith
      exact Nat.le_of_mul_le_mul_left this hp1pos
    have h6 : 6 * a * (p2 - p1) = 2 * (3 * a * (p2 - p1)) := by ring
    omega

private lemma exists_eligible_next (a : ℕ) (used : Finset ℕ) (ha1 : 1 < a) (hasf : Squarefree a) :
    ∃ m : ℕ, eligible used a m := by
  classical
  obtain ⟨k0, hk0, h2, h3, h5⟩ := exists_k0_mod30 a
  obtain ⟨Mmax, hMmax⟩ : ∃ M : ℕ, M = 60000 := ⟨_, rfl⟩
  obtain ⟨T, hT_def⟩ : ∃ T : ℕ, T = 20 * (Mmax * (366 * a + 1)) + a + used.sup id + 1000 :=
    ⟨_, rfl⟩
  have hT_S2 : 20 * (Mmax * (366 * a + 1)) ≤ T := by
    rw [hT_def]; omega
  have hT_low : a + used.sup id + 1000 ≤ T := by rw [hT_def]; omega
  clear hT_def
  have hTpos : 0 < T := by omega
  set I := Finset.Icc (T + 1) (2 * T)
  have hIcard : I.card = T := by
    rw [Nat.card_Icc]; omega
  have hkle : ∀ t ∈ I, a ≤ (30 * t + k0) ^ 2 := by
    intro t ht
    simp only [I, Finset.mem_Icc] at ht
    exact le_trans (by omega : a ≤ 30 * t + k0) (Nat.le_self_pow (by decide) _)
  have hkle_T : a ≤ (30 * (T + 1) + k0) ^ 2 :=
    le_trans (by omega : a ≤ 30 * (T + 1) + k0) (Nat.le_self_pow (by decide) _)
  set S1 := ((Finset.Icc 3 (T / 8)).filter (fun j => (2 * j + 1).Prime)).biUnion
    (fun j => I.filter (fun t => (2 * j + 1) * (2 * j + 1) ∣ (30 * t + k0) ^ 2 - a))
  set S2 := I.filter (fun t => ∃ p : ℕ, p.Prime ∧ T / 4 < p ∧ p * p ∣ (30 * t + k0) ^ 2 - a)
  have hS1_card : (S1.card : ℚ) ≤ (9 : ℚ) / 20 * (T : ℚ) := by
    have h1 : S1.card ≤ ∑ j ∈ (Finset.Icc 3 (T / 8)).filter (fun j => (2 * j + 1).Prime),
        (I.filter (fun t => (2 * j + 1) * (2 * j + 1) ∣ (30 * t + k0) ^ 2 - a)).card :=
      Finset.card_biUnion_le
    have h2 : ∑ j ∈ (Finset.Icc 3 (T / 8)).filter (fun j => (2 * j + 1).Prime),
        (I.filter (fun t => (2 * j + 1) * (2 * j + 1) ∣ (30 * t + k0) ^ 2 - a)).card ≤
        ∑ j ∈ (Finset.Icc 3 (T / 8)).filter (fun j => (2 * j + 1).Prime),
          2 * (T / ((2 * j + 1) * (2 * j + 1)) + 1) := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj
      exact card_bad_prime hasf hj.2 (by omega) hkle_T
    have h3 : ∑ j ∈ (Finset.Icc 3 (T / 8)).filter (fun j => (2 * j + 1).Prime),
        2 * (T / ((2 * j + 1) * (2 * j + 1)) + 1) ≤
        ∑ j ∈ Finset.Icc 3 (T / 8), 2 * (T / ((2 * j + 1) * (2 * j + 1)) + 1) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have htot : S1.card ≤ ∑ j ∈ Finset.Icc 3 (T / 8), 2 * (T / ((2 * j + 1) * (2 * j + 1)) + 1) :=
      le_trans h1 (le_trans h2 h3)
    have htotQ : (S1.card : ℚ) ≤
        ((∑ j ∈ Finset.Icc 3 (T / 8), 2 * (T / ((2 * j + 1) * (2 * j + 1)) + 1) : ℕ) : ℚ) := by
      exact_mod_cast htot
    exact le_trans htotQ (sum_small_primes_le T)
  let pickP : ℕ → ℕ := fun t =>
    if h : ∃ p : ℕ, p.Prime ∧ T / 4 < p ∧ p * p ∣ (30 * t + k0) ^ 2 - a then Nat.find h else 1
  let pickM : ℕ → ℕ := fun t => ((30 * t + k0) ^ 2 - a) / (pickP t * pickP t)
  have hS2_spec : ∀ t ∈ S2,
      (pickP t).Prime ∧ T < 4 * pickP t ∧ 1 ≤ pickM t ∧ pickM t ≤ Mmax ∧
      pickP t ≤ 61 * T ∧ (30 * t + k0) ^ 2 = pickM t * (pickP t) ^ 2 + a := by
    intro t ht
    simp only [S2, I, Finset.mem_filter, Finset.mem_Icc] at ht
    have hex : ∃ p : ℕ, p.Prime ∧ T / 4 < p ∧ p * p ∣ (30 * t + k0) ^ 2 - a := ht.2
    have hPeq : pickP t = Nat.find hex := dif_pos hex
    obtain ⟨hp, hpgt, hdvd⟩ := hPeq ▸ Nat.find_spec hex
    have h4p : T < 4 * pickP t := by omega
    have hkt : a < (30 * t + k0) ^ 2 :=
      lt_of_lt_of_le (by omega : a < 30 * t + k0) (Nat.le_self_pow (by decide) _)
    have hmul : pickM t * (pickP t * pickP t) = (30 * t + k0) ^ 2 - a :=
      Nat.div_mul_cancel hdvd
    have heq : (30 * t + k0) ^ 2 = pickM t * (pickP t) ^ 2 + a := by
      rw [show (pickP t) ^ 2 = pickP t * pickP t from sq _, hmul, Nat.sub_add_cancel (le_of_lt hkt)]
    have hm1 : 1 ≤ pickM t := by
      by_contra hm0
      have : pickM t = 0 := by omega
      rw [this, zero_mul, zero_add] at heq; omega
    have hk_ub : 30 * t + k0 ≤ 61 * T := by omega
    have hsq_ub : pickM t * (pickP t) ^ 2 < 59536 * (pickP t) ^ 2 := by
      have h1 : 30 * t + k0 < 244 * pickP t := by omega
      have h2 : (30 * t + k0) ^ 2 < (244 * pickP t) ^ 2 := Nat.pow_lt_pow_left h1 (by decide)
      have h3 : (244 * pickP t) ^ 2 = 59536 * (pickP t) ^ 2 := by ring
      omega
    have hm_ub : pickM t ≤ Mmax := by
      have hlt : pickM t < 59536 := Nat.lt_of_mul_lt_mul_right hsq_ub
      rw [hMmax]; omega
    have hp_ub : pickP t ≤ 61 * T := by
      have h1 : (pickP t) ^ 2 ≤ (61 * T) ^ 2 := by
        have : 1 * (pickP t) ^ 2 ≤ pickM t * (pickP t) ^ 2 := Nat.mul_le_mul_right _ hm1
        have : (30 * t + k0) ^ 2 ≤ (61 * T) ^ 2 := Nat.pow_le_pow_left hk_ub 2
        omega
      by_contra hlt
      have : (61 * T) ^ 2 < (pickP t) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
      omega
    exact ⟨hp, h4p, hm1, hm_ub, hp_ub, heq⟩
  have hS2_card : S2.card ≤ Mmax * (366 * a + 1) := by
    have hsub : S2 ⊆ (Finset.Icc 1 Mmax).biUnion (fun m => S2.filter (fun t => pickM t = m)) := by
      intro t ht
      obtain ⟨_, _, hm1, hmub, _, _⟩ := hS2_spec t ht
      exact Finset.mem_biUnion.mpr ⟨pickM t, Finset.mem_Icc.mpr ⟨hm1, hmub⟩,
        Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
    have hperM : ∀ m ∈ Finset.Icc 1 Mmax, (S2.filter (fun t => pickM t = m)).card ≤ 366 * a + 1 := by
      intro m hm
      simp only [Finset.mem_Icc] at hm
      have hle_rng : (S2.filter (fun t => pickM t = m)).card ≤ (Finset.range (366 * a + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun t => (6 * a * pickP t) / T) ?_ ?_
        · intro t ht
          simp only [Finset.mem_coe, Finset.mem_filter] at ht
          obtain ⟨_, _, _, _, hpub, _⟩ := hS2_spec t ht.1
          simp only [Finset.mem_coe, Finset.mem_range]
          have h1 : 6 * a * pickP t ≤ (366 * a) * T := by
            calc 6 * a * pickP t ≤ 6 * a * (61 * T) := Nat.mul_le_mul_left _ hpub
              _ = (366 * a) * T := by ring
          have h2 : (6 * a * pickP t) / T ≤ ((366 * a) * T) / T := Nat.div_le_div_right h1
          rw [Nat.mul_div_cancel _ hTpos] at h2
          omega
        · intro t1 ht1 t2 ht2 heq_div
          dsimp only at heq_div
          simp only [Finset.mem_coe, Finset.mem_filter] at ht1 ht2
          obtain ⟨_, h4p1, _, _, _, heq1⟩ := hS2_spec t1 ht1.1
          obtain ⟨_, h4p2, _, _, _, heq2⟩ := hS2_spec t2 ht2.1
          rw [ht1.2] at heq1
          rw [ht2.2] at heq2
          have hp_eq : pickP t1 = pickP t2 := by
            rcases lt_trichotomy (pickP t1) (pickP t2) with hlt | heq | hgt
            · exfalso
              have hgap := pell_gap (by omega : 1 ≤ a) hm.1 h4p1 h4p2 hlt heq1 heq2
              have hadd : 6 * a * pickP t1 + T < 6 * a * pickP t2 := by
                have hdist : 6 * a * (pickP t2 - pickP t1) + 6 * a * pickP t1 = 6 * a * pickP t2 := by
                  rw [← mul_add, Nat.sub_add_cancel (le_of_lt hlt)]
                omega
              have hdiv_lt : (6 * a * pickP t1) / T < (6 * a * pickP t2) / T := by
                have h1 : ((6 * a * pickP t1) / T + 1) * T ≤ 6 * a * pickP t2 := by
                  have := Nat.div_mul_le_self (6 * a * pickP t1) T
                  rw [Nat.add_one_mul]; omega
                have h2 := (Nat.le_div_iff_mul_le hTpos).mpr h1
                omega
              omega
            · exact heq
            · exfalso
              have hgap := pell_gap (by omega : 1 ≤ a) hm.1 h4p2 h4p1 hgt heq2 heq1
              have hadd : 6 * a * pickP t2 + T < 6 * a * pickP t1 := by
                have hdist : 6 * a * (pickP t1 - pickP t2) + 6 * a * pickP t2 = 6 * a * pickP t1 := by
                  rw [← mul_add, Nat.sub_add_cancel (le_of_lt hgt)]
                omega
              have hdiv_lt : (6 * a * pickP t2) / T < (6 * a * pickP t1) / T := by
                have h1 : ((6 * a * pickP t2) / T + 1) * T ≤ 6 * a * pickP t1 := by
                  have := Nat.div_mul_le_self (6 * a * pickP t2) T
                  rw [Nat.add_one_mul]; omega
                have h2 := (Nat.le_div_iff_mul_le hTpos).mpr h1
                omega
              omega
          have hk_sq : (30 * t1 + k0) ^ 2 = (30 * t2 + k0) ^ 2 := by rw [heq1, heq2, hp_eq]
          have hk_eq : 30 * t1 + k0 = 30 * t2 + k0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with h | h <;>
              have := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0) <;> omega
          omega
      simpa only [Finset.card_range] using hle_rng
    calc S2.card
        ≤ ((Finset.Icc 1 Mmax).biUnion (fun m => S2.filter (fun t => pickM t = m))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ m ∈ Finset.Icc 1 Mmax, (S2.filter (fun t => pickM t = m)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ Finset.Icc 1 Mmax, (366 * a + 1) :=
          Finset.sum_le_sum hperM
      _ = (Finset.Icc 1 Mmax).card * (366 * a + 1) := by simp
      _ = Mmax * (366 * a + 1) := by rw [Nat.card_Icc]; simp
  have hlt_I : (S1 ∪ S2).card < I.card := by
    have h1 : (S1 ∪ S2).card ≤ S1.card + S2.card := Finset.card_union_le S1 S2
    have h2Q : (S2.card : ℚ) ≤ (1 : ℚ) / 20 * (T : ℚ) := by
      have h2N : 20 * S2.card ≤ T := le_trans (Nat.mul_le_mul_left 20 hS2_card) hT_S2
      have h2Q' : (20 : ℚ) * (S2.card : ℚ) ≤ (T : ℚ) := by exact_mod_cast h2N
      linarith
    have hsumQ : ((S1.card + S2.card : ℕ) : ℚ) < (T : ℚ) := by
      push_cast
      have hTposQ : (0 : ℚ) < (T : ℚ) := by exact_mod_cast hTpos
      linarith
    have hsumN : S1.card + S2.card < T := by exact_mod_cast hsumQ
    omega
  have hne : (I \ (S1 ∪ S2)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : I ⊆ S1 ∪ S2 := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨t, ht_sdiff⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_union] at ht_sdiff
  rcases ht_sdiff with ⟨htI, hnotU⟩
  have hnot1 : t ∉ S1 := fun h => hnotU (Or.inl h)
  have hnot2 : t ∉ S2 := fun h => hnotU (Or.inr h)
  have ht_bounds : T + 1 ≤ t ∧ t ≤ 2 * T := Finset.mem_Icc.mp htI
  set m := (30 * t + k0) ^ 2 - a
  have hkt_ge : 30 * (T + 1) ≤ 30 * t + k0 := by omega
  have hsq_ge : 30 * (T + 1) ≤ (30 * t + k0) ^ 2 :=
    le_trans hkt_ge (Nat.le_self_pow (by decide) _)
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · omega
  · by_contra hns
    have hmpos : 0 < m := by omega
    obtain ⟨p, hp, hpp⟩ := exists_prime_sq_dvd hmpos hns
    have hpm : p ∣ m := dvd_trans (dvd_mul_right p p) hpp
    have hp2 : p ≠ 2 := fun h => by
      subst h; exact not_dvd_sub_of_mod_ne (by decide) h2 (hkle t htI) hpm
    have hp3 : p ≠ 3 := fun h => by
      subst h; exact not_dvd_sub_of_mod_ne (by decide) h3 (hkle t htI) hpm
    have hp5 : p ≠ 5 := fun h => by
      subst h; exact not_dvd_sub_of_mod_ne (by decide) h5 (hkle t htI) hpm
    have hpodd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr hp2
    have hp7 : 7 ≤ p := by
      have := hp.two_le
      omega
    by_cases hple : p ≤ T / 4
    · apply hnot1
      refine Finset.mem_biUnion.mpr ⟨p / 2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        have heq : 2 * (p / 2) + 1 = p := by omega
        exact ⟨⟨by omega, by omega⟩, heq.symm ▸ hp⟩
      · simp only [Finset.mem_filter]
        have heq : 2 * (p / 2) + 1 = p := by omega
        exact ⟨htI, by simpa only [heq] using hpp⟩
    · apply hnot2
      exact Finset.mem_filter.mpr ⟨htI, ⟨p, hp, by omega, hpp⟩⟩
  · intro hmem
    have hle_sup : m ≤ used.sup id := Finset.le_sup (f := id) hmem
    omega
  · refine ⟨30 * t + k0, ?_⟩
    rw [Nat.add_sub_of_le (hkle t htI), sq]

private noncomputable def nextTerm (L : List ℕ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, eligible L.toFinset (L.getLastD 2) m then Nat.find h else 0

private lemma nextTerm_spec (L : List ℕ) (h : ∃ m : ℕ, eligible L.toFinset (L.getLastD 2) m) :
    eligible L.toFinset (L.getLastD 2) (nextTerm L) ∧
    ∀ m : ℕ, eligible L.toFinset (L.getLastD 2) m → nextTerm L ≤ m := by
  classical
  have heq : nextTerm L = Nat.find h := by
    unfold nextTerm
    exact dif_pos h
  rw [heq]
  exact ⟨Nat.find_spec h, fun m hm => Nat.find_min' h hm⟩

private noncomputable def buildSeq : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => buildSeq k ++ [nextTerm (buildSeq k)]

private noncomputable def greedySeq (n : ℕ) : ℕ :=
  if n = 0 then 0 else (buildSeq (n - 1)).getD (n - 1) 0

private lemma buildSeq_length (k : ℕ) : (buildSeq k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [buildSeq, ih]

private lemma getLastD_append_singleton (L : List ℕ) (x d : ℕ) :
    (L ++ [x]).getLastD d = x := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' => exact ih

private lemma greedySeq_succ (k : ℕ) : greedySeq (k + 2) = nextTerm (buildSeq k) := by
  unfold greedySeq
  simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
    show k + 2 - 1 = k + 1 by omega]
  rw [buildSeq, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [buildSeq_length]),
    buildSeq_length, Nat.sub_self]
  rfl

private lemma buildSeq_getLastD (k : ℕ) : (buildSeq k).getLastD 2 = greedySeq (k + 1) := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [buildSeq, getLastD_append_singleton, greedySeq_succ]

private lemma buildSeq_toFinset (k : ℕ) :
    (buildSeq k).toFinset = (Finset.Icc 1 (k + 1)).image greedySeq := by
  induction k with
  | zero =>
    ext x
    simp [buildSeq, greedySeq]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    simp only [buildSeq, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, ih, hIcc, Finset.image_insert, greedySeq_succ, Finset.union_singleton]

private lemma greedySeq_step (k : ℕ) :
    (1 < greedySeq (k + 1) ∧ Squarefree (greedySeq (k + 1))) ∧
    (eligible ((Finset.Icc 1 (k + 1)).image greedySeq) (greedySeq (k + 1)) (greedySeq (k + 2)) ∧
     ∀ m : ℕ, eligible ((Finset.Icc 1 (k + 1)).image greedySeq) (greedySeq (k + 1)) m →
       greedySeq (k + 2) ≤ m) := by
  induction k with
  | zero =>
    have h1 : greedySeq 1 = 2 := rfl
    have h2 : 1 < greedySeq 1 ∧ Squarefree (greedySeq 1) := by
      rw [h1]; exact ⟨by decide, Nat.prime_two.squarefree⟩
    refine ⟨h2, ?_⟩
    have hex : ∃ m : ℕ, eligible (buildSeq 0).toFinset ((buildSeq 0).getLastD 2) m := by
      rw [buildSeq_getLastD 0]
      exact exists_eligible_next _ _ h2.1 h2.2
    rw [greedySeq_succ 0, ← buildSeq_toFinset 0, ← buildSeq_getLastD 0]
    exact nextTerm_spec (buildSeq 0) hex
  | succ k ih =>
    have hcur : 1 < greedySeq (k + 2) ∧ Squarefree (greedySeq (k + 2)) :=
      ⟨ih.2.1.1, ih.2.1.2.1⟩
    refine ⟨hcur, ?_⟩
    have hex : ∃ m : ℕ, eligible (buildSeq (k + 1)).toFinset ((buildSeq (k + 1)).getLastD 2) m := by
      rw [buildSeq_getLastD (k + 1)]
      exact exists_eligible_next _ _ hcur.1 hcur.2
    rw [greedySeq_succ (k + 1), ← buildSeq_toFinset (k + 1), ← buildSeq_getLastD (k + 1)]
    exact nextTerm_spec (buildSeq (k + 1)) hex

theorem OMA.solution : OMA.R_oeis_a076043_R1.H1 := by
  refine ⟨greedySeq, rfl, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact (greedySeq_step k).2
