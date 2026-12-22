import OMAStatements.S_mo_152288

open Finset

private def rsum (N a b : ℕ) : ℚ := ∑ i ∈ range N, 1 / ((a + b * i : ℕ) : ℚ)

private lemma ne_int_unit {q : ℚ} (h0 : 0 < q) (h1 : q < 1) : ¬ ∃ z : ℤ, q = z := by
  rintro ⟨z, rfl⟩
  have : 0 < z := by exact_mod_cast h0
  have : z < 1 := by exact_mod_cast h1
  omega

private lemma pnorm_inv {p d : ℕ} [Fact p.Prime] (hd : d ≠ 0) :
    padicNorm p (1 / (d : ℚ)) = (p : ℚ) ^ padicValNat p d := by
  rw [padicNorm.eq_zpow_of_nonzero (div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr hd)),
    one_div, padicValRat.inv, padicValRat.of_nat, neg_neg, zpow_natCast]

private lemma ne_int_unique {p : ℕ} [Fact p.Prime] {t : Finset ℕ} {u : ℕ} (hu : u ∈ t)
    (d : ℕ → ℕ) (hd : ∀ i ∈ t, d i ≠ 0) (hpos : 0 < padicValNat p (d u))
    (hmax : ∀ i ∈ t.erase u, padicValNat p (d i) < padicValNat p (d u)) :
    ¬ ∃ z : ℤ, ∑ i ∈ t, 1 / (d i : ℚ) = z := by
  let f i : ℚ := 1 / (d i : ℚ)
  have hp : 1 < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hmu : 1 < padicNorm p (f u) := by
    rw [show f u = 1 / (d u : ℚ) from rfl, pnorm_inv (hd _ hu)]; exact one_lt_pow₀ hp hpos.ne'
  have hrest : padicNorm p (∑ i ∈ t.erase u, f i) < padicNorm p (f u) :=
    padicNorm.sum_lt' (fun i hi => by
      rw [show f i = 1 / (d i : ℚ) from rfl, show f u = 1 / (d u : ℚ) from rfl,
        pnorm_inv (hd i (mem_of_mem_erase hi)), pnorm_inv (hd u hu)]
      exact pow_lt_pow_right₀ hp (hmax i hi)) (zero_lt_one.trans hmu)
  rintro ⟨z, hz⟩
  have ht : 1 < padicNorm p (∑ i ∈ t, f i) := by
    rw [← sum_erase_add _ f hu, padicNorm.add_eq_max_of_ne hrest.ne, max_eq_right hrest.le]; exact hmu
  exact (not_lt_of_ge (padicNorm.of_int (p := p) z)) (by simpa only [f, hz] using ht)

private lemma ne_int_one {p : ℕ} [Fact p.Prime] {t : Finset ℕ} {u : ℕ} (hu : u ∈ t)
    (d : ℕ → ℕ) (hd : ∀ i ∈ t, d i ≠ 0) (hdiv : p ∣ d u) (ho : ∀ i ∈ t.erase u, ¬ p ∣ d i) :
    ¬ ∃ z : ℤ, ∑ i ∈ t, 1 / (d i : ℚ) = z :=
  ne_int_unique hu d hd (one_le_padicValNat_of_dvd (hd _ hu) hdiv) fun i hi => by
    rw [padicValNat.eq_zero_of_not_dvd (ho i hi)]; exact one_le_padicValNat_of_dvd (hd _ hu) hdiv

private lemma ne_int_two {p : ℕ} [Fact p.Prime] {t : Finset ℕ} {u v x y : ℕ}
    (hu : u ∈ t) (hv : v ∈ t) (huv : u ≠ v) (d : ℕ → ℕ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hdu : d u = p * x) (hdv : d v = p * y) (hxy : ¬ p ∣ x + y) (ho : ∀ i ∈ t \ {u, v}, ¬ p ∣ d i) :
    ¬ ∃ z : ℤ, ∑ i ∈ t, 1 / (d i : ℚ) = z := by
  let f i : ℚ := 1 / (d i : ℚ)
  have hs : ({u, v} : Finset ℕ) ⊆ t := by simp [insert_subset_iff, hu, hv]
  have hpair : ∑ i ∈ ({u, v} : Finset ℕ), f i = ((x + y : ℕ) : ℚ) / (p * (x * y : ℕ) : ℕ) := by
    rw [sum_pair huv]; simp only [f, hdu, hdv]; push_cast
    have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx
    have : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy
    field_simp; ring
  have hbig : 1 < padicNorm p (∑ i ∈ ({u, v} : Finset ℕ), f i) := by
    rw [hpair, padicNorm.div, (padicNorm.nat_eq_one_iff _).2 hxy]
    have hpos : 0 < padicNorm p (↑(p * (x * y)) : ℚ) := lt_of_le_of_ne (padicNorm.nonneg _)
      (padicNorm.nonzero (Nat.cast_ne_zero.mpr (mul_ne_zero (Fact.out : p.Prime).ne_zero (mul_ne_zero hx hy)))).symm
    exact (one_lt_div₀ hpos).2 ((padicNorm.nat_lt_one_iff _).2 (dvd_mul_right p _))
  have hrest : padicNorm p (∑ i ∈ t \ {u, v}, f i) ≤ 1 := padicNorm.sum_le' (fun i hi => by
    change padicNorm p (1 / (d i : ℚ)) ≤ 1
    rw [padicNorm.div, (padicNorm.nat_eq_one_iff _).2 (ho _ hi)]; simp) zero_le_one
  rintro ⟨z, hz⟩
  have hlt := hrest.trans_lt hbig
  have ht : 1 < padicNorm p (∑ i ∈ t, f i) := by
    rw [← sum_sdiff hs, padicNorm.add_eq_max_of_ne hlt.ne, max_eq_right hlt.le]; exact hbig
  exact (not_lt_of_ge (padicNorm.of_int (p := p) z)) (by simpa only [f, hz] using ht)

private lemma odd_step {N a b : ℕ} (hN : 2 ≤ N) (ha : 0 < a) (hb : b % 2 = 1) :
    ¬ ∃ z : ℤ, rsum N a b = z := by
  let d i := a + b * i
  have hd : ∀ i, d i ≠ 0 := fun i => by dsimp [d]; omega
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e i := padicValNat 2 (d i)
  obtain ⟨u, hu, hmax⟩ := (range N).exists_max_image e (nonempty_range_iff.mpr (by omega))
  have hepos : 0 < e u := by
    by_cases h2 : a % 2 = 0
    · exact (one_le_padicValNat_of_dvd (hd 0) (Nat.dvd_iff_mod_eq_zero.mpr (by simpa [d]))).trans
        (hmax 0 (mem_range.mpr (by omega)))
    · exact (one_le_padicValNat_of_dvd (hd 1) (Nat.dvd_iff_mod_eq_zero.mpr (by dsimp [d]; omega))).trans
        (hmax 1 (mem_range.mpr (by omega)))
  let D := 2 ^ e u
  have hcop : D.Coprime b := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hb)).pow_left _
  have htie : ∀ i j, i < j → j ∈ range N → e i = e u → e j = e u → False := fun i j hij hj hei hej => by
    have hdi : D ∣ d i := (padicValNat_dvd_iff_le (hd i)).mpr hei.ge
    have hdj : D ∣ d j := (padicValNat_dvd_iff_le (hd j)).mpr hej.ge
    have hdiff : D ∣ j - i := hcop.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right hdi).mpr
      (by convert hdj using 1; dsimp [d]; rw [add_assoc, ← mul_add, Nat.add_sub_cancel' hij.le]))
    have hDle := Nat.le_of_dvd (by omega) hdiff
    obtain ⟨q, hq⟩ := hdi
    have hqodd : q % 2 = 1 := by
      by_contra h
      obtain ⟨r, hr⟩ := Nat.dvd_iff_mod_eq_zero.mpr (show q % 2 = 0 by omega)
      have : 2 ^ (e u + 1) ∣ d i := ⟨r, by rw [hq, hr, pow_succ]; change D * (2 * r) = D * 2 * r; ring⟩
      have := (padicValNat_dvd_iff_le (hd i)).mp this
      change e u + 1 ≤ e i at this; omega
    obtain ⟨r, hr⟩ := Nat.dvd_iff_mod_eq_zero.mpr (show (q + b) % 2 = 0 by omega)
    have hpow : 2 ^ (e u + 1) ∣ d (i + D) := ⟨r, by
      rw [pow_succ]; change a + b * (i + D) = D * 2 * r
      calc a + b * (i + D) = d i + D * b := by dsimp [d]; ring
        _ = D * (q + b) := by rw [hq]; ring
        _ = D * 2 * r := by rw [hr]; ring⟩
    have hle := (padicValNat_dvd_iff_le (hd (i + D))).mp hpow
    change e u + 1 ≤ e (i + D) at hle
    exact Nat.not_succ_le_self _ (hle.trans (hmax _ (mem_range.mpr (by have := mem_range.mp hj; omega))))
  refine ne_int_unique hu d (fun i _ => hd i) hepos fun i hi => lt_of_le_of_ne (hmax i (mem_of_mem_erase hi)) fun heq => ?_
  rcases lt_or_gt_of_ne (ne_of_mem_erase hi) with h | h
  · exact htie _ _ h hu heq rfl
  · exact htie _ _ h (mem_of_mem_erase hi) rfl heq

private lemma large_even {N a b : ℕ} (hN : 0 < N) (ha : 3 ≤ a) (hb : 4 ≤ b) (hl : N ≤ 3 * b + 2) :
    ¬ ∃ z : ℤ, rsum N a b = z := by
  refine ne_int_unit (sum_pos (fun i _ => by positivity) (nonempty_range_iff.mpr hN.ne')) ?_
  by_cases hn : 15 ≤ N
  · have htail : ∀ n : ℕ, 15 ≤ n → ∑ i ∈ Ico 2 n, (1 / (i : ℚ)) ≤ 11 / 63 * ((n : ℚ) - 2) := fun n h => by
      induction n, h using Nat.le_induction with
      | base => norm_num [sum_Ico_succ_top]
      | succ n h ih =>
        rw [sum_Ico_succ_top (by omega), Nat.cast_succ]
        have : (15 : ℚ) ≤ n := by exact_mod_cast h
        have : 1 / (n : ℚ) ≤ 11 / 63 := (div_le_iff₀ (by positivity)).mpr (by linarith)
        linarith
    have hsp : rsum N a b = 1 / (a : ℚ) + 1 / ((a + b : ℕ) : ℚ) +
        ∑ i ∈ Ico 2 N, 1 / ((a + b * i : ℕ) : ℚ) := by
      unfold rsum
      rw [← sum_range_add_sum_Ico _ (show 2 ≤ N by omega), sum_range_succ, sum_range_one]; simp
    rw [hsp]
    have h0 : 1 / (a : ℚ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ha)
    have h1 : 1 / ((a + b : ℕ) : ℚ) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 7 ≤ a + b))
    have h2 : ∑ i ∈ Ico 2 N, 1 / ((a + b * i : ℕ) : ℚ) < (∑ i ∈ Ico 2 N, (1 / (i : ℚ))) / b := by
      rw [sum_div]
      refine sum_lt_sum (fun i hi => ?_) ⟨2, mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
      · have hi2 : 0 < (i : ℚ) := by exact_mod_cast (by have := (mem_Ico.mp hi).1; omega : 0 < i)
        have hb0 : 0 < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
        have ha0 : 0 < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
        rw [div_div, mul_comm (i : ℚ) b]
        exact (one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)).le
      · have hb0 : 0 < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
        have ha0 : 0 < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
        rw [div_div]
        exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
    have h3 : (∑ i ∈ Ico 2 N, (1 / (i : ℚ))) / b ≤ 11 / 21 := by
      have hb0 : 0 < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
      have hNq : (N : ℚ) ≤ 3 * b + 2 := by exact_mod_cast hl
      have hN3 : (N : ℚ) - 2 ≤ 3 * b := by linarith
      exact (div_le_iff₀ hb0).mpr ((htail N hn).trans (by linarith))
    linarith
  · calc rsum N a b ≤ ∑ i ∈ range N, 1 / ((3 + 4 * i : ℕ) : ℚ) := sum_le_sum fun i _ =>
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add ha (Nat.mul_le_mul_right i hb))
      _ ≤ ∑ i ∈ range 14, 1 / ((3 + 4 * i : ℕ) : ℚ) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun _ _ _ => by positivity
      _ < 1 := by norm_num [sum_range_succ]

private lemma small_even {N a b : ℕ} (ha : 3 ≤ a) (haodd : a % 2 = 1) (hb : 0 < b)
    (hbeven : b % 2 = 0) (haN : a < N) (hsmall : b = 2 ∨ 3 * b + 3 ≤ N) :
    ¬ ∃ z : ℤ, rsum N a b = z := by
  rcases hsmall with rfl | hsmall
  · obtain ⟨p, hp, hpN, hp2N⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
    let : Fact p.Prime := ⟨hp⟩
    have hpodd : p % 2 = 1 := by obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega); omega
    refine ne_int_one (p := p) (u := (p - a) / 2) (mem_range.mpr (by omega)) (fun i => a + 2 * i)
      (fun _ _ => by omega) ⟨1, by omega⟩ fun i hi ⟨k, hk⟩ => ?_
    have := mem_range.mp (mem_of_mem_erase hi)
    have hne := ne_of_mem_erase hi
    have : k < 3 := by by_contra! h; have := Nat.mul_le_mul_left p h; omega
    have : 0 < k := by by_contra! h; simp [show k = 0 by omega] at hk; omega
    interval_cases k <;> omega
  · obtain ⟨p, hp, hpH, hpL⟩ := Nat.exists_prime_lt_and_le_two_mul (N / 2) (by omega)
    let : Fact p.Prime := ⟨hp⟩
    have hpodd : p % 2 = 1 := by obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega); omega
    have hb0 : (b : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact fun hd => (by omega : ¬ p ≤ b) (Nat.le_of_dvd hb hd)
    let z : ZMod p := -(a : ZMod p) / (b : ZMod p)
    let u := z.val
    have hu_res : ∀ i : ℕ, p ∣ a + b * i ↔ i % p = u := fun i => by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ← ZMod.val_natCast]
      exact ⟨fun h => by rw [show (i : ZMod p) = z from (eq_div_iff hb0).2 (by linear_combination h)],
        fun h => by
          have he : (i : ZMod p) = z := by rw [← ZMod.natCast_zmod_val (i : ZMod p), h, ZMod.natCast_zmod_val]
          linear_combination (eq_div_iff hb0).1 he⟩
    have hcases : ∀ i ∈ range N, p ∣ a + b * i → i = u ∨ i = u + p := fun i hi hdi => by
      have hiN := mem_range.mp hi
      have hmod := (hu_res i).1 hdi
      have hdiv := Nat.mod_add_div i p
      have hq : i / p < 2 := by
        by_contra! h
        have hmul := Nat.mul_le_mul_left p h
        omega
      generalize i / p = q at hq hdiv
      rcases show q = 0 ∨ q = 1 by omega with rfl | rfl <;> simp [hmod] at hdiv <;> omega
    have hu : u ∈ range N := mem_range.mpr (by have := z.val_lt; omega)
    have hdu : p ∣ a + b * u := (hu_res u).2 (Nat.mod_eq_of_lt z.val_lt)
    by_cases hvN : u + p < N
    · obtain ⟨x, hx⟩ := hdu
      have hx0 : x ≠ 0 := by rintro rfl; omega
      have hxb : x < b + 2 := by
        by_contra! h
        have h1 := Nat.mul_le_mul_left p h
        have h2 := Nat.mul_lt_mul_of_pos_left (show u < p from z.val_lt) hb
        have h3 : a < 2 * p := by omega
        nlinarith
      have hndvd : ¬ p ∣ x + (x + b) := by
        rintro ⟨k, hk⟩
        have : k < 2 := by by_contra! h; have := Nat.mul_le_mul_left p h; omega
        have : 0 < k := by by_contra! h; simp [show k = 0 by omega] at hk; omega
        have : k = 1 := by omega
        subst this; omega
      refine ne_int_two (p := p) hu (mem_range.mpr hvN) (by omega) (fun i => a + b * i)
        hx0 (by omega) hx (by nlinarith) hndvd fun i hi hdi => ?_
      obtain ⟨hir, hin⟩ := mem_sdiff.mp hi
      rcases hcases i hir hdi with rfl | rfl <;> exact hin (by simp)
    · refine ne_int_one (p := p) hu (fun i => a + b * i) (fun _ _ => by omega) hdu fun i hi hdi => ?_
      have hir := mem_of_mem_erase hi
      rcases hcases i hir hdi with h | h
      · exact ne_of_mem_erase hi h
      · exact hvN (h ▸ mem_range.mp hir)

private lemma core {N a b : ℕ} (hN : 2 ≤ N) (ha : 2 ≤ a) (hb : 0 < b) (hab : a.Coprime b) :
    ¬ ∃ z : ℤ, rsum N a b = z := by
  by_cases hbe : b % 2 = 0
  · have haodd : a % 2 = 1 := by
      by_contra h
      have h2 : 2 ∣ a.gcd b := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) (Nat.dvd_iff_mod_eq_zero.mpr hbe)
      rw [hab.gcd_eq_one] at h2; norm_num at h2
    by_cases hs : b = 2 ∨ 3 * b + 3 ≤ N
    · rintro ⟨z, hz⟩
      have hpos : 0 < rsum N a b := sum_pos (fun _ _ => by positivity) (nonempty_range_iff.mpr (by omega))
      have hapos : (0 : ℚ) < a := by positivity
      have hlt : rsum N a b < (N : ℚ) / a := by
        have := sum_lt_sum (s := range N) (f := fun i => 1 / ((a + b * i : ℕ) : ℚ)) (g := fun _ => 1 / (a : ℚ))
          (fun i _ => one_div_le_one_div_of_le hapos (by exact_mod_cast Nat.le_add_right a (b * i)))
          ⟨1, mem_range.mpr (by omega), one_div_lt_one_div_of_lt hapos (by exact_mod_cast (by omega : a < a + b * 1))⟩
        simpa [rsum, div_eq_mul_inv] using this
      rw [hz] at hpos hlt
      have hzpos : 0 < z := by exact_mod_cast hpos
      have : (1 : ℚ) ≤ z := by exact_mod_cast (show (1 : ℤ) ≤ z by omega)
      have haN : a < N := by exact_mod_cast (by simpa using (lt_div_iff₀ hapos).mp (this.trans_lt hlt))
      exact small_even (by omega) haodd hb hbe haN hs ⟨z, hz⟩
    · exact large_even (by omega) (by omega) (by omega) (by omega)
  · exact odd_step hN (by omega) (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_152288.main := by
  intro n m k hn hm hk
  have heq : ∑ j ∈ Icc 1 n, (1 : ℚ) / ((k : ℚ) + m * (j : ℚ)) = rsum n (k + m) m := by
    unfold rsum
    refine sum_bij' (fun j _ => j - 1) (fun i _ => i + 1)
      (fun j hj => mem_range.mpr (by have := mem_Icc.mp hj; omega))
      (fun i hi => mem_Icc.mpr (by have := mem_range.mp hi; omega))
      (fun j hj => by have := mem_Icc.mp hj; omega) (fun _ _ => by omega) fun j hj => ?_
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hj1, Nat.cast_one]; congr 1; ring
  rw [heq]
  set a := k + m; set b := m
  have ha : 2 ≤ a := by omega
  have hb : 0 < b := hm
  by_cases hn1 : n = 1
  · subst n; refine ne_int_unit (by simp [rsum]; positivity) ?_
    simp only [rsum, range_one, sum_singleton, mul_zero, add_zero, one_div]
    exact (inv_lt_one₀ (by positivity)).2 (by exact_mod_cast (by omega : 1 < a))
  let d := a.gcd b; let A := a / d; let B := b / d
  have hd : 0 < d := (Nat.gcd_ne_zero_right hb.ne').bot_lt
  have hda : d * A = a := by simpa only [A, mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hdb : d * B = b := by simpa only [B, mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hA : 0 < A := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hda; omega
  have hB : 0 < B := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hdb; omega
  have hcop : A.Coprime B := Nat.coprime_div_gcd_div_gcd hd
  rintro ⟨z, hz⟩
  have hsc : rsum n A B = ((d : ℤ) * z : ℤ) := by
    rw [Int.cast_mul, Int.cast_natCast, ← hz, rsum, rsum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show a + b * i = d * (A + B * i) by rw [mul_add, ← mul_assoc, hda, hdb]]
    push_cast
    have : (d : ℚ) ≠ 0 := by positivity
    have : (A : ℚ) + (B : ℚ) * i ≠ 0 := by positivity
    field_simp
  by_cases hA2 : 2 ≤ A
  · exact core (by omega) hA2 hB hcop ⟨_, hsc⟩
  have hA1 : A = 1 := by omega
  have htail : rsum (n - 1) (A + B) B = ((d : ℤ) * z - 1 : ℤ) := by
    have h1 : rsum (n - 1) (A + B) B + 1 = rsum n A B := by
      unfold rsum; conv_rhs => rw [show n = (n - 1) + 1 by omega, sum_range_succ']
      simp only [show ∀ i, A + B * (i + 1) = A + B + B * i by intro; ring, mul_zero, add_zero]
      simp [hA1]
    rw [Int.cast_sub, Int.cast_one]; exact eq_sub_of_add_eq (h1.trans hsc)
  by_cases hn2 : n - 1 = 1
  · rw [hn2] at htail
    exact ne_int_unit (by simp [rsum]; positivity)
      (by simp only [rsum, range_one, sum_singleton, mul_zero, add_zero, one_div]
          exact (inv_lt_one₀ (by positivity)).2 (by exact_mod_cast (by omega : 1 < A + B))) ⟨_, htail⟩
  · exact core (by omega) (by omega) hB (by simpa using hcop) ⟨_, htail⟩
