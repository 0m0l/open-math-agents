import OMAReductions.R_Erdos288_erdos_288_variants_i2_card_eq_1_R2

open Finset

namespace OMA.Erdos288I2R2H1

theorem padic_inv_nat (n : ℕ) : padicValRat 2 ((n : ℚ)⁻¹) = -(padicValNat 2 n : ℤ) := by
  rw [padicValRat.inv, padicValRat.of_nat]

theorem val_sum_gt (k : ℕ) (S : Finset ℕ) (hS : S.Nonempty)
    (h : ∀ n ∈ S, 0 < n ∧ padicValNat 2 n < k) :
    -(k : ℤ) < padicValRat 2 (∑ n ∈ S, (n : ℚ)⁻¹) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    rw [sum_singleton, padic_inv_nat]
    have := (h a (mem_singleton_self a)).2
    omega
  | cons a s ha hs ih =>
    rw [sum_cons]
    have hpos : ∀ n ∈ s, (0 : ℚ) < (n : ℚ)⁻¹ := fun n hn => by
      have := (h n (mem_cons_of_mem hn)).1
      positivity
    have ha0 := (h a (mem_cons_self a s)).1
    have hne : (a : ℚ)⁻¹ + ∑ n ∈ s, (n : ℚ)⁻¹ ≠ 0 := by
      have h1 : (0 : ℚ) < (a : ℚ)⁻¹ := by positivity
      have h2 : (0 : ℚ) < ∑ n ∈ s, (n : ℚ)⁻¹ := sum_pos hpos hs
      linarith
    have hq : padicValRat 2 (((2 : ℕ) : ℚ) ^ k)⁻¹ = -(k : ℤ) := padicValRat.self_pow_inv k
    rw [← hq]
    apply padicValRat.lt_add_of_lt hne
    · rw [hq, padic_inv_nat]
      have := (h a (mem_cons_self a s)).2
      omega
    · rw [hq]
      exact ih (fun n hn => h n (mem_cons_of_mem hn))

theorem two_mul_in_interval (a b k x y : ℕ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y)
    (hkx : 2 ^ k ∣ x) (hky : 2 ^ k ∣ y) : ∃ c ∈ Icc a b, 2 ^ (k + 1) ∣ c := by
  obtain ⟨u, rfl⟩ := hkx
  obtain ⟨w, rfl⟩ := hky
  rw [mem_Icc] at hx hy
  have huw : u < w := Nat.lt_of_mul_lt_mul_left hxy
  rcases Nat.even_or_odd u with ⟨t, ht⟩ | ⟨t, ht⟩
  · refine ⟨2 ^ k * u, mem_Icc.2 hx, ⟨t, ?_⟩⟩
    rw [ht, pow_succ]
    ring
  · refine ⟨2 ^ k * (u + 1), mem_Icc.2 ⟨?_, ?_⟩, ⟨t + 1, ?_⟩⟩
    · exact le_trans hx.1 (Nat.mul_le_mul_left _ (Nat.le_succ u))
    · exact le_trans (Nat.mul_le_mul_left _ huw) hy.2
    · rw [ht, pow_succ]
      ring

theorem f_succ_le (a : ℕ) (ha : 1 ≤ a) :
    ∑ n ∈ Ico (a + 1) (2 * (a + 1)), (n : ℚ)⁻¹ ≤ ∑ n ∈ Ico a (2 * a), (n : ℚ)⁻¹ := by
  have e1 : ∑ n ∈ Ico a (2 * a), (n : ℚ)⁻¹ =
      (a : ℚ)⁻¹ + ∑ n ∈ Ico (a + 1) (2 * a), (n : ℚ)⁻¹ :=
    sum_eq_sum_Ico_succ_bot (by omega) _
  have e2 : ∑ n ∈ Ico (a + 1) (2 * (a + 1)), (n : ℚ)⁻¹ =
      ∑ n ∈ Ico (a + 1) (2 * a), (n : ℚ)⁻¹ + ((2 * a : ℕ) : ℚ)⁻¹ + ((2 * a + 1 : ℕ) : ℚ)⁻¹ := by
    rw [show 2 * (a + 1) = (2 * a + 1) + 1 by ring, sum_Ico_succ_top (by omega),
      sum_Ico_succ_top (by omega)]
  rw [e1, e2]
  have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have h3 : ((2 * a + 1 : ℕ) : ℚ)⁻¹ ≤ ((2 * a : ℕ) : ℚ)⁻¹ := by
    apply inv_anti₀
    · push_cast; linarith
    · push_cast; linarith
  have h4 : ((2 * a : ℕ) : ℚ)⁻¹ = (a : ℚ)⁻¹ / 2 := by
    push_cast
    rw [mul_inv, div_eq_mul_inv]
    ring
  rw [h4] at h3 ⊢
  linarith

theorem f_lt (a : ℕ) (ha : 5 ≤ a) : ∑ n ∈ Ico a (2 * a), (n : ℚ)⁻¹ < 3 / 4 := by
  induction a, ha using Nat.le_induction with
  | base =>
    simp only [show 2 * 5 = 10 by rfl]
    rw [sum_Ico_eq_sum_range]
    norm_num [sum_range_succ]
  | succ n hn ih =>
    exact lt_of_le_of_lt (f_succ_le n (by omega)) ih

theorem core (a b d : ℕ) (ha : 0 < a) (hab : a < b) (hb : b < 2 * a) (hd : 0 < d)
    (h : ∑ n ∈ Icc a b, (n : ℚ)⁻¹ + (d : ℚ)⁻¹ = 1) : a ≤ 6 := by
  obtain ⟨M, hM, hmax⟩ := exists_max_image (Icc a b) (padicValNat 2)
    ⟨a, mem_Icc.2 ⟨le_rfl, hab.le⟩⟩
  set k := padicValNat 2 M with hk
  have hpos : ∀ n ∈ Icc a b, 0 < n := fun n hn => lt_of_lt_of_le ha (mem_Icc.1 hn).1
  have hnoc : ∀ c ∈ Icc a b, ¬ 2 ^ (k + 1) ∣ c := by
    intro c hc hdvd
    have hc0 : c ≠ 0 := (hpos c hc).ne'
    have h1 := (padicValNat_dvd_iff_le hc0).1 hdvd
    have h2 := hmax c hc
    omega
  have huniq : ∀ n ∈ Icc a b, n ≠ M → padicValNat 2 n < k := by
    intro n hn hnM
    by_contra hge
    have hge : k ≤ padicValNat 2 n := not_lt.1 hge
    have hdn : 2 ^ k ∣ n := (padicValNat_dvd_iff_le (hpos n hn).ne').2 hge
    have hdM : 2 ^ k ∣ M := pow_padicValNat_dvd
    rcases lt_or_gt_of_ne hnM with hlt | hlt
    · obtain ⟨c, hc, hcd⟩ := two_mul_in_interval a b k n M hn hM hlt hdn hdM
      exact hnoc c hc hcd
    · obtain ⟨c, hc, hcd⟩ := two_mul_in_interval a b k M n hM hn hlt hdM hdn
      exact hnoc c hc hcd
  have hk1 : 1 ≤ k := by
    have hmem0 : a ∈ Icc a b := mem_Icc.2 ⟨le_rfl, hab.le⟩
    have hmem1 : a + 1 ∈ Icc a b := mem_Icc.2 ⟨by omega, by omega⟩
    rcases Nat.even_or_odd a with ⟨t, ht⟩ | ⟨t, ht⟩
    · have h2 : 2 ^ 1 ∣ a := ⟨t, by omega⟩
      have := (padicValNat_dvd_iff_le ha.ne').1 h2
      have := hmax a hmem0
      omega
    · have h2 : 2 ^ 1 ∣ a + 1 := ⟨t + 1, by omega⟩
      have := (padicValNat_dvd_iff_le (by omega : a + 1 ≠ 0)).1 h2
      have := hmax (a + 1) hmem1
      omega
  have hlen : b + 2 ≤ a + 2 ^ (k + 1) := by
    by_contra hcon
    have hcon : a + 2 ^ (k + 1) < b + 2 := not_le.1 hcon
    set q := 2 ^ (k + 1) with hq
    have hq0 : 0 < q := by positivity
    have hmem : q * ((a + q - 1) / q) ∈ Icc a b := by
      have hdm := Nat.div_add_mod (a + q - 1) q
      have hml := Nat.mod_lt (a + q - 1) hq0
      rw [mem_Icc]
      generalize q * ((a + q - 1) / q) = X at hdm ⊢
      generalize (a + q - 1) % q = r at hdm hml
      omega
    exact hnoc _ hmem (dvd_mul_right _ _)
  have hrest_ne : ((Icc a b).erase M).Nonempty := by
    rw [← card_pos, card_erase_of_mem hM, Nat.card_Icc]
    omega
  have hrest_val : -(k : ℤ) < padicValRat 2 (∑ n ∈ (Icc a b).erase M, (n : ℚ)⁻¹) :=
    val_sum_gt k _ hrest_ne (fun n hn => ⟨hpos n (mem_of_mem_erase hn),
      huniq n (mem_of_mem_erase hn) (ne_of_mem_erase hn)⟩)
  have hrest_pos : (0 : ℚ) < ∑ n ∈ (Icc a b).erase M, (n : ℚ)⁻¹ :=
    sum_pos (fun n hn => by have := hpos n (mem_of_mem_erase hn); positivity) hrest_ne
  have hMinv_pos : (0 : ℚ) < (M : ℚ)⁻¹ := by
    have := hpos M hM
    positivity
  have hs_split : ∑ n ∈ Icc a b, (n : ℚ)⁻¹ =
      (M : ℚ)⁻¹ + ∑ n ∈ (Icc a b).erase M, (n : ℚ)⁻¹ := (add_sum_erase _ _ hM).symm
  set s := ∑ n ∈ Icc a b, (n : ℚ)⁻¹ with hs
  have hs_pos : 0 < s := by rw [hs_split]; linarith
  have hs_val : padicValRat 2 s = -(k : ℤ) := by
    rw [hs_split, padicValRat.add_eq_of_lt (by linarith) hMinv_pos.ne' hrest_pos.ne'
      (by rw [padic_inv_nat]; exact hrest_val), padic_inv_nat]
  have hd_inv : (d : ℚ)⁻¹ = -s + 1 := by linarith
  have hd_val : padicValNat 2 d = k := by
    have hdpos : (0 : ℚ) < (d : ℚ)⁻¹ := by positivity
    have e := padicValRat.add_eq_of_lt (p := 2) (q := -s) (r := 1)
      (by rw [← hd_inv]; exact hdpos.ne') (by linarith) one_ne_zero
      (by rw [padicValRat.neg, hs_val, padicValRat.one]; omega)
    rw [← hd_inv, padic_inv_nat, padicValRat.neg, hs_val] at e
    omega
  have hdk : 2 ^ k ≤ d := by
    have hdv : 2 ^ padicValNat 2 d ∣ d := pow_padicValNat_dvd
    rw [hd_val] at hdv
    exact Nat.le_of_dvd hd hdv
  by_contra h7
  have h7 : 7 ≤ a := by omega
  have hsub : Icc a b ⊆ Ico a (2 * a) := fun n hn => by
    rw [mem_Icc] at hn
    rw [mem_Ico]
    omega
  have hs_le_f : s ≤ ∑ n ∈ Ico a (2 * a), (n : ℚ)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
  have hf := f_lt a (by omega)
  have hk_eq : k = 1 := by
    by_contra hk2
    have h4 : 4 ≤ d := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have : (d : ℚ)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast h4)
    linarith
  rw [hk_eq] at hlen hdk
  have hcard : ((Icc a b).card : ℚ) ≤ 3 := by
    rw [Nat.card_Icc]
    have : b + 1 - a ≤ 3 := by omega
    exact_mod_cast this
  have hterm : ∀ n ∈ Icc a b, (n : ℚ)⁻¹ ≤ (a : ℚ)⁻¹ := fun n hn =>
    inv_anti₀ (by positivity) (by exact_mod_cast (mem_Icc.1 hn).1)
  have hs_le : s ≤ (Icc a b).card • (a : ℚ)⁻¹ := sum_le_card_nsmul _ _ _ hterm
  rw [nsmul_eq_mul] at hs_le
  have ha7 : (a : ℚ)⁻¹ ≤ 7⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast h7)
  have h2 : (d : ℚ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast (show 2 ≤ d by simpa using hdk))
  have hprod : ((Icc a b).card : ℚ) * (a : ℚ)⁻¹ ≤ 3 * 7⁻¹ :=
    mul_le_mul hcard ha7 (by positivity) (by norm_num)
  linarith

end OMA.Erdos288I2R2H1

open OMA.Erdos288I2R2H1 in
theorem OMA.solution : OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R2.H1 := by
  refine ((Set.finite_Icc (⊥ : ℕ+) 6).prod (Set.finite_Icc (⊥ : ℕ+) 12)).subset ?_
  rintro ⟨a, b⟩ ⟨hab, hb2, d, hd⟩
  have e : (∑ x ∈ (Set.Icc a b).toFinset, ((x : ℕ) : ℚ)⁻¹) =
      ∑ n ∈ Icc (a : ℕ) (b : ℕ), (n : ℚ)⁻¹ := by
    rw [Set.toFinset_Icc, ← PNat.map_subtype_embedding_Icc]
    exact (sum_map (Icc a b) (Function.Embedding.subtype fun n : ℕ => 0 < n)
      (fun n : ℕ => (n : ℚ)⁻¹)).symm
  have hsum : ∑ n ∈ Icc (a : ℕ) (b : ℕ), (n : ℚ)⁻¹ + ((d : ℕ) : ℚ)⁻¹ = 1 := by
    rw [← e]
    exact hd
  have hab' : (a : ℕ) < (b : ℕ) := (PNat.coe_lt_coe a b).2 hab
  have h6 := core a b d a.pos hab' hb2 d.pos hsum
  refine ⟨⟨bot_le, ?_⟩, ⟨bot_le, ?_⟩⟩
  · rw [← PNat.coe_le_coe]
    simpa using h6
  · rw [← PNat.coe_le_coe]
    have hb' : (b : ℕ) < 2 * (a : ℕ) := hb2
    simp only [PNat.val_ofNat]
    omega
