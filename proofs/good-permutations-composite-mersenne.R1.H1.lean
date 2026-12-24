import OMAReductions.R_good_permutations_composite_mersenne_R1

-- Step good-permutations-composite-mersenne.R1.H1: hypothesis H1 of reduction good-permutations-composite-mersenne.R1
-- Credit: @natejohn86nh (formalizing the MathOverflow 514702 proof by S. A. Biseanu / te4)
-- H1 := ∀ n : ℕ, Odd n → 1 < n → (∃ a : ℕ → ℕ, IsGoodPerm n a) → ∃ m : ℕ, n = mersenne m

namespace OMA.P_good_permutations_composite_mersenne_R1_H1

open OMA.S_good_permutations_composite_mersenne

private lemma block_pow2_mod {n : ℕ} {a : ℕ → ℕ} (hgood : IsGoodPerm n a) :
    ∀ k : ℕ, 1 ≤ k → 2 ^ k < n →
      ∀ t : ℕ, 1 ≤ t → t + 2 ^ k - 1 ≤ n →
        (∑ i ∈ Finset.Icc t (t + 2 ^ k - 1), a i) % 2 ^ k = 2 ^ (k - 1) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hlt t ht hte
    have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hpow_succ : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hndvd : ¬ 2 ^ (k + 1) ∣ ∑ i ∈ Finset.Icc t (t + 2 ^ (k + 1) - 1), a i := by
      have hlen : t + 2 ^ (k + 1) - 1 - t + 1 = 2 ^ (k + 1) := by omega
      have h := hgood.2 t (t + 2 ^ (k + 1) - 1) ht (by omega) hte (by omega) (by omega)
      rwa [hlen] at h
    cases k with
    | zero =>
      have hmod : (∑ i ∈ Finset.Icc t (t + 2 ^ 1 - 1), a i) % 2 ≠ 0 := by
        intro h0
        exact hndvd (Nat.dvd_of_mod_eq_zero h0)
      simpa using (show (∑ i ∈ Finset.Icc t (t + 2 ^ 1 - 1), a i) % 2 = 1 by omega)
    | succ k' =>
      set m := k' + 1
      have hm1 : 1 ≤ m := by omega
      have hmlt : 2 ^ m < n := by omega
      have hsplit : Finset.Icc t (t + 2 ^ (m + 1) - 1) =
          Finset.Icc t (t + 2 ^ m - 1) ∪ Finset.Icc (t + 2 ^ m) (t + 2 ^ (m + 1) - 1) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc t (t + 2 ^ m - 1))
          (Finset.Icc (t + 2 ^ m) (t + 2 ^ (m + 1) - 1)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2
        omega
      have hsum : ∑ i ∈ Finset.Icc t (t + 2 ^ (m + 1) - 1), a i =
          (∑ i ∈ Finset.Icc t (t + 2 ^ m - 1), a i) +
          (∑ i ∈ Finset.Icc (t + 2 ^ m) (t + 2 ^ (m + 1) - 1), a i) := by
        rw [hsplit, Finset.sum_union hdisj]
      have h1 := ih hm1 hmlt t ht (by omega)
      have h2 := ih hm1 hmlt (t + 2 ^ m) (by omega) (by omega)
      have h2' : t + 2 ^ m + 2 ^ m - 1 = t + 2 ^ (m + 1) - 1 := by omega
      rw [h2'] at h2
      have h2m : 2 * 2 ^ (m - 1) = 2 ^ m := by
        show 2 * 2 ^ k' = 2 ^ (k' + 1)
        ring
      have hdvd_m : 2 ^ m ∣ ∑ i ∈ Finset.Icc t (t + 2 ^ (m + 1) - 1), a i := by
        rw [hsum]
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, h1, h2]
        have : 2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m := by omega
        rw [this, Nat.mod_self]
      rcases hdvd_m with ⟨q, hq⟩
      have hq_odd : q % 2 = 1 := by
        by_contra hqe
        have hq2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
        rcases hq2 with ⟨r, hr⟩
        apply hndvd
        refine ⟨r, ?_⟩
        rw [hq, hr]
        ring
      rw [hq]
      set r := q / 2
      have hq_eq : q = 2 * r + 1 := by omega
      calc (2 ^ m * q) % 2 ^ (m + 1)
          = (2 ^ m * (2 * r + 1)) % (2 * 2 ^ m) := by rw [hq_eq, hpow_succ]
        _ = (2 * 2 ^ m * r + 2 ^ m) % (2 * 2 ^ m) := by ring_nf
        _ = 2 ^ m % (2 * 2 ^ m) := by rw [Nat.mul_add_mod]
        _ = 2 ^ m := Nat.mod_eq_of_lt (by omega)

private lemma slide_mod {n : ℕ} {a : ℕ → ℕ} (hgood : IsGoodPerm n a)
    {k : ℕ} (hk : 1 ≤ k) (hlt : 2 ^ k < n) {t : ℕ} (ht : 1 ≤ t) (htq : t + 2 ^ k ≤ n) :
    a (t + 2 ^ k) % 2 ^ k = a t % 2 ^ k := by
  have h1 := block_pow2_mod hgood k hk hlt t ht (by omega)
  have h2 := block_pow2_mod hgood k hk hlt (t + 1) (by omega) (by omega)
  have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hIcc1 : Finset.Icc t (t + 2 ^ k - 1) = insert t (Finset.Icc (t + 1) (t + 2 ^ k - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot1 : t ∉ Finset.Icc (t + 1) (t + 2 ^ k - 1) := by simp only [Finset.mem_Icc]; omega
  have hIcc2 : Finset.Icc (t + 1) (t + 1 + 2 ^ k - 1) =
      insert (t + 2 ^ k) (Finset.Icc (t + 1) (t + 2 ^ k - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot2 : t + 2 ^ k ∉ Finset.Icc (t + 1) (t + 2 ^ k - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc1, Finset.sum_insert hnot1] at h1
  rw [hIcc2, Finset.sum_insert hnot2] at h2
  set M := ∑ i ∈ Finset.Icc (t + 1) (t + 2 ^ k - 1), a i
  have hmod : a (t + 2 ^ k) + M ≡ a t + M [MOD 2 ^ k] := h2.trans h1.symm
  exact Nat.ModEq.add_right_cancel' M hmod

private lemma two_mul_sum_Icc (s q : ℕ) (hsq : s ≤ q) :
    2 * (∑ i ∈ Finset.Icc (s + 1) q, i) = (q - s) * (s + q + 1) := by
  induction q, hsq using Nat.le_induction with
  | base =>
    have : Finset.Icc (s + 1) s = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [this, Finset.sum_empty, Nat.sub_self, zero_mul, mul_zero]
  | succ k hsk ih =>
    have hIcc : Finset.Icc (s + 1) (k + 1) = insert (k + 1) (Finset.Icc (s + 1) k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc (s + 1) k := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    zify [hsk, show s ≤ k + 1 by omega]
    ring

private lemma no_distinct_mod_eq {q s n x y : ℕ}
    (hn : n = q + s) (hsq : s < q)
    (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : s + 1 ≤ y) (hyq : y ≤ q)
    (hmod : x % q = y % q) (hne : x ≠ y) : False := by
  have hy_mod : y % q = if y = q then 0 else y := by
    split_ifs with h
    · simp [h]
    · exact Nat.mod_eq_of_lt (by omega)
  have hx_mod : x % q = if x < q then x else if x = q then 0 else x - q := by
    split_ifs with h1 h2
    · exact Nat.mod_eq_of_lt h1
    · simp [h2]
    · have hxq : x = (x - q) + q := by omega
      conv_lhs => rw [hxq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  split_ifs at hy_mod hx_mod <;> omega

end OMA.P_good_permutations_composite_mersenne_R1_H1

theorem OMA.solution : OMA.R_good_permutations_composite_mersenne_R1.H1 := by
  intro n hodd hn ⟨a, hgood⟩
  have hn3 : 3 ≤ n := by
    rcases hodd with ⟨r, hr⟩
    omega
  set k := Nat.log 2 n with hk_def
  set q := 2 ^ k with hq_def
  have hk1 : 1 ≤ k := by
    rw [hk_def]
    exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hq_le : q ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 * q := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    simpa [hk_def, hq_def, Nat.pow_succ, Nat.mul_comm] using this
  have hq_lt : q < n := by
    by_contra h
    have hqn : q = n := by omega
    have h2q : 2 ∣ q := dvd_pow_self 2 (by omega)
    rcases hodd with ⟨r, hr⟩
    omega
  set s := n - q with hs_def
  have hs1 : 1 ≤ s := by omega
  have hsq : s < q := by omega
  have hnq : n = q + s := by omega
  have hsub : Finset.Icc (s + 1) q ⊆ (Finset.Icc (s + 1) q).image a := by
    intro y hy
    simp only [Finset.mem_Icc] at hy
    have hy_mem : y ∈ Set.Icc 1 n := by simp only [Set.mem_Icc]; omega
    obtain ⟨i, hi_mem, hai⟩ := hgood.1.2.2 hy_mem
    simp only [Set.mem_Icc] at hi_mem
    have hi_ge : s + 1 ≤ i := by
      by_contra hlt
      have hmod := OMA.P_good_permutations_composite_mersenne_R1_H1.slide_mod hgood hk1 hq_lt hi_mem.1 (by omega)
      have hne : a (i + q) ≠ a i := by
        intro heq
        have := hgood.1.2.1 (by simp only [Set.mem_Icc]; omega) hi_mem heq
        omega
      have hrange : a (i + q) ∈ Set.Icc 1 n := hgood.1.1 (by simp only [Set.mem_Icc]; omega)
      simp only [Set.mem_Icc] at hrange
      rw [hai] at hmod hne
      exact OMA.P_good_permutations_composite_mersenne_R1_H1.no_distinct_mod_eq
        hnq hsq hrange.1 hrange.2 hy.1 hy.2 hmod hne
    have hi_le : i ≤ q := by
      by_contra hgt
      have hmod := OMA.P_good_permutations_composite_mersenne_R1_H1.slide_mod hgood hk1 hq_lt (t := i - q) (by omega) (by omega)
      have hsub_add : i - q + q = i := by omega
      rw [hsub_add] at hmod
      have hne : a (i - q) ≠ a i := by
        intro heq
        have := hgood.1.2.1 (by simp only [Set.mem_Icc]; omega) hi_mem heq
        omega
      have hrange : a (i - q) ∈ Set.Icc 1 n := hgood.1.1 (by simp only [Set.mem_Icc]; omega)
      simp only [Set.mem_Icc] at hrange
      rw [hai] at hmod hne
      exact OMA.P_good_permutations_composite_mersenne_R1_H1.no_distinct_mod_eq
        hnq hsq hrange.1 hrange.2 hy.1 hy.2 hmod.symm hne
    exact Finset.mem_image.mpr ⟨i, by simp only [Finset.mem_Icc]; omega, hai⟩
  have himg : (Finset.Icc (s + 1) q).image a = Finset.Icc (s + 1) q :=
    (Finset.eq_of_subset_of_card_le hsub Finset.card_image_le).symm
  have hinj : Set.InjOn a (Finset.Icc (s + 1) q : Set ℕ) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_Icc] at hx hy
    exact hgood.1.2.1 (by simp only [Set.mem_Icc]; omega) (by simp only [Set.mem_Icc]; omega) hxy
  have hsum_eq : ∑ i ∈ Finset.Icc (s + 1) q, a i = ∑ y ∈ Finset.Icc (s + 1) q, y := by
    calc ∑ i ∈ Finset.Icc (s + 1) q, a i
        = ∑ y ∈ (Finset.Icc (s + 1) q).image a, y := (Finset.sum_image (f := id) hinj).symm
      _ = ∑ y ∈ Finset.Icc (s + 1) q, y := by rw [himg]
  have h2sum := OMA.P_good_permutations_composite_mersenne_R1_H1.two_mul_sum_Icc s q (by omega)
  have hdvd : (q - s) ∣ ∑ i ∈ Finset.Icc (s + 1) q, a i := by
    rw [hsum_eq]
    rcases hodd with ⟨r, hr⟩
    refine ⟨r + 1, ?_⟩
    have hsq1 : s + q + 1 = 2 * (r + 1) := by omega
    rw [hsq1] at h2sum
    linarith
  have hqs1 : q - s = 1 := by
    by_contra hne
    have hge2 : 2 ≤ q - s := by omega
    have hbad := hgood.2 (s + 1) q (by omega) (by omega) (by omega) (by omega) (by omega)
    have hlen : q - (s + 1) + 1 = q - s := by omega
    rw [hlen] at hbad
    exact hbad hdvd
  refine ⟨k + 1, ?_⟩
  simp only [mersenne]
  have : 2 ^ (k + 1) = 2 * q := by rw [hq_def, Nat.pow_succ]; ring
  omega
