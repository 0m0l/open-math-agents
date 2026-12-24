import OMAReductions.R_good_permutations_composite_mersenne_R1

-- Step good-permutations-composite-mersenne.R1.H2: hypothesis H2 of reduction good-permutations-composite-mersenne.R1
-- Credit: @natejohn86nh
-- H2 := ∀ m : ℕ, (mersenne m).Prime → ∃ a : ℕ → ℕ, IsGoodPerm (mersenne m) a

namespace OMA.P_good_permutations_composite_mersenne_R1_H2

open OMA.S_good_permutations_composite_mersenne

private def perm (p i : ℕ) : ℕ :=
  if i = 1 then 1
  else if i % 2 = 0 then p + 1 - i
  else p + 3 - i

private lemma perm_bijOn {p : ℕ} (hp3 : 3 ≤ p) (hodd : p % 2 = 1) :
    Set.BijOn (perm p) (Set.Icc 1 p) (Set.Icc 1 p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    simp only [Set.mem_Icc] at hi ⊢
    unfold perm
    split_ifs <;> omega
  · intro i hi j hj hij
    simp only [Set.mem_Icc] at hi hj
    unfold perm at hij
    split_ifs at hij <;> omega
  · intro y hy
    simp only [Set.mem_Icc] at hy
    by_cases hy1 : y = 1
    · refine ⟨1, by simp only [Set.mem_Icc]; omega, ?_⟩
      simp [perm, hy1]
    · by_cases hy2 : y % 2 = 0
      · refine ⟨p + 1 - y, by simp only [Set.mem_Icc]; omega, ?_⟩
        unfold perm
        have h1 : p + 1 - y ≠ 1 := by omega
        have h2 : (p + 1 - y) % 2 = 0 := by omega
        simp [h1, h2]
        omega
      · refine ⟨p + 3 - y, by simp only [Set.mem_Icc]; omega, ?_⟩
        unfold perm
        have h1 : p + 3 - y ≠ 1 := by omega
        have h2 : ¬ (p + 3 - y) % 2 = 0 := by omega
        simp [h1, h2]
        omega

private lemma two_mul_sum_ge_two {p s e : ℕ} (hs : 2 ≤ s) (hse : s ≤ e) (he : e ≤ p) :
    2 * (∑ i ∈ Finset.Icc s e, (perm p i : ℤ)) =
      ((e - s + 1 : ℕ) : ℤ) * (2 * (p : ℤ) + 4 - (s : ℤ) - (e : ℤ)) -
        if (e - s + 1) % 2 = 0 then 0 else if s % 2 = 0 then 2 else -2 := by
  induction e, hse using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have h1 : s ≠ 1 := by omega
    unfold perm
    by_cases hs2 : s % 2 = 0
    · simp only [h1, hs2, ↓reduceIte, Nat.sub_self, zero_add, Nat.one_mod,
        one_ne_zero]
      have : ((p + 1 - s : ℕ) : ℤ) = (p : ℤ) + 1 - (s : ℤ) := by omega
      rw [this]
      ring
    · simp only [h1, hs2, ↓reduceIte, Nat.sub_self, zero_add, Nat.one_mod,
        one_ne_zero]
      have : ((p + 3 - s : ℕ) : ℤ) = (p : ℤ) + 3 - (s : ℤ) := by omega
      rw [this]
      ring
  | succ k hsk ih =>
    have hk : k ≤ p := by omega
    have hIcc : Finset.Icc s (k + 1) = insert (k + 1) (Finset.Icc s k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc s k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem, mul_add, ih hk]
    have h1 : k + 1 ≠ 1 := by omega
    have hlen1 : ((k + 1 - s + 1 : ℕ) : ℤ) = ((k - s + 1 : ℕ) : ℤ) + 1 := by omega
    have hlen0 : ((k - s + 1 : ℕ) : ℤ) = (k : ℤ) - (s : ℤ) + 1 := by omega
    unfold perm
    by_cases hp1 : (k - s + 1) % 2 = 0
    · have hp2 : ¬ (k + 1 - s + 1) % 2 = 0 := by omega
      by_cases hs2 : s % 2 = 0
      · have hk2 : (k + 1) % 2 = 0 := by omega
        simp only [h1, hk2, hp1, hp2, hs2, ↓reduceIte]
        have hcast : ((p + 1 - (k + 1) : ℕ) : ℤ) = (p : ℤ) + 1 - ((k : ℤ) + 1) := by omega
        rw [hcast, hlen1, hlen0]
        push_cast
        ring
      · have hk2 : ¬ (k + 1) % 2 = 0 := by omega
        simp only [h1, hk2, hp1, hp2, hs2, ↓reduceIte]
        have hcast : ((p + 3 - (k + 1) : ℕ) : ℤ) = (p : ℤ) + 3 - ((k : ℤ) + 1) := by omega
        rw [hcast, hlen1, hlen0]
        push_cast
        ring
    · have hp2 : (k + 1 - s + 1) % 2 = 0 := by omega
      by_cases hs2 : s % 2 = 0
      · have hk2 : ¬ (k + 1) % 2 = 0 := by omega
        simp only [h1, hk2, hp1, hp2, hs2, ↓reduceIte]
        have hcast : ((p + 3 - (k + 1) : ℕ) : ℤ) = (p : ℤ) + 3 - ((k : ℤ) + 1) := by omega
        rw [hcast, hlen1, hlen0]
        push_cast
        ring
      · have hk2 : (k + 1) % 2 = 0 := by omega
        simp only [h1, hk2, hp1, hp2, hs2, ↓reduceIte]
        have hcast : ((p + 1 - (k + 1) : ℕ) : ℤ) = (p : ℤ) + 1 - ((k : ℤ) + 1) := by omega
        rw [hcast, hlen1, hlen0]
        push_cast
        ring

end OMA.P_good_permutations_composite_mersenne_R1_H2

theorem OMA.solution : OMA.R_good_permutations_composite_mersenne_R1.H2 := by
  intro m hprime
  have hm2 : 2 ≤ m := by
    by_contra hm
    interval_cases m <;> norm_num [mersenne] at hprime
  set p := mersenne m with hp_def
  have hp_eq : p + 1 = 2 ^ m := by
    have h2 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    simp [p, mersenne]
    omega
  have hp3 : 3 ≤ p := by
    have : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
    omega
  have hp_odd : p % 2 = 1 := by
    have h2m : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    omega
  refine ⟨OMA.P_good_permutations_composite_mersenne_R1_H2.perm p,
    OMA.P_good_permutations_composite_mersenne_R1_H2.perm_bijOn hp3 hp_odd, ?_⟩
  intro s e hs hse he hlen2 hlenp hdvd
  set L := e - s + 1 with hL_def
  set S := ∑ i ∈ Finset.Icc s e, OMA.P_good_permutations_composite_mersenne_R1_H2.perm p i with hS_def
  have hS_int : (S : ℤ) = ∑ i ∈ Finset.Icc s e, (OMA.P_good_permutations_composite_mersenne_R1_H2.perm p i : ℤ) := by
    simp [S]
  rcases hdvd with ⟨q, hq⟩
  by_cases hs1 : s = 1
  · subst hs1
    have heL : e = L := by omega
    have hIcc : Finset.Icc 1 e = insert 1 (Finset.Icc 2 e) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1not : 1 ∉ Finset.Icc 2 e := by simp only [Finset.mem_Icc]; omega
    have hsum1 : (S : ℤ) = 1 + ∑ i ∈ Finset.Icc 2 e, (OMA.P_good_permutations_composite_mersenne_R1_H2.perm p i : ℤ) := by
      rw [hS_int, hIcc, Finset.sum_insert h1not]
      simp [OMA.P_good_permutations_composite_mersenne_R1_H2.perm]
    have hform := OMA.P_good_permutations_composite_mersenne_R1_H2.two_mul_sum_ge_two
      (p := p) (s := 2) (e := e) (by omega) (by omega) he
    by_cases hL2 : L % 2 = 0
    · have hpar : ¬ (e - 2 + 1) % 2 = 0 := by omega
      simp only [hpar, ↓reduceIte] at hform
      have h2S : 2 * (S : ℤ) = ((L - 1 : ℕ) : ℤ) * ((2 ^ (m + 1) - L : ℕ) : ℤ) := by
        have h1 : ((e - 2 + 1 : ℕ) : ℤ) = ((L - 1 : ℕ) : ℤ) := by omega
        have h2 : (2 * (p : ℤ) + 4 - (2 : ℕ) - (e : ℤ)) = ((2 ^ (m + 1) - L : ℕ) : ℤ) := by
          have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          omega
        rw [h1, h2] at hform
        linarith
      have h2S_nat : 2 * S = (L - 1) * (2 ^ (m + 1) - L) := by
        exact_mod_cast h2S
      have h2L_dvd : 2 * L ∣ (L - 1) * (2 ^ (m + 1) - L) := by
        refine ⟨q, ?_⟩
        calc (L - 1) * (2 ^ (m + 1) - L) = 2 * S := h2S_nat.symm
          _ = 2 * (L * q) := by rw [hq]
          _ = 2 * L * q := by ring
      have hcop : Nat.Coprime (2 * L) (L - 1) := by
        apply Nat.Coprime.mul_left
        · rw [Nat.coprime_two_left]
          exact Nat.odd_iff.mpr (by omega)
        · have : L = (L - 1) + 1 := by omega
          rw [this]
          exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
      have h2L_dvd' : 2 * L ∣ 2 ^ (m + 1) - L := hcop.dvd_of_dvd_mul_left h2L_dvd
      rcases h2L_dvd' with ⟨t, ht⟩
      have h2pow : 2 ^ (m + 1) = L * (2 * t + 1) := by
        have hle : L ≤ 2 ^ (m + 1) := by
          have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          omega
        have hsub : 2 ^ (m + 1) - L + L = 2 ^ (m + 1) := Nat.sub_add_cancel hle
        linarith
      have hodd_dvd : 2 * t + 1 ∣ 2 ^ (m + 1) := ⟨L, by linarith⟩
      have hcop_pow : Nat.Coprime (2 * t + 1) (2 ^ (m + 1)) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_two_right]
        exact Nat.odd_iff.mpr (by omega)
      have ht0 : 2 * t + 1 = 1 := Nat.eq_one_of_dvd_coprimes hcop_pow dvd_rfl hodd_dvd
      rw [ht0, mul_one] at h2pow
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    · have hpar : (e - 2 + 1) % 2 = 0 := by omega
      simp only [hpar, ↓reduceIte] at hform
      have h2S : 2 * (S : ℤ) + 2 * (p : ℤ) = (L : ℤ) * (2 * (p : ℤ) + 3 - (L : ℤ)) := by
        have h1 : ((e - 2 + 1 : ℕ) : ℤ) = (L : ℤ) - 1 := by omega
        have h2 : (e : ℤ) = (L : ℤ) := by omega
        rw [h1, h2] at hform
        norm_num at hform
        linarith
      have hLdvd2p : (L : ℤ) ∣ 2 * (p : ℤ) := by
        refine ⟨(2 * (p : ℤ) + 3 - (L : ℤ)) - 2 * (q : ℤ), ?_⟩
        have hq' : (S : ℤ) = (L : ℤ) * (q : ℤ) := by exact_mod_cast hq
        linarith
      have hLdvd2p_nat : L ∣ 2 * p := by exact_mod_cast hLdvd2p
      have hcop2 : Nat.Coprime L 2 := by
        rw [Nat.coprime_two_right]
        exact Nat.odd_iff.mpr (by omega)
      have hLdvd_p : L ∣ p := hcop2.dvd_of_dvd_mul_left hLdvd2p_nat
      rcases hprime.eq_one_or_self_of_dvd L hLdvd_p with hL1 | hLp <;> omega
  · have hs2 : 2 ≤ s := by omega
    have hform := OMA.P_good_permutations_composite_mersenne_R1_H2.two_mul_sum_ge_two
      (p := p) hs2 hse he
    have hq' : (S : ℤ) = (L : ℤ) * (q : ℤ) := by exact_mod_cast hq
    rw [← hS_int, hq', ← hL_def] at hform
    by_cases hL2 : L % 2 = 0
    · simp only [hL2, ↓reduceIte] at hform
      have hEq : (L : ℤ) * (2 * (q : ℤ) - (2 * (p : ℤ) + 4 - (s : ℤ) - (e : ℤ))) = 0 := by
        linarith
      have hLne : (L : ℤ) ≠ 0 := by omega
      have hzero : 2 * (q : ℤ) = 2 * (p : ℤ) + 4 - (s : ℤ) - (e : ℤ) := by
        rcases mul_eq_zero.mp hEq with h | h
        · exact (hLne h).elim
        · linarith
      omega
    · simp only [hL2, ↓reduceIte] at hform
      by_cases hs_even : s % 2 = 0
      · simp only [hs_even, ↓reduceIte] at hform
        have hLdvd2 : (L : ℤ) ∣ 2 := by
          refine ⟨(2 * (p : ℤ) + 4 - (s : ℤ) - (e : ℤ)) - 2 * (q : ℤ), ?_⟩
          linarith
        have hLdvd2_nat : L ∣ 2 := by exact_mod_cast hLdvd2
        have hLle2 : L ≤ 2 := Nat.le_of_dvd (by norm_num) hLdvd2_nat
        omega
      · simp only [hs_even, ↓reduceIte] at hform
        have hLdvd2 : (L : ℤ) ∣ 2 := by
          refine ⟨2 * (q : ℤ) - (2 * (p : ℤ) + 4 - (s : ℤ) - (e : ℤ)), ?_⟩
          linarith
        have hLdvd2_nat : L ∣ 2 := by exact_mod_cast hLdvd2
        have hLle2 : L ≤ 2 := Nat.le_of_dvd (by norm_num) hLdvd2_nat
        omega
