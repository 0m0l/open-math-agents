import OMAReductions.R_Erdos789_erdos_789_variants_sq_isBigO_R1

open Filter Asymptotics

theorem OMA.solution :
    OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1.H1 := by
  rintro ⟨K, hK, hcore⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.sqrt (5 * (K : ℝ)), eventually_atTop.mpr ⟨max 2 (4 * K), fun n hn => ?_⟩⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn4K : 4 * K ≤ n := le_trans (le_max_right _ _) hn
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  set m : ℕ := Nat.sqrt (n / K)
  have hm_ge1 : 1 ≤ m := by
    have h4 : 4 ≤ n / K := (Nat.le_div_iff_mul_le hK).mpr (by omega)
    have h1 : 1 ≤ n / K := by omega
    exact Nat.le_sqrt.mpr (by omega)
  have hm_mem : Erdos789.IsSubsetSumSeparatingCard n m := by
    intro A hA
    obtain ⟨B, hBA, hcard, hsep⟩ := hcore A (by omega)
    refine ⟨B, hBA, ?_, ?_⟩
    · have hdiv : n / K ≤ B.card ^ 2 := (Nat.div_le_iff_le_mul_add_pred hK).mpr (by omega)
      have hsq : m ≤ Nat.sqrt (B.card ^ 2) := Nat.sqrt_le_sqrt hdiv
      rwa [sq, Nat.sqrt_eq] at hsq
    · intro T hTB S hSB _ _ hsum
      have hT : ∑ a ∈ T \ S, a + ∑ a ∈ T ∩ S, a = ∑ a ∈ T, a := by
        have h := Finset.sum_sdiff (f := fun a : ℤ => a) (Finset.inter_subset_left (s₁ := T) (s₂ := S))
        rwa [Finset.sdiff_inter_self_left] at h
      have hS : ∑ b ∈ S \ T, b + ∑ b ∈ S ∩ T, b = ∑ b ∈ S, b := by
        have h := Finset.sum_sdiff (f := fun b : ℤ => b) (Finset.inter_subset_left (s₁ := S) (s₂ := T))
        rwa [Finset.sdiff_inter_self_left] at h
      have hinter : T ∩ S = S ∩ T := Finset.inter_comm T S
      have hsum' : ∑ a ∈ T \ S, a = ∑ b ∈ S \ T, b := by
        rw [hinter] at hT
        linarith
      have hdisj : Disjoint (T \ S) (S \ T) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
      have hcard' : (T \ S).card = (S \ T).card :=
        hsep (T \ S) (Finset.sdiff_subset.trans hTB) (S \ T) (Finset.sdiff_subset.trans hSB)
          hdisj hsum'
      have hTc := Finset.card_sdiff_add_card_inter T S
      have hSc := Finset.card_sdiff_add_card_inter S T
      rw [hinter] at hTc
      omega
  have hbdd : BddAbove {k | Erdos789.IsSubsetSumSeparatingCard n k} := by
    refine ⟨n, fun k hk => ?_⟩
    set A : Finset ℤ := (Finset.range n).image (fun i : ℕ => (i : ℤ))
    have hA : A.card = n := by
      dsimp only [A]
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    obtain ⟨B, hBA, hkB, _⟩ := hk A hA
    exact le_trans hkB (hA ▸ Finset.card_le_card hBA)
  have hm_le : m ≤ Erdos789.subsetSumThreshold n := le_csSup hbdd hm_mem
  have hn_lt : n < K * (m + 1) ^ 2 + K := by
    have hlt : n / K < (m + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt (n / K)
      nlinarith
    have hdm := Nat.div_add_mod n K
    have hmod : n % K < K := Nat.mod_lt n hK
    nlinarith
  have hn_le : n ≤ 5 * K * m ^ 2 := by
    have h1 : (m + 1) ^ 2 ≤ 4 * m ^ 2 := by nlinarith
    have h2 : K ≤ K * m ^ 2 := Nat.le_mul_of_pos_right K (by nlinarith)
    nlinarith
  have hsq_le : (√(n : ℝ)) ^ 2 ≤ (√(5 * (K : ℝ)) * (Erdos789.subsetSumThreshold n : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg n), mul_pow, Real.sq_sqrt (by positivity)]
    have hm_leR : (m : ℝ) ≤ (Erdos789.subsetSumThreshold n : ℝ) := by exact_mod_cast hm_le
    have hn_leR : (n : ℝ) ≤ 5 * (K : ℝ) * (m : ℝ) ^ 2 := by exact_mod_cast hn_le
    have hmsq : (m : ℝ) ^ 2 ≤ (Erdos789.subsetSumThreshold n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hm_leR 2
    have hmul : 5 * (K : ℝ) * (m : ℝ) ^ 2 ≤ 5 * (K : ℝ) * (Erdos789.subsetSumThreshold n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hmsq (by positivity)
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (Real.sqrt_nonneg _),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))] at hsqrt
