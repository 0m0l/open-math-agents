import OMAReductions.R_Erdos10_erdos_10_variants_gallagher_R3
import Mathlib

/-!
# Gallagher's variance bound and lower density

Each odd integer with no representation contributes the square of the centering term
to the variance. Each represented odd integer covers both itself and its successor,
since the successor can use one additional summand `2 ^ 0`.
-/

open Finset Filter Erdos10

namespace OMA.R_Erdos10_erdos_10_variants_gallagher_R3

private def representations (k N n : ℕ) : Finset (ℕ × (Fin k → ℕ)) :=
  ((range (n + 1) ×ˢ Fintype.piFinset (fun _ : Fin k => Icc 1 (Nat.log 2 N))).filter
    (fun x => x.1.Prime ∧ n = x.1 + ∑ i : Fin k, 2 ^ (x.2 i)))

private def badOdds (k N : ℕ) : Finset ℕ :=
  ((range (N + 1)).filter Odd).filter (fun n => representations k N n = ∅)

private noncomputable def center (k N : ℕ) : ℝ :=
  2 * (Nat.log 2 N : ℝ) ^ k / Real.log (N : ℝ)

private noncomputable def varianceCoeff (k : ℕ) (C : ℝ) : ℝ :=
  C * (Real.log (2 * (k : ℝ))) ^ 2 / (k : ℝ)

private lemma covered_of_representation {k N n : ℕ} (h : (representations k N n).Nonempty) :
    n ∈ sumPrimeAndTwoPows (k + 1) ∧ n + 1 ∈ sumPrimeAndTwoPows (k + 1) := by
  obtain ⟨⟨p, v⟩, hpv⟩ := h
  unfold representations at hpv
  obtain ⟨hp, heq⟩ := (mem_filter.mp hpv).2
  change n = p + ∑ i : Fin k, 2 ^ v i at heq
  let exponents : Multiset ℕ := (univ : Finset (Fin k)).val.map v
  have hcard : exponents.card = k := by simp [exponents]
  have hsum : (exponents.map (2 ^ ·)).sum = ∑ i : Fin k, 2 ^ v i := by
    simp [exponents, Finset.sum, Function.comp_def]
  constructor
  · exact ⟨p, exponents, hp, by omega, by rw [hsum, ← heq]⟩
  · refine ⟨p, 0 ::ₘ exponents, hp, by simp [hcard], ?_⟩
    simp only [Multiset.map_cons, Multiset.sum_cons, pow_zero, hsum]
    omega

private lemma count_covered (k N : ℕ) :
    N ≤ (sumPrimeAndTwoPows (k + 1) ∩ Set.Iio N).ncard + (2 * (badOdds k N).card + 1) := by
  classical
  let S := sumPrimeAndTwoPows (k + 1)
  let good := (range N).filter (fun n => n ∈ S)
  let missing := (range N).filter (fun n => n ∉ S)
  let B := badOdds k N
  have hpartition : good.card + missing.card = N := by
    simpa only [good, missing, card_range] using
      (card_filter_add_card_filter_not (s := range N) (fun n => n ∈ S))
  have hgood : good.card = (S ∩ Set.Iio N).ncard := by
    have hset : (good : Set ℕ) = S ∩ Set.Iio N := by
      ext n
      simp [good, and_comm]
    rw [← hset, Set.ncard_coe_finset]
  have hbad {m : ℕ} (hm : m < N) (ho : Odd m) (h : m ∉ S ∨ m + 1 ∉ S) : m ∈ B := by
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), ho⟩, ?_⟩
    by_contra hne
    have hcovered := covered_of_representation (nonempty_iff_ne_empty.mpr hne)
    exact h.elim (fun h => h hcovered.1) (fun h => h hcovered.2)
  have hsubset : missing ⊆ insert 0 (B ∪ B.image Nat.succ) := by
    intro n hn
    obtain ⟨hnN, hmiss⟩ := mem_filter.mp hn
    have hnN' := mem_range.mp hnN
    rcases n with _ | n
    · exact mem_insert_self _ _
    · apply mem_insert_of_mem
      by_cases ho : Odd (n + 1)
      · exact mem_union_left _ (hbad hnN' ho (Or.inl hmiss))
      · have hnodd : Odd n := by simpa [Nat.odd_add_one] using ho
        exact mem_union_right _ (mem_image.mpr ⟨n, hbad (by omega) hnodd (Or.inr hmiss), rfl⟩)
  have hmissing : missing.card ≤ 2 * B.card + 1 := calc
    _ ≤ (insert 0 (B ∪ B.image Nat.succ)).card := card_le_card hsubset
    _ ≤ (B ∪ B.image Nat.succ).card + 1 := card_insert_le _ _
    _ ≤ 2 * B.card + 1 := by
      have hUnion := card_union_le B (B.image Nat.succ)
      have hImage : (B.image Nat.succ).card ≤ B.card := card_image_le
      omega
  change N ≤ (S ∩ Set.Iio N).ncard + (2 * B.card + 1)
  omega

private lemma badOdds_bound {k N : ℕ} {C : ℝ} (hk : 1 ≤ k) (hN : 2 ≤ N)
    (hvariance : (∑ n ∈ (range (N + 1)).filter Odd,
        ((representations k N n).card - center k N) ^ 2) ≤
      varianceCoeff k C * (N : ℝ) * (Nat.log 2 N : ℝ) ^ (2 * k - 2)) :
    ((badOdds k N).card : ℝ) ≤ varianceCoeff k C * (Real.log 2) ^ 2 * (N : ℝ) := by
  let L : ℝ := Nat.log 2 N
  let P := L ^ (k - 1)
  have hL : 1 ≤ L := by
    change (1 : ℝ) ≤ (Nat.log 2 N : ℝ)
    exact_mod_cast (show 1 ≤ Nat.log 2 N from Nat.log_pos (by decide : 1 < 2) hN)
  have hP : 0 < P := pow_pos (by linarith) _
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNpow : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 N + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have hlog_bound : Real.log (N : ℝ) ≤ 2 * L * Real.log 2 := calc
    _ ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 N + 1)) := Real.log_le_log (by linarith) hNpow
    _ = (L + 1) * Real.log 2 := by rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hlog2.le
  have hkpow : L ^ k = P * L := by
    dsimp [P]
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hpower : L ^ (2 * k - 2) = P ^ 2 := by
    rw [show 2 * k - 2 = (k - 1) * 2 by omega, pow_mul]
  have hcenter : P / Real.log 2 ≤ center k N := by
    change P / Real.log 2 ≤ 2 * L ^ k / Real.log (N : ℝ)
    apply (div_le_div_iff₀ hlog2 hlogN).2
    rw [hkpow]
    calc
      _ ≤ P * (2 * L * Real.log 2) := mul_le_mul_of_nonneg_left hlog_bound hP.le
      _ = _ := by ring
  have hweight : 0 < (P / Real.log 2) ^ 2 := by positivity
  have hsum : ((badOdds k N).card : ℝ) * (P / Real.log 2) ^ 2 ≤
      ∑ n ∈ (range (N + 1)).filter Odd, ((representations k N n).card - center k N) ^ 2 := calc
    _ = ∑ _n ∈ badOdds k N, (P / Real.log 2) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ badOdds k N, ((representations k N n).card - center k N) ^ 2 := by
      apply sum_le_sum
      intro n hn
      have hnzero : representations k N n = ∅ := (mem_filter.mp hn).2
      simpa only [hnzero, card_empty, Nat.cast_zero, zero_sub, neg_sq] using
        (pow_le_pow_left₀ (by positivity) hcenter 2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  apply (mul_le_mul_iff_of_pos_right hweight).mp
  calc
    _ ≤ varianceCoeff k C * (N : ℝ) * L ^ (2 * k - 2) := hsum.trans hvariance
    _ = _ := by
      rw [hpower, div_pow]
      field_simp

end OMA.R_Erdos10_erdos_10_variants_gallagher_R3

open OMA.R_Erdos10_erdos_10_variants_gallagher_R3 in
theorem OMA.solution : OMA.R_Erdos10_erdos_10_variants_gallagher_R3.H2 := by
  intro k C hk _hC hvariance ε hε hbound
  let D := varianceCoeff k C * (Real.log 2) ^ 2
  have hD : 8 * D ≤ ε := by
    convert hbound using 1
    unfold D varianceCoeff
    ring
  rw [Set.lowerDensity]
  apply le_liminf_of_le (isCoboundedUnder_ge_of_le _ (fun N => Set.partialDensity_le_one _ _ N))
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  filter_upwards [hvariance, eventually_ge_atTop (2 : ℕ), eventually_ge_atTop M] with N hv hN hNM
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNMreal : (M : ℝ) ≤ N := by exact_mod_cast hNM
  have hlarge : 2 ≤ ε * (N : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hε).mp (hM.le.trans hNMreal)
  have hbad : ((badOdds k N).card : ℝ) ≤ D * (N : ℝ) := badOdds_bound hk hN hv
  have hmissing : 2 * ((badOdds k N).card : ℝ) + 1 ≤ ε * (N : ℝ) := by
    nlinarith only [hlarge, hbad, mul_le_mul_of_nonneg_right hD hNpos.le]
  have hcovered : (N : ℝ) ≤ ((sumPrimeAndTwoPows (k + 1) ∩ Set.Iio N).ncard : ℝ) +
      (2 * ((badOdds k N).card : ℝ) + 1) := by
    exact_mod_cast count_covered k N
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
  apply (le_div_iff₀ hNpos).2
  nlinarith only [hcovered, hmissing]
