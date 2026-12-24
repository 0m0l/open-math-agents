import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R2_H1_R1

open Real
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R2_H1_R1.H2 := by
  intro D hD A hblocks
  have hsum_erase : ∑ n ∈ A, Real.log (n : ℝ) ^ 3 / (n : ℝ) =
      ∑ n ∈ A.erase 0, Real.log (n : ℝ) ^ 3 / (n : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.erase_subset 0 A) fun n hn hne => ?_
    have hn0 : n = 0 := by
      by_contra h0
      exact hne (Finset.mem_erase.mpr ⟨h0, hn⟩)
    subst hn0
    simp
  let K := A.sup id + 1
  let B : ℕ → Finset ℕ := fun j => A ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))
  have hdisj : ((Finset.range K : Finset ℕ) : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ hij
    change Disjoint (B i) (B j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨_, hxi_lo, hxi_hi⟩ := by simpa [B] using hxi
    obtain ⟨_, hxj_lo, hxj_hi⟩ := by simpa [B] using hxj
    rcases lt_or_gt_of_ne hij with h | h
    · have hp : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) h
      omega
    · have hp : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h
      omega
  have heq : A.erase 0 = (Finset.range K).biUnion B := by
    ext n
    simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter,
      Finset.mem_Ico, B]
    constructor
    · rintro ⟨hn0, hnA⟩
      have hn_lt : n < 2 ^ K := by
        have hsup : n ≤ A.sup id := Finset.le_sup (f := id) hnA
        exact lt_of_le_of_lt hsup (lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self)
      let j := Nat.log 2 n
      have hj_lo : 2 ^ j ≤ n := Nat.pow_log_le_self 2 hn0
      have hj_hi : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) n
      have hjK : j < K :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hj_lo hn_lt)
      exact ⟨j, hjK, hnA, hj_lo, hj_hi⟩
    · rintro ⟨j, _, hnA, hj_lo, _⟩
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      exact ⟨by omega, hnA⟩
  have hblock_le : ∀ j ∈ Finset.range K,
      ∑ n ∈ B j, Real.log (n : ℝ) ^ 3 / (n : ℝ) ≤
        D * Real.log 2 ^ 3 * (1 / ((j : ℝ) + 1) ^ 2) := by
    intro j _
    have hterm : ∀ n ∈ B j,
        Real.log (n : ℝ) ^ 3 / (n : ℝ) ≤
          (((j : ℝ) + 1) * Real.log 2) ^ 3 / (2 : ℝ) ^ j := by
      intro n hn
      obtain ⟨_, hn_lo, hn_hi⟩ := by simpa [B] using hn
      have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn_lo
      have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hn1)
      have hlog_le : Real.log (n : ℝ) ≤ ((j : ℝ) + 1) * Real.log 2 := by
        have hle : (n : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast hn_hi.le
        calc
          Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (j + 1)) :=
            Real.log_le_log (by exact_mod_cast hn1) hle
          _ = ((j + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (j + 1)
          _ = ((j : ℝ) + 1) * Real.log 2 := by push_cast; ring
      have hnum : Real.log (n : ℝ) ^ 3 ≤ (((j : ℝ) + 1) * Real.log 2) ^ 3 :=
        pow_le_pow_left₀ hlog_nn hlog_le 3
      have hden : (2 : ℝ) ^ j ≤ (n : ℝ) := by exact_mod_cast hn_lo
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc
      ∑ n ∈ B j, Real.log (n : ℝ) ^ 3 / (n : ℝ)
          ≤ ∑ _n ∈ B j, (((j : ℝ) + 1) * Real.log 2) ^ 3 / (2 : ℝ) ^ j :=
        Finset.sum_le_sum hterm
      _ = ((B j).card : ℝ) * ((((j : ℝ) + 1) * Real.log 2) ^ 3 / (2 : ℝ) ^ j) := by simp
      _ ≤ (D * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 5) *
            ((((j : ℝ) + 1) * Real.log 2) ^ 3 / (2 : ℝ) ^ j) := by
          refine mul_le_mul_of_nonneg_right (hblocks j) ?_
          positivity
      _ = D * Real.log 2 ^ 3 * (1 / ((j : ℝ) + 1) ^ 2) := by
          have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
          have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
          field_simp [hj1, h2j]
  have hsummable : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) := by
    have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (2 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    have hfun : (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) =
        (fun n : ℕ => 1 / (n : ℝ) ^ (2 : ℝ)) ∘ Nat.succ := by
      ext j
      simp [Function.comp, Nat.succ_eq_add_one, Real.rpow_two]
    rw [hfun]
    exact hs.comp_injective Nat.succ_injective
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc
    ∑ n ∈ A, Real.log (n : ℝ) ^ 3 / (n : ℝ)
        = ∑ n ∈ A.erase 0, Real.log (n : ℝ) ^ 3 / (n : ℝ) := hsum_erase
    _ = ∑ j ∈ Finset.range K, ∑ n ∈ B j, Real.log (n : ℝ) ^ 3 / (n : ℝ) := by
        rw [heq, Finset.sum_biUnion hdisj]
    _ ≤ ∑ j ∈ Finset.range K, D * Real.log 2 ^ 3 * (1 / ((j : ℝ) + 1) ^ 2) :=
        Finset.sum_le_sum hblock_le
    _ = D * Real.log 2 ^ 3 * ∑ j ∈ Finset.range K, 1 / ((j : ℝ) + 1) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ D * Real.log 2 ^ 3 * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hsummable.sum_le_tsum (Finset.range K) (fun j _ => by positivity)
