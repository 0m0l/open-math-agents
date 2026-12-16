import FormalConjectures.ErdosProblems.«39»

/-!
# Reduction of Erdős Problem 39 via Countable Exponents and `B_2[2]` Purification

Reduces `Erdos39.erdos_39` to a `B_2[2]` set construction and Sidon purification on the countable
exponent sequence `1/2 - 1/(m+3)`, proving unconditionally both the Archimedean reduction from all
`ε > 0` and automatic infinitude from the `N^(1/4)` growth bound.
-/

namespace OMA.R_Erdos39_erdos_39_R7

open Filter

private lemma infinite_of_quarter_isBigO {A : Set ℕ}
    (hO : (fun N : ℕ => (N : ℝ) ^ (1 / 4 : ℝ)) =O[atTop]
      fun N : ℕ => (((Set.Icc 1 N) ∩ A).ncard : ℝ)) :
    A.Infinite := by
  intro hfin
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC
  have hC0 : 0 ≤ C := by
    have h := hN₀ (max N₀ 1) (le_max_left _ _)
    have hpos : (0 : ℝ) ≤ ‖((max N₀ 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)‖ := norm_nonneg _
    have hnn : (0 : ℝ) ≤ ‖(((Set.Icc 1 (max N₀ 1) ∩ A).ncard : ℝ))‖ := norm_nonneg _
    by_contra hneg
    push Not at hneg
    have h1 : (0 : ℝ) < ((max N₀ 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
      apply Real.rpow_pos_of_pos
      exact_mod_cast (show 0 < max N₀ 1 by omega)
    have h2 : 0 < ‖((max N₀ 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)‖ := by
      rw [Real.norm_of_nonneg h1.le]; exact h1
    nlinarith
  have hbound : ∀ N ≥ N₀, (N : ℝ) ^ (1 / 4 : ℝ) ≤ C * (A.ncard : ℝ) := by
    intro N hN
    have h := hN₀ N hN
    have hsub : (Set.Icc 1 N ∩ A).ncard ≤ A.ncard := Set.ncard_le_ncard Set.inter_subset_right hfin
    have hsubR : ((Set.Icc 1 N ∩ A).ncard : ℝ) ≤ (A.ncard : ℝ) := by exact_mod_cast hsub
    have hnn1 : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hnn2 : (0 : ℝ) ≤ ((Set.Icc 1 N ∩ A).ncard : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2] at h
    exact h.trans (mul_le_mul_of_nonneg_left hsubR hC0)
  have htend : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htend.eventually_gt_atTop (C * (A.ncard : ℝ)))
  have hlt := hN₁ (max N₀ N₁) (le_max_right _ _)
  have hle := hbound (max N₀ N₁) (le_max_left _ _)
  linarith

private lemma isBigO_of_countable_eps {A : Set ℕ}
    (hcount : ∀ m : ℕ, (fun N : ℕ => (N : ℝ) ^ (1 / 2 - 1 / ((m : ℝ) + 3))) =O[atTop]
      fun N : ℕ => (((Set.Icc 1 N) ∩ A).ncard : ℝ)) :
    ∀ ε > (0 : ℝ),
      (fun N : ℕ => (N : ℝ) ^ (1 / 2 - ε)) =O[atTop]
        fun N : ℕ => (((Set.Icc 1 N) ∩ A).ncard : ℝ) := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have hm3 : (1 : ℝ) / ((m : ℝ) + 3) < ε := by
    have hle : (1 : ℝ) / ((m : ℝ) + 3) ≤ 1 / ((m : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    exact hle.trans_lt hm
  have hmono : (fun N : ℕ => (N : ℝ) ^ (1 / 2 - ε)) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (1 / 2 - 1 / ((m : ℝ) + 3))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hnn1 : 0 ≤ (N : ℝ) ^ (1 / 2 - ε) := Real.rpow_nonneg (by linarith) _
    have hnn2 : 0 ≤ (N : ℝ) ^ (1 / 2 - 1 / ((m : ℝ) + 3)) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2, one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  exact hmono.trans (hcount m)

/-- Existence of a set `S ⊆ ℕ` with pairwise sum multiplicity at most `2` (`B_2[2]` set) achieving
the countable near-square-root counting bounds `N^(1/2 - 1/(m+3)) = O(|S ∩ [1, N]|)`. -/
def H1 : Prop :=
  ∃ S : Set ℕ,
    (∀ s : ℕ, {p : ℕ × ℕ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = s}.ncard ≤ 2) ∧
    ∀ m : ℕ, (fun N : ℕ => (N : ℝ) ^ (1 / 2 - 1 / ((m : ℝ) + 3))) =O[atTop]
      fun N : ℕ => (((Set.Icc 1 N) ∩ S).ncard : ℝ)

/-- Sidon purification: every `B_2[2]` set satisfying the countable near-square-root lower bounds
contains a genuine Sidon subset `A ⊆ S` preserving the same countable bounds. -/
def H2 : Prop :=
  ∀ S : Set ℕ,
    (∀ s : ℕ, {p : ℕ × ℕ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = s}.ncard ≤ 2) →
    (∀ m : ℕ, (fun N : ℕ => (N : ℝ) ^ (1 / 2 - 1 / ((m : ℝ) + 3))) =O[atTop]
      fun N : ℕ => (((Set.Icc 1 N) ∩ S).ncard : ℝ)) →
    ∃ A : Set ℕ, A ⊆ S ∧ IsSidon A ∧
      ∀ m : ℕ, (fun N : ℕ => (N : ℝ) ^ (1 / 2 - 1 / ((m : ℝ) + 3))) =O[atTop]
        fun N : ℕ => (((Set.Icc 1 N) ∩ A).ncard : ℝ)

theorem main : H1 → H2 → type_of% @Erdos39.erdos_39 := by
  intro hB2 hPurify
  obtain ⟨S, hS2, hScnt⟩ := hB2
  obtain ⟨A, _, hASidon, hAcnt⟩ := hPurify S hS2 hScnt
  have hO14 : (fun N : ℕ => (N : ℝ) ^ (1 / 4 : ℝ)) =O[atTop]
      fun N : ℕ => (((Set.Icc 1 N) ∩ A).ncard : ℝ) := by
    have h1 := hAcnt 1
    have hexp : (1 / 2 - 1 / ((1 : ℕ) + 3 : ℝ) : ℝ) = (1 / 4 : ℝ) := by norm_num
    simpa only [hexp] using h1
  exact ⟨A, infinite_of_quarter_isBigO hO14, hASidon, isBigO_of_countable_eps hAcnt⟩

end OMA.R_Erdos39_erdos_39_R7
