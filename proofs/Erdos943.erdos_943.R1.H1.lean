import OMAReductions.R_Erdos943_erdos_943_R1

-- Credit: @Oceanswave
/-! `Nat.findGreatest` `=o[atTop] 1` synthesis and `sumRep Powerful n` unpacking
(`Erdos943.erdos_943.R1.H1`). -/

open AdditiveCombinatorics Nat Filter
open scoped Classical

private lemma powerful_iff_forall (m : ℕ) :
    m.Powerful ↔ ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m := by
  unfold Nat.Powerful Nat.Full
  constructor
  · intro h p hp hpm
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact dvd_zero _
    · exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩)
  · intro h p hp
    have ⟨hp_prime, hpm, _⟩ := Nat.mem_primeFactors.mp hp
    exact h p hp_prime hpm

private lemma sumRep_powerful_eq_card (n : ℕ) :
    sumRep Powerful n =
    ((Finset.range (n + 1)).filter fun x =>
      (∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x) ∧
      (∀ p : ℕ, p.Prime → p ∣ (n - x) → p ^ 2 ∣ (n - x))).card := by
  unfold sumRep sumConv
  rw [Finset.card_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Set.indicatorOne, Set.indicator, mul_ite, mul_one, mul_zero]
  have h1 := powerful_iff_forall x
  have h2 := powerful_iff_forall (n - x)
  split_ifs <;> tauto

theorem OMA.solution : OMA.R_Erdos943_erdos_943_R1.H1 := by
  intro h2
  let P : ℕ → ℕ → Prop := fun n k => 1 ≤ k ∧ (sumRep Powerful n) ^ k ≤ n
  let m : ℕ → ℕ := fun n => Nat.findGreatest (P n) n
  let o : ℕ → ℝ := fun n => if m n = 0 then 1 else 1 / (m n : ℝ)
  have hm_ge : ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → k ≤ m n := by
    intro k hk
    obtain ⟨N, hN⟩ := h2 k hk
    refine ⟨max N k, fun n hn => ?_⟩
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hnk : k ≤ n := (le_max_right _ _).trans hn
    refine Nat.le_findGreatest hnk ⟨hk, ?_⟩
    rw [sumRep_powerful_eq_card]
    exact hN n hnN
  refine ⟨o, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
    have hk1 : 1 ≤ k := by
      have h1 : (0 : ℝ) < 1 / c := by positivity
      have h2' : (0 : ℝ) < (k : ℝ) := h1.trans hk
      have : 0 < k := by exact_mod_cast h2'
      omega
    obtain ⟨N, hN⟩ := hm_ge k hk1
    rw [eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have hmn_ge : k ≤ m n := hN n hn
    have hmn_ne : m n ≠ 0 := by omega
    have hmn_pos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast (by omega : 0 < m n)
    have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have ho_eq : o n = 1 / (m n : ℝ) := by dsimp only [o]; rw [if_neg hmn_ne]
    rw [ho_eq, Pi.one_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), mul_one]
    have h1 : 1 / (m n : ℝ) ≤ 1 / (k : ℝ) :=
      one_div_le_one_div_of_le hk_r (by exact_mod_cast hmn_ge)
    have h2' : 1 / (k : ℝ) ≤ c := by
      rw [div_le_iff₀ hk_r]
      have := (div_lt_iff₀ hc).mp hk
      linarith
    exact h1.trans h2'
  · obtain ⟨N, hN⟩ := hm_ge 1 le_rfl
    rw [eventually_atTop]
    refine ⟨max N 1, fun n hn => ?_⟩
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hmn1 : 1 ≤ m n := hN n hnN
    have hmn_ne : m n ≠ 0 := by omega
    have hspec : P n (m n) := ((Nat.findGreatest_eq_iff (P := P n) (m := m n) (k := n)).mp rfl).2.1 hmn_ne
    have ho_eq : o n = 1 / (m n : ℝ) := by dsimp only [o]; rw [if_neg hmn_ne]
    rw [ho_eq]
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hm_r : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast (by omega : 0 < m n)
    have hpow_r : (sumRep Powerful n : ℝ) ^ (m n) ≤ (n : ℝ) := by exact_mod_cast hspec.2
    have hrhs_pow : ((n : ℝ) ^ (1 / (m n : ℝ))) ^ (m n) = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_r.le, one_div_mul_cancel hm_r.ne', Real.rpow_one]
    by_contra hgt
    push Not at hgt
    have hlt_pow := pow_lt_pow_left₀ hgt (Real.rpow_nonneg hn_r.le _) hmn_ne
    rw [hrhs_pow] at hlt_pow
    linarith
