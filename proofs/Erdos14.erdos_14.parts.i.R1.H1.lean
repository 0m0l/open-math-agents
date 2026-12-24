import OMAReductions.R_Erdos14_erdos_14_parts_i_R1

/-! Proof of H1. -/

open Asymptotics Filter
open scoped Classical

private lemma nonUnique_count_eq (A : Set ℕ) (N : ℕ) :
    Erdos14.nonUniqueSumCount A N =
      (((Finset.Icc 1 N).filter (fun n =>
        ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n ∧
          ∀ c ∈ A, ∀ d ∈ A, c + d = n → (c = a ∧ d = b) ∨ (c = b ∧ d = a))).card : ℝ) := by
  unfold Erdos14.nonUniqueSumCount
  congr 1
  have hset : (Set.Icc 1 N \ allUniqueSums A) =
      (((Finset.Icc 1 N).filter (fun n =>
        ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n ∧
          ∀ c ∈ A, ∀ d ∈ A, c + d = n → (c = a ∧ d = b) ∨ (c = b ∧ d = a)) : Finset ℕ) : Set ℕ) := by
    ext n
    simp only [Set.mem_sdiff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
      allUniqueSums, Set.mem_ofPred_eq, Prod.exists]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun hex => h2 ?_⟩
    · rcases hex with ⟨a, ha, b, hb, hab, hu⟩; exact ⟨a, b, ha, hb, hab, hu⟩
    · rcases hex with ⟨a, b, ha, hb, hab, hu⟩; exact ⟨a, ha, b, hb, hab, hu⟩
  rw [hset, Set.ncard_coe_finset]

private lemma exists_nonUnique_le_six (A : Set ℕ) :
    ∃ n ∈ Set.Icc 1 6, n ∉ allUniqueSums A := by
  by_cases h0 : 0 ∈ A
  · by_cases h1 : 1 ∈ A
    · by_cases h2 : 2 ∈ A
      · refine ⟨2, by simp, fun ⟨⟨a, b⟩, ha, hb, hab, huniq⟩ => ?_⟩
        rcases huniq 0 h0 2 h2 (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · rcases huniq 1 h1 1 h1 (by omega) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      · by_cases h3 : 3 ∈ A
        · by_cases h4 : 4 ∈ A
          · refine ⟨4, by simp, fun ⟨⟨a, b⟩, ha, hb, hab, huniq⟩ => ?_⟩
            rcases huniq 0 h0 4 h4 (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            · rcases huniq 1 h1 3 h3 (by omega) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          · by_cases h5 : 5 ∈ A
            · refine ⟨6, by simp, fun ⟨⟨a, b⟩, ha, hb, hab, huniq⟩ => ?_⟩
              rcases huniq 1 h1 5 h5 (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              · rcases huniq 3 h3 3 h3 (by omega) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
            · refine ⟨5, by simp, fun ⟨⟨a, b⟩, ha, hb, hab, _⟩ => ?_⟩
              have ha5 : a ≤ 5 := by omega
              interval_cases a
              · exact h5 (by rwa [show b = 5 by omega] at hb)
              · exact h4 (by rwa [show b = 4 by omega] at hb)
              · exact h2 ha
              · exact h2 (by rwa [show b = 2 by omega] at hb)
              · exact h4 ha
              · exact h5 ha
        · refine ⟨3, by simp, fun ⟨⟨a, b⟩, ha, hb, hab, _⟩ => ?_⟩
          have ha3 : a ≤ 3 := by omega
          interval_cases a
          · exact h3 (by rwa [show b = 3 by omega] at hb)
          · exact h2 (by rwa [show b = 2 by omega] at hb)
          · exact h2 ha
          · exact h3 ha
    · refine ⟨1, by simp, fun ⟨⟨a, b⟩, ha, hb, hab, _⟩ => ?_⟩
      have ha1 : a ≤ 1 := by omega
      interval_cases a
      · exact h1 (by rwa [show b = 1 by omega] at hb)
      · exact h1 ha
  · refine ⟨1, by simp, fun ⟨⟨a, b⟩, ha, hb, hab, _⟩ => ?_⟩
    have ha1 : a ≤ 1 := by omega
    interval_cases a
    · exact h0 ha
    · exact h0 (by rwa [show b = 0 by omega] at hb)

theorem OMA.solution : OMA.R_Erdos14_erdos_14_parts_i_R1.H1 := by
  intro h2 A ε hε
  rw [Asymptotics.isBigO_iff]
  by_cases hhalf : 1 / 2 ≤ ε
  · refine ⟨1, Filter.eventually_atTop.mpr ⟨6, fun N hN => ?_⟩⟩
    obtain ⟨x, hx16, hxnu⟩ := exists_nonUnique_le_six A
    have h1_le : (1 : ℝ) ≤ Erdos14.nonUniqueSumCount A N := by
      unfold Erdos14.nonUniqueSumCount
      have hxmem : x ∈ Set.Icc 1 N \ allUniqueSums A :=
        ⟨⟨hx16.1, le_trans hx16.2 hN⟩, hxnu⟩
      have hpos : 1 ≤ (Set.Icc 1 N \ allUniqueSums A).ncard := by
        exact Set.ncard_pos ((Set.finite_Icc 1 N).subset Set.sdiff_subset) |>.mpr ⟨x, hxmem⟩
      exact_mod_cast hpos
    have hpow_le : Erdos14.almostSquareRoot ε N ≤ 1 := by
      unfold Erdos14.almostSquareRoot
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hexp : (1 / 2 : ℝ) - ε ≤ 0 := by linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos h1N hexp
    rw [Real.norm_of_nonneg (by unfold Erdos14.almostSquareRoot; exact Real.rpow_nonneg (Nat.cast_nonneg N) _),
      Real.norm_of_nonneg (by unfold Erdos14.nonUniqueSumCount; positivity)]
    linarith
  · push Not at hhalf
    obtain ⟨m, hm⟩ := exists_nat_ge (max (1 / ε) 3)
    have hm3 : 3 ≤ m := by exact_mod_cast le_trans (le_max_right _ _) hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h1m_le : 1 / (m : ℝ) ≤ ε := by
      rw [div_le_iff₀ hm_pos]
      have hle := (div_le_iff₀ hε).mp (le_trans (le_max_left _ _) hm)
      linarith
    obtain ⟨C, N₀, hC1, hN₀⟩ := h2 A m hm3
    refine ⟨(C : ℝ), Filter.eventually_atTop.mpr ⟨max N₀ 1, fun N hN => ?_⟩⟩
    have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hnat := hN₀ N hNN₀
    set U := ((Finset.Icc 1 N).filter (fun n =>
      ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n ∧
        ∀ c ∈ A, ∀ d ∈ A, c + d = n → (c = a ∧ d = b) ∨ (c = b ∧ d = a))).card
    have hpow_r : ((N : ℝ) ^ (((m - 2 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ))) ^ (2 * m) ≤ ((C : ℝ) * (U : ℝ)) ^ (2 * m) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ _) (2 * m), ← Real.rpow_mul (Nat.cast_nonneg N)]
      have hdiv : ((m - 2 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) = ((m - 2 : ℕ) : ℝ) :=
        div_mul_cancel₀ _ (by exact_mod_cast (by omega : 2 * m ≠ 0))
      rw [hdiv, Real.rpow_natCast]
      exact_mod_cast hnat
    have hroot : (N : ℝ) ^ (((m - 2 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) ≤ (C : ℝ) * (U : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hnn : 0 ≤ (C : ℝ) * (U : ℝ) := by positivity
      have := pow_lt_pow_left₀ hlt hnn (by omega : 2 * m ≠ 0)
      linarith
    have hexp_le : (1 / 2 : ℝ) - ε ≤ ((m - 2 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) := by
      have hm_sub : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := Nat.cast_sub (by omega)
      have hm_2 : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
      rw [hm_sub, hm_2]
      have hrew : ((m : ℝ) - 2) / (2 * (m : ℝ)) = 1 / 2 - 1 / (m : ℝ) := by field_simp
      linarith
    have hmono : (N : ℝ) ^ ((1 / 2 : ℝ) - ε) ≤ (N : ℝ) ^ (((m - 2 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hexp_le
    rw [nonUnique_count_eq A N]
    unfold Erdos14.almostSquareRoot
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _), Real.norm_of_nonneg (Nat.cast_nonneg U)]
    exact le_trans hmono hroot
