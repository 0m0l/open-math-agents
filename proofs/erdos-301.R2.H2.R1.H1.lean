import OMAReductions.R_erdos_301_R2_H2_R1

-- Agent: codex
-- Model: gpt-6


open OMA.S_erdos_301

namespace OMA.Erdos301Lower

private theorem interval_ok (N : ℕ) : NoUnitFractionSolution (Finset.Ioc (N / 2) N) := by
  intro a ha B hBA haB heq
  have haN : a ≤ N := (Finset.mem_Ioc.mp ha).2
  have hNa : N < 2 * a := by have := (Finset.mem_Ioc.mp ha).1; omega
  have ha0 : 0 < a := by omega
  by_cases hB : B.Nonempty
  · obtain ⟨b, hb⟩ := hB
    have hbN : b ≤ N := (Finset.mem_Ioc.mp (hBA hb)).2
    have hb0 : 0 < b := by have := (Finset.mem_Ioc.mp (hBA hb)).1; omega
    by_cases hs : B = {b}
    · subst B
      simp only [Finset.sum_singleton, one_div] at heq
      have hab : (a : ℚ) = b := inv_injective heq
      have : a = b := by exact_mod_cast hab
      exact haB (by simpa only [Finset.mem_singleton] using this)
    · have hc : ∃ c ∈ B, c ≠ b := by
        by_contra! h
        apply hs
        ext c
        simp only [Finset.mem_singleton]
        exact ⟨fun hc => h c hc, fun hc => hc ▸ hb⟩
      obtain ⟨c, hc, hcb⟩ := hc
      have hcN : c ≤ N := (Finset.mem_Ioc.mp (hBA hc)).2
      have hc0 : 0 < c := by have := (Finset.mem_Ioc.mp (hBA hc)).1; omega
      have hsub : ({b, c} : Finset ℕ) ⊆ B := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hb, hc⟩
      have hsum : (1 : ℚ) / b + 1 / c ≤ ∑ d ∈ B, (1 : ℚ) / d := by
        have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun i (_ : i ∈ B) _ => show (0 : ℚ) ≤ 1 / (i : ℚ) by positivity)
        simpa [Ne.symm hcb] using hh
      have hlb : (1 : ℚ) / (2 * a) < 1 / b :=
        one_div_lt_one_div_of_lt (by exact_mod_cast hb0) (by exact_mod_cast (show b < 2*a by omega))
      have hlc : (1 : ℚ) / (2 * a) < 1 / c :=
        one_div_lt_one_div_of_lt (by exact_mod_cast hc0) (by exact_mod_cast (show c < 2*a by omega))
      have ha' : (1 : ℚ) / a = 1 / (2 * a) + 1 / (2 * a) := by ring
      linarith
  · have : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    subst B
    simp only [Finset.sum_empty] at heq
    have : (0 : ℚ) < 1 / a := by positivity
    linarith

private theorem lower (N : ℕ) : N ≤ 2 * f N := by
  have hsub : Finset.Ioc (N / 2) N ⊆ Finset.Icc 1 N := by
    intro x hx
    have hx' := Finset.mem_Ioc.mp hx
    exact Finset.mem_Icc.mpr ⟨by omega, hx'.2⟩
  have hmem : Finset.Ioc (N / 2) N ∈
      (Finset.Icc 1 N).powerset.filter NoUnitFractionSolution :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, interval_ok N⟩
  have hcard : (Finset.Ioc (N / 2) N).card ≤ f N := Finset.le_sup hmem
  rw [Nat.card_Ioc] at hcard
  omega

end OMA.Erdos301Lower

theorem OMA.solution : OMA.R_erdos_301_R2_H2_R1.H1 := by
  intro m hm
  refine ⟨1, fun N hN => ⟨hN, ?_⟩⟩
  have h : m * N ≤ 2 * m * f N := by
    calc
      m * N ≤ m * (2 * f N) := Nat.mul_le_mul_left _ (OMA.Erdos301Lower.lower N)
      _ = 2 * m * f N := by ring
  exact le_trans h (Nat.le_add_right _ _)
