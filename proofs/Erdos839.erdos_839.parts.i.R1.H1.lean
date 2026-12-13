import OMAReductions.R_Erdos839_erdos_839_parts_i_R1

open Filter
open scoped ENNReal

theorem OMA.solution :
    OMA.R_Erdos839_erdos_839_parts_i_R1.H1 := by
  intro hcore a ha1 hmono hfree
  let S : ℕ → ℕ := fun n => ∑ l ∈ Finset.range n, a l
  have hS0 : S 0 = 0 := by simp [S]
  have hS1 : 1 ≤ S 1 := by
    simpa [S] using ha1 0
  have hSdiff : ∀ n : ℕ, S (n + 1) - S n = a n := by
    intro n
    dsimp only [S]
    rw [Finset.sum_range_succ]
    omega
  have hSmono : ∀ n : ℕ, S (n + 1) - S n < S (n + 2) - S (n + 1) := by
    intro n
    rw [hSdiff n, hSdiff (n + 1)]
    exact hmono (Nat.lt_succ_self n)
  have hSblock : ∀ j k : ℕ, j ≤ k → S (k + 1) - S j = ∑ l ∈ Finset.Icc j k, a l := by
    intro j k hjk
    dsimp only [S]
    have hsplit : Finset.range (k + 1) = Finset.range j ∪ Finset.Ico j (k + 1) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range j) (Finset.Ico j (k + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega
    have hIco : Finset.Ico j (k + 1) = Finset.Icc j k := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_union hdisj, hIco]
    omega
  have hSfree : ∀ i j k : ℕ, j ≤ k → k < i → S (i + 1) - S i ≠ S (k + 1) - S j := by
    intro i j k hjk hki
    rw [hSdiff i, hSblock j k hjk]
    exact hfree i j k hjk hki
  have hgrow := hcore S hS0 hS1 hSmono hSfree
  by_contra hne
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hne
  have hfreq : ∃ᶠ n : ℕ in atTop, (M : ℝ≥0∞) ≤ (a n : ℝ≥0∞) / (n : ℝ≥0∞) := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, hlt⟩ := hgrow M (max N 1)
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hnN : N ≤ n := le_trans (le_max_left N 1) hn
    rw [hSdiff n] at hlt
    refine ⟨n, hnN, ?_⟩
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    rw [ENNReal.le_div_iff_mul_le (Or.inl hn0) (Or.inl hntop)]
    exact_mod_cast hlt.le
  have hle : (M : ℝ≥0∞) ≤ atTop.limsup (fun n : ℕ => (a n : ℝ≥0∞) / n) :=
    le_limsup_of_frequently_le hfreq
  exact not_lt_of_ge hle hM
