import OMAReductions.R_Green61_green_61_R2

open scoped Pointwise Topology Classical
open Filter

theorem OMA.solution :
    OMA.R_Green61_green_61_R2.H1 := by
  intro hcore
  choose N hN using hcore
  let P : ℕ → ℕ → Prop := fun n j => j = 0 ∨ N j ≤ n
  let g : ℕ → ℕ := fun n => Nat.findGreatest (P n) n
  let f : ℕ → ℝ := fun n => if g n = 0 then 1 else 1 / ((g n : ℝ) + 1)
  refine ⟨f, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j0, hj0⟩ := exists_nat_gt (1 / ε)
    set j : ℕ := max j0 1
    have hj1 : 1 ≤ j := le_max_right _ _
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    refine ⟨max j (N j), fun n hn => ?_⟩
    have hjn : j ≤ n := le_trans (le_max_left _ _) hn
    have hNj : N j ≤ n := le_trans (le_max_right _ _) hn
    have hle : j ≤ g n := Nat.le_findGreatest hjn (Or.inr hNj)
    have hgn_ne : g n ≠ 0 := by omega
    simp only [f, hgn_ne, ↓reduceIte, Real.dist_eq, sub_zero]
    rw [abs_of_pos (by positivity)]
    have h1 : 1 / ((g n : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le hj_pos (by exact_mod_cast Nat.add_le_add_right hle 1)
    have h2 : 1 / ((j : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hj_pos]
      have hj0' : 1 / ε < (j : ℝ) := lt_of_lt_of_le hj0 (by exact_mod_cast le_max_left j0 1)
      have := (div_lt_iff₀ hε).mp hj0'
      linarith
    exact lt_of_le_of_lt h1 h2
  · intro n hn1 A hsub
    by_cases hgn0 : g n = 0
    · simp only [f, hgn0, ↓reduceIte, sub_self, Real.rpow_zero]
      have h1mem : 1 ^ 2 ∈ (Finset.Icc 1 n).image (· ^ 2) :=
        Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩)
      have hne : (A + A).Nonempty := ⟨1 ^ 2, hsub h1mem⟩
      have hAne : A.Nonempty := by
        by_contra hAempty
        rw [Finset.not_nonempty_iff_eq_empty] at hAempty
        rw [hAempty] at hne
        simp at hne
      exact_mod_cast Finset.one_le_card.mpr hAne
    · simp only [f, hgn0, ↓reduceIte]
      have hspec : P n (g n) :=
        Nat.findGreatest_spec (Nat.zero_le n) (Or.inl rfl)
      have hNgn : N (g n) ≤ n := hspec.resolve_left hgn0
      have hnat := hN (g n) n hNgn A hsub
      have hreal : (n : ℝ) ^ (g n : ℝ) ≤ (A.card : ℝ) ^ ((g n + 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, Real.rpow_natCast]
        exact_mod_cast hnat
      have hgn1_pos : (0 : ℝ) < ((g n + 1 : ℕ) : ℝ) := by positivity
      have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hreal
        (by positivity : (0 : ℝ) ≤ 1 / ((g n + 1 : ℕ) : ℝ))
      rw [← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_one_div_cancel hgn1_pos.ne', Real.rpow_one] at hroot
      have hexp : (g n : ℝ) * (1 / ((g n + 1 : ℕ) : ℝ)) = 1 - 1 / ((g n : ℝ) + 1) := by
        push_cast
        have hp : (0 : ℝ) < (g n : ℝ) + 1 := by positivity
        field_simp [hp.ne']
        ring
      rw [hexp] at hroot
      exact hroot
