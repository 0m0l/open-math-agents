import OMAStatements.S_mo_128796

open OMA.S_mo_128796 Set Filter
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_128796.main) := by
  intro H
  let a : ℤ → ℝ := fun i => if i = 0 then 1 / 4 else (i : ℝ)
  let x : ℝ → ℤ → ℝ := fun t i => 1 + (a i - 1) / max 1 (t * (a i - 1))
  let v : ℝ → ℤ → ℝ := fun t i => t * forceAt (x 0) i
  have hx0 (i : ℤ) : x 0 i = a i := by simp [x]
  have hv0 (i : ℤ) : v 0 i = 0 := by simp [v]
  have hcont (i : ℤ) : Continuous (fun t : ℝ => x t i) := by
    dsimp [x]
    apply continuous_const.add
    apply continuous_const.div (continuous_const.max (continuous_id.mul continuous_const))
    intro t
    have h : (1 : ℝ) ≤ max 1 (t * (a i - 1)) := le_max_left _ _
    change max 1 (t * (a i - 1)) ≠ 0
    linarith
  have htail (t : ℝ) (ht : 0 < t) (j : ℤ)
      (hj : 1 + 1 / t < (j : ℝ)) : x t j = 1 + 1 / t := by
    have hj0 : j ≠ 0 := by
      intro he
      subst j
      have := one_div_pos.mpr ht
      norm_num at hj
      have hinv : 0 < t⁻¹ := inv_pos.mpr ht
      linarith
    have hlt : 1 / t < (j : ℝ) - 1 := by linarith
    have hh : 1 < t * ((j : ℝ) - 1) := by
      have := (div_lt_iff₀ ht).mp hlt
      nlinarith
    have hne : (j : ℝ) - 1 ≠ 0 := by
      have := one_div_pos.mpr ht
      linarith
    simp only [x, a, if_neg hj0, max_eq_right hh.le]
    field_simp
  have hnot (t : ℝ) (ht : 0 < t) (i : ℤ) : ¬ forceDefinedAt (x t) i := by
    intro hf
    obtain ⟨N, hN⟩ := exists_int_gt (max (1 + 1 / t) (i : ℝ))
    let f : ℕ → ℤ := fun n => N + (n : ℤ)
    have hNi : (i : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have hNt : 1 + 1 / t < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    have hfne (n : ℕ) : f n ≠ i := by
      have h : i < N := by exact_mod_cast hNi
      dsimp [f]
      omega
    have hft (n : ℕ) : x t (f n) = 1 + 1 / t := by
      apply htail t ht
      dsimp [f]
      push_cast
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hd : 1 + 1 / t - x t i ≠ 0 := by
      have h := hf.1 (f 0) (hfne 0)
      rw [hft] at h
      exact sub_ne_zero.mpr h
    have hinj : Function.Injective f := by
      intro m n he
      dsimp [f] at he
      omega
    have hs := hf.2.comp_injective hinj
    have hs' : Summable (fun _ : ℕ => 1 / |1 + 1 / t - x t i| ^ 2) := by
      have he : ((fun j : ℤ => if j = i then (0 : ℝ) else 1 / |x t j - x t i| ^ 2) ∘ f) =
          (fun _ : ℕ => 1 / |1 + 1 / t - x t i| ^ 2) := by
        funext n
        simp [Function.comp_def, hfne, hft]
      rw [← he]
      exact hs
    have hp : 0 < 1 / |1 + 1 / t - x t i| ^ 2 := by positivity
    exact Infinite.not_finite (α := ℕ) (Finite.of_summable_const hp hs')
  have htraj : IsTrajectory x v := by
    refine ⟨fun i => (hcont i).continuousOn, ?_⟩
    intro t ht i hf
    have hz : t = 0 := by
      by_contra hn
      exact hnot t (lt_of_le_of_ne ht (Ne.symm hn)) i hf
    subst t
    constructor
    · rw [hv0]
      apply (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (a i)).congr_of_eventuallyEq
      · have hc : Continuous (fun s : ℝ => s * (a i - 1)) :=
          continuous_id.mul continuous_const
        have he : ∀ᶠ s in 𝓝 (0 : ℝ), s * (a i - 1) < 1 :=
          hc.continuousAt.eventually_lt continuous_const.continuousAt (by simp)
        filter_upwards [he.filter_mono nhdsWithin_le_nhds] with s hs
        simp [x, max_eq_left hs.le]
      · exact hx0 i
    · change HasDerivWithinAt (fun s : ℝ => s * forceAt (x 0) i)
        (forceAt (x 0) i) (Ici 0) 0
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (forceAt (x 0) i)).hasDerivWithinAt
  have hinit : initCond (1 / 4) x v := by
    refine ⟨?_, ?_, hv0⟩
    · simp [hx0, a]
    · intro i hi
      simp [hx0, a, hi]
  obtain ⟨T, hT, hmeet, _⟩ := H (1 / 4) (by norm_num) (by norm_num) x v htraj hinit
  have h0 : x T 0 = 1 / 4 := by
    have hn : T * ((1 : ℝ) / 4 - 1) ≤ 1 := by nlinarith
    change 1 + (a 0 - 1) / max 1 (T * (a 0 - 1)) = 1 / 4
    have ha : a 0 = 1 / 4 := by simp [a]
    rw [ha, max_eq_left hn]
    norm_num
  have h1 : x T 1 = 1 := by norm_num [x, a]
  rw [h0, h1] at hmeet
  norm_num at hmeet
