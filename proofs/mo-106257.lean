import OMAStatements.S_mo_106257

open OMA.S_mo_106257
open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_106257.main := by
  intro Ω _ μ _ n X A hmeas h0 m q hm hq hstep
  classical
  set B : ℕ → Set Ω := fun s => {ω | ∀ j < s, X j ω ∉ A} with hB
  have hBm : ∀ s, MeasurableSet (B s) := by
    intro s
    have : B s = ⋂ j, ⋂ (_ : j < s), {ω | X j ω ∈ A}ᶜ := by ext ω; simp [B]
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hmeas j).compl
  have hmono : ∀ s t, s ≤ t → B t ⊆ B s :=
    fun s t hst ω hω j hj => hω j (lt_of_lt_of_le hj hst)
  have hgeom : ∀ k, μ (B (k*m)) ≤ q^k := by
    intro k
    induction k with
    | zero => simp [B]
    | succ k ih =>
      calc μ (B ((k+1)*m)) ≤ q * μ (B (k*m)) := hstep k
        _ ≤ q * q^k := by gcongr
        _ = q^(k+1) := (pow_succ' q k).symm
  have hpt : ∀ ω, sInf {r : ℝ≥0∞ | ∃ j : ℕ, r = (j : ℝ≥0∞) ∧ X j ω ∈ A}
      ≤ ∑' t, (B (t+1)).indicator 1 ω := by
    intro ω
    by_cases h : ∃ j, X j ω ∈ A
    · calc sInf {r : ℝ≥0∞ | ∃ j : ℕ, r = (j : ℝ≥0∞) ∧ X j ω ∈ A}
            ≤ ((Nat.find h : ℕ) : ℝ≥0∞) := sInf_le ⟨_, rfl, Nat.find_spec h⟩
        _ = ∑ t ∈ Finset.range (Nat.find h), (B (t+1)).indicator (1 : Ω → ℝ≥0∞) ω := by
            rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ≥0∞))]
            · simp
            · intro t ht
              rw [Set.indicator_of_mem]
              · rfl
              · intro j hj
                exact Nat.find_min h (lt_of_lt_of_le hj (Finset.mem_range.mp ht))
        _ ≤ _ := ENNReal.sum_le_tsum _
    · push Not at h
      have hS : {r : ℝ≥0∞ | ∃ j : ℕ, r = (j : ℝ≥0∞) ∧ X j ω ∈ A} = ∅ := by
        ext r; simp [h]
      have : ∀ t, (B (t+1)).indicator (1 : Ω → ℝ≥0∞) ω = 1 :=
        fun t => Set.indicator_of_mem (show ω ∈ B (t+1) from fun j _ => h j) _
      simp only [this, hS, sInf_empty, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero, le_refl]
  have : NeZero m := ⟨by omega⟩
  calc ∫⁻ ω, sInf {r : ℝ≥0∞ | ∃ j : ℕ, r = (j : ℝ≥0∞) ∧ X j ω ∈ A} ∂μ
        ≤ ∫⁻ ω, ∑' t, (B (t+1)).indicator 1 ω ∂μ := lintegral_mono hpt
    _ = ∑' t, μ (B (t+1)) := by
        rw [lintegral_tsum (fun t => (measurable_one.indicator (hBm _)).aemeasurable)]
        congr 1; ext t; exact lintegral_indicator_one (hBm _)
    _ ≤ ∑' t, q^(t/m) := ENNReal.tsum_le_tsum fun t =>
        (measure_mono (hmono _ _ (by have := Nat.div_mul_le_self t m; omega))).trans (hgeom _)
    _ = ∑' p : ℕ × Fin m, q^p.1 :=
        (Nat.divModEquiv m).tsum_eq (fun p : ℕ × Fin m => q^p.1)
    _ = ∑' a : ℕ, ∑' _ : Fin m, q^a := ENNReal.tsum_prod (f := fun a (_ : Fin m) => q^a)
    _ = ∑' a : ℕ, (m : ℝ≥0∞) * q^a := by
        congr 1; ext a; simp [tsum_fintype]
    _ = (m : ℝ≥0∞) * (1-q)⁻¹ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
