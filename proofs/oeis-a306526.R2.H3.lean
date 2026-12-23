import OMAReductions.R_oeis_a306526_R2

-- Agent: codex
-- Model: gpt-6.2-astra

open Filter Finset
open scoped Topology

namespace A306526Squeeze

private noncomputable def density (p : ℕ → Prop) (n : ℕ) : ℝ := by
  classical
  exact (((Icc 2 n).filter p).card : ℝ) / n

private theorem density_eq (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    (((Icc 2 n).filter p).card : ℝ) / n = density p n := by
  classical
  have he : (Icc 2 n).filter p = @Finset.filter ℕ p (Classical.decPred p) (Icc 2 n) := by
    ext b
    simp
  unfold density
  rw [he]

private theorem card_bound (s : Finset ℕ) (p q r : ℕ → Prop) (B : ℕ)
    (h : ∀ b, B ≤ b → p b → q b ∨ r b) [DecidablePred p] [DecidablePred q]
    [DecidablePred r] : (s.filter p).card ≤ (s.filter q).card + (s.filter r).card + B := by
  classical
  have hs : s.filter p ⊆ (s.filter q ∪ s.filter r) ∪ range B := by
    intro b hb
    obtain ⟨hbs, hbp⟩ := mem_filter.mp hb
    by_cases hB : B ≤ b
    · rcases h b hB hbp with hq | hr
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hbs, hq⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hbs, hr⟩))
    · exact mem_union_right _ (mem_range.mpr (by omega))
  calc
    _ ≤ ((s.filter q ∪ s.filter r) ∪ range B).card := card_le_card hs
    _ ≤ (s.filter q ∪ s.filter r).card + (range B).card := card_union_le _ _
    _ ≤ _ := by simpa using Nat.add_le_add_right (card_union_le (s.filter q) (s.filter r)) B

private theorem density_bound (p q r : ℕ → Prop) (B : ℕ)
    (h : ∀ b, B ≤ b → p b → q b ∨ r b) (n : ℕ) :
    density p n ≤ density q n + density r n + (B : ℝ) / n := by
  classical
  unfold density
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_bound (Icc 2 n) p q r B h

end A306526Squeeze

open A306526Squeeze

theorem OMA.solution : OMA.R_oeis_a306526_R2.H3 := by
  classical
  intro f P E hd hi he
  change Tendsto (density P) atTop (𝓝 (1 / 4 : ℝ))
  have hd' (l u : ℝ) (hl : 0 ≤ l) (hlu : l < u) (hu : u ≤ 1) :
      Tendsto (density (fun b => l ≤ f b ∧ f b < u)) atTop (𝓝 (u-l)) := by
    exact (hd l u hl hlu hu).congr' (Filter.Eventually.of_forall fun n =>
      density_eq (fun b => l ≤ f b ∧ f b < u) n)
  have he' : Tendsto (density E) atTop (𝓝 0) := by
    exact he.congr' (Filter.Eventually.of_forall fun n => density_eq E n)
  have bounds (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1/8) :
      ∃ B : ℕ, (∀ n, density (fun b => 1/2+δ ≤ f b ∧ f b < 3/4-δ) n ≤
          density P n + density E n + (B : ℝ) / n) ∧
        (∀ n, density P n ≤ density (fun b => 1/2-δ ≤ f b ∧ f b < 3/4+δ) n + (B : ℝ) / n) := by
    obtain ⟨B, hB⟩ := eventually_atTop.1 (hi δ hδ hδ')
    refine ⟨B, ?_, ?_⟩
    · intro n
      exact density_bound _ P E B (fun b hb => (hB b hb).1) n
    · intro n
      simpa [density] using
        (density_bound P (fun b => 1/2-δ ≤ f b ∧ f b < 3/4+δ) (fun _ => False) B
          (fun b hb hp => Or.inl ((hB b hb).2 hp)) n)
  apply tendsto_order.2
  constructor
  · intro a ha
    let δ := min ((1/4-a)/4) (1/16 : ℝ)
    have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ' : δ < 1/8 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
    have ha' : a < 1/4-2*δ := by have := min_le_left ((1/4-a)/4) (1/16 : ℝ); dsimp [δ] at *; linarith
    obtain ⟨B, hL, _⟩ := bounds δ hδ hδ'
    have hl := hd' (1/2+δ) (3/4-δ) (by linarith) (by linarith) (by linarith)
    have hz := tendsto_const_div_atTop_nhds_zero_nat (B : ℝ)
    have hlim : Tendsto (fun n => density (fun b => 1/2+δ ≤ f b ∧ f b < 3/4-δ) n -
          density E n - (B : ℝ) / n) atTop (𝓝 (1/4-2*δ)) := by
      have hv : (3/4-δ)-(1/2+δ)-0-0 = (1/4-2*δ : ℝ) := by ring
      rw [← hv]
      exact (hl.sub he').sub hz
    filter_upwards [(tendsto_order.1 hlim).1 a ha'] with n hn
    have := hL n
    linarith
  · intro a ha
    let δ := min ((a-1/4)/4) (1/16 : ℝ)
    have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ' : δ < 1/8 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
    have ha' : 1/4+2*δ < a := by have := min_le_left ((a-1/4)/4) (1/16 : ℝ); dsimp [δ] at *; linarith
    obtain ⟨B, _, hU⟩ := bounds δ hδ hδ'
    have hu := hd' (1/2-δ) (3/4+δ) (by linarith) (by linarith) (by linarith)
    have hz := tendsto_const_div_atTop_nhds_zero_nat (B : ℝ)
    have hlim : Tendsto (fun n => density (fun b => 1/2-δ ≤ f b ∧ f b < 3/4+δ) n +
          (B : ℝ) / n) atTop (𝓝 (1/4+2*δ)) := by
      have hv : (3/4+δ)-(1/2-δ)+0 = (1/4+2*δ : ℝ) := by ring
      rw [← hv]
      exact hu.add hz
    filter_upwards [(tendsto_order.1 hlim).2 a ha'] with n hn
    exact lt_of_le_of_lt (hU n) hn

