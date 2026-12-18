import OMAStatements.S_oeis_a342843

-- Credit: @nixhound
namespace OMA.R_oeis_a342843_R1

open OMA.S_oeis_a342843 Filter
open scoped Topology

/-- Compactness for each of the two fixed polygonal containers. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∀ m : ℕ, m = 3 ∨ m = 6 →
  ∃ (r : ℝ) (c : Fin n → Point), IsPacking m r c ∧
    ∀ (s : ℝ) (b : Fin n → Point), IsPacking m s b → density n m s ≤ density n m r

/-- Eventually a packing in any competing shape can be matched in a triangle or hexagon. -/
def H2 : Prop := ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, (m = 0 ∨ 3 ≤ m) → m ≠ 3 → m ≠ 6 →
  ∀ (r : ℝ) (c : Fin n → Point), IsPacking m r c →
  ∃ (k : ℕ) (s : ℝ) (b : Fin n → Point), (k = 3 ∨ k = 6) ∧
    IsPacking k s b ∧ density n m r ≤ density n k s

/-- Replicate a packing periodically using the tiling by its container. -/
def H3 : Prop := ∀ n m : ℕ, m = 3 ∨ m = 6 → ∀ (r : ℝ) (c : Fin n → Point),
  IsPacking m r c → density n m r ≤ Real.sqrt 3 * Real.pi / 6

/-- Lower bound obtained by translating a triangular lattice inside the eroded unit disk. -/
def H4 : Prop := ∀ n : ℕ, 0 < n → ∃ (r : ℝ) (c : Fin n → Point),
  IsPacking 0 r c ∧ (Real.sqrt 3 * Real.pi / 6) / (1 + (Real.sqrt n)⁻¹)^2 ≤ density n 0 r

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a342843.main := by
  rintro hmax ⟨N, hcomp⟩ htile hlattice
  let D := Real.sqrt 3 * Real.pi / 6
  have winners (n : ℕ) (hn : N + 1 ≤ n) : IsOptimal n 3 ∨ IsOptimal n 6 := by
    obtain ⟨r, c, hc, hr⟩ := hmax n (by omega) 3 (Or.inl rfl)
    obtain ⟨s, b, hb, hs⟩ := hmax n (by omega) 6 (Or.inr rfl)
    have bound (d : ℝ) (hd : d ∈ attainableDensities n) :
        d ≤ max (density n 3 r) (density n 6 s) := by
      obtain ⟨m, t, a, hm, ha, rfl⟩ := hd
      by_cases h3 : m = 3
      · subst m
        exact (hr t a ha).trans (le_max_left _ _)
      by_cases h6 : m = 6
      · subst m
        exact (hs t a ha).trans (le_max_right _ _)
      obtain ⟨k, u, v, hk, hv, hle⟩ := hcomp n (by omega) m hm h3 h6 t a ha
      rcases hk with rfl | rfl
      · exact hle.trans ((hr u v hv).trans (le_max_left _ _))
      · exact hle.trans ((hs u v hv).trans (le_max_right _ _))
    rcases le_total (density n 3 r) (density n 6 s) with h | h
    · right
      exact ⟨s, b, hb, ⟨6, s, b, Or.inr (by decide), hb, rfl⟩,
        fun d hd ↦ max_eq_right h ▸ bound d hd⟩
    · left
      exact ⟨r, c, hc, ⟨3, r, c, Or.inr (by decide), hc, rfl⟩,
        fun d hd ↦ max_eq_left h ▸ bound d hd⟩
  refine ⟨⟨N + 1, winners⟩, ?_⟩
  have sandwich : ∀ᶠ n : ℕ in atTop,
      D / (1 + (Real.sqrt n)⁻¹)^2 ≤ optimalDensity n ∧ optimalDensity n ≤ D := by
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    obtain ⟨t, a, ha, ht⟩ := hlattice n (by omega)
    have mem : density n 0 t ∈ attainableDensities n := ⟨0, t, a, Or.inl rfl, ha, rfl⟩
    have wrap (k : ℕ) (hk : k = 3 ∨ k = 6) (hw : IsOptimal n k) :
        D / (1 + (Real.sqrt n)⁻¹)^2 ≤ optimalDensity n ∧ optimalDensity n ≤ D := by
      obtain ⟨u, v, hv, hg⟩ := hw
      rw [optimalDensity, hg.csSup_eq]
      exact ⟨ht.trans (hg.2 mem), htile n k hk u v hv⟩
    exact (winners n hn).elim (wrap 3 (Or.inl rfl)) (wrap 6 (Or.inr rfl))
  have hz : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlo : Tendsto (fun n : ℕ ↦ D / (1 + (Real.sqrt n)⁻¹)^2) atTop (𝓝 D) := by
    have hden : Tendsto (fun n : ℕ ↦ (1 + (Real.sqrt n)⁻¹)^2) atTop (𝓝 ((1+0 : ℝ)^2)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add hz).pow 2
    have hquot : Tendsto (fun n : ℕ ↦ D / (1 + (Real.sqrt n)⁻¹)^2) atTop
        (𝓝 (D / (1+0 : ℝ)^2)) := tendsto_const_nhds.div hden (by norm_num)
    simpa using hquot
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (sandwich.mono fun _ h ↦ h.1) (sandwich.mono fun _ h ↦ h.2)

end OMA.R_oeis_a342843_R1
