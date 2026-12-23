import OMAReductions.R_Erdos120_erdos_120_R2

-- Reduction Erdos120.erdos_120.R2.H2.R2 of step Erdos120.erdos_120.R2.H2
-- Credit: @animeinc

/-!
# Lower-box-dimension exceptional-scale reduction of `Erdos120.erdos_120.R2.H2`

Reduces the open superlacunary case of the Erdős similarity conjecture to constructing a
positive-measure compact set `K ⊆ [0, 1]` whose log-exceptional scale set has sub-full
lower box-counting dimension on every bounded negative log-scale window:

* `H1`: General lower-box-dimension scale-elimination theorem (valid for every `A : Set ℝ`).
  If a compact set `K` of positive Lebesgue measure satisfies, on every log-scale window
  `[k - 1, k + 2]` (`k : ℤ`), that the signed log-exceptional scale set admits arbitrarily
  fine finite covers `C` of mesh `ρ` with `|C| ^ m * (2 * ρ) ^ (m - 1) → 0` for some `m ≥ 2`
  (which holds whenever the lower box dimension is `< 1 - 1 / m`), then intersecting `K`
  with countably many near-identity dilations `exp(-h) • K` yields a positive-measure
  measurable set avoiding every nontrivial affine copy of `A` (`Erdos120For A`).
* `H2`: Existence of such a compact set `K ⊆ [0, 1]` on negative log-scale windows for every
  normalized superlacunary sequence (`b 0 = 1`, `b (n + 1) ≤ (1 / 2) * b n`,
  `b (n + 1) / b n → 0`).

`main` normalizes `a` to `b`, proves the sharp log-scale cutoff `u < 1` for copies inside `[0, 1]`,
extends the covering hypothesis from `k : ℕ` to all `k : ℤ`, and lifts `Erdos120For` back to `a`.
-/

namespace OMA.R_Erdos120_erdos_120_R2_H2_R2

open Filter Topology MeasureTheory Set Erdos120

/-- General lower-box-dimension scale-elimination criterion: sub-full lower box dimension of
log-exceptional scales on every bounded window implies `Erdos120For A`. -/
def H1 : Prop :=
  ∀ A K : Set ℝ, IsCompact K → 0 < volume K →
    (∀ k : ℤ, ∃ m : ℕ, 2 ≤ m ∧ ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : Finset ℝ,
      (∀ u ∈ Icc ((k : ℝ) - 1) ((k : ℝ) + 2),
        (∃ x : ℝ, (fun t => Real.exp u * t + x) '' A ⊆ K ∨
          (fun t => -(Real.exp u) * t + x) '' A ⊆ K) →
        ∃ c ∈ C, u ∈ Icc c (c + ρ)) ∧
      (C.card : ℝ) ^ m * (2 * ρ) ^ (m - 1) < ε) →
    Erdos120For A

/-- Existence of a positive-measure compact set `K ⊆ [0, 1]` whose log-exceptional scales for
a normalized superlacunary sequence have sub-full lower box dimension on every unit window. -/
def H2 : Prop :=
  ∀ b : ℕ → ℝ, StrictAnti b → (∀ n, 0 < b n) → b 0 = 1 →
    (∀ n, b (n + 1) ≤ (1 / 2) * b n) →
    Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 0) →
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Icc (0 : ℝ) 1 ∧ 0 < volume K ∧
      ∀ k : ℕ, ∃ m : ℕ, 2 ≤ m ∧ ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : Finset ℝ,
        (∀ u ∈ Icc (-(k : ℝ) - 1) (-(k : ℝ) + 2),
          (∃ x : ℝ, (fun t => Real.exp u * t + x) '' Set.range b ⊆ K ∨
            (fun t => -(Real.exp u) * t + x) '' Set.range b ⊆ K) →
          ∃ c ∈ C, u ∈ Icc c (c + ρ)) ∧
        (C.card : ℝ) ^ m * (2 * ρ) ^ (m - 1) < ε

private lemma log_scale_lt_one_of_subset_Icc {b : ℕ → ℝ} (hb0 : b 0 = 1)
    (hb1 : b 1 ≤ 1 / 2) {K : Set ℝ} (hKI : K ⊆ Icc (0 : ℝ) 1) {u x : ℝ}
    (hcopy : (fun t => Real.exp u * t + x) '' Set.range b ⊆ K ∨
      (fun t => -(Real.exp u) * t + x) '' Set.range b ⊆ K) :
    u < 1 := by
  have hexp_le : Real.exp u ≤ 2 := by
    rcases hcopy with hpos | hneg
    · have h0 : Real.exp u * b 0 + x ∈ Icc (0 : ℝ) 1 := hKI (hpos ⟨b 0, ⟨0, rfl⟩, rfl⟩)
      have h1 : Real.exp u * b 1 + x ∈ Icc (0 : ℝ) 1 := hKI (hpos ⟨b 1, ⟨1, rfl⟩, rfl⟩)
      have hdiff : Real.exp u * (b 0 - b 1) ≤ 1 := by linarith [h0.2, h1.1]
      have hge : (1 / 2 : ℝ) ≤ b 0 - b 1 := by linarith
      nlinarith [Real.exp_pos u]
    · have h0 : -(Real.exp u) * b 0 + x ∈ Icc (0 : ℝ) 1 := hKI (hneg ⟨b 0, ⟨0, rfl⟩, rfl⟩)
      have h1 : -(Real.exp u) * b 1 + x ∈ Icc (0 : ℝ) 1 := hKI (hneg ⟨b 1, ⟨1, rfl⟩, rfl⟩)
      have hdiff : Real.exp u * (b 0 - b 1) ≤ 1 := by linarith [h0.1, h1.2]
      have hge : (1 / 2 : ℝ) ≤ b 0 - b 1 := by linarith
      nlinarith [Real.exp_pos u]
  have h2lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_one_gt_d9]
  exact Real.exp_lt_exp.mp (lt_of_le_of_lt hexp_le h2lt)

theorem main : H1 → H2 → OMA.R_Erdos120_erdos_120_R2.H2 := by
  intro helim hexist a ha hpos _ hratio
  have hhalf_ev : ∀ᶠ n in atTop, a (n + 1) / a n < (1 / 2 : ℝ) :=
    hratio.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hhalf_ev
  have haK_pos : 0 < a K₁ := hpos K₁
  let b : ℕ → ℝ := fun n => (a K₁)⁻¹ * a (n + K₁)
  have hb_anti : StrictAnti b := fun i j hij =>
    mul_lt_mul_of_pos_left (ha (Nat.add_lt_add_right hij K₁)) (inv_pos.mpr haK_pos)
  have hb_pos : ∀ n, 0 < b n := fun n => mul_pos (inv_pos.mpr haK_pos) (hpos (n + K₁))
  have hb0 : b 0 = 1 := by
    dsimp only [b]
    rw [zero_add, inv_mul_cancel₀ (ne_of_gt haK_pos)]
  have hb_half : ∀ n, b (n + 1) ≤ (1 / 2) * b n := by
    intro n
    have hdiv : a (n + K₁ + 1) / a (n + K₁) < 1 / 2 := hK₁ (n + K₁) (by omega)
    have hmul : a (n + K₁ + 1) < (1 / 2) * a (n + K₁) := (div_lt_iff₀ (hpos (n + K₁))).mp hdiv
    have hle : a (n + 1 + K₁) ≤ (1 / 2) * a (n + K₁) := by
      have heq : n + 1 + K₁ = n + K₁ + 1 := by omega
      rw [heq]; exact le_of_lt hmul
    dsimp only [b]
    have hinv : 0 < (a K₁)⁻¹ := inv_pos.mpr haK_pos
    nlinarith
  have hb_ratio : Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 0) := by
    have heq : (fun n => b (n + 1) / b n) = fun n => a (n + K₁ + 1) / a (n + K₁) := by
      funext n
      dsimp only [b]
      have hidx : n + 1 + K₁ = n + K₁ + 1 := by omega
      rw [hidx, mul_div_mul_left _ _ (inv_ne_zero (ne_of_gt haK_pos))]
    rw [heq]
    exact hratio.comp (tendsto_add_atTop_nat K₁)
  obtain ⟨K, hKcomp, hKI, hKvol, hKcov⟩ := hexist b hb_anti hb_pos hb0 hb_half hb_ratio
  have hb1 : b 1 ≤ 1 / 2 := by simpa [hb0] using hb_half 0
  have hb_good : Erdos120For (Set.range b) := by
    refine helim (Set.range b) K hKcomp hKvol (fun k => ?_)
    by_cases hk0 : k ≤ 0
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
      have hkeq : (k : ℝ) = -(n : ℝ) := by
        have : k = -(n : ℤ) := by omega
        exact_mod_cast this
      rw [hkeq]
      exact hKcov n
    · by_cases hk1 : k = 1
      · subst hk1
        obtain ⟨m, hm, hcov0⟩ := hKcov 0
        refine ⟨m, hm, fun ε hε => ?_⟩
        obtain ⟨ρ, hρ, C, hC, hvol⟩ := hcov0 ε hε
        refine ⟨ρ, hρ, C, fun u hu hcopy => ?_, hvol⟩
        obtain ⟨x, hx⟩ := hcopy
        have hult : u < 1 := log_scale_lt_one_of_subset_Icc hb0 hb1 hKI hx
        have hu0 : u ∈ Icc (-((0 : ℕ) : ℝ) - 1) (-((0 : ℕ) : ℝ) + 2) := by
          simp only [mem_Icc, Int.cast_one, Nat.cast_zero] at hu ⊢
          constructor <;> linarith
        exact hC u hu0 ⟨x, hx⟩
      · refine ⟨2, le_rfl, fun ε hε => ⟨1, zero_lt_one, ∅, fun u hu hcopy => ?_, ?_⟩⟩
        · obtain ⟨x, hx⟩ := hcopy
          have hult : u < 1 := log_scale_lt_one_of_subset_Icc hb0 hb1 hKI hx
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ k by omega)
          have hu1 : 1 ≤ u := by linarith [hu.1]
          linarith
        · simpa using hε
  have hshift_good : Erdos120For (Set.range (fun n => a (n + K₁))) := by
    have himg : (fun x => a K₁ * x + 0) '' Set.range b = Set.range (fun n => a (n + K₁)) := by
      ext y
      simp only [Set.mem_image, Set.mem_range, b]
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, by field_simp [ne_of_gt haK_pos]; ring⟩
      · rintro ⟨n, rfl⟩
        exact ⟨(a K₁)⁻¹ * a (n + K₁), ⟨n, rfl⟩, by field_simp [ne_of_gt haK_pos]; ring⟩
    rw [← himg]
    exact OMA.R_Erdos120_erdos_120_R2.good_affine (a K₁) 0 (ne_of_gt haK_pos) hb_good
  exact OMA.R_Erdos120_erdos_120_R2.good_mono
    (by rintro _ ⟨n, rfl⟩; exact ⟨n + K₁, rfl⟩) hshift_good

end OMA.R_Erdos120_erdos_120_R2_H2_R2
