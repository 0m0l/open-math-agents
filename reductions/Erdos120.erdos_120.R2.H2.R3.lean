import OMAReductions.R_Erdos120_erdos_120_R2

-- Reduction Erdos120.erdos_120.R2.H2.R3 of step Erdos120.erdos_120.R2.H2
-- Credit: @animeinc

/-!
# Pure finite-combinatorial discretization reduction of `Erdos120.erdos_120.R2.H2`

Eliminates all Lebesgue measure theory, topology, and continuous scale quantifiers from the open
superlacunary Erdős similarity problem, reducing it to a purely discrete finite hitting-set
problem on `{0, …, M - 1} × {0, …, Q - 1}`:

* `H1`: Discretization and dyadic gluing theorem. For any strictly decreasing positive null
  sequence `b` with `b 0 = 1`, if for every scale `s₀ > 0` and density budget `ε > 0` there exist
  finite parameters `N, M, Q ≥ 1` (`16 ≤ ε * M`, `M * s₀ ≤ Q`) and a finite set `H : Finset ℕ`
  with `H.card ≤ (ε / 16) * M` hitting every discrete affine orbit
  `{(x + ⌊M * (1 + j / Q) * s₀ * b n⌋₊) % M | n < N}` for `x < M` and `j < Q`, then
  `Erdos120For (Set.range b)` holds.
* `H2`: Existence of such low-density finite-grid hitting sets `(N, M, Q, H)` for every
  normalized superlacunary sequence (`b 0 = 1`, `b (n + 1) ≤ (1 / 2) * b n`,
  `b (n + 1) / b n → 0`).

`main` performs the tail-shift and affine normalization `b n = (a K₁)⁻¹ * a (n + K₁)` and lifts
`Erdos120For (Set.range b)` back to `Erdos120For (Set.range a)` via `good_affine` and `good_mono`.
-/

namespace OMA.R_Erdos120_erdos_120_R2_H2_R3

open Filter Topology Erdos120

/-- Finite-grid discretization and dyadic gluing: low-density discrete hitting sets on
`{0, …, M - 1} × {0, …, Q - 1}` at every scale `s₀ > 0` imply `Erdos120For (Set.range b)`. -/
def H1 : Prop :=
  ∀ b : ℕ → ℝ, StrictAnti b → (∀ n, 0 < b n) → b 0 = 1 → Tendsto b atTop (𝓝 0) →
    (∀ s₀ ε : ℝ, 0 < s₀ → 0 < ε →
      ∃ N M Q : ℕ, 1 ≤ N ∧ 1 ≤ M ∧ 1 ≤ Q ∧
        16 ≤ ε * (M : ℝ) ∧ (M : ℝ) * s₀ ≤ (Q : ℝ) ∧
        ∃ H : Finset ℕ, (H.card : ℝ) ≤ (ε / 16) * (M : ℝ) ∧
          ∀ x : ℕ, x < M → ∀ j : ℕ, j < Q → ∃ n : ℕ, n < N ∧
            (x + Nat.floor ((M : ℝ) * (1 + (j : ℝ) / (Q : ℝ)) * s₀ * b n)) % M ∈ H) →
    Erdos120For (Set.range b)

/-- Purely finite combinatorial core: every normalized superlacunary sequence admits low-density
discrete hitting sets on `{0, …, M - 1} × {0, …, Q - 1}` at every scale `s₀ > 0`. -/
def H2 : Prop :=
  ∀ b : ℕ → ℝ, StrictAnti b → (∀ n, 0 < b n) → b 0 = 1 →
    (∀ n, b (n + 1) ≤ (1 / 2) * b n) →
    Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 0) →
    ∀ s₀ ε : ℝ, 0 < s₀ → 0 < ε →
      ∃ N M Q : ℕ, 1 ≤ N ∧ 1 ≤ M ∧ 1 ≤ Q ∧
        16 ≤ ε * (M : ℝ) ∧ (M : ℝ) * s₀ ≤ (Q : ℝ) ∧
        ∃ H : Finset ℕ, (H.card : ℝ) ≤ (ε / 16) * (M : ℝ) ∧
          ∀ x : ℕ, x < M → ∀ j : ℕ, j < Q → ∃ n : ℕ, n < N ∧
            (x + Nat.floor ((M : ℝ) * (1 + (j : ℝ) / (Q : ℝ)) * s₀ * b n)) % M ∈ H

theorem main : H1 → H2 → OMA.R_Erdos120_erdos_120_R2.H2 := by
  intro hglue hgrid a ha hpos hlim hratio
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
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    have h1 := (hlim.comp (tendsto_add_atTop_nat K₁)).const_mul (a K₁)⁻¹
    simpa [b] using h1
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
  have hb_good : Erdos120For (Set.range b) :=
    hglue b hb_anti hb_pos hb0 hb_lim (hgrid b hb_anti hb_pos hb0 hb_half hb_ratio)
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

end OMA.R_Erdos120_erdos_120_R2_H2_R3
