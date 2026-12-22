import OMAReductions.R_Erdos120_erdos_120_R2

-- Reduction Erdos120.erdos_120.R2.H2.R1 of step Erdos120.erdos_120.R2.H2
-- Credit: @animeinc

/-!
# Reduction of the superlacunary core `Erdos120.erdos_120.R2.H2` at the sub-polylogarithmic threshold

Splits the open superlacunary case (`a (n + 1) / a n → 0`) into two genuine regimes:

* `H1`: superlacunary sequences with blockwise window-averaged sub-polylogarithmic ratio growth,
  meaning that for every `η > 0` and every tail threshold `K₀`, there is a window width `R ≥ 1`
  such that arbitrarily long blocks `[k₀, k₀ + N]` (`k₀ ≥ K₀`) satisfy
  `a u / a v ≤ ((Real.log N) ^ η) ^ (v - u)` whenever `k₀ ≤ u`, `u + R ≤ v ≤ k₀ + N`.
  This strictly extends Jiang--Xi (`R2.H1`) into the superlacunary regime (including all
  sequences with `log (a n / a (n + 1)) = o (log (log n))`, such as
  `a n = ∏ j < n, (log (log (j + 16)))⁻¹`, as well as sequences with isolated arbitrarily large jumps)
  and is proved by localizing the finite preorder routing tree to `[k₀, k₀ + N]`.
* `H2`: normalized superlacunary sequences (`b 0 = 1`, `b (n + 1) ≤ (1 / 2) * b n`) exhibiting
  uniform polylogarithmic block jumps: for some `η > 0` and every `R ≥ 1`, every sufficiently long
  block `[k₀, k₀ + N]` contains a subwindow `[u, v]` of width `≥ R` with
  `((Real.log N) ^ η) ^ (v - u) < b u / b v`.

`main` handles the dichotomy and performs tail-shifting and affine normalization (`b n = (a K)⁻¹ * a (n + K)`)
via `good_affine` and `good_mono`.
-/

namespace OMA.R_Erdos120_erdos_120_R2_H2_R1

open Filter Topology Erdos120

/-- Superlacunary sequences admitting arbitrarily long blocks with window-averaged
sub-polylogarithmic ratio growth. -/
def H1 : Prop :=
  ∀ a : ℕ → ℝ, StrictAnti a → (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
    Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 0) →
    (∀ η : ℝ, 0 < η → ∀ K₀ : ℕ, ∃ R : ℕ, 1 ≤ R ∧ ∀ N₀ : ℕ, 16 ≤ N₀ →
      ∃ k₀ : ℕ, K₀ ≤ k₀ ∧ ∃ N : ℕ, N₀ ≤ N ∧
        ∀ u v : ℕ, k₀ ≤ u → u + R ≤ v → v ≤ k₀ + N →
          a u / a v ≤ ((Real.log (N : ℝ)) ^ η) ^ (v - u)) →
    Erdos120For (Set.range a)

/-- Normalized fast-superlacunary core: every sufficiently long block at every offset contains
a window of width at least `R` whose average ratio exceeds `(Real.log N) ^ η`. -/
def H2 : Prop :=
  ∀ b : ℕ → ℝ, StrictAnti b → (∀ n, 0 < b n) → b 0 = 1 →
    (∀ n, b (n + 1) ≤ (1 / 2) * b n) →
    Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 0) →
    (∃ η : ℝ, 0 < η ∧ ∀ R : ℕ, 1 ≤ R → ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ k₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∃ u v : ℕ, k₀ ≤ u ∧ u + R ≤ v ∧ v ≤ k₀ + N ∧
          ((Real.log (N : ℝ)) ^ η) ^ (v - u) < b u / b v) →
    Erdos120For (Set.range b)

theorem main : H1 → H2 → OMA.R_Erdos120_erdos_120_R2.H2 := by
  intro hslow hfast a ha hpos hlim hratio
  by_cases hblock :
      ∀ η : ℝ, 0 < η → ∀ K₀ : ℕ, ∃ R : ℕ, 1 ≤ R ∧ ∀ N₀ : ℕ, 16 ≤ N₀ →
        ∃ k₀ : ℕ, K₀ ≤ k₀ ∧ ∃ N : ℕ, N₀ ≤ N ∧
          ∀ u v : ℕ, k₀ ≤ u → u + R ≤ v → v ≤ k₀ + N →
            a u / a v ≤ ((Real.log (N : ℝ)) ^ η) ^ (v - u)
  · exact hslow a ha hpos hlim hratio hblock
  · push Not at hblock
    obtain ⟨η, hη, K₀, hno⟩ := hblock
    have hhalf_ev : ∀ᶠ n in atTop, a (n + 1) / a n < (1 / 2 : ℝ) :=
      hratio.eventually (Iio_mem_nhds (by norm_num))
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hhalf_ev
    let K : ℕ := max K₀ K₁
    have hK0 : K₀ ≤ K := le_max_left K₀ K₁
    have hK1 : K₁ ≤ K := le_max_right K₀ K₁
    have haK_pos : 0 < a K := hpos K
    let b : ℕ → ℝ := fun n => (a K)⁻¹ * a (n + K)
    have hb_anti : StrictAnti b := by
      intro i j hij
      exact mul_lt_mul_of_pos_left (ha (Nat.add_lt_add_right hij K)) (inv_pos.mpr haK_pos)
    have hb_pos : ∀ n, 0 < b n := fun n => mul_pos (inv_pos.mpr haK_pos) (hpos (n + K))
    have hb0 : b 0 = 1 := by
      dsimp only [b]
      rw [zero_add, inv_mul_cancel₀ (ne_of_gt haK_pos)]
    have hb_half : ∀ n, b (n + 1) ≤ (1 / 2) * b n := by
      intro n
      have hdiv : a (n + K + 1) / a (n + K) < 1 / 2 := hK₁ (n + K) (by omega)
      have hmul : a (n + K + 1) < (1 / 2) * a (n + K) :=
        (div_lt_iff₀ (hpos (n + K))).mp hdiv
      have hle : a (n + 1 + K) ≤ (1 / 2) * a (n + K) := by
        have heq : n + 1 + K = n + K + 1 := by omega
        rw [heq]
        exact le_of_lt hmul
      dsimp only [b]
      have hinv : 0 < (a K)⁻¹ := inv_pos.mpr haK_pos
      nlinarith
    have hb_ratio : Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 0) := by
      have heq : (fun n => b (n + 1) / b n) = fun n => a (n + K + 1) / a (n + K) := by
        funext n
        dsimp only [b]
        have hidx : n + 1 + K = n + K + 1 := by omega
        rw [hidx, mul_div_mul_left _ _ (inv_ne_zero (ne_of_gt haK_pos))]
      rw [heq]
      exact hratio.comp (tendsto_add_atTop_nat K)
    have hb_jump : ∃ η' : ℝ, 0 < η' ∧ ∀ R : ℕ, 1 ≤ R → ∃ N₀ : ℕ, 16 ≤ N₀ ∧
        ∀ k₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∃ u v : ℕ, k₀ ≤ u ∧ u + R ≤ v ∧ v ≤ k₀ + N ∧
            ((Real.log (N : ℝ)) ^ η') ^ (v - u) < b u / b v := by
      refine ⟨η, hη, fun R hR => ?_⟩
      obtain ⟨N₀, hN₀, hjump⟩ := hno R hR
      refine ⟨N₀, hN₀, fun k₀ N hN => ?_⟩
      obtain ⟨u', v', hu', huv', hv', hlt⟩ := hjump (k₀ + K) (by omega) N hN
      refine ⟨u' - K, v' - K, by omega, by omega, by omega, ?_⟩
      have huK : u' - K + K = u' := by omega
      have hvK : v' - K + K = v' := by omega
      have hsub : v' - K - (u' - K) = v' - u' := by omega
      have hrat_eq : b (u' - K) / b (v' - K) = a u' / a v' := by
        dsimp only [b]
        rw [huK, hvK, mul_div_mul_left _ _ (inv_ne_zero (ne_of_gt haK_pos))]
      rw [hsub, hrat_eq]
      exact hlt
    have hb_good : Erdos120For (Set.range b) :=
      hfast b hb_anti hb_pos hb0 hb_half hb_ratio hb_jump
    have hshift_good : Erdos120For (Set.range (fun n => a (n + K))) := by
      have himg : (fun x => a K * x + 0) '' Set.range b = Set.range (fun n => a (n + K)) := by
        ext y
        simp only [Set.mem_image, Set.mem_range, b]
        constructor
        · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
          exact ⟨n, by field_simp [ne_of_gt haK_pos]; ring⟩
        · rintro ⟨n, rfl⟩
          exact ⟨(a K)⁻¹ * a (n + K), ⟨n, rfl⟩, by field_simp [ne_of_gt haK_pos]; ring⟩
      rw [← himg]
      exact OMA.R_Erdos120_erdos_120_R2.good_affine (a K) 0 (ne_of_gt haK_pos) hb_good
    exact OMA.R_Erdos120_erdos_120_R2.good_mono
      (by rintro _ ⟨n, rfl⟩; exact ⟨n + K, rfl⟩) hshift_good

end OMA.R_Erdos120_erdos_120_R2_H2_R1
