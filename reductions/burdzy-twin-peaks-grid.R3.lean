import OMAStatements.S_burdzy_twin_peaks_grid

/-!
Reduction R3 for `burdzy-twin-peaks-grid`.

Splits the convergence in probability `probFar n ε → 0` by parity of the grid side length `n`:
* `H1`: convergence along even grid sizes `n = 2k`;
* `H2`: convergence along odd grid sizes `n = 2k + 1`.
-/

namespace OMA.R_burdzy_twin_peaks_grid_R3

open Filter Topology OMA.S_burdzy_twin_peaks_grid

/-- Convergence `probFar (2k) ε → 0` along even grid sizes. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun k : ℕ => probFar (2 * k) ε) atTop (𝓝 0)

/-- Convergence `probFar (2k + 1) ε → 0` along odd grid sizes. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun k : ℕ => probFar (2 * k + 1) ε) atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_burdzy_twin_peaks_grid.main := by
  intro h1 h2 ε hε
  have hev := h1 ε hε
  have hodd := h2 ε hε
  rw [Filter.tendsto_def] at hev hodd ⊢
  intro s hs
  have h1s := hev s hs
  have h2s := hodd s hs
  rw [Filter.mem_atTop_sets] at h1s h2s ⊢
  obtain ⟨N₁, hN₁⟩ := h1s
  obtain ⟨N₂, hN₂⟩ := h2s
  refine ⟨2 * max N₁ N₂, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hke : n = 2 * k := by omega
    rw [hke]
    exact hN₁ k (by omega)
  · rw [hk]
    exact hN₂ k (by omega)

end OMA.R_burdzy_twin_peaks_grid_R3
