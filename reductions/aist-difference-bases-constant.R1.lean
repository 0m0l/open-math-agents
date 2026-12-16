import OMAStatements.S_aist_difference_bases_constant

/-!
Separates the difference-bases constant theorem into even-index convergence (`H1`),
odd-index convergence (`H2`), and the Leech–Golay numerical enclosure (`H3`), recombining
convergence via `Filter.tendsto_def`.
-/

namespace OMA.R_aist_difference_bases_constant_R1

open Filter Topology OMA.S_aist_difference_bases_constant

/-- Convergence along even indices `n = 2 * k`. -/
def H1 : Prop :=
  Tendsto (fun k : ℕ => (Δ (2 * k) : ℝ) ^ 2 / ((2 * k : ℕ) : ℝ)) atTop (𝓝 C)

/-- Convergence along odd indices `n = 2 * k + 1`. -/
def H2 : Prop :=
  Tendsto (fun k : ℕ => (Δ (2 * k + 1) : ℝ) ^ 2 / ((2 * k + 1 : ℕ) : ℝ)) atTop (𝓝 C)

/-- Leech lower bound and Golay–Wichmann upper bound on `C`. -/
def H3 : Prop :=
  leechBound ≤ C ∧ C ≤ (360 : ℝ) ^ 2 / 49109

theorem main : H1 → H2 → H3 → type_of% @OMA.S_aist_difference_bases_constant.main := by
  intro h1 h2 h3
  refine ⟨?_, h3⟩
  unfold H1 at h1
  unfold H2 at h2
  rw [Filter.tendsto_def] at h1 h2 ⊢
  intro s hs
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (h1 s hs)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (h2 s hs)
  refine Filter.eventually_atTop.mpr ⟨2 * max N1 N2 + 2, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hN1 k (by omega)
  · exact hN2 k (by omega)

end OMA.R_aist_difference_bases_constant_R1
