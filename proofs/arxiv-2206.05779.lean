import OMAStatements.S_arxiv_2206_05779
import Mathlib

namespace X220605779
open OMA.S_arxiv_2206_05779

theorem dyad_approx (r : ℝ) (n : ℕ) : ∃ q : Dyad, dist (dyadValue q) r < error n := by
  refine ⟨(⌊r * 2 ^ (n + 1)⌋, n + 1), ?_⟩
  have hp : (0:ℝ) < 2 ^ (n + 1) := by positivity
  have h1 := Int.floor_le (r * 2 ^ (n + 1))
  have h2 := Int.lt_floor_add_one (r * 2 ^ (n + 1))
  have e : dyadValue (⌊r * 2 ^ (n + 1)⌋, n + 1) - r
      = ((⌊r * 2 ^ (n + 1)⌋ : ℝ) - r * 2 ^ (n + 1)) / 2 ^ (n + 1) := by
    simp only [dyadValue]; field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  have e2 : error n * 2 ^ (n + 1) = 2 := by
    simp only [error]; rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
  rw [e2, abs_lt]; constructor <;> linarith

theorem oracle_exists {k : ℕ} (x : Fin k → ℝ) : ∃ o : ℕ → Fin k → Dyad, IsOracle x o := by
  choose q hq using fun (p : ℕ × Fin k) => dyad_approx (x p.2) p.1
  refine ⟨fun n i => q (n, i), fun n => ?_⟩
  have hpos : 0 < error n := by simp only [error]; positivity
  rw [dist_pi_lt_iff hpos]
  intro i
  exact hq (n, i)

theorem margin (g : ℕ → ℝ) (hg : ∀ j, 0 < g j) : ∀ N : ℕ, ∃ δ > 0, ∀ j < N, δ ≤ g j := by
  intro N
  induction N with
  | zero => exact ⟨1, one_pos, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    refine ⟨min δ (g N), lt_min hδ (hg N), fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact (min_le_left _ _).trans (h j hj)
    · subst hj; exact min_le_right _ _

end X220605779

open OMA.S_arxiv_2206_05779 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05779.main := by
  intro k S f run hfinite hcorrect
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * error n < ε := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1/2:ℝ) < 1)
    exact ⟨n, by simp only [error]; linarith⟩
  obtain ⟨o, ho⟩ := X220605779.oracle_exists x.val
  obtain ⟨q, hq, hqx⟩ := hcorrect x o ho n
  obtain ⟨N, hN⟩ := hfinite n o q hq
  obtain ⟨δ, hδ, hδN⟩ := X220605779.margin (fun j => error j - dist (value (o j)) x.val)
    (fun j => sub_pos.mpr (ho j)) N
  refine ⟨δ, hδ, fun y hy => ?_⟩
  rw [Subtype.dist_eq] at hy
  obtain ⟨oy, hoy⟩ := X220605779.oracle_exists y.val
  let o' : ℕ → Fin k → Dyad := fun j => if j < N then o j else oy j
  have ho' : IsOracle y.val o' := by
    intro j
    by_cases hj : j < N
    · simp only [o', if_pos hj]
      have := hδN j hj
      calc dist (value (o j)) y.val ≤ dist (value (o j)) x.val + dist x.val y.val := dist_triangle _ _ _
        _ < error j := by rw [dist_comm] at hy; linarith
    · simp only [o', if_neg hj]; exact hoy j
  have hrun : run n o' = some q := hN o' (fun j hj => if_pos hj)
  obtain ⟨q', hq', hqy⟩ := hcorrect y o' ho' n
  rw [hrun] at hq'
  cases hq'
  calc dist (f y) (f x) ≤ dist (f y) (value q) + dist (value q) (f x) := dist_triangle _ _ _
    _ < error n + error n := by rw [dist_comm] at hqy; exact add_lt_add hqy hqx
    _ < ε := by linarith
