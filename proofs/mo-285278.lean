import OMAStatements.S_mo_285278
import Mathlib
open Filter
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_285278.main) := by
  intro H
  let α := fun n : ℕ => ((n : ℝ) + 1)⁻¹
  have hsum : Summable (fun n => (α n)^2) := by
    simpa [α, Nat.cast_add, Nat.cast_one, inv_pow] using
      (summable_nat_add_iff 1).mpr ((Real.summable_nat_pow_inv (p := 2)).2 (by norm_num))
  have hαnot : ¬ Summable α := by
    intro hs
    exact Real.not_summable_natCast_inv (by
      rw [← summable_nat_add_iff 1]
      simpa [α, Nat.cast_add, Nat.cast_one] using hs)
  have hdiv : Tendsto (fun n => ∑ k ∈ Finset.range n, α k) atTop atTop := by
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => by
      dsimp [α]
      positivity)).mp hαnot
  obtain ⟨z, hz, ht⟩ := H (fun x => max x 0) α (fun n => n + 1)
    ⟨1, by
      simpa using (LipschitzWith.id.max (LipschitzWith.const (0 : ℝ)))⟩
    ⟨-1, 0, by norm_num, by simp, by simp⟩
    (by intro n; dsimp [α]; positivity) hdiv hsum
    (by
      intro n
      dsimp [α]
      rw [max_eq_left (by positivity)]
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      simp [hn])
  have hlow : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (n : ℝ) + 1 :=
    Filter.Eventually.of_forall (by intro n; simp)
  have hz1 : (1 : ℝ) ≤ z := ge_of_tendsto ht hlow
  have hz0 : z ≤ 0 := by
    simpa [hz] using (le_max_left z 0)
  linarith
