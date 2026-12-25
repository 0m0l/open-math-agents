import OMAReductions.R_oeis_a249949_R1

/-!
Split tail 1 ≤ k at k = 301.
-/

namespace OMA.R_oeis_a249949_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 301 → Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter
          (fun n => OMA.S_oeis_a249949.a n = k)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (2 / (3 : ℝ) ^ k))

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter
          (fun n => OMA.S_oeis_a249949.a n = k)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (2 / (3 : ℝ) ^ k))

theorem main : H1 → H2 → OMA.R_oeis_a249949_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 301
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a249949_R1_H2_R1
