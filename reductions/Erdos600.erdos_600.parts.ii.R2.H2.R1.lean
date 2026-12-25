import OMAReductions.R_Erdos600_erdos_600_parts_ii_R2

/-!
Split tail 2 ≤ r at r = 302.
-/

namespace OMA.R_Erdos600_erdos_600_parts_ii_R2_H2_R1

open Filter
open scoped Topology

def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → r ≤ 302 → (Tendsto (fun n : ℕ ↦ (Erdos600.eFunction n (r + 1) : ℝ) /
      (Erdos600.eFunction n r : ℝ)) atTop (𝓝 1)) →
    Tendsto (fun n : ℕ ↦ (Erdos600.eFunction n ((r + 1) + 1) : ℝ) /
      (Erdos600.eFunction n (r + 1) : ℝ)) atTop (𝓝 1)

def H2 : Prop :=
  ∀ r : ℕ, 302 < r → (Tendsto (fun n : ℕ ↦ (Erdos600.eFunction n (r + 1) : ℝ) /
      (Erdos600.eFunction n r : ℝ)) atTop (𝓝 1)) →
    Tendsto (fun n : ℕ ↦ (Erdos600.eFunction n ((r + 1) + 1) : ℝ) /
      (Erdos600.eFunction n (r + 1) : ℝ)) atTop (𝓝 1)

theorem main : H1 → H2 → OMA.R_Erdos600_erdos_600_parts_ii_R2.H2 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 302
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_Erdos600_erdos_600_parts_ii_R2_H2_R1
