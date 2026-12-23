import OMAStatements.S_itp_deletion_channel

/-!
Splits existence of the binary deletion channel capacity limit across the low-deletion
regime `0 < d ≤ 1 / 2` (`H1`) and the high-deletion regime `1 / 2 < d < 1` (`H2`).
-/

namespace OMA.R_itp_deletion_channel_R1

open Filter Topology OMA.S_itp_deletion_channel

/-- Low-deletion regime `0 < d ≤ 1 / 2`. -/
def H1 : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ 1 / 2 →
    ∃ C : ℝ, Tendsto (fun n : ℕ => capacitySeq d n) atTop (𝓝 C)

/-- High-deletion regime `1 / 2 < d < 1`. -/
def H2 : Prop :=
  ∀ d : ℝ, 1 / 2 < d → d < 1 →
    ∃ C : ℝ, Tendsto (fun n : ℕ => capacitySeq d n) atTop (𝓝 C)

theorem main : H1 → H2 → type_of% @OMA.S_itp_deletion_channel.main := by
  intro h1 h2 d ⟨hd0, hd1⟩
  by_cases hle : d ≤ 1 / 2
  · exact h1 d hd0 hle
  · exact h2 d (lt_of_not_ge hle) hd1

end OMA.R_itp_deletion_channel_R1
