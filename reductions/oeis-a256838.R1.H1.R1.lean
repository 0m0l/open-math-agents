import OMAReductions.R_oeis_a256838_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a256838.R1 at b = 0.
  For b ≤ 0, t = 1 gives t > b, Q = {2}, and 1 ∈ Ico 1 2 satisfies
  Nat.Coprime 1 100 and ¬ 2 ∣ 1^2 + 10000 = 10001. Thus {1} ⊆ S and 1^2 ≤ S.card.
  The leftover is every b > 0.
-/

namespace OMA.R_oeis_a256838_R1_H1_R1

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 0 → ∃ t > b,
    let Q := (Finset.range (2 * t ^ 2 + 1)).filter (fun q => q.Prime ∧ q % 4 ≠ 3)
    let S := (Finset.Ico (t ^ 3) (2 * t ^ 3)).filter
      (fun n => n.Coprime 100 ∧ ∀ q ∈ Q, ¬ q ∣ n ^ 2 + 10000)
    t ^ 2 ≤ S.card

def H2 : Prop :=
  ∀ b : ℕ, 0 < b → ∃ t > b,
    let Q := (Finset.range (2 * t ^ 2 + 1)).filter (fun q => q.Prime ∧ q % 4 ≠ 3)
    let S := (Finset.Ico (t ^ 3) (2 * t ^ 3)).filter
      (fun n => n.Coprime 100 ∧ ∀ q ∈ Q, ¬ q ∣ n ^ 2 + 10000)
    t ^ 2 ≤ S.card

theorem H1_holds : H1 := by
  intro b hb
  refine ⟨1, by omega, ?_⟩
  dsimp only
  rw [show (1 : ℕ) ^ 2 = 1 by norm_num]
  apply Finset.one_le_card.mpr
  refine ⟨1, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  intro q hq
  rw [Finset.mem_filter, Finset.mem_range] at hq
  have hq2 : q = 2 := by
    have := hq.2.1.two_le
    omega
  subst hq2
  norm_num

theorem main : H1 → H2 → OMA.R_oeis_a256838_R1.H1 := by
  intro h1 h2 b
  rcases Nat.lt_or_ge 0 b with h | h
  · exact h2 b h
  · exact h1 b h

end OMA.R_oeis_a256838_R1_H1_R1
