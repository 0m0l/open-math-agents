import OMAReductions.R_oeis_a268913_R1

-- Previous proof credited @1468mikasa (#186914); shortened by @cgaray using Claude Code.

-- Credit: @1468mikasa
-- One explicit matrix for each odd sum from 113 through 195.
namespace OMA.A268913Small

open OMA.S_oeis_a268913 (IsPrimeSemimagic)

def square (k : Fin 42) : Fin 3 → Fin 3 → ℕ :=
  let n := 113 + 2 * k.val
  let v : Fin 4 → ℕ := ![
    ![97, 3, 5, 79], ![89, 3, 7, 29], ![83, 5, 11, 59], ![103, 3, 5, 97], ![101, 3, 7, 71],
    ![89, 5, 11, 71], ![109, 3, 5, 79], ![107, 3, 7, 83], ![101, 5, 11, 71], ![109, 3, 5,
    97], ![113, 3, 7, 107], ![107, 5, 11, 83], ![103, 3, 5, 73], ![113, 3, 7, 89], ![113, 5,
    11, 83], ![127, 3, 5, 109], ![113, 3, 13, 89], ![113, 5, 11, 89], ![127, 3, 5, 103],
    ![131, 3, 7, 107], ![107, 5, 17, 47], ![139, 3, 5, 109], ![137, 3, 7, 113], ![131, 5,
    11, 101], ![139, 3, 5, 127], ![137, 3, 7, 113], ![137, 5, 11, 113], ![151, 3, 5, 61],
    ![149, 3, 7, 53], ![137, 5, 11, 107], ![157, 3, 5, 139], ![149, 3, 7, 89], ![149, 5, 11,
    113], ![163, 3, 5, 157], ![137, 3, 7, 131], ![149, 5, 11, 131], ![163, 3, 5, 151],
    ![167, 3, 7, 137], ![137, 5, 23, 113], ![157, 3, 5, 127], ![173, 3, 7, 167], ![167, 5,
    11, 83]] k
  ![![v 0, v 1, n - v 0 - v 1], ![v 2, v 3, n - v 2 - v 3],
    ![n - v 0 - v 2, n - v 1 - v 3, v 0 + v 1 + v 2 + v 3 - n]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma square_correct : ∀ k : Fin 42, IsPrimeSemimagic (square k) (113 + 2 * k.val) := by
  unfold IsPrimeSemimagic Function.Injective
  decide

end OMA.A268913Small

theorem OMA.solution : OMA.R_oeis_a268913_R1.H1 := by
  intro n odd lo hi
  obtain ⟨m, hm⟩ := odd
  let k : Fin 42 := ⟨m - 56, by omega⟩
  have value : 113 + 2 * k.val = n := by dsimp [k]; omega
  exact ⟨OMA.A268913Small.square k, value ▸ OMA.A268913Small.square_correct k⟩
