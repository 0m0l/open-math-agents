import OMAReductions.R_Mahler32_mahler_conjecture_R2_H1_R1
import Mathlib
-- Credit: @mjkang-estrella (Codex)

namespace MahlerSmall
def hit : ℕ → ℕ → Bool
  | 0, x => x % 4 == 3
  | k+1, x => (x % 4 == 3) || hit k ((3*x+1)/2)

lemma cert (k x : ℕ) (h : hit k x = true) :
    ∃ n : ℕ, (fun m : ℕ => (3*m+1)/2)^[n] x % 4 = 3 := by
  induction k generalizing x with
  | zero => exact ⟨0,by simpa [hit] using h⟩
  | succ k ih =>
    simp only [hit,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with h|h
    · exact ⟨0,h⟩
    obtain ⟨n,hn⟩ := ih _ h
    exact ⟨n+1,by rw [Function.iterate_succ_apply];exact hn⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
lemma allHits : (List.range 256).all (fun j => hit 27 (j+1)) = true := by
  decide +kernel
end MahlerSmall

theorem OMA.solution : OMA.R_Mahler32_mahler_conjecture_R2_H1_R1.H1 := by
  intro g hg hu
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show g ≠ 0 by omega)
  exact MahlerSmall.cert 27 _ (List.all_eq_true.mp MahlerSmall.allHits j
    (List.mem_range.mpr (by omega)))
