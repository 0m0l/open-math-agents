import OMAReductions.R_oeis_a328418_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a328418_R1.H1 := by
  intro g hg
  have : NeZero (2 * g) := ⟨by omega⟩
  have hu : IsUnit (-1 : ZMod (2 * g)) := isUnit_one.neg
  obtain ⟨p, _, hpp, hpq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu 0
  have hdvd : 2 * g ∣ p + 1 := by
    rw [← CharP.cast_eq_zero_iff (ZMod (2 * g)) (2 * g)]
    push_cast
    rw [hpq]
    ring
  obtain ⟨x, hx⟩ := hdvd
  refine ⟨x, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos x with h | h
    · subst h
      omega
    · exact h
  · have h2 : 2 * (g * x) - 1 = p := by
      rw [← mul_assoc, ← hx]
      omega
    rw [h2]
    exact hpp
