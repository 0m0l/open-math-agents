import OMAReductions.R_Erdos398_erdos_398_R3
import Mathlib.NumberTheory.Wilson
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! The prime-congruence exclusion for Brocard's problem. -/

-- Credit: @bigdegenenergy
open Nat

theorem OMA.solution : OMA.R_Erdos398_erdos_398_R3.H1 := by
  intro n hp hres m heq
  let : Fact (n + 2).Prime := ⟨hp⟩
  have hp2 : n + 2 ≠ 2 := by omega
  have hpred : n + 2 - 1 = n + 1 := by omega
  have hw := ZMod.wilsons_lemma (n + 2)
  rw [hpred, Nat.factorial_succ, Nat.cast_mul] at hw
  have hlast : ((n + 1 : ℕ) : ZMod (n + 2)) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    calc
      ((n + 1 : ℕ) : ZMod (n + 2)) + 1 = ((n + 1 + 1 : ℕ) : ZMod (n + 2)) := by
        simp only [Nat.cast_add, Nat.cast_one]
      _ = 0 := ZMod.natCast_self (n + 2)
  have hf : (n ! : ZMod (n + 2)) = 1 := by
    rw [hlast, neg_one_mul] at hw
    exact neg_injective hw
  have hm : (2 : ZMod (n + 2)) = (m : ZMod (n + 2)) ^ 2 := by
    have hc := congrArg (fun x : ℕ => (x : ZMod (n + 2))) heq
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hf, one_add_one_eq_two] using hc
  have hs : IsSquare (2 : ZMod (n + 2)) := ⟨m, hm.trans (pow_two _)⟩
  have hr := (ZMod.exists_sq_eq_two_iff hp2).mp hs
  omega
