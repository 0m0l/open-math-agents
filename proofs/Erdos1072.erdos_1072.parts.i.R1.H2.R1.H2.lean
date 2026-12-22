import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R1_H2_R1

-- Step Erdos1072.erdos_1072.parts.i.R1.H2.R1.H2: hypothesis H2 of reduction
-- Erdos1072.erdos_1072.parts.i.R1.H2.R1
-- Credit: @eraZnus
-- Wilson reflection by induction on b: the base case b = 0 is Wilson's theorem, and since
-- a + 1 ≡ -(b + 1) (mod p), (a + 1)! b! = -(a! (b + 1)!).

open Nat

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_i_R1_H2_R1.H2 := by
  intro p a b hp hab
  haveI := Fact.mk hp
  induction b generalizing a with
  | zero =>
    have : a = p - 1 := by omega
    subst this
    simp [ZMod.wilsons_lemma]
  | succ b ih =>
    have h := ih (a + 1) (by omega)
    have hcast : ((a + 1 : ℕ) : ZMod p) = -((b + 1 : ℕ) : ZMod p) := by
      have hz : ((a + 1 + (b + 1) : ℕ) : ZMod p) = 0 := by
        rw [show a + 1 + (b + 1) = p by omega]
        exact ZMod.natCast_self p
      rw [Nat.cast_add] at hz
      exact eq_neg_of_add_eq_zero_left hz
    rw [Nat.factorial_succ, Nat.cast_mul, hcast] at h
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    linear_combination -h
