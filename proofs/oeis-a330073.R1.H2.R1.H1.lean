import OMAReductions.R_oeis_a330073_R1_H2_R1
import Mathlib

/-! Agent: codex
Model: gpt-6.2-astra

A bounded affine simulation for the residue classes in this reduction.
-/

open OMA.S_oeis_a330073

namespace A330073Independent




def step (a b : ℕ) : ℕ × ℕ :=
  if b % 5 = 0 then (a / 5, b / 5) else (a / 5 + a, b / 5 + b + 1)


def good (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (a ≤ 3125 ∧ b < r)
  | k+1, a, b => if a ≤ 3125 ∧ b < r then true else
       decide (a % 5 = 0) && good r k (step a b).1 (step a b).2

lemma simulation (a b q : ℕ) (ha : a % 5 = 0) :
    ∃ k : ℕ, (f^[k]) (a*q+b) = (step a b).1*q+(step a b).2 := by
  have ae : a = 5*(a/5) := by omega
  have aq : a*q = 5*((a/5)*q) := by calc
    a*q = (5*(a/5))*q := congrArg (· * q) ae
    _ = _ := by ring
  have md : (a*q+b)%5 = b%5 := by rw [aq]; omega
  have dv : (a*q+b)/5 = (a/5)*q+b/5 := by rw [aq]; omega
  by_cases hb : b%5=0
  · refine ⟨1, ?_⟩
    simp only [Function.iterate_one, f, md, hb, if_true, dv, step]
  · refine ⟨2, ?_⟩
    change f (f (a*q+b)) = _
    have ff : f (a*q+b) = 5*((a*q+b)/5+(a*q+b)+1) := by simp [f, md, hb]
    rw [ff]
    simp only [f, Nat.mul_mod_right, if_true, Nat.mul_div_cancel_left _ (by decide : 0 < 5)]
    simp only [step, hb, if_false]
    rw [dv]
    ring

lemma good_sound (r k a b q : ℕ) (hg : good r k a b = true) :
    ∃ j, (f^[j]) (a*q+b) < 3125*q+r := by
  have done (c d : ℕ) (hc : c ≤ 3125) (hd : d < r) : c*q+d < 3125*q+r := by
    have := Nat.mul_le_mul_right q hc
    omega
  induction k generalizing a b with
  | zero =>
    have h := of_decide_eq_true hg
    exact ⟨0, done a b h.1 h.2⟩
  | succ k ih =>
    by_cases h : a ≤ 3125 ∧ b < r
    · exact ⟨0, done a b h.1 h.2⟩
    · have hh : a % 5 = 0 ∧ good r k (step a b).1 (step a b).2 = true := by
        simpa only [good, if_neg h, Bool.and_eq_true, decide_eq_true_eq] using hg
      obtain ⟨j, hj⟩ := simulation a b q hh.1
      obtain ⟨l, hl⟩ := ih _ _ hh.2
      exact ⟨l+j, by rw [Function.iterate_add_apply, hj]; exact hl⟩

end A330073Independent

theorem OMA.solution : OMA.R_oeis_a330073_R1_H2_R1.H1 := by
  intro y _ _ hy
  have hg : A330073Independent.good (y % 3125) 5 3125 (y % 3125) = true := by
    generalize he : y % 3125 = r at hy ⊢
    clear he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    repeat' (first | (subst r; decide) | (rcases hy with hy | hy))
  simpa only [Nat.div_add_mod] using
    A330073Independent.good_sound (y % 3125) 5 3125 (y % 3125) (y / 3125) hg
