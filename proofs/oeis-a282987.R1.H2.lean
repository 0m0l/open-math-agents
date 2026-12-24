import OMAReductions.R_oeis_a282987_R1

/-! oeis-a282987.R1.H2: the first 38 values of `a`, by a bit-parallel simulation of Rule 541 on the
box [-75, 75]^2 packed into one natural number (bit `(j + 75) * 151 + i + 75` is the cell `(i, j)`).
After `t` steps the packed state agrees with `cell 541 t` at distance `t` from the border. -/

namespace OMA.P_oeis_a282987_R1_H2

open OMA.S_oeis_a282987

def F (c x y u v : ℕ) : ℕ :=
  (x &&& y &&& (u ||| v) ||| u &&& v &&& (x ||| y) ||| c ^^^ c &&& (x ^^^ y ^^^ u ^^^ v)) ^^^
    (2 ^ 22801 - 1) ||| c &&& x &&& y &&& u &&& v

theorem F_bit (c x y u v q : ℕ) (hq : q < 22801) :
    (F c x y u v).testBit q = Nat.testBit 541 ((c.testBit q).toNat + 2 * ((x.testBit q).toNat +
      (y.testBit q).toNat + (u.testBit q).toNat + (v.testBit q).toNat)) := by
  simp only [F, Nat.testBit_lor, Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    decide_eq_true hq]
  cases c.testBit q <;> cases x.testBit q <;> cases y.testBit q <;> cases u.testBit q <;>
    cases v.testBit q <;> rfl

def G : ℕ → ℕ
  | 0 => 2 ^ 11400
  | t + 1 => F (G t) (G t >>> 1) (G t <<< 1) (G t >>> 151) (G t <<< 151)

theorem inv (t : ℕ) : ∀ i j : ℤ, t ≤ i + 75 → i + t ≤ 75 → t ≤ j + 75 → j + t ≤ 75 →
    cell 541 t i j = (G t).testBit ((j + 75) * 151 + i + 75).toNat := by
  induction t with
  | zero => intro i j _ _ _ _; simp only [G, cell, Nat.testBit_two_pow, decide_eq_decide]; omega
  | succ t ih =>
    intro i j _ _ _ _
    simp (disch := omega) only [cell, G, F_bit, ih, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
      decide_eq_true, Bool.true_and]
    with_reducible congr <;> omega

theorem A (n : ℕ) (hn : n < 38) : a n = ∑ k ∈ Finset.range (n + 1),
    if (G n).testBit ((0 + 75) * 151 + (k : ℤ) + 75).toNat then (2 : ℤ) ^ (n - k) else 0 :=
  Finset.sum_congr rfl fun k hk => by rw [inv] <;> simp at hk <;> omega

end OMA.P_oeis_a282987_R1_H2

theorem OMA.solution : OMA.R_oeis_a282987_R1.H2 := fun n hn => by
  rw [OMA.P_oeis_a282987_R1_H2.A n hn]
  revert n
  decide +kernel
