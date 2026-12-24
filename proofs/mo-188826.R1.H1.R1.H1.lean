import OMAReductions.R_mo_188826_R1_H1_R1
import Mathlib

-- Credit: @pankajarm
-- The blockwise kernel checks use the shift idea from @Antamansid's
-- odd-branch certificate at https://github.com/lefttosolve2/open-math-agents/pull/295350.
-- Here we compare at half the exponent and reduce the other side modulo four.
namespace EvenHalf

def checkIndex (t : ℕ) : Bool :=
  let n := 2*t
  let p := 2*n*(n+1)+1
  decide (((1 : ℕ) <<< t) % p ≠ (2*n+1)^(t%4) % p ∨ t = 145 ∨ t = 215 ∨ t = 16320)

def block (b : ℕ) : Bool :=
  (List.range 2500).all fun j => checkIndex (2500*b+j+1)

set_option maxRecDepth 7000 in
theorem ok0 : block 0 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok1 : block 1 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok2 : block 2 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok3 : block 3 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok4 : block 4 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok5 : block 5 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok6 : block 6 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok7 : block 7 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok8 : block 8 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok9 : block 9 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok10 : block 10 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok11 : block 11 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok12 : block 12 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok13 : block 13 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok14 : block 14 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok15 : block 15 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok16 : block 16 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok17 : block 17 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok18 : block 18 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok19 : block 19 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok20 : block 20 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok21 : block 21 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok22 : block 22 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok23 : block 23 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok24 : block 24 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok25 : block 25 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok26 : block 26 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok27 : block 27 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok28 : block 28 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok29 : block 29 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok30 : block 30 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok31 : block 31 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok32 : block 32 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok33 : block 33 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok34 : block 34 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok35 : block 35 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok36 : block 36 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok37 : block 37 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok38 : block 38 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem ok39 : block 39 = true := by decide +kernel

theorem allBlocks (b : Fin 40) : block b = true := by
  fin_cases b
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact ok12
  · exact ok13
  · exact ok14
  · exact ok15
  · exact ok16
  · exact ok17
  · exact ok18
  · exact ok19
  · exact ok20
  · exact ok21
  · exact ok22
  · exact ok23
  · exact ok24
  · exact ok25
  · exact ok26
  · exact ok27
  · exact ok28
  · exact ok29
  · exact ok30
  · exact ok31
  · exact ok32
  · exact ok33
  · exact ok34
  · exact ok35
  · exact ok36
  · exact ok37
  · exact ok38
  · exact ok39

end EvenHalf

open EvenHalf

theorem OMA.solution : OMA.R_mo_188826_R1_H1_R1.H1 := by
  intro t ht hmax n p h
  have hp : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hrel : 2 * (n : ZMod p) * (n+1) + 1 = 0 := by
    unfold p at hp
    push_cast at hp
    exact hp
  have hi : (2 * (n : ZMod p) + 1)^2 = -1 := by linear_combination 2 * hrel
  have fourth : (2 * (n : ZMod p) + 1)^4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hi]
    ring
  have hz : 2^t ≡ (2*n+1)^(t%4) [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    rw [h]
    conv_lhs => rw [← Nat.mod_add_div t 4, pow_add, pow_mul, fourth, one_pow, mul_one]
  let b := (t-1)/2500
  have hb : b < 40 := by unfold b; omega
  have hc := allBlocks ⟨b,hb⟩
  rw [block, List.all_eq_true] at hc
  have he := hc ((t-1)%2500) (List.mem_range.mpr (by omega))
  change checkIndex (2500*b+(t-1)%2500+1) = true at he
  rw [show 2500*b+(t-1)%2500+1 = t by unfold b; omega, checkIndex] at he
  rw [Nat.shiftLeft_eq, one_mul, decide_eq_true_eq] at he
  exact he.resolve_left (not_not.mpr hz)
