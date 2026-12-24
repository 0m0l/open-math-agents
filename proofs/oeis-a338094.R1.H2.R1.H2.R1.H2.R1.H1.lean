import OMAReductions.R_oeis_a338094_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a338094.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A338094
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d2386fc793f2a2b2f7d3392038ab4fcd9bc94d7/proofs/oeis-a334086.R1.H1.lean

/-!
# A bounded set of centers for the whole interval

Use z = 2i and w = 2j+1. In terms of n this leaves a sum of
2i², 2j(j+1), and a translation by 4ᵉ + d². Even at the upper
end six exponents and displacements at most seventeen suffice.
Bit k records attainment of k, with no hashing or wraparound.
-/

namespace SixCenters

private def collect (count : ℕ) (f : ℕ → ℕ) :=
  (List.range count).foldl (fun a x => a ||| f x) 0

private theorem read_union (count : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (collect count f).testBit i = true ↔ ∃ x < count, (f x).testBit i = true := by
  have aux (l : List ℕ) (a : ℕ) :
      (l.foldl (fun b x => b ||| f x) a).testBit i = true ↔
        a.testBit i = true ∨ ∃ x ∈ l, (f x).testBit i = true := by
    induction l generalizing a with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih,Nat.testBit_or,Bool.or_eq_true]
      simp only [List.mem_cons]
      grind
  simpa [collect] using aux (List.range count) 0

private def squares := collect 725 fun i => 1 <<< (2*i^2)
private def pairs := collect 724 fun j => squares <<< (2*j*(j+1))
private def shifts (e : ℕ) :=
  collect (min (2^e) 17 + 1) fun d => pairs <<< (4^e + d^2)
private def coverage := collect 6 fun i => shifts (i+1)

private theorem undo {b j k : ℕ} (h : (b <<< j).testBit k = true) :
    ∃ l, b.testBit l = true ∧ k = l + j := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨k-j,h.2,by omega⟩

private def prefixBits (k : ℕ) := ((1:ℕ) <<< k)-1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem complete : (coverage ||| prefixBits 451) &&& prefixBits 1048577 =
    prefixBits 1048577 := by decide +kernel

private theorem readPrefix (k n : ℕ) : (prefixBits k).testBit n = decide (n < k) := by
  rw [prefixBits,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]

private theorem bit {n : ℕ} (lo : 450 < n) (hi : n ≤ 1048576) :
    coverage.testBit n = true := by
  have e := congrArg (fun s : ℕ => s.testBit n) complete
  have small : (prefixBits 451).testBit n = false := by
    rw [readPrefix,decide_eq_false_iff_not]
    omega
  have large : (prefixBits 1048577).testBit n = true := by
    rw [readPrefix,decide_eq_true_eq]
    omega
  simpa only [Nat.testBit_and,Nat.testBit_or,small,large,Bool.or_false,Bool.and_true] using e

theorem bounded {n : ℕ} (lo : 450 < n) (hi : n ≤ 1048576) :
    ∃ e d z w : ℕ, 0 < e ∧ e ≤ 6 ∧ d ≤ 17 ∧ d ≤ 2^e ∧
      2*n+1 = 2*(4^e+d^2)+z^2+w^2 := by
  have s := bit lo hi
  rw [coverage,read_union] at s
  obtain ⟨r,rlt,h⟩ := s
  rw [shifts,read_union] at h
  obtain ⟨d,dl,h⟩ := h
  obtain ⟨m,hm,rfl⟩ := undo h
  rw [pairs,read_union] at hm
  obtain ⟨j,_,h⟩ := hm
  obtain ⟨l,hl,rfl⟩ := undo h
  rw [squares,read_union] at hl
  obtain ⟨i,_,h⟩ := hl
  obtain ⟨s,hs,rfl⟩ := undo h
  have zero : s=0 := by
    have eq : ((2:ℕ)^0).testBit s = true := hs
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at eq
    omega
  subst s
  exact ⟨r+1,d,2*i,2*j+1,by omega,by omega,by omega,by omega,by ring⟩

end SixCenters

theorem OMA.solution : OMA.R_oeis_a338094_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  obtain ⟨e,d,z,w,h,_,_,l,f⟩ := SixCenters.bounded lo hi
  exact ⟨e,d,z,w,h,l,f⟩
