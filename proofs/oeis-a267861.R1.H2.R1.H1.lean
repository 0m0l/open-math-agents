import OMAReductions.R_oeis_a267861_R1_H2_R1
import Mathlib

-- Step oeis-a267861.R1.H2.R1.H1
-- Credit: @damred

/-!
For the finite part of Zhi-Wei Sun's quartic problem (OEIS A267861),
compute reachability in the kernel with a bit at position n for each sum n.
Shifting a row by c*i^4 adds that term to every represented number;
taking a bitwise union allows any of the chosen values of i.

The homogeneous form alone covers the interval except for 83 entries.
Their predecessors by 2 are covered, as are the 15 required multiples
by 16. For all other inputs, double each variable to multiply by 16.
-/

namespace QuarticWindow

def Rep (n : ℕ) : Prop :=
  ∃ u v w x y z : ℕ, n = u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4

def extend (row c : ℕ) : ℕ → ℕ
  | 0 => row
  | i + 1 => extend row c i ||| (row <<< (c * (i+1)^4))

lemma extend_sound (row c bound n : ℕ) (h : (extend row c bound).testBit n = true) :
    ∃ a b : ℕ, row.testBit a = true ∧ n = a + c * b^4 := by
  induction bound with
  | zero => exact ⟨n, 0, h, by simp⟩
  | succ i ih =>
    rw [extend, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨_, i + 1, h.2, (Nat.sub_add_cancel h.1).symm⟩

def row : ℕ :=
  extend (extend (extend (extend (extend (extend 1 1 47) 1 47) 2 39) 3 35) 4 33) 6 30

lemma row_sound (n : ℕ) (h : row.testBit n = true) : Rep n := by
  unfold row at h
  obtain ⟨n₅,z,h₅,rfl⟩ := extend_sound _ _ _ _ h
  obtain ⟨n₄,y,h₄,rfl⟩ := extend_sound _ _ _ _ h₅
  obtain ⟨n₃,x,h₃,rfl⟩ := extend_sound _ _ _ _ h₄
  obtain ⟨n₂,w,h₂,rfl⟩ := extend_sound _ _ _ _ h₃
  obtain ⟨n₁,v,h₁,rfl⟩ := extend_sound _ _ _ _ h₂
  obtain ⟨n₀,u,h₀,rfl⟩ := extend_sound _ _ _ _ h₁
  have he : 0 = n₀ := by
    change Nat.testBit (2^0) n₀ = true at h₀
    rwa [Nat.testBit_two_pow, decide_eq_true_eq] at h₀
  exact ⟨u,v,w,x,y,z, by rw [← he, zero_add, one_mul, one_mul]⟩

def marks : List ℕ → ℕ
  | [] => 0
  | m :: ms => (1 <<< m) ||| marks ms

lemma marks_sound (ms : List ℕ) (n : ℕ) (h : (marks ms).testBit n = true) : n ∈ ms := by
  induction ms with
  | nil => simp [marks] at h
  | cons m ms ih =>
    rw [marks, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq] at h
    exact List.mem_cons.mpr (h.imp Eq.symm ih)

def remaining : List ℕ :=
  [63, 78, 79, 111, 125, 143, 158, 159, 190, 205, 206, 219, 223, 238, 239, 300, 303, 318, 319,
   383, 398, 399, 445, 450, 458, 463, 474, 478, 479, 543, 558, 559, 623, 703, 783, 799, 863,
   925, 943, 1008, 1023, 1103, 1183, 1248, 1294, 1343, 1375, 1423, 1455, 1534, 1663, 1695,
   1758, 1773, 1774, 1838, 1854, 1935, 1938, 2013, 2078, 2094, 2158, 2175, 2333, 2431, 3105,
   3565, 3649, 3934, 4044, 4848, 5870, 6735, 7058, 7935, 9023, 9503, 10543, 17935, 37583,
   40383, 78543]

def window : ℕ := (1 <<< 5000001) - 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
lemma coverage :
    ((row ||| marks remaining) &&& window) = window ∧
    ∀ n ∈ remaining, 2 < n ∧ row.testBit (n-2) = true ∧
      (n % 4 ≤ 1 → row.testBit (16*n) = true) := by
  decide +kernel

lemma classify (m : ℕ) (h : m ≤ 5000000) : Rep m ∨ m ∈ remaining := by
  have all : window.testBit m = true := by
    rw [window, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact Nat.lt_succ_of_le h
  have bit := congrArg (fun a : ℕ => a.testBit m) coverage.1
  change Nat.testBit _ m = Nat.testBit window m at bit
  rw [Nat.testBit_and, all, Bool.and_true, Nat.testBit_or, Bool.or_eq_true] at bit
  exact bit.imp (row_sound m) (marks_sound remaining m)

lemma scale (m : ℕ) (h : Rep m) : Rep (16*m) := by
  obtain ⟨u,v,w,x,y,z,rfl⟩ := h
  exact ⟨2*u,2*v,2*w,2*x,2*y,2*z, by ring⟩

end QuarticWindow

open QuarticWindow in
theorem OMA.solution : OMA.R_oeis_a267861_R1_H2_R1.H1 := by
  intro m _ h
  rcases classify m h with hr | hm
  · exact ⟨Or.inl hr, fun _ => scale m hr⟩
  · obtain ⟨hgt, hp, hs⟩ := coverage.2 m hm
    exact ⟨Or.inr ⟨hgt, row_sound _ hp⟩, fun hmod => row_sound _ (hs hmod)⟩
