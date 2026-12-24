import OMAReductions.R_oeis_a346643_R1_H1_R1

namespace QuarticWindow

def spread (s : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (s <<< f k) ||| spread s f k

def W : ℕ := spread 1 (fun i => i*i) 1001
def X : ℕ := spread W (fun i => 2*i*i) 708
def Y : ℕ := spread X (fun i => 3*i*i*i*i) 25
def Z : ℕ := spread Y (fun i => 4*i*i*i*i) 23

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem complete : (Z ||| 2^158) % (1 <<< 1000001) = (1 <<< 1000001) - 1 := by
  decide +kernel
theorem sound (s : ℕ) (f : ℕ → ℕ) (k n : ℕ) (h : (spread s f k).testBit n = true) :
    ∃ i m : ℕ, s.testBit m = true ∧ m + f i = n := by
  induction k with
  | zero => simp [spread] at h
  | succ k ih =>
    rw [spread, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨k,n-f k,h.2, Nat.sub_add_cancel h.1⟩
    exact ih h

theorem bit (s b n : ℕ) (hn : n < b) (hne : n ≠ 158)
    (he : (s ||| 2^158) % (1 <<< b) = (1 <<< b) - 1) : s.testBit n = true := by
  rw [Nat.shiftLeft_eq, one_mul] at he
  have h := congrArg (fun u : ℕ => u.testBit n) he
  simpa only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,Nat.testBit_or,
      Nat.testBit_two_pow,decide_eq_true hn, decide_eq_false (Ne.symm hne),
      Bool.and_true,Bool.true_and,Bool.or_false] using h

theorem finite (n : ℕ) (hn : n ≤ 1000000) (hne : n ≠ 158) :
    ∃ w x y z : ℕ, w^2 + 2*x^2 + 3*y^4 + 4*z^4 = n := by
  have h' := bit Z 1000001 n (by omega) hne complete
  obtain ⟨z,k,hk,hz⟩ := sound Y (fun i => 4*i*i*i*i) 23 n h'
  obtain ⟨y,j,hj,hy⟩ := sound X (fun i => 3*i*i*i*i) 25 k hk
  obtain ⟨x,i,hi,hx⟩ := sound W (fun i => 2*i*i) 708 j hj
  obtain ⟨w,m,hm,hw⟩ := sound 1 (fun i => i*i) 1001 i hi
  rw [← pow_zero (2:ℕ), Nat.testBit_two_pow, decide_eq_true_eq] at hm
  refine ⟨w,x,y,z,?_⟩
  rw [← hz, ← hy, ← hx, ← hw, ← hm]
  ring
end QuarticWindow

theorem OMA.solution : OMA.R_oeis_a346643_R1_H1_R1.H1 := QuarticWindow.finite
