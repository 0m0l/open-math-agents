import OMAReductions.R_mo_501888_R1_H2_R3
import Mathlib

open Finset

-- Read a initialBlock while leaving a suffix of length N-j.
private lemma initialBlock (N j : ℕ) (a : ℕ → ℕ) (hj : j ≤ N)
    (ha : ∀ i ∈ Icc 1 N, a i = 0 ∨ a i = 4) :
    ∃ c b : ℕ, (∑ i ∈ Icc 1 N, a i * 5^(N-i)) = 4*c*5^(N-j)+b ∧ b < 5^(N-j) := by
  induction N with
  | zero => exact ⟨0,0,by simp,by simp⟩
  | succ N ih =>
    by_cases h : j = N+1
    · have d : 4 ∣ ∑ i ∈ Icc 1 (N+1), a i * 5^(N+1-i) := by
        apply dvd_sum
        intro i hi
        rcases ha i hi with e|e <;> simp [e]
      obtain ⟨c,hc⟩ := d
      exact ⟨c,0,by simp [hc,h],by simp [h]⟩
    have le : j ≤ N := by omega
    obtain ⟨c,b,eq,lt⟩ := ih le (fun i hi => ha i (by simp at hi ⊢; omega))
    have top := ha (N+1) (by simp)
    refine ⟨c,5*b+a (N+1),?_,?_⟩
    · have shift (i) (hi : i ∈ Icc 1 N) :
          a i * 5^(N+1-i) = 5 * (a i * 5^(N-i)) := by
        have := (mem_Icc.mp hi).2
        rw [show N+1-i=N-i+1 by omega,pow_succ]
        ring
      rw [sum_Icc_succ_top (by omega : 1 ≤ N+1),sum_congr rfl shift,← mul_sum,
        eq,show N+1-j=N-j+1 by omega,pow_succ,Nat.sub_self,pow_zero]
      ring
    · rw [show N+1-j=N-j+1 by omega,pow_succ]
      omega

private lemma first (n X Y c b : ℕ) (hn : 1000 < n) (hy : 0 < Y)
    (hb : b < Y) (eq : X*Y = n^2*(4*c*Y+b)+1) : X % (4*n^2) < n^2 := by
  have ns : 1 < n^2 := by nlinarith
  have left : 4*n^2*c ≤ X := by
    apply le_of_mul_le_mul_right _ hy
    nlinarith
  have right : X < 4*n^2*c+n^2 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le Y)
    have := Nat.mul_le_mul_left (n^2) hb
    nlinarith
  have e : X = X-4*n^2*c + 4*n^2*c := by omega
  calc
    X % (4*n^2) = (X-4*n^2*c + 4*n^2*c) % (4*n^2) := congrArg (· % (4*n^2)) e
    _ = X-4*n^2*c := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    _ < n^2 := by omega

theorem OMA.solution : OMA.R_mo_501888_R1_H2_R3.H1 := by
  intro N n a hN hn ha h j
  have p : 0 < 5^N := by positivity
  obtain ⟨u,b,e,lt⟩ := initialBlock N N a le_rfl ha
  have z : b = 0 := by simpa using lt
  have period : 5^N ≡ 1 [MOD 4*n^2] := by
    symm
    rw [Nat.modEq_iff_dvd' p,h,e,z,Nat.sub_self,pow_zero]
    exact ⟨u,by ring⟩
  let k := j % N
  have kl : k < N := Nat.mod_lt _ hN
  have red : 5^j ≡ 5^k [MOD 4*n^2] := by
    have r := (period.pow (j/N)).mul_left (5^k)
    rw [← pow_mul,← pow_add,one_pow,mul_one,show k+N*(j/N)=j from Nat.mod_add_div j N] at r
    exact r
  change 5^j % (4*n^2) = 5^k % (4*n^2) at red
  rw [red]
  obtain ⟨c,t,he,ht⟩ := initialBlock N k a kl.le ha
  apply first n (5^k) (5^(N-k)) c t hn (by positivity) ht
  rw [← pow_add,Nat.add_sub_of_le kl.le,← he,← h]
  omega
