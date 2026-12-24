import OMAReductions.R_oeis_a227576_R1_H2_R1

-- Credit: @Cameron-Lyons (Codex, gpt-6.3-astra)
-- The square case of @nicklmanfredi's reduction of OEIS A227576.
-- This proves more than H1. Every odd k > 1 is excluded.
-- Q(n) = L(2n), the even-index Lucas sequence. Write k = 4m ± 1.
-- The power of two in m selects a Lucas modulus d = 7 mod 8 such that
-- a shift by 4m reverses the sign of Q modulo d. Both choices of sign
-- give Q(k) = -3 mod d. Thus a putative square would make -2 a square
-- modulo d, contrary to the supplementary law for the Jacobi symbol.

namespace LucasShift

open Nat (fib)

def Q (k : ℕ) : ℤ :=
  2*(fib (k+1) : ℤ)^2 - 2*fib k*fib (k+1) + 3*(fib k : ℤ)^2

theorem cassini (n : ℕ) :
    (fib (n+1) : ℤ)^2 - fib n * fib (n+1) - (fib n : ℤ)^2 = (-1:ℤ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n+1+1 = n+2 by omega,Nat.fib_add_two, Nat.cast_add, pow_succ (-1:ℤ) n, ← ih]
    ring

theorem Q_odd {k : ℕ} (h : Odd k) : Q k = 5*(fib k : ℤ)^2 - 2 := by
  have hh := cassini k
  rw [h.neg_one_pow] at hh
  unfold Q
  linarith

theorem Q_step (m : ℕ) : Q (m+2) + Q m = 3*Q (m+1) := by
  have hm : (fib (m+2) : ℤ) = fib m + (fib (m+1) : ℤ) := by
    rw [Nat.fib_add_two, Nat.cast_add]
  have hn : (fib (m+2+1) : ℤ) = fib (m+1) + (fib (m+2) : ℤ) := by
    rw [show m+2+1=m+1+2 by omega,Nat.fib_add_two,Nat.cast_add,show m+1+1=m+2 by omega]
  unfold Q
  rw [show m+1+1=m+2 by omega,hn,hm]
  ring

def Shift (r : ℕ) : Prop :=
  ∀ j : ℕ, Q (j+2*r) + Q j = Q (j+r) * Q r

theorem Shift.double {r : ℕ} (h : Shift r) : Shift (2*r) := by
  intro j
  have h0 : Q (2*r) + 2 = Q r * Q r := by
    simpa only [zero_add,show Q 0 = 2 by decide] using h 0
  have h1 := h (j+r)
  have h2 := h (j+2*r)
  rw [show j+r+r=j+2*r by omega,show j+r+2*r=j+2*r+r by omega] at h1
  rw [show j+2*r+2*r = j + 2*(2*r) by omega] at h2
  linear_combination h2 + h j + Q r * h1 - Q (j+2*r) * h0

theorem shifts (e : ℕ) : Shift (2 ^ e) := by
  induction e with
  | zero =>
    rw [pow_zero]
    intro j
    simpa only [mul_one,show Q 1 = 3 by decide, mul_comm (Q (j+1)) 3] using Q_step j
  | succ e ih => rw [pow_succ']; exact ih.double

theorem modulus (e : ℕ) :
    ∃ d : ℕ, d % 8 = 7 ∧ Q (2 * 2 ^ e) = (d:ℤ) := by
  induction e with
  | zero => exact ⟨7,by decide,by decide⟩
  | succ e ih =>
    obtain ⟨d,hd,he⟩ := ih
    have hm := (shifts e).double 0
    rw [zero_add,zero_add,show Q 0 = 2 by decide,he] at hm
    have hpos : 2 ≤ d*d := by nlinarith [show 7 ≤ d by omega]
    refine ⟨d*d-2,?_,?_⟩
    · have h : (d*d)%8 = 1 := by rw [Nat.mul_mod,hd]
      omega
    · rw [pow_succ', Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_ofNat]
      linarith

theorem reverse_once {r d : ℕ} (hr : Shift r) (hd : Q r = (d:ℤ)) (j : ℕ) :
    Q (j+2*r) ≡ -Q j [ZMOD (d:ℤ)] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨-Q (j+r), ?_⟩
  rw [← hd]
  linear_combination -(hr j)

theorem reverse_shift {m : ℕ} (hm : 0 < m) :
    ∃ d : ℕ, d%8 = 7 ∧ ∀ j : ℕ, Q (j+4*m) ≡ -Q j [ZMOD (d:ℤ)] := by
  obtain ⟨e,u,hu,hmu⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  obtain ⟨d,hd,hq⟩ := modulus e
  let r := 2 * 2 ^ e
  have hr : Shift r := (shifts e).double
  have flip := reverse_once hr hq
  refine ⟨d,hd,?_⟩
  intro j
  have step (k : ℕ) : Q (j+2*r*k) ≡ (-1 : ℤ)^k * Q j [ZMOD (d:ℤ)] := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [mul_add, mul_one, ← add_assoc, pow_succ]
      exact (flip _).trans (by simpa only [mul_neg_one,neg_mul] using ih.neg)
  have he := step u
  rw [hu.neg_one_pow,neg_one_mul] at he
  rw [hmu, show 4 * (2^e*u) = 2*r*u by unfold r; ring]
  exact he

theorem Q_neg {k : ℕ} (hk : Odd k) (h : 1 < k) :
    ∃ d : ℕ, d%8 = 7 ∧ Q k ≡ -3 [ZMOD (d:ℤ)] := by
  have hodd := Nat.odd_iff.mp hk
  rcases (show k%4 = 1 ∨ k%4 = 3 by omega) with h1|h3
  · obtain ⟨d,hd,ht⟩ := reverse_shift (show 0 < k/4 by omega)
    refine ⟨d,hd,?_⟩
    have e := ht 1
    rw [show 1 + 4 * (k/4) = k by omega,show Q 1 = 3 by decide] at e
    exact e
  · obtain ⟨d,hd,ht⟩ := reverse_shift (show 0 < (k+1)/4 by omega)
    refine ⟨d,hd,?_⟩
    have e := ht 0
    have f := ht 1
    rw [show 0 + 4 * ((k+1)/4) = k+1 by omega,show Q 0 = 2 by decide] at e
    rw [show 1 + 4 * ((k+1)/4) = k+2 by omega,show Q 1 = 3 by decide] at f
    have hr := (e.mul_left 3).sub f
    rw [show 3*Q (k+1) - Q (k+2) = Q k by linarith [Q_step k],
      show (3:ℤ)*(-2) - (-3) = -3 by decide] at hr
    exact hr

theorem no_square {d : ℕ} (hd : d%8 = 7) (a : ℤ)
    (h : 2*a^2 ≡ 2*(-2) [ZMOD (d:ℤ)]) : False := by
  have ho : Odd d := Nat.odd_iff.mpr (by omega)
  have hg : Int.gcd (d:ℤ) 2 = 1 := by
    change d.gcd 2 = 1
    rw [Nat.gcd_comm,Nat.gcd_rec,show d % 2 = 1 by omega]
    decide
  have he := h.cancel_left_div_gcd (show (0:ℤ) < d by omega)
  rw [hg,Nat.cast_one,Int.ediv_one] at he
  have hj := jacobiSym.mod_left' (b:=d) (a₁:=a^2) (a₂:=-2) he
  rw [sq,jacobiSym.mul_left,jacobiSym.at_neg_two ho,ZMod.χ₈'_nat_eq_if_mod_eight,hd,
    show d%2 = 1 by omega] at hj
  norm_num at hj
  nlinarith [sq_nonneg (jacobiSym a d)]

theorem odd_indices {k : ℕ} (hk : Odd k) (h : 1 < k) (a : ℕ) :
    5 * fib k ^ 2 ≠ 2 * a ^ 2 + 3 := by
  intro he
  obtain ⟨d,hd,hc⟩ := Q_neg hk h
  have he' : 5 * (fib k : ℤ)^2 = 2 * (a:ℤ)^2 + 3 := by exact_mod_cast he
  rw [Q_odd hk, he'] at hc
  apply no_square hd a
  have hh := hc.sub (Int.ModEq.refl (n:=(d:ℤ)) (1:ℤ))
  convert hh using 1 <;> ring

end LucasShift

theorem OMA.solution : OMA.R_oeis_a227576_R1_H2_R1.H1 := by
  refine ⟨2,?_⟩
  intro k hk hp a
  exact LucasShift.odd_indices (hp.odd_of_ne_two (by omega)) (by omega) a
