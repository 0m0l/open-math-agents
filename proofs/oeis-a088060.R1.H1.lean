import OMAReductions.R_oeis_a088060_R1

namespace GapNorm

private theorem upper (d : ℕ) : Nat.fib d ≤ 2^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    cases d with
    | zero => decide
    | succ d =>
      rw [Nat.fib_add_two, pow_succ _ (d+1)]
      have := Nat.fib_le_fib_succ (n:=d)
      omega

private theorem lower (m : ℕ) (h : 1 ≤ m) : 2^m ≤ 4 * (Nat.fib m)^2 := by
  induction m using Nat.twoStepInduction with
  | zero => omega
  | one => decide
  | more m ih _ =>
    by_cases h0 : m = 0
    · subst m; decide
    have hu := ih (by omega)
    rw [pow_add, Nat.fib_add_two]
    have := Nat.fib_le_fib_succ (n:=m)
    nlinarith [Nat.mul_le_mul_left (Nat.fib m) this, Nat.pow_le_pow_left this 2]

private theorem cassini (n : ℕ) :
    ((Nat.fib (n+1) : ℤ)^2 - Nat.fib (n+1)*Nat.fib n - (Nat.fib n : ℤ)^2).natAbs = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.fib_add_two]
    push_cast
    rw [show ((Nat.fib n : ℤ) + Nat.fib (n+1))^2 -
      (Nat.fib n + (Nat.fib (n+1) : ℤ))*Nat.fib (n+1) - (Nat.fib (n+1) : ℤ)^2 =
      -((Nat.fib (n+1) : ℤ)^2 - Nat.fib (n+1)*Nat.fib n - (Nat.fib n : ℤ)^2) by ring,
      Int.natAbs_neg]
    exact ih

private theorem bound (m d : ℕ) :
    let a : ℤ := Nat.fib (m+1) + (Nat.fib (m+d+1) : ℤ)
    let b : ℤ := Nat.fib m + (Nat.fib (m+d) : ℤ)
    (a^2 - a*b - b^2).natAbs ≤ 2^(d+3) := by
  induction m with
  | zero =>
    simp only [zero_add,Nat.fib_one,Nat.fib_zero,Nat.cast_one,Nat.cast_zero]
    have hu := upper (d+1)
    rw [pow_succ] at hu
    have hl := upper d
    have hc := cassini d
    have hpos : 0 < 2^d := by positivity
    rw [pow_add 2 d]
    have eq (a b : ℤ) : (1+a)^2 - (1+a)*b - b^2 = (a^2-a*b-b^2)+(1+2*a-b) := by ring
    rw [eq]
    apply (Int.natAbs_add_le _ _).trans
    rw [hc]
    omega
  | succ m ih =>
    rw [show m.succ+d = m+d+1 by omega, Nat.fib_add_two, Nat.fib_add_two]
    dsimp only at ih ⊢
    push_cast
    rw [← Int.natAbs_neg]
    ring_nf at ih ⊢
    exact ih

end GapNorm

theorem OMA.solution : OMA.R_oeis_a088060_R1.H1 := by
  intro m d y hm he
  constructor
  · have h : Nat.fib m ≤ y^2 := by omega
    calc
      _ ≤ _ := GapNorm.lower m hm
      _ ≤ 4*(y^2)^2 := by gcongr
      _ = _ := by ring
  let a : ℤ := Nat.fib (m+1) + (Nat.fib (m+d+1) : ℤ)
  let b : ℤ := Nat.fib m + (Nat.fib (m+d) : ℤ)
  have hb : b = (y:ℤ)^2 := by unfold b; exact_mod_cast he
  refine ⟨2*a-b,?_⟩
  have h : (2*a-b)^2 - 5*(y:ℤ)^4 = 4*(a^2-a*b-b^2) := by rw [hb]; ring
  rw [h,Int.natAbs_mul,show d+5 = d+3+2 by omega,pow_add _ (d+3),mul_comm _ (2^2)]
  exact Nat.mul_le_mul_left 4 (GapNorm.bound m d)
