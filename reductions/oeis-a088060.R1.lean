import OMAStatements.S_oeis_a088060

/-!
The norm of a sum of two Fibonacci vectors depends up to sign only
on the difference d of their indices. H1 bounds that norm and the
size of a square root. H2 treats gaps of positive relative size by
the Subspace Theorem. H3 is an open Diophantine approximation input:
any fixed power saving over the elementary integer bound for
the distance between a square and five times a fourth power.
-/

namespace OMA.R_oeis_a088060_R1

def H1 : Prop :=
  ∀ m d y : ℕ, 1 ≤ m → Nat.fib m + Nat.fib (m+d) = y^2 →
    2^m ≤ 4*y^4 ∧ ∃ z : ℤ, (z^2 - 5*(y:ℤ)^4).natAbs ≤ 2^(d+5)

def H2 : Prop :=
  ∀ c : ℕ, Set.Finite {m : ℕ | 1 ≤ m ∧ ∃ d : ℕ, 0 < d ∧ m ≤ c*(d+5) ∧
    IsSquare (Nat.fib m + Nat.fib (m+d))}

def H3 : Prop :=
  ∃ B c : ℕ, ∀ (y : ℕ) (z : ℤ), y ≤ 2^B * (z^2 - 5*(y:ℤ)^4).natAbs^c

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a088060.main := by
  rintro hnorm far ⟨B,c,h⟩
  apply (far (2+4*B+4*c)).subset
  rintro m ⟨hm,k,hk,y,hy⟩
  have hmk : m < k := lt_of_not_ge (fun hh => hk.not_ge (Nat.fib_mono hh))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hmk.le
  rw [← sq] at hy
  obtain ⟨hl,z,hz⟩ := hnorm m d y hm hy
  have hy' : y ≤ 2^(B+(d+5)*c) := by
    rw [pow_add, pow_mul]
    exact (h y z).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz c))
  refine ⟨hm,d,by omega,?_,y,by rw [← sq]; exact hy⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2^m ≤ 4*y^4 := hl
    _ ≤ 4*(2^(B+(d+5)*c))^4 := by gcongr
    _ = 2^(2+(B+(d+5)*c)*4) := by rw [pow_add 2 2, pow_mul]; rfl
    _ ≤ 2^((2+4*B+4*c)*(d+5)) := by gcongr <;> nlinarith

end OMA.R_oeis_a088060_R1
