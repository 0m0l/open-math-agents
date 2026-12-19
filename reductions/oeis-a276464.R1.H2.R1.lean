import OMAReductions.R_oeis_a276464_R1
import Mathlib.Data.Nat.ModEq

/-! Combine the low five bits of the no-adjacent-ones condition
with the square residues modulo 32 in the negative Pell equation.
Only eight classes for the Fibonacci coordinate survive. -/
namespace OMA.R_oeis_a276464_R1_H2_R1

private def OddPass (r : ℕ) : Prop :=
  r=1 ∨ r=5 ∨ r=9 ∨ r=17 ∨ r=21

private def EvenPass (r : ℕ) : Prop :=
  r=2 ∨ r=10 ∨ r=18

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem table : ∀ r s : Fin 32,
    r.val &&& ((2*r.val)%32)=0 →
    (s.val^2+4)%32=(5*r.val^2)%32 → OddPass r.val ∨ EvenPass r.val := by
  unfold OddPass EvenPass
  decide +kernel

theorem low_bits {x : ℕ} {y : ℤ} (bits : x &&& (2*x)=0)
    (eq : y^2+4=5*(x : ℤ)^2) : OddPass (x%32) ∨ EvenPass (x%32) := by
  have zcast : (↑(y^2).natAbs : ℤ)=y^2 := Int.natAbs_of_nonneg (sq_nonneg y)
  have naturals : y.natAbs^2+4=5*x^2 := by
    rw [← zcast,Int.natAbs_pow] at eq
    exact_mod_cast eq
  have xb : (x%32) &&& ((2*(x%32))%32)=0 := by
    have h := congrArg (fun a : ℕ => a%32) bits
    change (x &&& (2*x)) % 2^5=0 at h
    rw [Nat.and_mod_two_pow] at h
    change (x%32) &&& ((2*x)%32)=0 at h
    have mul : (2*x)%32=(2*(x%32))%32 := by omega
    rwa [mul] at h
  have xr : x ≡ x%32 [MOD 32] := by simp [Nat.ModEq]
  have yr : y.natAbs ≡ y.natAbs%32 [MOD 32] := by simp [Nat.ModEq]
  have sy := (yr.pow 2).add (Nat.ModEq.refl (n:=32) 4)
  have sx := (Nat.ModEq.refl (n:=32) 5).mul (xr.pow 2)
  rw [naturals] at sy
  exact table ⟨x%32,Nat.mod_lt _ (by decide)⟩
    ⟨y.natAbs%32,Nat.mod_lt _ (by decide)⟩ xb (sy.symm.trans sx)

def H1 : Prop := ∀ x : ℕ, Nat.fib 1000000≤x → x &&& (2*x)=0 →
  OddPass (x%32) → ∀ y : ℤ, y^2+4≠5*(x : ℤ)^2

def H2 : Prop := ∀ x : ℕ, Nat.fib 1000000≤x → x &&& (2*x)=0 →
  EvenPass (x%32) → ∀ y : ℤ, y^2+4≠5*(x : ℤ)^2

theorem main : H1 → H2 → OMA.R_oeis_a276464_R1.H2 := by
  intro odds evens x large bits y eq
  rcases low_bits bits eq with ho | he
  · exact odds x large bits ho y eq
  · exact evens x large bits he y eq

end OMA.R_oeis_a276464_R1_H2_R1
