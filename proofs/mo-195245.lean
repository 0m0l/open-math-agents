import OMAStatements.S_mo_195245
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

open OMA.S_mo_195245

namespace OMA.P_mo_195245

inductive ExampleClass where
  | unit
  | left
  | right
  | absorb

open ExampleClass

def sum : ExampleClass → ExampleClass → ExampleClass
  | unit, y => y
  | x, unit => x
  | _, _ => absorb

def reverse : ExampleClass → ExampleClass
  | left => right
  | right => left
  | x => x

def model : OrientedManifoldMonoid ExampleClass where
  csum := sum
  sphere := unit
  rev := reverse
  csum_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  csum_comm x y := by cases x <;> cases y <;> rfl
  sphere_csum _ := rfl
  rev_rev x := by cases x <;> rfl
  rev_sphere := rfl
  rev_csum x y := by cases x <;> cases y <;> rfl

lemma lens (p : ℕ) (q : ℤ) (hp : 3 ≤ p) (hc : Nat.gcd p q.natAbs = 1) :
    LensOrientedEquiv p q (-q) ↔ (q * q + 1) % (p : ℤ) = 0 := by
  have hfirst : ¬ (p : ℤ) ∣ q - (-q) := by
    intro h
    rw [show q - (-q) = q * 2 by ring] at h
    have hg : Int.gcd (p : ℤ) q = 1 := by
      simpa only [Int.gcd_def, Int.natAbs_natCast] using hc
    have htwo : p ∣ 2 := Int.natCast_dvd_natCast.mp
      (Int.dvd_of_dvd_mul_right_of_gcd_one h hg)
    have := Nat.le_of_dvd (by decide : 0 < 2) htwo
    omega
  have hsecond : q * (-q) - 1 = -(q * q + 1) := by ring
  simp only [LensOrientedEquiv, ← Int.dvd_iff_emod_eq_zero, hfirst, hsecond,
    false_or, Int.dvd_neg]

end OMA.P_mo_195245

open OMA.P_mo_195245

theorem OMA.solution : type_of% @OMA.S_mo_195245.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S O M N
    exact ⟨Or.inr (O.rev_csum M N).symm, Or.inr (by rw [O.rev_csum, O.rev_rev])⟩
  · intro S O sig hadd hrev
    constructor
    · intro M hM heq
      have h := congrArg sig heq
      rw [hrev] at h
      omega
    · intro M N hM hN heq
      rcases heq with h | h
      · have hs := congrArg sig h
        simp only [hadd, hrev] at hs
        omega
      · have hs := congrArg sig h
        simp only [hadd, hrev] at hs
        omega
  · intro S O cancel M N hM hN heq
    rcases heq with h | h
    · exact hN (cancel M N (O.rev N) h).symm
    · rw [O.rev_csum, O.rev_rev, O.csum_comm M N, O.csum_comm (O.rev M) N] at h
      exact hM (cancel N M (O.rev M) h).symm
  · refine ⟨ExampleClass, model, ExampleClass.left, ExampleClass.left, ?_, ?_, Or.inl rfl⟩ <;>
      intro h <;> cases h
  · refine ⟨lens, ?_⟩
    unfold LensOrientedEquiv
    decide
