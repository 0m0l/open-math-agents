import Mathlib

namespace OMA.S_mo_238078

def IsDigitSet {R : Type*} [CommRing R] (p : ℕ) (S : Set R) : Prop :=
  0 ∈ S ∧ ∀ x : R, ∃! s : R, s ∈ S ∧ x - s ∈ Ideal.span {(p : R)}

def MulClosed {R : Type*} [Mul R] (S : Set R) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S

def AddClosed {R : Type*} [Add R] (S : Set R) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S

def teichmullerSet (p : ℕ) (R : Type*) [CommRing R] : Set R :=
  {x | x = 0 ∨ ∃ n : ℕ, n ≠ 0 ∧ ¬ p ∣ n ∧ x ^ n = 1}

theorem main :
    ∀ (p : ℕ) [Fact p.Prime]
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [CharZero R]
    [PerfectField (IsLocalRing.ResidueField R)]
    [Algebra (ZMod p) (IsLocalRing.ResidueField R)]
    (halg : ∀ x : IsLocalRing.ResidueField R, IsAlgebraic (ZMod p) x)
    (hp : Ideal.span {(p : R)} = IsLocalRing.maximalIdeal R)
    (S : Set R) (hS : IsDigitSet p S),
    (MulClosed S ↔ S = teichmullerSet p R) ∧
    ¬ AddClosed S := by
  sorry

end OMA.S_mo_238078
