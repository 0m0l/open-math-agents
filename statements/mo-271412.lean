import Mathlib.Algebra.Group.Defs

/-!
# Problem mo-271412: Generic Points of Algebraic Stacks

Formalizes the formula for the minimal transcendence degree of a field-valued
representative of the generic point of a quotient stack [X/G], its relation to
the stack dimension and generic stabilizer dimension, invariance under central
rigidification, the application to Bun_{r,d}(C), and the contrast between free
and trivial G_m-actions.
-/

namespace OMA.S_mo_271412

/-- Dimension and generic-point representative data for a quotient stack [X/G]. -/
structure QuotientStackData where
  dimX : Int
  dimG : Int
  dimStab : Int
  dimOrbit : Int
  dimStab_nonneg : 0 ≤ dimStab
  dimOrbit_nonneg : 0 ≤ dimOrbit
  dimOrbit_le_dimX : dimOrbit ≤ dimX
  orbit_stab : dimOrbit + dimStab = dimG
  Rep : Type
  trdeg : Rep → Int
  trdeg_ge_moduli : ∀ r : Rep, dimX - dimOrbit ≤ trdeg r
  splitRep : Rep
  splitRep_trdeg : trdeg splitRep = dimX - dimOrbit

/-- The dimension of the quotient stack [X/G] is dim(X) - dim(G). -/
def stackDim (Q : QuotientStackData) : Int :=
  Q.dimX - Q.dimG

/-- Predicate asserting that d is the minimum transcendence degree among all
field-valued representatives of the generic point of Q. -/
def IsMinTrdeg (Q : QuotientStackData) (d : Int) : Prop :=
  (∀ r : Q.Rep, d ≤ Q.trdeg r) ∧ (∃ r : Q.Rep, Q.trdeg r = d)

/-- Product of two quotient stacks [X1/G1] x [X2/G2] = [(X1 x X2)/(G1 x G2)]. -/
def prodStack (Q1 Q2 : QuotientStackData) : QuotientStackData where
  dimX := Q1.dimX + Q2.dimX
  dimG := Q1.dimG + Q2.dimG
  dimStab := Q1.dimStab + Q2.dimStab
  dimOrbit := Q1.dimOrbit + Q2.dimOrbit
  dimStab_nonneg := by have := Q1.dimStab_nonneg; have := Q2.dimStab_nonneg; omega
  dimOrbit_nonneg := by have := Q1.dimOrbit_nonneg; have := Q2.dimOrbit_nonneg; omega
  dimOrbit_le_dimX := by have := Q1.dimOrbit_le_dimX; have := Q2.dimOrbit_le_dimX; omega
  orbit_stab := by have := Q1.orbit_stab; have := Q2.orbit_stab; omega
  Rep := Q1.Rep × Q2.Rep
  trdeg := fun p => Q1.trdeg p.1 + Q2.trdeg p.2
  trdeg_ge_moduli := fun p => by
    have h1 := Q1.trdeg_ge_moduli p.1
    have h2 := Q2.trdeg_ge_moduli p.2
    omega
  splitRep := (Q1.splitRep, Q2.splitRep)
  splitRep_trdeg := by
    change Q1.trdeg Q1.splitRep + Q2.trdeg Q2.splitRep = (Q1.dimX + Q2.dimX) - (Q1.dimOrbit + Q2.dimOrbit)
    have h1 := Q1.splitRep_trdeg
    have h2 := Q2.splitRep_trdeg
    omega

/-- Rigidification of [X/G] by a central subgroup Z <= Stab_gen of dimension dimZ. -/
def rigidifyStack (Q : QuotientStackData) (dimZ : Int) (hZ : dimZ ≤ Q.dimStab) :
    QuotientStackData where
  dimX := Q.dimX
  dimG := Q.dimG - dimZ
  dimStab := Q.dimStab - dimZ
  dimOrbit := Q.dimOrbit
  dimStab_nonneg := by omega
  dimOrbit_nonneg := Q.dimOrbit_nonneg
  dimOrbit_le_dimX := Q.dimOrbit_le_dimX
  orbit_stab := by have := Q.orbit_stab; omega
  Rep := Q.Rep
  trdeg := Q.trdeg
  trdeg_ge_moduli := Q.trdeg_ge_moduli
  splitRep := Q.splitRep
  splitRep_trdeg := Q.splitRep_trdeg

/-- Quotient-stack model of Bun_{r,d}(C) for a curve of genus g >= 2 and rank r >= 1,
with generic stabilizer G_m of dimension 1. -/
def bunStackData (g r : Nat) (hg : 2 ≤ g) (hr : 1 ≤ r) (dimGL : Nat) (hGL : 1 ≤ dimGL) :
    QuotientStackData where
  dimX := ((g : Int) - 1) * (r : Int) ^ 2 + (dimGL : Int)
  dimG := (dimGL : Int)
  dimStab := 1
  dimOrbit := (dimGL : Int) - 1
  dimStab_nonneg := by omega
  dimOrbit_nonneg := by omega
  dimOrbit_le_dimX := by
    have hrr : (0 : Int) ≤ (r : Int) * (r : Int) := Int.mul_nonneg (by omega) (by omega)
    have hsq : (0 : Int) ≤ ((g : Int) - 1) * ((r : Int) * (r : Int)) :=
      Int.mul_nonneg (by omega) hrr
    have hpow : (r : Int) ^ 2 = (r : Int) * (r : Int) := by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [hpow]
    omega
  orbit_stab := by omega
  Rep := Nat
  trdeg := fun ext => ((g : Int) - 1) * (r : Int) ^ 2 + 1 + (ext : Int)
  trdeg_ge_moduli := fun ext => by omega
  splitRep := 0
  splitRep_trdeg := by omega

/-- Trivial G_m-action on A^n (generic stabilizer G_m of dimension 1). -/
def trivialGmAction (n : Nat) : QuotientStackData where
  dimX := (n : Int)
  dimG := 1
  dimStab := 1
  dimOrbit := 0
  dimStab_nonneg := by omega
  dimOrbit_nonneg := by omega
  dimOrbit_le_dimX := by omega
  orbit_stab := by omega
  Rep := Nat
  trdeg := fun ext => (n : Int) + (ext : Int)
  trdeg_ge_moduli := fun ext => by omega
  splitRep := 0
  splitRep_trdeg := by omega

/-- Free G_m-action on A^n \ {0} for n >= 1 (trivial generic stabilizer). -/
def freeGmAction (n : Nat) (hn : 1 ≤ n) : QuotientStackData where
  dimX := (n : Int)
  dimG := 1
  dimStab := 0
  dimOrbit := 1
  dimStab_nonneg := by omega
  dimOrbit_nonneg := by omega
  dimOrbit_le_dimX := by omega
  orbit_stab := by omega
  Rep := Nat
  trdeg := fun ext => (n : Int) - 1 + (ext : Int)
  trdeg_ge_moduli := fun ext => by omega
  splitRep := 0
  splitRep_trdeg := by omega

theorem main :
    (∀ Q : QuotientStackData,
      IsMinTrdeg Q (stackDim Q + Q.dimStab) ∧
      (∀ d : Int, IsMinTrdeg Q d → d = stackDim Q + Q.dimStab) ∧
      (∀ d : Int, IsMinTrdeg Q d → d - stackDim Q = Q.dimStab) ∧
      (Q.dimStab = 0 → IsMinTrdeg Q (stackDim Q))) ∧
    (∀ (Q1 Q2 : QuotientStackData),
      stackDim (prodStack Q1 Q2) = stackDim Q1 + stackDim Q2 ∧
      IsMinTrdeg (prodStack Q1 Q2) ((stackDim Q1 + Q1.dimStab) + (stackDim Q2 + Q2.dimStab))) ∧
    (∀ (Q : QuotientStackData) (dimZ : Int) (hZ : dimZ ≤ Q.dimStab),
      stackDim (rigidifyStack Q dimZ hZ) = stackDim Q + dimZ ∧
      IsMinTrdeg (rigidifyStack Q dimZ hZ) (stackDim Q + Q.dimStab)) ∧
    (∀ (g r dimGL : Nat) (hg : 2 ≤ g) (hr : 1 ≤ r) (hGL : 1 ≤ dimGL),
      let B := bunStackData g r hg hr dimGL hGL
      let Brig := rigidifyStack B 1 (Int.le_refl 1)
      stackDim B = ((g : Int) - 1) * (r : Int) ^ 2 ∧
      IsMinTrdeg B (((g : Int) - 1) * (r : Int) ^ 2 + 1) ∧
      stackDim Brig = ((g : Int) - 1) * (r : Int) ^ 2 + 1 ∧
      Brig.dimStab = 0 ∧
      IsMinTrdeg Brig (((g : Int) - 1) * (r : Int) ^ 2 + 1)) ∧
    (∀ (n : Nat) (hn : 1 ≤ n),
      stackDim (trivialGmAction n) = stackDim (freeGmAction n hn) ∧
      IsMinTrdeg (trivialGmAction n) (n : Int) ∧
      IsMinTrdeg (freeGmAction n hn) ((n : Int) - 1)) := by
  sorry

end OMA.S_mo_271412
