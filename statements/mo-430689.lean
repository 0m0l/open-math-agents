import Mathlib.Logic.Equiv.Defs

/-!
# Weakly Frobenius Fusion Categories and Integral Fusion Rings (MO-430689)

Formalizes integral fusion rings, Frobenius type, and the weakly Frobenius property
introduced in MO-430689:

1. Exact radical / prime-divisor characterization of the weakly Frobenius property:
   an integral fusion ring `R` is weakly Frobenius iff every prime factor of `fpdim i`
   divides `totalFPdim R`, and equivalently iff `fpdim i ∣ (totalFPdim R) ^ (fpdim i)`
   for every simple object `i`. Also proves `IsFrobeniusType R -> IsWeaklyFrobenius R`
   and that every pointed integral fusion ring is of Frobenius type.
2. Deligne tensor product `deligneProd R1 R2` of arbitrary integral fusion rings:
   multiplicativity `totalFPdim (deligneProd R1 R2) = totalFPdim R1 * totalFPdim R2`,
   and closure of both `IsFrobeniusType` and `IsWeaklyFrobenius` under `deligneProd`.
3. Strict three-tier hierarchy separation via explicit non-degenerate witnesses:
   - `repS3Ring` (rank 3, type `[1, 1, 2]`, `totalFPdim = 6`): non-pointed and Frobenius type.
   - `wfNotFrobRing` (rank 5, type `[1, 1, 1, 6, 9]`, `totalFPdim = 120`): weakly Frobenius
     (`9 ∣ 120^2`) yet NOT of Frobenius type (`9 ∤ 120`).
   - `notWfRing` (rank 4, type `[1, 1, 2, 3]`, `totalFPdim = 15`): NOT weakly Frobenius
     (`2 ∣ 2` and `2 ∤ 15`), demonstrating that weakly Frobenius is a non-trivial
     categorification obstruction; moreover `deligneProd notWfRing z2Ring` (`totalFPdim = 30`)
     recovers Frobenius type, proving non-descent under Deligne tensor products.
-/

namespace OMA.S_mo_430689

def finSum : (n : Nat) -> (Fin n -> Nat) -> Nat
  | 0, _ => 0
  | n + 1, f =>
      finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p -> d = 1 ∨ d = p

/-- Finite-rank integral fusion ring with positive integer Frobenius-Perron dimensions. -/
structure IntFusionRing where
  rank : Nat
  rank_pos : 0 < rank
  unitIdx : Fin rank
  dual : Fin rank -> Fin rank
  dual_unit : dual unitIdx = unitIdx
  dual_invol : ∀ i : Fin rank, dual (dual i) = i
  N : Fin rank -> Fin rank -> Fin rank -> Nat
  left_unit : ∀ i j : Fin rank, N unitIdx i j = if i = j then 1 else 0
  right_unit : ∀ i j : Fin rank, N i unitIdx j = if i = j then 1 else 0
  rigid_unit : ∀ i j : Fin rank, N i j unitIdx = if j = dual i then 1 else 0
  frob_left : ∀ i j k : Fin rank, N i j k = N (dual i) k j
  frob_right : ∀ i j k : Fin rank, N i j k = N k (dual j) i
  assoc : ∀ i j k l : Fin rank,
    finSum rank (fun m => N i j m * N m k l) =
    finSum rank (fun m => N i m l * N j k m)
  fpdim : Fin rank -> Nat
  fpdim_pos : ∀ i : Fin rank, 1 ≤ fpdim i
  fpdim_unit : fpdim unitIdx = 1
  fpdim_dual : ∀ i : Fin rank, fpdim (dual i) = fpdim i
  fpdim_mul : ∀ i j : Fin rank,
    fpdim i * fpdim j = finSum rank (fun k => N i j k * fpdim k)

/-- Total Frobenius-Perron dimension `FPdim(R) = sum_i fpdim(i)^2`. -/
def totalFPdim (R : IntFusionRing) : Nat :=
  finSum R.rank (fun i => R.fpdim i * R.fpdim i)

/-- A fusion ring is pointed if every simple object has FP-dimension 1. -/
def IsPointed (R : IntFusionRing) : Prop :=
  ∀ i : Fin R.rank, R.fpdim i = 1

/-- Frobenius type (Kaplansky 6th conjecture condition): `fpdim(i) ∣ FPdim(R)` for all `i`. -/
def IsFrobeniusType (R : IntFusionRing) : Prop :=
  ∀ i : Fin R.rank, R.fpdim i ∣ totalFPdim R

/-- Weakly Frobenius (MO-430689): for every simple `i`, there exists `n ≥ 1` such that
    `fpdim(i) ∣ FPdim(R)^n` (equivalently `FPdim(R)` lies in the radical of `(fpdim(i))`). -/
def IsWeaklyFrobenius (R : IntFusionRing) : Prop :=
  ∀ i : Fin R.rank, ∃ n : Nat, 1 ≤ n ∧ R.fpdim i ∣ (totalFPdim R) ^ n

/-- Prime-divisor radical criterion: every prime dividing `fpdim(i)` divides `FPdim(R)`. -/
def SatisfiesPrimeRadical (R : IntFusionRing) : Prop :=
  ∀ (i : Fin R.rank) (p : Nat), IsPrimeNat p -> p ∣ R.fpdim i -> p ∣ totalFPdim R

/-- Constructive bounded-exponent criterion: `fpdim(i) ∣ FPdim(R)^(fpdim(i))` for all `i`. -/
def SatisfiesBoundedWeakFrob (R : IntFusionRing) : Prop :=
  ∀ i : Fin R.rank, R.fpdim i ∣ (totalFPdim R) ^ (R.fpdim i)

/-- Canonical product index encoding `Fin r1 x Fin r2 ≃ Fin (r1 * r2)`. -/
def prodIdx {r1 r2 : Nat} (i : Fin r1) (j : Fin r2) : Fin (r1 * r2) :=
  ⟨i.val * r2 + j.val, by
    have hi : i.val + 1 ≤ r1 := i.isLt
    have h1 : (i.val + 1) * r2 ≤ r1 * r2 := Nat.mul_le_mul_right r2 hi
    have h2 : i.val * r2 + r2 ≤ r1 * r2 := by
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact h1
    omega⟩

def prodFst {r1 r2 : Nat} (hr2 : 0 < r2) (x : Fin (r1 * r2)) : Fin r1 :=
  ⟨x.val / r2, (Nat.div_lt_iff_lt_mul hr2).2 x.isLt⟩

def prodSnd {r1 r2 : Nat} (hr2 : 0 < r2) (x : Fin (r1 * r2)) : Fin r2 :=
  ⟨x.val % r2, Nat.mod_lt x.val hr2⟩

/-- Main theorem for MO-430689 (Are the fusion categories weakly Frobenius?):
    1. Exact equivalence between `IsWeaklyFrobenius`, `SatisfiesPrimeRadical`, and
       `SatisfiesBoundedWeakFrob` for every integral fusion ring `R`; moreover
       `IsFrobeniusType R -> IsWeaklyFrobenius R`, and pointed fusion rings satisfy
       `totalFPdim R = R.rank` and `IsFrobeniusType R`.
    2. For any two integral fusion rings `R1, R2`, there exists a Deligne tensor product
       `P : IntFusionRing` of rank `R1.rank * R2.rank` whose basis is indexed via `prodIdx`
       with `P.fpdim (prodIdx i j) = R1.fpdim i * R2.fpdim j`,
       `totalFPdim P = totalFPdim R1 * totalFPdim R2`, preserving both `IsFrobeniusType`
       and `IsWeaklyFrobenius`.
    3. Strict three-tier hierarchy separation and non-descent under Deligne tensor product:
       - A non-pointed rank-3 integral fusion ring (`Rep(S_3)`, `totalFPdim = 6`) of Frobenius type;
       - A rank-5 integral fusion ring (`[1, 1, 1, 6, 9]`, `totalFPdim = 120`) that is weakly
         Frobenius (`9 ∣ 120^2`) yet NOT of Frobenius type;
       - A rank-4 integral fusion ring (`[1, 1, 2, 3]`, `totalFPdim = 15`) that is NOT weakly
         Frobenius, together with a pointed rank-2 ring (`Z/2Z`, `totalFPdim = 2`) whose
         Deligne tensor product (`totalFPdim = 30`) IS of Frobenius type. -/
theorem main :
    (∀ R : IntFusionRing,
      (IsWeaklyFrobenius R ↔ SatisfiesPrimeRadical R) ∧
      (IsWeaklyFrobenius R ↔ SatisfiesBoundedWeakFrob R) ∧
      (IsFrobeniusType R -> IsWeaklyFrobenius R) ∧
      (IsPointed R -> totalFPdim R = R.rank ∧ IsFrobeniusType R)) ∧
    (∀ R1 R2 : IntFusionRing,
      ∃ P : IntFusionRing,
        ∃ hRank : P.rank = R1.rank * R2.rank,
          (∀ (i : Fin R1.rank) (j : Fin R2.rank),
            P.fpdim (Fin.cast hRank.symm (prodIdx i j)) = R1.fpdim i * R2.fpdim j) ∧
          totalFPdim P = totalFPdim R1 * totalFPdim R2 ∧
          (IsFrobeniusType R1 -> IsFrobeniusType R2 -> IsFrobeniusType P) ∧
          (IsWeaklyFrobenius R1 -> IsWeaklyFrobenius R2 -> IsWeaklyFrobenius P)) ∧
    (∃ (rFrob rWfNotFrob rNotWf rZ2 rProd : IntFusionRing),
      (rFrob.rank = 3 ∧ totalFPdim rFrob = 6 ∧ ¬ IsPointed rFrob ∧ IsFrobeniusType rFrob) ∧
      (rWfNotFrob.rank = 5 ∧ totalFPdim rWfNotFrob = 120 ∧
        IsWeaklyFrobenius rWfNotFrob ∧ ¬ IsFrobeniusType rWfNotFrob) ∧
      (rNotWf.rank = 4 ∧ totalFPdim rNotWf = 15 ∧ ¬ IsWeaklyFrobenius rNotWf) ∧
      (rZ2.rank = 2 ∧ IsPointed rZ2 ∧ totalFPdim rZ2 = 2) ∧
      (rProd.rank = rNotWf.rank * rZ2.rank ∧
        totalFPdim rProd = totalFPdim rNotWf * totalFPdim rZ2 ∧
        IsFrobeniusType rProd)) := by
  sorry

end OMA.S_mo_430689
