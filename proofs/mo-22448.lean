import OMAStatements.S_mo_22448
import Mathlib

open OMA.S_mo_22448
open scoped BigOperators

namespace DegreeHelpers

private theorem pullPower {m : Nat} {X Y : ProjIntersectionRing m}
    (F : FiniteProjMorphism X Y) (y : Y.A) (k : Nat) :
    F.pull (ringPow Y y k) = ringPow X (F.pull y) k := by
  induction k with
  | zero => exact F.pull_one
  | succ k ih => rw [ringPow, ringPow, F.pull_mul, ih]

private theorem scaledPower {m : Nat} (R : ProjIntersectionRing m)
    (d : Nat) (x : R.A) (k : Nat) :
    ringPow R (R.natSmul d x) (k + 1) =
      R.natSmul (natPow d (k + 1)) (ringPow R x (k + 1)) := by
  induction k with
  | zero => simp only [ringPow, natPow, Nat.mul_one, R.natSmul_mul]
  | succ k ih =>
    rw [ringPow, ih, R.natSmul_mul, R.mul_natSmul, R.natSmul_natSmul]
    rfl

private theorem degreeFormula (m : Nat) (X Y : ProjIntersectionRing m)
    (F : FiniteProjMorphism X Y) :
    (F.mapDeg : Int) * projDeg Y = (natPow F.polyDeg m : Int) * projDeg X := by
  have hp := F.proj_formula X.one (ringPow Y Y.H m)
  rw [X.one_mul, F.push_one, Y.natSmul_mul, Y.one_mul] at hp
  have hd := congrArg Y.degInt hp
  rw [F.degInt_push, Y.degInt_natSmul, pullPower, F.pull_H] at hd
  change X.degInt (ringPow X (X.natSmul F.polyDeg X.H) m) =
    (F.mapDeg : Int) * projDeg Y at hd
  rw [← hd]
  cases m with
  | zero => simp [ringPow, natPow, projDeg]
  | succ k => rw [scaledPower, X.degInt_natSmul]; rfl

private theorem natPower (d k : Nat) : natPow d k = d ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [natPow, ih, pow_succ']

private theorem binomChoose (n i : Nat) : binom n i = n.choose i := by
  induction n generalizing i with
  | zero => cases i <;> rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => rw [binom, Nat.choose_succ_succ, ih, ih]

private theorem segreCoeff (a b k : Nat) (i : Fin (a + 1)) (j : Fin (b + 1)) :
    segrePow a b k i j = if i.val + j.val = k then (binom k i.val : Int) else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [segrePow, prodOne, Nat.add_eq_zero_iff]
    by_cases h : i.val = 0 ∧ j.val = 0
    · rw [if_pos h, if_pos h, h.1]
      rfl
    · rw [if_neg h, if_neg h]
  | succ k ih =>
    cases hi : i.val with
    | zero =>
      cases hj : j.val with
      | zero => simp [segrePow, prodAdd, mulH1, mulH2, hi, hj]
      | succ v =>
        simp [segrePow, prodAdd, mulH1, mulH2, hi, hj, ih, binom]
    | succ u =>
      cases hj : j.val with
      | zero =>
        by_cases h : u = k
        · subst u
          have hz : binom k (k + 1) = 0 := by
            rw [binomChoose, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
          simp [segrePow, prodAdd, mulH1, mulH2, hi, hj, ih, binom, hz]
        · simp [segrePow, prodAdd, mulH1, mulH2, hi, hj, ih, h]
      | succ v =>
        by_cases h : u + v + 1 = k
        · have h₁ : u + (v + 1) = k := by omega
          have h₂ : u + 1 + v = k := by omega
          have h₃ : u + 1 + (v + 1) = k + 1 := by omega
          simp [segrePow, prodAdd, mulH1, mulH2, hi, hj, ih, h₁, h₂, h₃, binom]
        · have h₁ : u + (v + 1) ≠ k := by omega
          have h₂ : u + 1 + v ≠ k := by omega
          have h₃ : u + 1 + (v + 1) ≠ k + 1 := by omega
          simp [segrePow, prodAdd, mulH1, mulH2, hi, hj, ih, h₁, h₂, h₃]

private theorem sumAsFinset (k : Nat) (f : Fin k → Int) :
    sumInt k f = ∑ i, f i := by
  induction k with
  | zero => simp [sumInt]
  | succ k ih =>
    rw [sumInt, Fin.sum_univ_succ, ih]
    rfl

end DegreeHelpers

open DegreeHelpers in
theorem OMA.solution : type_of% @OMA.S_mo_22448.main := by
  refine ⟨degreeFormula, ?_, ?_, segreCoeff, ?_, ?_, ?_, ?_⟩
  · intro m X Y F hx hy
    have h := degreeFormula m X Y F
    simp only [hx, hy, mul_one] at h
    have he : F.mapDeg = natPow F.polyDeg m := by exact_mod_cast h
    refine ⟨he, ?_⟩
    intro hm hd
    rw [he, natPower]
    simpa only [pow_one] using
      (pow_lt_pow_right₀ (a := F.polyDeg) (m := 1) (n := m) (by omega) (by omega))
  · intro m X Y F h
    simpa [h] using degreeFormula m X Y F
  · intro a b
    simpa [prodDegInt] using
      segreCoeff a b (a + b) ⟨a, Nat.lt_succ_self a⟩ ⟨b, Nat.lt_succ_self b⟩
  · decide
  · intro k d m
    unfold blowupPair
    rw [sumAsFinset]
    have hn (i : Fin k) : 0 ≤ m i * m i := mul_self_nonneg _
    constructor
    · have hsum : 0 ≤ ∑ i, m i * m i := Finset.sum_nonneg fun i _ => hn i
      omega
    · rintro ⟨i, hi⟩
      have hsum : m i * m i ≤ ∑ j, m j * m j :=
        Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
      have hpos : 0 < m i * m i := mul_self_pos.mpr hi
      omega
  · constructor
    · intro x y z
      simp only [cremonaMap]
      constructor
      · ring
      · constructor <;> ring
    · decide
