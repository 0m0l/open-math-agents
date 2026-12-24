import OMAStatements.S_mo_311820
import Mathlib

open OMA.S_mo_311820
open scoped BigOperators

namespace OMA.P_mo_311820

def asRing {K : Type} (F : FieldData K) : CommRing K :=
  letI : Add K := ⟨F.add⟩
  letI : Mul K := ⟨F.mul⟩
  letI : Neg K := ⟨F.neg⟩
  letI : Zero K := ⟨F.zero⟩
  letI : One K := ⟨F.one⟩
  CommRing.ofMinimalAxioms F.add_assoc F.zero_add
    (fun a => (F.add_comm (F.neg a) a).trans (F.add_neg a))
    F.mul_assoc F.mul_comm F.one_mul F.left_distrib

lemma mulNonzero {K : Type} (F : FieldData K) {a b : K}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  letI := asRing F
  have hi : F.inv a * a = (1 : K) := (F.mul_comm _ _).trans (F.mul_inv_cancel a ha)
  intro h
  change a * b = 0 at h
  apply hb
  change b = 0
  calc
    b = (F.inv a * a) * b := by rw [hi, one_mul]
    _ = 0 := by rw [mul_assoc, h, mul_zero]

lemma powNonzero {K : Type} (F : FieldData K) {q : K} (hq : q ≠ F.zero) (n : Nat) :
    fPow F q n ≠ F.zero := by
  induction n with
  | zero => exact F.one_ne_zero
  | succ n ih => exact mulNonzero F ih hq

lemma powAdd {K : Type} (F : FieldData K) (q : K) (m n : Nat) :
    fPow F q (m + n) = F.mul (fPow F q m) (fPow F q n) := by
  letI := asRing F
  induction n with
  | zero =>
    change fPow F q m = fPow F q m * (1 : K)
    rw [mul_one]
  | succ n ih =>
    change fPow F q (m + n) * q = fPow F q m * (fPow F q n * q)
    change fPow F q (m + n) = fPow F q m * fPow F q n at ih
    rw [ih, mul_assoc]

lemma telescope {K : Type} (F : FieldData K) (q : K) (n : Nat) :
    F.mul (fSub F (fPow F q 2) F.one) (qIntScaled F q n) =
      fSub F (fPow F q (2 * n)) F.one := by
  letI := asRing F
  induction n with
  | zero =>
    change (fPow F q 2 - (1 : K)) * 0 = 1 - 1
    simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, powAdd]
    change (fPow F q 2 - (1 : K)) * (qIntScaled F q n + fPow F q (2 * n)) =
      fPow F q (2 * n) * fPow F q 2 - 1
    change (fPow F q 2 - (1 : K)) * qIntScaled F q n = fPow F q (2 * n) - 1 at ih
    rw [mul_add, ih]
    ring

lemma intNonzero {K : Type} (F : FieldData K) (q : K) (h : IsNonRootOfUnity F q)
    (n : Nat) : qInt F q (n + 1) ≠ F.zero := by
  letI := asRing F
  have hi : F.inv q ≠ F.zero := by
    intro hz
    have he : q * F.inv q = (1 : K) := F.mul_inv_cancel q h.1
    rw [hz] at he
    change q * (0 : K) = 1 at he
    rw [mul_zero] at he
    exact F.one_ne_zero he.symm
  have hs : qIntScaled F q (n + 1) ≠ F.zero := by
    intro hz
    have he := telescope F q (n + 1)
    rw [hz] at he
    change (fPow F q 2 - (1 : K)) * 0 = fPow F q (2 * (n + 1)) - 1 at he
    rw [mul_zero] at he
    exact h.2 _ (by omega) (sub_eq_zero.mp he.symm)
  exact mulNonzero F (powNonzero F hi n) hs

lemma rootVanishing {K : Type} (F : FieldData K) (q : K) (n : Nat)
    (h : fPow F q (n + 1) = F.one) (h₂ : fPow F q 2 ≠ F.one) :
    qInt F q (n + 1) = F.zero := by
  letI := asRing F
  have hp : fPow F q (2 * (n + 1)) = F.one := by
    rw [show 2 * (n + 1) = (n + 1) + (n + 1) by omega, powAdd, h]
    exact F.one_mul F.one
  have he := telescope F q (n + 1)
  rw [hp] at he
  change (fPow F q 2 - (1 : K)) * qIntScaled F q (n + 1) = 1 - 1 at he
  rw [sub_self] at he
  have hs : qIntScaled F q (n + 1) = F.zero := by
    by_contra hn
    exact mulNonzero F (sub_ne_zero.mpr h₂) hn he
  change fPow F (F.inv q) n * qIntScaled F q (n + 1) = (0 : K)
  rw [hs]
  exact mul_zero _

lemma sumCoordinates {K : Type} (F : FieldData K) (d : Nat) (g : Fin d → K) :
    letI := asRing F
    fSumFin F g = ∑ i, g i := by
  letI := asRing F
  induction d with
  | zero =>
    exact (Finset.sum_empty (f := g)).symm
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    change fSumFin F (fun i : Fin d => g i.castSucc) + g (Fin.last d) = _
    rw [ih]

lemma coordinates {K : Type} (F : FieldData K) (d : Nat) (c : Fin d → K) :
    basisLinComb F c = c := by
  letI := asRing F
  funext i
  unfold basisLinComb
  rw [sumCoordinates]
  have hv (j : Fin d) : i.val = j.val ↔ i = j :=
    ⟨Fin.ext, fun h => congrArg Fin.val h⟩
  have ht (j : Fin d) : F.mul (c j) (stdBasisVec F j i) =
      if i = j then c j else (0 : K) := by
    change c j * (if i.val = j.val then (1 : K) else 0) = _
    by_cases h : i = j
    · simp only [if_pos h, if_pos ((hv j).mpr h), mul_one]
    · simp only [if_neg h, if_neg (mt (hv j).mp h), mul_zero]
  simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma twoPowBound (n : Nat) : 1 ≤ twoIntPow n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 1 ≤ 2 * twoIntPow n
    omega

end OMA.P_mo_311820

open OMA.P_mo_311820

theorem OMA.solution : type_of% @OMA.S_mo_311820.main := by
  refine ⟨⟨@telescope, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro K F q h
    constructor
    · intro n hn
      cases n with
      | zero => omega
      | succ n => exact intNonzero F q h n
    · intro n
      induction n with
      | zero => exact F.one_ne_zero
      | succ n ih => exact mulNonzero F ih (intNonzero F q h n)
  · intro K F q m hm _ h h₂
    cases m with
    | zero => omega
    | succ n => exact rootVanishing F q n h h₂
  · intro K F d c
    refine ⟨coordinates F d c, fun h j => ?_⟩
    rw [coordinates] at h
    exact congrFun h j
  · intro K F
    dsimp
    intro hn h σ he
    rw [σ.map_add, σ.map_one] at he
    exact h ((congrArg (F.mul (F.add F.one F.one)) he).trans (F.mul_inv_cancel _ hn))
  · intro m hm
    cases m with
    | zero => omega
    | succ n =>
      change 2 * twoIntPow n ≠ 1
      have h := twoPowBound n
      omega
