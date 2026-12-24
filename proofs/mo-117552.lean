import OMAStatements.S_mo_117552
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_117552

namespace OMA.P_mo_117552

lemma popovQuot {K : Type*} [CommRing K] (q : ℕ) (a b : K) :
    adjQuot (popovMat q a b) = (a ^ q, b + a * (a ^ q - a)) := by
  apply Prod.ext <;> simp [adjQuot, matTr, matTr2, popovMat] <;> ring

lemma intertwine {K : Type*} [CommRing K] (M : Mat3 K) (hM : matDet M = 1)
    (v : Fin 3 → K) :
    matMul M (conjMat M v) =
      matMul (conjMat M v) (steinbergSec (matTr M) (matTr2 M)) := by
  funext i j
  fin_cases j
  · simp [matMul, conjMat, steinbergSec, matVec] <;> ring
  · calc
      _ = matMul (conjMat M v) (steinbergSec (matTr M) (matTr2 M)) i 1 +
            (matDet M - 1) * v i := by
        fin_cases i <;>
          simp [matMul, conjMat, steinbergSec, matVec, matTr, matTr2, matDet] <;> ring
      _ = _ := by simp [hM]
  · simp [matMul, conjMat, steinbergSec, matVec]

lemma powerBijection {K : Type*} [Field K] (p : ℕ)
    (hsub : ∀ x y : K, (x - y) ^ p = x ^ p - y ^ p)
    (hsurj : ∀ y : K, ∃ x : K, x ^ p = y) (d : ℕ) :
    Function.Bijective (fun x : K => x ^ (p ^ d)) := by
  have hp : Function.Bijective (fun x : K => x ^ p) := by
    refine ⟨?_, hsurj⟩
    intro x y hxy
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := p)
    change x ^ p = y ^ p at hxy
    rw [hsub, hxy, sub_self]
  induction d with
  | zero =>
    simp only [pow_zero, pow_one]
    exact Function.bijective_id
  | succ d ih => simpa [Function.comp_def, pow_succ p d, pow_mul] using hp.comp ih

end OMA.P_mo_117552

open OMA.P_mo_117552

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_117552.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ a b
    simp [matDet, adjQuot, matTr, matTr2, steinbergSec, cyclicBasis, matVec, vecE3]
  · intro K _ M
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [matMul, matTr, matTr2, matDet, matId] <;> ring
    · intro hM v
      refine ⟨?_, intertwine M hM v⟩
      simp [matDet, conjMat, cyclicBasis] <;> ring
  · intro K _ q a b
    refine ⟨?_, popovQuot q a b, ?_⟩ <;>
      simp [matDet, popovMat, cyclicBasis, matVec, vecE3]
  · intro K _ p d _ _ hsub hsurj
    obtain ⟨hinj, hsurj'⟩ := powerBijection p hsub hsurj d
    constructor
    · rintro ⟨a, b⟩ ⟨x, y⟩ h
      simp only [popovQuot, Prod.mk.injEq] at h
      obtain rfl := hinj h.1
      exact congrArg (Prod.mk a) (add_right_cancel h.2)
    · rintro ⟨x, y⟩
      obtain ⟨a, ha⟩ := hsurj' x
      refine ⟨(a, y - a * (a ^ (p ^ d) - a)), ?_⟩
      change a ^ (p ^ d) = x at ha
      simp [popovQuot, ha]
  · intro K _ p d hp hd hchar
    have hq : 1 < p ^ d := calc
      1 < p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ d := Nat.pow_le_pow_right (by omega) hd
    constructor
    · intro g
      simp [compPowCoeff, Nat.mod_eq_of_lt hq]
    · intro a
      have hd' : d ≠ 0 := by omega
      simp [Nat.cast_pow, hchar, zero_pow hd']
