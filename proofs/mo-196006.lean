import OMAStatements.S_mo_196006
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_196006 Matrix

namespace Mirab

variable {n : ℕ} {R : Type} [CommRing R]

abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

def blk (A : Mat n R) (v : Fin n → R) : Mat (n+1) R :=
  fun i j => if hi : i.val < n then
    if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else v ⟨i.val, hi⟩
  else eLast n R j

variable (A B : Mat n R) (v w : Fin n → R)

lemma tl (i j : Fin n) : blk A v i.castSucc j.castSucc = A i j := by
  simp [blk, i.isLt, j.isLt]

lemma tr (i : Fin n) : blk A v i.castSucc (Fin.last n) = v i := by
  simp [blk, i.isLt]

lemma bot (j : Fin (n+1)) : blk A v (Fin.last n) j = eLast n R j := by
  simp [blk]

lemma row (M : Mat (n+1) R) (j : Fin (n+1)) :
    vecMul (eLast n R) M j = M (Fin.last n) j := by
  simp [vecMul, dotProduct, eLast, ite_mul]

lemma prod : blk A v * blk B w = blk (A * B) (A.mulVec w + v) := by
  ext i j
  cases i using Fin.lastCases
  · rw [mul_apply, bot]
    simp only [bot]
    exact (row (blk B w) j).trans (bot B w j)
  · cases j using Fin.lastCases
    · rw [mul_apply, Fin.sum_univ_castSucc]
      simp only [tl, tr, bot, eLast, if_true, mul_one, Pi.add_apply, mulVec, dotProduct]
    · rename_i i j
      rw [mul_apply, Fin.sum_univ_castSucc]
      simp [tl, tr, bot, eLast, mul_apply]

lemma ident : blk (1 : Mat n R) 0 = 1 := by
  ext i j
  cases i using Fin.lastCases
  · simp [bot, eLast, one_apply, eq_comm]
  · cases j using Fin.lastCases <;> simp [tl, tr, one_apply]

lemma uni : unipotentEmbed v = blk 1 v := by
  ext i j
  cases i using Fin.lastCases
  · simp [unipotentEmbed, bot]
  · rename_i i
    cases j using Fin.lastCases
    · simp [unipotentEmbed, tr, i.isLt]
    · rename_i j
      simp [unipotentEmbed, tl, i.isLt, j.isLt, one_apply]

lemma levi : leviEmbed A = blk A 0 := by
  ext i j
  cases i using Fin.lastCases
  · simp [leviEmbed, bot]
  · rename_i i
    cases j using Fin.lastCases
    · simp [leviEmbed, tr, i.isLt]
    · rename_i j
      simp [leviEmbed, tl, i.isLt, j.isLt]

lemma toOnes {K : Type} [Field K] (x : Fin n → K) (hx : x ≠ 0) :
    ∃ U : (Mat n K)ˣ, vecMul x U.val = fun _ => 1 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  let D : Mat n K := fun k j => if k = i then (1 - x j) / x i else 0
  have act (z : Fin n → K) (j : Fin n) :
      vecMul z (1 + D) j = z j + z i * ((1 - x j) / x i) := by
    rw [vecMul_add, vecMul_one]
    simp [vecMul, dotProduct, D, mul_ite]
  have pivot (z : Fin n → K) : vecMul z (1 + D) i = z i / x i := by
    rw [act]
    field_simp
    ring
  have hu : IsUnit (1 + D) := by
    apply vecMul_injective_iff_isUnit.mp
    intro z t h
    change vecMul z (1 + D) = vecMul t (1 + D) at h
    have he := congrFun h i
    rw [pivot, pivot] at he
    have eq : z i = t i := (div_left_inj' hi).mp he
    funext j
    have hj := congrFun h j
    rw [act, act, eq] at hj
    exact add_right_cancel hj
  obtain ⟨U, hU⟩ := hu
  refine ⟨U, ?_⟩
  rw [hU]
  funext j
  rw [act]
  field_simp
  ring

lemma inj {A B : Mat n R} {v w : Fin n → R} (h : blk A v = blk B w) :
    v = w ∧ A = B := by
  constructor
  · funext i
    rw [← tr A v i, h, tr]
  · ext i j
    rw [← tl A v i j, h, tl]

lemma splitBlk (M : Mat (n+1) R) (h : IsMirabolic M) :
    ∃ (A : Mat n R) (v : Fin n → R), M = blk A v := by
  let A : Mat n R := fun i j => M i.castSucc j.castSucc
  let v : Fin n → R := fun i => M i.castSucc (Fin.last n)
  refine ⟨A, v, ?_⟩
  ext i j
  cases i using Fin.lastCases
  · rw [bot, h.1]
  · cases j using Fin.lastCases
    · rw [tr]
    · rw [tl]

lemma fixed (M : Mat (n+1) R) (hu : IsUnit M) :
    vecMul (eLast n R) M = eLast n R ↔ IsMirabolic M := by
  simp only [funext_iff, row, IsMirabolic, hu, and_true]

lemma invMir (M N : Mat (n+1) R) (h : IsMirabolic M)
    (p : M * N = 1) (q : N * M = 1) : IsMirabolic N := by
  apply (fixed N ⟨⟨N, M, q, p⟩, rfl⟩).mp
  have e := (fixed M h.2).mpr h
  exact (congrArg (fun x => vecMul x N) e.symm).trans (by
    simp only [vecMul_vecMul, p, vecMul_one])

lemma mirBlk (h : IsUnit A) : IsMirabolic (blk A v) := by
  obtain ⟨U, rfl⟩ := h
  refine ⟨bot _ _, ⟨⟨blk (↑U) v, blk U.inv (-(U.inv.mulVec v)), ?_, ?_⟩, rfl⟩⟩
  · rw [prod, mulVec_neg, mulVec_mulVec, U.val_inv, one_mulVec, neg_add_cancel, ident]
  · rw [prod, U.inv_val, add_neg_cancel, ident]

lemma unitBlk (h : IsMirabolic (blk A v)) : IsUnit A := by
  obtain ⟨U, hu⟩ := h.2
  have p := U.val_inv
  have q := U.inv_val
  rw [hu] at p q
  obtain ⟨B, w, hw⟩ := splitBlk _ (invMir _ _ h p q)
  rw [hw, prod, ← ident] at p q
  exact ⟨⟨A, B, (inj p).2, (inj q).2⟩, rfl⟩

end Mirab

open Mirab

theorem OMA.solution : type_of% @OMA.S_mo_196006.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n R inst
    refine ⟨(fixed _ isUnit_one).mp (vecMul_one _), ?_, invMir⟩
    intro M N h k
    apply (fixed _ (h.2.mul k.2)).mp
    rw [← vecMul_vecMul, (fixed M h.2).mpr h, (fixed N k.2).mpr k]
  · intro n R inst
    simp only [uni, levi]
    refine ⟨ident, ?_, fun v => mirBlk _ v isUnit_one, ?_, ident, ?_,
      fun A h => mirBlk A _ h, ?_, ?_, ?_⟩
    · intro v w
      rw [Mirab.prod, one_mul, one_mulVec, add_comm v w]
    · exact fun _ _ h => (inj h).1
    · intro A B
      rw [Mirab.prod, mulVec_zero, add_zero]
    · exact fun _ _ h => (inj h).2
    · intro A B v h
      rw [Mirab.prod, mul_one, add_zero, Mirab.prod, h, mulVec_zero, zero_add]
    · intro M
      simp only [Mirab.prod, one_mul, mulVec_zero, zero_add]
      constructor
      · intro h
        obtain ⟨A, v, rfl⟩ := splitBlk M h
        exact ⟨v, A, unitBlk A v h, rfl, fun _ _ e => inj e.symm⟩
      · rintro ⟨v, A, hu, rfl, _⟩
        exact mirBlk A v hu
  · intro n K inst
    constructor
    · intro A x hu hx h
      apply hx
      apply vecMul_injective_iff_isUnit.mpr hu
      exact h.trans (zero_vecMul A).symm
    · intro x y hx hy
      obtain ⟨U, hU⟩ := toOnes x hx
      obtain ⟨V, hV⟩ := toOnes y hy
      refine ⟨U.val * V.inv, U.isUnit.mul (show IsUnit V.inv from (V⁻¹).isUnit), ?_⟩
      rw [← vecMul_vecMul, hU, ← hV, vecMul_vecMul, V.val_inv, vecMul_one]
  · exact fun _ _ _ A hu => fixed A hu
