import OMAReductions.R_mo_108852_R1
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring

-- Credit: @KOTATOYADA
open OMA.S_mo_108852 Polynomial
namespace NewtonBasis
noncomputable section
variable {R : Type} [CommRing R] (x : ℕ → R)

def pref (j : ℕ) : R[X] := ∏ t ∈ Finset.range j, (1 + X * C (x t))

def entry (i j : ℕ) : R :=
  if i ≤ j then (-1 : R) ^ (j-i) * (pref x j).coeff (j-i) else 0

lemma step (j d : ℕ) : (pref x (j+1)).coeff (d+1) =
    (pref x j).coeff (d+1) + x j * (pref x j).coeff d := by
  unfold pref
  rw [Finset.prod_range_succ, mul_comm, add_mul, one_mul, mul_assoc,
    coeff_add, coeff_X_mul, coeff_C_mul]

lemma high (j d : ℕ) (h : j < d) : (pref x j).coeff d = 0 := by
  induction j generalizing d with
  | zero => simp [pref, coeff_one, Nat.ne_of_gt h]
  | succ j ih =>
    cases d with
    | zero => omega
    | succ d => rw [step, ih _ (by omega), ih d (by omega), mul_zero, add_zero]

lemma diag (j : ℕ) : entry x j j = 1 := by
  have h : (pref x j).coeff 0 = 1 := by
    induction j with
    | zero => simp [pref]
    | succ j ih =>
      unfold pref at *
      rw [Finset.prod_range_succ, mul_comm, add_mul, one_mul, mul_assoc,
        coeff_add, coeff_X_mul_zero, add_zero, ih]
  simp [entry, h]

lemma shift (i j : ℕ) :
    entry x i (j+1) + entry x i j * x j =
      if i = 0 then 0 else entry x (i-1) j := by
  by_cases hi : i = 0
  · subst i
    simp only [entry, Nat.zero_le, if_true, Nat.sub_zero, step, high x j (j+1) (by omega), pow_succ]
    ring
  rw [if_neg hi]
  by_cases h : i ≤ j
  · have he : j+1-i = j-i+1 := by omega
    have hf : j-(i-1) = j-i+1 := by omega
    simp only [entry, if_pos h, if_pos (show i ≤ j+1 by omega),
      if_pos (show i-1 ≤ j by omega), he, hf, step, pow_succ]
    ring
  by_cases he : i = j+1
  · subst i
    rw [diag, Nat.add_sub_cancel, diag]
    simp [entry]
  simp [entry, show ¬ i ≤ j+1 by omega, h, show ¬ i-1 ≤ j by omega]

end
end NewtonBasis

open NewtonBasis

theorem OMA.solution : OMA.R_mo_108852_R1.H3 := by
  classical
  intro R _ n x
  let f : ℕ → R := fun i => if h : i < n then x ⟨i,h⟩ else 0
  have fx (i : Fin n) : f i.val = x i := by simp [f]
  have full : pref f n = chernPoly x := by
    unfold pref chernPoly
    rw [← Fin.prod_univ_eq_prod_range]
    simp only [fx]
  let P : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => entry f i.val j.val
  let B : Matrix (Fin n) (Fin n) R := Matrix.of fun i j =>
    (if i = j then x j else 0) + (if i.val = j.val+1 then 1 else 0)
  have up : P.IsUpperTriangular := by
    intro i j hij
    exact if_neg (not_le.mpr (show j.val < i.val from hij))
  have unit : IsUnit P := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular up]
    simp [P, diag]
  refine ⟨unit.unit, B, ?_, ?_, ?_⟩
  · intro i j hij
    have h : i.val < j.val := hij
    simp [B, show i ≠ j by omega, show i.val ≠ j.val+1 by omega]
  · intro i
    simp [B]
  change companion n (chernPoly x).coeff * P = P * B
  ext i j
  have lhs : (companion n (chernPoly x).coeff * P) i j =
      (if i.val = 0 then 0 else entry f (i.val-1) j.val) +
      (if j.val+1 = n then -entry f i.val n else 0) := by
    rw [Matrix.mul_apply]
    trans ∑ l : Fin n, ((if i.val = l.val+1 then entry f l.val j.val else 0) +
      (if l = j then (if j.val+1 = n then -entry f i.val n else 0) else 0))
    · apply Finset.sum_congr rfl
      intro l _
      by_cases hl : l.val+1 = n
      · by_cases he : l = j
        · subst l
          simp [companion, P, hl, diag, i.isLt.ne]
          simp [entry, full, i.isLt.le]
        · simp [companion, P, hl, he, entry, show ¬ l ≤ j by omega,
            i.isLt.ne]
      · by_cases he : l = j
        · subst l
          simp [companion, P, hl, ite_mul]
        · simp [companion, P, hl, he, ite_mul]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]
    congr 1
    by_cases hi : i.val = 0
    · simp [hi]
    rw [if_neg hi, Finset.sum_eq_single (⟨i.val-1, by omega⟩ : Fin n)]
    · rw [if_pos (show i.val = i.val-1+1 by omega)]
    · intro l _ hl
      rw [if_neg (by intro e; apply hl; apply Fin.ext; dsimp; omega)]
    · simp
  rw [lhs, Matrix.mul_apply]
  simp only [B, Matrix.of_apply, mul_add, mul_ite, mul_zero, mul_one, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, P]
  have hs := shift f i.val j.val
  rw [fx] at hs
  by_cases hj : j.val+1 = n
  · rw [if_pos hj]
    have hz : (∑ l : Fin n, if l.val = j.val+1 then entry f i.val l.val else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      rw [if_neg (by omega)]
    rw [hz, ← hs, hj]
    ring
  · rw [if_neg hj, Finset.sum_eq_single (⟨j.val+1, by omega⟩ : Fin n)]
    · simp only [if_true, add_zero]
      exact (add_comm _ _).trans hs |>.symm
    · intro l _ hl
      rw [if_neg (by intro e; apply hl; apply Fin.ext; dsimp; omega)]
    · simp


