import OMAStatements.S_mo_139026
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

open OMA.S_mo_139026
open scoped BigOperators Matrix QuadraticAlgebra

namespace OMA.P_mo_139026

abbrev K := QuadraticAlgebra ℚ (-1) 0
instance : Fact (∀ q : ℚ, q ^ 2 ≠ -1 + 0 * q) :=
  ⟨fun q h => by linarith [sq_nonneg q]⟩

def enc (z : ℚ × ℚ) : K := ⟨z.1, z.2⟩
lemma enc_inj : Function.Injective enc := fun ⟨a,b⟩ ⟨c,d⟩ h =>
  Prod.ext (congrArg QuadraticAlgebra.re h) (congrArg QuadraticAlgebra.im h)

@[simp] lemma enc_real (q : ℚ) : enc (q, 0) = (q : K) := rfl
@[simp] lemma enc_add (z w : ℚ × ℚ) : enc (cAdd z w) = enc z + enc w := rfl
@[simp] lemma enc_sub (z w : ℚ × ℚ) : enc (cSub z w) = enc z - enc w := rfl
@[simp] lemma enc_mul (z w : ℚ × ℚ) : enc (cMul z w) = enc z * enc w := by
  apply QuadraticAlgebra.ext <;> simp [enc, cMul] <;> ring
@[simp] lemma enc_star (z : ℚ × ℚ) : enc (cConj z) = star (enc z) := by
  apply QuadraticAlgebra.ext <;> simp [enc, cConj]
lemma enc_div (z : ℚ × ℚ) (r : ℕ) (hr : (r : K) ≠ 0) :
    enc (z.1 / r, z.2 / r) = enc z / (r : K) := by
  have hq : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.cast_ne_zero.mp hr)
  apply (eq_div_iff hr).2
  apply QuadraticAlgebra.ext <;>
    simp [enc, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, div_mul_cancel₀, hq]

lemma sumC (n : ℕ) (f : Fin n → ℚ × ℚ) : enc (finSumC n f) = ∑ i, enc (f i) := by
  induction n with
  | zero => simp [finSumC]
  | succ n ih => rw [finSumC, enc_add, ih, Fin.sum_univ_castSucc]
lemma sumQ (n : ℕ) (f : Fin n → ℚ) : finSumQ n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumQ]
  | succ n ih => rw [finSumQ, ih, Fin.sum_univ_castSucc]

abbrev M (r : ℕ) := Matrix (Fin r) (Fin r) K
def embedMat {r : ℕ} (A : Fin r → Fin r → ℚ × ℚ) : M r := fun i j => enc (A i j)

@[simp] lemma tr {r : ℕ} (A : Fin r → Fin r → ℚ × ℚ) :
    enc (matTr r A) = (embedMat A).trace := sumC _ _
@[simp] lemma adj {r : ℕ} (A : Fin r → Fin r → ℚ × ℚ) :
    embedMat (matAdj r A) = (embedMat A)ᴴ := Matrix.ext fun i j => enc_star (A j i)
@[simp] lemma mulM {r : ℕ} (A B : Fin r → Fin r → ℚ × ℚ) :
    embedMat (matMul r A B) = embedMat A * embedMat B := by
  apply Matrix.ext
  intro i j
  simp [embedMat, matMul, Matrix.mul_apply, sumC]
@[simp] lemma addM {r : ℕ} (A B : Fin r → Fin r → ℚ × ℚ) :
    embedMat (matAdd r A B) = embedMat A + embedMat B := rfl
@[simp] lemma scalarM {r : ℕ} (c : ℚ × ℚ) :
    embedMat (matScale r c (matId r)) = enc c • (1 : M r) := by
  apply Matrix.ext
  intro i j
  change enc (cMul c (matId r i j)) = enc c * (1 : M r) i j
  rw [enc_mul, Matrix.one_apply]
  by_cases h : i = j <;> simp [matId, h]

def center {r : ℕ} (X : M r) : M r := X - (X.trace / (r : K)) • 1
@[simp] lemma traceFree {r : ℕ} (A : Fin r → Fin r → ℚ × ℚ) (h : (r : K) ≠ 0) :
    embedMat (matTraceFree r A) = center (embedMat A) := by
  change embedMat A - embedMat (matScale r _ (matId r)) = _
  simp [center, enc_div, h]

lemma trace_one_fin (r : ℕ) : Matrix.trace (1 : M r) = (r : K) := by
  simp [Matrix.trace_one]
lemma center_trace {r : ℕ} (h : (r : K) ≠ 0) (X : M r) : (center X).trace = 0 := by
  simp [center, Matrix.trace_sub, Matrix.trace_smul, trace_one_fin, smul_eq_mul, h]
lemma center_add {r : ℕ} (X Y : M r) : center (X + Y) = center X + center Y := by
  simp only [center, Matrix.trace_add, add_div, add_smul]
  abel
lemma center_scalar {r : ℕ} (h : (r : K) ≠ 0) (c : K) : center (c • (1 : M r)) = 0 := by
  simp [center, Matrix.trace_smul, trace_one_fin, smul_eq_mul, h]
lemma center_adj {r : ℕ} (X : M r) : (center X)ᴴ = center (Xᴴ) := by
  simp [center, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.trace_conjTranspose, star_div₀]
lemma trace_center_mul {r : ℕ} (h : (r : K) ≠ 0) (X Y : M r) :
    (center X * center Y).trace = (X * Y).trace - X.trace * Y.trace / (r : K) := by
  simp only [center, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    Matrix.trace_sub, Matrix.trace_smul, trace_one_fin, smul_eq_mul]
  field_simp <;> ring

lemma disc {r : ℕ} (h : (r : K) ≠ 0) (A D B : Fin r → Fin r → ℚ × ℚ) :
    bogomolovDisc r A D B =
      cMul (2 * (r : ℚ), 0)
        (cSub (matTr r (matMul r (matTraceFree r B) (matAdj r (matTraceFree r B))))
              (matTr r (matMul r (matTraceFree r A) (matTraceFree r D)))) := by
  apply enc_inj
  simp only [bogomolovDisc, chern2, chern1Sq, enc_sub, enc_mul, enc_real, tr, adj, mulM,
    traceFree _ h, center_adj, trace_center_mul h, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast,
    Rat.cast_ofNat, Rat.cast_one]
  field_simp <;> ring

lemma frob {r : ℕ} (A : Fin r → Fin r → ℚ × ℚ) :
    (embedMat A * (embedMat A)ᴴ).trace = (matFrobSq r A : K) := by
  have entry (z : ℚ × ℚ) : enc z * star (enc z) = (cNormSq z : K) := by
    apply QuadraticAlgebra.ext <;> simp [enc, cNormSq] <;> ring
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, embedMat,
    entry, matFrobSq, sumQ, Rat.cast_sum]

lemma norm_nonneg (z : ℚ × ℚ) : 0 ≤ cNormSq z :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
lemma frob_nonneg {r : ℕ} (A : Fin r → Fin r → ℚ × ℚ) : 0 ≤ matFrobSq r A := by
  simp only [matFrobSq, sumQ]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg (A i j)
lemma frob_zero {r : ℕ} (A : Fin r → Fin r → ℚ × ℚ) :
    matFrobSq r A = 0 ↔ ∀ i j, A i j = (0, 0) := by
  simp only [matFrobSq, sumQ]
  rw [Fintype.sum_eq_zero_iff_of_nonneg
    (fun i => Finset.sum_nonneg fun j _ => norm_nonneg (A i j))]
  have inner (i : Fin r) : (∑ j, cNormSq (A i j)) = 0 ↔ ∀ j, cNormSq (A i j) = 0 :=
    (Fintype.sum_eq_zero_iff_of_nonneg (fun j => norm_nonneg (A i j))).trans funext_iff
  have hz (z : ℚ × ℚ) : cNormSq z = 0 ↔ z = (0, 0) := by
    rcases z with ⟨a,b⟩
    simp [cNormSq, add_eq_zero_iff_of_nonneg (mul_self_nonneg a) (mul_self_nonneg b)]
  simp only [funext_iff, Pi.zero_apply, inner, hz]

lemma lift_zero {r : ℕ} {A : Fin r → Fin r → ℚ × ℚ} (h : embedMat A = 0) (i j : Fin r) :
    A i j = (0, 0) := enc_inj (congrFun (congrFun h i) j)

end OMA.P_mo_139026

open OMA.P_mo_139026

theorem OMA.solution : type_of% @OMA.S_mo_139026.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr A D B
    have h : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact ⟨enc_inj (by simpa [traceFree _ h] using center_trace h (embedMat A)), disc h A D B⟩
  · intro r hr A D B lam hA _ hAD
    have h : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpos : (0 : ℚ) < 2 * r := by positivity
    let A₀ := matTraceFree r A
    let D₀ := matTraceFree r D
    let B₀ := matTraceFree r B
    have ha : (embedMat A₀)ᴴ = embedMat A₀ := by
      simpa [A₀, traceFree _ h, center_adj, ← adj, hA]
    have hd : embedMat D₀ = - embedMat A₀ := by
      have hs := congrArg (fun X => center (embedMat X)) hAD
      have hs' : embedMat A₀ + embedMat D₀ = 0 := by
        simpa [A₀, D₀, traceFree _ h, center_add, center_scalar h] using hs
      exact eq_neg_of_add_eq_zero_right hs'
    have he : bogomolovDisc r A D B =
        (2 * (r : ℚ) * (matFrobSq r A₀ + matFrobSq r B₀), 0) := by
      rw [disc h A D B]
      change cMul _ (cSub (matTr r (matMul r B₀ (matAdj r B₀)))
          (matTr r (matMul r A₀ D₀))) = _
      apply enc_inj
      simp only [enc_real, enc_mul, enc_sub, tr, mulM, adj, hd, mul_neg, Matrix.trace_neg]
      have hfa : (embedMat A₀ * embedMat A₀).trace = (matFrobSq r A₀ : K) := by
        calc
          _ = (embedMat A₀ * (embedMat A₀)ᴴ).trace :=
            congrArg (fun X => (embedMat A₀ * X).trace) ha.symm
          _ = _ := frob A₀
      simp only [hfa, frob, Rat.cast_mul, Rat.cast_add]
      ring
    rw [he]
    refine ⟨rfl, mul_nonneg hpos.le (add_nonneg (frob_nonneg _) (frob_nonneg _)), ?_⟩
    change 2 * (r : ℚ) * (matFrobSq r A₀ + matFrobSq r B₀) = 0 ↔ _
    rw [mul_eq_zero, or_iff_right hpos.ne', add_eq_zero_iff_of_nonneg (frob_nonneg _) (frob_nonneg _),
      frob_zero, frob_zero]
    refine ⟨fun ⟨a,b⟩ => ⟨a, ?_, b⟩, fun ⟨a,_,b⟩ => ⟨a,b⟩⟩
    apply lift_zero (A := D₀)
    have ha0 : embedMat A₀ = 0 := Matrix.ext fun i j => by simp [embedMat, a i j]
    rw [hd, ha0, neg_zero]
  · intro r hr A D B alpha delta beta
    have h : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have twist (X : Fin r → Fin r → ℚ × ℚ) (c : ℚ × ℚ) :
        matTraceFree r (matAdd r X (matScale r c (matId r))) = matTraceFree r X := by
      have ht : embedMat (matTraceFree r (matAdd r X (matScale r c (matId r)))) =
          embedMat (matTraceFree r X) := by simp [traceFree _ h, center_add, center_scalar h]
      exact funext fun i => funext fun j => enc_inj (congrFun (congrFun ht i) j)
    refine ⟨fun i j => congrFun (congrFun (twist A alpha) i) j, ?_⟩
    rw [disc h, disc h A D B, twist, twist, twist]
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | (funext i j; fin_cases i <;> fin_cases j <;> decide +kernel) | decide +kernel
