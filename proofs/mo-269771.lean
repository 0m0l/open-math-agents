import OMAStatements.S_mo_269771
import Mathlib


/-!
# A three-dimensional counterexample to self-duality of the proposed tensor cones

The example uses a matrix version of the three-dimensional Lorentz cone.
The construction is motivated by the operator Hilbert system of Ng and
Paulsen, arXiv:1505.00087. We give direct trace tests, prove self-duality
at every matrix level and test the proposed tensor product at level one.
Two vectors nonnegative on the generated cone have inner product -1.
-/

namespace TripleCone

open OMA.S_mo_269771 Matrix
open scoped NNReal ComplexOrder MatrixOrder ComplexConjugate
noncomputable section

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
universe u v w

-- The two factors and their tensor space may live in three different universes.
abbrev H := EuclideanSpace ℂ (ULift.{u} (Fin 3))
abbrev L := EuclideanSpace ℂ (ULift.{w} (Fin 3 × Fin 3))

lemma sumLift {ι : Type} [Fintype ι] (f : ULift.{u} ι → ℂ) :
    ∑ i, f i = ∑ i : ι, f (ULift.up i) :=
  (Equiv.ulift.symm.sum_comp f).symm

variable {n m k : ℕ}

lemma nreal {z : ℂ} : IsNonnegReal z ↔ 0 ≤ z := by
  rw [IsNonnegReal, Complex.nonneg_iff, and_comm, eq_comm (a := z.im)]

lemma sqrtPSD (A : M n) : (CFC.sqrt A).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)

lemma sqrtSq {A : M n} (ha : A.PosSemidef) : CFC.sqrt A * CFC.sqrt A = A :=
  CFC.sqrt_mul_sqrt_self A ha.nonneg

lemma trPos {A D : M n} (ha : A.PosSemidef) (hd : D.PosSemidef) : 0 ≤ (A * D).trace := by
  have h := (ha.conjTranspose_mul_mul_same (CFC.sqrt D)).trace_nonneg
  rwa [(sqrtPSD D).isHermitian.eq, trace_mul_cycle, sqrtSq hd, trace_mul_comm] at h

lemma posSand {A : M n} (ha : A.PosSemidef) {X : M n} (hx : X.IsHermitian) :
    (X * A * X).PosSemidef := by
  simpa only [hx.eq] using ha.mul_mul_conjTranspose_same X

def sqT (X B : M n) : ℂ := (X * B * X * B).trace

def Good (A B C : M n) : Prop :=
  A.PosSemidef ∧ B.IsHermitian ∧ C.IsHermitian ∧
  ∀ X : M n, X.PosSemidef → sqT X B + sqT X C ≤ sqT X A


lemma ofDual {A : M n} (h : ∀ D : M n, D.PosSemidef → 0 ≤ (A * D).trace) :
    A.PosSemidef := by
  have q : ∀ x : Fin n → ℂ, 0 ≤ star x ⬝ᵥ A *ᵥ x := by
    intro x
    have hu := h _ (posSemidef_vecMulVec_self_star x)
    rwa [mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at hu
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ q
  rw [← isSymmetric_toEuclideanLin_iff, LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  rw [inner_conj_symm, ← inner_conj_symm (toEuclideanLin A v) v]
  rw [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, WithLp.ofLp_toLp,
    dotProduct_comm]
  exact (Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp (q v.ofLp)).2.symm).symm

lemma sqrtPD {A : M n} (ha : A.PosDef) : (CFC.sqrt A).PosDef := by
  have hu : IsUnit (CFC.sqrt A * CFC.sqrt A) := by
    rw [sqrtSq ha.posSemidef]
    exact ha.isUnit
  exact (sqrtPSD A).posDef_iff_isUnit.mpr (IsUnit.mul_iff.mp hu).1

lemma invL {X : M n} (h : X.PosDef) : X⁻¹ * X = 1 :=
  nonsing_inv_mul X ((isUnit_iff_isUnit_det X).mp h.isUnit)

lemma invR {X : M n} (h : X.PosDef) : X * X⁻¹ = 1 :=
  mul_nonsing_inv X ((isUnit_iff_isUnit_det X).mp h.isUnit)


lemma sqNonneg {X B : M n} (hx : X.PosSemidef) (hb : B.IsHermitian) :
    0 ≤ sqT X B := by
  have h := trPos hx (posSand hx hb)
  simpa only [sqT, Matrix.mul_assoc] using h

lemma pdSand {A X : M n} (ha : A.PosDef) (hx : X.PosDef) : (X * A * X).PosDef :=
  (posSand ha.posSemidef hx.isHermitian).posDef_iff_isUnit.mpr
    ((hx.isUnit.mul ha.isUnit).mul hx.isUnit)

/-- The change of metric balancing two positive definite matrices. -/
lemma balance {A D : M n} (ha : A.PosDef) (hd : D.PosDef) :
    ∃ X : M n, X.PosDef ∧ X * A * X = D := by
  let S := CFC.sqrt A
  have hs : S.PosDef := sqrtPD ha
  have hs2 : S * S = A := sqrtSq ha.posSemidef
  let T := CFC.sqrt (S * D * S)
  have ht : T.PosDef := sqrtPD (pdSand hd hs)
  have ht2 : T * T = S * D * S := sqrtSq (pdSand hd hs).posSemidef
  refine ⟨S⁻¹ * T * S⁻¹, pdSand ht hs.inv, ?_⟩
  have hmid : S⁻¹ * A * S⁻¹ = 1 := by
    rw [← hs2, ← Matrix.mul_assoc, invL hs, one_mul, invR hs]
  calc
    _ = S⁻¹ * (T * (S⁻¹ * A * S⁻¹) * T) * S⁻¹ := by simp only [Matrix.mul_assoc]
    _ = D := by
      rw [hmid, mul_one, ht2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, invL hs, one_mul,
        Matrix.mul_assoc, invR hs, mul_one]

lemma sqCongr (X : M m) (B : M n) (R : Matrix (Fin m) (Fin n) ℂ) :
    sqT X (R * B * Rᴴ) = sqT (Rᴴ * X * R) B := by
  unfold sqT
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_comm _ Rᴴ]
  simp only [Matrix.mul_assoc]


lemma twist (X B C : M n) :
    (X * C * X * B).trace = (X * B * X * C).trace := by
  rw [Matrix.mul_assoc (X * C), trace_mul_comm, ← Matrix.mul_assoc]

lemma sqAdd (X B C : M n) :
    sqT X (B + C) = sqT X B + sqT X C + (X * B * X * C).trace +
      (X * B * X * C).trace := by
  simp only [sqT, mul_add, add_mul, trace_add, twist X B C]
  abel

lemma sqSub (X B C : M n) :
    (X * (B + C) * X * (B - C)).trace = sqT X B - sqT X C := by
  simp only [sqT, mul_add, add_mul, mul_sub, trace_add, trace_sub, twist X B C]
  abel

lemma crossPos {X B E : M n} (hx : X.PosDef) (hb : B.IsHermitian) (he : E.IsHermitian) :
    0 ≤ sqT X B + sqT X⁻¹ E + (B * E).trace + (B * E).trace := by
  let C := X⁻¹ * E * X⁻¹
  have hc : C.IsHermitian := by
    unfold C
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hx.inv.isHermitian.eq, he.eq,
        Matrix.mul_assoc]
  have h1 : sqT X C = sqT X⁻¹ E := by
    have hg := sqCongr X E X⁻¹
    rw [hx.inv.isHermitian.eq, invL hx, one_mul] at hg
    exact hg
  have h2 : (X * B * X * C).trace = (B * E).trace := by
    unfold C
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (X * B) X,
      invR hx, mul_one, trace_mul_cycle, ← Matrix.mul_assoc, invL hx, one_mul]
  have hu := sqNonneg hx.posSemidef (hb.add hc)
  rwa [sqAdd, h1, h2] at hu


def pairing (A B C D E F : M n) : ℂ :=
  (A * D).trace + (B * E).trace + (C * F).trace

lemma pairPD {A B C D E F : M n} (u : Good A B C) (v : Good D E F)
    (ha : A.PosDef) (hd : D.PosDef) : 0 ≤ pairing A B C D E F := by
  obtain ⟨X, hx, hg⟩ := balance ha hd
  have hgi : X⁻¹ * D * X⁻¹ = A := by
    rw [← hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, invL hx, one_mul,
        Matrix.mul_assoc, invR hx, mul_one]
  have h1 := u.2.2.2 X hx.posSemidef
  have h2 := v.2.2.2 X⁻¹ hx.inv.posSemidef
  rw [show sqT X A = (A * D).trace from by
    unfold sqT; rw [hg, trace_mul_comm]] at h1
  rw [show sqT X⁻¹ D = (A * D).trace from by
    unfold sqT; rw [hgi]] at h2
  have h3 := add_nonneg (crossPos hx u.2.1 v.2.1) (crossPos hx u.2.2.1 v.2.2.1)
  have h4 : 0 ≤ pairing A B C D E F + pairing A B C D E F := by
    unfold pairing
    apply h3.trans
    have h5 := add_le_add (add_le_add h1 h2) (le_refl ((B * E).trace + (B * E).trace +
      ((C * F).trace + (C * F).trace)))
    convert h5 using 1 <;> abel
  rw [Complex.nonneg_iff, Complex.add_re, Complex.add_im] at h4
  rw [Complex.nonneg_iff]
  constructor <;> linarith [h4.1, h4.2]

lemma enlarge {A B C U : M n} (h : Good A B C) (hu : U.PosSemidef) :
    Good (U + A) B C := by
  refine ⟨hu.add h.1, h.2.1, h.2.2.1, fun X hx => (h.2.2.2 X hx).trans ?_⟩
  rw [sqAdd, add_comm (sqT X U)]
  have hw := trPos (posSand hu hx.isHermitian) h.1
  exact le_add_of_nonneg_right (sqNonneg hx hu.isHermitian) |>.trans
    ((le_add_of_nonneg_right hw).trans (le_add_of_nonneg_right hw))


open Filter Topology

lemma pairGood {A B C D E F : M n} (u : Good A B C) (v : Good D E F) :
    0 ≤ pairing A B C D E F := by
  let f (t : ℝ) := pairing (t • (1 : M n) + A) B C (t • (1 : M n) + D) E F
  have hc : Continuous f := by
    unfold f pairing
    simp only [Matrix.trace, Matrix.diag_apply]
    fun_prop
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (pairing A B C D E F)) := by
    have hu := hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)
    simpa only [ContinuousWithinAt, show f 0 = pairing A B C D E F by simp [f]] using hu
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : (t • (1 : M n)).PosDef := PosDef.one.smul (show 0 < t from ht)
  exact pairPD (enlarge u hp.posSemidef) (enlarge v hp.posSemidef)
    (hp.add_posSemidef u.1) (hp.add_posSemidef v.1)

lemma sandHerm {B : M n} (hb : B.IsHermitian) (R : Matrix (Fin m) (Fin n) ℂ) :
    (R * B * Rᴴ).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hb.eq, Matrix.mul_assoc]

lemma Good.congr {A B C : M n} (h : Good A B C) (R : Matrix (Fin m) (Fin n) ℂ) :
    Good (R * A * Rᴴ) (R * B * Rᴴ) (R * C * Rᴴ) := by
  refine ⟨h.1.mul_mul_conjTranspose_same R, sandHerm h.2.1 R,
    sandHerm h.2.2.1 R, fun X hx => ?_⟩
  simp only [sqCongr]
  exact h.2.2.2 _ (hx.conjTranspose_mul_mul_same R)

lemma sqTranspose (X B : M n) : sqT X Bᵀ = sqT Xᵀ B := by
  unfold sqT
  rw [← trace_transpose (X * Bᵀ * X * Bᵀ)]
  simp only [transpose_mul, transpose_transpose, ← Matrix.mul_assoc]
  rw [trace_mul_comm _ Xᵀ]
  simp only [Matrix.mul_assoc]

lemma Good.transpose {A B C : M n} (h : Good A B C) : Good Aᵀ Bᵀ Cᵀ := by
  refine ⟨h.1.transpose, h.2.1.transpose, h.2.2.1.transpose, fun X hx => ?_⟩
  simp only [sqTranspose]
  exact h.2.2.2 _ hx.transpose


/-- Self-duality upgrades any uniform positive contraction to the sharp one. -/
lemma upgrade {ι : Type*} (P Q : ι → ℝ)
    (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i)
    (weak : ∀ i, P i ≤ 2 * Q i)
    (step : ∀ t : ℝ, 0 ≤ t → (∀ i, t ^ 2 * P i ≤ Q i) → ∀ i, t * P i ≤ Q i) :
    ∀ i, P i ≤ Q i := by
  intro i
  by_contra! h
  let S := {r : ℝ | ∀ j, r * P j ≤ Q j}
  have half : (1 / 2 : ℝ) ∈ S := by
    intro j
    linarith [weak j]
  have ne : S.Nonempty := ⟨_, half⟩
  have pi : 0 < P i := lt_of_le_of_lt (hq i) h
  have bd : BddAbove S :=
    ⟨Q i / P i, fun r hr => (le_div_iff₀ pi).mpr (hr i)⟩
  have mem : sSup S ∈ S := by
    intro j
    rcases (hp j).eq_or_lt with hz | hz
    · rw [← hz, mul_zero]; exact hq j
    · exact (le_div_iff₀ hz).mp (csSup_le ne (fun r hr => (le_div_iff₀ hz).mpr (hr j)))
  have hs : 0 < sSup S := lt_of_lt_of_le (by norm_num) (le_csSup bd half)
  have hl : sSup S < 1 := by
    apply (mul_lt_mul_iff_left₀ pi).mp
    rw [one_mul]
    exact (mem i).trans_lt h
  have hi : Real.sqrt (sSup S) ∈ S := by
    apply step _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hs.le]
    exact mem
  have hh := le_csSup bd hi
  nlinarith [Real.sq_sqrt hs.le, Real.sqrt_nonneg (sSup S)]

lemma sqNeg (X B : M n) : sqT X (-B) = sqT X B := by
  simp [sqT]

lemma sqScale (X B : M n) (t : ℝ) :
    sqT X (t • B) = (t : ℂ)^2 * sqT X B := by
  simp only [sqT, Matrix.mul_smul, Matrix.smul_mul, trace_smul, Complex.real_smul]
  ring

lemma Good.flip {A B C : M n} (h : Good A B C) : Good A (-B) (-C) := by
  refine ⟨h.1, h.2.1.neg, h.2.2.1.neg, fun X hx => ?_⟩
  rw [sqNeg, sqNeg]
  exact h.2.2.2 X hx


lemma sq0 (X : M n) : sqT X 0 = 0 := by simp [sqT]

lemma Good.tip {D : M n} (hd : D.PosSemidef) : Good D 0 0 := by
  refine ⟨hd, isHermitian_zero, isHermitian_zero, fun X hx => ?_⟩
  rw [sq0, add_zero]
  exact sqNonneg hx hd.isHermitian

lemma Good.ray {D : M n} (hd : D.PosSemidef) : Good D D 0 := by
  refine ⟨hd, hd.isHermitian, isHermitian_zero, fun X _ => ?_⟩
  rw [sq0, add_zero]

lemma Good.swap {A B C : M n} (h : Good A B C) : Good A C B := by
  refine ⟨h.1, h.2.2.1, h.2.1, fun X hx => ?_⟩
  rw [add_comm]
  exact h.2.2.2 X hx

def Polar (A B C : M n) : Prop :=
  ∀ D E F, Good D E F → 0 ≤ pairing A B C D E F

lemma Polar.head {A B C : M n} (h : Polar A B C) : A.PosSemidef := by
  apply ofDual
  intro D hd
  simpa [pairing] using h _ _ _ (Good.tip hd)

lemma Polar.bounds {A B C : M n} (h : Polar A B C) :
    (A + B).PosSemidef ∧ (A - B).PosSemidef := by
  constructor
  · apply ofDual
    intro D hd
    simpa [pairing, add_mul] using h _ _ _ (Good.ray hd)
  · apply ofDual
    intro D hd
    simpa [pairing, sub_mul, sub_nonneg] using h _ _ _ (Good.ray hd).flip

lemma Polar.herm {A B C : M n} (h : Polar A B C) : B.IsHermitian := by
  simpa using h.bounds.1.isHermitian.sub h.head.isHermitian

lemma Polar.swap {A B C : M n} (h : Polar A B C) : Polar A C B := by
  intro D E F hg
  simpa only [pairing, add_assoc, add_comm, add_left_comm] using h D F E hg.swap

lemma Polar.weak {A B C : M n} (h : Polar A B C) {X : M n} (hx : X.PosSemidef) :
    sqT X B ≤ sqT X A := by
  rw [← sub_nonneg, ← sqSub]
  exact trPos (posSand h.bounds.1 hx.isHermitian) h.bounds.2


lemma scaleBound {Y Z : ℂ} (hy : 0 ≤ Y) (hz : 0 ≤ Z) {t : ℝ}
    (h : t ^ 2 * Y.re ≤ Z.re) : (t : ℂ)^2 * Y ≤ Z := by
  rw [← Complex.ofReal_pow, Complex.le_def]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    ← (Complex.nonneg_iff.mp hy).2, ← (Complex.nonneg_iff.mp hz).2, zero_mul, mul_zero,
    sub_zero, add_zero, and_true]
  exact h

lemma Polar.step {A B C : M n} (h : Polar A B C) (t : ℝ)
    (ht : ∀ X : M n, X.PosSemidef →
      t ^ 2 * (sqT X B + sqT X C).re ≤ (sqT X A).re)
    (X : M n) (hx : X.PosSemidef) :
    t * (sqT X B + sqT X C).re ≤ (sqT X A).re := by
  have hs : Good A (t • B) (t • C) := by
    refine ⟨h.head, h.herm.smul (by simp [IsSelfAdjoint]),
      h.swap.herm.smul (by simp [IsSelfAdjoint]), fun Y hy => ?_⟩
    rw [sqScale, sqScale, ← mul_add]
    exact scaleBound (add_nonneg (sqNonneg hy h.herm) (sqNonneg hy h.swap.herm))
      (sqNonneg hy h.head.isHermitian) (ht Y hy)
  have he (D : M n) : (D * (X * D * X)).trace = sqT X D := by
    rw [trace_mul_comm]
    rfl
  have hj := h _ _ _ (hs.flip.congr X)
  simp only [hx.isHermitian.eq, pairing, mul_neg, neg_mul, Matrix.mul_smul, Matrix.smul_mul,
    trace_neg, trace_smul, he, Complex.real_smul] at hj
  have hk := (Complex.nonneg_iff.mp hj).1
  simp at hk
  rw [Complex.add_re, mul_add]
  linarith

lemma Polar.good {A B C : M n} (h : Polar A B C) : Good A B C := by
  refine ⟨h.head, h.herm, h.swap.herm, fun X hx => ?_⟩
  let I := {Y : M n // Y.PosSemidef}
  let P (Y : I) := (sqT Y.val B + sqT Y.val C).re
  let Q (Y : I) := (sqT Y.val A).re
  have hp (Y : I) := add_nonneg (sqNonneg Y.prop h.herm) (sqNonneg Y.prop h.swap.herm)
  have hq (Y : I) := sqNonneg Y.prop h.head.isHermitian
  have w (Y : I) : P Y ≤ 2 * Q Y := by
    simpa [P, Q, two_mul] using
      (Complex.le_def.mp (add_le_add (h.weak Y.prop) (h.swap.weak Y.prop))).1
  refine Complex.le_def.mpr ⟨?_, ?_⟩
  · exact upgrade P Q (fun Y => (Complex.nonneg_iff.mp (hp Y)).1)
      (fun Y => (Complex.nonneg_iff.mp (hq Y)).1) w
      (fun t _ g Y => h.step t (fun Z hz => g ⟨Z,hz⟩) Y.val Y.prop) ⟨X,hx⟩
  · exact (Complex.nonneg_iff.mp (hp ⟨X,hx⟩)).2.symm.trans
      (Complex.nonneg_iff.mp (hq ⟨X,hx⟩)).2


/-! ## The matrix cones on ℂ³ -/

abbrev HH (n : ℕ) := Matrix (Fin n) (Fin n) H

def coord (ξ : HH n) (i : Fin 3) : M n :=
  Matrix.of fun a b => (ξ a b) (ULift.up i)

def pack (A B C : M n) : HH n :=
  Matrix.of fun a b => WithLp.toLp 2 (fun i => ![A a b, B a b, C a b] i.down)

def cone (n : ℕ) : Set (HH n) :=
  {ξ | Good (coord ξ 0) (coord ξ 1) (coord ξ 2)}

lemma pack0 (A B C : M n) : coord (pack A B C) 0 = A := by ext; rfl
lemma pack1 (A B C : M n) : coord (pack A B C) 1 = B := by ext; rfl
lemma pack2 (A B C : M n) : coord (pack A B C) 2 = C := by ext; rfl

lemma Good.packed {A B C : M n} (g : Good A B C) : pack A B C ∈ cone n := by
  simpa only [cone, Set.mem_ofPred, pack0, pack1, pack2] using g

lemma trXY (A B : M n) :
    (Aᴴ * B).trace = ∑ i, ∑ j, B i j * conj (A i j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.star_def]
  rw [Finset.sum_comm]
  simp only [mul_comm]

lemma pair_eq (ξ η : HH n) :
    matInner ξ η = pairing (coord ξ 0)ᴴ (coord ξ 1)ᴴ (coord ξ 2)ᴴ
      (coord η 0) (coord η 1) (coord η 2) := by
  simp only [pairing, trXY, coord, Matrix.of_apply, matInner, PiLp.inner_apply,
    sumLift, Fin.sum_univ_three, RCLike.inner_apply, Finset.sum_add_distrib]

lemma Good.unstar {A B C : M n} (h : Good Aᴴ Bᴴ Cᴴ) : Good A B C := by
  have ha := h.1.conjTranspose.isHermitian
  have hb := h.2.1.conjTranspose
  have hc := h.2.2.1.conjTranspose
  simp only [conjTranspose_conjTranspose] at ha hb hc
  rwa [ha.eq, hb.eq, hc.eq] at h

lemma selfDual (n : ℕ) : IsSelfDual (cone n) := by
  ext ξ
  constructor
  · intro h η hy
    change Good (coord ξ 0) (coord ξ 1) (coord ξ 2) at h
    rw [nreal, pair_eq, h.1.isHermitian.eq, h.2.1.eq, h.2.2.1.eq]
    exact pairGood h (show Good (coord η 0) (coord η 1) (coord η 2) from hy)
  · intro h
    apply Good.unstar
    apply Polar.good
    intro D E F g
    have hu := h (pack D E F) g.packed
    rwa [nreal, pair_eq, pack0, pack1, pack2] at hu


/-! ## Positivity is preserved by completely positive maps -/

/-- A finite Kraus family, obtained by taking a square root of the Choi matrix. -/
lemma kraus {f : M n →ₗ[ℂ] M m} (hf : IsCompletelyPositive f) :
    ∃ R : Fin n × Fin m → Matrix (Fin m) (Fin n) ℂ,
      ∀ i j a b, f (Matrix.single i j 1) a b = ∑ r, R r a i * star (R r b j) := by
  let v : Fin n × Fin n → ℂ := fun p => if p.1 = p.2 then 1 else 0
  let X := vecMulVec v (star v)
  have he (i j : Fin n) : Matrix.of (fun a b => X (i,a) (j,b)) = Matrix.single i j 1 := by
    ext a b
    by_cases hi : i = a <;> by_cases hj : j = b <;>
      simp [X, v, Matrix.vecMulVec_apply, hi, hj]
  let Z : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ := Matrix.of fun p q =>
    f (Matrix.single p.1 q.1 1) p.2 q.2
  have hz : Z.PosSemidef := by
    have hu := hf n X (posSemidef_vecMulVec_self_star v)
    simp only [he] at hu
    exact hu
  let U := CFC.sqrt Z
  have hh : U.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Z)
  have hsq : U * Uᴴ = Z := by
    rw [hh.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self Z hz.nonneg
  refine ⟨fun r => Matrix.of (fun a i => U (i,a) r), fun i j a b => ?_⟩
  change Z (i,a) (j,b) = _
  rw [← hsq, Matrix.mul_apply]
  simp only [Matrix.of_apply, Matrix.conjTranspose_apply]

lemma sum_coord {ι : Type} (s : Finset ι) (ξ : ι → HH n) (i : Fin 3) :
    coord (∑ a ∈ s, ξ a) i = ∑ a ∈ s, coord (ξ a) i := by
  ext a b
  simp only [coord, Matrix.of_apply, Matrix.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]

lemma cone_add {ι : Type} [Fintype ι] (g : ι → HH n) (hg : ∀ i, g i ∈ cone n) :
    (∑ i, g i) ∈ cone n := by
  rw [show cone n = _ from selfDual n]
  intro η hy
  rw [nreal]
  simp only [matInner, Matrix.sum_apply, sum_inner]
  rw [show (∑ a, ∑ b, ∑ i, inner ℂ (g i a b) (η a b)) =
      ∑ i, ∑ a, ∑ b, inner ℂ (g i a b) (η a b) by
        rw [Finset.sum_comm (f := fun i a => ∑ b, inner ℂ (g i a b) (η a b))]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
  apply Finset.sum_nonneg
  intro i _
  have hx := hg i
  rw [show cone n = _ from selfDual n] at hx
  exact nreal.mp (hx η hy)


lemma revSum {I J R : Type} [Fintype I] [Fintype J] [Fintype R] (f : I → J → R → ℂ) :
    (∑ i, ∑ j, ∑ r, f i j r) = ∑ r, ∑ j, ∑ i, f i j r := by
  calc
    _ = ∑ i, ∑ r, ∑ j, f i j r := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r, ∑ i, ∑ j, f i j r := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma krausCoord {f : M n →ₗ[ℂ] M m}
    {R : Fin n × Fin m → Matrix (Fin m) (Fin n) ℂ}
    (hr : ∀ i j a b, f (Matrix.single i j 1) a b = ∑ r, R r a i * star (R r b j))
    (ξ : HH n) (k : Fin 3) :
    coord (ampl f ξ) k = ∑ r, R r * coord ξ k * (R r)ᴴ := by
  ext a b
  simp only [coord, Matrix.of_apply, ampl, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hr, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [revSum]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun i _ => ?_)))
  ring

lemma coord_ext {ξ η : HH n} (h0 : coord ξ 0 = coord η 0) (h1 : coord ξ 1 = coord η 1)
    (h2 : coord ξ 2 = coord η 2) : ξ = η := by
  ext a b ⟨k⟩
  fin_cases k
  · exact congrArg (fun D : M n => D a b) h0
  · exact congrArg (fun D : M n => D a b) h1
  · exact congrArg (fun D : M n => D a b) h2

lemma cp_closed {f : M n →ₗ[ℂ] M m} (hf : IsCompletelyPositive f) :
    Set.MapsTo (ampl f) (cone n) (cone m) := by
  intro ξ h
  change Good (coord ξ 0) (coord ξ 1) (coord ξ 2) at h
  obtain ⟨R, hr⟩ := kraus hf
  let g (r : Fin n × Fin m) : HH m :=
    pack (R r * coord ξ 0 * (R r)ᴴ) (R r * coord ξ 1 * (R r)ᴴ) (R r * coord ξ 2 * (R r)ᴴ)
  have he : ampl f ξ = ∑ r, g r := by
    apply coord_ext <;> simp only [sum_coord, g, pack0, pack1, pack2, krausCoord hr]
  rw [he]
  exact cone_add g (fun r => (h.congr (R r)).packed)

def space : HilbertSpaceOverRPlus H :=
  ⟨cone, selfDual, fun _ _ _ hf => cp_closed hf⟩


/-! ## The tensor space and two tests of the cone at level one -/

def tm : H.{u} →ₗ[ℂ] H.{v} →ₗ[ℂ] L.{w} := by
  refine LinearMap.mk₂ ℂ
    (fun (x : H.{u}) (y : H.{v}) => (WithLp.toLp 2 fun i : ULift.{w} (Fin 3 × Fin 3) =>
      x (ULift.up i.down.1) * y (ULift.up i.down.2) : L.{w}))
    ?_ ?_ ?_ ?_ <;> intros <;> ext <;> simp [add_mul, mul_add, mul_assoc, mul_left_comm]

lemma tm_val (x : H.{u}) (y : H.{v}) (p : Fin 3 × Fin 3) :
    (tm.{u,v,w} x y) (ULift.up p) = x (ULift.up p.1) * y (ULift.up p.2) := rfl

lemma tm_isTensor : IsHilbertTensorProduct tm.{u,v,w} := by
  constructor
  · intro x x' y y'
    simp only [PiLp.inner_apply, RCLike.inner_apply, sumLift, tm_val, Fintype.sum_prod_type, map_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · have hs : Submodule.span ℂ (Set.range fun p : H.{u} × H.{v} => tm.{u,v,w} p.1 p.2) = ⊤ := by
      let b := EuclideanSpace.basisFun (ULift.{w} (Fin 3 × Fin 3)) ℂ
      apply top_unique
      rw [← b.toBasis.span_eq]
      apply Submodule.span_mono
      rintro _ ⟨⟨⟨i,j⟩⟩, rfl⟩
      refine ⟨(EuclideanSpace.single (ULift.up i) 1, EuclideanSpace.single (ULift.up j) 1), ?_⟩
      change tm _ _ = b (ULift.up (i,j))
      rw [EuclideanSpace.basisFun_apply]
      ext ⟨⟨a,c⟩⟩
      simp only [tm_val, PiLp.single_apply, ULift.up.injEq, Prod.mk.injEq]
      split_ifs <;> simp_all
    rw [hs, Submodule.top_coe]
    exact dense_univ

def diagVec (s : ℂ) : L :=
  EuclideanSpace.single (ULift.up (0,0)) 1 + EuclideanSpace.single (ULift.up (1,1)) s +
    EuclideanSpace.single (ULift.up (2,2)) s

abbrev LL (k : ℕ) := Matrix (Fin k) (Fin k) L

def test (s : ℂ) : LL.{w} 1 := Matrix.of fun _ _ => diagVec s

lemma evalDiag (s : ℂ) (v : L) :
    inner ℂ (diagVec s) v = v (ULift.up (0,0)) + v (ULift.up (1,1)) * conj s + v (ULift.up (2,2)) * conj s := by
  simp [diagVec, PiLp.inner_apply, RCLike.inner_apply,
    PiLp.single_apply, apply_ite (conj : ℂ → ℂ), mul_ite]

lemma obstruction : matInner (test.{w} 1) (test (-1)) = -1 := by
  simp only [matInner, test, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, evalDiag]
  norm_num [diagVec, PiLp.single_apply, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide]


def reshape (u : Fin (m * n) → ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i a => u (finProdFinEquiv (i,a))

def contract (u : Fin (m * n) → ℂ) (A : M m) (D : M n) : ℂ :=
  ∑ p, ∑ q, u p * star (u q) *
    (A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
      D (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2)

lemma flatSum (f : Fin (m * n) → ℂ) :
    ∑ p, f p = ∑ i, ∑ a, f (finProdFinEquiv (i,a)) := by
  rw [← finProdFinEquiv.sum_comp f, Fintype.sum_prod_type]

/-- Contracting a vector against a Kronecker product is a matrix pairing. -/
lemma contract_eq (u : Fin (m * n) → ℂ) (A : M m) (D : M n) :
    contract u A D = (Aᵀ * (reshape u * D * (reshape u)ᴴ)).trace := by
  unfold contract
  simp only [flatSum, Equiv.symm_apply_apply]
  rw [trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, reshape, Matrix.of_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [revSum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  ring


lemma testRank (s : ℂ) (hs : s = 1 ∨ s = -1)
    {ξ : HH.{u} m} {η : HH.{v} n} (hx : ξ ∈ cone m) (hy : η ∈ cone n)
    (u : Fin (m * n) → ℂ) :
    0 ≤ ∑ p, ∑ q, u p * star (u q) * inner ℂ (diagVec s) (tmulMat tm.{u,v,w} ξ η p q) := by
  change Good (coord ξ 0) (coord ξ 1) (coord ξ 2) at hx
  change Good (coord η 0) (coord η 1) (coord η 2) at hy
  have he : (∑ p, ∑ q, u p * star (u q) * inner ℂ (diagVec s) (tmulMat tm.{u,v,w} ξ η p q)) =
      contract u (coord ξ 0) (coord η 0) + contract u (coord ξ 1) (coord η 1) * conj s +
        contract u (coord ξ 2) (coord η 2) * conj s := by
    simp only [evalDiag, tmulMat, Matrix.of_apply, tm_val, contract, coord, mul_add,
      ← mul_assoc, Finset.sum_add_distrib, Finset.sum_mul]
  rw [he, contract_eq, contract_eq, contract_eq]
  have hg := hy.congr (reshape u)
  rcases hs with rfl | rfl
  · simp only [map_one, mul_one]
    exact pairGood hx.transpose hg
  · simpa only [pairing, neg_mul, mul_neg, trace_neg, map_neg, map_one, mul_one] using
      pairGood hx.transpose.flip hg

lemma testGen (s : ℂ) (hs : s = 1 ∨ s = -1)
    {ξ : HH.{u} m} {η : HH.{v} n} (hx : ξ ∈ cone m) (hy : η ∈ cone n)
    {f : M (m * n) →ₗ[ℂ] M 1} (hf : IsCompletelyPositive f) :
    0 ≤ matInner (test s) (ampl f (tmulMat tm.{u,v,w} ξ η)) := by
  obtain ⟨R, hr⟩ := kraus hf
  simp only [matInner, test, ampl, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton,
    inner_sum, inner_smul_right, hr, Finset.sum_mul]
  rw [revSum]
  apply Finset.sum_nonneg
  intro r _
  rw [Finset.sum_comm]
  exact testRank.{u,v,w} s hs hx hy (fun i => R r default i)


lemma testEval (s : ℂ) (z : LL.{w} 1) :
    matInner (test s) z = inner ℂ (diagVec s) (z 0 0) := by
  simp [matInner, test]

lemma testDual (s : ℂ) (hs : s = 1 ∨ s = -1) :
    ∀ z ∈ tensorCone space.{u} space.{v} tm.{u,v,w} 1, IsNonnegReal (matInner (test s) z) := by
  let K : Submodule ℝ≥0 (LL.{w} 1) :=
    { carrier := {z | 0 ≤ matInner (test s) z}
      zero_mem' := by simp [testEval]
      add_mem' := by
        intro x y hx hy
        change 0 ≤ matInner (test s) x at hx
        change 0 ≤ matInner (test s) y at hy
        change 0 ≤ matInner (test s) (x + y)
        simp only [testEval, Matrix.add_apply, inner_add_right] at *
        exact add_nonneg hx hy
      smul_mem' := by
        intro r x hx
        change 0 ≤ matInner (test s) x at hx
        change 0 ≤ matInner (test s) (r • x)
        rw [testEval] at hx
        rw [testEval, Matrix.smul_apply, NNReal.smul_def, ← Complex.coe_smul, inner_smul_right]
        exact mul_nonneg (Complex.nonneg_iff.mpr ⟨r.prop, by simp⟩) hx }
  have hc : IsClosed (K : Set (LL.{w} 1)) := by
    change IsClosed {z : LL.{w} 1 | 0 ≤ matInner (test s) z}
    simp only [testEval]
    exact isClosed_le continuous_const (continuous_const.inner
      ((continuous_apply 0).comp (continuous_apply 0)))
  have ht : tensorCone space.{u} space.{v} tm.{u,v,w} 1 ⊆ (K : Set (LL.{w} 1)) := by
    apply closure_minimal _ hc
    apply Submodule.span_le.mpr
    rintro z ⟨m, l, ξ, η, f, hx, hy, hf, rfl⟩
    exact testGen.{u,v,w} s hs hx hy hf
  exact fun z hz => nreal.mpr (ht hz)

theorem fails : ¬ IsSelfDual (tensorCone space.{u} space.{v} tm.{u,v,w} 1) := by
  intro h
  have hh : test (-1) ∈ tensorCone space.{u} space.{v} tm.{u,v,w} 1 := by
    rw [show tensorCone space.{u} space.{v} tm.{u,v,w} 1 = _ from h]
    exact testDual.{u,v,w} (-1) (Or.inr rfl)
  have he := testDual.{u,v,w} 1 (Or.inl rfl) _ hh
  rw [obstruction, IsNonnegReal] at he
  norm_num at he

end
end TripleCone

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269771.main) := by
  intro h
  exact TripleCone.fails (h TripleCone.H TripleCone.H TripleCone.L
    TripleCone.space TripleCone.space TripleCone.tm TripleCone.tm_isTensor 1)
