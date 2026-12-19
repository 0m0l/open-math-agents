import OMAStatements.S_mo_307402
import Mathlib
open OMA.S_mo_307402
open scoped BigOperators
open Matrix

namespace OMARichardson

variable {n : Nat}

noncomputable def pairing (X Y : Mat n) : ℝ := Matrix.trace (Xᵀ * Y)

lemma pairing_sum (X Y : Mat n) : pairing X Y = ∑ i, ∑ j, X i j * Y i j := by
  unfold pairing Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

lemma pairing_add (X Y Z : Mat n) : pairing X (Y + Z) = pairing X Y + pairing X Z := by
  simp [pairing, mul_add, Matrix.trace_add]

lemma pairing_sub (X Y Z : Mat n) : pairing X (Y - Z) = pairing X Y - pairing X Z := by
  simp [pairing, mul_sub, Matrix.trace_sub]

lemma pairing_smul (r : ℝ) (X Y : Mat n) : pairing X (r • Y) = r * pairing X Y := by
  simp [pairing, Matrix.trace_smul, smul_eq_mul]

lemma pairing_swap (X Y : Mat n) : pairing X Y = pairing Y X := by
  simp only [pairing_sum, mul_comm]

lemma pairing_nonneg (X : Mat n) : 0 ≤ pairing X X := by
  rw [pairing_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

lemma pairing_eq_zero {X : Mat n} (h : pairing X X = 0) : X = 0 := by
  ext i j
  rw [pairing_sum] at h
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => Finset.sum_nonneg fun l _ => mul_self_nonneg (X k l))).mp h i (Finset.mem_univ _)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun l _ => mul_self_nonneg (X i l))).mp hi j (Finset.mem_univ _)
  change X i j = 0
  exact (mul_eq_zero.mp hj).elim id id

lemma frob_eq (X : Mat n) : frob n X = Real.sqrt (pairing X X) := by
  simp only [frob, pairing_sum, pow_two]

lemma transpose_eq {X : Mat n} (h : symm n X) : Xᵀ = X := by
  ext i j
  exact h j i

lemma pairing_adjoint (A B X Y : Mat n) (ha : symm n A) (hb : symm n B) :
    pairing X (A * Y * B) = pairing (A * X * B) Y := by
  simp only [pairing, Matrix.transpose_mul, transpose_eq ha, transpose_eq hb, mul_assoc]
  simpa only [mul_assoc] using Matrix.trace_mul_comm (Xᵀ * A * Y) B

lemma qform_sub (A B : Mat n) (v : Fin n → ℝ) :
    qform n (A - B) v = qform n A v - qform n B v := by
  simp only [qform, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma qform_scalar (r : ℝ) (v : Fin n → ℝ) :
    qform n (r • (1 : Mat n)) v = r * sqnorm n v := by
  classical
  simp [qform, sqnorm, Matrix.smul_apply, Matrix.one_apply, mul_ite, ite_mul,
    Finset.mul_sum, pow_two]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma psd_of_qform (A : Mat n) (ha : symm n A) (hq : ∀ v, 0 ≤ qform n A v) :
    A.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using transpose_eq ha
  · intro v
    simpa [qform, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using hq v

lemma shifted (A : Mat n) {a α : ℝ} (ha : 0 ≤ a) (h : bounds n A a α) :
    A.PosSemidef ∧ (A - a • 1).PosSemidef ∧ (α • 1 - A).PosSemidef := by
  have hs (r : ℝ) (i j : Fin n) : (r • (1 : Mat n)) i j = (r • (1 : Mat n)) j i := by
    simp [Matrix.one_apply, eq_comm]
  refine ⟨psd_of_qform A h.1 ?_, psd_of_qform _ ?_ ?_, psd_of_qform _ ?_ ?_⟩
  · intro v
    exact (mul_nonneg ha (Finset.sum_nonneg fun i _ => sq_nonneg (v i))).trans (h.2 v).1
  · intro i j
    simp only [Matrix.sub_apply, h.1 i j, hs a i j]
  · intro v
    rw [qform_sub, qform_scalar]
    exact sub_nonneg.mpr (h.2 v).1
  · intro i j
    simp only [Matrix.sub_apply, h.1 i j, hs α i j]
  · intro v
    rw [qform_sub, qform_scalar]
    exact sub_nonneg.mpr (h.2 v).2

open scoped MatrixOrder in
lemma pairing_psd (A B X : Mat n) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ pairing X (A * X * B) := by
  let C := CFC.sqrt B
  have hc : C.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have he : Cᴴ * C = B := by
    rw [show Cᴴ = C from hc.isHermitian]
    exact CFC.sqrt_mul_sqrt_self B (ha := nonneg_iff_posSemidef.mpr hb)
  rw [← he]
  have hp := (ha.conjTranspose_mul_mul_same X).mul_mul_conjTranspose_same C
  have ht := hp.trace_nonneg
  rw [Matrix.conjTranspose_eq_transpose_of_trivial X] at ht
  unfold pairing
  calc
    0 ≤ Matrix.trace (C * (Xᵀ * A * X) * Cᴴ) := ht
    _ = Matrix.trace (Xᵀ * (A * X * (Cᴴ * C))) := by
      rw [mul_assoc C, Matrix.trace_mul_comm C]
      simp only [mul_assoc]

lemma pairing_bounds (A B X : Mat n) {a α b β : ℝ}
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hb : 0 ≤ b)
    (hA : bounds n A a α) (hB : bounds n B b β) :
    (a*b) * pairing X X ≤ pairing X (A*X*B) ∧
      pairing X (A*X*B) ≤ (α*β) * pairing X X := by
  obtain ⟨hAp, hAl, hAu⟩ := shifted A ha hA
  obtain ⟨hBp, hBl, hBu⟩ := shifted B hb hB
  have h₁ := pairing_psd _ _ X hAl hBp
  have h₂ := pairing_psd _ _ X hAu hBp
  have h₃ := pairing_psd _ _ X Matrix.PosSemidef.one hBl
  have h₄ := pairing_psd _ _ X Matrix.PosSemidef.one hBu
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    pairing_sub, pairing_smul] at h₁ h₂ h₃ h₄
  constructor
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (sub_nonneg.mp h₃) ha).trans (sub_nonneg.mp h₁)
  · rw [mul_assoc α β]
    exact (sub_nonneg.mp h₂).trans (mul_le_mul_of_nonneg_left (sub_nonneg.mp h₄) hα)

noncomputable def lin (A B : Mat n) (c : ℝ) : Mat n →ₗ[ℝ] Mat n where
  toFun X := op n A B c X
  map_add' X Y := by
    ext i j
    simp only [op, mul_add, add_mul, Matrix.add_apply]
    ring
  map_smul' r X := by
    ext i j
    simp only [op, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring

lemma lin_eq (A B : Mat n) (c : ℝ) (X : Mat n) :
    lin A B c X = A*X*B + B*X*A + c • X := rfl

lemma lin_adjoint (A B : Mat n) (c : ℝ) (ha : symm n A) (hb : symm n B) (X Y : Mat n) :
    pairing X (lin A B c Y) = pairing (lin A B c X) Y := by
  rw [lin_eq, pairing_add, pairing_add, pairing_smul, pairing_adjoint A B X Y ha hb,
    pairing_adjoint B A X Y hb ha, pairing_swap (lin A B c X), lin_eq,
    pairing_add, pairing_add, pairing_smul, pairing_swap Y (A*X*B),
    pairing_swap Y (B*X*A), pairing_swap Y X]

lemma lin_bounds (A B : Mat n) (c a α b β : ℝ)
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hb : 0 ≤ b) (hβ : 0 ≤ β)
    (hA : bounds n A a α) (hB : bounds n B b β) (X : Mat n) :
    (2*a*b+c) * pairing X X ≤ pairing X (lin A B c X) ∧
      pairing X (lin A B c X) ≤ (2*α*β+c) * pairing X X := by
  obtain ⟨h₁, h₂⟩ := pairing_bounds A B X ha hα hb hA hB
  obtain ⟨h₃, h₄⟩ := pairing_bounds B A X hb hβ ha hB hA
  rw [lin_eq, pairing_add, pairing_add, pairing_smul]
  constructor <;> linarith only [h₁, h₂, h₃, h₄]

lemma pairing_add_left (X Y Z : Mat n) :
    pairing (X + Y) Z = pairing X Z + pairing Y Z := by
  rw [pairing_swap (X + Y), pairing_add, pairing_swap Z X, pairing_swap Z Y]

lemma pairing_sub_left (X Y Z : Mat n) :
    pairing (X - Y) Z = pairing X Z - pairing Y Z := by
  rw [pairing_swap (X - Y), pairing_sub, pairing_swap Z X, pairing_swap Z Y]

lemma pairing_smul_left (r : ℝ) (X Y : Mat n) :
    pairing (r • X) Y = r * pairing X Y := by
  rw [pairing_swap (r • X), pairing_smul, pairing_swap Y X]

lemma cross_bound (T : Mat n →ₗ[ℝ] Mat n) (r : ℝ)
    (hs : ∀ X Y, pairing X (T Y) = pairing (T X) Y)
    (hb : ∀ X, -(r * pairing X X) ≤ pairing X (T X) ∧
      pairing X (T X) ≤ r * pairing X X) (U V : Mat n) :
    4 * pairing V (T U) ≤ 2 * r * (pairing U U + pairing V V) := by
  have hp := (hb (U + V)).2
  have hm := (hb (U - V)).1
  have hs' : pairing U (T V) = pairing V (T U) :=
    (hs U V).trans (pairing_swap (T U) V)
  simp only [map_add, pairing_add_left, pairing_add, hs', pairing_swap U V] at hp
  simp only [map_sub, pairing_sub_left, pairing_sub, hs', pairing_swap U V] at hm
  nlinarith only [hp, hm]

lemma frob_contract (T : Mat n →ₗ[ℝ] Mat n) (r : ℝ) (hr : 0 ≤ r)
    (hs : ∀ X Y, pairing X (T Y) = pairing (T X) Y)
    (hb : ∀ X, -(r * pairing X X) ≤ pairing X (T X) ∧
      pairing X (T X) ≤ r * pairing X X) (X : Mat n) :
    frob n (T X) ≤ r * frob n X := by
  have hsq : pairing (T X) (T X) ≤ r ^ 2 * pairing X X := by
    rcases hr.eq_or_lt with he | hp
    · have h := cross_bound T r hs hb X (T X)
      rw [← he] at h ⊢
      linarith
    · have h := cross_bound T r hs hb (r • X) (T X)
      simp only [map_smul, pairing_smul, pairing_smul_left] at h
      apply (mul_le_mul_iff_left₀ hp).mp
      nlinarith only [h]
  rw [frob_eq, frob_eq]
  calc
    Real.sqrt (pairing (T X) (T X)) ≤ Real.sqrt (r ^ 2 * pairing X X) :=
      Real.sqrt_le_sqrt hsq
    _ = r * Real.sqrt (pairing X X) := by
      rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

noncomputable def step (L : Mat n →ₗ[ℝ] Mat n) (η : ℝ) : Mat n →ₗ[ℝ] Mat n :=
  LinearMap.id - η • L

lemma step_eq (L : Mat n →ₗ[ℝ] Mat n) (η : ℝ) (X : Mat n) :
    step L η X = X - η • L X := rfl

lemma step_contract (L : Mat n →ₗ[ℝ] Mat n) (μ M : ℝ) (hμ : 0 < μ) (hM : μ ≤ M)
    (hs : ∀ X Y, pairing X (L Y) = pairing (L X) Y)
    (hb : ∀ X, μ * pairing X X ≤ pairing X (L X) ∧
      pairing X (L X) ≤ M * pairing X X) (X : Mat n) :
    frob n (step L (2 / (μ + M)) X) ≤ ((M - μ) / (M + μ)) * frob n X := by
  have hd : 0 < M + μ := by linarith
  rw [add_comm μ M]
  apply frob_contract _ _ (div_nonneg (sub_nonneg.mpr hM) hd.le) _ _ X
  · intro U V
    simp only [step_eq, pairing_sub, pairing_sub_left, pairing_smul, pairing_smul_left, hs U V]
  · intro U
    have hu := hb U
    simp only [step_eq, pairing_sub, pairing_smul]
    have he (v w : ℝ) : (M + μ) * (v - 2 / (M + μ) * w) = (M + μ) * v - 2 * w := by
      field_simp
    have hr (v : ℝ) : (M + μ) * ((M - μ) / (M + μ) * v) = (M - μ) * v := by
      field_simp
    constructor <;> apply (mul_le_mul_iff_right₀ hd).mp <;>
      simp only [he, mul_neg, hr] <;> nlinarith only [hu.1, hu.2]

lemma lin_transpose (A B : Mat n) (c : ℝ) (ha : symm n A) (hb : symm n B) (X : Mat n) :
    (lin A B c X)ᵀ = lin A B c Xᵀ := by
  simp only [lin_eq, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul,
    transpose_eq ha, transpose_eq hb, mul_assoc]
  rw [add_comm (B * (Xᵀ * A)) (A * (Xᵀ * B))]

end OMARichardson

open OMARichardson

theorem OMA.solution : type_of% @OMA.S_mo_307402.main := by
  intro n A B D X0 a α b β c ha haα hb hbβ hA hB hD hX0 hμ
  let μ : ℝ := 2*a*b+c
  let M : ℝ := 2*α*β+c
  let η : ℝ := 2 / (μ + M)
  let r : ℝ := (M - μ) / (M + μ)
  let L := lin A B c
  have hα : 0 ≤ α := ha.le.trans haα
  have hβ : 0 ≤ β := hb.le.trans hbβ
  have hM : μ ≤ M := by
    have h := mul_le_mul haα hbβ hb.le hα
    dsimp [μ, M]
    linarith
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hM) (by linarith)
  have hbounds (Y : Mat n) : μ * pairing Y Y ≤ pairing Y (L Y) ∧
      pairing Y (L Y) ≤ M * pairing Y Y :=
    lin_bounds A B c a α b β ha.le hα hb.le hβ hA hB Y
  have hinj : Function.Injective L := by
    intro U V huv
    have hz : L (U - V) = 0 := by rw [map_sub, huv, sub_self]
    have hl := (hbounds (U - V)).1
    rw [hz] at hl
    simp [pairing] at hl
    have hzero : pairing (U - V) (U - V) = 0 := by
      have hn := pairing_nonneg (U - V)
      change 0 < μ at hμ
      exact le_antisymm (nonpos_of_mul_nonpos_right hl hμ) hn
    exact sub_eq_zero.mp (pairing_eq_zero hzero)
  obtain ⟨X, hX⟩ := LinearMap.injective_iff_surjective.mp hinj D
  have hXt : Xᵀ = X := by
    apply hinj
    rw [← lin_transpose A B c hA.1 hB.1 X]
    change (L X)ᵀ = L X
    rw [hX, transpose_eq hD]
  have hXs : symm n X := fun i j =>
    (congrArg (fun Y : Mat n => Y i j) hXt).symm
  refine ⟨X, hXs, hX, fun Y _ hY => hinj (hY.trans hX.symm), ?_⟩
  change ∀ t : Nat, symm n (iterate n A B D X0 c η t) ∧
    frob n (iterate n A B D X0 c η t - X) ≤ r^t * frob n (X0-X)
  have hstep (Y : Mat n) : frob n (step L η Y) ≤ r * frob n Y :=
    step_contract L μ M hμ hM (lin_adjoint A B c hA.1 hB.1) hbounds Y
  intro t
  induction t with
  | zero => simpa [iterate]
  | succ t ih =>
    let Y := iterate n A B D X0 c η t
    have hY : symm n Y := ih.1
    have hLt : (L Y)ᵀ = L Y := by
      change (lin A B c Y)ᵀ = lin A B c Y
      rw [lin_transpose A B c hA.1 hB.1, transpose_eq hY]
    have hLs : symm n (L Y) := fun i j =>
      (congrArg (fun Z : Mat n => Z i j) hLt).symm
    have he : iterate n A B D X0 c η (t+1) - X = step L η (Y-X) := by
      rw [step_eq, map_sub, hX]
      ext i j
      change Y i j + η * (D i j - (L Y) i j) - X i j =
        Y i j - X i j - η * ((L Y) i j - D i j)
      ring
    constructor
    · intro i j
      change Y i j + η * (D i j - (L Y) i j) =
        Y j i + η * (D j i - (L Y) j i)
      rw [hY i j, hD i j, hLs i j]
    · rw [he]
      calc
        frob n (step L η (Y-X)) ≤ r * frob n (Y-X) := hstep _
        _ ≤ r * (r^t * frob n (X0-X)) := mul_le_mul_of_nonneg_left ih.2 hr
        _ = r^(t+1) * frob n (X0-X) := by rw [pow_succ]; ring
