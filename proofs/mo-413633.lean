import OMAStatements.S_mo_413633

open Matrix Set Filter
open scoped MatrixOrder Topology

namespace OMA.S_mo_413633

private abbrev Vec (n : ℕ) := Fin n → ℝ
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private noncomputable def B {n : ℕ} (v : Vec n) : Mat n :=
  diagonal (fun i => Real.sqrt (v i))

private noncomputable def S {n : ℕ} (A : Mat n) (v : Vec n) : Mat n :=
  CFC.sqrt (B v * A * B v)

private noncomputable def Y {n : ℕ} (A : Mat n) (v : Vec n) : Mat n := S A v * (B v)⁻¹

private lemma symm_herm {n : ℕ} {M : Mat n} (h : M.IsHermitian) : Mᵀ = M := by
  simpa [conjTranspose_eq_transpose_of_trivial] using h.eq

private lemma symm_B {n : ℕ} (v : Vec n) : (B v)ᵀ = B v := by
  simp [B]

private lemma symm_B_inv {n : ℕ} (v : Vec n) : ((B v)⁻¹)ᵀ = (B v)⁻¹ := by
  simp [B, inv_diagonal]

private lemma B_pos {n : ℕ} {v : Vec n} (hv : ∀ i, 0 < v i) : (B v).PosDef := by
  apply PosDef.diagonal
  intro i
  simpa using Real.sqrt_pos.2 (hv i)

private lemma B_sq {n : ℕ} {v : Vec n} (hv : ∀ i, 0 < v i) :
    B v * B v = diagonal v := by
  simp only [B, diagonal_mul_diagonal]
  congr
  funext i
  exact Real.mul_self_sqrt (hv i).le

private lemma herm_S {n : ℕ} (A : Mat n) (v : Vec n) : (S A v).IsHermitian :=
  (CFC.sqrt_nonneg _).posSemidef.1

private lemma conj_B_pos {n : ℕ} {A : Mat n} (hA : A.PosDef)
    {v : Vec n} (hv : ∀ i, 0 < v i) : (B v * A * B v).PosDef := by
  simpa [conjTranspose_eq_transpose_of_trivial, symm_B] using
    hA.conjTranspose_mul_mul_same (B := B v) (mulVec_injective_iff_isUnit.2 (B_pos hv).isUnit)

private lemma root_sq {n : ℕ} {M : Mat n} (hM : M.PosDef) :
    CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg

private lemma root_pos {n : ℕ} {M : Mat n} (hM : M.PosDef) : (CFC.sqrt M).PosDef := by
  apply (CFC.sqrt_nonneg M).posSemidef.posDef_iff_isUnit.2
  have h : IsUnit (CFC.sqrt M * CFC.sqrt M) := by
    rw [root_sq hM]
    exact hM.isUnit
  exact isUnit_of_mul_isUnit_left h

private lemma S_pos {n : ℕ} {A : Mat n} (hA : A.PosDef)
    {v : Vec n} (hv : ∀ i, 0 < v i) : (S A v).PosDef := root_pos (conj_B_pos hA hv)

private lemma Y_B {n : ℕ} (A : Mat n) {v : Vec n} (hv : ∀ i, 0 < v i) :
    Y A v * B v = S A v :=
  nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (B_pos hv).isUnit)

private lemma Y_gram {n : ℕ} {A : Mat n} (hA : A.PosDef)
    {v : Vec n} (hv : ∀ i, 0 < v i) : (Y A v)ᵀ * Y A v = A := by
  have hsq : S A v * S A v = B v * A * B v := root_sq (conj_B_pos hA hv)
  have hu := (isUnit_iff_isUnit_det _).1 (B_pos hv).isUnit
  simp only [Y, transpose_mul, symm_B_inv, symm_herm (herm_S _ _)]
  calc
    ((B v)⁻¹ * S A v) * (S A v * (B v)⁻¹) =
        (B v)⁻¹ * ((S A v * S A v) * (B v)⁻¹) := by noncomm_ring
    _ = A := by
      rw [hsq, mul_nonsing_inv_cancel_right _ _ hu, nonsing_inv_mul_cancel_left _ _ hu]

private lemma diag_Y {n : ℕ} {A : Mat n} {v : Vec n} (hv : ∀ i, 0 < v i) (i : Fin n) :
    Y A v i i * Real.sqrt (v i) = phi A v i := by
  have he := congrArg (fun M : Mat n => M i i) (Y_B A hv)
  simpa [B, mul_diagonal, phi, S] using he

private lemma entry_sq_le {n : ℕ} (M : Mat n) (i j : Fin n) :
    M i j ^ 2 ≤ (Mᵀ * M) j j := by
  rw [mul_apply]
  simp only [transpose_apply, ← sq]
  exact Finset.single_le_sum (fun k _ => sq_nonneg (M k j)) (Finset.mem_univ i)

private lemma diag_inv_product {n : ℕ} {M : Mat n} (hM : M.PosDef) (i : Fin n) :
    1 ≤ M i i * M⁻¹ i i := by
  let R := CFC.sqrt M
  have hR : R.PosDef := root_pos hM
  have hRi : R⁻¹.PosDef := hR.inv
  have hs : R * R = M := root_sq hM
  have hsi : R⁻¹ * R⁻¹ = M⁻¹ := by
    simpa [Matrix.mul_inv_rev] using congrArg Inv.inv hs
  have hprod : R * R⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hR.isUnit)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => R i j) (fun j => R⁻¹ j i)
  have hRij (j : Fin n) : R j i = R i j :=
    congrArg (fun T : Mat n => T i j) (symm_herm hR.1)
  have hRij' (j : Fin n) : R⁻¹ i j = R⁻¹ j i :=
    congrArg (fun T : Mat n => T j i) (symm_herm hRi.1)
  have hr : (∑ j, R i j ^ 2) = M i i := by
    rw [← hs, mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [hRij j, sq]
  have hri : (∑ j, R⁻¹ j i ^ 2) = M⁻¹ i i := by
    rw [← hsi, mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [hRij' j, sq]
  rw [← mul_apply, hprod, one_apply_eq, one_pow, hr, hri] at h
  exact h

private lemma Y_bounds {n : ℕ} {A : Mat n} (hA : A.PosDef) {v : Vec n}
    (hv : ∀ i, 0 < v i) (i : Fin n) :
    1 / Real.sqrt (A⁻¹ i i) ≤ Y A v i i ∧ Y A v i i ≤ Real.sqrt (A i i) := by
  have hv' : 0 < Real.sqrt (v i) := Real.sqrt_pos.2 (hv i)
  have hs : (S A v).PosDef := S_pos hA hv
  have hy : 0 < Y A v i i := pos_of_mul_pos_left
    (by rw [diag_Y hv]; exact hs.diag_pos) hv'.le
  constructor
  · have hss : S A v * S A v = B v * A * B v := root_sq (conj_B_pos hA hv)
    have hsq := entry_sq_le (S A v)⁻¹ i i
    rw [symm_herm hs.inv.1, ← Matrix.mul_inv_rev, hss, Matrix.mul_inv_rev, Matrix.mul_inv_rev] at hsq
    let b : Vec n := fun j => Real.sqrt (v j)
    let u : (Vec n)ˣ :=
      ⟨b, fun j => (b j)⁻¹,
        funext fun j => mul_inv_cancel₀ (Real.sqrt_pos.2 (hv j)).ne',
        funext fun j => inv_mul_cancel₀ (Real.sqrt_pos.2 (hv j)).ne'⟩
    have hu : Ring.inverse b = fun j => (b j)⁻¹ := Ring.inverse_unit u
    simp only [B, inv_diagonal, diagonal_mul, mul_diagonal, show
      (fun j => Real.sqrt (v j)) = b from rfl, hu] at hsq
    have hroot : 0 < Real.sqrt (A⁻¹ i i) := Real.sqrt_pos.2 hA.inv.diag_pos
    have hscaled : (S A v)⁻¹ i i * Real.sqrt (v i) ≤ Real.sqrt (A⁻¹ i i) := by
      apply Real.le_sqrt_of_sq_le
      have hm := mul_le_mul_of_nonneg_right hsq (sq_nonneg (Real.sqrt (v i)))
      rw [mul_pow]
      refine hm.trans_eq ?_
      change (Real.sqrt (v i))⁻¹ * (A⁻¹ i i * (Real.sqrt (v i))⁻¹) *
        (Real.sqrt (v i)) ^ 2 = A⁻¹ i i
      field_simp [hv'.ne']
    apply (div_le_iff₀ hroot).2
    calc
      1 ≤ S A v i i * (S A v)⁻¹ i i := diag_inv_product hs i
      _ = Y A v i i * ((S A v)⁻¹ i i * Real.sqrt (v i)) := by
        rw [show S A v i i = _ from (diag_Y hv i).symm]
        ring
      _ ≤ Y A v i i * Real.sqrt (A⁻¹ i i) := mul_le_mul_of_nonneg_left hscaled hy.le
  · apply Real.le_sqrt_of_sq_le
    simpa [Y_gram hA hv] using entry_sq_le (Y A v) i i

private lemma trace_mul_B {n : ℕ} (M : Mat n) (v : Vec n) :
    (M * B v).trace = ∑ i, M i i * Real.sqrt (v i) := by simp [trace, B, mul_diagonal]

private lemma trace_le_root {n : ℕ} {M W : Mat n} (hW : W.PosDef) (hM : Mᵀ * M = W) :
    M.trace ≤ (CFC.sqrt W).trace := by
  let R := CFC.sqrt W
  have hR : R.PosDef := root_pos hW
  have hRu := (isUnit_iff_isUnit_det _).1 hR.isUnit
  have hR2 : R * R = W := root_sq hW
  let Q := M * R⁻¹
  have hQR : Q * R = M := nonsing_inv_mul_cancel_right _ _ hRu
  have hQ : Qᵀ * Q = 1 := by
    simp only [Q, transpose_mul, symm_herm hR.inv.1]
    calc
      (R⁻¹ * Mᵀ) * (M * R⁻¹) = R⁻¹ * ((Mᵀ * M) * R⁻¹) := by noncomm_ring
      _ = 1 := by rw [hM, ← hR2, mul_nonsing_inv_cancel_right _ _ hRu, nonsing_inv_mul _ hRu]
  have hn : 0 ≤ ((Q - 1) * R * (Q - 1)ᵀ).trace := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (hR.posSemidef.mul_mul_conjTranspose_same (Q - 1)).trace_nonneg
  have hrot : (Q * R * Qᵀ).trace = R.trace := by
    rw [trace_mul_cycle, hQ, one_mul]
  have ht : (R * Qᵀ).trace = M.trace := by
    rw [← trace_transpose, transpose_mul, transpose_transpose, symm_herm hR.1, hQR]
  have hMq : (M * Qᵀ).trace = R.trace := by rw [← hQR, hrot]
  simp only [transpose_sub, transpose_one, sub_mul, mul_sub, one_mul, mul_one,
    trace_sub, ht, hQR, hMq] at hn
  change M.trace ≤ R.trace
  linarith

private lemma trace_lower {n : ℕ} {A : Mat n} (hA : A.PosDef) {v w : Vec n}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) :
    (Y A v * B w).trace ≤ (S A w).trace := by
  apply trace_le_root (conj_B_pos hA hw)
  rw [transpose_mul, symm_B]
  calc
    (B w * (Y A v)ᵀ) * (Y A v * B w) = B w * ((Y A v)ᵀ * Y A v) * B w := by noncomm_ring
    _ = _ := by rw [Y_gram hA hv]


private noncomputable def T {n : ℕ} (A : Mat n) (v : Vec n) : Mat n := (B v)⁻¹ * Y A v

private lemma T_pos {n : ℕ} {A : Mat n} (hA : A.PosDef) {v : Vec n}
    (hv : ∀ i, 0 < v i) : (T A v).PosDef := by
  have hB := (B_pos hv).inv
  simpa only [conjTranspose_eq_transpose_of_trivial, symm_B_inv, T, Y, mul_assoc] using
    (S_pos hA hv).conjTranspose_mul_mul_same (B := (B v)⁻¹)
      (mulVec_injective_iff_isUnit.2 hB.isUnit)

private lemma B_T {n : ℕ} (A : Mat n) {v : Vec n} (hv : ∀ i, 0 < v i) :
    B v * T A v = Y A v := mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (B_pos hv).isUnit)

private lemma T_gram {n : ℕ} {A : Mat n} (hA : A.PosDef) {v : Vec n}
    (hv : ∀ i, 0 < v i) : T A v * diagonal v * T A v = A := by
  calc
    T A v * diagonal v * T A v = (B v * T A v)ᵀ * (B v * T A v) := by
      rw [transpose_mul, symm_herm (T_pos hA hv).1, symm_B, ← B_sq hv]
      noncomm_ring
    _ = A := by rw [B_T A hv, Y_gram hA hv]

private lemma T_diag {n : ℕ} {A : Mat n} {v : Vec n}
    (hv : ∀ i, 0 < v i) (i : Fin n) :
    T A v i i * v i = phi A v i := by
  have hv' := Real.sqrt_pos.mpr (hv i)
  have h := congrArg (fun M : Mat n => M i i) (B_T A hv)
  have h' : T A v i i * Real.sqrt (v i) = Y A v i i := by
    simpa [B, diagonal_mul, mul_comm] using h
  calc
    T A v i i * v i = (T A v i i * Real.sqrt (v i)) * Real.sqrt (v i) := by
      rw [mul_assoc, Real.mul_self_sqrt (hv i).le]
    _ = _ := by rw [h', diag_Y hv]

private lemma weighted_trace_nonneg {n : ℕ} {M : Mat n} (hM : M.PosDef) (X : Mat n) :
    0 ≤ (X * M * Xᵀ).trace := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (hM.posSemidef.mul_mul_conjTranspose_same X).trace_nonneg

private lemma weighted_trace_eq_zero {n : ℕ} {M : Mat n} (hM : M.PosDef) {X : Mat n}
    (h : (X * M * Xᵀ).trace = 0) : X = 0 := by
  let R := CFC.sqrt M
  have hR : R.PosDef := root_pos hM
  have hR2 : R * R = M := root_sq hM
  have he : X * M * Xᵀ = (X * R) * (X * R)ᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, symm_herm hR.1, ← hR2]
    noncomm_ring
  rw [he, trace_mul_conjTranspose_self_eq_zero_iff] at h
  calc
    X = X * R * R⁻¹ := (mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 hR.isUnit)).symm
    _ = 0 := by rw [h, zero_mul]

private noncomputable def score {n : ℕ} (A : Mat n) (v : Vec n) : ℝ :=
  2 * (S A v).trace - ∑ i, v i

private lemma trace_dual {n : ℕ} {A R : Mat n} (hA : A.PosDef) (hR : R.PosDef)
    {w : Vec n} (hw : ∀ i, 0 < w i) :
    ((Y A w - B w * R) * R⁻¹ * (Y A w - B w * R)ᵀ).trace =
      (A * R⁻¹).trace + ∑ i, R i i * w i - 2 * (S A w).trace := by
  let X := Y A w
  let D := B w
  have hD : Dᵀ = D := symm_B w
  have hXR : (X * R⁻¹ * Xᵀ).trace = (A * R⁻¹).trace := by
    rw [trace_mul_cycle, Y_gram hA hw]
  have hRi := (isUnit_iff_isUnit_det _).1 hR.isUnit
  have h1 : X * R⁻¹ * (R * D) = X * D := by
    rw [← mul_assoc, nonsing_inv_mul_cancel_right _ _ hRi]
  have h2 : D * R * R⁻¹ = D := mul_nonsing_inv_cancel_right _ _ hRi
  have h3 : (D * Xᵀ).trace = (X * D).trace := by
    rw [← trace_transpose, transpose_mul, transpose_transpose, hD]
  have h4 : (D * (R * D)).trace = ∑ i, R i i * w i := by
    rw [trace_mul_comm, mul_assoc, show D * D = diagonal w from B_sq hw]
    simp [trace, mul_diagonal]
  change ((X - D * R) * R⁻¹ * (X - D * R)ᵀ).trace = _
  simp only [transpose_sub, transpose_mul, symm_herm hR.1, hD, sub_mul, mul_sub,
    trace_sub, h1, h2, h3, h4, hXR, show X * D = _ from Y_B A hw]
  ring

private lemma fixed_max {n : ℕ} {A : Mat n} (hA : A.PosDef)
    {v : Vec n} (hv : ∀ i, 0 < v i) (hf : phi A v = v) :
    ∀ w : Vec n, (∀ i, 0 < w i) → score A w ≤ score A v ∧ (score A w = score A v → w = v) := by
  intro w hw
  let R := T A v
  have hR : R.PosDef := T_pos hA hv
  have hd (i : Fin n) : R i i = 1 := by
    have h := T_diag (A := A) hv i
    rw [hf] at h
    change R i i * v i = v i at h
    exact mul_right_cancel₀ (hv i).ne' (by simpa using h)
  have eqV : (A * R⁻¹).trace = score A v := by
    have h := trace_dual hA hR hv
    rw [← show B v * R = Y A v from B_T A hv] at h
    have hh : 0 = (A * R⁻¹).trace + ∑ i, v i - 2 * (S A v).trace := by
      simpa [hd] using h
    unfold score
    linarith only [hh]
  have h := trace_dual hA hR hw
  simp only [hd, one_mul, eqV] at h
  have hh := weighted_trace_nonneg hR.inv (Y A w - B w * R)
  rw [h] at hh
  constructor
  · change 2 * (S A w).trace - ∑ i, w i ≤ score A v
    linarith only [hh]
  · intro hEq
    have hzero : ((Y A w - B w * R) * R⁻¹ * (Y A w - B w * R)ᵀ).trace = 0 := by
      rw [h, ← hEq, score]
      ring
    have hY := sub_eq_zero.mp (weighted_trace_eq_zero hR.inv hzero)
    have hAw : R * diagonal w * R = A := by
      calc
        R * diagonal w * R = (B w * R)ᵀ * (B w * R) := by
          rw [transpose_mul, symm_herm hR.1, symm_B, ← B_sq hw]
          noncomm_ring
        _ = A := by rw [← hY, Y_gram hA hw]
    have hD := hAw.trans (T_gram hA hv).symm
    change R * diagonal w * R = R * diagonal v * R at hD
    have hu := (isUnit_iff_isUnit_det _).1 hR.isUnit
    have hcancel (D : Mat n) : R⁻¹ * (R * D * R) * R⁻¹ = D := by
      rw [mul_assoc R D R, nonsing_inv_mul_cancel_left _ _ hu, mul_nonsing_inv_cancel_right _ _ hu]
    have hfin : R⁻¹ * (R * diagonal w * R) * R⁻¹ =
        R⁻¹ * (R * diagonal v * R) * R⁻¹ :=
      congrArg (fun P : Mat n => R⁻¹ * P * R⁻¹) hD
    rw [hcancel, hcancel] at hfin
    funext i
    simpa only [diagonal_apply_eq] using congrArg (fun P : Mat n => P i i) hfin


private lemma scalar_gap {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    let y := Real.sqrt (x * c)
    0 ≤ (x - c) ^ 2 - (y - c) ^ 2 ∧
      ((x - c) ^ 2 - (y - c) ^ 2 = 0 → x = c) := by
  let y := Real.sqrt (x * c)
  let Δ := (x - c) ^ 2 - (y - c) ^ 2
  have hy : 0 < y := Real.sqrt_pos.2 (mul_pos hx hc)
  have hy2 : y ^ 2 = x * c := Real.sq_sqrt (mul_pos hx hc).le
  have h : Δ * (y + c) ^ 2 = (x - c) ^ 2 * (y * (y + 2 * c)) := by
    unfold Δ
    calc
      ((x - c) ^ 2 - (y - c) ^ 2) * (y + c) ^ 2 =
          (x - c) ^ 2 * (y + c) ^ 2 - (y ^ 2 - c ^ 2) ^ 2 := by ring
      _ = _ := by rw [hy2]; ring
  have hp : 0 < y + c := add_pos hy hc
  have hp' : 0 < y * (y + 2 * c) := by positivity
  change 0 ≤ Δ ∧ (Δ = 0 → x = c)
  constructor
  · exact (mul_nonneg_iff_of_pos_right (sq_pos_of_pos hp)).mp
      (h.symm ▸ mul_nonneg (sq_nonneg _) hp'.le)
  · intro he
    rw [he, zero_mul] at h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h.symm).resolve_right hp'.ne'))

private noncomputable def gapTerm (v c : ℝ) : ℝ :=
  (Real.sqrt v - c) ^ 2 - (Real.sqrt (Real.sqrt v * c) - c) ^ 2

private noncomputable def gap {n : ℕ} (v : Vec n) (Z : Mat n) : ℝ :=
  ∑ i, gapTerm (v i) (Z i i)

private lemma gap_nonneg {n : ℕ} {A : Mat n} (hA : A.PosDef)
    {v : Vec n} (hv : ∀ i, 0 < v i) : 0 ≤ gap v (Y A v) := by
  apply Finset.sum_nonneg
  intro i _
  exact (scalar_gap (Real.sqrt_pos.2 (hv i))
    ((div_pos zero_lt_one (Real.sqrt_pos.2 hA.inv.diag_pos)).trans_le (Y_bounds hA hv i).1)).1

private lemma gap_eq_fixed {n : ℕ} {A : Mat n} (hA : A.PosDef)
    {v : Vec n} (hv : ∀ i, 0 < v i) (hgap : gap v (Y A v) = 0) : phi A v = v := by
  have hterm (i : Fin n) := scalar_gap (Real.sqrt_pos.2 (hv i))
    ((div_pos zero_lt_one (Real.sqrt_pos.2 hA.inv.diag_pos)).trans_le (Y_bounds hA hv i).1)
  have hzeros := (Finset.sum_eq_zero_iff_of_nonneg (f := fun i => gapTerm (v i) (Y A v i i))
      (fun i _ => (hterm i).1)).mp hgap
  funext i
  have he := (hterm i).2 (hzeros i (Finset.mem_univ _))
  rw [← diag_Y hv, ← he, Real.mul_self_sqrt (hv i).le]

private noncomputable def modelScore {n : ℕ} (Z : Mat n) (v : Vec n) : ℝ :=
  2 * (Z * B v).trace - ∑ i, v i

private lemma modelScore_eq_sum {n : ℕ} (Z : Mat n) (v : Vec n) :
    modelScore Z v = ∑ i, (2 * Z i i * Real.sqrt (v i) - v i) := by
  rw [modelScore, trace_mul_B, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

private lemma phi_pos {n : ℕ} {A : Mat n} (hA : A.PosDef)
    {v : Vec n} (hv : ∀ i, 0 < v i) (i : Fin n) : 0 < phi A v i :=
  (S_pos hA hv).diag_pos

private lemma score_gap {n : ℕ} {A : Mat n} (hA : A.PosDef)
    {v : Vec n} (hv : ∀ i, 0 < v i) :
    gap v (Y A v) ≤ score A (phi A v) - score A v := by
  have hb : modelScore (Y A v) v = score A v := by rw [modelScore, Y_B A hv, score]
  have hn : modelScore (Y A v) (phi A v) ≤ score A (phi A v) := by
    unfold modelScore score
    linarith only [trace_lower hA hv (phi_pos hA hv)]
  refine le_trans ?_ (sub_le_sub_right hn _)
  rw [← hb, modelScore_eq_sum, modelScore_eq_sum, ← Finset.sum_sub_distrib, gap]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [gapTerm, mul_comm (Real.sqrt (v i)), diag_Y hv]
  nlinarith only [Real.sq_sqrt (hv i).le, Real.sq_sqrt (phi_pos hA hv i).le]

private lemma keep_box {n : ℕ} {A : Mat n} (hA : A.PosDef) (lo hi : Vec n)
    (hl : ∀ i, 0 < lo i) (hl' : ∀ i, Real.sqrt (lo i) ≤ 1 / Real.sqrt (A⁻¹ i i))
    (hu' : ∀ i, A i i ≤ hi i) {v : Vec n} (hv : v ∈ Icc lo hi) :
    phi A v ∈ Icc lo hi := by
  have hv' i := (hl i).trans_le (hv.1 i)
  constructor <;> intro i
  · have lc := (hl' i).trans (Y_bounds hA hv' i).1
    have ls := Real.sqrt_le_sqrt (hv.1 i)
    rw [← diag_Y hv']
    calc
      lo i = Real.sqrt (lo i) * Real.sqrt (lo i) := (Real.mul_self_sqrt (hl i).le).symm
      _ ≤ Y A v i i * Real.sqrt (v i) := mul_le_mul lc ls (Real.sqrt_nonneg _)
        ((div_pos zero_lt_one (Real.sqrt_pos.2 hA.inv.diag_pos)).le.trans (Y_bounds hA hv' i).1)
  · have uc := (Y_bounds hA hv' i).2.trans (Real.sqrt_le_sqrt (hu' i))
    have us := Real.sqrt_le_sqrt (hv.2 i)
    rw [← diag_Y hv']
    calc
      _ ≤ Real.sqrt (hi i) * Real.sqrt (hi i) := mul_le_mul uc us (Real.sqrt_nonneg _) (by positivity)
      _ = _ := Real.mul_self_sqrt ((hA.diag_pos (i := i)).le.trans (hu' i))

private lemma B_continuous {n : ℕ} : Continuous (@B n) :=
  (continuous_pi fun i => Real.continuous_sqrt.comp (continuous_apply i)).matrix_diagonal

private lemma gap_continuous {n : ℕ} :
    Continuous (fun z : Vec n × Mat n => gap z.1 z.2) := by
  unfold gap gapTerm
  apply continuous_finsetSum
  intro i _
  have hv : Continuous (fun z : Vec n × Mat n => z.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hZ : Continuous (fun z : Vec n × Mat n => z.2 i i) :=
    continuous_snd.matrix_elem i i
  fun_prop

private lemma posSemidef_closed {n : ℕ} : IsClosed {M : Mat n | M.PosSemidef} := by
  rw [show {M : Mat n | M.PosSemidef} =
    {M : Mat n | Mᴴ = M} ∩ ⋂ x : Vec n, {M : Mat n | 0 ≤ star x ⬝ᵥ (M *ᵥ x)} by
      ext M
      simp [posSemidef_iff_dotProduct_mulVec, IsHermitian]]
  exact (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter <|
    isClosed_iInter fun x => isClosed_le continuous_const
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))

private lemma limit_of_lifted {n : ℕ} {A : Mat n} (hA : A.PosDef)
    {v : ℕ → Vec n} (hv : ∀ k i, 0 < v k i)
    {z : Vec n × Mat n} (hz : ∀ i, 0 < z.1 i)
    (ht : Tendsto (fun k => (v k, Y A (v k))) atTop (𝓝 z)) :
    Y A z.1 = z.2 := by
  have hgb : Continuous (fun z : Vec n × Mat n => z.2ᵀ * z.2) :=
    continuous_snd.matrix_transpose.matrix_mul continuous_snd
  have hb : Continuous (fun z : Vec n × Mat n => z.2 * B z.1) :=
    continuous_snd.matrix_mul (B_continuous.comp continuous_fst)
  have hg : z.2ᵀ * z.2 = A :=
    isClosed_singleton.mem_of_tendsto (hgb.continuousAt.tendsto.comp ht)
      (Eventually.of_forall fun k => Y_gram hA (hv k))
  have hps : (z.2 * B z.1).PosSemidef :=
    posSemidef_closed.mem_of_tendsto (hb.continuousAt.tendsto.comp ht)
      (Eventually.of_forall fun k => by
        change (Y A (v k) * B (v k)).PosSemidef
        rw [Y_B A (hv k)]
        exact (S_pos hA (hv k)).posSemidef)
  have hsq : (z.2 * B z.1) * (z.2 * B z.1) = B z.1 * A * B z.1 := by
    calc
      _ = (z.2 * B z.1)ᵀ * (z.2 * B z.1) := by rw [symm_herm hps.1]
      _ = B z.1 * (z.2ᵀ * z.2) * B z.1 := by
        rw [transpose_mul, symm_B]
        noncomm_ring
      _ = _ := by rw [hg]
  have hS : S A z.1 = z.2 * B z.1 := CFC.sqrt_unique hsq hps.nonneg
  rw [Y, hS, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (B_pos hz).isUnit)]


private lemma unique_fixed {n : ℕ} {A : Mat n} (hA : A.PosDef) {v w : Vec n}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (hf : phi A v = v) (hg : phi A w = w) :
    w = v := by
  obtain ⟨hle, heq⟩ := fixed_max hA hv hf w hw
  exact heq (hle.antisymm (fixed_max hA hw hg v hv).1)

set_option maxHeartbeats 1000000 in
private lemma orbit_converges {n : ℕ} {A : Mat n} (hA : A.PosDef)
    (w : Vec n) (hw : ∀ i, 0 < w i) :
    ∃ v : Vec n, (∀ i, 0 < v i) ∧ phi A v = v ∧
      Tendsto (fun k : ℕ => (phi A)^[k] w) atTop (𝓝 v) := by
  let l (i : Fin n) := 1 / Real.sqrt (A⁻¹ i i)
  have hl (i : Fin n) : 0 < l i := div_pos zero_lt_one (Real.sqrt_pos.2 hA.inv.diag_pos)
  let lo : Vec n := fun i => min (w i) (l i ^ 2)
  let hi : Vec n := fun i => max (w i) (A i i)
  have hlo (i : Fin n) : 0 < lo i := lt_min (hw i) (sq_pos_of_pos (hl i))
  have hlo' (i : Fin n) : Real.sqrt (lo i) ≤ l i :=
    (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (hl i).le)
  have hhi (i : Fin n) : A i i ≤ hi i := le_max_right _ _
  let u (k : ℕ) := (phi A)^[k] w
  have hu (k : ℕ) : u (k + 1) = phi A (u k) := Function.iterate_succ_apply' _ _ _
  have hbox (k : ℕ) : u k ∈ Icc lo hi := by
    induction k with
    | zero => exact ⟨fun _ => min_le_left _ _, fun _ => le_max_left _ _⟩
    | succ k ih =>
      rw [hu k]
      exact keep_box hA lo hi hlo hlo' hhi ih
  have hpos (k : ℕ) (i : Fin n) : 0 < u k i := (hlo i).trans_le ((hbox k).1 i)
  let f (k : ℕ) := score A (u k)
  have hgap (k : ℕ) : gap (u k) (Y A (u k)) ≤ f (k + 1) - f k := by
    simpa [f, hu] using score_gap hA (hpos k)
  have hmono : Monotone f := monotone_nat_of_le_succ fun k =>
    sub_nonneg.mp ((gap_nonneg hA (hpos k)).trans (hgap k))
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨2 * ∑ i, hi i, ?_⟩
    rintro _ ⟨k, rfl⟩
    have h₁ : (∑ i, phi A (u k) i) ≤ ∑ i, hi i := by
      rw [← hu k]
      exact Finset.sum_le_sum fun i _ => (hbox (k + 1)).2 i
    have h₂ : 0 ≤ ∑ i, u k i := Finset.sum_nonneg fun i _ => (hpos k i).le
    change 2 * (∑ i, phi A (u k) i) - ∑ i, u k i ≤ _
    linarith only [h₁, h₂]
  have ht := tendsto_atTop_ciSup hmono hbdd
  have hdiff : Tendsto (fun k => f (k + 1) - f k) atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_apply] using (ht.comp (tendsto_add_atTop_nat 1)).sub ht
  have hg0 : Tendsto (fun k => gap (u k) (Y A (u k))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
      (fun k => gap_nonneg hA (hpos k)) hgap
  let U : Vec n := fun i => Real.sqrt (A i i)
  let K : Set (Vec n × Mat n) :=
    Icc lo hi ×ˢ (Set.pi Set.univ fun _ : Fin n => Icc (-U) U)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  let z (k : ℕ) : Vec n × Mat n := (u k, Y A (u k))
  let : FirstCountableTopology (Mat n) := inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℝ))
  have hz (k : ℕ) : z k ∈ K := by
    refine ⟨hbox k, ?_⟩
    intro i _
    have hbound (j : Fin n) : |Y A (u k) i j| ≤ U j := by
      change |Y A (u k) i j| ≤ Real.sqrt (A j j)
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt ((entry_sq_le (Y A (u k)) i j).trans_eq
        (congrArg (fun M : Mat n => M j j) (Y_gram hA (hpos k))))
    exact ⟨fun j => (abs_le.mp (hbound j)).1, fun j => (abs_le.mp (hbound j)).2⟩
  have hsub (p : Vec n × Mat n) (hp : p ∈ K) (r : ℕ → ℕ) (hr : StrictMono r)
      (hpr : Tendsto (z ∘ r) atTop (𝓝 p)) :
      (∀ i, 0 < p.1 i) ∧ phi A p.1 = p.1 ∧ p.2 = Y A p.1 := by
    have hpp (i : Fin n) : 0 < p.1 i := (hlo i).trans_le (hp.1.1 i)
    have hY : Y A p.1 = p.2 := limit_of_lifted hA (fun k => hpos (r k)) hpp hpr
    have htgap : Tendsto ((fun z : Vec n × Mat n => gap z.1 z.2) ∘ (z ∘ r))
        atTop (𝓝 (gap p.1 p.2)) := gap_continuous.continuousAt.tendsto.comp hpr
    have h0r : Tendsto ((fun z : Vec n × Mat n => gap z.1 z.2) ∘ (z ∘ r))
        atTop (𝓝 0) := hg0.comp hr.tendsto_atTop
    have hpzero : gap p.1 p.2 = 0 := tendsto_nhds_unique htgap h0r
    exact ⟨hpp, gap_eq_fixed hA hpp (hY.symm ▸ hpzero), hY.symm⟩
  obtain ⟨p, hp, r, hr, hpr⟩ := hK.tendsto_subseq hz
  obtain ⟨hpp, hpf, hpY⟩ := hsub p hp r hr hpr
  refine ⟨p.1, hpp, hpf, ?_⟩
  have hwhole : Tendsto z atTop (𝓝 p) := by
    apply hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hz)
    intro q hq hcl
    obtain ⟨r', hr', hqr⟩ := hcl.tendsto_subseq
    obtain ⟨hqp, hqf, hqY⟩ := hsub q hq r' hr' hqr
    have he := unique_fixed hA hpp hqp hpf hqf
    exact Prod.ext he (by rw [hqY, hpY, he])
  exact continuous_fst.continuousAt.tendsto.comp hwhole

end OMA.S_mo_413633

open OMA.S_mo_413633 in
theorem OMA.solution : type_of% @OMA.S_mo_413633.main := by
  intro n A hA
  obtain ⟨v, hv, hf, _⟩ := orbit_converges hA (fun _ => 1) (fun _ => zero_lt_one)
  refine ⟨v, hv, hf, ?_, ?_⟩
  · intro w hw hg
    exact unique_fixed hA hv hw hf hg
  · intro w hw
    obtain ⟨v', hv', hf', ht⟩ := orbit_converges hA w hw
    rwa [unique_fixed hA hv hv' hf hf'] at ht
