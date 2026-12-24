import OMAStatements.S_mo_111132
import Mathlib

open scoped Real
open Complex Filter Matrix Topology OMA.S_mo_111132

namespace Mo111132

/-! ### Section 1. Siegel upper half-space, uniform coercivity, and Schur complements -/

/-- For every real positive definite `g × g` matrix `Y`, there exists `ε > 0` such that
`ε * ∑ i, (x i)² ≤ x ⬝ᵥ Y.mulVec x` for all `x : Fin g → ℝ`. -/
private lemma posDef_coercive {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin g → ℝ, ε * (∑ i : Fin g, (x i) ^ 2) ≤ dotProduct x (Y.mulVec x) := by
  cases g with
  | zero => exact ⟨1, one_pos, fun _ => by simp⟩
  | succ m =>
    let S : Set (Fin (m + 1) → ℝ) := {x | (∑ i : Fin (m + 1), (x i) ^ 2) = 1}
    have hS_closed : IsClosed S :=
      isClosed_eq (by fun_prop) continuous_const
    have hS_bdd : Bornology.IsBounded S := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun x (hx : (∑ i, (x i) ^ 2) = 1) => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hle : (x i) ^ 2 ≤ 1 := by
        rw [← hx]
        exact Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
      rw [Real.norm_eq_abs]; exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hle)
    have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
    have hS_ne : S.Nonempty := ⟨Pi.single 0 1, by
      change (∑ i : Fin (m + 1), ((Pi.single 0 (1 : ℝ) : Fin (m + 1) → ℝ) i) ^ 2) = 1
      rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp⟩
    let q : (Fin (m + 1) → ℝ) → ℝ := fun x => dotProduct x (Y.mulVec x)
    have hq_cont : Continuous q := by
      change Continuous (fun x : Fin (m + 1) → ℝ => ∑ i, x i * ∑ j, Y i j * x j)
      fun_prop
    obtain ⟨x₀, hx₀S, hx₀min⟩ := hS_comp.exists_isMinOn hS_ne hq_cont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have : (∑ i : Fin (m + 1), (x₀ i) ^ 2) = 0 := by simp [h0]
      linarith [show (∑ i, (x₀ i) ^ 2) = 1 from hx₀S]
    have hε : 0 < q x₀ := by simpa [q] using hY.re_dotProduct_pos hx₀_ne
    refine ⟨q x₀, hε, fun x => ?_⟩
    set r : ℝ := Real.sqrt (∑ i : Fin (m + 1), (x i) ^ 2)
    have hsum_nn : 0 ≤ ∑ i : Fin (m + 1), (x i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hr2 : r ^ 2 = ∑ i : Fin (m + 1), (x i) ^ 2 := Real.sq_sqrt hsum_nn
    by_cases hr0 : r = 0
    · have hs0 : (∑ i : Fin (m + 1), (x i) ^ 2) = 0 := by rw [← hr2, hr0]; ring
      have hx0 : x = 0 := funext fun i => sq_eq_zero_iff.mp <| le_antisymm
        (hs0 ▸ Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)) (sq_nonneg _)
      simp [hx0]
    · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
      let y : Fin (m + 1) → ℝ := r⁻¹ • x
      have hyS : y ∈ S := by
        change (∑ i : Fin (m + 1), (r⁻¹ * x i) ^ 2) = 1
        have : (∑ i : Fin (m + 1), (r⁻¹ * x i) ^ 2) = (r⁻¹) ^ 2 * ∑ i, (x i) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this, ← hr2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')]
      have hmin : q x₀ ≤ q y := hx₀min hyS
      have hqy : q y = (r⁻¹) ^ 2 * q x := by
        dsimp only [q, y, dotProduct, mulVec]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hqy] at hmin
      have := mul_le_mul_of_nonneg_left hmin (sq_nonneg r)
      rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr_pos.ne'), one_mul, hr2,
        mul_comm] at this
      exact this

/-- Imaginary part of the Hermitian form `star v ⬝ᵥ Z.mulVec v` for symmetric complex `Z`. -/
private lemma im_hermitian_of_isSymm {g : ℕ} {Z : Matrix (Fin g) (Fin g) ℂ} (hZ : Z.IsSymm)
    (v : Fin g → ℂ) :
    (dotProduct (star v) (Z.mulVec v)).im =
      dotProduct (fun i => (v i).re) ((Z.map Complex.im).mulVec (fun i => (v i).re)) +
        dotProduct (fun i => (v i).im) ((Z.map Complex.im).mulVec (fun i => (v i).im)) := by
  have hsym : ∀ i j : Fin g, Z j i = Z i j := fun i j => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hZ i) j
  simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def, Matrix.map_apply,
    Complex.im_sum, Finset.mul_sum]
  have hsplit : (∑ i : Fin g, ∑ j : Fin g, ((starRingEnd ℂ) (v i) * (Z i j * v j)).im) =
      (∑ i : Fin g, ∑ j : Fin g, (Z i j).im * ((v i).re * (v j).re + (v i).im * (v j).im)) +
        ∑ i : Fin g, ∑ j : Fin g, (Z i j).re * ((v i).re * (v j).im - (v i).im * (v j).re) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hskew : (∑ i : Fin g, ∑ j : Fin g,
      (Z i j).re * ((v i).re * (v j).im - (v i).im * (v j).re)) = 0 := by
    have hswap : (∑ i : Fin g, ∑ j : Fin g,
        (Z i j).re * ((v i).re * (v j).im - (v i).im * (v j).re)) =
        -(∑ i : Fin g, ∑ j : Fin g,
          (Z i j).re * ((v i).re * (v j).im - (v i).im * (v j).re)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsym i j]; ring
    linarith
  rw [hsplit, hskew, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Every `Z ∈ SiegelUpperHalfSpace g` is invertible (`IsUnit Z` and `Z.det ≠ 0`). -/
private lemma isUnit_of_mem_siegel {g : ℕ} {Z : Matrix (Fin g) (Fin g) ℂ}
    (hZ : Z ∈ SiegelUpperHalfSpace g) : IsUnit Z := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have him := im_hermitian_of_isSymm hZ.1 v
  rw [hv0, dotProduct_zero, Complex.zero_im] at him
  have h1 : 0 ≤ dotProduct (fun i => (v i).re) ((Z.map Complex.im).mulVec (fun i => (v i).re)) := by
    simpa using hZ.2.posSemidef.re_dotProduct_nonneg (fun i => (v i).re)
  have h2 : 0 ≤ dotProduct (fun i => (v i).im) ((Z.map Complex.im).mulVec (fun i => (v i).im)) := by
    simpa using hZ.2.posSemidef.re_dotProduct_nonneg (fun i => (v i).im)
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv_ne
  rcases (show (v i₀).re ≠ 0 ∨ (v i₀).im ≠ 0 by
    by_contra h; rw [not_or, not_not,
        not_not] at h; exact hi₀ (Complex.ext h.1 h.2)) with hre | him'
  · have hp : 0 < dotProduct (fun i => (v i).re) ((Z.map Complex.im).mulVec (fun i => (v i).re)) :=
      by
      simpa using hZ.2.re_dotProduct_pos (show (fun i => (v i).re) ≠ 0 from fun h => hre (congr_fun
          h i₀))
    linarith
  · have hp : 0 < dotProduct (fun i => (v i).im) ((Z.map Complex.im).mulVec (fun i => (v i).im)) :=
      by
      simpa using hZ.2.re_dotProduct_pos (show (fun i => (v i).im) ≠ 0 from fun h => him'
          (congr_fun h i₀))
    linarith

private lemma det_ne_zero_of_mem_siegel {g : ℕ} {Z : Matrix (Fin g) (Fin g) ℂ}
    (hZ : Z ∈ SiegelUpperHalfSpace g) : Z.det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det Z).mp (isUnit_of_mem_siegel hZ))

/-- For `Z ∈ ℍ_g`, `-Z⁻¹ ∈ ℍ_g`. -/
private lemma neg_inv_mem_siegel {g : ℕ} {Z : Matrix (Fin g) (Fin g) ℂ}
    (hZ : Z ∈ SiegelUpperHalfSpace g) : -Z⁻¹ ∈ SiegelUpperHalfSpace g := by
  have hdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp (isUnit_of_mem_siegel hZ)
  have hsym : (-Z⁻¹).IsSymm := by
    change (-Z⁻¹).transpose = -Z⁻¹
    rw [Matrix.transpose_neg, Matrix.transpose_nonsing_inv, hZ.1.eq]
  refine ⟨hsym, ?_⟩
  have hYsym : ((-Z⁻¹).map Complex.im).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, Matrix.map_apply]
    exact congrArg Complex.im (congr_fun (congr_fun hsym i) j)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hYsym, fun x hx => ?_⟩
  let xc : Fin g → ℂ := fun i => (x i : ℂ)
  let w : Fin g → ℂ := Z⁻¹.mulVec xc
  have hZw : Z.mulVec w = xc := by
    dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Z hdet, Matrix.one_mulVec]
  have hw_ne : w ≠ 0 := by
    intro h0; apply hx; ext i
    have := congr_fun hZw i
    rw [h0, Matrix.mulVec_zero, Pi.zero_apply] at this
    exact Complex.ofReal_injective this.symm
  have hform : dotProduct x (((-Z⁻¹).map Complex.im).mulVec x) =
      (dotProduct (star w) (Z.mulVec w)).im := by
    have h2 : (dotProduct xc ((-Z⁻¹).mulVec xc)).im =
        (dotProduct (star w) (Z.mulVec w)).im := by
      have hreal : ∀ i, (starRingEnd ℂ) (xc i) = xc i := fun i => Complex.conj_ofReal (x i)
      have hB : dotProduct xc (Z⁻¹.mulVec xc) =
          (starRingEnd ℂ) (dotProduct (star w) (Z.mulVec w)) := by
        calc dotProduct xc (Z⁻¹.mulVec xc)
            = dotProduct (star xc) w := congr_arg₂ _ (funext fun i => (hreal i).symm) rfl
          _ = dotProduct (star (Z.mulVec w)) w := by rw [hZw]
          _ = (starRingEnd ℂ) (dotProduct (star w) (Z.mulVec w)) := by
              simp [dotProduct, map_sum, map_mul, mul_comm]
      rw [Matrix.neg_mulVec, dotProduct_neg, hB, Complex.neg_im, Complex.conj_im, neg_neg]
    rw [← h2]
    simp [xc, dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]
  simp only [star_trivial]; rw [hform, im_hermitian_of_isSymm hZ.1 w]
  have h1 : 0 ≤ dotProduct (fun i => (w i).re) ((Z.map Complex.im).mulVec (fun i => (w i).re)) := by
    simpa using hZ.2.posSemidef.re_dotProduct_nonneg (fun i => (w i).re)
  have h2 : 0 ≤ dotProduct (fun i => (w i).im) ((Z.map Complex.im).mulVec (fun i => (w i).im)) := by
    simpa using hZ.2.posSemidef.re_dotProduct_nonneg (fun i => (w i).im)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
  rcases (show (w i₀).re ≠ 0 ∨ (w i₀).im ≠ 0 by
    by_contra h; rw [not_or, not_not,
        not_not] at h; exact hi₀ (Complex.ext h.1 h.2)) with hre | him'
  · have hp : 0 < dotProduct (fun i => (w i).re) ((Z.map Complex.im).mulVec (fun i => (w i).re)) :=
      by
      simpa using hZ.2.re_dotProduct_pos (fun h => hre (congr_fun h i₀))
    linarith
  · have hp : 0 < dotProduct (fun i => (w i).im) ((Z.map Complex.im).mulVec (fun i => (w i).im)) :=
      by
      simpa using hZ.2.re_dotProduct_pos (fun h => him' (congr_fun h i₀))
    linarith

/-- Schur complement `W - z₀⁻¹ u uᵀ` of `Z ∈ ℍ_{g+1}` along the `(0, 0)` entry. -/
private noncomputable def schurComp {g : ℕ} (Z : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  fun i j => Z i.succ j.succ - (Z 0 0)⁻¹ * Z i.succ 0 * Z 0 j.succ

private lemma entry00_im_pos {g : ℕ} {Z : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ}
    (hZ : Z ∈ SiegelUpperHalfSpace (g + 1)) : 0 < (Z 0 0).im := by
  have hp := hZ.2.re_dotProduct_pos (x := (Pi.single 0 (1 : ℝ) : Fin (g + 1) → ℝ))
    (fun h => one_ne_zero (α := ℝ) (by simpa using congr_fun h 0))
  simpa [dotProduct, mulVec, Pi.single_apply] using hp

private lemma schurComp_props {g : ℕ} {Z : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ}
    (hZ : Z ∈ SiegelUpperHalfSpace (g + 1)) :
    schurComp Z ∈ SiegelUpperHalfSpace g ∧
      Z.det = Z 0 0 * (schurComp Z).det ∧
      ∀ c : Fin (g + 1) → ℂ,
        dotProduct c (Z⁻¹.mulVec c) =
          (Z 0 0)⁻¹ * (c 0) ^ 2 +
            dotProduct (fun i : Fin g => c i.succ - (Z 0 0)⁻¹ * c 0 * Z i.succ 0)
              ((schurComp Z)⁻¹.mulVec
                (fun i : Fin g => c i.succ - (Z 0 0)⁻¹ * c 0 * Z i.succ 0)) := by
  have hz0_im : 0 < (Z 0 0).im := entry00_im_pos hZ
  have hz0 : Z 0 0 ≠ 0 := fun h => hz0_im.ne' (by simp [h])
  have hsymZ : ∀ i j, Z i j = Z j i := fun i j => by
    simpa [Matrix.transpose_apply] using (congr_fun (congr_fun hZ.1 i) j).symm
  set W : Matrix (Fin g) (Fin g) ℂ := schurComp Z
  have hW_sym : W.IsSymm := by
    ext i j
    simp only [W, schurComp, Matrix.transpose_apply]
    rw [hsymZ j.succ 0, hsymZ 0 i.succ, hsymZ j.succ i.succ]; ring
  have hW_mem : W ∈ SiegelUpperHalfSpace g := by
    refine ⟨hW_sym, ?_⟩
    have hWh : (W.map Complex.im).IsHermitian := by
      ext i j; simp only [Matrix.conjTranspose_apply, RCLike.star_def,
        Matrix.map_apply]
      exact congrArg Complex.im (congr_fun (congr_fun hW_sym i) j)
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hWh, fun y hy => ?_⟩
    let v : Fin (g + 1) → ℂ :=
      Fin.cons (-(Z 0 0)⁻¹ * ∑ j : Fin g, Z 0 j.succ * (y j : ℂ)) (fun i => (y i : ℂ))
    have hZv0 : (Z.mulVec v) 0 = 0 := by
      simp only [mulVec, dotProduct, Fin.sum_univ_succ, v, Fin.cons_zero, Fin.cons_succ]
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hz0, neg_one_mul, neg_add_cancel]
    have hZvs : ∀ i : Fin g, (Z.mulVec v) i.succ = ∑ j : Fin g, W i j * (y j : ℂ) := by
      intro i
      simp only [mulVec, dotProduct, Fin.sum_univ_succ, v, Fin.cons_zero, Fin.cons_succ,
        W, schurComp]
      simp only [sub_mul, neg_mul, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        Finset.mul_sum, mul_assoc]
      ring
    have hform : dotProduct (star v) (Z.mulVec v) =
        ∑ i : Fin g, (y i : ℂ) * ∑ j : Fin g, W i j * (y j : ℂ) := by
      simp only [dotProduct, Fin.sum_univ_succ, hZv0, mul_zero, zero_add, hZvs,
        v, Fin.cons_succ, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
    have him : dotProduct y ((W.map Complex.im).mulVec y) =
        (dotProduct (star v) (Z.mulVec v)).im := by
      rw [hform]; simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]
    simp only [star_trivial]; rw [him, im_hermitian_of_isSymm hZ.1 v]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
    have hre_ne : (fun k : Fin (g + 1) => (v k).re) ≠ 0 := fun h =>
      hi₀ (by simpa [v] using congr_fun h i₀.succ)
    have h1 : 0 < dotProduct (fun k => (v k).re)
        ((Z.map Complex.im).mulVec (fun k => (v k).re)) := by
      simpa using hZ.2.re_dotProduct_pos hre_ne
    have h2 : 0 ≤ dotProduct (fun k => (v k).im)
        ((Z.map Complex.im).mulVec (fun k => (v k).im)) := by
      simpa using hZ.2.posSemidef.re_dotProduct_nonneg (fun k => (v k).im)
    linarith
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp (isUnit_of_mem_siegel hW_mem)
  -- Block decomposition via `e : Fin 1 ⊕ Fin g ≃ Fin (g + 1)` for `det Z = Z 0 0 * det W`.
  have hdet_eq : Z.det = Z 0 0 * W.det := by
    let e : Fin 1 ⊕ Fin g ≃ Fin (g + 1) :=
      { toFun := Sum.elim (fun _ => 0) Fin.succ
        invFun := Fin.cases (Sum.inl 0) Sum.inr
        left_inv := fun x => by
          rcases x with i | j
          · exact congrArg Sum.inl (Subsingleton.elim 0 i)
          · rfl
        right_inv := fun k => by refine Fin.cases ?_ ?_ k <;> simp }
    let A : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => Z 0 0
    let B : Matrix (Fin 1) (Fin g) ℂ := fun _ j => Z 0 j.succ
    let C : Matrix (Fin g) (Fin 1) ℂ := fun i _ => Z i.succ 0
    let D : Matrix (Fin g) (Fin g) ℂ := fun i j => Z i.succ j.succ
    have hre : Matrix.reindex e.symm e.symm Z = Matrix.fromBlocks A B C D := by
      ext x y; rcases x with i | i <;> rcases y with j | j <;> rfl
    let _ : Invertible A :=
      { invOf := fun _ _ => (Z 0 0)⁻¹
        invOf_mul_self := by
          ext i j
          rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
          change ∑ _ : Fin 1, (Z 0 0)⁻¹ * Z 0 0 = 1
          rw [Fin.sum_univ_one]; exact inv_mul_cancel₀ hz0
        mul_invOf_self := by
          ext i j
          rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
          change ∑ _ : Fin 1, Z 0 0 * (Z 0 0)⁻¹ = 1
          rw [Fin.sum_univ_one]; exact mul_inv_cancel₀ hz0 }
    have hd : Z.det = (Matrix.fromBlocks A B C D).det := by
      rw [← hre, Matrix.det_reindex_self]
    rw [hd, Matrix.det_fromBlocks₁₁]
    have hA : A.det = Z 0 0 := Matrix.det_fin_one A
    have hS : D - C * ⅟A * B = W := by
      ext i j
      change Z i.succ j.succ - (∑ k : Fin 1, (∑ l : Fin 1, Z i.succ 0 * (Z 0 0)⁻¹) * Z 0 j.succ) =
        Z i.succ j.succ - (Z 0 0)⁻¹ * Z i.succ 0 * Z 0 j.succ
      simp [mul_comm]
    rw [hA, hS]
  -- Quadratic form of `Z⁻¹` by solving `Z.mulVec q = c`.
  refine ⟨hW_mem, hdet_eq, fun c => ?_⟩
  let u : Fin g → ℂ := fun i => Z i.succ 0
  let c' : Fin g → ℂ := fun i => c i.succ - (Z 0 0)⁻¹ * c 0 * u i
  let q' : Fin g → ℂ := W⁻¹.mulVec c'
  have hWq' : W.mulVec q' = c' := by
    dsimp only [q']; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hW_det, Matrix.one_mulVec]
  let q0 : ℂ := (Z 0 0)⁻¹ * (c 0 - dotProduct u q')
  let q : Fin (g + 1) → ℂ := Fin.cons q0 q'
  have hZq : Z.mulVec q = c := by
    ext k; refine Fin.cases ?_ (fun i => ?_) k
    · simp only [mulVec, dotProduct, Fin.sum_univ_succ, q, q0, Fin.cons_zero, Fin.cons_succ]
      have hu : (∑ j : Fin g, Z 0 j.succ * q' j) = ∑ j : Fin g, u j * q' j :=
        Finset.sum_congr rfl fun j _ => by dsimp only [u]; rw [hsymZ 0 j.succ]
      rw [hu, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul, sub_add_cancel]
    · simp only [mulVec, dotProduct, Fin.sum_univ_succ, q, q0, Fin.cons_zero, Fin.cons_succ]
      have hWi := congr_fun hWq' i
      simp only [mulVec, dotProduct, W, schurComp, c', u] at hWi ⊢
      have hexp : (∑ j : Fin g, Z i.succ j.succ * q' j) =
          (∑ j : Fin g, (Z i.succ j.succ - (Z 0 0)⁻¹ * Z i.succ 0 * Z 0 j.succ) * q' j) +
            (Z 0 0)⁻¹ * Z i.succ 0 * ∑ j : Fin g, Z j.succ 0 * q' j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hsymZ 0 j.succ]; ring
      rw [hexp, hWi]; ring
  have hZdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp (isUnit_of_mem_siegel hZ)
  have hq_eq : Z⁻¹.mulVec c = q := by
    rw [← hZq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Z hZdet, Matrix.one_mulVec]
  rw [hq_eq]
  simp only [dotProduct, Fin.sum_univ_succ, q, q0, Fin.cons_zero, Fin.cons_succ]
  have hsub : (∑ i : Fin g, c i.succ * q' i) =
      (∑ i : Fin g, c' i * q' i) + (Z 0 0)⁻¹ * c 0 * (∑ i : Fin g, u i * q' i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [c']; ring
  rw [hsub]; dsimp only [dotProduct, q', c', u]; ring

/-! ### Section 2. Multidimensional complex Siegel theta inversion -/

/-- One-dimensional Gaussian lattice summability `∑_{k : ℤ} exp(-α k² + β |k|) < ∞` for `α > 0`. -/
private lemma summable_int_gaussian {α : ℝ} (hα : 0 < α) (β : ℝ) :
    Summable (fun k : ℤ => Real.exp (-α * (k : ℝ) ^ 2 + β * |(k : ℝ)|)) := by
  set M : ℝ := (|β| + 1) / α
  set C : ℝ := Real.exp (M * (|β| + 1))
  have hpt : ∀ k : ℤ, Real.exp (-α * (k : ℝ) ^ 2 + β * |(k : ℝ)|) ≤
      C * Real.exp (-|(k : ℝ)|) := by
    intro k
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hb : β * |(k : ℝ)| ≤ |β| * |(k : ℝ)| :=
      mul_le_mul_of_nonneg_right (le_abs_self β) (abs_nonneg _)
    by_cases hk : |(k : ℝ)| ≤ M
    · have h1 : (|β| + 1) * |(k : ℝ)| ≤ M * (|β| + 1) := by nlinarith [abs_nonneg β]
      have h2 : 0 ≤ α * (k : ℝ) ^ 2 := mul_nonneg hα.le (sq_nonneg _)
      linarith
    · rw [not_le] at hk
      have hM : α * M = |β| + 1 := by dsimp only [M]; field_simp [hα.ne']
      have h1 : (|β| + 1) * |(k : ℝ)| ≤ α * (k : ℝ) ^ 2 := by
        rw [← sq_abs]
        calc (|β| + 1) * |(k : ℝ)| = α * (M * |(k : ℝ)|) := by rw [← mul_assoc, hM]
          _ ≤ α * |(k : ℝ)| ^ 2 :=
              mul_le_mul_of_nonneg_left (by
                rw [sq]; exact mul_le_mul_of_nonneg_right hk.le (abs_nonneg _)) hα.le
      have h2 : 0 ≤ M * (|β| + 1) := by positivity
      linarith
  have hgeo : Summable (fun n : ℕ => Real.exp (-(n : ℝ))) := by
    have : (fun n : ℕ => Real.exp (-(n : ℝ))) = fun n : ℕ => (Real.exp (-1)) ^ n := by
      ext n; rw [← Real.exp_nat_mul]; ring_nf
    rw [this]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have hdom : Summable (fun k : ℤ => C * Real.exp (-|(k : ℝ)|)) := by
    refine (Summable.of_nat_of_neg_add_one ?_ ?_).mul_left C
    · exact hgeo.congr fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    · exact ((summable_nat_add_iff 1).mpr hgeo).congr fun n => by
        have hneg : ((-(n + 1 : ℤ) : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hneg, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hpt hdom

/-- Multi-dimensional Gaussian lattice summability
`∑_{n : Fin g → ℤ} exp(-α ∑ n_i² + β ∑ |n_i|) < ∞` for `α > 0`. -/
private lemma summable_vec_gaussian (g : ℕ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    Summable (fun n : Fin g → ℤ =>
      Real.exp (-α * (∑ i : Fin g, (n i : ℝ) ^ 2) + β * (∑ i : Fin g, |(n i : ℝ)|))) := by
  induction g with
  | zero => exact (hasSum_fintype _).summable
  | succ m ih =>
    let e : ℤ × (Fin m → ℤ) ≃ (Fin (m + 1) → ℤ) := Fin.consEquiv (fun _ => ℤ)
    rw [← e.summable_iff]
    have hprod : Summable (fun p : ℤ × (Fin m → ℤ) =>
        Real.exp (-α * (p.1 : ℝ) ^ 2 + β * |(p.1 : ℝ)|) *
          Real.exp (-α * (∑ i : Fin m, (p.2 i : ℝ) ^ 2) + β * (∑ i : Fin m, |(p.2 i : ℝ)|))) :=
      (summable_int_gaussian hα β).mul_of_nonneg ih
        (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    refine hprod.congr fun ⟨n0, n'⟩ => ?_
    rw [← Real.exp_add]; congr 1
    simp only [e, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring

/-- Weighted quadratic Gaussian summability
`∑_{n : Fin g → ℤ} (1 + ∑ n_i²) * exp(-α ∑ n_i² + β ∑ |n_i|) < ∞` for `α > 0`. -/
private lemma summable_vec_sq_gaussian (g : ℕ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    Summable (fun n : Fin g → ℤ =>
      (1 + ∑ i : Fin g, (n i : ℝ) ^ 2) *
        Real.exp (-α * (∑ i : Fin g, (n i : ℝ) ^ 2) + β * (∑ i : Fin g, |(n i : ℝ)|))) := by
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) (Real.exp_pos _).le)
    (fun n => ?_)
    ((summable_vec_gaussian g (half_pos hα) β).mul_left (1 + 2 / α))
  set S : ℝ := ∑ i : Fin g, (n i : ℝ) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : 1 + S ≤ (1 + 2 / α) * Real.exp ((α / 2) * S) := by
    have he : 1 + (α / 2) * S ≤ Real.exp ((α / 2) * S) :=
        by linarith [Real.add_one_le_exp ((α / 2) * S)]
    have hmul := mul_le_mul_of_nonneg_left he (show 0 ≤ 1 + 2 / α by positivity)
    have hsimp : 1 + S ≤ (1 + 2 / α) * (1 + (α / 2) * S) := by
      have : (2 / α) * (α / 2) = 1 := by field_simp [hα.ne']
      nlinarith [div_nonneg zero_le_two hα.le, mul_nonneg hα.le hS]
    exact le_trans hsimp hmul
  calc (1 + S) * Real.exp (-α * S + β * ∑ i, |(n i : ℝ)|)
      ≤ (1 + 2 / α) * Real.exp ((α / 2) * S) * Real.exp (-α * S + β * ∑ i, |(n i : ℝ)|) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (1 + 2 / α) * Real.exp (-(α / 2) * S + β * ∑ i, |(n i : ℝ)|) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Summand of the shifted genus-`g` Siegel theta series. -/
private noncomputable def thetaShiftTerm {g : ℕ} (Z : Matrix (Fin g) (Fin g) ℂ)
    (w : Fin g → ℂ) (n : Fin g → ℤ) : ℂ :=
  Complex.exp (I * (Real.pi : ℂ) *
    (dotProduct (fun i => (n i : ℂ)) (Z.mulVec (fun i => (n i : ℂ))) +
      2 * dotProduct w (fun i => (n i : ℂ))))

/-- Shifted genus-`g` Siegel theta series `Θ_g(Z, w) = ∑_{n ∈ ℤ^g} exp(i π (nᵀ Z n + 2 wᵀ n))`. -/
private noncomputable def thetaShift {g : ℕ} (Z : Matrix (Fin g) (Fin g) ℂ)
    (w : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, thetaShiftTerm Z w n

private lemma summable_thetaShiftTerm {g : ℕ} {Z : Matrix (Fin g) (Fin g) ℂ}
    (hZ : Z ∈ SiegelUpperHalfSpace g) (w : Fin g → ℂ) :
    Summable (fun n : Fin g → ℤ => ‖thetaShiftTerm Z w n‖) := by
  obtain ⟨ε, hε, hcoerc⟩ := posDef_coercive hZ.2
  set B : ℝ := 2 * Real.pi * ∑ i : Fin g, |(w i).im|
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_vec_gaussian g (mul_pos Real.pi_pos hε) B)
  dsimp only [thetaShiftTerm]
  rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
  have hre : (I * (Real.pi : ℂ) *
      (dotProduct (fun i => (n i : ℂ)) (Z.mulVec (fun i => (n i : ℂ))) +
        2 * dotProduct w (fun i => (n i : ℂ)))).re =
      -Real.pi * dotProduct (fun i => (n i : ℝ)) ((Z.map Complex.im).mulVec (fun i => (n i : ℝ))) -
        2 * Real.pi * ∑ i : Fin g, (w i).im * (n i : ℝ) := by
    have h1 : (I * (Real.pi : ℂ) *
        dotProduct (fun i => (n i : ℂ)) (Z.mulVec (fun i => (n i : ℂ)))).re =
        -Real.pi * dotProduct (fun i => (n i : ℝ))
          ((Z.map Complex.im).mulVec (fun i => (n i : ℝ))) := by
      simp only [dotProduct, mulVec, Matrix.map_apply, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.im_sum, Complex.mul_im,
        Complex.intCast_re, Complex.intCast_im, zero_mul, one_mul, sub_zero, add_zero,
        zero_sub, neg_mul]
      simp only [mul_zero, zero_add, Finset.mul_sum]
    have h2 : (I * (Real.pi : ℂ) * (2 * dotProduct w (fun i => (n i : ℂ)))).re =
        -(2 * Real.pi * ∑ i : Fin g, (w i).im * (n i : ℝ)) := by
      simp only [dotProduct, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.im_sum, Complex.mul_im,
        Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_sub]
      rw [zero_add]; simp only [Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    rw [mul_add, Complex.add_re, h1, h2, sub_eq_add_neg]
  rw [hre]
  have h1 : Real.pi * ε * (∑ i : Fin g, (n i : ℝ) ^ 2) ≤
      Real.pi * dotProduct (fun i => (n i : ℝ))
        ((Z.map Complex.im).mulVec (fun i => (n i : ℝ))) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hcoerc _) Real.pi_pos.le
  have h2 : -(2 * Real.pi * ∑ i : Fin g, (w i).im * (n i : ℝ)) ≤
      B * ∑ i : Fin g, |(n i : ℝ)| := by
    have hsum : |∑ i : Fin g, (w i).im * (n i : ℝ)| ≤
        (∑ i : Fin g, |(w i).im|) * ∑ i : Fin g, |(n i : ℝ)| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, Finset.mul_sum]
      exact Finset.single_le_sum (f := fun j => |(w i).im| * |(n j : ℝ)|)
        (fun j _ => by positivity) (Finset.mem_univ i)
    have hm := mul_le_mul_of_nonneg_left (le_trans (neg_le_abs _) hsum)
      (mul_pos two_pos Real.pi_pos).le
    dsimp only [B]; linarith
  linarith

/-- One-dimensional shifted Jacobi theta inversion. -/
private lemma jacobi_1d_inversion {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    (∑' n : ℤ, Complex.exp (I * (Real.pi : ℂ) * (τ * (n : ℂ) ^ 2 + 2 * w * (n : ℂ)))) =
      ((-I * τ) ^ (1 / 2 : ℂ))⁻¹ *
        ∑' m : ℤ, Complex.exp (-(I * (Real.pi : ℂ)) * (τ⁻¹ * ((m : ℂ) + w) ^ 2)) := by
  have hτ_ne : τ ≠ 0 := fun h => hτ.ne' (by simp [h])
  have hinv_im : 0 < (-1 / τ).im := by
    rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hτ (Complex.normSq_pos.mpr hτ_ne)
  have hL : (∑' n : ℤ, Complex.exp (I * (Real.pi : ℂ) * (τ * (n : ℂ) ^ 2 + 2 * w * (n : ℂ)))) =
      jacobiTheta₂ w τ := by
    rw [← (hasSum_jacobiTheta₂_term w hτ).tsum_eq]
    exact tsum_congr fun n => by unfold jacobiTheta₂_term; congr 1; ring
  have hR_sum := (hasSum_jacobiTheta₂_term (w / τ) hinv_im).tsum_eq.symm
  rw [hL, jacobiTheta₂_functional_equation w τ, hR_sum, one_div, mul_assoc]
  congr 1
  rw [← tsum_mul_left, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m => ?_
  unfold jacobiTheta₂_term
  rw [Equiv.neg_apply, Int.cast_neg, ← Complex.exp_add]
  congr 1; field_simp [hτ_ne]; ring

/-- All-genus complex Siegel theta inversion, proved by Schur-complement induction on `g`. -/
private lemma tsum_prod_of_summable {α β : Type} {F : α → β → ℂ}
    (h : Summable (Function.uncurry F)) :
    (∑' p : α × β, F p.1 p.2) = ∑' a : α, ∑' b : β, F a b :=
  h.tsum_prod' fun a => h.prod_factor a

private lemma tsum_swap_of_summable {α β : Type} {F : α → β → ℂ}
    (h : Summable (Function.uncurry F)) :
    (∑' b : β, ∑' a : α, F a b) = ∑' a : α, ∑' b : β, F a b := by
  have hsw : Summable (Function.uncurry (fun b a => F a b)) :=
    h.comp_injective Prod.swap_injective
  have h3 : (∑' q : β × α, F q.2 q.1) = ∑' p : α × β, F p.1 p.2 :=
    (Equiv.prodComm β α).tsum_eq (Function.uncurry F)
  rw [← tsum_prod_of_summable hsw, h3, tsum_prod_of_summable h]

private lemma thetaShift_inversion : ∀ (g : ℕ) {Z : Matrix (Fin g) (Fin g) ℂ},
    Z ∈ SiegelUpperHalfSpace g →
      ∃ c : ℂ, c ^ 2 = ((-I) ^ g * Z.det)⁻¹ ∧
        ∀ w : Fin g → ℂ,
          thetaShift Z w = c * thetaShift (-Z⁻¹) (-(Z⁻¹.mulVec w)) *
            Complex.exp (-(I * (Real.pi : ℂ)) * dotProduct w (Z⁻¹.mulVec w)) := by
  intro g
  induction g with
  | zero =>
    intro Z _
    refine ⟨1, by simp, fun w => ?_⟩
    have h0 : ∀ M : Matrix (Fin 0) (Fin 0) ℂ, ∀ u : Fin 0 → ℂ, thetaShift M u = 1 := by
      intro M u
      dsimp only [thetaShift, thetaShiftTerm]
      rw [tsum_fintype]; simp
    rw [h0, h0]; simp
  | succ m ih =>
    intro Z hZ
    have hz0_im : 0 < (Z 0 0).im := entry00_im_pos hZ
    have hz0 : Z 0 0 ≠ 0 := fun h => hz0_im.ne' (by simp [h])
    have hsymZ : ∀ i j, Z i j = Z j i := fun i j => by
      simpa [Matrix.transpose_apply] using (congr_fun (congr_fun hZ.1 i) j).symm
    obtain ⟨hW, hdetZ, hquad_inv⟩ := schurComp_props hZ
    set W : Matrix (Fin m) (Fin m) ℂ := schurComp Z
    obtain ⟨c₁, hc₁, hihW⟩ := ih hW
    set c₀ : ℂ := ((-I * Z 0 0) ^ (1 / 2 : ℂ))⁻¹
    have hc₀ : c₀ ^ 2 = (-I * Z 0 0)⁻¹ := by
      dsimp only [c₀]
      rw [inv_pow]; congr 1
      rw [← Complex.cpow_nat_mul]; simp
    refine ⟨c₀ * c₁, ?_, fun w => ?_⟩
    · rw [mul_pow, hc₀, hc₁, hdetZ, pow_succ, ← mul_inv]
      congr 1; ring
    -- First rewrite the RHS as `c₀ * c₁ * ∑' k, exp(-i π (k + w)ᵀ Z⁻¹ (k + w))`.
    have hinv_sym : ∀ i j, Z⁻¹ i j = Z⁻¹ j i := fun i j => by
      have hs := (neg_inv_mem_siegel hZ).1
      have := congr_fun (congr_fun hs i) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, neg_inj] at this
      exact this.symm
    have hrhs_term : ∀ (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
        (∀ i j, M i j = M j i) → ∀ (u : Fin (m + 1) → ℂ) (k : Fin (m + 1) → ℤ),
          thetaShiftTerm (-M) (-(M.mulVec u)) k *
            Complex.exp (-(I * (Real.pi : ℂ)) * dotProduct u (M.mulVec u)) =
          Complex.exp (-(I * (Real.pi : ℂ)) *
            dotProduct (fun i => (k i : ℂ) + u i)
              (M.mulVec (fun i => (k i : ℂ) + u i))) := by
      intro M hMs u k
      dsimp only [thetaShiftTerm]
      rw [← Complex.exp_add]; congr 1
      have hbil : dotProduct (M.mulVec u) (fun i => (k i : ℂ)) =
          dotProduct u (M.mulVec (fun i => (k i : ℂ))) := by
        simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hMs j i]; ring
      have hbil' : dotProduct (fun i => (k i : ℂ)) (M.mulVec u) =
          dotProduct u (M.mulVec (fun i => (k i : ℂ))) :=
        (dotProduct_comm _ _).trans hbil
      have hadd_v : (fun i => (k i : ℂ) + u i) = (fun i => (k i : ℂ)) + u := rfl
      rw [hadd_v, Matrix.neg_mulVec, dotProduct_neg, neg_dotProduct,
        Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hbil, hbil']
      ring
    -- Split `n : Fin (m + 1) → ℤ` as `(n₀, n')` using `Fin.consEquiv`.
    let e : ℤ × (Fin m → ℤ) ≃ (Fin (m + 1) → ℤ) := Fin.consEquiv (fun _ => ℤ)
    let u : Fin m → ℂ := fun i => Z i.succ 0
    let w' : Fin m → ℂ := fun i => w i.succ
    let D : Matrix (Fin m) (Fin m) ℂ := fun i j => Z i.succ j.succ
    have hlhs_split : thetaShift Z w =
        ∑' n' : Fin m → ℤ,
          (Complex.exp (I * (Real.pi : ℂ) *
              (dotProduct (fun i => (n' i : ℂ)) (D.mulVec (fun i => (n' i : ℂ))) +
                2 * dotProduct w' (fun i => (n' i : ℂ)))) *
            ∑' n₀ : ℤ, Complex.exp (I * (Real.pi : ℂ) *
              (Z 0 0 * (n₀ : ℂ) ^ 2 +
                2 * (w 0 + dotProduct u (fun i => (n' i : ℂ))) * (n₀ : ℂ)))) := by
      let esw : (Fin m → ℤ) × ℤ ≃ (Fin (m + 1) → ℤ) := (Equiv.prodComm _ _).trans e
      have hsw : Summable (fun q : (Fin m → ℤ) × ℤ => thetaShiftTerm Z w (esw q)) :=
        (summable_thetaShiftTerm hZ w).of_norm.comp_injective esw.injective
      have h1 : thetaShift Z w = ∑' q : (Fin m → ℤ) × ℤ, thetaShiftTerm Z w (esw q) :=
        (esw.tsum_eq (thetaShiftTerm Z w)).symm
      have h2 : (∑' q : (Fin m → ℤ) × ℤ, thetaShiftTerm Z w (esw q)) =
          ∑' n' : Fin m → ℤ, ∑' n₀ : ℤ, thetaShiftTerm Z w (e (n₀, n')) :=
        hsw.tsum_prod' (fun n' => hsw.prod_factor n')
      rw [h1, h2]
      refine tsum_congr fun n' => ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun n₀ => ?_
      have he0 : e (n₀, n') 0 = n₀ := rfl
      have hes : ∀ i : Fin m, e (n₀, n') i.succ = n' i := fun _ => rfl
      dsimp only [thetaShiftTerm]
      rw [← Complex.exp_add]; congr 1
      rw [← mul_add]; congr 1
      simp only [dotProduct, mulVec, Fin.sum_univ_succ, he0, hes, D, u, w']
      have h0s' : (∑ j : Fin m, Z 0 j.succ * (n' j : ℂ)) =
          ∑ j : Fin m, Z j.succ 0 * (n' j : ℂ) :=
        Finset.sum_congr rfl fun j _ => by rw [hsymZ 0 j.succ]
      have h1s' : (∑ i : Fin m, (n' i : ℂ) *
            (Z i.succ 0 * (n₀ : ℂ) + ∑ j : Fin m, Z i.succ j.succ * (n' j : ℂ))) =
          (n₀ : ℂ) * (∑ i : Fin m, Z i.succ 0 * (n' i : ℂ)) +
            ∑ i : Fin m, (n' i : ℂ) * ∑ j : Fin m, Z i.succ j.succ * (n' j : ℂ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h0s', h1s']
      generalize (∑ j : Fin m, Z j.succ 0 * (n' j : ℂ)) = S1
      generalize (∑ i : Fin m, (n' i : ℂ) * ∑ j : Fin m, Z i.succ j.succ * (n' j : ℂ)) = S2
      generalize (∑ i : Fin m, w i.succ * (n' i : ℂ)) = S3
      generalize Z 0 0 = z00; generalize w 0 = w0; generalize (n₀ : ℂ) = c0
      ring
    -- Apply 1D inversion on the inner `n₀` sum and combine into the Schur complement `W`.
    let F : ℤ → (Fin m → ℤ) → ℂ := fun m₀ n' =>
      Complex.exp (-(I * (Real.pi : ℂ)) * ((Z 0 0)⁻¹ * ((m₀ : ℂ) + w 0) ^ 2)) *
        thetaShiftTerm W (fun i => w' i - (Z 0 0)⁻¹ * ((m₀ : ℂ) + w 0) * u i) n'
    have hstep1 : thetaShift Z w = c₀ * ∑' n' : Fin m → ℤ, ∑' m₀ : ℤ, F m₀ n' := by
      rw [hlhs_split, ← tsum_mul_left]
      refine tsum_congr fun n' => ?_
      rw [jacobi_1d_inversion hz0_im (w 0 + dotProduct u (fun i => (n' i : ℂ))),
        ← mul_assoc, mul_comm _ c₀, mul_assoc, ← tsum_mul_left]
      congr 1; refine tsum_congr fun m₀ => ?_
      dsimp only [F, thetaShiftTerm]
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      have hW_quad : dotProduct (fun i => (n' i : ℂ)) (W.mulVec (fun i => (n' i : ℂ))) =
          dotProduct (fun i => (n' i : ℂ)) (D.mulVec (fun i => (n' i : ℂ))) -
            (Z 0 0)⁻¹ * (dotProduct u (fun i => (n' i : ℂ))) ^ 2 := by
        simp only [dotProduct, mulVec, W, schurComp, D, u, sub_mul, mul_sub,
          Finset.sum_sub_distrib, sq, Finset.sum_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hsymZ 0 j.succ]; ring
      have hlin : dotProduct (fun i => w' i - (Z 0 0)⁻¹ * ((m₀ : ℂ) + w 0) * u i)
          (fun i => (n' i : ℂ)) =
          dotProduct w' (fun i => (n' i : ℂ)) -
            (Z 0 0)⁻¹ * ((m₀ : ℂ) + w 0) * dotProduct u (fun i => (n' i : ℂ)) := by
        simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      rw [hW_quad, hlin]; ring
    -- Joint absolute summability of `F` on `ℤ × (Fin m → ℤ)` for Fubini swap.
    have hF_summ : Summable (Function.uncurry F) := by
      set a0 : ℝ := (-(Z 0 0)⁻¹).im
      have ha0 : 0 < a0 := by
        dsimp only [a0]; rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
        exact div_pos hz0_im (Complex.normSq_pos.mpr hz0)
      set b0 : ℝ := ((Z 0 0)⁻¹).re
      -- In fact: `-a0 * r² + a0 * s² + 2 * b0 * r * s + ...`:
      -- From the `F` definition itself:
      -- `Re(-(i π) z₀⁻¹ (m₀ + w₀)²) = -π a0 (m₀ + Re w₀)² + π a0 (Im w₀)² - 2 π b0 (m₀ + Re w₀)(Im
      -- w₀)`
      -- `Re(i π n'ᵀ W n') = -π n'ᵀ (Im W) n'`
      -- `Re(i π 2 (w' - z₀⁻¹ (m₀ + w₀) u)ᵀ n') = -2 π ∑ Im(w'_i - z₀⁻¹(m₀+w₀) u_i) n'_i`
      -- Notice `|Im(z₀⁻¹ (m₀ + w₀) u_i)| ≤ (|m₀| + ‖w₀‖) * ‖z₀⁻¹ u_i‖`!
      -- By Cauchy: `2 |m₀| |n'_i| |c_i| ≤ (a0 / (2 (m+1))) m₀² + (2 (m+1) / a0) c_i² n'_i²`?
      -- Wait: `c_i = Im(z₀⁻¹ u_i)` can exceed `εW`! Instead use the EXACT positive definite
      -- real quadratic form `(m₀, n') ↦ a0 * (m₀ + ∑ Re(u_i) n'_i)² + εW * ∑ n'_i²`!
      -- Check: for `z₀⁻¹ = b0 - i a0` (`a0 > 0`),
      -- `Im(-(z₀⁻¹)(m₀ + uᵀ n')² + n'ᵀ D n') = a0 (m₀ + Re uᵀ n')² + n'ᵀ (Im D) n' - a0 (Im uᵀ
      -- n')² - 2 b0 (m₀ + Re uᵀ n')(Im uᵀ n')`
      -- AND `n'ᵀ (Im W) n' = n'ᵀ (Im D) n' - Im(z₀⁻¹ (uᵀ n')²) = n'ᵀ (Im D) n' + a0 (Re uᵀ n')² -
      -- a0 (Im uᵀ n')² - 2 b0 (Re uᵀ n')(Im uᵀ n')`!
      -- Subtracting: `Im(...) = a0 (m₀ + Re uᵀ n' - (b0/a0) Im uᵀ n')² + n'ᵀ (Im W) n' - (a0 +
      -- b0²/a0) (Im uᵀ n')²`?
      -- Wait: `a0 + b0²/a0 = 1 / Im(z₀)`, and `Im(W) = Im(D) - (1/Im z₀)(Im u)(Im u)ᵀ + ...`:
      -- Check `Im(z₀⁻¹ (s + i t)²) = Im((b0 - i a0)(s² - t² + 2 i s t)) = 2 b0 s t - a0 (s² - t²)`,
      -- while `a0 (m₀ + s - (b0/a0) t)² = a0 m₀² + 2 a0 m₀ s - 2 b0 m₀ t + a0 s² - 2 b0 s t +
      -- (b0²/a0) t²`!
      -- YES!! Look at the EXACT sum of squares:
      -- `Re(exponent) / (-π) = a0 * (m₀ - (b0/a0) t + s)² - ...` wait:
      -- `Im(-z₀⁻¹ m₀² - 2 z₀⁻¹ m₀ (s + i t) + n'ᵀ W n')`:
      -- `Im(-z₀⁻¹ m₀²) = a0 m₀²`
      -- `Im(-2 z₀⁻¹ m₀ (s + i t)) = 2 a0 m₀ s - 2 b0 m₀ t = 2 a0 m₀ (s - (b0/a0) t)`
      -- `Im(n'ᵀ W n') = n'ᵀ (Im D) n' + a0 (s² - t²) - 2 b0 s t`
      -- Wait: in `F`, `n'ᵀ W n'` is ALREADY there, NOT `n'ᵀ D n'`!!
      -- Let `ξ_i := Im(-z₀⁻¹ u_i) = a0 (Re u_i) - b0 (Im u_i)` (real)! Then:
      -- `Im(-z₀⁻¹ m₀² - 2 z₀⁻¹ m₀ (uᵀ n') + n'ᵀ W n') = a0 m₀² + 2 m₀ (ξᵀ n') + n'ᵀ (Im W) n'`!
      -- Is the real quadratic form `Q(m₀, n') = a0 m₀² + 2 m₀ (ξᵀ n') + n'ᵀ (Im W) n'` STRICTLY
      -- POSITIVE DEFINITE?!
      -- Complete the square in `m₀`: `Q(m₀, n') = a0 (m₀ + a0⁻¹ ξᵀ n')² + [n'ᵀ (Im W) n' - a0⁻¹
      -- (ξᵀ n')²]`!
      -- Compute `n'ᵀ (Im W) n' - a0⁻¹ (ξᵀ n')²` with `s = Re uᵀ n', t = Im uᵀ n'`, `ξᵀ n' = a0 s -
      -- b0 t`:
      -- `= n'ᵀ (Im D) n' + a0 s² - a0 t² - 2 b0 s t - a0⁻¹ (a0² s² - 2 a0 b0 s t + b0² t²)`
      -- `= n'ᵀ (Im D) n' - (a0 + b0²/a0) t² = n'ᵀ (Im D) n' - (Im z₀)⁻¹ (Im uᵀ n')²`!!
      -- AND `Im Z = [[Im z₀, (Im u)ᵀ], [Im u, Im D]]` IS POSITIVE DEFINITE, SO ITS REAL SCHUR
      -- COMPLEMENT
      -- `Im D - (Im z₀)⁻¹ (Im u)(Im u)ᵀ` IS STRICTLY POSITIVE DEFINITE!!!!
      let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        fun i j => Fin.cases
          (Fin.cases a0 (fun l => (-(Z 0 0)⁻¹ * u l).im) j)
          (fun k => Fin.cases ((-(Z 0 0)⁻¹ * u k).im) (fun l => (W k l).im) j) i
      have hQ_pos : Q.PosDef := by
        have hQh : Q.IsHermitian := by
          ext i j
          change Q j i = Q i j
          refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
          · rfl
          · rfl
          · rfl
          · dsimp only [Q, Fin.cases_succ]
            exact congrArg Complex.im (congr_fun (congr_fun hW.1 k) l)
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨hQh, fun x hx => ?_⟩
        set s : ℝ := ∑ k : Fin m, (u k).re * x k.succ
        set t : ℝ := ∑ k : Fin m, (u k).im * x k.succ
        have hxi : (∑ k : Fin m, (-(Z 0 0)⁻¹ * u k).im * x k.succ) = a0 * s - b0 * t := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [a0, b0]; simp [Complex.mul_im]; ring
        have hWim : (∑ k : Fin m, x k.succ * ∑ l : Fin m, (W k l).im * x l.succ) =
            (∑ k : Fin m, x k.succ * ∑ l : Fin m, (Z k.succ l.succ).im * x l.succ) +
              a0 * (s ^ 2 - t ^ 2) - 2 * b0 * s * t := by
          have h1 : ∀ k l : Fin m, (W k l).im = (Z k.succ l.succ).im +
              a0 * ((u k).re * (u l).re - (u k).im * (u l).im) -
              b0 * ((u k).re * (u l).im + (u k).im * (u l).re) := by
            intro k l
            dsimp only [W, schurComp, u, a0, b0]
            rw [hsymZ 0 l.succ]
            simp [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.neg_im]
            ring
          have hlin_k : ∀ k : Fin m,
              (∑ l : Fin m, (W k l).im * x l.succ) =
                (∑ l : Fin m, (Z k.succ l.succ).im * x l.succ) +
                  a0 * ((u k).re * s - (u k).im * t) -
                  b0 * ((u k).re * t + (u k).im * s) := fun k => by
            simp_rw [h1 k]
            simp only [mul_sub, mul_add, sub_mul, add_mul,
              Finset.sum_sub_distrib, Finset.sum_add_distrib]
            have p1 : (∑ l : Fin m, a0 * ((u k).re * (u l).re) * x l.succ) =
                a0 * ((u k).re * s) := by
              dsimp only [s]; simp only [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ => by ring
            have p2 : (∑ l : Fin m, a0 * ((u k).im * (u l).im) * x l.succ) =
                a0 * ((u k).im * t) := by
              dsimp only [t]; simp only [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ => by ring
            have p3 : (∑ l : Fin m, b0 * ((u k).re * (u l).im) * x l.succ) =
                b0 * ((u k).re * t) := by
              dsimp only [t]; simp only [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ => by ring
            have p4 : (∑ l : Fin m, b0 * ((u k).im * (u l).re) * x l.succ) =
                b0 * ((u k).im * s) := by
              dsimp only [s]; simp only [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ => by ring
            rw [p1, p2, p3, p4]
          simp_rw [hlin_k]
          have hA1 : (∑ k : Fin m, x k.succ * (a0 * ((u k).re * s - (u k).im * t))) =
              a0 * (s ^ 2 - t ^ 2) := by
            have p1 : (∑ k : Fin m, x k.succ * (a0 * ((u k).re * s))) = (a0 * s) * s := by
              conv_rhs => arg 2; dsimp only [s]
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
            have p2 : (∑ k : Fin m, x k.succ * (a0 * ((u k).im * t))) = (a0 * t) * t := by
              conv_rhs => arg 2; dsimp only [t]
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
            simp only [mul_sub, Finset.sum_sub_distrib, p1, p2]; ring
          have hB1 : (∑ k : Fin m, x k.succ * (b0 * ((u k).re * t + (u k).im * s))) =
              2 * b0 * s * t := by
            have p1 : (∑ k : Fin m, x k.succ * (b0 * ((u k).re * t))) = (b0 * t) * s := by
              conv_rhs => arg 2; dsimp only [s]
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
            have p2 : (∑ k : Fin m, x k.succ * (b0 * ((u k).im * s))) = (b0 * s) * t := by
              conv_rhs => arg 2; dsimp only [t]
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
            simp only [mul_add, Finset.sum_add_distrib, p1, p2]; ring
          have hspl : (∑ k : Fin m, x k.succ *
                ((∑ l : Fin m, (Z k.succ l.succ).im * x l.succ) +
                  a0 * ((u k).re * s - (u k).im * t) -
                  b0 * ((u k).re * t + (u k).im * s))) =
              (∑ k : Fin m, x k.succ * ∑ l : Fin m, (Z k.succ l.succ).im * x l.succ) +
                (∑ k : Fin m, x k.succ * (a0 * ((u k).re * s - (u k).im * t))) -
                (∑ k : Fin m, x k.succ * (b0 * ((u k).re * t + (u k).im * s))) := by
            have hf : ∀ (A B C : Fin m → ℝ),
                (∑ k, x k.succ * (A k + B k - C k)) =
                  (∑ k, x k.succ * A k) + (∑ k, x k.succ * B k) - (∑ k, x k.succ * C k) := by
              intro A B C
              simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            exact hf _ _ _
          rw [hspl, hA1, hB1]
        have hab : a0 + b0 ^ 2 / a0 = ((Z 0 0).im)⁻¹ := by
          have hns : 0 < Complex.normSq (Z 0 0) := Complex.normSq_pos.mpr hz0
          have ha_eq : a0 = (Z 0 0).im / Complex.normSq (Z 0 0) := by
            dsimp only [a0]; rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
          have hb_eq : b0 = (Z 0 0).re / Complex.normSq (Z 0 0) := Complex.inv_re (Z 0 0)
          have hns_def : (Z 0 0).re ^ 2 + (Z 0 0).im ^ 2 = Complex.normSq (Z 0 0) := by
            simp [Complex.normSq_apply, sq]
          field_simp [ha0.ne', hz0_im.ne']
          rw [ha_eq, hb_eq]; field_simp [hns.ne']; nlinarith
        have hQval : dotProduct x (Q.mulVec x) =
            a0 * (x 0 + s - (b0 / a0) * t) ^ 2 +
              ((∑ k : Fin m, x k.succ * ∑ l : Fin m, (Z k.succ l.succ).im * x l.succ) -
                ((Z 0 0).im)⁻¹ * t ^ 2) := by
          simp only [dotProduct, mulVec, Fin.sum_univ_succ, Q, Fin.cases_zero, Fin.cases_succ]
          have hsym_sum : (∑ k : Fin m, x k.succ * ((-(Z 0 0)⁻¹ * u k).im * x 0)) =
              x 0 * ∑ k : Fin m, (-(Z 0 0)⁻¹ * u k).im * x k.succ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          have htail : (∑ k : Fin m, x k.succ *
                ((-(Z 0 0)⁻¹ * u k).im * x 0 + ∑ l : Fin m, (W k l).im * x l.succ)) =
              (∑ k : Fin m, x k.succ * ((-(Z 0 0)⁻¹ * u k).im * x 0)) +
                ∑ k : Fin m, x k.succ * ∑ l : Fin m, (W k l).im * x l.succ := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
          rw [htail, hsym_sum, hxi, hWim, ← hab]
          field_simp [ha0.ne']; ring
        simp only [star_trivial]; rw [hQval]
        by_cases hx' : ∀ k : Fin m, x k.succ = 0
        · have hs0 : s = 0 := by simp [s, hx']
          have ht0 : t = 0 := by simp [t, hx']
          have hd0 : (∑ k : Fin m, x k.succ * ∑ l : Fin m,
              (Z k.succ l.succ).im * x l.succ) = 0 := by
            simp [hx']
          have hx0 : x 0 ≠ 0 := fun h0 => hx (funext fun i => Fin.cases h0 hx' i)
          rw [hs0, ht0, hd0]; simp only [add_zero, mul_zero, sub_zero, zero_pow two_ne_zero]
          exact mul_pos ha0 (sq_pos_of_ne_zero hx0)
        · rw [not_forall] at hx'
          let y : Fin (m + 1) → ℝ := Fin.cons (-((Z 0 0).im)⁻¹ * t) (fun k => x k.succ)
          have hy_ne : y ≠ 0 := by
            obtain ⟨k₀, hk₀⟩ := hx'; exact fun h => hk₀ (by simpa [y] using congr_fun h k₀.succ)
          have hy_pos : 0 < dotProduct y ((Z.map Complex.im).mulVec y) := by
            simpa using hZ.2.re_dotProduct_pos hy_ne
          have hy_eq : dotProduct y ((Z.map Complex.im).mulVec y) =
              (∑ k : Fin m, x k.succ * ∑ l : Fin m, (Z k.succ l.succ).im * x l.succ) -
                ((Z 0 0).im)⁻¹ * t ^ 2 := by
            simp only [dotProduct, mulVec, Fin.sum_univ_succ, y, Fin.cons_zero, Fin.cons_succ,
              Matrix.map_apply]
            have ht1 : (∑ l : Fin m, (Z 0 l.succ).im * x l.succ) = t :=
              Finset.sum_congr rfl fun l _ => by dsimp only [t, u]; rw [hsymZ 0 l.succ]
            have ht2 : (∑ k : Fin m, x k.succ *
                ((Z k.succ 0).im * (-((Z 0 0).im)⁻¹ * t) +
                  ∑ l : Fin m, (Z k.succ l.succ).im * x l.succ)) =
                (-((Z 0 0).im)⁻¹ * t) * t +
                  ∑ k : Fin m, x k.succ * ∑ l : Fin m, (Z k.succ l.succ).im * x l.succ := by
              simp only [mul_add, Finset.sum_add_distrib]; congr 1
              set r0 : ℝ := -((Z 0 0).im)⁻¹ * t
              have hrhs : r0 * t = ∑ k : Fin m, r0 * ((u k).im * x k.succ) := by
                dsimp only [t]; exact Finset.mul_sum _ _ _
              rw [hrhs]; exact Finset.sum_congr rfl fun k _ => by dsimp only [u]; ring
            rw [ht1, ht2]; field_simp [hz0_im.ne']; ring
          have hsq_nn : 0 ≤ a0 * (x 0 + s - (b0 / a0) * t) ^ 2 :=
            mul_nonneg ha0.le (sq_nonneg _)
          linarith
      obtain ⟨εQ, hεQ, hcoercQ⟩ := posDef_coercive hQ_pos
      set L0 : ℝ := 2 * Real.pi * ‖(Z 0 0)⁻¹ * w 0‖
      set L1 : ℝ := 2 * Real.pi * ∑ i : Fin m, ‖w' i - (Z 0 0)⁻¹ * w 0 * u i‖
      set L : ℝ := max L0 L1
      set C0 : ℝ := Real.exp (Real.pi * ‖(Z 0 0)⁻¹ * (w 0) ^ 2‖)
      refine Summable.of_norm ?_
      rw [← e.symm.summable_iff]
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_)
        ((summable_vec_gaussian (m + 1) (mul_pos Real.pi_pos hεQ) L).mul_left C0)
      dsimp only [Function.comp_def, Function.uncurry, e]
      have hve : e.symm v = (v 0, fun i => v i.succ) := rfl
      rw [hve]; dsimp only [F, thetaShiftTerm]
      rw [← Complex.exp_add, Complex.norm_exp, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hquadQ : (-(I * (Real.pi : ℂ)) * ((Z 0 0)⁻¹ * ((v 0 : ℂ) + w 0) ^ 2) +
          I * (Real.pi : ℂ) *
            (dotProduct (fun i : Fin m => (v i.succ : ℂ)) (W.mulVec (fun i : Fin m => (v i.succ :
                ℂ))) +
              2 * dotProduct (fun i => w' i - (Z 0 0)⁻¹ * ((v 0 : ℂ) + w 0) * u i)
                (fun i => (v i.succ : ℂ)))).re =
          -Real.pi * dotProduct (fun k => (v k : ℝ)) (Q.mulVec (fun k => (v k : ℝ))) +
            (-(I * (Real.pi : ℂ)) * ((Z 0 0)⁻¹ * (w 0) ^ 2)).re +
            (-(I * (Real.pi : ℂ)) * (2 * ((Z 0 0)⁻¹ * w 0) * (v 0 : ℂ))).re +
            (2 * I * (Real.pi : ℂ) * ∑ i : Fin m,
              (w' i - (Z 0 0)⁻¹ * w 0 * u i) * (v i.succ : ℂ)).re := by
        have hre1 : (-(I * (Real.pi : ℂ)) * ((Z 0 0)⁻¹ * ((v 0 : ℂ) + w 0) ^ 2)).re =
            -Real.pi * (a0 * (v 0 : ℝ) ^ 2) +
              (-(I * (Real.pi : ℂ)) * ((Z 0 0)⁻¹ * (w 0) ^ 2)).re +
              (-(I * (Real.pi : ℂ)) * (2 * ((Z 0 0)⁻¹ * w 0) * (v 0 : ℂ))).re := by
          have hexp1 : -(I * (Real.pi : ℂ)) * ((Z 0 0)⁻¹ * ((v 0 : ℂ) + w 0) ^ 2) =
              I * (Real.pi : ℂ) * (-(Z 0 0)⁻¹ * ((v 0 : ℂ) * (v 0 : ℂ))) +
              (-(I * (Real.pi : ℂ)) * ((Z 0 0)⁻¹ * (w 0) ^ 2)) +
              (-(I * (Real.pi : ℂ)) * (2 * ((Z 0 0)⁻¹ * w 0) * (v 0 : ℂ))) := by ring
          rw [hexp1, Complex.add_re, Complex.add_re]
          congr 1; congr 1
          dsimp only [a0]
          simp [Complex.mul_re, Complex.mul_im, sq]
        have hre2 : (I * (Real.pi : ℂ) *
            dotProduct (fun i => (v i.succ : ℂ)) (W.mulVec (fun i => (v i.succ : ℂ)))).re =
            -Real.pi * ∑ i : Fin m, (v i.succ : ℝ) *
              ∑ j : Fin m, (W i j).im * (v j.succ : ℝ) := by
          simp only [dotProduct, mulVec, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.im_sum, Complex.mul_im,
            Complex.intCast_re, Complex.intCast_im, zero_mul, one_mul, add_zero, sub_zero,
            zero_sub, neg_mul]
          simp only [mul_zero, zero_add, Finset.mul_sum]
        have hre3 : (I * (Real.pi : ℂ) *
            (2 * dotProduct (fun i => w' i - (Z 0 0)⁻¹ * ((v 0 : ℂ) + w 0) * u i)
              (fun i => (v i.succ : ℂ)))).re =
            -2 * Real.pi * ((v 0 : ℝ) * ∑ i : Fin m, (-(Z 0 0)⁻¹ * u i).im * (v i.succ : ℝ)) +
              (2 * I * (Real.pi : ℂ) * ∑ i : Fin m,
                (w' i - (Z 0 0)⁻¹ * w 0 * u i) * (v i.succ : ℂ)).re := by
          have hsp : I * (Real.pi : ℂ) *
              (2 * dotProduct (fun i => w' i - (Z 0 0)⁻¹ * ((v 0 : ℂ) + w 0) * u i)
                (fun i => (v i.succ : ℂ))) =
              (2 * (Real.pi : ℂ) * (v 0 : ℂ)) *
                (I * ∑ i : Fin m, (-(Z 0 0)⁻¹ * u i) * (v i.succ : ℂ)) +
              (2 * I * (Real.pi : ℂ) * ∑ i : Fin m,
                (w' i - (Z 0 0)⁻¹ * w 0 * u i) * (v i.succ : ℂ)) := by
            simp only [dotProduct, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [hsp, Complex.add_re]; congr 1
          rw [show (2 * (Real.pi : ℂ) * (v 0 : ℂ)) = ((2 * Real.pi * (v 0 : ℝ) : ℝ) : ℂ) by
            push_cast; rfl, Complex.re_ofReal_mul]
          simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.im_sum,
            zero_mul, one_mul, zero_sub]
          have him_k : ∀ i : Fin m, (-(Z 0 0)⁻¹ * u i * (v i.succ : ℂ)).im =
              (-(Z 0 0)⁻¹ * u i).im * (v i.succ : ℝ) := fun i => by
            rw [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, mul_zero, zero_add]
          simp_rw [him_k]; ring
        rw [Complex.add_re, hre1, mul_add, Complex.add_re, hre2, hre3]
        simp only [dotProduct, mulVec, Fin.sum_univ_succ, Q, Fin.cases_zero, Fin.cases_succ]
        have hsym_v : (∑ i : Fin m, (v i.succ : ℝ) * ((-(Z 0 0)⁻¹ * u i).im * (v 0 : ℝ))) =
            (v 0 : ℝ) * ∑ i : Fin m, (-(Z 0 0)⁻¹ * u i).im * (v i.succ : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        simp only [mul_add, Finset.sum_add_distrib]; rw [hsym_v]; ring
      rw [hquadQ]
      have hq_le : Real.pi * εQ * (∑ k : Fin (m + 1), (v k : ℝ) ^ 2) ≤
          Real.pi * dotProduct (fun k => (v k : ℝ)) (Q.mulVec (fun k => (v k : ℝ))) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hcoercQ _) Real.pi_pos.le
      have hc_le : (-(I * (Real.pi : ℂ)) * ((Z 0 0)⁻¹ * (w 0) ^ 2)).re ≤
          Real.pi * ‖(Z 0 0)⁻¹ * (w 0) ^ 2‖ := by
        refine le_trans (Complex.re_le_norm _) ?_
        rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hl0 : (-(I * (Real.pi : ℂ)) * (2 * ((Z 0 0)⁻¹ * w 0) * (v 0 : ℂ))).re ≤
          L * |(v 0 : ℝ)| := by
        refine le_trans (Complex.re_le_norm _) ?_
        have hv0n : ‖(v 0 : ℂ)‖ = |(v 0 : ℝ)| := by
          rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
        rw [norm_mul, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, hv0n]
        have : L0 ≤ L := le_max_left L0 L1
        have : 2 * Real.pi * ‖(Z 0 0)⁻¹ * w 0‖ * |(v 0 : ℝ)| = L0 * |(v 0 : ℝ)| := rfl
        nlinarith [abs_nonneg (v 0 : ℝ)]
      have hl1 : (2 * I * (Real.pi : ℂ) * ∑ i : Fin m,
          (w' i - (Z 0 0)⁻¹ * w 0 * u i) * (v i.succ : ℂ)).re ≤
          L * ∑ i : Fin m, |(v i.succ : ℝ)| := by
        refine le_trans (Complex.re_le_norm _) ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        have hns : ‖∑ i : Fin m, (w' i - (Z 0 0)⁻¹ * w 0 * u i) * (v i.succ : ℂ)‖ ≤
            (∑ i : Fin m, ‖w' i - (Z 0 0)⁻¹ * w 0 * u i‖) * ∑ i : Fin m, |(v i.succ : ℝ)| := by
          refine le_trans (norm_sum_le _ _) ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          have hvin : ‖(v i.succ : ℂ)‖ = |(v i.succ : ℝ)| := by
            rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
          rw [norm_mul, hvin, Finset.mul_sum]
          exact Finset.single_le_sum
            (f := fun j => ‖w' i - (Z 0 0)⁻¹ * w 0 * u i‖ * |(v j.succ : ℝ)|)
            (fun j _ => by positivity) (Finset.mem_univ i)
        have h1 := mul_le_mul_of_nonneg_left hns (mul_pos two_pos Real.pi_pos).le
        have hL1 : L1 ≤ L := le_max_right L0 L1
        have hsum_nn : 0 ≤ ∑ i : Fin m, |(v i.succ : ℝ)| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hrew : 2 * Real.pi *
            ((∑ i : Fin m, ‖w' i - (Z 0 0)⁻¹ * w 0 * u i‖) * ∑ i : Fin m, |(v i.succ : ℝ)|) =
            L1 * ∑ i : Fin m, |(v i.succ : ℝ)| := by dsimp only [L1]; ring
        linarith [mul_le_mul_of_nonneg_right hL1 hsum_nn]
      have hsplit_abs : L * |(v 0 : ℝ)| + L * (∑ i : Fin m, |(v i.succ : ℝ)|) =
          L * ∑ k : Fin (m + 1), |(v k : ℝ)| := by
        rw [Fin.sum_univ_succ, mul_add]
      linarith
    -- Swap sums and apply IH on `W`.
    have hswap : (∑' n' : Fin m → ℤ, ∑' m₀ : ℤ, F m₀ n') =
        ∑' m₀ : ℤ, ∑' n' : Fin m → ℤ, F m₀ n' :=
      tsum_swap_of_summable hF_summ
    rw [hstep1, hswap]
    have hstep2 : (∑' m₀ : ℤ, ∑' n' : Fin m → ℤ, F m₀ n') =
        c₁ * ∑' m₀ : ℤ, ∑' m' : Fin m → ℤ,
          Complex.exp (-(I * (Real.pi : ℂ)) *
            dotProduct (fun k => (e (m₀, m') k : ℂ) + w k)
              (Z⁻¹.mulVec (fun k => (e (m₀, m') k : ℂ) + w k))) := by
      rw [← tsum_mul_left]
      have hW_inv_sym : ∀ i j, W⁻¹ i j = W⁻¹ j i := fun i j => by
        have := congr_fun (congr_fun (neg_inv_mem_siegel hW).1 i) j
        simp only [Matrix.transpose_apply, Matrix.neg_apply, neg_inj] at this
        exact this.symm
      refine tsum_congr fun m₀ => ?_
      dsimp only [F]
      rw [tsum_mul_left]
      change Complex.exp _ * thetaShift W _ = _
      set v' : Fin m → ℂ := fun i => w' i - (Z 0 0)⁻¹ * ((m₀ : ℂ) + w 0) * u i
      rw [hihW v']
      have hpull : ∀ x y z : ℂ, x * (c₁ * y * z) = c₁ * (x * (y * z)) :=
        fun _ _ _ => by ring
      rw [hpull]; congr 1
      dsimp only [thetaShift, thetaShiftTerm]
      rw [← tsum_mul_right, ← tsum_mul_left]
      refine tsum_congr fun m' => ?_
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      have hbil : dotProduct (W⁻¹.mulVec v') (fun i => (m' i : ℂ)) =
          dotProduct v' (W⁻¹.mulVec (fun i => (m' i : ℂ))) := by
        simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hW_inv_sym j i]; ring
      have hbil' : dotProduct (fun i => (m' i : ℂ)) (W⁻¹.mulVec v') =
          dotProduct v' (W⁻¹.mulVec (fun i => (m' i : ℂ))) :=
        (dotProduct_comm _ _).trans hbil
      have hq := hquad_inv (fun k => (e (m₀, m') k : ℂ) + w k)
      have hs : (fun i : Fin m =>
          (e (m₀, m') i.succ : ℂ) + w i.succ -
            (Z 0 0)⁻¹ * ((e (m₀, m') 0 : ℂ) + w 0) * Z i.succ 0) =
          (fun i : Fin m => (m' i : ℂ)) + v' := by
        ext i
        have he0 : e (m₀, m') 0 = m₀ := rfl
        have hes : e (m₀, m') i.succ = m' i := rfl
        simp only [Pi.add_apply, he0, hes, v', w', u]; ring
      have h0 : (e (m₀, m') 0 : ℂ) = (m₀ : ℂ) := rfl
      rw [hs, h0] at hq
      rw [hq, Matrix.neg_mulVec, dotProduct_neg, neg_dotProduct,
        Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hbil, hbil']
      ring
    rw [hstep2, ← mul_assoc]
    have hrhs_sum : Summable (fun k : Fin (m + 1) → ℤ =>
        Complex.exp (-(I * (Real.pi : ℂ)) *
          dotProduct (fun i => (k i : ℂ) + w i)
            (Z⁻¹.mulVec (fun i => (k i : ℂ) + w i)))) := by
      have hs := (summable_thetaShiftTerm (neg_inv_mem_siegel hZ) (-(Z⁻¹.mulVec w))).of_norm
      exact (hs.mul_right _).congr fun k => hrhs_term Z⁻¹ hinv_sym w k
    have hrhs_pair : Summable (fun p : ℤ × (Fin m → ℤ) =>
        Complex.exp (-(I * (Real.pi : ℂ)) *
          dotProduct (fun k => (e p k : ℂ) + w k)
            (Z⁻¹.mulVec (fun k => (e p k : ℂ) + w k)))) :=
      hrhs_sum.comp_injective e.injective
    let H : ℤ → (Fin m → ℤ) → ℂ := fun m₀ m' =>
      Complex.exp (-(I * (Real.pi : ℂ)) *
        dotProduct (fun k => (e (m₀, m') k : ℂ) + w k)
          (Z⁻¹.mulVec (fun k => (e (m₀, m') k : ℂ) + w k)))
    have hH : Summable (Function.uncurry H) := hrhs_pair
    have hprod_eq : (∑' m₀ : ℤ, ∑' m' : Fin m → ℤ, H m₀ m') =
        ∑' p : ℤ × (Fin m → ℤ), H p.1 p.2 :=
      (tsum_prod_of_summable hH).symm
    conv_rhs => rw [mul_assoc]
    congr 1
    change (∑' m₀ : ℤ, ∑' m' : Fin m → ℤ, H m₀ m') = _
    rw [hprod_eq]; simp only [H, Prod.mk.eta]
    have he_eq := e.tsum_eq (fun k : Fin (m + 1) → ℤ =>
      Complex.exp (-(I * (Real.pi : ℂ)) *
        dotProduct (fun i => (k i : ℂ) + w i)
          (Z⁻¹.mulVec (fun i => (k i : ℂ) + w i))))
    rw [he_eq]
    dsimp only [thetaShift]
    rw [← tsum_mul_right]
    exact tsum_congr fun k => (hrhs_term Z⁻¹ hinv_sym w k).symm

/-! ### Section 3. Igusa theta constants with even characteristics and T/U/S modularity -/

/-- Even theta characteristics `(a, b) ∈ {0, 1}^g × {0, 1}^g` with `∑ a_i b_i` even. -/
private abbrev EvenChar (g : ℕ) :=
  {c : (Fin g → Fin 2) × (Fin g → Fin 2) // Even (∑ i : Fin g, (c.1 i).1 * (c.2 i).1)}

/-- Summand of `ϑ_{a, b}(Z)` at `n ∈ ℤ^g`. -/
private noncomputable def thetaCharTerm {g : ℕ} (a b : Fin g → Fin 2)
    (Z : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) : ℂ :=
  let v : Fin g → ℂ := fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2
  Complex.exp (I * (Real.pi : ℂ) *
    (dotProduct v (Z.mulVec v) + dotProduct v (fun i => ((b i).1 : ℂ))))

/-- Theta constant with characteristic `(a, b) ∈ {0, 1}^g × {0, 1}^g`. -/
private noncomputable def thetaChar {g : ℕ} (a b : Fin g → Fin 2)
    (Z : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, thetaCharTerm a b Z n

private lemma thetaChar_eq_thetaShift {g : ℕ} (a b : Fin g → Fin 2)
    {Z : Matrix (Fin g) (Fin g) ℂ} (hZ : Z.IsSymm) :
    thetaChar a b Z =
      Complex.exp (I * (Real.pi : ℂ) *
        ((1 / 4 : ℂ) * dotProduct (fun i => ((a i).1 : ℂ))
            (Z.mulVec (fun i => ((a i).1 : ℂ))) +
          (1 / 2 : ℂ) * ∑ i : Fin g, ((a i).1 : ℂ) * ((b i).1 : ℂ))) *
        thetaShift Z (fun i =>
          (1 / 2 : ℂ) * (Z.mulVec (fun j => ((a j).1 : ℂ))) i +
            (1 / 2 : ℂ) * ((b i).1 : ℂ)) := by
  have hsym : ∀ i j, Z i j = Z j i := fun i j => by
    simpa [Matrix.transpose_apply] using (congr_fun (congr_fun hZ i) j).symm
  dsimp only [thetaChar, thetaShift]
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  dsimp only [thetaCharTerm, thetaShiftTerm]
  rw [← Complex.exp_add]; congr 1
  have hbil : dotProduct (fun i => (n i : ℂ)) (Z.mulVec (fun i => ((a i).1 : ℂ))) =
      dotProduct (Z.mulVec (fun i => ((a i).1 : ℂ))) (fun i => (n i : ℂ)) := dotProduct_comm _ _
  have hbil2 : (∑ i : Fin g, ∑ j : Fin g, (((a i).1 : ℂ) / 2) * (Z i j * (n j : ℂ))) =
      ∑ i : Fin g, ∑ j : Fin g, (1 / 2 : ℂ) * (Z i j * ((a j).1 : ℂ)) * (n i : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i]; ring
  have hbil1 : (∑ i : Fin g, ∑ j : Fin g, (n i : ℂ) * (Z i j * (((a j).1 : ℂ) / 2))) =
      ∑ i : Fin g, ∑ j : Fin g, (1 / 2 : ℂ) * (Z i j * ((a j).1 : ℂ)) * (n i : ℂ) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hbil3 : (∑ i : Fin g, ∑ j : Fin g, (((a i).1 : ℂ) / 2) * (Z i j * (((a j).1 : ℂ) / 2))) =
      (1 / 4 : ℂ) * ∑ i : Fin g, ∑ j : Fin g, ((a i).1 : ℂ) * (Z i j * ((a j).1 : ℂ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hlin1 : (∑ i : Fin g, (((a i).1 : ℂ) / 2) * ((b i).1 : ℂ)) =
      (1 / 2 : ℂ) * ∑ i : Fin g, ((a i).1 : ℂ) * ((b i).1 : ℂ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hlin2 : (∑ i : Fin g, (n i : ℂ) * ((b i).1 : ℂ)) =
      2 * ∑ i : Fin g, ((1 / 2 : ℂ) * ((b i).1 : ℂ)) * (n i : ℂ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hq_exp : dotProduct (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2)
      (Z.mulVec (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2)) =
      (∑ i : Fin g, (n i : ℂ) * ∑ j : Fin g, Z i j * (n j : ℂ)) +
        2 * (∑ i : Fin g, ∑ j : Fin g, (1 / 2 : ℂ) * (Z i j * ((a j).1 : ℂ)) * (n i : ℂ)) +
        (1 / 4 : ℂ) * (∑ i : Fin g, ∑ j : Fin g, ((a i).1 : ℂ) * (Z i j * ((a j).1 : ℂ))) := by
    simp only [dotProduct, mulVec, mul_add, add_mul, Finset.sum_add_distrib]
    have hb1 : (∑ i : Fin g, (n i : ℂ) * ∑ j : Fin g, Z i j * (((a j).1 : ℂ) / 2)) =
        ∑ i : Fin g, ∑ j : Fin g, (1 / 2 : ℂ) * (Z i j * ((a j).1 : ℂ)) * (n i : ℂ) := by
      simp_rw [Finset.mul_sum]; exact hbil1
    have hb2 : (∑ i : Fin g, ((a i).1 : ℂ) / 2 * ∑ j : Fin g, Z i j * (n j : ℂ)) =
        ∑ i : Fin g, ∑ j : Fin g, (1 / 2 : ℂ) * (Z i j * ((a j).1 : ℂ)) * (n i : ℂ) := by
      simp_rw [Finset.mul_sum]; exact hbil2
    have hb3 : (∑ i : Fin g, ((a i).1 : ℂ) / 2 * ∑ j : Fin g, Z i j * (((a j).1 : ℂ) / 2)) =
        (1 / 4 : ℂ) * ∑ i : Fin g, ∑ j : Fin g, ((a i).1 : ℂ) * (Z i j * ((a j).1 : ℂ)) := by
      rw [← hbil3]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hb1, hb2, hb3]; ring
  have hl_exp : dotProduct (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2) (fun i => ((b i).1 : ℂ)) =
      2 * (∑ i : Fin g, (1 / 2 : ℂ) * ((b i).1 : ℂ) * (n i : ℂ)) +
        (1 / 2 : ℂ) * (∑ i : Fin g, ((a i).1 : ℂ) * ((b i).1 : ℂ)) := by
    simp only [dotProduct, add_mul, Finset.sum_add_distrib]
    rw [hlin1, hlin2]
  have hsum_w : dotProduct (fun i => (1 / 2 : ℂ) * (Z.mulVec (fun j => ((a j).1 : ℂ))) i +
      (1 / 2 : ℂ) * ((b i).1 : ℂ)) (fun i => (n i : ℂ)) =
      (∑ i : Fin g, ∑ j : Fin g, (1 / 2 : ℂ) * (Z i j * ((a j).1 : ℂ)) * (n i : ℂ)) +
        ∑ i : Fin g, (1 / 2 : ℂ) * ((b i).1 : ℂ) * (n i : ℂ) := by
    simp only [dotProduct, mulVec, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [hq_exp, hl_exp, hsum_w]
  have hqa : dotProduct (fun i => ((a i).1 : ℂ)) (Z.mulVec (fun i => ((a i).1 : ℂ))) =
      ∑ i : Fin g, ∑ j : Fin g, ((a i).1 : ℂ) * (Z i j * ((a j).1 : ℂ)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  have hqn : dotProduct (fun i => (n i : ℂ)) (Z.mulVec (fun i => (n i : ℂ))) =
      ∑ i : Fin g, (n i : ℂ) * ∑ j : Fin g, Z i j * (n j : ℂ) := rfl
  rw [hqa, hqn]; ring

private lemma summable_thetaCharTerm {g : ℕ} (a b : Fin g → Fin 2)
    {Z : Matrix (Fin g) (Fin g) ℂ} (hZ : Z ∈ SiegelUpperHalfSpace g) :
    Summable (fun n : Fin g → ℤ => ‖thetaCharTerm a b Z n‖) := by
  have hsym : ∀ i j, Z i j = Z j i := fun i j => by
    simpa [Matrix.transpose_apply] using (congr_fun (congr_fun hZ.1 i) j).symm
  let w : Fin g → ℂ := fun i =>
    (1 / 2 : ℂ) * (Z.mulVec (fun j => ((a j).1 : ℂ))) i + (1 / 2 : ℂ) * ((b i).1 : ℂ)
  let c0 : ℂ := Complex.exp (I * (Real.pi : ℂ) *
    ((1 / 4 : ℂ) * dotProduct (fun i => ((a i).1 : ℂ)) (Z.mulVec (fun i => ((a i).1 : ℂ))) +
      (1 / 2 : ℂ) * ∑ i : Fin g, ((a i).1 : ℂ) * ((b i).1 : ℂ)))
  refine ((summable_thetaShiftTerm hZ w).mul_left ‖c0‖).congr fun n => ?_
  rw [← norm_mul]; congr 1
  dsimp only [c0, w, thetaShiftTerm, thetaCharTerm]
  rw [← Complex.exp_add]; congr 1
  have hbil2 : (∑ i : Fin g, ∑ j : Fin g, (((a i).1 : ℂ) / 2) * (Z i j * (n j : ℂ))) =
      ∑ i : Fin g, ∑ j : Fin g, (1 / 2 : ℂ) * (Z i j * ((a j).1 : ℂ)) * (n i : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i]; ring
  have hbil1 : (∑ i : Fin g, ∑ j : Fin g, (n i : ℂ) * (Z i j * (((a j).1 : ℂ) / 2))) =
      ∑ i : Fin g, ∑ j : Fin g, (1 / 2 : ℂ) * (Z i j * ((a j).1 : ℂ)) * (n i : ℂ) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hbil3 : (∑ i : Fin g, ∑ j : Fin g, (((a i).1 : ℂ) / 2) * (Z i j * (((a j).1 : ℂ) / 2))) =
      (1 / 4 : ℂ) * ∑ i : Fin g, ∑ j : Fin g, ((a i).1 : ℂ) * (Z i j * ((a j).1 : ℂ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hlin1 : (∑ i : Fin g, (((a i).1 : ℂ) / 2) * ((b i).1 : ℂ)) =
      (1 / 2 : ℂ) * ∑ i : Fin g, ((a i).1 : ℂ) * ((b i).1 : ℂ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hlin2 : (∑ i : Fin g, (n i : ℂ) * ((b i).1 : ℂ)) =
      2 * ∑ i : Fin g, ((1 / 2 : ℂ) * ((b i).1 : ℂ)) * (n i : ℂ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hq_exp : dotProduct (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2)
      (Z.mulVec (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2)) =
      (∑ i : Fin g, (n i : ℂ) * ∑ j : Fin g, Z i j * (n j : ℂ)) +
        2 * (∑ i : Fin g, ∑ j : Fin g, (1 / 2 : ℂ) * (Z i j * ((a j).1 : ℂ)) * (n i : ℂ)) +
        (1 / 4 : ℂ) * (∑ i : Fin g, ∑ j : Fin g, ((a i).1 : ℂ) * (Z i j * ((a j).1 : ℂ))) := by
    simp only [dotProduct, mulVec, mul_add, add_mul, Finset.sum_add_distrib]
    have hb1 : (∑ i : Fin g, (n i : ℂ) * ∑ j : Fin g, Z i j * (((a j).1 : ℂ) / 2)) =
        ∑ i : Fin g, ∑ j : Fin g, (1 / 2 : ℂ) * (Z i j * ((a j).1 : ℂ)) * (n i : ℂ) := by
      simp_rw [Finset.mul_sum]; exact hbil1
    have hb2 : (∑ i : Fin g, ((a i).1 : ℂ) / 2 * ∑ j : Fin g, Z i j * (n j : ℂ)) =
        ∑ i : Fin g, ∑ j : Fin g, (1 / 2 : ℂ) * (Z i j * ((a j).1 : ℂ)) * (n i : ℂ) := by
      simp_rw [Finset.mul_sum]; exact hbil2
    have hb3 : (∑ i : Fin g, ((a i).1 : ℂ) / 2 * ∑ j : Fin g, Z i j * (((a j).1 : ℂ) / 2)) =
        (1 / 4 : ℂ) * ∑ i : Fin g, ∑ j : Fin g, ((a i).1 : ℂ) * (Z i j * ((a j).1 : ℂ)) := by
      rw [← hbil3]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hb1, hb2, hb3]; ring
  have hl_exp : dotProduct (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2) (fun i => ((b i).1 : ℂ)) =
      2 * (∑ i : Fin g, (1 / 2 : ℂ) * ((b i).1 : ℂ) * (n i : ℂ)) +
        (1 / 2 : ℂ) * (∑ i : Fin g, ((a i).1 : ℂ) * ((b i).1 : ℂ)) := by
    simp only [dotProduct, add_mul, Finset.sum_add_distrib]
    rw [hlin1, hlin2]
  have hsum_w : dotProduct (fun i => (1 / 2 : ℂ) * (Z.mulVec (fun j => ((a j).1 : ℂ))) i +
      (1 / 2 : ℂ) * ((b i).1 : ℂ)) (fun i => (n i : ℂ)) =
      (∑ i : Fin g, ∑ j : Fin g, (1 / 2 : ℂ) * (Z i j * ((a j).1 : ℂ)) * (n i : ℂ)) +
        ∑ i : Fin g, (1 / 2 : ℂ) * ((b i).1 : ℂ) * (n i : ℂ) := by
    simp only [dotProduct, mulVec, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [hq_exp, hl_exp, hsum_w]
  have hqa : dotProduct (fun i => ((a i).1 : ℂ)) (Z.mulVec (fun i => ((a i).1 : ℂ))) =
      ∑ i : Fin g, ∑ j : Fin g, ((a i).1 : ℂ) * (Z i j * ((a j).1 : ℂ)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  have hqn : dotProduct (fun i => (n i : ℂ)) (Z.mulVec (fun i => (n i : ℂ))) =
      ∑ i : Fin g, (n i : ℂ) * ∑ j : Fin g, Z i j * (n j : ℂ) := rfl
  rw [hqa, hqn]; ring

private lemma exp_i_pi_two_mul_int (m : ℤ) :
    Complex.exp (I * (Real.pi : ℂ) * (2 * (m : ℂ))) = 1 := by
  rw [show I * (Real.pi : ℂ) * (2 * (m : ℂ)) = (m : ℂ) * (2 * (Real.pi : ℂ) * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

private lemma exp_i_pi_div4_pow8 (m : ℤ) :
    Complex.exp (I * (Real.pi : ℂ) * ((m : ℂ) / 4)) ^ 8 = 1 := by
  rw [← Complex.exp_nat_mul]
  convert exp_i_pi_two_mul_int m using 2
  push_cast; ring

/-- S-transformation: `ϑ_{a, b}(-Z⁻¹)^8 = (det Z)^4 * ϑ_{b, a}(Z)^8` for all `Z ∈ ℍ_g`. -/
private lemma thetaChar_pow8_neg_inv {g : ℕ} (a b : Fin g → Fin 2)
    {Z : Matrix (Fin g) (Fin g) ℂ} (hZ : Z ∈ SiegelUpperHalfSpace g) :
    thetaChar a b (-Z⁻¹) ^ 8 = Z.det ^ 4 * thetaChar b a Z ^ 8 := by
  have hZdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp (isUnit_of_mem_siegel hZ)
  have hZdet_ne : Z.det ≠ 0 := det_ne_zero_of_mem_siegel hZ
  have hinv_sym : (-Z⁻¹).IsSymm := (neg_inv_mem_siegel hZ).1
  obtain ⟨c, hc2, hinv⟩ := thetaShift_inversion g hZ
  let va : Fin g → ℂ := fun i => ((a i).1 : ℂ)
  let vb : Fin g → ℂ := fun i => ((b i).1 : ℂ)
  let w : Fin g → ℂ := fun i => (1 / 2 : ℂ) * (Z.mulVec vb) i + (1 / 2 : ℂ) * va i
  have hZinv_w : Z⁻¹.mulVec w = fun i => (1 / 2 : ℂ) * vb i + (1 / 2 : ℂ) * (Z⁻¹.mulVec va) i := by
    have hw_eq : w = (1 / 2 : ℂ) • Z.mulVec vb + (1 / 2 : ℂ) • va := rfl
    rw [hw_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Z hZdet, Matrix.one_mulVec]
    rfl
  have hquad_w : dotProduct w (Z⁻¹.mulVec w) =
      (1 / 4 : ℂ) * dotProduct vb (Z.mulVec vb) +
        (1 / 2 : ℂ) * dotProduct va vb +
        (1 / 4 : ℂ) * dotProduct va (Z⁻¹.mulVec va) := by
    rw [hZinv_w]
    have h1 : dotProduct (Z.mulVec vb) (Z⁻¹.mulVec va) = dotProduct vb va := by
      have hs : Z.transpose = Z := hZ.1
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs,
        Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Z hZdet, Matrix.one_mulVec, dotProduct_comm]
    have h2 : dotProduct (Z.mulVec vb) vb = dotProduct vb (Z.mulVec vb) := dotProduct_comm _ _
    have h3 : dotProduct vb va = dotProduct va vb := dotProduct_comm _ _
    change dotProduct ((1 / 2 : ℂ) • Z.mulVec vb + (1 / 2 : ℂ) • va)
      ((1 / 2 : ℂ) • vb + (1 / 2 : ℂ) • Z⁻¹.mulVec va) = _
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      h1, h2, h3]
    ring
  have hshift_eq : thetaShift (-Z⁻¹) (-(Z⁻¹.mulVec w)) =
      thetaShift (-Z⁻¹) (fun i =>
        (1 / 2 : ℂ) * ((-Z⁻¹).mulVec va) i + (1 / 2 : ℂ) * vb i) := by
    dsimp only [thetaShift]
    refine tsum_congr fun m => ?_
    dsimp only [thetaShiftTerm]
    have hdiff : Complex.exp (I * (Real.pi : ℂ) *
        (2 * dotProduct (-(Z⁻¹.mulVec w)) (fun i => (m i : ℂ)))) =
        Complex.exp (I * (Real.pi : ℂ) *
          (2 * dotProduct (fun i => (1 / 2 : ℂ) * ((-Z⁻¹).mulVec va) i + (1 / 2 : ℂ) * vb i)
            (fun i => (m i : ℂ)))) := by
      have hfactor : I * (Real.pi : ℂ) * (2 * dotProduct (-(Z⁻¹.mulVec w)) (fun i => (m i : ℂ))) =
          I * (Real.pi : ℂ) *
            (2 * dotProduct (fun i => (1 / 2 : ℂ) * ((-Z⁻¹).mulVec va) i + (1 / 2 : ℂ) * vb i)
              (fun i => (m i : ℂ))) +
          I * (Real.pi : ℂ) * (2 * ((-(∑ i : Fin g, ((b i).1 : ℤ) * m i) : ℤ) : ℂ)) := by
        rw [hZinv_w]; push_cast
        rw [← mul_add]; congr 1
        simp only [dotProduct, Matrix.neg_mulVec, Pi.neg_apply, vb, mul_neg, Finset.mul_sum,
          ← Finset.sum_neg_distrib]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hfactor, Complex.exp_add, exp_i_pi_two_mul_int, mul_one]
    rw [mul_add, Complex.exp_add, hdiff, ← Complex.exp_add, ← mul_add]
  have hrel : thetaChar b a Z =
      c * Complex.exp (I * (Real.pi : ℂ) *
        ((-(2 * (∑ i : Fin g, ((a i).1 : ℤ) * ((b i).1 : ℤ)) : ℤ) : ℂ) / 4)) *
        thetaChar a b (-Z⁻¹) := by
    rw [thetaChar_eq_thetaShift b a hZ.1, hinv w, hshift_eq, hquad_w,
      thetaChar_eq_thetaShift a b hinv_sym]
    set S1 := thetaShift (-Z⁻¹) (fun i => (1 / 2 : ℂ) * ((-Z⁻¹).mulVec va) i + (1 / 2 : ℂ) * vb i)
    have hexp : Complex.exp (I * (Real.pi : ℂ) *
          ((1 / 4 : ℂ) * dotProduct vb (Z.mulVec vb) +
            (1 / 2 : ℂ) * ∑ i : Fin g, ((b i).1 : ℂ) * ((a i).1 : ℂ))) *
        Complex.exp (-(I * (Real.pi : ℂ)) *
          ((1 / 4 : ℂ) * dotProduct vb (Z.mulVec vb) + (1 / 2 : ℂ) * dotProduct va vb +
            (1 / 4 : ℂ) * dotProduct va (Z⁻¹.mulVec va))) =
        Complex.exp (I * (Real.pi : ℂ) *
          ((-(2 * (∑ i : Fin g, ((a i).1 : ℤ) * ((b i).1 : ℤ)) : ℤ) : ℂ) / 4)) *
        Complex.exp (I * (Real.pi : ℂ) *
          ((1 / 4 : ℂ) * dotProduct va ((-Z⁻¹).mulVec va) +
            (1 / 2 : ℂ) * ∑ i : Fin g, ((a i).1 : ℂ) * ((b i).1 : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      push_cast
      have hcomm : dotProduct vb va = ∑ i : Fin g, ((a i).1 : ℂ) * ((b i).1 : ℂ) :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hneg1 : dotProduct va ((-Z⁻¹).mulVec va) = -dotProduct va (Z⁻¹.mulVec va) := by
        rw [Matrix.neg_mulVec, dotProduct_neg]
      have hvb_eq : dotProduct vb va = ∑ i : Fin g, ((b i).1 : ℂ) * ((a i).1 : ℂ) := rfl
      have hcomm' : (∑ i : Fin g, ((b i).1 : ℂ) * ((a i).1 : ℂ)) =
          ∑ i : Fin g, ((a i).1 : ℂ) * ((b i).1 : ℂ) := hcomm
      have hneg1' : dotProduct (fun i => ((a i).1 : ℂ))
          ((-Z⁻¹).mulVec (fun i => ((a i).1 : ℂ))) = -dotProduct va (Z⁻¹.mulVec va) := hneg1
      dsimp only [va, vb] at hneg1' ⊢
      rw [hneg1']; dsimp only [dotProduct]
      rw [hcomm']; ring
    linear_combination c * S1 * hexp
  have hc8 : c ^ 8 = (Z.det ^ 4)⁻¹ := by
    have h1 : c ^ 8 = (c ^ 2) ^ 4 := by ring
    have hi4 : (-I) ^ 4 = (1 : ℂ) := by
      calc (-I) ^ 4 = (I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq]; norm_num
    rw [h1, hc2, inv_pow, mul_pow, ← pow_mul, mul_comm g 4, pow_mul, hi4, one_pow, one_mul]
  have hp8 := congrArg (fun z : ℂ => z ^ 8) hrel
  simp only [mul_pow] at hp8
  have hph8 : Complex.exp (I * (Real.pi : ℂ) *
      ((-(2 * (∑ i : Fin g, ((a i).1 : ℤ) * ((b i).1 : ℤ)) : ℤ) : ℂ) / 4)) ^ 8 = 1 := by
    simpa only [Int.cast_neg] using
      exp_i_pi_div4_pow8 (-(2 * ∑ i : Fin g, ((a i).1 : ℤ) * ((b i).1 : ℤ)))
  rw [hph8, mul_one, hc8] at hp8
  rw [hp8, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 hZdet_ne), one_mul]

/-- Reduction `ℤ → Fin 2` via `Int.emod · 2`. -/
private def mod2 (x : ℤ) : Fin 2 :=
  ⟨(x % 2).toNat, by
    have h0 : 0 ≤ x % 2 := Int.emod_nonneg x (by norm_num)
    have h1 : x % 2 < 2 := Int.emod_lt_of_pos x (by norm_num)
    omega⟩

private lemma mod2_val_int (x : ℤ) : ((mod2 x).1 : ℤ) = x % 2 :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by norm_num))

private lemma mod2_sub_even (x : ℤ) : ∃ m : ℤ, x = ((mod2 x).1 : ℤ) + 2 * m :=
  ⟨x / 2, by rw [mod2_val_int]; omega⟩

private lemma mod2_of_fin2 (u : Fin 2) : mod2 (u.1 : ℤ) = u := by
  ext; dsimp only [mod2]; fin_cases u <;> simp

private lemma mod2_add_even (x y : ℤ) (hy : 2 ∣ y) : mod2 (x + y) = mod2 x := by
  obtain ⟨k, rfl⟩ := hy
  ext; dsimp only [mod2]; rw [Int.add_mul_emod_self_left]

/-- For symmetric integer `S`, `xᵀ S x ≡ ∑ S_{ii} x_i (mod 2)`. -/
private lemma symm_quad_mod2 {g : ℕ} {S : Matrix (Fin g) (Fin g) ℤ} (hS : S.IsSymm)
    (x : Fin g → ℤ) :
    2 ∣ dotProduct x (S.mulVec x) - ∑ i : Fin g, S i i * x i := by
  have hsym : ∀ i j, S i j = S j i := fun i j => by
    simpa [Matrix.transpose_apply] using (congr_fun (congr_fun hS i) j).symm
  have hsplit : dotProduct x (S.mulVec x) - ∑ i : Fin g, S i i * x i =
      (∑ i : Fin g, S i i * (x i * (x i - 1))) +
        2 * ∑ i : Fin g, ∑ j ∈ Finset.univ.filter (fun j => i < j), S i j * x i * x j := by
    have hoff : (∑ i : Fin g, ∑ j : Fin g, S i j * x i * x j) =
        (∑ i : Fin g, S i i * (x i * x i)) +
          (∑ i : Fin g, ∑ j ∈ Finset.univ.filter (fun j => i < j), S i j * x i * x j) +
          (∑ i : Fin g, ∑ j ∈ Finset.univ.filter (fun j => j < i), S i j * x i * x j) := by
      simp only [add_assoc, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (∑ j : Fin g, S i j * x i * x j) =
          S i i * x i * x i + ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), S i j * x i * x j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.erase_eq]
        congr 2; ext j; simp
      have h2 : Finset.univ.filter (fun j : Fin g => j ≠ i) =
          Finset.univ.filter (fun j => i < j) ∪ Finset.univ.filter (fun j => j < i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
            true_and]; exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin g => i < j))
          (Finset.univ.filter (fun j : Fin g => j < i)) :=
        Finset.disjoint_filter.mpr fun j _ h1 h2 => lt_asymm h1 h2
      rw [h1, h2, Finset.sum_union hdisj]; ring
    have hpair : (∑ i : Fin g, ∑ j ∈ Finset.univ.filter (fun j => j < i), S i j * x i * x j) =
        ∑ i : Fin g, ∑ j ∈ Finset.univ.filter (fun j => i < j), S i j * x i * x j := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [hsym j i]; ring
      · rfl
    have hqd : dotProduct x (S.mulVec x) = ∑ i : Fin g, ∑ j : Fin g, S i j * x i * x j := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hdiag : (∑ i : Fin g, S i i * x i * x i) - (∑ i : Fin g, S i i * x i) =
        ∑ i : Fin g, S i i * (x i * (x i - 1)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    have hdiag' : (∑ i : Fin g, S i i * (x i * x i)) = ∑ i : Fin g, S i i * x i * x i :=
      Finset.sum_congr rfl fun i _ => by ring
    linarith
  rw [hsplit]
  refine dvd_add (Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right ?_ _) (dvd_mul_right 2 _)
  rcases Int.emod_two_eq_zero_or_one (x i) with h0 | h1
  · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h0) _
  · exact dvd_mul_of_dvd_right (by omega) _

/-- Permutation of `EvenChar g` induced by a symmetric translation `Z ↦ Z + S`. -/
private def tCharEquiv {g : ℕ} (S : Matrix (Fin g) (Fin g) ℤ) (hS : S.IsSymm) :
    EvenChar g ≃ EvenChar g := by
  let shift : (Fin g → Fin 2) × (Fin g → Fin 2) → (Fin g → Fin 2) × (Fin g → Fin 2) :=
    fun c => (c.1, fun i =>
      mod2 (((c.2 i).1 : ℤ) + (S.mulVec (fun j => ((c.1 j).1 : ℤ))) i + S i i))
  have heven : ∀ c : EvenChar g,
      Even (∑ i : Fin g, ((shift c.1).1 i).1 * ((shift c.1).2 i).1) := by
    intro c
    rw [← Int.even_coe_nat]; push_cast
    obtain ⟨k, hk⟩ := c.2
    have hck : (∑ i : Fin g, ((c.1.1 i).1 : ℤ) * ((c.1.2 i).1 : ℤ)) = 2 * (k : ℤ) := by
      exact_mod_cast (show (∑ i, (c.1.1 i).1 * (c.1.2 i).1) = 2 * k by omega)
    obtain ⟨q, hq⟩ := symm_quad_mod2 hS (fun j => ((c.1.1 j).1 : ℤ))
    have hdiff : 2 ∣ (∑ i : Fin g, ((c.1.1 i).1 : ℤ) * (((shift c.1).2 i).1 : ℤ)) -
        (∑ i : Fin g, ((c.1.1 i).1 : ℤ) *
          (((c.1.2 i).1 : ℤ) + (S.mulVec (fun j => ((c.1.1 j).1 : ℤ))) i + S i i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ => ?_
      rw [← mul_sub]; refine dvd_mul_of_dvd_right ?_ _
      obtain ⟨m, hm⟩ := mod2_sub_even
        (((c.1.2 i).1 : ℤ) + (S.mulVec (fun j => ((c.1.1 j).1 : ℤ))) i + S i i)
      exact ⟨-m, by dsimp only [shift]; linarith⟩
    obtain ⟨r, hr⟩ := hdiff
    refine even_iff_two_dvd.mpr ⟨k + q + r + ∑ i : Fin g, S i i * ((c.1.1 i).1 : ℤ), ?_⟩
    dsimp only [shift] at hr ⊢
    have hexp : (∑ i : Fin g, ((c.1.1 i).1 : ℤ) *
        (((c.1.2 i).1 : ℤ) + (S.mulVec (fun j => ((c.1.1 j).1 : ℤ))) i + S i i)) =
        (∑ i : Fin g, ((c.1.1 i).1 : ℤ) * ((c.1.2 i).1 : ℤ)) +
          dotProduct (fun j => ((c.1.1 j).1 : ℤ)) (S.mulVec (fun j => ((c.1.1 j).1 : ℤ))) +
          ∑ i : Fin g, S i i * ((c.1.1 i).1 : ℤ) := by
      simp only [dotProduct, mul_add, Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    linarith
  have hinv : ∀ c : (Fin g → Fin 2) × (Fin g → Fin 2), shift (shift c) = c := by
    intro ⟨a, b⟩; ext i
    · rfl
    · dsimp only [shift]
      obtain ⟨m, hm⟩ :=
          mod2_sub_even (((b i).1 : ℤ) + (S.mulVec (fun j => ((a j).1 : ℤ))) i + S i i)
      have harg : ((mod2 (((b i).1 : ℤ) + (S.mulVec (fun j => ((a j).1 : ℤ))) i + S i i)).1 : ℤ) +
          (S.mulVec (fun j => ((a j).1 : ℤ))) i + S i i =
          ((b i).1 : ℤ) + 2 * ((S.mulVec (fun j => ((a j).1 : ℤ))) i + S i i - m) := by linarith
      rw [show (mod2 ((mod2 (((b i).1 : ℤ) + (S.mulVec (fun j => ((a j).1 : ℤ))) i + S i i)).1 +
            (S.mulVec (fun j => ((a j).1 : ℤ))) i + S i i)).1 = (b i).1 from
        congrArg Fin.val (by rw [harg, mod2_add_even _ _ (dvd_mul_right 2 _), mod2_of_fin2])]
  exact
    { toFun := fun c => ⟨shift c.1, heven c⟩
      invFun := fun c => ⟨shift c.1, heven c⟩
      left_inv := fun c => Subtype.ext (hinv c.1)
      right_inv := fun c => Subtype.ext (hinv c.1) }

/-- T-transformation: `ϑ_c(Z + S)^8 = ϑ_{tCharEquiv S c}(Z)^8` for symmetric `S ∈ M_g(ℤ)`. -/
private lemma thetaChar_pow8_add_symm {g : ℕ} {S : Matrix (Fin g) (Fin g) ℤ} (hS : S.IsSymm)
    (c : EvenChar g) (Z : Matrix (Fin g) (Fin g) ℂ) :
    thetaChar c.1.1 c.1.2 (Z + S.map (Int.cast : ℤ → ℂ)) ^ 8 =
      thetaChar (tCharEquiv S hS c).1.1 (tCharEquiv S hS c).1.2 Z ^ 8 := by
  have hsym : ∀ i j, S i j = S j i := fun i j => by
    simpa [Matrix.transpose_apply] using (congr_fun (congr_fun hS i) j).symm
  let a := c.1.1
  let b := c.1.2
  let b' := (tCharEquiv S hS c).1.2
  let m : Fin g → ℤ := fun i =>
    (((b i).1 : ℤ) + (S.mulVec (fun j => ((a j).1 : ℤ))) i + S i i) / 2
  have hm : ∀ i : Fin g,
      ((b i).1 : ℤ) + (S.mulVec (fun j => ((a j).1 : ℤ))) i + S i i =
        ((b' i).1 : ℤ) + 2 * m i := fun i => by
    change _ = ((mod2 _).1 : ℤ) + 2 * (_ / 2)
    rw [mod2_val_int]; exact (Int.emod_add_mul_ediv _ 2).symm
  set q : ℤ := 4 * (∑ i : Fin g, ((a i).1 : ℤ) * m i) -
      2 * (∑ i : Fin g, S i i * ((a i).1 : ℤ)) -
      dotProduct (fun i => ((a i).1 : ℤ)) (S.mulVec (fun i => ((a i).1 : ℤ)))
  have hrel : thetaChar a b (Z + S.map (Int.cast : ℤ → ℂ)) =
      Complex.exp (I * (Real.pi : ℂ) * ((q : ℂ) / 4)) * thetaChar a b' Z := by
    dsimp only [thetaChar]; rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    dsimp only [thetaCharTerm]
    obtain ⟨k, hk⟩ := symm_quad_mod2 hS n
    have hstep : Complex.exp (I * (Real.pi : ℂ) *
        (dotProduct (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2)
            ((S.map (Int.cast : ℤ → ℂ)).mulVec (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2)) +
          dotProduct (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2) (fun i => ((b i).1 : ℂ)))) =
        Complex.exp (I * (Real.pi : ℂ) * ((q : ℂ) / 4)) *
          Complex.exp (I * (Real.pi : ℂ) *
            dotProduct (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2) (fun i => ((b' i).1 : ℂ))) *
          Complex.exp (I * (Real.pi : ℂ) *
            (2 * ((k + ∑ i : Fin g, n i * m i : ℤ) : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      have hquad : dotProduct (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2)
          ((S.map (Int.cast : ℤ → ℂ)).mulVec (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2)) =
          ((dotProduct n (S.mulVec n) : ℤ) : ℂ) +
            (∑ i : Fin g, (n i : ℂ) * (((S.mulVec (fun j => ((a j).1 : ℤ))) i : ℤ) : ℂ)) +
            (1 / 4 : ℂ) * ((dotProduct (fun i => ((a i).1 : ℤ))
              (S.mulVec (fun i => ((a i).1 : ℤ))) : ℤ) : ℂ) := by
        have hcross : (∑ i : Fin g, ∑ j : Fin g, ((a i).1 : ℂ) / 2 * ((S i j : ℂ) * (n j : ℂ))) =
            ∑ i : Fin g, ∑ j : Fin g,
                (1 / 2 : ℂ) * ((n i : ℂ) * ((S i j : ℂ) * ((a j).1 : ℂ))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hsym j i]; ring
        have hcross1 : (∑ i : Fin g, ∑ j : Fin g, (n i : ℂ) * ((S i j : ℂ) * (((a j).1 : ℂ) / 2))) =
            ∑ i : Fin g, ∑ j : Fin g, (1 / 2 : ℂ) * ((n i : ℂ) * ((S i j : ℂ) * ((a j).1 : ℂ))) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have hcross2 : (∑ i : Fin g, ∑ j : Fin g,
              ((a i).1 : ℂ) / 2 * ((S i j : ℂ) * (((a j).1 : ℂ) / 2))) =
            (1 / 4 : ℂ) * ∑ i : Fin g, ∑ j : Fin g,
              ((a i).1 : ℂ) * ((S i j : ℂ) * ((a j).1 : ℂ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        simp only [dotProduct, mulVec, Matrix.map_apply, add_mul, mul_add,
          Finset.sum_add_distrib]
        have hc0 : (∑ i : Fin g, ((a i).1 : ℂ) / 2 * ∑ j : Fin g, (S i j : ℂ) * (n j : ℂ)) =
            ∑ i : Fin g, ∑ j : Fin g,
                (1 / 2 : ℂ) * ((n i : ℂ) * ((S i j : ℂ) * ((a j).1 : ℂ))) := by
          simp_rw [Finset.mul_sum]; exact hcross
        have hc1' : (∑ i : Fin g, (n i : ℂ) * ∑ j : Fin g, (S i j : ℂ) * (((a j).1 : ℂ) / 2)) =
            ∑ i : Fin g, ∑ j : Fin g,
                (1 / 2 : ℂ) * ((n i : ℂ) * ((S i j : ℂ) * ((a j).1 : ℂ))) := by
          simp_rw [Finset.mul_sum]; exact hcross1
        have hc2' : (∑ i : Fin g, ((a i).1 : ℂ) / 2 * ∑ j : Fin g,
            (S i j : ℂ) * (((a j).1 : ℂ) / 2)) =
            (1 / 4 : ℂ) * ∑ i : Fin g, ((a i).1 : ℂ) * ∑ j : Fin g,
                (S i j : ℂ) * ((a j).1 : ℂ) := by
          have hl : (∑ i : Fin g, ((a i).1 : ℂ) / 2 * ∑ j : Fin g,
              (S i j : ℂ) * (((a j).1 : ℂ) / 2)) =
              ∑ i : Fin g, ∑ j : Fin g, ((a i).1 : ℂ) / 2 * ((S i j : ℂ) * (((a j).1 : ℂ) / 2)) :=
            Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
          rw [hl, hcross2]; congr 1
          exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        have hmid : (∑ i : Fin g, ∑ j : Fin g,
              (1 / 2 : ℂ) * ((n i : ℂ) * ((S i j : ℂ) * ((a j).1 : ℂ)))) +
            (∑ i : Fin g, ∑ j : Fin g,
              (1 / 2 : ℂ) * ((n i : ℂ) * ((S i j : ℂ) * ((a j).1 : ℂ)))) =
            ∑ i : Fin g, (n i : ℂ) * ∑ j : Fin g, (S i j : ℂ) * ((a j).1 : ℂ) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        have hma : (∑ i : Fin g, (n i : ℂ) * ∑ j : Fin g, (S i j : ℂ) * ((a j).1 : ℂ)) =
            ∑ i : Fin g, (n i : ℂ) * (((S.mulVec (fun j => ((a j).1 : ℤ))) i : ℤ) : ℂ) := by
          simp [mulVec, dotProduct]
        rw [hc0, hc1', hc2']; push_cast; linear_combination hmid
      have hnk : ((dotProduct n (S.mulVec n) : ℤ) : ℂ) =
          (∑ i : Fin g, (S i i : ℂ) * (n i : ℂ)) + 2 * (k : ℂ) := by
        have : dotProduct n (S.mulVec n) = (∑ i : Fin g, S i i * n i) + 2 * k := by linarith
        exact_mod_cast this
      have hbm : ∀ i : Fin g, ((b i).1 : ℂ) +
          (((S.mulVec (fun j => ((a j).1 : ℤ))) i : ℤ) : ℂ) + (S i i : ℂ) =
          ((b' i).1 : ℂ) + 2 * (m i : ℂ) := fun i => by exact_mod_cast hm i
      rw [hquad, hnk]
      have hlin : (∑ i : Fin g, (S i i : ℂ) * (n i : ℂ)) +
          (∑ i : Fin g, (n i : ℂ) * (((S.mulVec (fun j => ((a j).1 : ℤ))) i : ℤ) : ℂ)) +
          dotProduct (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2) (fun i => ((b i).1 : ℂ)) =
          dotProduct (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2) (fun i => ((b' i).1 : ℂ)) +
            2 * (∑ i : Fin g, (n i : ℂ) * (m i : ℂ)) +
            (∑ i : Fin g, ((a i).1 : ℂ) * (m i : ℂ)) -
            (1 / 2 : ℂ) * (∑ i : Fin g, (S i i : ℂ) * ((a i).1 : ℂ)) -
            (1 / 2 : ℂ) * ((dotProduct (fun i => ((a i).1 : ℤ))
              (S.mulVec (fun i => ((a i).1 : ℤ))) : ℤ) : ℂ) := by
        have hsum_bm : (∑ i : Fin g, ((n i : ℂ) + ((a i).1 : ℂ) / 2) *
            (((b i).1 : ℂ) + (((S.mulVec (fun j => ((a j).1 : ℤ))) i : ℤ) : ℂ) + (S i i : ℂ))) =
            ∑ i : Fin g, ((n i : ℂ) + ((a i).1 : ℂ) / 2) * (((b' i).1 : ℂ) + 2 * (m i : ℂ)) :=
          Finset.sum_congr rfl fun i _ => by rw [hbm i]
        dsimp only [dotProduct] at hsum_bm ⊢
        simp only [mul_add, add_mul, Finset.sum_add_distrib] at hsum_bm
        have hc1 : (∑ i : Fin g, (S i i : ℂ) * (n i : ℂ)) =
            ∑ i : Fin g, (n i : ℂ) * (S i i : ℂ) :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hc2 : (∑ i : Fin g, ((a i).1 : ℂ) / 2 * (S i i : ℂ)) =
            (1 / 2 : ℂ) * ∑ i : Fin g, (S i i : ℂ) * ((a i).1 : ℂ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        have hc3 : (∑ i : Fin g, ((a i).1 : ℂ) / 2 *
            (((S.mulVec (fun j => ((a j).1 : ℤ))) i : ℤ) : ℂ)) =
            (1 / 2 : ℂ) * ∑ i : Fin g, ((a i).1 : ℂ) *
              (((S.mulVec (fun j => ((a j).1 : ℤ))) i : ℤ) : ℂ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        have hc4 : (∑ i : Fin g, (n i : ℂ) * (2 * (m i : ℂ))) =
            2 * ∑ i : Fin g, (n i : ℂ) * (m i : ℂ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        have hc5 : (∑ i : Fin g, ((a i).1 : ℂ) / 2 * (2 * (m i : ℂ))) =
            ∑ i : Fin g, ((a i).1 : ℂ) * (m i : ℂ) :=
          Finset.sum_congr rfl fun i _ => by ring
        have hda : ((dotProduct (fun i => ((a i).1 : ℤ))
              (S.mulVec (fun i => ((a i).1 : ℤ))) : ℤ) : ℂ) =
            ∑ i : Fin g, ((a i).1 : ℂ) * (((S.mulVec (fun j => ((a j).1 : ℤ))) i : ℤ) : ℂ) := by
          simp [dotProduct]
        have hda' : (∑ i : Fin g, ((a i).1 : ℂ) *
              (((S.mulVec (fun j => ((a j).1 : ℤ))) i : ℤ) : ℂ)) =
            ((dotProduct (fun i => ((a i).1 : ℤ))
              (S.mulVec (fun i => ((a i).1 : ℤ))) : ℤ) : ℂ) := hda.symm
        rw [hda'] at hc3
        dsimp only [dotProduct] at hc3 ⊢
        simp only [add_mul, Finset.sum_add_distrib]
        linear_combination hsum_bm + hc1 - hc2 - hc3 + hc4 + hc5
      have hsub_eq : I * (Real.pi : ℂ) *
          ((∑ i : Fin g, (S i i : ℂ) * (n i : ℂ) + 2 * (k : ℂ) +
              (∑ i : Fin g, (n i : ℂ) * (((S.mulVec (fun j => ((a j).1 : ℤ))) i : ℤ) : ℂ)) +
              (1 / 4 : ℂ) * ((dotProduct (fun i => ((a i).1 : ℤ))
                (S.mulVec (fun i => ((a i).1 : ℤ))) : ℤ) : ℂ)) +
            dotProduct (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2) (fun i => ((b i).1 : ℂ))) =
          I * (Real.pi : ℂ) *
            (dotProduct (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2) (fun i => ((b' i).1 : ℂ)) +
              (q : ℂ) / 4 + 2 * ((k + ∑ i : Fin g, n i * m i : ℤ) : ℂ)) := by
        dsimp only [q]; push_cast; linear_combination I * (Real.pi : ℂ) * hlin
      rw [hsub_eq]; ring
    rw [exp_i_pi_two_mul_int, mul_one] at hstep
    rw [Matrix.add_mulVec, dotProduct_add, add_assoc, mul_add, Complex.exp_add, hstep]
    simp only [← Complex.exp_add]; congr 1; ring
  rw [hrel, mul_pow, exp_i_pi_div4_pow8, one_mul]; rfl

/-- Permutation of `EvenChar g` induced by `Z ↦ A Z Aᵀ` for `A, A' ∈ M_g(ℤ)` with `A * A' = 1`. -/
private def uCharMap {g : ℕ} (A A' : Matrix (Fin g) (Fin g) ℤ) (hAA' : A * A' = 1)
    (c : EvenChar g) : EvenChar g := by
  refine ⟨(fun i => mod2 ((A.transpose.mulVec (fun j => ((c.1.1 j).1 : ℤ))) i),
           fun i => mod2 ((A'.mulVec (fun j => ((c.1.2 j).1 : ℤ))) i)), ?_⟩
  rw [← Int.even_coe_nat]; push_cast
  let u : Fin g → ℤ := A.transpose.mulVec (fun j => ((c.1.1 j).1 : ℤ))
  let v : Fin g → ℤ := A'.mulVec (fun j => ((c.1.2 j).1 : ℤ))
  have hprod : dotProduct u v = ∑ i : Fin g, ((c.1.1 i).1 : ℤ) * ((c.1.2 i).1 : ℤ) := by
    dsimp only [u, v]
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose A, Matrix.vecMul_vecMul, hAA',
      Matrix.vecMul_one]; rfl
  have hdvd : 2 ∣ (∑ i : Fin g, ((mod2 (u i)).1 : ℤ) * ((mod2 (v i)).1 : ℤ)) - dotProduct u v := by
    dsimp only [dotProduct]; rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    obtain ⟨p, hp⟩ := mod2_sub_even (u i)
    obtain ⟨q, hq⟩ := mod2_sub_even (v i)
    refine ⟨-(((mod2 (u i)).1 : ℤ) * q + p * ((mod2 (v i)).1 : ℤ) + 2 * p * q), ?_⟩
    have hsub : ((mod2 (u i)).1 : ℤ) * ((mod2 (v i)).1 : ℤ) - u i * v i =
        ((mod2 (u i)).1 : ℤ) * ((mod2 (v i)).1 : ℤ) -
          (((mod2 (u i)).1 : ℤ) + 2 * p) * (((mod2 (v i)).1 : ℤ) + 2 * q) := by
      rw [← hp, ← hq]
    rw [hsub]; ring
  obtain ⟨r, hr⟩ := hdvd
  obtain ⟨k, hk⟩ := c.2
  have hck : (∑ i : Fin g, ((c.1.1 i).1 : ℤ) * ((c.1.2 i).1 : ℤ)) = 2 * (k : ℤ) := by
    exact_mod_cast (show (∑ i, (c.1.1 i).1 * (c.1.2 i).1) = 2 * k by omega)
  exact even_iff_two_dvd.mpr ⟨k + r, by linarith⟩

private def uCharEquiv {g : ℕ} (A A' : Matrix (Fin g) (Fin g) ℤ)
    (hAA' : A * A' = 1) (hA'A : A' * A = 1) : EvenChar g ≃ EvenChar g where
  toFun := uCharMap A A' hAA'
  invFun := uCharMap A' A hA'A
  left_inv c := by
    apply Subtype.ext; ext i
    · dsimp only [uCharMap]
      have h1 : 2 ∣ (A'.transpose.mulVec
          (fun j => ((mod2 ((A.transpose.mulVec (fun l => ((c.1.1 l).1 : ℤ))) j)).1 : ℤ))) i -
          ((c.1.1 i).1 : ℤ) := by
        have hid : (A'.transpose.mulVec (A.transpose.mulVec (fun l => ((c.1.1 l).1 : ℤ)))) i =
            ((c.1.1 i).1 : ℤ) := by
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hAA', Matrix.transpose_one,
            Matrix.one_mulVec]
        rw [← hid]; simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
        refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right ?_ _
        obtain ⟨m, hm⟩ := mod2_sub_even ((A.transpose.mulVec (fun l => ((c.1.1 l).1 : ℤ))) j)
        refine ⟨-m, ?_⟩
        have hval : ((mod2 ((A.transpose.mulVec (fun l => ((c.1.1 l).1 : ℤ))) j)).1 : ℤ) -
            ((A.transpose.mulVec (fun l => ((c.1.1 l).1 : ℤ))) j) = 2 * -m := by linarith
        exact hval
      obtain ⟨m, hm⟩ := h1
      exact congrArg Fin.val (by
        rw [show (A'.transpose.mulVec _) i = ((c.1.1 i).1 : ℤ) + 2 * m by linarith,
          mod2_add_even _ _ (dvd_mul_right 2 _), mod2_of_fin2])
    · dsimp only [uCharMap]
      have h1 : 2 ∣ (A.mulVec
          (fun j => ((mod2 ((A'.mulVec (fun l => ((c.1.2 l).1 : ℤ))) j)).1 : ℤ))) i -
          ((c.1.2 i).1 : ℤ) := by
        have hid : (A.mulVec (A'.mulVec (fun l => ((c.1.2 l).1 : ℤ)))) i = ((c.1.2 i).1 : ℤ) := by
          rw [Matrix.mulVec_mulVec, hAA', Matrix.one_mulVec]
        rw [← hid]; simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
        refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right ?_ _
        obtain ⟨m, hm⟩ := mod2_sub_even ((A'.mulVec (fun l => ((c.1.2 l).1 : ℤ))) j)
        refine ⟨-m, ?_⟩
        have hval : ((mod2 ((A'.mulVec (fun l => ((c.1.2 l).1 : ℤ))) j)).1 : ℤ) -
            ((A'.mulVec (fun l => ((c.1.2 l).1 : ℤ))) j) = 2 * -m := by linarith
        exact hval
      obtain ⟨m, hm⟩ := h1
      exact congrArg Fin.val (by
        rw [show (A.mulVec _) i = ((c.1.2 i).1 : ℤ) + 2 * m by linarith,
          mod2_add_even _ _ (dvd_mul_right 2 _), mod2_of_fin2])
  right_inv c := by
    apply Subtype.ext; ext i
    · dsimp only [uCharMap]
      have h1 : 2 ∣ (A.transpose.mulVec
          (fun j => ((mod2 ((A'.transpose.mulVec (fun l => ((c.1.1 l).1 : ℤ))) j)).1 : ℤ))) i -
          ((c.1.1 i).1 : ℤ) := by
        have hid : (A.transpose.mulVec (A'.transpose.mulVec (fun l => ((c.1.1 l).1 : ℤ)))) i =
            ((c.1.1 i).1 : ℤ) := by
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hA'A, Matrix.transpose_one,
            Matrix.one_mulVec]
        rw [← hid]; simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
        refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right ?_ _
        obtain ⟨m, hm⟩ := mod2_sub_even ((A'.transpose.mulVec (fun l => ((c.1.1 l).1 : ℤ))) j)
        refine ⟨-m, ?_⟩
        have hval : ((mod2 ((A'.transpose.mulVec (fun l => ((c.1.1 l).1 : ℤ))) j)).1 : ℤ) -
            ((A'.transpose.mulVec (fun l => ((c.1.1 l).1 : ℤ))) j) = 2 * -m := by linarith
        exact hval
      obtain ⟨m, hm⟩ := h1
      exact congrArg Fin.val (by
        rw [show (A.transpose.mulVec _) i = ((c.1.1 i).1 : ℤ) + 2 * m by linarith,
          mod2_add_even _ _ (dvd_mul_right 2 _), mod2_of_fin2])
    · dsimp only [uCharMap]
      have h1 : 2 ∣ (A'.mulVec
          (fun j => ((mod2 ((A.mulVec (fun l => ((c.1.2 l).1 : ℤ))) j)).1 : ℤ))) i -
          ((c.1.2 i).1 : ℤ) := by
        have hid : (A'.mulVec (A.mulVec (fun l => ((c.1.2 l).1 : ℤ)))) i = ((c.1.2 i).1 : ℤ) := by
          rw [Matrix.mulVec_mulVec, hA'A, Matrix.one_mulVec]
        rw [← hid]; simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
        refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right ?_ _
        obtain ⟨m, hm⟩ := mod2_sub_even ((A.mulVec (fun l => ((c.1.2 l).1 : ℤ))) j)
        refine ⟨-m, ?_⟩
        have hval : ((mod2 ((A.mulVec (fun l => ((c.1.2 l).1 : ℤ))) j)).1 : ℤ) -
            ((A.mulVec (fun l => ((c.1.2 l).1 : ℤ))) j) = 2 * -m := by linarith
        exact hval
      obtain ⟨m, hm⟩ := h1
      exact congrArg Fin.val (by
        rw [show (A'.mulVec _) i = ((c.1.2 i).1 : ℤ) + 2 * m by linarith,
          mod2_add_even _ _ (dvd_mul_right 2 _), mod2_of_fin2])

/-- U-transformation: `ϑ_c(A Z Aᵀ)^8 = ϑ_{uCharEquiv A A' c}(Z)^8` for `A ∈ GL_g(ℤ)`. -/
private lemma thetaChar_pow8_conj {g : ℕ} {A A' : Matrix (Fin g) (Fin g) ℤ}
    (hAA' : A * A' = 1) (hA'A : A' * A = 1) (c : EvenChar g)
    (Z : Matrix (Fin g) (Fin g) ℂ) :
    thetaChar c.1.1 c.1.2
        (A.map (Int.cast : ℤ → ℂ) * Z * A.transpose.map (Int.cast : ℤ → ℂ)) ^ 8 =
      thetaChar (uCharEquiv A A' hAA' hA'A c).1.1 (uCharEquiv A A' hAA' hA'A c).1.2 Z ^ 8 := by
  let a := c.1.1; let b := c.1.2
  let a' := (uCharEquiv A A' hAA' hA'A c).1.1
  let b' := (uCharEquiv A A' hAA' hA'A c).1.2
  let p : Fin g → ℤ := fun i => ((A.transpose.mulVec (fun j => ((a j).1 : ℤ))) i) / 2
  let q : Fin g → ℤ := fun i => ((A'.mulVec (fun j => ((b j).1 : ℤ))) i) / 2
  have hp : ∀ i, (A.transpose.mulVec (fun j => ((a j).1 : ℤ))) i = ((a' i).1 : ℤ) + 2 * p i := by
    intro i; change _ = ((mod2 _).1 : ℤ) + 2 * (_ / 2)
    rw [mod2_val_int]; exact (Int.emod_add_mul_ediv _ 2).symm
  have hq : ∀ i, (A'.mulVec (fun j => ((b j).1 : ℤ))) i = ((b' i).1 : ℤ) + 2 * q i := by
    intro i; change _ = ((mod2 _).1 : ℤ) + 2 * (_ / 2)
    rw [mod2_val_int]; exact (Int.emod_add_mul_ediv _ 2).symm
  let e : (Fin g → ℤ) ≃ (Fin g → ℤ) :=
    { toFun := fun m => A'.transpose.mulVec (m - p)
      invFun := fun n => A.transpose.mulVec n + p
      left_inv := fun m => by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hA'A, Matrix.transpose_one,
          Matrix.one_mulVec, sub_add_cancel]
      right_inv := fun n => by
        dsimp only
        rw [add_sub_cancel_right, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hAA',
          Matrix.transpose_one, Matrix.one_mulVec] }
  set r : ℤ := 4 * ∑ i : Fin g, ((a' i).1 : ℤ) * q i
  have hrel : thetaChar a b
      (A.map (Int.cast : ℤ → ℂ) * Z * A.transpose.map (Int.cast : ℤ → ℂ)) =
      Complex.exp (I * (Real.pi : ℂ) * ((r : ℂ) / 4)) * thetaChar a' b' Z := by
    dsimp only [thetaChar]; rw [← e.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    dsimp only [thetaCharTerm]
    have hAt : ∀ i : Fin g,
        ((A.transpose.map (Int.cast : ℤ → ℂ)).mulVec
          (fun j => (e m j : ℂ) + ((a j).1 : ℂ) / 2)) i =
        (m i : ℂ) + ((a' i).1 : ℂ) / 2 := by
      intro i
      have h1 : (A.transpose.mulVec (e m)) i = m i - p i := by
        have hv : A.transpose.mulVec (A'.transpose.mulVec (m - p)) = m - p := by
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hA'A, Matrix.transpose_one,
            Matrix.one_mulVec]
        exact congr_fun hv i
      have h1c : ((A.transpose.map (Int.cast : ℤ → ℂ)).mulVec (fun j => (e m j : ℂ))) i =
          (m i : ℂ) - (p i : ℂ) := by
        have h1' : (((A.transpose.mulVec (e m)) i : ℤ) : ℂ) = (m i : ℂ) - (p i : ℂ) := by
          exact_mod_cast h1
        rw [← h1']; simp [mulVec, dotProduct]
      have h2c : ((A.transpose.map (Int.cast : ℤ → ℂ)).mulVec (fun j => ((a j).1 : ℂ) / 2)) i =
          (((a' i).1 : ℂ) + 2 * (p i : ℂ)) / 2 := by
        have hpi : (((A.transpose.mulVec (fun j => ((a j).1 : ℤ))) i : ℤ) : ℂ) =
            ((a' i).1 : ℂ) + 2 * (p i : ℂ) := by exact_mod_cast hp i
        rw [← hpi]; simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
      have hadd : ((A.transpose.map (Int.cast : ℤ → ℂ)).mulVec
          (fun j => (e m j : ℂ) + ((a j).1 : ℂ) / 2)) i =
          ((A.transpose.map (Int.cast : ℤ → ℂ)).mulVec (fun j => (e m j : ℂ))) i +
            ((A.transpose.map (Int.cast : ℤ → ℂ)).mulVec (fun j => ((a j).1 : ℂ) / 2)) i :=
        congr_fun (Matrix.mulVec_add (A.transpose.map (Int.cast : ℤ → ℂ))
          (fun j => (e m j : ℂ)) (fun j => ((a j).1 : ℂ) / 2)) i
      rw [hadd, h1c, h2c]; ring
    have hquad : dotProduct (fun j => (e m j : ℂ) + ((a j).1 : ℂ) / 2)
        ((A.map (Int.cast : ℤ → ℂ) * Z * A.transpose.map (Int.cast : ℤ → ℂ)).mulVec
          (fun j => (e m j : ℂ) + ((a j).1 : ℂ) / 2)) =
        dotProduct (fun i => (m i : ℂ) + ((a' i).1 : ℂ) / 2)
          (Z.mulVec (fun i => (m i : ℂ) + ((a' i).1 : ℂ) / 2)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        show Matrix.vecMul (fun j => (e m j : ℂ) + ((a j).1 : ℂ) / 2)
          (A.map (Int.cast : ℤ → ℂ)) =
          (A.transpose.map (Int.cast : ℤ → ℂ)).mulVec
            (fun j => (e m j : ℂ) + ((a j).1 : ℂ) / 2) by
          rw [Matrix.transpose_map, Matrix.mulVec_transpose],
        ← Matrix.mulVec_mulVec, funext hAt]
    have hlin : dotProduct (fun j => (e m j : ℂ) + ((a j).1 : ℂ) / 2)
          (fun j => ((b j).1 : ℂ)) =
        dotProduct (fun i => (m i : ℂ) + ((a' i).1 : ℂ) / 2) (fun i => ((b' i).1 : ℂ)) +
          ((r : ℂ) / 4) + 2 * ((∑ i : Fin g, m i * q i : ℤ) : ℂ) := by
      have hb_eq : (fun j => ((b j).1 : ℂ)) =
          (A.map (Int.cast : ℤ → ℂ)).mulVec (fun i => ((b' i).1 : ℂ) + 2 * (q i : ℂ)) := by
        ext j
        have hbj : ((b j).1 : ℤ) = (A.mulVec (A'.mulVec (fun l => ((b l).1 : ℤ)))) j := by
          rw [Matrix.mulVec_mulVec, hAA', Matrix.one_mulVec]
        have hbc : ((b j).1 : ℂ) =
            (((A.mulVec (fun i => ((b' i).1 : ℤ) + 2 * q i)) j : ℤ) : ℂ) := by
          rw [show (fun i => ((b' i).1 : ℤ) + 2 * q i) = A'.mulVec (fun l => ((b l).1 : ℤ))
            from funext fun i => (hq i).symm, ← hbj, Int.cast_natCast]
        rw [hbc]; simp [mulVec, dotProduct]
      rw [hb_eq, Matrix.dotProduct_mulVec,
        show Matrix.vecMul (fun j => (e m j : ℂ) + ((a j).1 : ℂ) / 2)
          (A.map (Int.cast : ℤ → ℂ)) =
          (A.transpose.map (Int.cast : ℤ → ℂ)).mulVec
            (fun j => (e m j : ℂ) + ((a j).1 : ℂ) / 2) by
          rw [Matrix.transpose_map, Matrix.mulVec_transpose],
        funext hAt]
      have hr4 : (r : ℂ) / 4 = ∑ i : Fin g, ((a' i).1 : ℂ) * (q i : ℂ) := by
        dsimp only [r]; push_cast; ring
      have hmq : ((∑ i : Fin g, m i * q i : ℤ) : ℂ) = ∑ i : Fin g, (m i : ℂ) * (q i : ℂ) := by
        push_cast; rfl
      rw [hr4, hmq]; dsimp only [dotProduct]
      simp only [add_mul, mul_add, Finset.sum_add_distrib]
      have hca : (∑ i : Fin g, ((a' i).1 : ℂ) / 2 * (2 * (q i : ℂ))) =
          ∑ i : Fin g, ((a' i).1 : ℂ) * (q i : ℂ) :=
        Finset.sum_congr rfl fun i _ => by ring
      have hcm : (∑ i : Fin g, (m i : ℂ) * (2 * (q i : ℂ))) =
          2 * ∑ i : Fin g, (m i : ℂ) * (q i : ℂ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hca, hcm]; ring
    rw [hquad, hlin]
    have hsplit : I * (Real.pi : ℂ) *
        (dotProduct (fun i => (m i : ℂ) + ((a' i).1 : ℂ) / 2)
            (Z.mulVec (fun i => (m i : ℂ) + ((a' i).1 : ℂ) / 2)) +
          (dotProduct (fun i => (m i : ℂ) + ((a' i).1 : ℂ) / 2) (fun i => ((b' i).1 : ℂ)) +
            (r : ℂ) / 4 + 2 * ((∑ i : Fin g, m i * q i : ℤ) : ℂ))) =
        (I * (Real.pi : ℂ) * ((r : ℂ) / 4) +
          I * (Real.pi : ℂ) *
            (dotProduct (fun i => (m i : ℂ) + ((a' i).1 : ℂ) / 2)
                (Z.mulVec (fun i => (m i : ℂ) + ((a' i).1 : ℂ) / 2)) +
              dotProduct (fun i => (m i : ℂ) + ((a' i).1 : ℂ) / 2)
                (fun i => ((b' i).1 : ℂ)))) +
        I * (Real.pi : ℂ) * (2 * ((∑ i : Fin g, m i * q i : ℤ) : ℂ)) := by ring
    rw [hsplit, Complex.exp_add, exp_i_pi_two_mul_int, mul_one, Complex.exp_add]
  rw [hrel, mul_pow, exp_i_pi_div4_pow8, one_mul]

/-! ### Section 4. Complex differentiability on `ℍ_g` -/

private abbrev UpperIdx (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}

private lemma symmOfUpper_isSymm {g : ℕ} (u : UpperIdx g → ℂ) : (symmOfUpper u).IsSymm := by
  ext i j
  dsimp only [Matrix.transpose_apply, symmOfUpper]
  by_cases hij : j ≤ i
  · by_cases hji : i ≤ j
    · have : i = j := le_antisymm hji hij; subst this; simp
    · rw [dif_pos hij, dif_neg hji]
  · have hji : i ≤ j := le_of_not_ge hij
    rw [dif_neg hij, dif_pos hji]

private lemma continuous_symmOfUpper_entry {g : ℕ} (i j : Fin g) :
    Continuous (fun u : UpperIdx g → ℂ => symmOfUpper u i j) := by
  dsimp only [symmOfUpper]
  by_cases h : i ≤ j
  · simp only [dif_pos h]; exact continuous_apply _
  · simp only [dif_neg h]; exact continuous_apply _

private lemma norm_symmOfUpper_entry_le {g : ℕ} (u : UpperIdx g → ℂ) (i j : Fin g) :
    ‖symmOfUpper u i j‖ ≤ ‖u‖ := by
  dsimp only [symmOfUpper]
  split_ifs with h <;> exact norm_le_pi_norm u _

/-- Continuous linear map `u ↦ symmOfUpper u i j`. -/
private noncomputable def symmEntryCLM {g : ℕ} (i j : Fin g) : (UpperIdx g → ℂ) →L[ℂ] ℂ :=
  if h : i ≤ j then ContinuousLinearMap.proj ⟨(i, j), h⟩
  else ContinuousLinearMap.proj ⟨(j, i), le_of_not_ge h⟩

private lemma symmEntryCLM_apply {g : ℕ} (i j : Fin g) (u : UpperIdx g → ℂ) :
    symmEntryCLM i j u = symmOfUpper u i j := by
  dsimp only [symmEntryCLM, symmOfUpper]
  split_ifs <;> rfl

/-- Openness of `{u | symmOfUpper u ∈ ℍ_g}` and local uniform coercivity on small balls. -/
private lemma exists_ball_coercive {g : ℕ} {u₀ : UpperIdx g → ℂ}
    (hu₀ : symmOfUpper u₀ ∈ SiegelUpperHalfSpace g) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      (∀ u ∈ Metric.ball u₀ δ, symmOfUpper u ∈ SiegelUpperHalfSpace g) ∧
      (∀ u ∈ Metric.ball u₀ δ, ∀ x : Fin g → ℝ,
        ε * (∑ i : Fin g, (x i) ^ 2) ≤
          dotProduct x (((symmOfUpper u).map Complex.im).mulVec x)) := by
  obtain ⟨ε₀, hε₀, hcoerc₀⟩ := posDef_coercive hu₀.2
  set δ : ℝ := ε₀ / (2 * ((g : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hcoerc : ∀ u ∈ Metric.ball u₀ δ, ∀ x : Fin g → ℝ,
      (ε₀ / 2) * (∑ i : Fin g, (x i) ^ 2) ≤
        dotProduct x (((symmOfUpper u).map Complex.im).mulVec x) := by
    intro u hu x
    have hdu : ‖u - u₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hu
    have hdiff : |dotProduct x (((symmOfUpper u).map Complex.im).mulVec x) -
        dotProduct x (((symmOfUpper u₀).map Complex.im).mulVec x)| ≤
        (ε₀ / 2) * (∑ i : Fin g, (x i) ^ 2) := by
      have hlin : dotProduct x (((symmOfUpper u).map Complex.im).mulVec x) -
          dotProduct x (((symmOfUpper u₀).map Complex.im).mulVec x) =
          ∑ i : Fin g, ∑ j : Fin g, (symmOfUpper (u - u₀) i j).im * (x i * x j) := by
        have hsub : ∀ i j, (symmOfUpper u i j).im - (symmOfUpper u₀ i j).im =
            (symmOfUpper (u - u₀) i j).im := fun i j => by
          rw [← symmEntryCLM_apply, ← symmEntryCLM_apply, ← symmEntryCLM_apply, map_sub,
            Complex.sub_im]
        simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [← hsub i j]; ring
      rw [hlin]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _) ?_
      have hterm : ∀ i j : Fin g,
          |(symmOfUpper (u - u₀) i j).im * (x i * x j)| ≤
            δ * (((x i) ^ 2 + (x j) ^ 2) / 2) := fun i j => by
        rw [abs_mul, abs_mul]
        have h1 : |(symmOfUpper (u - u₀) i j).im| ≤ δ :=
          le_trans (Complex.abs_im_le_norm _)
            (le_trans (norm_symmOfUpper_entry_le (u - u₀) i j) hdu.le)
        have h2 : |x i| * |x j| ≤ ((x i) ^ 2 + (x j) ^ 2) / 2 := by
          have := sq_nonneg (|x i| - |x j|)
          nlinarith [sq_abs (x i), sq_abs (x j)]
        exact mul_le_mul h1 h2 (by positivity) hδ.le
      refine le_trans (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => hterm i j) ?_
      have hsum_sq : (∑ i : Fin g, ∑ j : Fin g, δ * (((x i) ^ 2 + (x j) ^ 2) / 2)) =
          (δ * (g : ℝ)) * ∑ i : Fin g, (x i) ^ 2 := by
        simp only [← Finset.mul_sum, add_div, Finset.sum_add_distrib, ← Finset.sum_div,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hsum_sq]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have : δ * ((g : ℝ) + 1) = ε₀ / 2 := by dsimp only [δ]; field_simp
      linarith
    linarith [hcoerc₀ x, (abs_le.mp hdiff).1]
  refine ⟨δ, ε₀ / 2, hδ, half_pos hε₀, fun u hu => ⟨symmOfUpper_isSymm u, ?_⟩, hcoerc⟩
  have hh : ((symmOfUpper u).map Complex.im).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, Matrix.map_apply]
    exact congrArg Complex.im (congr_fun (congr_fun (symmOfUpper_isSymm u) i) j)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hh, fun x hx => ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hpos : 0 < ∑ i : Fin g, (x i) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (f := fun i => (x i) ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ i₀))
  exact lt_of_lt_of_le (mul_pos (half_pos hε₀) hpos) (hcoerc u hu x)

/-- Every `thetaChar a b ∘ symmOfUpper` is holomorphic on `{u | symmOfUpper u ∈ ℍ_g}`. -/
private lemma differentiableOn_thetaChar {g : ℕ} (a b : Fin g → Fin 2) :
    DifferentiableOn ℂ (fun u : UpperIdx g → ℂ => thetaChar a b (symmOfUpper u))
      {u | symmOfUpper u ∈ SiegelUpperHalfSpace g} := by
  intro u₀ hu₀
  obtain ⟨δ, ε, hδ, hε, _, hcoerc⟩ := exists_ball_coercive hu₀
  let L : (Fin g → ℤ) → (UpperIdx g → ℂ) →L[ℂ] ℂ := fun n =>
    ∑ i : Fin g, ∑ j : Fin g,
      (I * (Real.pi : ℂ) * (((n i : ℂ) + ((a i).1 : ℂ) / 2) *
        ((n j : ℂ) + ((a j).1 : ℂ) / 2))) • symmEntryCLM i j
  let fn : (Fin g → ℤ) → (UpperIdx g → ℂ) → ℂ := fun n u =>
    thetaCharTerm a b (symmOfUpper u) n
  let fn' : (Fin g → ℤ) → (UpperIdx g → ℂ) → (UpperIdx g → ℂ) →L[ℂ] ℂ := fun n u =>
    fn n u • L n
  have hderiv : ∀ n : Fin g → ℤ, ∀ u ∈ Metric.ball u₀ δ, HasFDerivAt (fn n) (fn' n u) u := by
    intro n u _
    have hlin : HasFDerivAt (fun y : UpperIdx g → ℂ =>
        I * (Real.pi : ℂ) *
          (dotProduct (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2)
              ((symmOfUpper y).mulVec (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2)) +
            dotProduct (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2)
              (fun i => ((b i).1 : ℂ)))) (L n) u := by
      have heq : (fun y : UpperIdx g → ℂ =>
          I * (Real.pi : ℂ) *
            (dotProduct (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2)
                ((symmOfUpper y).mulVec (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2)) +
              dotProduct (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2)
                (fun i => ((b i).1 : ℂ)))) =
          fun y => L n y + I * (Real.pi : ℂ) *
            dotProduct (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2)
              (fun i => ((b i).1 : ℂ)) := by
        ext y
        simp only [L, _root_.sum_apply, _root_.smul_apply,
          smul_eq_mul, symmEntryCLM_apply, dotProduct, mulVec, mul_add,
          Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [heq]
      exact (L n).hasFDerivAt.add_const _
    exact hlin.cexp
  have hL_norm : ∀ n : Fin g → ℤ,
      ‖L n‖ ≤ 2 * Real.pi * ((g : ℝ) + 1) ^ 2 * (1 + ∑ i : Fin g, (n i : ℝ) ^ 2) := by
    intro n
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    simp only [L, _root_.sum_apply, _root_.smul_apply,
      smul_eq_mul, symmEntryCLM_apply]
    have hv_le : ∀ i : Fin g, ‖(n i : ℂ) + ((a i).1 : ℂ) / 2‖ ≤ |(n i : ℝ)| + 1 := fun i => by
      have ha1 : (((a i).1 : ℝ) / 2) ≤ 1 := by
        have : (a i).1 ≤ 1 := by omega
        have : ((a i).1 : ℝ) ≤ 1 := by exact_mod_cast this
        linarith
      have hre : (n i : ℂ) + ((a i).1 : ℂ) / 2 = (((n i : ℝ) + ((a i).1 : ℝ) / 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hre, Complex.norm_real, Real.norm_eq_abs]
      refine le_trans (abs_add_le _ _) ?_
      have hann : (0 : ℝ) ≤ ((a i).1 : ℝ) / 2 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
      rw [abs_of_nonneg hann]; linarith
    calc ‖∑ i : Fin g, ∑ j : Fin g,
            I * (Real.pi : ℂ) * (((n i : ℂ) + ((a i).1 : ℂ) / 2) *
              ((n j : ℂ) + ((a j).1 : ℂ) / 2)) * symmOfUpper h i j‖
        ≤ ∑ i : Fin g, ∑ j : Fin g,
            Real.pi * (((|(n i : ℝ)| + 1) ^ 2 + (|(n j : ℝ)| + 1) ^ 2) / 2) * ‖h‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ =>
            le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_))
          rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_of_nonneg Real.pi_pos.le]
          have h1 : ‖(n i : ℂ) + ((a i).1 : ℂ) / 2‖ * ‖(n j : ℂ) + ((a j).1 : ℂ) / 2‖ ≤
              ((|(n i : ℝ)| + 1) ^ 2 + (|(n j : ℝ)| + 1) ^ 2) / 2 := by
            have hp := mul_le_mul (hv_le i) (hv_le j) (norm_nonneg _) (by positivity)
            nlinarith [sq_nonneg ((|(n i : ℝ)| + 1) - (|(n j : ℝ)| + 1))]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le)
            (norm_symmOfUpper_entry_le h i j) (norm_nonneg _) (by positivity)
      _ ≤ 2 * Real.pi * ((g : ℝ) + 1) ^ 2 * (1 + ∑ i : Fin g, (n i : ℝ) ^ 2) * ‖h‖ := by
          have hsq : ∀ i : Fin g, (|(n i : ℝ)| + 1) ^ 2 ≤ 2 * (n i : ℝ) ^ 2 + 2 := fun i => by
            nlinarith [sq_nonneg (|(n i : ℝ)| - 1), sq_abs (n i : ℝ)]
          have hsum1 : (∑ i : Fin g, (|(n i : ℝ)| + 1) ^ 2) ≤
              2 * (∑ i : Fin g, (n i : ℝ) ^ 2) + 2 * (g : ℝ) := by
            refine le_trans (Finset.sum_le_sum fun i _ => hsq i) ?_
            refine le_of_eq ?_
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]; ring
          have hcollapse : (∑ i : Fin g, ∑ j : Fin g,
              Real.pi * (((|(n i : ℝ)| + 1) ^ 2 + (|(n j : ℝ)| + 1) ^ 2) / 2) * ‖h‖) =
              Real.pi * (g : ℝ) * (∑ i : Fin g, (|(n i : ℝ)| + 1) ^ 2) * ‖h‖ := by
            simp only [← Finset.sum_mul, ← Finset.mul_sum, add_div, Finset.sum_add_distrib,
              ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          rw [hcollapse]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
          have hS0 : 0 ≤ ∑ i : Fin g, (n i : ℝ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
          have hg0 : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
          have hstep1 : Real.pi * (g : ℝ) * (∑ i : Fin g, (|(n i : ℝ)| + 1) ^ 2) ≤
              Real.pi * (g : ℝ) * (2 * (∑ i : Fin g, (n i : ℝ) ^ 2) + 2 * (g : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum1 (mul_nonneg Real.pi_pos.le hg0)
          have hstep2 : (g : ℝ) * (2 * (∑ i : Fin g, (n i : ℝ) ^ 2) + 2 * (g : ℝ)) ≤
              2 * ((g : ℝ) + 1) ^ 2 * (1 + ∑ i : Fin g, (n i : ℝ) ^ 2) := by
            nlinarith [mul_nonneg hg0 hS0, mul_nonneg (sq_nonneg (g : ℝ)) hS0]
          nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hstep2 Real.pi_pos.le]
  let maj : (Fin g → ℤ) → ℝ := fun n =>
    (2 * Real.pi * ((g : ℝ) + 1) ^ 2) *
      ((1 + ∑ i : Fin g, (n i : ℝ) ^ 2) *
        Real.exp (-(Real.pi * ε) * (∑ i : Fin g, (n i : ℝ) ^ 2) +
          (Real.pi * ε) * (∑ i : Fin g, |(n i : ℝ)|)))
  have hmaj_sum : Summable maj :=
    (summable_vec_sq_gaussian g (mul_pos Real.pi_pos hε) (Real.pi * ε)).mul_left _
  have hfn_norm : ∀ n : Fin g → ℤ, ∀ u ∈ Metric.ball u₀ δ,
      ‖fn n u‖ ≤ Real.exp (-(Real.pi * ε) * (∑ i : Fin g, (n i : ℝ) ^ 2) +
        (Real.pi * ε) * (∑ i : Fin g, |(n i : ℝ)|)) := by
    intro n u hu
    dsimp only [fn, thetaCharTerm]
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    let v : Fin g → ℝ := fun i => (n i : ℝ) + ((a i).1 : ℝ) / 2
    have hre : (I * (Real.pi : ℂ) *
        (dotProduct (fun i => (v i : ℂ)) ((symmOfUpper u).mulVec (fun i => (v i : ℂ))) +
          dotProduct (fun i => (v i : ℂ)) (fun i => ((b i).1 : ℂ)))).re =
        -Real.pi * dotProduct v (((symmOfUpper u).map Complex.im).mulVec v) := by
      simp [dotProduct, mulVec, Complex.re_sum, Complex.im_sum, Finset.mul_sum]
    have hv_cast : (fun i => (n i : ℂ) + ((a i).1 : ℂ) / 2) = fun i => (v i : ℂ) := by
      ext i; dsimp only [v]; push_cast; rfl
    rw [hv_cast, hre]
    have hc := mul_le_mul_of_nonneg_left (hcoerc u hu v) Real.pi_pos.le
    have hsq_lb : (∑ i : Fin g, (n i : ℝ) ^ 2) - (∑ i : Fin g, |(n i : ℝ)|) ≤
        ∑ i : Fin g, (v i) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp only [v]
      have ha0 : 0 ≤ ((a i).1 : ℝ) := Nat.cast_nonneg _
      have ha1 : ((a i).1 : ℝ) ≤ 1 := by exact_mod_cast (show (a i).1 ≤ 1 by omega)
      have hna : -|(n i : ℝ)| ≤ (n i : ℝ) * ((a i).1 : ℝ) := by
        have : |(n i : ℝ) * ((a i).1 : ℝ)| ≤ |(n i : ℝ)| := by
          rw [abs_mul, abs_of_nonneg ha0]; exact mul_le_of_le_one_right (abs_nonneg _) ha1
        linarith [neg_le_abs ((n i : ℝ) * ((a i).1 : ℝ))]
      nlinarith [sq_nonneg (((a i).1 : ℝ) / 2)]
    have hmul := mul_le_mul_of_nonneg_left hsq_lb (mul_nonneg Real.pi_pos.le hε.le)
    linarith
  have hfn'_le : ∀ n : Fin g → ℤ, ∀ u ∈ Metric.ball u₀ δ, ‖fn' n u‖ ≤ maj n := by
    intro n u hu
    dsimp only [fn', maj]
    rw [norm_smul]
    calc ‖fn n u‖ * ‖L n‖
        ≤ Real.exp (-(Real.pi * ε) * (∑ i, (n i : ℝ) ^ 2) +
              (Real.pi * ε) * (∑ i, |(n i : ℝ)|)) *
            (2 * Real.pi * ((g : ℝ) + 1) ^ 2 * (1 + ∑ i, (n i : ℝ) ^ 2)) :=
          mul_le_mul (hfn_norm n u hu) (hL_norm n) (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring
  have hfderiv := hasFDerivAt_tsum_of_isPreconnected hmaj_sum Metric.isOpen_ball
    (convex_ball u₀ δ).isPreconnected hderiv hfn'_le (Metric.mem_ball_self hδ)
    (summable_thetaCharTerm a b hu₀).of_norm (Metric.mem_ball_self hδ)
  exact hfderiv.differentiableAt.differentiableWithinAt

/-! ### Section 5. Symplectic cocycle and generation of `Sp_{2g}(ℤ)` -/

private lemma symplectic_blocks {g : ℕ} {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hM : M ∈ SiegelModularGroup g) :
    M.toBlocks₁₁.transpose * M.toBlocks₂₁ = M.toBlocks₂₁.transpose * M.toBlocks₁₁ ∧
      M.toBlocks₁₂.transpose * M.toBlocks₂₂ = M.toBlocks₂₂.transpose * M.toBlocks₁₂ ∧
      M.toBlocks₁₁.transpose * M.toBlocks₂₂ - M.toBlocks₂₁.transpose * M.toBlocks₁₂ = 1 := by
  have heq : M.transpose * symplecticJ g * M = symplecticJ g := hM
  rw [← Matrix.fromBlocks_toBlocks M] at heq
  simp only [symplecticJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
    Matrix.fromBlocks_inj] at heq
  rcases heq with ⟨h11, h12, _, h22⟩
  refine ⟨?_, ?_, ?_⟩
  · exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm, ← Matrix.neg_mul]; exact h11)
  · exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm, ← Matrix.neg_mul]; exact h22)
  · rw [sub_eq_add_neg, add_comm, ← Matrix.neg_mul]; exact h12

private def symplecticInv {g : ℕ} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  Matrix.fromBlocks M.toBlocks₂₂.transpose (-M.toBlocks₁₂.transpose)
    (-M.toBlocks₂₁.transpose) M.toBlocks₁₁.transpose

private lemma symplectic_inv_mul {g : ℕ} {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hM : M ∈ SiegelModularGroup g) :
    symplecticInv M * M = 1 ∧ M * symplecticInv M = 1 ∧
      symplecticInv M ∈ SiegelModularGroup g := by
  obtain ⟨h1, h2, h3⟩ := symplectic_blocks hM
  have hleft : symplecticInv M * M = 1 := by
    have h3t : M.toBlocks₂₂.transpose * M.toBlocks₁₁ -
        M.toBlocks₁₂.transpose * M.toBlocks₂₁ = 1 := by
      simpa [Matrix.transpose_sub, Matrix.transpose_mul] using congrArg Matrix.transpose h3
    have h12 : M.toBlocks₂₂.transpose * M.toBlocks₁₂ - M.toBlocks₁₂.transpose * M.toBlocks₂₂ = 0 :=
      sub_eq_zero.mpr h2.symm
    have h21 : -(M.toBlocks₂₁.transpose * M.toBlocks₁₁) + M.toBlocks₁₁.transpose * M.toBlocks₂₁ =
        0 := by
      rw [add_comm, ← sub_eq_add_neg, sub_eq_zero]; exact h1
    have h22 : -(M.toBlocks₂₁.transpose * M.toBlocks₁₂) + M.toBlocks₁₁.transpose * M.toBlocks₂₂ =
        1 := by
      rw [add_comm, ← sub_eq_add_neg]; exact h3
    dsimp only [symplecticInv]
    conv_lhs => arg 2; rw [← Matrix.fromBlocks_toBlocks M]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [Matrix.neg_mul, Matrix.fromBlocks_inj]
    exact ⟨by rwa [← sub_eq_add_neg], by rwa [← sub_eq_add_neg], h21, h22⟩
  have hright : M * symplecticInv M = 1 := mul_eq_one_comm.mp hleft
  have hmem : symplecticInv M ∈ SiegelModularGroup g := by
    change (symplecticInv M).transpose * symplecticJ g * symplecticInv M = symplecticJ g
    have hmul : (symplecticInv M).transpose * (M.transpose * symplecticJ g * M) *
        symplecticInv M = (symplecticInv M).transpose * symplecticJ g * symplecticInv M := by
      rw [hM]
    rw [← hmul]
    have hmt : (symplecticInv M).transpose * M.transpose = 1 := by
      rw [← Matrix.transpose_mul, hright, Matrix.transpose_one]
    calc (symplecticInv M).transpose * (M.transpose * symplecticJ g * M) * symplecticInv M
        = ((symplecticInv M).transpose * M.transpose) * symplecticJ g * (M * symplecticInv M) := by
          simp only [Matrix.mul_assoc]
      _ = symplecticJ g := by rw [hmt, hright, Matrix.one_mul, Matrix.mul_one]
  exact ⟨hleft, hright, hmem⟩

private lemma siegelModularGroup_one (g : ℕ) : (1 : Matrix _ _ ℤ) ∈ SiegelModularGroup g := by
  simp [SiegelModularGroup]

private lemma siegelModularGroup_mul {g : ℕ} {M₁ M₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h₁ : M₁ ∈ SiegelModularGroup g) (h₂ : M₂ ∈ SiegelModularGroup g) :
    M₁ * M₂ ∈ SiegelModularGroup g := by
  change (M₁ * M₂).transpose * symplecticJ g * (M₁ * M₂) = symplecticJ g
  have h1 : M₁.transpose * symplecticJ g * M₁ = symplecticJ g := h₁
  have h2 : M₂.transpose * symplecticJ g * M₂ = symplecticJ g := h₂
  rw [Matrix.transpose_mul]
  calc M₂.transpose * M₁.transpose * symplecticJ g * (M₁ * M₂)
      = M₂.transpose * (M₁.transpose * symplecticJ g * M₁) * M₂ := by simp only [Matrix.mul_assoc]
    _ = symplecticJ g := by rw [h1, h2]

/-- Action and cocycle properties of `SiegelModularGroup g` on `SiegelUpperHalfSpace g`. -/
private lemma siegelAct_mem_and_unit {g : ℕ} {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hM : M ∈ SiegelModularGroup g) {Z : Matrix (Fin g) (Fin g) ℂ}
    (hZ : Z ∈ SiegelUpperHalfSpace g) :
    IsUnit (siegelAut M Z) ∧ siegelAct M Z ∈ SiegelUpperHalfSpace g := by
  obtain ⟨h1, h2, h3⟩ := symplectic_blocks hM
  let A : Matrix (Fin g) (Fin g) ℂ := M.toBlocks₁₁.map (Int.cast : ℤ → ℂ)
  let B : Matrix (Fin g) (Fin g) ℂ := M.toBlocks₁₂.map (Int.cast : ℤ → ℂ)
  let C : Matrix (Fin g) (Fin g) ℂ := M.toBlocks₂₁.map (Int.cast : ℤ → ℂ)
  let D : Matrix (Fin g) (Fin g) ℂ := M.toBlocks₂₂.map (Int.cast : ℤ → ℂ)
  have h1c : A.transpose * C = C.transpose * A := by
    have := congrArg (Int.castRingHom ℂ).mapMatrix h1
    simp only [map_mul, RingHom.mapMatrix_apply, Matrix.transpose_map] at this
    exact this
  have h2c : B.transpose * D = D.transpose * B := by
    have := congrArg (Int.castRingHom ℂ).mapMatrix h2
    simp only [map_mul, RingHom.mapMatrix_apply, Matrix.transpose_map] at this
    exact this
  have h3c : A.transpose * D - C.transpose * B = 1 := by
    have := congrArg (Int.castRingHom ℂ).mapMatrix h3
    simp only [map_sub, map_mul, map_one, RingHom.mapMatrix_apply, Matrix.transpose_map] at this
    exact this
  have h3ct : D.transpose * A - B.transpose * C = 1 := by
    simpa [Matrix.transpose_sub, Matrix.transpose_mul] using congrArg Matrix.transpose h3c
  have hreal_conj : ∀ P : Matrix (Fin g) (Fin g) ℤ,
      (P.map (Int.cast : ℤ → ℂ)).conjTranspose = (P.map (Int.cast : ℤ → ℂ)).transpose := by
    intro P; ext i j; simp
  have hAc : A.conjTranspose = A.transpose := hreal_conj _
  have hBc : B.conjTranspose = B.transpose := hreal_conj _
  have hCc : C.conjTranspose = C.transpose := hreal_conj _
  have hDc : D.conjTranspose = D.transpose := hreal_conj _
  let W₁ : Matrix (Fin g) (Fin g) ℂ := A * Z + B
  let W₂ : Matrix (Fin g) (Fin g) ℂ := C * Z + D
  have hZt : Z.transpose = Z := hZ.1
  have hskew : W₂.conjTranspose * W₁ - W₁.conjTranspose * W₂ = Z - Z.conjTranspose := by
    simp only [W₁, W₂, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      hAc, hBc, hCc, hDc, Matrix.add_mul, Matrix.mul_add]
    have e1 : Z.conjTranspose * C.transpose * (A * Z) =
        Z.conjTranspose * A.transpose * (C * Z) := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc C.transpose, ← h1c, Matrix.mul_assoc]
    have e2 : D.transpose * B = B.transpose * D := h2c.symm
    have e3 : D.transpose * (A * Z) - B.transpose * (C * Z) = Z := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul, h3ct, Matrix.one_mul]
    have e4 : Z.conjTranspose * C.transpose * B - Z.conjTranspose * A.transpose * D =
        -Z.conjTranspose := by
      rw [Matrix.mul_assoc Z.conjTranspose, Matrix.mul_assoc Z.conjTranspose, ← Matrix.mul_sub,
        show C.transpose * B - A.transpose * D = -(A.transpose * D - C.transpose * B) by
          abel, h3c, Matrix.mul_neg, Matrix.mul_one]
    calc Z.conjTranspose * C.transpose * (A * Z) + D.transpose * (A * Z) +
          (Z.conjTranspose * C.transpose * B + D.transpose * B) -
          (Z.conjTranspose * A.transpose * (C * Z) + B.transpose * (C * Z) +
            (Z.conjTranspose * A.transpose * D + B.transpose * D))
        = (D.transpose * (A * Z) - B.transpose * (C * Z)) +
            (Z.conjTranspose * C.transpose * B - Z.conjTranspose * A.transpose * D) := by
          rw [e1, e2]; abel
      _ = Z - Z.conjTranspose := by rw [e3, e4, sub_eq_add_neg]
  have hZdiff : ∀ v : Fin g → ℂ,
      (dotProduct (star v) ((Z - Z.conjTranspose).mulVec v)).im =
        2 * (dotProduct (fun i => (v i).re) ((Z.map Complex.im).mulVec (fun i => (v i).re)) +
          dotProduct (fun i => (v i).im) ((Z.map Complex.im).mulVec (fun i => (v i).im))) := by
    intro v
    have hst : dotProduct (star v) (Z.conjTranspose.mulVec v) =
        (starRingEnd ℂ) (dotProduct (star v) (Z.mulVec v)) := by
      simp [dotProduct, mulVec, Matrix.conjTranspose_apply, map_sum, map_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [Matrix.sub_mulVec, dotProduct_sub, hst, Complex.sub_im, Complex.conj_im, sub_neg_eq_add,
      ← two_mul, im_hermitian_of_isSymm hZ.1 v]
  have hpos_v : ∀ v : Fin g → ℂ, v ≠ 0 →
      0 < (dotProduct (star v) ((Z - Z.conjTranspose).mulVec v)).im := by
    intro v hv
    rw [hZdiff v]
    have p1 : 0 ≤ dotProduct (fun i => (v i).re) ((Z.map Complex.im).mulVec (fun i => (v i).re)) :=
        by
      simpa using hZ.2.posSemidef.re_dotProduct_nonneg (fun i => (v i).re)
    have p2 : 0 ≤ dotProduct (fun i => (v i).im) ((Z.map Complex.im).mulVec (fun i => (v i).im)) :=
        by
      simpa using hZ.2.posSemidef.re_dotProduct_nonneg (fun i => (v i).im)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    rcases (show (v i₀).re ≠ 0 ∨ (v i₀).im ≠ 0 by
      by_contra h; rw [not_or, not_not, not_not] at h; exact hi₀ (Complex.ext h.1 h.2)) with hr | hi
    · have : 0 < dotProduct (fun i => (v i).re) ((Z.map Complex.im).mulVec (fun i => (v i).re)) :=
        by
        simpa using hZ.2.re_dotProduct_pos (fun h => hr (congr_fun h i₀))
      linarith
    · have : 0 < dotProduct (fun i => (v i).im) ((Z.map Complex.im).mulVec (fun i => (v i).im)) :=
        by
        simpa using hZ.2.re_dotProduct_pos (fun h => hi (congr_fun h i₀))
      linarith
  have hW₂_unit : IsUnit W₂ := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have h0 : dotProduct (star v) ((W₂.conjTranspose * W₁ - W₁.conjTranspose * W₂).mulVec v) =
        0 := by
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv0,
        Matrix.mulVec_zero, dotProduct_sub, dotProduct_zero, sub_zero,
        Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, hv0, star_zero,
            zero_dotProduct]
    rw [hskew] at h0
    exact (hpos_v v hv_ne).ne' (by simp [h0])
  have hW₂_det : IsUnit W₂.det := (Matrix.isUnit_iff_isUnit_det W₂).mp hW₂_unit
  refine ⟨hW₂_unit, ?_⟩
  have htsym : W₂.transpose * W₁ = W₁.transpose * W₂ := by
    simp only [W₁, W₂, Matrix.transpose_add, Matrix.transpose_mul, hZt,
      Matrix.add_mul, Matrix.mul_add]
    have e1 : Z * C.transpose * (A * Z) = Z * A.transpose * (C * Z) := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc C.transpose, ← h1c, Matrix.mul_assoc]
    have e2 : D.transpose * (A * Z) + Z * C.transpose * B =
        B.transpose * (C * Z) + Z * A.transpose * D := by
      have l1 : D.transpose * A = 1 + B.transpose * C := eq_add_of_sub_eq h3ct
      have l2 : A.transpose * D = 1 + C.transpose * B := eq_add_of_sub_eq h3c
      rw [← Matrix.mul_assoc D.transpose, l1, Matrix.add_mul, Matrix.one_mul,
        Matrix.mul_assoc Z A.transpose, l2, Matrix.mul_add, Matrix.mul_one,
        Matrix.mul_assoc, Matrix.mul_assoc]
      abel
    rw [e1, h2c]
    calc Z * A.transpose * (C * Z) + D.transpose * (A * Z) +
          (Z * C.transpose * B + D.transpose * B)
        = Z * A.transpose * (C * Z) + (D.transpose * (A * Z) + Z * C.transpose * B) +
            D.transpose * B := by abel
      _ = Z * A.transpose * (C * Z) + (B.transpose * (C * Z) + Z * A.transpose * D) +
            D.transpose * B := by rw [e2]
      _ = _ := by abel
  have hact_sym : (W₁ * W₂⁻¹).IsSymm := by
    change (W₁ * W₂⁻¹).transpose = W₁ * W₂⁻¹
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    have hdt : IsUnit W₂.transpose.det := by rwa [Matrix.det_transpose]
    calc (W₂.transpose)⁻¹ * W₁.transpose
        = (W₂.transpose)⁻¹ * (W₁.transpose * W₂) * W₂⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hW₂_det, Matrix.mul_one]
      _ = (W₂.transpose)⁻¹ * (W₂.transpose * W₁) * W₂⁻¹ := by rw [htsym]
      _ = W₁ * W₂⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdt, Matrix.one_mul]
  refine ⟨hact_sym, ?_⟩
  have hYh : (((W₁ * W₂⁻¹).map Complex.im)).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, Matrix.map_apply]
    exact congrArg Complex.im (congr_fun (congr_fun hact_sym i) j)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hYh, fun x hx => ?_⟩
  simp only [star_trivial]
  let xc : Fin g → ℂ := fun i => (x i : ℂ)
  let v : Fin g → ℂ := W₂⁻¹.mulVec xc
  have hW₂v : W₂.mulVec v = xc := by
    dsimp only [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hW₂_det, Matrix.one_mulVec]
  have hv_ne : v ≠ 0 := fun h0 => hx <| funext fun i => Complex.ofReal_injective <| by
    have := congr_fun hW₂v i; rw [h0, Matrix.mulVec_zero, Pi.zero_apply] at this; exact this.symm
  have hrel : 2 * dotProduct x (((W₁ * W₂⁻¹).map Complex.im).mulVec x) =
      (dotProduct (star v) ((Z - Z.conjTranspose).mulVec v)).im := by
    rw [← hskew, Matrix.sub_mulVec, dotProduct_sub]
    have t1 : dotProduct (star v) ((W₂.conjTranspose * W₁).mulVec v) =
        dotProduct xc ((W₁ * W₂⁻¹).mulVec xc) := by
      have hreal : star xc = xc := funext fun i => Complex.conj_ofReal (x i)
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star, hW₂v, hreal, ← Matrix.mulVec_mulVec]
    have t2 : dotProduct (star v) ((W₁.conjTranspose * W₂).mulVec v) =
        (starRingEnd ℂ) (dotProduct xc ((W₁ * W₂⁻¹).mulVec xc)) := by
      rw [← Matrix.mulVec_mulVec, hW₂v, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
      have hv_eq : W₁.mulVec v = (W₁ * W₂⁻¹).mulVec xc :=
          by dsimp only [v]; rw [Matrix.mulVec_mulVec]
      rw [hv_eq]
      have hrc : ∀ i, (starRingEnd ℂ) (xc i) = xc i := fun i => Complex.conj_ofReal (x i)
      simp [dotProduct, map_sum, map_mul, hrc, mul_comm]
    rw [t1, t2, Complex.sub_im, Complex.conj_im, sub_neg_eq_add, ← two_mul]
    congr 1
    simp [xc, dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]
  exact pos_of_mul_pos_right ((hpos_v v hv_ne).trans_eq hrel.symm) (by norm_num)

private lemma siegel_cocycle {g : ℕ} {M₁ M₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h₂ : M₂ ∈ SiegelModularGroup g) {Z : Matrix (Fin g) (Fin g) ℂ}
    (hZ : Z ∈ SiegelUpperHalfSpace g) :
    siegelAut (M₁ * M₂) Z = siegelAut M₁ (siegelAct M₂ Z) * siegelAut M₂ Z ∧
      siegelAct (M₁ * M₂) Z = siegelAct M₁ (siegelAct M₂ Z) := by
  have hdet₂ : IsUnit (siegelAut M₂ Z).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (siegelAct_mem_and_unit h₂ hZ).1
  have hblk : M₁ * M₂ =
      Matrix.fromBlocks
        (M₁.toBlocks₁₁ * M₂.toBlocks₁₁ + M₁.toBlocks₁₂ * M₂.toBlocks₂₁)
        (M₁.toBlocks₁₁ * M₂.toBlocks₁₂ + M₁.toBlocks₁₂ * M₂.toBlocks₂₂)
        (M₁.toBlocks₂₁ * M₂.toBlocks₁₁ + M₁.toBlocks₂₂ * M₂.toBlocks₂₁)
        (M₁.toBlocks₂₁ * M₂.toBlocks₁₂ + M₁.toBlocks₂₂ * M₂.toBlocks₂₂) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M₁, ← Matrix.fromBlocks_toBlocks M₂]
    exact Matrix.fromBlocks_multiply _ _ _ _ _ _ _ _
  have hcast_mul : ∀ P Q : Matrix (Fin g) (Fin g) ℤ,
      (P * Q).map (Int.cast : ℤ → ℂ) = P.map (Int.cast : ℤ → ℂ) * Q.map (Int.cast : ℤ → ℂ) := by
    intro P Q; ext i j; simp [Matrix.mul_apply]
  have hcast_add : ∀ P Q : Matrix (Fin g) (Fin g) ℤ,
      (P + Q).map (Int.cast : ℤ → ℂ) = P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ) := by
    intro P Q; ext i j; simp
  have haut : siegelAut (M₁ * M₂) Z = siegelAut M₁ (siegelAct M₂ Z) * siegelAut M₂ Z := by
    dsimp only [siegelAut, siegelAct]
    have hcancel : siegelAct M₂ Z * siegelAut M₂ Z =
        M₂.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * Z + M₂.toBlocks₁₂.map (Int.cast : ℤ → ℂ) := by
      dsimp only [siegelAct]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet₂, Matrix.mul_one]
    change (M₁ * M₂).toBlocks₂₁.map (Int.cast : ℤ → ℂ) * Z +
        (M₁ * M₂).toBlocks₂₂.map (Int.cast : ℤ → ℂ) =
        (M₁.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * siegelAct M₂ Z +
          M₁.toBlocks₂₂.map (Int.cast : ℤ → ℂ)) * siegelAut M₂ Z
    rw [Matrix.add_mul, Matrix.mul_assoc, hcancel]
    conv_lhs => rw [hblk]
    simp only [Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂, hcast_add, hcast_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    dsimp only [siegelAut]
    simp only [Matrix.mul_add]
    abel
  refine ⟨haut, ?_⟩
  have hnum : (M₁ * M₂).toBlocks₁₁.map (Int.cast : ℤ → ℂ) * Z +
      (M₁ * M₂).toBlocks₁₂.map (Int.cast : ℤ → ℂ) =
      (M₁.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * siegelAct M₂ Z +
        M₁.toBlocks₁₂.map (Int.cast : ℤ → ℂ)) * siegelAut M₂ Z := by
    have hcancel : siegelAct M₂ Z * siegelAut M₂ Z =
        M₂.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * Z + M₂.toBlocks₁₂.map (Int.cast : ℤ → ℂ) := by
      dsimp only [siegelAct]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet₂, Matrix.mul_one]
    rw [Matrix.add_mul, Matrix.mul_assoc, hcancel]
    conv_lhs => rw [hblk]
    dsimp only [siegelAut]
    simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂, hcast_add, hcast_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  change ((M₁ * M₂).toBlocks₁₁.map (Int.cast : ℤ → ℂ) * Z +
      (M₁ * M₂).toBlocks₁₂.map (Int.cast : ℤ → ℂ)) * (siegelAut (M₁ * M₂) Z)⁻¹ =
      (M₁.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * siegelAct M₂ Z +
        M₁.toBlocks₁₂.map (Int.cast : ℤ → ℂ)) * (siegelAut M₁ (siegelAct M₂ Z))⁻¹
  rw [hnum, haut, Matrix.mul_inv_rev]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (siegelAut M₂ Z) (siegelAut M₂ Z)⁻¹,
    Matrix.mul_nonsing_inv _ hdet₂, Matrix.mul_one]

/-- Standard generators of `Sp_{2g}(ℤ)`: translation `spTrans S` and Levi `spGL A A'`. -/
private def spTrans {g : ℕ} (S : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  Matrix.fromBlocks 1 S 0 1

private def spGL {g : ℕ} (A A' : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  Matrix.fromBlocks A 0 0 A'.transpose

/-- Inductive subgroup of `Sp_{2g}(ℤ)` generated by `spTrans S`, `spGL A A'`,
    and `symplecticJ g`. -/
private inductive SpGen : ∀ g : ℕ, Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ → Prop
  | one {g : ℕ} : SpGen g 1
  | mul {g : ℕ} {M₁ M₂} : SpGen g M₁ → SpGen g M₂ → SpGen g (M₁ * M₂)
  | inv {g : ℕ} {M} : SpGen g M → SpGen g (symplecticInv M)
  | trans {g : ℕ} (S : Matrix (Fin g) (Fin g) ℤ) : S.IsSymm → SpGen g (spTrans S)
  | gl {g : ℕ} (A A' : Matrix (Fin g) (Fin g) ℤ) :
      A * A' = 1 → A' * A = 1 → SpGen g (spGL A A')
  | J (g : ℕ) : SpGen g (symplecticJ g)

private lemma spGen_mem_group {g : ℕ} {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : SpGen g M) : M ∈ SiegelModularGroup g := by
  induction h with
  | one => exact siegelModularGroup_one _
  | mul _ _ ih1 ih2 => exact siegelModularGroup_mul ih1 ih2
  | inv _ ih => exact (symplectic_inv_mul ih).2.2
  | trans S hS =>
    change (spTrans S).transpose * symplecticJ _ * spTrans S = symplecticJ _
    have hs : S.transpose = S := hS
    simp [spTrans, symplecticJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hs]
  | gl A A' hAA' hA'A =>
    change (spGL A A').transpose * symplecticJ _ * spGL A A' = symplecticJ _
    have ht1 : A.transpose * A'.transpose = 1 := by
      rw [← Matrix.transpose_mul, hA'A, Matrix.transpose_one]
    simp [spGL, symplecticJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ht1, hA'A]
  | J =>
    change (symplecticJ g).transpose * symplecticJ g * symplecticJ g = symplecticJ g
    simp [symplecticJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]

/-- Coordinate-wise embedding of `SL₂(ℤ)` at index `i : Fin g` lies in `SpGen g`. -/
private def spEmbedSL2 {g : ℕ} (i : Fin g) (p q r s : ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  let E : Matrix (Fin g) (Fin g) ℤ := Matrix.single i i 1
  Matrix.fromBlocks (1 + (p - 1) • E) (q • E) (r • E) (1 + (s - 1) • E)

private lemma spEmbedSL2_mul {g : ℕ} (i : Fin g) (p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : ℤ) :
    spEmbedSL2 i p₁ q₁ r₁ s₁ * spEmbedSL2 i p₂ q₂ r₂ s₂ =
      spEmbedSL2 i (p₁ * p₂ + q₁ * r₂) (p₁ * q₂ + q₁ * s₂)
        (r₁ * p₂ + s₁ * r₂) (r₁ * q₂ + s₁ * s₂) := by
  let E : Matrix (Fin g) (Fin g) ℤ := Matrix.single i i 1
  have hE2 : E * E = E := by simp [E]
  have hlin : ∀ a b : ℤ, (1 + a • E) * (1 + b • E) = 1 + (a + b + a * b) • E := fun a b => by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, smul_mul_assoc, mul_smul_comm, hE2, smul_smul, add_assoc, ← add_smul,
      ← add_smul]
    congr 2; ring
  have hlin2 : ∀ a b : ℤ, (1 + a • E) * (b • E) = (b + a * b) • E := fun a b => by
    rw [Matrix.add_mul, Matrix.one_mul, smul_mul_assoc, mul_smul_comm, hE2, smul_smul, ← add_smul]
  have hlin3 : ∀ a b : ℤ, (a • E) * (1 + b • E) = (a + a * b) • E := fun a b => by
    rw [Matrix.mul_add, Matrix.mul_one, smul_mul_assoc, mul_smul_comm, hE2, smul_smul, ← add_smul]
  have hlin4 : ∀ a b : ℤ, (a • E) * (b • E) = (a * b) • E := fun a b => by
    rw [smul_mul_assoc, mul_smul_comm, hE2, smul_smul]
  dsimp only [spEmbedSL2]
  change Matrix.fromBlocks (1 + (p₁ - 1) • E) (q₁ • E) (r₁ • E) (1 + (s₁ - 1) • E) *
      Matrix.fromBlocks (1 + (p₂ - 1) • E) (q₂ • E) (r₂ • E) (1 + (s₂ - 1) • E) = _
  rw [Matrix.fromBlocks_multiply, hlin, hlin2, hlin3, hlin4, hlin4, hlin2, hlin3, hlin,
    Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [add_assoc, ← add_smul]; congr 2; ring
  · rw [← add_smul]; congr 1; ring
  · rw [← add_smul]; congr 1; ring
  · rw [add_comm ((r₁ * q₂) • E), add_assoc, ← add_smul]; congr 2; ring

private lemma spEmbedSL2_gen {g : ℕ} (i : Fin g) :
    (∀ q : ℤ, SpGen g (spEmbedSL2 i 1 q 0 1)) ∧ SpGen g (spEmbedSL2 i 0 (-1) 1 0) := by
  let E : Matrix (Fin g) (Fin g) ℤ := Matrix.single i i 1
  have hEsym : ∀ q : ℤ, (q • E).IsSymm := fun q => by
    ext a b; simp only [Matrix.transpose_apply, Matrix.smul_apply, E, Matrix.single,
        Matrix.of_apply]; by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]
  have hT : ∀ q : ℤ, SpGen g (spEmbedSL2 i 1 q 0 1) := fun q => by
    have : spEmbedSL2 i 1 q 0 1 = spTrans (q • E) := by simp [spEmbedSL2, spTrans, E]
    rw [this]; exact SpGen.trans _ (hEsym q)
  refine ⟨hT, ?_⟩
  have hL : SpGen g (spEmbedSL2 i 1 0 1 1) := by
    have heq : spEmbedSL2 i 1 0 1 1 =
        symplecticInv (symplecticJ g) * spTrans (-E) * symplecticJ g := by
      simp [spEmbedSL2, spTrans, symplecticInv, symplecticJ, E, Matrix.fromBlocks_multiply]
    rw [heq]
    exact SpGen.mul (SpGen.mul (SpGen.inv (SpGen.J g))
      (SpGen.trans (-E) (by simpa using hEsym (-1)))) (SpGen.J g)
  have hS : spEmbedSL2 i 0 (-1) 1 0 =
      spEmbedSL2 i 1 (-1) 0 1 * spEmbedSL2 i 1 0 1 1 * spEmbedSL2 i 1 (-1) 0 1 := by
    rw [spEmbedSL2_mul, spEmbedSL2_mul]; norm_num
  rw [hS]; exact SpGen.mul (SpGen.mul (hT (-1)) hL) (hT (-1))

/-- For every `(a, c) ∈ ℤ²`, there exists an `SL₂(ℤ)` element in `SpGen g` at coordinate `i`
annihilating the bottom entry `c`. -/
private lemma exists_sl2_kill_c {g : ℕ} (i : Fin g) :
    ∀ a c : ℤ, ∃ p q r s : ℤ,
      SpGen g (spEmbedSL2 i p q r s) ∧ r * a + s * c = 0 := by
  have hkill : ∀ n : ℕ, ∀ a c : ℤ, c.natAbs = n →
      ∃ p q r s : ℤ, SpGen g (spEmbedSL2 i p q r s) ∧ r * a + s * c = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a c hcn
      by_cases hc0 : c = 0
      · refine ⟨1, 0, 0, 1, ?_, by simp [hc0]⟩
        simpa [spEmbedSL2, ← Matrix.fromBlocks_one] using (SpGen.one (g := g))
      · set k : ℤ := a / c
        set rem : ℤ := a % c
        have hrem_lt : rem.natAbs < n := by
          rw [← hcn]
          have h0 : 0 ≤ rem := Int.emod_nonneg a hc0
          have h1 : rem < |c| := Int.emod_lt_abs a hc0
          have habs : (c.natAbs : ℤ) = |c| := Int.natCast_natAbs c
          have hrabs : (rem.natAbs : ℤ) = rem := Int.ofNat_natAbs_of_nonneg h0
          exact_mod_cast (show (rem.natAbs : ℤ) < (c.natAbs : ℤ) by linarith)
        have hdiv : rem = a - k * c := eq_sub_of_add_eq (by
          dsimp only [rem, k]; rw [mul_comm]; exact Int.emod_add_mul_ediv a c)
        -- Multiply `(a, c)` by `S * T(-k)` -> `(-c, a - k*c) = (-c, rem)`.
        obtain ⟨p, q, r, s, hgen, hzero⟩ := ih rem.natAbs hrem_lt (-c) rem rfl
        obtain ⟨hT, hS⟩ := spEmbedSL2_gen (g := g) i
        have hstep : SpGen g
            (spEmbedSL2 i p q r s * (spEmbedSL2 i 0 (-1) 1 0 * spEmbedSL2 i 1 (-k) 0 1)) :=
          SpGen.mul hgen (SpGen.mul hS (hT (-k)))
        rw [spEmbedSL2_mul, spEmbedSL2_mul] at hstep
        refine ⟨_, _, _, _, hstep, ?_⟩
        rw [hdiv] at hzero; linarith
  exact fun a c => hkill c.natAbs a c rfl

/-- Given a unimodular vector `a : Fin (m + 1) → ℤ` (with `dotProduct u a = 1`), there exist
`P, P' ∈ M_{m+1}(ℤ)` with `P * P' = P' * P = 1` and `P.mulVec a = Pi.single 0 1`. -/
private lemma exists_gl_to_e0 {m : ℕ} :
    ∀ (a u : Fin (m + 1) → ℤ), dotProduct u a = 1 →
      ∃ P P' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
        P * P' = 1 ∧ P' * P = 1 ∧ P.mulVec a = Pi.single 0 1 := by
  have haux : ∀ N : ℕ, ∀ (a u : Fin (m + 1) → ℤ),
      (∑ i : Fin (m + 1), (a i).natAbs) = N → dotProduct u a = 1 →
        ∃ P P' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
          P * P' = 1 ∧ P' * P = 1 ∧ P.mulVec a = Pi.single 0 1 := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro a u hN hua
      by_cases htwo : ∃ i j : Fin (m + 1), i ≠ j ∧ a i ≠ 0 ∧ a j ≠ 0
      · obtain ⟨i, j, hij, hai, haj⟩ := htwo
        -- WLOG `|a i| ≤ |a j|`; subtract `sgn * a i` from `a j` via transvection `1 + sgn •
        -- E_{ji}`.
        obtain ⟨i₀, j₀, hij₀, hi₀, hj₀, hle⟩ :
            ∃ i₀ j₀ : Fin (m + 1), i₀ ≠ j₀ ∧ a i₀ ≠ 0 ∧ a j₀ ≠ 0 ∧
              (a i₀).natAbs ≤ (a j₀).natAbs := by
          rcases le_total (a i).natAbs (a j).natAbs with h | h
          · exact ⟨i, j, hij, hai, haj, h⟩
          · exact ⟨j, i, hij.symm, haj, hai, h⟩
        set sgn : ℤ := if (0 < a i₀ ↔ 0 < a j₀) then -1 else 1
        have hdec : (a j₀ + sgn * a i₀).natAbs < (a j₀).natAbs := by
          by_cases hpi : 0 < a i₀ <;> by_cases hpj : 0 < a j₀
          · have : sgn = -1 := if_pos ⟨fun _ => hpj, fun _ => hpi⟩
            rw [this]; omega
          · have : sgn = 1 := if_neg (by simp [hpi, hpj])
            rw [this]; omega
          · have : sgn = 1 := if_neg (by simp [hpi, hpj])
            rw [this]; omega
          · have : sgn = -1 := if_pos ⟨fun h => (hpi h).elim, fun h => (hpj h).elim⟩
            rw [this]; omega
        let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.single j₀ i₀ 1
        have hE2 : E * E = 0 := by
          ext u v; simp only [E, Matrix.mul_apply, Matrix.single, Matrix.of_apply,
              Matrix.zero_apply]
          exact Finset.sum_eq_zero fun k _ => by
            by_cases hk : i₀ = k
            · subst hk; simp [hij₀.symm]
            · simp [hk]
        let T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := 1 + sgn • E
        let T' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := 1 - sgn • E
        have hTT' : T * T' = 1 := by
          dsimp only [T, T']
          rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.one_mul, smul_mul_assoc, mul_smul_comm, hE2, smul_zero, smul_zero, sub_zero,
            sub_add_cancel]
        have hT'T : T' * T = 1 := by
          dsimp only [T, T']
          rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            Matrix.one_mul, smul_mul_assoc, mul_smul_comm, hE2, smul_zero, smul_zero, add_zero,
            add_sub_cancel_right]
        let a₁ := T.mulVec a
        let u₁ := T'.transpose.mulVec u
        have hu₁a₁ : dotProduct u₁ a₁ = 1 := by
          dsimp only [u₁, a₁]
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose T', Matrix.vecMul_vecMul,
            hT'T, Matrix.vecMul_one, hua]
        have ha₁_val : ∀ k : Fin (m + 1), a₁ k = if k = j₀ then a j₀ + sgn * a i₀ else a k := by
          intro k
          simp only [a₁, T, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, E, mulVec, dotProduct, Matrix.single]
          by_cases hk : k = j₀
          · subst hk
            simp [Matrix.of_apply]
          · simp [Matrix.of_apply, hk, Ne.symm hk]
        have hlt : (∑ k : Fin (m + 1), (a₁ k).natAbs) < N := by
          rw [← hN, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
            ← Finset.add_sum_erase _ (fun k => (a k).natAbs) (Finset.mem_univ j₀)]
          have heq_rest : (∑ k ∈ Finset.univ.erase j₀, (a₁ k).natAbs) =
              ∑ k ∈ Finset.univ.erase j₀, (a k).natAbs :=
            Finset.sum_congr rfl fun k hk => by rw [ha₁_val k, if_neg (Finset.mem_erase.mp hk).1]
          rw [heq_rest, ha₁_val j₀, if_pos rfl]; omega
        obtain ⟨Q, Q', hQQ', hQ'Q, hQa⟩ := ih _ hlt a₁ u₁ rfl hu₁a₁
        refine ⟨Q * T, T' * Q', ?_, ?_, ?_⟩
        · rw [Matrix.mul_assoc, ← Matrix.mul_assoc T, hTT', Matrix.one_mul, hQQ']
        · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q', hQ'Q, Matrix.one_mul, hT'T]
        · rwa [← Matrix.mulVec_mulVec]
      · have hne : ∃ i₀ : Fin (m + 1), a i₀ ≠ 0 := by
          by_contra hall
          have h0 : a = 0 := funext fun i => not_not.mp fun hi => hall ⟨i, hi⟩
          rw [h0, dotProduct_zero] at hua; exact zero_ne_one hua
        obtain ⟨i₀, hi₀⟩ := hne
        have hother : ∀ j : Fin (m + 1), j ≠ i₀ → a j = 0 := fun j hj =>
          not_not.mp fun haj => htwo ⟨i₀, j, hj.symm, hi₀, haj⟩
        have hunit : u i₀ * a i₀ = 1 := by
          rw [← hua, dotProduct, Finset.sum_eq_single i₀
            (fun j _ hj => by rw [hother j hj, mul_zero]) (by simp)]
        have hsq : a i₀ * a i₀ = 1 := by
          have hu' : IsUnit (a i₀) := ⟨⟨a i₀, u i₀, by linarith, hunit⟩, rfl⟩
          rcases Int.isUnit_iff.mp hu' with h1 | h1 <;> (rw [h1]; norm_num)
        let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
        let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
          Matrix.diagonal (fun k => if k = 0 then a i₀ else 1) *
            Matrix.of (fun k l => if σ k = l then (1 : ℤ) else 0)
        let P' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
          Matrix.of (fun k l => if σ k = l then (1 : ℤ) else 0) *
            Matrix.diagonal (fun k => if k = 0 then a i₀ else 1)
        have hD2 : Matrix.diagonal (fun k : Fin (m + 1) => if k = 0 then a i₀ else 1) *
            Matrix.diagonal (fun k : Fin (m + 1) => if k = 0 then a i₀ else 1) = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          ext k l; by_cases hkl : k = l
          · subst hkl; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
            split_ifs <;> [exact hsq; norm_num]
          · simp [Matrix.diagonal_apply_ne _ hkl, Matrix.one_apply_ne hkl]
        have hS2 : (Matrix.of (fun k l : Fin (m + 1) => if σ k = l then (1 : ℤ) else 0)) *
            Matrix.of (fun k l : Fin (m + 1) => if σ k = l then (1 : ℤ) else 0) = 1 := by
          ext k l
          simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.one_apply]
          have : (σ (σ k) = l) ↔ (k = l) := by simp [σ]
          simp [this]
        refine ⟨P, P', ?_, ?_, ?_⟩
        · dsimp only [P, P']
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.of _), hS2, Matrix.one_mul, hD2]
        · dsimp only [P, P']
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), hD2, Matrix.one_mul, hS2]
        · ext k
          dsimp only [P]
          rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
          have hmv : ((Matrix.of fun r l : Fin (m + 1) => if σ r =
              l then (1 : ℤ) else 0).mulVec a) k =
              a (σ k) := by
            simp [mulVec, dotProduct]
          rw [hmv]
          by_cases hk : k = 0
          · subst hk; simp [σ, hsq]
          · have hne' : σ k ≠ i₀ := fun h => hk (σ.injective (by simpa [σ] using h))
            rw [if_neg hk, one_mul, hother (σ k) hne', Pi.single_eq_of_ne hk]
  exact fun a u h => haux _ a u rfl h

/-- Block embedding `Sp_{2m}(ℤ) ↪ Sp_{2(m+1)}(ℤ)` fixing coordinates `inl 0` and `inr 0`. -/
private def spEmbedSucc {m : ℕ} (N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ) :
    Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) ℤ :=
  let liftDiag (X : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => X i' j') j)
        i
  let liftOff (X : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    fun i j => Fin.cases 0 (fun i' => Fin.cases 0 (fun j' => X i' j') j) i
  Matrix.fromBlocks (liftDiag N.toBlocks₁₁) (liftOff N.toBlocks₁₂)
    (liftOff N.toBlocks₂₁) (liftDiag N.toBlocks₂₂)

private lemma spEmbedSucc_mul {m : ℕ} (N₁ N₂ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ) :
    spEmbedSucc (N₁ * N₂) = spEmbedSucc N₁ * spEmbedSucc N₂ := by
  have hblk : N₁ * N₂ = Matrix.fromBlocks
      (N₁.toBlocks₁₁ * N₂.toBlocks₁₁ + N₁.toBlocks₁₂ * N₂.toBlocks₂₁)
      (N₁.toBlocks₁₁ * N₂.toBlocks₁₂ + N₁.toBlocks₁₂ * N₂.toBlocks₂₂)
      (N₁.toBlocks₂₁ * N₂.toBlocks₁₁ + N₁.toBlocks₂₂ * N₂.toBlocks₂₁)
      (N₁.toBlocks₂₁ * N₂.toBlocks₁₂ + N₁.toBlocks₂₂ * N₂.toBlocks₂₂) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks N₁, ← Matrix.fromBlocks_toBlocks N₂]
    exact Matrix.fromBlocks_multiply _ _ _ _ _ _ _ _
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h11 : (N₁ * N₂).toBlocks₁₁ =
      N₁.toBlocks₁₁ * N₂.toBlocks₁₁ + N₁.toBlocks₁₂ * N₂.toBlocks₂₁ :=
    congrArg Matrix.toBlocks₁₁ hblk
  have h12 : (N₁ * N₂).toBlocks₁₂ =
      N₁.toBlocks₁₁ * N₂.toBlocks₁₂ + N₁.toBlocks₁₂ * N₂.toBlocks₂₂ :=
    congrArg Matrix.toBlocks₁₂ hblk
  have h21 : (N₁ * N₂).toBlocks₂₁ =
      N₁.toBlocks₂₁ * N₂.toBlocks₁₁ + N₁.toBlocks₂₂ * N₂.toBlocks₂₁ :=
    congrArg Matrix.toBlocks₂₁ hblk
  have h22 : (N₁ * N₂).toBlocks₂₂ =
      N₁.toBlocks₂₁ * N₂.toBlocks₁₂ + N₁.toBlocks₂₂ * N₂.toBlocks₂₂ :=
    congrArg Matrix.toBlocks₂₂ hblk
  simp only [spEmbedSucc, h11, h12, h21, h22]
  rcases x with i | i <;> rcases y with j | j <;>
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [Matrix.fromBlocks, Matrix.mul_apply, Matrix.add_apply]

private lemma spEmbedSucc_gen {m : ℕ} {N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ}
    (h : SpGen m N) : SpGen (m + 1) (spEmbedSucc N) := by
  induction h with
  | one =>
    have : spEmbedSucc (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ) = 1 := by
      have h1m : (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ) = Matrix.fromBlocks 1 0 0 1 :=
        Matrix.fromBlocks_one.symm
      have h1s : (1 : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) ℤ) =
          Matrix.fromBlocks 1 0 0 1 := Matrix.fromBlocks_one.symm
      rw [h1m, h1s]
      dsimp only [spEmbedSucc]
      have hid : ((fun i j : Fin (m + 1) =>
          Fin.cases (motive := fun _ => ℤ) (Fin.cases (motive := fun _ => ℤ) 1 (fun _ => 0) j)
            (fun i' => Fin.cases (motive := fun _ => ℤ) 0
              (fun j' => (1 : Matrix (Fin m) (Fin m) ℤ) i' j') j) i) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) =
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) := by
        ext i j; refine Fin.cases ?_ (fun _ => ?_) i <;> refine Fin.cases ?_ (fun _ => ?_) j
        · rfl
        · simp [Matrix.one_apply]; exact (Fin.succ_ne_zero _).symm
        · simp [Matrix.one_apply]
        · dsimp only [Fin.cases_succ]; simp [Matrix.one_apply]
      have hz0 : ((fun i j : Fin (m + 1) =>
          Fin.cases (motive := fun _ => ℤ) 0
            (fun _ => Fin.cases (motive := fun _ => ℤ) 0 (fun _ => 0) j) i) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) = 0 := by
        ext i j; refine Fin.cases ?_ (fun _ => ?_) i <;>
          refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
      exact Matrix.fromBlocks_inj.mpr ⟨hid, hz0, hz0, hid⟩
    rw [this]; exact SpGen.one
  | mul _ _ ih1 ih2 => rw [spEmbedSucc_mul]; exact SpGen.mul ih1 ih2
  | @inv M₀ _ ih =>
    have : spEmbedSucc (symplecticInv M₀) = symplecticInv (spEmbedSucc M₀) := by
      dsimp only [spEmbedSucc, symplecticInv]
      refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩ <;>
        (ext i j; refine Fin.cases ?_ (fun i' => ?_) i <;>
          refine Fin.cases ?_ (fun j' => ?_) j <;> (try simp; try rfl))
    rw [this]; exact SpGen.inv ih
  | trans S hS =>
    let S' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
      fun i j => Fin.cases 0 (fun i' => Fin.cases 0 (fun j' => S i' j') j) i
    have hS' : S'.IsSymm := by
      ext i j; rw [Matrix.transpose_apply]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
        simp only [S', Fin.cases_zero, Fin.cases_succ]
      exact congr_fun (congr_fun hS i') j'
    have heq : spEmbedSucc (spTrans S) = spTrans S' := by
      dsimp only [spEmbedSucc, spTrans, S']
      have hid : ((fun i j : Fin (m + 1) =>
          Fin.cases (motive := fun _ => ℤ) (Fin.cases (motive := fun _ => ℤ) 1 (fun _ => 0) j)
            (fun i' => Fin.cases (motive := fun _ => ℤ) 0
              (fun j' => (1 : Matrix (Fin m) (Fin m) ℤ) i' j') j) i) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) =
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) := by
        ext i j; refine Fin.cases ?_ (fun _ => ?_) i <;> refine Fin.cases ?_ (fun _ => ?_) j
        · rfl
        · simp [Matrix.one_apply]; exact (Fin.succ_ne_zero _).symm
        · simp [Matrix.one_apply]
        · dsimp only [Fin.cases_succ]; simp [Matrix.one_apply]
      have hz0 : ((fun i j : Fin (m + 1) =>
          Fin.cases (motive := fun _ => ℤ) 0
            (fun _ => Fin.cases (motive := fun _ => ℤ) 0 (fun _ => 0) j) i) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) = 0 := by
        ext i j; refine Fin.cases ?_ (fun _ => ?_) i <;>
          refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
      exact Matrix.fromBlocks_inj.mpr ⟨hid, rfl, hz0, hid⟩
    rw [heq]; exact SpGen.trans S' hS'
  | gl A A' hAA' hA'A =>
    let lift (X : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
      fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => X i' j')
          j) i
    have hmul : ∀ X Y, X * Y = 1 → lift X * lift Y = 1 := fun X Y hXY => by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
        simp only [lift, Fin.cases_zero, Fin.cases_succ, mul_zero, mul_one, zero_mul, add_zero,
          zero_add, Finset.sum_const_zero, if_true, Fin.succ_ne_zero, if_false]
      · exact (if_neg (Fin.succ_ne_zero _).symm).symm
      · rw [← Matrix.mul_apply, hXY, Matrix.one_apply]; by_cases h : i' = j' <;> simp [h]
    have heq : spEmbedSucc (spGL A A') = spGL (lift A) (lift A') := by
      ext x y; rcases x with i | i <;> rcases y with j | j <;>
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
        rfl
    rw [heq]; exact SpGen.gl _ _ (hmul A A' hAA') (hmul A' A hA'A)
  | J =>
    have hS0 := (spEmbedSL2_gen (g := m + 1) 0).2
    have heq : spEmbedSucc (symplecticJ m) =
        spEmbedSL2 (g := m + 1) 0 0 (-1) 1 0 * symplecticJ (m + 1) := by
      dsimp only [spEmbedSucc, spEmbedSL2, symplecticJ]
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, add_zero, zero_add]
      have hE : ∀ a b : Fin (m + 1), (Matrix.single (0 : Fin (m + 1)) 0 (1 : ℤ)) a b =
          if 0 = a ∧ 0 = b then 1 else 0 := fun _ _ => rfl
      have h0s : ∀ x : Fin m, ¬((0 : Fin (m + 1)) = x.succ) := fun x => (Fin.succ_ne_zero x).symm
      refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
      · ext i j; rw [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, hE]
        refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j
        · simp
        · simp [h0s y]
        · simp [h0s x]
        · simp [h0s x]
      · ext i j; rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hE, Matrix.one_apply]
        refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j
        · simp
        · simp [h0s y]
        · simp [h0s x]
        · dsimp only [Fin.cases_succ]; change (1 : Matrix (Fin m) (Fin m) ℤ) x y = _
          simp [Matrix.one_apply, h0s x]
      · ext i j; rw [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, hE, Matrix.one_apply]
        refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j
        · simp
        · simp [h0s y]
        · simp [h0s x]
        · dsimp only [Fin.cases_succ]; change (-(1 : Matrix (Fin m) (Fin m) ℤ)) x y = _
          simp [Matrix.one_apply, h0s x]
      · ext i j; rw [Matrix.smul_apply, smul_eq_mul, hE]
        refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j
        · simp
        · simp [h0s y]
        · simp [h0s x]
        · simp [h0s x]
    rw [heq]; exact SpGen.mul hS0 (SpGen.J (m + 1))

/-- Hua–Siegel theorem: `Sp_{2g}(ℤ)` is generated by translations, `GL_g(ℤ)`, and `J_g`. -/
private lemma spGen_of_mem : ∀ (g : ℕ) {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ},
    M ∈ SiegelModularGroup g → SpGen g M := by
  intro g
  induction g with
  | zero =>
    intro M _
    have : M = 1 := by ext x; exact x.elim Fin.elim0 Fin.elim0
    rw [this]; exact SpGen.one
  | succ m ih =>
    intro M hM
    have hleft_cancel : ∀ {G X : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) ℤ},
        SpGen (m + 1) G → SpGen (m + 1) (G * X) → SpGen (m + 1) X := by
      intro G X hG hGX
      have hinv := (symplectic_inv_mul (spGen_mem_group hG)).1
      have : X = symplecticInv G * (G * X) := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
      rw [this]; exact SpGen.mul (SpGen.inv hG) hGX
    -- Step 1: Kill all bottom entries `C i 0` of column `inl 0` via coordinate `SL₂(ℤ)` factors.
    have hstep1 : ∃ G₁, SpGen (m + 1) G₁ ∧ ∀ i : Fin (m + 1), (G₁ * M).toBlocks₂₁ i 0 = 0 := by
      have hfin : ∀ s : Finset (Fin (m + 1)),
          ∃ G, SpGen (m + 1) G ∧ ∀ i ∈ s, (G * M).toBlocks₂₁ i 0 = 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact ⟨1, SpGen.one, fun _ h => (Finset.notMem_empty _ h).elim⟩
        | @insert i₀ s hi₀ ihs =>
          obtain ⟨G, hG, hGs⟩ := ihs
          let N := G * M
          obtain ⟨p, q, r, s₀, hgamma, hkill⟩ :=
            exists_sl2_kill_c i₀ (N.toBlocks₁₁ i₀ 0) (N.toBlocks₂₁ i₀ 0)
          refine ⟨spEmbedSL2 i₀ p q r s₀ * G, SpGen.mul hgamma hG, fun j hj => ?_⟩
          rw [Matrix.mul_assoc]
          change ((spEmbedSL2 i₀ p q r s₀ * N) (Sum.inr j) (Sum.inl 0)) = 0
          have hval : (spEmbedSL2 i₀ p q r s₀ * N) (Sum.inr j) (Sum.inl 0) =
              if j = i₀ then r * N.toBlocks₁₁ i₀ 0 + s₀ * N.toBlocks₂₁ i₀ 0
              else N.toBlocks₂₁ j 0 := by
            conv_lhs => rw [← Matrix.fromBlocks_toBlocks N]
            dsimp only [spEmbedSL2]
            rw [Matrix.fromBlocks_multiply]
            simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.mul_apply,
              Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.single, Matrix.of_apply]
            by_cases hji : j = i₀
            · subst hji
              have hs1 : (∑ x : Fin (m + 1),
                  ((if j = x then (1 : ℤ) else 0) + (s₀ - 1) * if j = j ∧ j = x then 1 else 0) *
                    N.toBlocks₂₁ x 0) = s₀ * N.toBlocks₂₁ j 0 := by
                rw [Finset.sum_eq_single j (fun x _ hx => by simp [hx.symm]) (by simp)]
                simp
              have hs2 : (∑ x : Fin (m + 1),
                  (r * if j = j ∧ j = x then (1 : ℤ) else 0) * N.toBlocks₁₁ x 0) =
                  r * N.toBlocks₁₁ j 0 := by
                rw [Finset.sum_eq_single j (fun x _ hx => by simp [hx.symm]) (by simp)]
                simp
              rw [hs2, hs1, if_pos rfl]
            · simp [hji, Ne.symm hji]
          rw [hval]
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · simp [hkill]
          · rw [if_neg (fun h : j = i₀ => hi₀ (h ▸ hjs))]; exact hGs j hjs
      obtain ⟨G₁, hG₁, hall⟩ := hfin Finset.univ
      exact ⟨G₁, hG₁, fun i => hall i (Finset.mem_univ i)⟩
    obtain ⟨G₁, hG₁, hC0⟩ := hstep1
    let M₁ := G₁ * M
    have hM₁ : M₁ ∈ SiegelModularGroup (m + 1) := siegelModularGroup_mul (spGen_mem_group hG₁) hM
    refine hleft_cancel hG₁ ?_
    -- Step 2: Reduce column `0` of `M₁.toBlocks₁₁` to `Pi.single 0 1` via `spGL P P'`.
    have hunimod : dotProduct (fun i => M₁.toBlocks₂₂ i 0) (fun i => M₁.toBlocks₁₁ i 0) = 1 := by
      have h3 := (symplectic_blocks hM₁).2.2
      have h00 := congr_fun (congr_fun h3 0) 0
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply_eq] at h00
      have hz : (∑ x : Fin (m + 1), M₁.toBlocks₂₁ x 0 * M₁.toBlocks₁₂ x 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hC0 x, zero_mul]
      rw [hz, sub_zero] at h00
      rw [← h00]; simp only [dotProduct]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    obtain ⟨P, P', hPP', hP'P, hPa⟩ := exists_gl_to_e0 _ _ hunimod
    have hG₂ : SpGen (m + 1) (spGL P P') := SpGen.gl P P' hPP' hP'P
    let M₂ := spGL P P' * M₁
    have hM₂ : M₂ ∈ SiegelModularGroup (m + 1) := siegelModularGroup_mul (spGen_mem_group hG₂) hM₁
    refine hleft_cancel hG₂ ?_
    have hM₂_A0 : ∀ i, M₂.toBlocks₁₁ i 0 = (Pi.single 0 (1 : ℤ) : Fin (m + 1) → ℤ) i := by
      intro i
      have : M₂.toBlocks₁₁ = P * M₁.toBlocks₁₁ := by
        have hfb : M₂ = Matrix.fromBlocks (P * M₁.toBlocks₁₁) (P * M₁.toBlocks₁₂)
            (P'.transpose * M₁.toBlocks₂₁) (P'.transpose * M₁.toBlocks₂₂) := by
          dsimp only [M₂, spGL]; conv_lhs => arg 2; rw [← Matrix.fromBlocks_toBlocks M₁]
          simp [Matrix.fromBlocks_multiply]
        simp [hfb]
      rw [this, ← hPa]; simp [Matrix.mul_apply, mulVec, dotProduct]
    have hM₂_C0 : ∀ i, M₂.toBlocks₂₁ i 0 = 0 := by
      intro i
      have : M₂.toBlocks₂₁ = P'.transpose * M₁.toBlocks₂₁ := by
        have hfb : M₂ = Matrix.fromBlocks (P * M₁.toBlocks₁₁) (P * M₁.toBlocks₁₂)
            (P'.transpose * M₁.toBlocks₂₁) (P'.transpose * M₁.toBlocks₂₂) := by
          dsimp only [M₂, spGL]; conv_lhs => arg 2; rw [← Matrix.fromBlocks_toBlocks M₁]
          simp [Matrix.fromBlocks_multiply]
        simp [hfb]
      rw [this, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun x _ => by rw [hC0 x, mul_zero]
    have hM₂_Crow0 : ∀ j, M₂.toBlocks₂₁ 0 j = 0 := by
      intro j
      obtain ⟨h1, _, _⟩ := symplectic_blocks hM₂
      have := congr_fun (congr_fun h1 0) j
      simp [Matrix.mul_apply, hM₂_A0, hM₂_C0, Pi.single_apply] at this
      exact this
    have hM₂_Drow0 : ∀ j, M₂.toBlocks₂₂ 0 j = if j = 0 then 1 else 0 := by
      intro j
      obtain ⟨_, _, h3⟩ := symplectic_blocks hM₂
      have := congr_fun (congr_fun h3 0) j
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, hM₂_A0, hM₂_C0,
        zero_mul, Finset.sum_const_zero, sub_zero, Pi.single_apply, ite_mul, one_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply] at this
      simpa [eq_comm] using this
    -- Step 3a: Clean `M₂.toBlocks₂₂ i.succ 0` using upper-row shear `spGL Q Q'`.
    let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
      fun i j => Fin.cases (Fin.cases 0 (fun j' => M₂.toBlocks₂₂ j'.succ 0) j) (fun _ => 0) i
    have hR2 : R * R = 0 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> simp [R]
    let Q := 1 + R; let Q' := 1 - R
    have hQQ' : Q * Q' = 1 := by simp [Q, Q', Matrix.add_mul, Matrix.mul_sub, hR2]
    have hQ'Q : Q' * Q = 1 := by simp [Q, Q', Matrix.sub_mul, Matrix.mul_add, hR2]
    have hG₃ : SpGen (m + 1) (spGL Q Q') := SpGen.gl Q Q' hQQ' hQ'Q
    let M₃ := spGL Q Q' * M₂
    have hM₃ : M₃ ∈ SiegelModularGroup (m + 1) := siegelModularGroup_mul (spGen_mem_group hG₃) hM₂
    refine hleft_cancel hG₃ ?_
    have hM₃_blks : M₃.toBlocks₁₁ = Q * M₂.toBlocks₁₁ ∧ M₃.toBlocks₁₂ = Q * M₂.toBlocks₁₂ ∧
        M₃.toBlocks₂₁ = Q'.transpose * M₂.toBlocks₂₁ ∧
        M₃.toBlocks₂₂ = Q'.transpose * M₂.toBlocks₂₂ := by
      have hfb : M₃ = Matrix.fromBlocks (Q * M₂.toBlocks₁₁) (Q * M₂.toBlocks₁₂)
          (Q'.transpose * M₂.toBlocks₂₁) (Q'.transpose * M₂.toBlocks₂₂) := by
        dsimp only [M₃, spGL]; conv_lhs => arg 2; rw [← Matrix.fromBlocks_toBlocks M₂]
        simp [Matrix.fromBlocks_multiply]
      simp [hfb]
    have hM₃_A0 : ∀ i, M₃.toBlocks₁₁ i 0 = if i = 0 then 1 else 0 := by
      intro i; rw [hM₃_blks.1]
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      dsimp only [Q]; simp only [Matrix.add_apply, Matrix.one_apply, hM₂_A0, Pi.single_apply]
      refine Fin.cases ?_ (fun i' => ?_) i <;> simp [R]
    have hM₃_C0 : ∀ i, M₃.toBlocks₂₁ i 0 = 0 := by
      intro i; rw [hM₃_blks.2.2.1]; simp [Matrix.mul_apply, hM₂_C0]
    have hM₃_D0 : ∀ i, M₃.toBlocks₂₂ i 0 = if i = 0 then 1 else 0 := by
      intro i; rw [hM₃_blks.2.2.2]
      have hd00 : M₂.toBlocks₂₂ 0 0 = 1 := by simpa using hM₂_Drow0 0
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      dsimp only [Q']; simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, hd00]
      refine Fin.cases ?_ (fun i' => ?_) i <;> simp [R, (Fin.succ_ne_zero _).symm]
    -- Step 3b: Kill column `0` of `M₃.toBlocks₁₂` using `spTrans (-S)`.
    let S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := fun i j =>
      Fin.cases (Fin.cases (M₃.toBlocks₁₂ 0 0) (fun j' => M₃.toBlocks₁₂ j'.succ 0) j)
        (fun i' => Fin.cases (M₃.toBlocks₁₂ i'.succ 0) (fun _ => 0) j) i
    have hS_sym : (-S).IsSymm := by
      ext i j; rw [Matrix.transpose_apply, Matrix.neg_apply, Matrix.neg_apply]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> rfl
    have hG₄ : SpGen (m + 1) (spTrans (-S)) := SpGen.trans (-S) hS_sym
    let M₄ := spTrans (-S) * M₃
    have hM₄ : M₄ ∈ SiegelModularGroup (m + 1) := siegelModularGroup_mul (spGen_mem_group hG₄) hM₃
    refine hleft_cancel hG₄ ?_
    have hM₄_blks : M₄.toBlocks₁₁ = M₃.toBlocks₁₁ + (-S) * M₃.toBlocks₂₁ ∧
        M₄.toBlocks₁₂ = M₃.toBlocks₁₂ + (-S) * M₃.toBlocks₂₂ ∧
        M₄.toBlocks₂₁ = M₃.toBlocks₂₁ ∧ M₄.toBlocks₂₂ = M₃.toBlocks₂₂ := by
      have hfb : M₄ = Matrix.fromBlocks (M₃.toBlocks₁₁ + (-S) * M₃.toBlocks₂₁)
          (M₃.toBlocks₁₂ + (-S) * M₃.toBlocks₂₂) M₃.toBlocks₂₁ M₃.toBlocks₂₂ := by
        dsimp only [M₄, spTrans]; conv_lhs => arg 2; rw [← Matrix.fromBlocks_toBlocks M₃]
        simp [Matrix.fromBlocks_multiply]
      simp [hfb]
    have h4A0 : ∀ i, M₄.toBlocks₁₁ i 0 = if i = 0 then 1 else 0 := fun i => by
      rw [hM₄_blks.1]; simp [Matrix.mul_apply, hM₃_C0, hM₃_A0]
    have h4C0 : ∀ i, M₄.toBlocks₂₁ i 0 = 0 := fun i => by rw [hM₄_blks.2.2.1, hM₃_C0]
    have h4D0 : ∀ i, M₄.toBlocks₂₂ i 0 = if i = 0 then 1 else 0 := fun i => by
      rw [hM₄_blks.2.2.2, hM₃_D0]
    have h4B0 : ∀ i, M₄.toBlocks₁₂ i 0 = 0 := fun i => by
      rw [hM₄_blks.2.1]
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.neg_apply]
      refine Fin.cases ?_ (fun i' => ?_) i <;> simp [S, hM₃_D0]
    -- Step 4: By `M₄ᵀ J M₄ = J`, rows `0` are also standard, so `M₄ = spEmbedSucc N` with `N ∈
    -- Sp_{2m}(ℤ)`.
    obtain ⟨hs1, hs2, hs3⟩ := symplectic_blocks hM₄
    have h4Ar0 : ∀ j, M₄.toBlocks₁₁ 0 j = if j = 0 then 1 else 0 := fun j => by
      have := congr_fun (congr_fun hs3 j) 0
      simp [Matrix.mul_apply, h4D0, h4B0, Matrix.one_apply] at this; exact this
    have h4Br0 : ∀ j, M₄.toBlocks₁₂ 0 j = 0 := fun j => by
      have := congr_fun (congr_fun hs2 0) j
      simp [Matrix.mul_apply, h4D0, h4B0] at this; exact this.symm
    have h4Cr0 : ∀ j, M₄.toBlocks₂₁ 0 j = 0 := fun j => by
      have := congr_fun (congr_fun hs1 0) j
      simp [Matrix.mul_apply, h4A0, h4C0] at this; exact this
    have h4Dr0 : ∀ j, M₄.toBlocks₂₂ 0 j = if j = 0 then 1 else 0 := fun j => by
      have := congr_fun (congr_fun hs3 0) j
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, h4A0, h4C0,
        zero_mul, Finset.sum_const_zero, sub_zero, ite_mul, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Matrix.one_apply] at this
      simpa [eq_comm] using this
    let N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ :=
      Matrix.fromBlocks
        (fun i' j' => M₄.toBlocks₁₁ i'.succ j'.succ)
        (fun i' j' => M₄.toBlocks₁₂ i'.succ j'.succ)
        (fun i' j' => M₄.toBlocks₂₁ i'.succ j'.succ)
        (fun i' j' => M₄.toBlocks₂₂ i'.succ j'.succ)
    have hM₄_eq : M₄ = spEmbedSucc N := by
      have hsub : ∀ K : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) ℤ,
          (∀ i, K.toBlocks₁₁ i 0 = if i = 0 then 1 else 0) →
          (∀ j, K.toBlocks₁₁ 0 j = if j = 0 then 1 else 0) →
          (∀ i, K.toBlocks₁₂ i 0 = 0) → (∀ j, K.toBlocks₁₂ 0 j = 0) →
          (∀ i, K.toBlocks₂₁ i 0 = 0) → (∀ j, K.toBlocks₂₁ 0 j = 0) →
          (∀ i, K.toBlocks₂₂ i 0 = if i = 0 then 1 else 0) →
          (∀ j, K.toBlocks₂₂ 0 j = if j = 0 then 1 else 0) →
          K = spEmbedSucc (Matrix.fromBlocks
            (fun i' j' => K.toBlocks₁₁ i'.succ j'.succ)
            (fun i' j' => K.toBlocks₁₂ i'.succ j'.succ)
            (fun i' j' => K.toBlocks₂₁ i'.succ j'.succ)
            (fun i' j' => K.toBlocks₂₂ i'.succ j'.succ)) := by
        intro K a0 ar b0 br c0 cr d0 dr
        conv_lhs => rw [← Matrix.fromBlocks_toBlocks K]
        dsimp only [spEmbedSucc]
        refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
        · ext i j; refine Fin.cases ?_ (fun _ => ?_) i <;> refine Fin.cases ?_ (fun _ => ?_) j
          · simp [a0]
          · simp [ar]
          · simp [a0]
          · simp only [Fin.cases_succ]; rfl
        · ext i j; refine Fin.cases ?_ (fun _ => ?_) i <;> refine Fin.cases ?_ (fun _ => ?_) j
          · simp [b0]
          · simp [br]
          · simp [b0]
          · simp only [Fin.cases_succ]; rfl
        · ext i j; refine Fin.cases ?_ (fun _ => ?_) i <;> refine Fin.cases ?_ (fun _ => ?_) j
          · simp [c0]
          · simp [cr]
          · simp [c0]
          · simp only [Fin.cases_succ]; rfl
        · ext i j; refine Fin.cases ?_ (fun _ => ?_) i <;> refine Fin.cases ?_ (fun _ => ?_) j
          · simp [d0]
          · simp [dr]
          · simp [d0]
          · simp only [Fin.cases_succ]; rfl
      exact hsub M₄ h4A0 h4Ar0 h4B0 h4Br0 h4C0 h4Cr0 h4D0 h4Dr0
    have hN_mem : N ∈ SiegelModularGroup m := by
      have hsubN : ∀ (A₁₁ A₁₂ A₂₁ A₂₂ : Matrix (Fin m) (Fin m) ℤ),
          A₁₁.transpose * A₂₁ = A₂₁.transpose * A₁₁ →
          A₁₂.transpose * A₂₂ = A₂₂.transpose * A₁₂ →
          A₁₁.transpose * A₂₂ - A₂₁.transpose * A₁₂ = 1 →
          Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ ∈ SiegelModularGroup m := by
        intro A₁₁ A₁₂ A₂₁ A₂₂ s1 s2 s3
        have s3t : A₂₂.transpose * A₁₁ - A₁₂.transpose * A₂₁ = 1 := by
          simpa [Matrix.transpose_sub, Matrix.transpose_mul] using congrArg Matrix.transpose s3
        change (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).transpose *
          Matrix.fromBlocks 0 1 (-1) 0 * Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ =
          Matrix.fromBlocks 0 1 (-1) 0
        simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
          Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
          zero_add, add_zero, Matrix.fromBlocks_inj]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [add_comm, ← sub_eq_add_neg, sub_eq_zero]; exact s1
        · rw [add_comm, ← sub_eq_add_neg]; exact s3
        · rw [← s3t]; abel
        · rw [add_comm, ← sub_eq_add_neg, sub_eq_zero]; exact s2
      obtain ⟨hs1', hs2', hs3'⟩ := symplectic_blocks hM₄
      refine hsubN _ _ _ _ ?_ ?_ ?_
      · ext i' j'
        have := congr_fun (congr_fun hs1' i'.succ) j'.succ
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
          h4Ar0, h4Cr0, Fin.succ_ne_zero, if_false, zero_mul, zero_add] at this ⊢
        exact this
      · ext i' j'
        have := congr_fun (congr_fun hs2' i'.succ) j'.succ
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
          h4Br0, h4Dr0, Fin.succ_ne_zero, if_false, zero_mul, zero_add] at this ⊢
        exact this
      · ext i' j'
        have := congr_fun (congr_fun hs3' i'.succ) j'.succ
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
          h4Ar0, h4Cr0, Fin.succ_ne_zero, if_false, zero_mul, zero_add,
          Matrix.one_apply, Fin.succ_inj] at this ⊢
        exact this
    change SpGen (m + 1) M₄; rw [hM₄_eq]; exact spEmbedSucc_gen (ih hN_mem)

/-- Full `Sp_{2g}(ℤ)` modularity from invariance under `Z + S`, `A Z Aᵀ`,
    and `-Z⁻¹` (even weight). -/
private lemma modular_of_generators {g k : ℕ} (hk : Even k)
    (f : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (hT : ∀ S : Matrix (Fin g) (Fin g) ℤ, S.IsSymm → ∀ Z ∈ SiegelUpperHalfSpace g,
      f (Z + S.map (Int.cast : ℤ → ℂ)) = f Z)
    (hU : ∀ A A' : Matrix (Fin g) (Fin g) ℤ, A * A' = 1 → A' * A = 1 →
      ∀ Z ∈ SiegelUpperHalfSpace g,
        f (A.map (Int.cast : ℤ → ℂ) * Z * A.transpose.map (Int.cast : ℤ → ℂ)) = f Z)
    (hS : ∀ Z ∈ SiegelUpperHalfSpace g, f (-Z⁻¹) = Z.det ^ k * f Z) :
    ∀ M ∈ SiegelModularGroup g, ∀ Z ∈ SiegelUpperHalfSpace g,
      f (siegelAct M Z) = (siegelAut M Z).det ^ k * f Z := by
  intro M hM
  have hgen := spGen_of_mem g hM
  clear hM
  induction hgen with
  | one =>
    intro Z _
    have h1b : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = Matrix.fromBlocks 1 0 0 1 :=
      Matrix.fromBlocks_one.symm
    have h11 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 :=
      congrArg Matrix.toBlocks₁₁ h1b
    have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 :=
      congrArg Matrix.toBlocks₁₂ h1b
    have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 :=
      congrArg Matrix.toBlocks₂₁ h1b
    have h22 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 :=
      congrArg Matrix.toBlocks₂₂ h1b
    have ha : siegelAut (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) Z = 1 := by
      simp [siegelAut, h21, h22]
    have hc : siegelAct (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) Z = Z := by
      rw [siegelAct, ha]; simp [h11, h12]
    simp [ha, hc]
  | @mul M₁ M₂ _ h₂ ih₁ ih₂ =>
    intro Z hZ
    have hM₂ := spGen_mem_group h₂
    obtain ⟨haut, hact⟩ := siegel_cocycle (M₁ := M₁) hM₂ hZ
    rw [hact, haut, ih₁ _ (siegelAct_mem_and_unit hM₂ hZ).2, ih₂ Z hZ,
      Matrix.det_mul, mul_pow, mul_assoc]
  | @inv M₀ h₀ ih₀ =>
    intro Z hZ
    have hM₀ := spGen_mem_group h₀
    obtain ⟨_, hright, hinv_mem⟩ := symplectic_inv_mul hM₀
    obtain ⟨haut, hact⟩ := siegel_cocycle (M₁ := M₀) hinv_mem hZ
    have h1b : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = Matrix.fromBlocks 1 0 0 1 :=
      Matrix.fromBlocks_one.symm
    have h11 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 :=
      congrArg Matrix.toBlocks₁₁ h1b
    have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 :=
      congrArg Matrix.toBlocks₁₂ h1b
    have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 :=
      congrArg Matrix.toBlocks₂₁ h1b
    have h22 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 :=
      congrArg Matrix.toBlocks₂₂ h1b
    have h1aut : siegelAut (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) Z = 1 := by
      simp [siegelAut, h21, h22]
    have h1act : siegelAct (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) Z = Z := by
      rw [siegelAct, h1aut]; simp [h11, h12]
    rw [hright, h1aut] at haut; rw [hright, h1act] at hact
    have hZ' := (siegelAct_mem_and_unit hinv_mem hZ).2
    have hstep := ih₀ _ hZ'
    rw [← hact] at hstep
    have hd : (siegelAut M₀ (siegelAct (symplecticInv M₀) Z)).det ^ k *
        (siegelAut (symplecticInv M₀) Z).det ^ k = 1 := by
      rw [← mul_pow, ← Matrix.det_mul, ← haut, Matrix.det_one, one_pow]
    calc f (siegelAct (symplecticInv M₀) Z)
        = 1 * f (siegelAct (symplecticInv M₀) Z) := (one_mul _).symm
      _ = (siegelAut (symplecticInv M₀) Z).det ^ k *
            ((siegelAut M₀ (siegelAct (symplecticInv M₀) Z)).det ^ k *
              f (siegelAct (symplecticInv M₀) Z)) := by rw [← mul_assoc, mul_comm _ (_ ^ k), hd]
      _ = (siegelAut (symplecticInv M₀) Z).det ^ k * f Z := by rw [← hstep]
  | trans S hSsym =>
    intro Z hZ
    have haut : siegelAut (spTrans S) Z = 1 := by simp [siegelAut, spTrans]
    have hact : siegelAct (spTrans S) Z = Z + S.map (Int.cast : ℤ → ℂ) := by
      rw [siegelAct, haut]; simp [spTrans]
    rw [haut, hact, Matrix.det_one, one_pow, one_mul, hT S hSsym Z hZ]
  | gl A A' hAA' hA'A =>
    intro Z hZ
    have hA'c : A'.map (Int.cast : ℤ → ℂ) * A.map (Int.cast : ℤ → ℂ) = 1 := by
      have := congrArg (Matrix.map · (Int.cast : ℤ → ℂ)) hA'A
      simpa [show (A' * A).map (Int.cast : ℤ → ℂ) =
        A'.map (Int.cast : ℤ → ℂ) * A.map (Int.cast : ℤ → ℂ) by
          ext i j; simp [Matrix.mul_apply]] using this
    have hdet_one : (A'.transpose.map (Int.cast : ℤ → ℂ)).det ^ k = 1 := by
      have hd1 : A'.det * A.det = 1 := by rw [← Matrix.det_mul, hA'A, Matrix.det_one]
      have hd2 : A'.det ^ 2 = 1 := by
        have hu' : IsUnit A'.det := ⟨⟨A'.det, A.det, hd1, by linarith⟩, rfl⟩
        rcases Int.isUnit_iff.mp hu' with h | h <;> (rw [h]; norm_num)
      obtain ⟨r, rfl⟩ := hk
      have htr : (A'.transpose.map (Int.cast : ℤ → ℂ)).det = (A'.det : ℂ) := by
        rw [Matrix.transpose_map, Matrix.det_transpose]
        exact (RingHom.map_det (Int.castRingHom ℂ) A').symm
      rw [htr, show r + r = 2 * r by ring, pow_mul]
      have : (A'.det : ℂ) ^ 2 = 1 := by exact_mod_cast hd2
      rw [this, one_pow]
    have haut : siegelAut (spGL A A') Z = A'.transpose.map (Int.cast : ℤ → ℂ) := by
      simp [siegelAut, spGL]
    have hinv_t : (A'.transpose.map (Int.cast : ℤ → ℂ))⁻¹ =
        A.transpose.map (Int.cast : ℤ → ℂ) := by
      have hmul_t : A'.transpose.map (Int.cast : ℤ → ℂ) *
          A.transpose.map (Int.cast : ℤ → ℂ) = 1 := by
        have := congrArg (Int.castRingHom ℂ).mapMatrix (congrArg Matrix.transpose hAA')
        simp only [Matrix.transpose_mul, Matrix.transpose_one, map_mul, map_one,
          RingHom.mapMatrix_apply] at this
        exact this
      exact Matrix.inv_eq_right_inv hmul_t
    have hact : siegelAct (spGL A A') Z =
        A.map (Int.cast : ℤ → ℂ) * Z * A.transpose.map (Int.cast : ℤ → ℂ) := by
      rw [siegelAct, haut, hinv_t]; simp [spGL]
    rw [haut, hact, hdet_one, one_mul, hU A A' hAA' hA'A Z hZ]
  | J =>
    intro Z hZ
    have haut : siegelAut (symplecticJ g) Z = -Z := by
      rw [siegelAut]; simp only [symplecticJ, Matrix.toBlocks_fromBlocks₂₁,
        Matrix.toBlocks_fromBlocks₂₂]
      ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
    have hZdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp (isUnit_of_mem_siegel hZ)
    have hneg_inv : (-Z)⁻¹ = -Z⁻¹ := by
      apply Matrix.inv_eq_right_inv
      rw [neg_mul_neg, Matrix.mul_nonsing_inv Z hZdet]
    have hact : siegelAct (symplecticJ g) Z = -Z⁻¹ := by
      rw [siegelAct, haut, hneg_inv]; simp [symplecticJ]
    have hdet_eq : (-Z).det ^ k = Z.det ^ k := by
      rw [Matrix.det_neg, Fintype.card_fin, mul_pow, ← pow_mul, mul_comm g k]
      obtain ⟨r, rfl⟩ := hk
      have : (-1 : ℂ) ^ ((r + r) * g) = ((-1 : ℂ) ^ 2) ^ (r * g) := by
        rw [← pow_mul]; congr 1; ring
      rw [this]; norm_num
    rw [haut, hact, hdet_eq, hS Z hZ]

/-- Igusa's weight-4 Siegel form `E_g(Z) = ∑_{c even} ϑ_c(Z)^8` and weight-`4 N_g` Siegel cusp
form `F_g(Z) = ∏_{c even} ϑ_c(Z)^8`. -/
private noncomputable def igusaE (g : ℕ) (Z : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  ∑ c : EvenChar g, thetaChar c.1.1 c.1.2 Z ^ 8

private noncomputable def igusaF (g : ℕ) (Z : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  ∏ c : EvenChar g, thetaChar c.1.1 c.1.2 Z ^ 8

private def swapChar {g : ℕ} : EvenChar g ≃ EvenChar g where
  toFun c := ⟨(c.1.2, c.1.1), by
    simpa only [mul_comm] using c.2⟩
  invFun c := ⟨(c.1.2, c.1.1), by
    simpa only [mul_comm] using c.2⟩
  left_inv c := by ext <;> rfl
  right_inv c := by ext <;> rfl

private lemma igusaEF_modular (g α β : ℕ) :
    let k := 4 * α + 4 * Fintype.card (EvenChar g) * β
    let f : Matrix (Fin g) (Fin g) ℂ → ℂ := fun Z => igusaE g Z ^ α * igusaF g Z ^ β
    DifferentiableOn ℂ (fun u => f (symmOfUpper u))
        {u | symmOfUpper u ∈ SiegelUpperHalfSpace g} ∧
      ∀ M ∈ SiegelModularGroup g, ∀ Z ∈ SiegelUpperHalfSpace g,
        f (siegelAct M Z) = (siegelAut M Z).det ^ k * f Z := by
  intro k f
  have hdiffE : DifferentiableOn ℂ (fun u => igusaE g (symmOfUpper u))
      {u | symmOfUpper u ∈ SiegelUpperHalfSpace g} :=
    fun u hu => DifferentiableWithinAt.fun_sum fun (c : EvenChar g) _ =>
      (differentiableOn_thetaChar c.1.1 c.1.2 u hu).pow 8
  have hdiffF : DifferentiableOn ℂ (fun u => igusaF g (symmOfUpper u))
      {u | symmOfUpper u ∈ SiegelUpperHalfSpace g} := by
    have : ∀ s : Finset (EvenChar g), DifferentiableOn ℂ
        (fun u => ∏ c ∈ s, thetaChar c.1.1 c.1.2 (symmOfUpper u) ^ 8)
        {u | symmOfUpper u ∈ SiegelUpperHalfSpace g} := fun s => by
      induction s using Finset.induction_on with
      | empty =>
        intro u _; simp only [Finset.prod_empty]; exact differentiableWithinAt_const (1 : ℂ)
      | @insert c s hc ih =>
        intro u hu
        have hf1 := ((differentiableOn_thetaChar c.1.1 c.1.2 u hu).pow 8).mul (ih u hu)
        exact hf1.congr (fun v _ => Finset.prod_insert hc) (Finset.prod_insert hc)
    exact this Finset.univ
  have hdiff : DifferentiableOn ℂ (fun u => f (symmOfUpper u))
      {u | symmOfUpper u ∈ SiegelUpperHalfSpace g} :=
    (hdiffE.pow α).mul (hdiffF.pow β)
  have hET : ∀ S : Matrix (Fin g) (Fin g) ℤ, S.IsSymm → ∀ Z,
      igusaE g (Z + S.map (Int.cast : ℤ → ℂ)) = igusaE g Z := fun S hS Z => by
    dsimp only [igusaE]
    simp_rw [thetaChar_pow8_add_symm hS]
    exact Equiv.sum_comp (tCharEquiv S hS) (fun c => thetaChar c.1.1 c.1.2 Z ^ 8)
  have hFT : ∀ S : Matrix (Fin g) (Fin g) ℤ, S.IsSymm → ∀ Z,
      igusaF g (Z + S.map (Int.cast : ℤ → ℂ)) = igusaF g Z := fun S hS Z => by
    dsimp only [igusaF]
    simp_rw [thetaChar_pow8_add_symm hS]
    exact Equiv.prod_comp (tCharEquiv S hS) (fun c => thetaChar c.1.1 c.1.2 Z ^ 8)
  have hEU : ∀ A A' : Matrix (Fin g) (Fin g) ℤ, A * A' = 1 → A' * A = 1 → ∀ Z,
      igusaE g (A.map (Int.cast : ℤ → ℂ) * Z * A.transpose.map (Int.cast : ℤ → ℂ)) =
        igusaE g Z := fun A A' h1 h2 Z => by
    dsimp only [igusaE]
    simp_rw [thetaChar_pow8_conj h1 h2]
    exact Equiv.sum_comp (uCharEquiv A A' h1 h2) (fun c => thetaChar c.1.1 c.1.2 Z ^ 8)
  have hFU : ∀ A A' : Matrix (Fin g) (Fin g) ℤ, A * A' = 1 → A' * A = 1 → ∀ Z,
      igusaF g (A.map (Int.cast : ℤ → ℂ) * Z * A.transpose.map (Int.cast : ℤ → ℂ)) =
        igusaF g Z := fun A A' h1 h2 Z => by
    dsimp only [igusaF]
    simp_rw [thetaChar_pow8_conj h1 h2]
    exact Equiv.prod_comp (uCharEquiv A A' h1 h2) (fun c => thetaChar c.1.1 c.1.2 Z ^ 8)
  have hES : ∀ Z ∈ SiegelUpperHalfSpace g, igusaE g (-Z⁻¹) = Z.det ^ 4 * igusaE g Z :=
    fun Z hZ => by
      dsimp only [igusaE]
      have h1 : (∑ c : EvenChar g, thetaChar c.1.1 c.1.2 (-Z⁻¹) ^ 8) =
          Z.det ^ 4 * ∑ c : EvenChar g, thetaChar c.1.2 c.1.1 Z ^ 8 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => thetaChar_pow8_neg_inv c.1.1 c.1.2 hZ
      rw [h1]
      exact congrArg (Z.det ^ 4 * ·)
        (Equiv.sum_comp swapChar (fun c : EvenChar g => thetaChar c.1.1 c.1.2 Z ^ 8))
  have hFS : ∀ Z ∈ SiegelUpperHalfSpace g,
      igusaF g (-Z⁻¹) = Z.det ^ (4 * Fintype.card (EvenChar g)) * igusaF g Z :=
    fun Z hZ => by
      dsimp only [igusaF]
      have h1 : (∏ c : EvenChar g, thetaChar c.1.1 c.1.2 (-Z⁻¹) ^ 8) =
          Z.det ^ (4 * Fintype.card (EvenChar g)) *
            ∏ c : EvenChar g, thetaChar c.1.2 c.1.1 Z ^ 8 := by
        have hp : (∏ c : EvenChar g, thetaChar c.1.1 c.1.2 (-Z⁻¹) ^ 8) =
            ∏ c : EvenChar g, (Z.det ^ 4 * thetaChar c.1.2 c.1.1 Z ^ 8) :=
          Finset.prod_congr rfl fun c _ => thetaChar_pow8_neg_inv c.1.1 c.1.2 hZ
        rw [hp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul]
      rw [h1]
      exact congrArg (Z.det ^ (4 * Fintype.card (EvenChar g)) * ·)
        (Equiv.prod_comp swapChar (fun c : EvenChar g => thetaChar c.1.1 c.1.2 Z ^ 8))
  have hk_even : Even k := ⟨2 * α + 2 * Fintype.card (EvenChar g) * β, by dsimp only [k]; ring⟩
  refine ⟨hdiff, modular_of_generators hk_even f
    (fun S hS Z _ => by dsimp only [f]; rw [hET S hS, hFT S hS])
    (fun A A' h1 h2 Z _ => by dsimp only [f]; rw [hEU A A' h1 h2, hFU A A' h1 h2])
    (fun Z hZ => by
      dsimp only [f, k]
      rw [hES Z hZ, hFS Z hZ, mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]
      ring)⟩

/-! ### Section 6. Fourier expansion over `EvenPosSemidef g` and exact vanishing order -/

/-- Rank-1 symmetric PSD integer matrix `(2 n + a)(2 n + a)ᵀ`. -/
private def vecGram {g : ℕ} (a : Fin g → Fin 2) (n : Fin g → ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  fun i j => (2 * n i + ((a i).1 : ℤ)) * (2 * n j + ((a j).1 : ℤ))

/-- Phase factor `exp(i π (n + a/2) · b)` of `ϑ_{a, b}`. -/
private noncomputable def vecPhase {g : ℕ} (a b : Fin g → Fin 2) (n : Fin g → ℤ) : ℂ :=
  Complex.exp (I * (Real.pi : ℂ) *
    ∑ i : Fin g, ((n i : ℂ) + ((a i).1 : ℂ) / 2) * ((b i).1 : ℂ))

/-- Quarter-integral exponential `q₄(T, Z) = exp((i π / 4) tr(T Z))`. -/
private noncomputable def qExp4 {g : ℕ} (T : Matrix (Fin g) (Fin g) ℤ)
    (Z : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  Complex.exp ((I * (Real.pi : ℂ) / 4) * (T.map (Int.cast : ℤ → ℂ) * Z).trace)

private lemma qExp4_add {g : ℕ} (T₁ T₂ : Matrix (Fin g) (Fin g) ℤ)
    (Z : Matrix (Fin g) (Fin g) ℂ) :
    qExp4 (T₁ + T₂) Z = qExp4 T₁ Z * qExp4 T₂ Z := by
  dsimp only [qExp4]
  rw [← Complex.exp_add]; congr 1
  have : (T₁ + T₂).map (Int.cast : ℤ → ℂ) =
      T₁.map (Int.cast : ℤ → ℂ) + T₂.map (Int.cast : ℤ → ℂ) := by ext i j; simp
  rw [this, Matrix.add_mul, Matrix.trace_add, mul_add]

private lemma thetaCharTerm_eq_qExp4 {g : ℕ} (a b : Fin g → Fin 2)
    (Z : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) :
    thetaCharTerm a b Z n = vecPhase a b n * qExp4 (vecGram a n) Z := by
  dsimp only [thetaCharTerm, vecPhase, qExp4, vecGram]
  rw [← Complex.exp_add]; congr 1
  simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply,
    vecGram, Finset.mul_sum, mul_add]
  rw [add_comm]; congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring

/-- Finiteness of `{n : Fin g → ℤ | vecGram a n = T}` for every `T : M_g(ℤ)`. -/
private noncomputable def vecGramFiber {g : ℕ} (a : Fin g → Fin 2) (T : Matrix (Fin g) (Fin g) ℤ) :
    Finset (Fin g → ℤ) :=
  let B : ℕ := (Finset.univ.sup fun i : Fin g => (T i i).natAbs) + 1
  (Fintype.piFinset fun _ : Fin g => Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
    (fun n => vecGram a n = T)

private lemma mem_vecGramFiber {g : ℕ} (a : Fin g → Fin 2) (T : Matrix (Fin g) (Fin g) ℤ)
    (n : Fin g → ℤ) : n ∈ vecGramFiber a T ↔ vecGram a n = T := by
  simp only [vecGramFiber, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro hT i
  set B : ℕ := (Finset.univ.sup fun j : Fin g => (T j j).natAbs) + 1
  have hdiag : (2 * n i + ((a i).1 : ℤ)) * (2 * n i + ((a i).1 : ℤ)) = T i i :=
    congr_fun (congr_fun hT i) i
  have hleB : (T i i).natAbs ≤ B - 1 :=
    Finset.le_sup (f := fun j : Fin g => (T j j).natAbs) (Finset.mem_univ i)
  have hsq : (2 * n i + ((a i).1 : ℤ)) ^ 2 ≤ (B : ℤ) ^ 2 := by
    have h1 : T i i ≤ ((T i i).natAbs : ℤ) := Int.le_natAbs
    have h2 : ((T i i).natAbs : ℤ) ≤ (B : ℤ) := by omega
    have h3 : (B : ℤ) ≤ (B : ℤ) ^ 2 := by nlinarith [show (1 : ℤ) ≤ (B : ℤ) by omega]
    nlinarith
  have habs : |2 * n i + ((a i).1 : ℤ)| ≤ (B : ℤ) := by
    have : |2 * n i + ((a i).1 : ℤ)| ^ 2 ≤ (B : ℤ) ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (2 * n i + ((a i).1 : ℤ)), show (0 : ℤ) ≤ (B : ℤ) by omega]
  have ha0 : (0 : ℤ) ≤ ((a i).1 : ℤ) := Nat.cast_nonneg _
  have ha1 : ((a i).1 : ℤ) ≤ 1 := by exact_mod_cast (show (a i).1 ≤ 1 by omega)
  rw [abs_le] at habs; omega

/-- Single-factor quarter-integral Fourier coefficient `d_{a, b}(T)`. -/
private noncomputable def singleCoeff {g : ℕ} (a b : Fin g → Fin 2)
    (T : Matrix (Fin g) (Fin g) ℤ) : ℂ :=
  ∑ n ∈ vecGramFiber a T, vecPhase a b n

private def IsSymmPSDInt {g : ℕ} (T : Matrix (Fin g) (Fin g) ℤ) : Prop :=
  T.IsSymm ∧ (T.map (Int.cast : ℤ → ℝ)).PosSemidef

private lemma isSymmPSDInt_zero (g : ℕ) : IsSymmPSDInt (0 : Matrix (Fin g) (Fin g) ℤ) :=
  ⟨Matrix.isSymm_zero, by simpa using Matrix.PosSemidef.zero⟩

private lemma isSymmPSDInt_add {g : ℕ} {T₁ T₂ : Matrix (Fin g) (Fin g) ℤ}
    (h₁ : IsSymmPSDInt T₁) (h₂ : IsSymmPSDInt T₂) : IsSymmPSDInt (T₁ + T₂) := by
  refine ⟨h₁.1.add h₂.1, ?_⟩
  have : (T₁ + T₂).map (Int.cast : ℤ → ℝ) =
      T₁.map (Int.cast : ℤ → ℝ) + T₂.map (Int.cast : ℤ → ℝ) := by ext i j; simp
  rw [this]; exact h₁.2.add h₂.2

private lemma isSymmPSDInt_vecGram {g : ℕ} (a : Fin g → Fin 2) (n : Fin g → ℤ) :
    IsSymmPSDInt (vecGram a n) := by
  have hs : (vecGram a n).IsSymm := by ext i j; simp [vecGram, mul_comm]
  refine ⟨hs, ?_⟩
  have hh : ((vecGram a n).map (Int.cast : ℤ → ℝ)).IsHermitian := by
    ext i j; simp [vecGram, mul_comm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hh, fun x => ?_⟩
  simp only [star_trivial]
  have heq : dotProduct x (((vecGram a n).map (Int.cast : ℤ → ℝ)).mulVec x) =
      (∑ i : Fin g, ((2 * n i + ((a i).1 : ℤ) : ℤ) : ℝ) * x i) ^ 2 := by
    simp only [dotProduct, mulVec, Matrix.map_apply, vecGram, Int.cast_mul, sq,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [heq]; exact sq_nonneg _

private lemma singleCoeff_support {g : ℕ} (a b : Fin g → Fin 2) {T : Matrix (Fin g) (Fin g) ℤ}
    (h : singleCoeff a b T ≠ 0) :
    ∃ n : Fin g → ℤ, vecGram a n = T := by
  obtain ⟨n, hn, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨n, (mem_vecGramFiber a T n).mp hn⟩

/-- Absolute quarter-integral Fourier representation package on `ℍ_g`. -/
private def HasQuarterFourier {g : ℕ} (f : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (C : Matrix (Fin g) (Fin g) ℤ → ℂ) : Prop :=
  (∀ T, C T ≠ 0 → IsSymmPSDInt T) ∧
    (∀ Z ∈ SiegelUpperHalfSpace g, Summable (fun T => ‖C T * qExp4 T Z‖)) ∧
    (∀ Z ∈ SiegelUpperHalfSpace g, HasSum (fun T => C T * qExp4 T Z) (f Z))

private lemma hasQuarterFourier_thetaChar {g : ℕ} (a b : Fin g → Fin 2) :
    HasQuarterFourier (thetaChar a b) (singleCoeff a b) := by
  refine ⟨fun T hT => ?_, fun Z hZ => ?_, fun Z hZ => ?_⟩
  · obtain ⟨n, rfl⟩ := singleCoeff_support a b hT
    exact isSymmPSDInt_vecGram a n
  · have hs : Summable (fun n : Fin g → ℤ => ‖thetaCharTerm a b Z n‖) :=
      summable_thetaCharTerm a b hZ
    have hfib := hs.hasSum.tsum_fiberwise (fun n : Fin g → ℤ => vecGram a n)
    have hmaj : Summable (fun T : Matrix (Fin g) (Fin g) ℤ =>
        ∑' n : (fun n => vecGram a n) ⁻¹' {T}, ‖thetaCharTerm a b Z n.1‖) := hfib.summable
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun T => ?_) hmaj
    let _ : Fintype ((fun n => vecGram a n) ⁻¹' {T}) :=
      Fintype.ofFinset (vecGramFiber a T) fun n => mem_vecGramFiber a T n
    rw [tsum_fintype]
    have hsum_eq : (∑ n : (fun n => vecGram a n) ⁻¹' {T}, ‖thetaCharTerm a b Z n.1‖) =
        ∑ n ∈ vecGramFiber a T, ‖vecPhase a b n * qExp4 T Z‖ := by
      refine Finset.sum_bij (fun x _ => x.1)
        (fun x _ => (mem_vecGramFiber a T x.1).mpr x.2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun n hn => ⟨⟨n, (mem_vecGramFiber a T n).mp hn⟩, Finset.mem_univ _, rfl⟩)
        (fun x _ => by rw [thetaCharTerm_eq_qExp4, show vecGram a x.1 = T from x.2])
    rw [hsum_eq]; dsimp only [singleCoeff]; rw [Finset.sum_mul]
    exact norm_sum_le _ _
  · have hs : Summable (fun n : Fin g → ℤ => thetaCharTerm a b Z n) :=
      (summable_thetaCharTerm a b hZ).of_norm
    have hfib := hs.hasSum.tsum_fiberwise (fun n : Fin g → ℤ => vecGram a n)
    refine hfib.congr_fun fun T => ?_
    let _ : Fintype ((fun n => vecGram a n) ⁻¹' {T}) :=
      Fintype.ofFinset (vecGramFiber a T) fun n => mem_vecGramFiber a T n
    let p : (Fin g → ℤ) → Prop := fun n => n ∈ (fun n => vecGram a n) ⁻¹' {T}
    let _ : DecidablePred p := Classical.decPred p
    rw [tsum_eq_sum (s := (vecGramFiber a T).subtype p)
      (fun x hx => absurd (Finset.mem_subtype.mpr ((mem_vecGramFiber a T x.1).mpr x.2)) hx)]
    have hsub_sum : (∑ x ∈ (vecGramFiber a T).subtype p, thetaCharTerm a b Z x.1) =
        ∑ n ∈ vecGramFiber a T, thetaCharTerm a b Z n :=
      Finset.sum_subtype_of_mem (fun n => thetaCharTerm a b Z n)
        (fun n hn => (mem_vecGramFiber a T n).mp hn)
    dsimp only [singleCoeff]; rw [hsub_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n hn => by
      rw [thetaCharTerm_eq_qExp4, (mem_vecGramFiber a T n).mp hn]

/-- Finiteness of PSD integer decompositions `T₁ + T₂ = T` (since `0 ≤ T_r i i ≤ T i i` and
`|T_r i j| ≤ T i i + T j j`). -/
private lemma isSymmPSDInt_entry_bound {g : ℕ} {T : Matrix (Fin g) (Fin g) ℤ}
    (hT : IsSymmPSDInt T) :
    (∀ i, 0 ≤ T i i) ∧ ∀ i j, |T i j| ≤ T i i + T j j := by
  have hdiag : ∀ i : Fin g, 0 ≤ T i i := fun i => by
    have h := hT.2.re_dotProduct_nonneg (Pi.single i (1 : ℝ))
    have h1 : (0 : ℝ) ≤ (T i i : ℝ) := by simpa [dotProduct, mulVec, Pi.single_apply] using h
    exact_mod_cast h1
  refine ⟨hdiag, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij; rw [abs_of_nonneg (hdiag i)]; linarith [hdiag i]
  · have hsym : T j i = T i j := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hT.1 i) j
    have hpm : ∀ s : ℝ, |s| = 1 → 0 ≤ (T i i : ℝ) + (T j j : ℝ) + 2 * s * (T i j : ℝ) := by
      intro s hs
      let x : Fin g → ℝ := fun k => if k = i then 1 else if k = j then s else 0
      have h := hT.2.re_dotProduct_nonneg x
      have heval : dotProduct x (((T.map (Int.cast : ℤ → ℝ))).mulVec x) =
          (T i i : ℝ) + s ^ 2 * (T j j : ℝ) + 2 * s * (T i j : ℝ) := by
        have hpair : Finset.univ.filter (fun k : Fin g => k = i ∨ k = j) = {i, j} := by
          ext k; simp
        simp only [dotProduct, mulVec, Matrix.map_apply, x]
        have hsum : ∀ f : Fin g → ℝ, (∀ k, k ≠ i → k ≠ j → f k = 0) →
            (∑ k : Fin g, f k) = f i + f j := fun f hf => by
          rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin g)))
            (fun k _ hk => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              exact hf k hk.1 hk.2),
            Finset.sum_pair hij]
        rw [hsum _ (fun k hki hkj => by simp [hki, hkj])]
        simp only [if_true, if_neg hij, if_neg (Ne.symm hij), one_mul]
        rw [hsum _ (fun k hki hkj => by simp [hki, hkj]),
          hsum _ (fun k hki hkj => by simp [hki, hkj])]
        simp only [if_true, if_neg hij, if_neg (Ne.symm hij), hsym]; ring
      have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
      simp only [RCLike.re_to_real] at h
      have : star x = x := rfl
      rw [this, heval, hs2, one_mul] at h; exact h
    have hp := hpm 1 (by norm_num)
    have hm := hpm (-1) (by norm_num)
    have habs : |(T i j : ℝ)| ≤ (T i i : ℝ) + (T j j : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    exact_mod_cast habs

/-- Finite box containing all `IsSymmPSDInt` matrices `T₁` with `T₁.trace ≤ B`. -/
private noncomputable def psdBox (g : ℕ) (B : ℕ) : Finset (Matrix (Fin g) (Fin g) ℤ) :=
  (Fintype.piFinset fun _ : Fin g × Fin g => Finset.Icc (-(2 * B : ℤ)) (2 * B : ℤ)).map
    ⟨fun f i j => f (i, j), fun _ _ h => funext fun ⟨i, j⟩ => congr_fun (congr_fun h i) j⟩

private lemma mem_psdBox_of_trace_le {g : ℕ} {T : Matrix (Fin g) (Fin g) ℤ}
    (hT : IsSymmPSDInt T) {B : ℕ} (hB : T.trace ≤ (B : ℤ)) : T ∈ psdBox g B := by
  obtain ⟨hdiag, hoff⟩ := isSymmPSDInt_entry_bound hT
  have hdi_le : ∀ i : Fin g, T i i ≤ (B : ℤ) := fun i =>
    le_trans (Finset.single_le_sum (f := fun j => T j j) (fun j _ => hdiag j) (Finset.mem_univ i))
      hB
  simp only [psdBox, Finset.mem_map]
  refine ⟨fun p => T p.1 p.2, Fintype.mem_piFinset.mpr fun ⟨i, j⟩ => Finset.mem_Icc.mpr ?_, rfl⟩
  have h := abs_le.mp (hoff i j)
  have hi := hdi_le i; have hj := hdi_le j
  constructor <;> linarith

/-- Convolution of two quarter-integral PSD-supported Fourier coefficients. -/
private noncomputable def convCoeff {g : ℕ} (C₁ C₂ : Matrix (Fin g) (Fin g) ℤ → ℂ)
    (T : Matrix (Fin g) (Fin g) ℤ) : ℂ :=
  if 0 ≤ T.trace then
    ∑ T₁ ∈ psdBox g T.trace.toNat, C₁ T₁ * C₂ (T - T₁)
  else 0

private lemma hasQuarterFourier_one (g : ℕ) :
    HasQuarterFourier (g := g) (fun _ => (1 : ℂ)) (fun T => if T = 0 then 1 else 0) := by
  refine ⟨fun T hT => ?_, fun Z _ => ?_, fun Z _ => ?_⟩
  · by_cases h0 : T = 0
    · subst h0; exact isSymmPSDInt_zero g
    · exact (hT (if_neg h0)).elim
  · refine summable_of_ne_finset_zero (s := {0}) fun T hT => ?_
    have hne : T ≠ 0 := fun h => hT (Finset.mem_singleton.mpr h)
    simp [hne]
  · have h0 : (if (0 : Matrix (Fin g) (Fin g) ℤ) = 0 then (1 : ℂ) else 0) * qExp4 0 Z = 1 := by
      simp [qExp4]
    have hs : HasSum (fun T : Matrix (Fin g) (Fin g) ℤ =>
        (if T = 0 then (1 : ℂ) else 0) * qExp4 T Z)
        ((if (0 : Matrix (Fin g) (Fin g) ℤ) = 0 then (1 : ℂ) else 0) * qExp4 0 Z) :=
      hasSum_single 0 fun T hT => by rw [if_neg hT, zero_mul]
    rwa [h0] at hs

private lemma hasQuarterFourier_add {g : ℕ} {f₁ f₂ : Matrix (Fin g) (Fin g) ℂ → ℂ}
    {C₁ C₂ : Matrix (Fin g) (Fin g) ℤ → ℂ}
    (h₁ : HasQuarterFourier f₁ C₁) (h₂ : HasQuarterFourier f₂ C₂) :
    HasQuarterFourier (fun Z => f₁ Z + f₂ Z) (fun T => C₁ T + C₂ T) := by
  refine ⟨fun T hT => ?_, fun Z hZ => ?_, fun Z hZ => ?_⟩
  · by_cases h : C₁ T = 0
    · exact h₂.1 T fun h' => hT (by simp [h, h'])
    · exact h₁.1 T h
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun T => by rw [add_mul]; exact norm_add_le _ _)
      ((h₁.2.1 Z hZ).add (h₂.2.1 Z hZ))
  · simpa only [add_mul] using (h₁.2.2 Z hZ).add (h₂.2.2 Z hZ)

private lemma hasSum_add_conv {α : Type} [AddCommGroup α] {u v : α → ℂ} {su sv : ℂ}
    (hu : Summable fun x => ‖u x‖) (hv : Summable fun x => ‖v x‖)
    (hsu : HasSum u su) (hsv : HasSum v sv)
    (box : α → Finset α)
    (hbox : ∀ t a b, a + b = t → u a ≠ 0 → v b ≠ 0 → a ∈ box t) :
    Summable (fun t => ‖∑ a ∈ box t, u a * v (t - a)‖) ∧
      HasSum (fun t => ∑ a ∈ box t, u a * v (t - a)) (su * sv) := by
  have hprod_n : Summable (fun p : α × α => ‖u p.1‖ * ‖v p.2‖) :=
    hu.mul_of_nonneg hv (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hpn : Summable (fun p : α × α => ‖u p.1 * v p.2‖) :=
    hprod_n.congr fun p => (norm_mul _ _).symm
  let emb (t : α) : α ↪ ((fun p : α × α => p.1 + p.2) ⁻¹' {t}) :=
    ⟨fun a => ⟨(a, t - a), add_sub_cancel a t⟩,
     fun _ _ h => (Prod.mk.inj (congrArg Subtype.val h)).1⟩
  refine ⟨?_, ?_⟩
  · have hfib := hprod_n.hasSum.tsum_fiberwise (fun p : α × α => p.1 + p.2)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => ?_) hfib.summable
    refine le_trans (norm_sum_le _ _) ?_
    have hle : (∑ a ∈ box t, ‖u a * v (t - a)‖) =
        ∑ x ∈ (box t).map (emb t), ‖u x.1.1‖ * ‖v x.1.2‖ := by
      rw [Finset.sum_map]; exact Finset.sum_congr rfl fun a _ => norm_mul _ _
    rw [hle]
    exact (hprod_n.subtype _).sum_le_tsum ((box t).map (emb t))
      fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · have hpe : (∑' p : α × α, u p.1 * v p.2) = su * sv := by
      rw [← hsu.tsum_eq, ← hsv.tsum_eq, ← tsum_mul_tsum_of_summable_norm hu hv]
    have hf := hpn.of_norm.hasSum.tsum_fiberwise (fun p : α × α => p.1 + p.2)
    rw [hpe] at hf
    refine hf.congr_fun fun t => ?_
    have hvan : ∀ x : (fun p : α × α => p.1 + p.2) ⁻¹' {t},
        x ∉ (box t).map (emb t) → u x.1.1 * v x.1.2 = 0 := by
      rintro ⟨⟨a, b⟩, hsum⟩ hnot
      by_cases ha : u a = 0
      · simp [ha]
      · by_cases hb : v b = 0
        · simp [hb]
        · exfalso; apply hnot
          have hab : a + b = t := hsum
          have hb_eq : b = t - a := eq_sub_of_add_eq' hab
          exact Finset.mem_map.mpr
            ⟨a, hbox t a b hab ha hb, Subtype.ext (Prod.ext rfl hb_eq.symm)⟩
    rw [tsum_eq_sum hvan, Finset.sum_map]; rfl

private lemma hasQuarterFourier_mul {g : ℕ} {f₁ f₂ : Matrix (Fin g) (Fin g) ℂ → ℂ}
    {C₁ C₂ : Matrix (Fin g) (Fin g) ℤ → ℂ}
    (h₁ : HasQuarterFourier f₁ C₁) (h₂ : HasQuarterFourier f₂ C₂) :
    HasQuarterFourier (fun Z => f₁ Z * f₂ Z) (convCoeff C₁ C₂) := by
  have hmem_pair : ∀ (T T₁ T₂ : Matrix (Fin g) (Fin g) ℤ),
      T₁ + T₂ = T → C₁ T₁ ≠ 0 → C₂ T₂ ≠ 0 →
        0 ≤ T.trace ∧ T₁ ∈ psdBox g T.trace.toNat := by
    intro T T₁ T₂ hsum hc1 hc2
    have hp1 := h₁.1 T₁ hc1; have hp2 := h₂.1 T₂ hc2
    have htr1 : 0 ≤ T₁.trace := Finset.sum_nonneg fun i _ => (isSymmPSDInt_entry_bound hp1).1 i
    have htr2 : 0 ≤ T₂.trace := Finset.sum_nonneg fun i _ => (isSymmPSDInt_entry_bound hp2).1 i
    have htr : T.trace = T₁.trace + T₂.trace := by rw [← hsum, Matrix.trace_add]
    have htr0 : 0 ≤ T.trace := by linarith
    refine ⟨htr0, mem_psdBox_of_trace_le hp1 ?_⟩
    rw [Int.toNat_of_nonneg htr0]; linarith
  refine ⟨fun T hT => ?_, fun Z hZ => ?_, fun Z hZ => ?_⟩
  · dsimp only [convCoeff] at hT
    split_ifs at hT with htr
    · obtain ⟨T₁, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
      have hsub : T₁ + (T - T₁) = T := add_sub_cancel T₁ T
      rw [← hsub]
      exact isSymmPSDInt_add (h₁.1 T₁ (left_ne_zero_of_mul hne))
        (h₂.1 (T - T₁) (right_ne_zero_of_mul hne))
    · exact (hT rfl).elim
  · let box (T : Matrix (Fin g) (Fin g) ℤ) : Finset (Matrix (Fin g) (Fin g) ℤ) :=
      if 0 ≤ T.trace then psdBox g T.trace.toNat else ∅
    have hbox : ∀ T T₁ T₂, T₁ + T₂ = T →
        C₁ T₁ * qExp4 T₁ Z ≠ 0 → C₂ T₂ * qExp4 T₂ Z ≠ 0 → T₁ ∈ box T := by
      intro T T₁ T₂ hs hu hv
      obtain ⟨h0, hm⟩ := hmem_pair T T₁ T₂ hs (left_ne_zero_of_mul hu) (left_ne_zero_of_mul hv)
      dsimp only [box]; rw [if_pos h0]; exact hm
    have hsum_eq : ∀ T, (∑ T₁ ∈ box T,
        (C₁ T₁ * qExp4 T₁ Z) * (C₂ (T - T₁) * qExp4 (T - T₁) Z)) =
        convCoeff C₁ C₂ T * qExp4 T Z := fun T => by
      dsimp only [box, convCoeff]
      by_cases h0 : 0 ≤ T.trace
      · rw [if_pos h0, if_pos h0, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T₁ _ => ?_
        have hq : qExp4 T₁ Z * qExp4 (T - T₁) Z = qExp4 T Z := by
          rw [← qExp4_add, add_sub_cancel]
        rw [← hq]; ring
      · rw [if_neg h0, if_neg h0, Finset.sum_empty, zero_mul]
    have hc := (hasSum_add_conv (h₁.2.1 Z hZ) (h₂.2.1 Z hZ)
      (h₁.2.2 Z hZ) (h₂.2.2 Z hZ) box hbox).1
    exact hc.congr fun T => congrArg norm (hsum_eq T)
  · let box (T : Matrix (Fin g) (Fin g) ℤ) : Finset (Matrix (Fin g) (Fin g) ℤ) :=
      if 0 ≤ T.trace then psdBox g T.trace.toNat else ∅
    have hbox : ∀ T T₁ T₂, T₁ + T₂ = T →
        C₁ T₁ * qExp4 T₁ Z ≠ 0 → C₂ T₂ * qExp4 T₂ Z ≠ 0 → T₁ ∈ box T := by
      intro T T₁ T₂ hs hu hv
      obtain ⟨h0, hm⟩ := hmem_pair T T₁ T₂ hs (left_ne_zero_of_mul hu) (left_ne_zero_of_mul hv)
      dsimp only [box]; rw [if_pos h0]; exact hm
    have hsum_eq : ∀ T, (∑ T₁ ∈ box T,
        (C₁ T₁ * qExp4 T₁ Z) * (C₂ (T - T₁) * qExp4 (T - T₁) Z)) =
        convCoeff C₁ C₂ T * qExp4 T Z := fun T => by
      dsimp only [box, convCoeff]
      by_cases h0 : 0 ≤ T.trace
      · rw [if_pos h0, if_pos h0, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T₁ _ => ?_
        have hq : qExp4 T₁ Z * qExp4 (T - T₁) Z = qExp4 T Z := by
          rw [← qExp4_add, add_sub_cancel]
        rw [← hq]; ring
      · rw [if_neg h0, if_neg h0, Finset.sum_empty, zero_mul]
    exact ((hasSum_add_conv (h₁.2.1 Z hZ) (h₂.2.1 Z hZ)
      (h₁.2.2 Z hZ) (h₂.2.2 Z hZ) box hbox).2).congr_fun fun T => (hsum_eq T).symm

private lemma hasQuarterFourier_pow {g : ℕ} {f : Matrix (Fin g) (Fin g) ℂ → ℂ}
    {C : Matrix (Fin g) (Fin g) ℤ → ℂ} (hf : HasQuarterFourier f C) :
    ∀ n : ℕ, ∃ Cn : Matrix (Fin g) (Fin g) ℤ → ℂ,
      HasQuarterFourier (fun Z => f Z ^ n) Cn ∧
      (∀ (v : ℤ), (∀ T, C T ≠ 0 → v ≤ T.trace) →
        ∀ T, Cn T ≠ 0 → (n : ℤ) * v ≤ T.trace) ∧
      (∀ (d : ℕ) (x : Fin g → ℤ), (∀ T, C T ≠ 0 → (d : ℤ) ≤ dotProduct x (T.mulVec x)) →
        ∀ T, Cn T ≠ 0 → ((n * d : ℕ) : ℤ) ≤ dotProduct x (T.mulVec x)) ∧
      (∀ (M₀ : Matrix (Fin g) (Fin g) ℤ) (enc : Matrix (Fin g) (Fin g) ℤ → Lex (Fin (g * g) → ℤ)),
        (∀ A B, enc (A + B) = enc A + enc B) →
        (∀ T, C T ≠ 0 → M₀.trace ≤ T.trace) →
        (∀ T, C T ≠ 0 → T.trace = M₀.trace → T ≠ M₀ → enc M₀ < enc T) →
        Cn (n • M₀) = (C M₀) ^ n ∧
          (∀ T, Cn T ≠ 0 → T.trace = (n • M₀).trace → T ≠ n • M₀ → enc (n • M₀) < enc T)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun T => if T = 0 then 1 else 0, ?_, ?_, ?_, ?_⟩
    · simpa only [pow_zero] using hasQuarterFourier_one g
    · intro v _ T hT; by_cases h0 : T = 0 <;> simp_all
    · intro d x _ T hT; by_cases h0 : T = 0 <;> simp_all
    · intro M₀ enc _ _ _
      refine ⟨by simp, fun T hT _ hne => ?_⟩
      simp only [zero_smul] at hne; exact (hT (if_neg hne)).elim
  | succ m ih =>
    obtain ⟨Cm, hCm, htrm, hquadm, hlexm⟩ := ih
    refine ⟨convCoeff Cm C, ?_, ?_, ?_, ?_⟩
    · simpa only [pow_succ] using hasQuarterFourier_mul hCm hf
    · intro v hv T hT
      dsimp only [convCoeff] at hT; split_ifs at hT with htr
      · obtain ⟨T₁, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
        have h1 := htrm v hv T₁ (left_ne_zero_of_mul hne)
        have h2 := hv (T - T₁) (right_ne_zero_of_mul hne)
        have : T.trace = T₁.trace + (T - T₁).trace := by
          rw [← Matrix.trace_add, add_sub_cancel]
        push_cast at h1 ⊢; linarith
      · exact (hT rfl).elim
    · intro d x hx T hT
      dsimp only [convCoeff] at hT; split_ifs at hT with htr
      · obtain ⟨T₁, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
        have h1 := hquadm d x hx T₁ (left_ne_zero_of_mul hne)
        have h2 := hx (T - T₁) (right_ne_zero_of_mul hne)
        have : dotProduct x (T.mulVec x) =
            dotProduct x (T₁.mulVec x) + dotProduct x ((T - T₁).mulVec x) := by
          rw [← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel]
        push_cast at h1 ⊢; linarith
      · exact (hT rfl).elim
    · intro M₀ enc henc htr0 hmin0
      obtain ⟨hCm_val, hCm_min⟩ := hlexm M₀ enc henc htr0 hmin0
      have htr_m : ∀ T, Cm T ≠ 0 → (m • M₀).trace ≤ T.trace := fun T hT => by
        rw [Matrix.trace_smul, nsmul_eq_mul]
        exact htrm M₀.trace htr0 T hT
      have hstep : ∀ T T₁, Cm T₁ ≠ 0 → C (T - T₁) ≠ 0 → T.trace = ((m + 1) • M₀).trace →
          (T₁ = m • M₀ ∧ T - T₁ = M₀) ∨ enc ((m + 1) • M₀) < enc T := by
        intro T T₁ hc1 hc2 htrT
        have h1 := htr_m T₁ hc1
        have h2 := htr0 (T - T₁) hc2
        have hsum_tr : T₁.trace + (T - T₁).trace = (m • M₀).trace + M₀.trace := by
          rw [← Matrix.trace_add, add_sub_cancel, htrT, succ_nsmul, Matrix.trace_add]
        have he1 : T₁.trace = (m • M₀).trace := by linarith
        have he2 : (T - T₁).trace = M₀.trace := by linarith
        have hle1 : enc (m • M₀) ≤ enc T₁ :=
          if h : T₁ = m • M₀ then h ▸ le_rfl else (hCm_min T₁ hc1 he1 h).le
        have hle2 : enc M₀ ≤ enc (T - T₁) :=
          if h : T - T₁ = M₀ then h ▸ le_rfl else (hmin0 (T - T₁) hc2 he2 h).le
        have henc_sum : enc ((m + 1) • M₀) = enc (m • M₀) + enc M₀ := by
          rw [succ_nsmul, henc]
        have henc_T : enc T = enc T₁ + enc (T - T₁) := by
          rw [← henc, add_sub_cancel]
        by_cases ha : T₁ = m • M₀
        · by_cases hb : T - T₁ = M₀
          · exact Or.inl ⟨ha, hb⟩
          · right; rw [henc_sum, henc_T, ha]
            exact add_lt_add_right (hmin0 (T - m • M₀) (ha ▸ hc2) (ha ▸ he2) (ha ▸ hb)) _
        · right; rw [henc_sum, henc_T]
          exact add_lt_add_of_lt_of_le (hCm_min T₁ hc1 he1 ha) hle2
      refine ⟨?_, fun T hT htrT hne => ?_⟩
      · by_cases hC0 : C M₀ = 0
        · have hrhs : C M₀ ^ (m + 1) = 0 := by rw [hC0, zero_pow (Nat.succ_ne_zero m)]
          rw [hrhs]; dsimp only [convCoeff]
          split_ifs with htr
          · refine Finset.sum_eq_zero fun T₁ _ => ?_
            by_cases hc1 : Cm T₁ = 0
            · simp [hc1]
            · by_cases hc2 : C ((((m + 1) • M₀) - T₁)) = 0
              · rw [hc2, mul_zero]
              · rcases hstep ((m + 1) • M₀) T₁ hc1 hc2 rfl with ⟨_, hb⟩ | hlt
                · exact (hc2 (hb.symm ▸ hC0)).elim
                · exact (lt_irrefl _ hlt).elim
          · rfl
        · have hM₀_psd : IsSymmPSDInt M₀ := hf.1 M₀ hC0
          have hm_psd : ∀ r : ℕ, IsSymmPSDInt (r • M₀) := fun r => by
            induction r with
            | zero => simpa using isSymmPSDInt_zero g
            | succ r ihr => rw [succ_nsmul]; exact isSymmPSDInt_add ihr hM₀_psd
          have htr_pos : 0 ≤ ((m + 1) • M₀).trace := by
            have h0 : 0 ≤ M₀.trace :=
              Finset.sum_nonneg fun i _ => (isSymmPSDInt_entry_bound hM₀_psd).1 i
            rw [Matrix.trace_smul, nsmul_eq_mul]; positivity
          have hmem : m • M₀ ∈ psdBox g ((m + 1) • M₀).trace.toNat := by
            refine mem_psdBox_of_trace_le (hm_psd m) ?_
            rw [Int.toNat_of_nonneg htr_pos, succ_nsmul, Matrix.trace_add]
            have h0 : 0 ≤ M₀.trace :=
              Finset.sum_nonneg fun i _ => (isSymmPSDInt_entry_bound hM₀_psd).1 i
            linarith
          dsimp only [convCoeff]; rw [if_pos htr_pos]
          rw [Finset.sum_eq_single (m • M₀)]
          · rw [succ_nsmul, add_sub_cancel_left, hCm_val, pow_succ]
          · intro T₁ _ hne1
            by_cases hc1 : Cm T₁ = 0
            · simp [hc1]
            · by_cases hc2 : C ((m + 1) • M₀ - T₁) = 0
              · rw [hc2, mul_zero]
              · rcases hstep ((m + 1) • M₀) T₁ hc1 hc2 rfl with ⟨ha, _⟩ | hlt
                · exact (hne1 ha).elim
                · exact (lt_irrefl _ hlt).elim
          · intro hnot; exact (hnot hmem).elim
      · dsimp only [convCoeff] at hT; split_ifs at hT with htr
        · obtain ⟨T₁, _, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
          rcases hstep T T₁ (left_ne_zero_of_mul hne1) (right_ne_zero_of_mul hne1) htrT
            with ⟨ha, hb⟩ | hlt
          · exfalso; apply hne
            rw [← add_sub_cancel T₁ T, hb, ha, ← succ_nsmul]
          · exact hlt
        · exact (hT rfl).elim

/-- Translation-averaging projection killing all `T` with `¬ (8 ∣ (T * S).trace)` while
preserving `HasQuarterFourier` for any translation-invariant `f`. -/
private noncomputable def avgProj {g : ℕ} (S : Matrix (Fin g) (Fin g) ℤ)
    (C : Matrix (Fin g) (Fin g) ℤ → ℂ) (T : Matrix (Fin g) (Fin g) ℤ) : ℂ :=
  ((8 : ℂ)⁻¹ * ∑ r ∈ Finset.range 8,
    Complex.exp ((I * (Real.pi : ℂ) / 4) * ((r : ℂ) * ((T * S).trace : ℂ)))) * C T

private lemma avgProj_apply {g : ℕ} (S : Matrix (Fin g) (Fin g) ℤ)
    (C : Matrix (Fin g) (Fin g) ℤ → ℂ) (T : Matrix (Fin g) (Fin g) ℤ) :
    avgProj S C T = if 8 ∣ (T * S).trace then C T else 0 := by
  dsimp only [avgProj]
  set m : ℤ := (T * S).trace
  by_cases hd : 8 ∣ m
  · rw [if_pos hd]
    obtain ⟨k, hk⟩ := hd
    have hone : ∀ r ∈ Finset.range 8,
        Complex.exp ((I * (Real.pi : ℂ) / 4) * ((r : ℂ) * (m : ℂ))) = 1 := fun r _ => by
      rw [hk, Int.cast_mul, Int.cast_ofNat,
        show (I * (Real.pi : ℂ) / 4) * ((r : ℂ) * (8 * (k : ℂ))) =
          I * (Real.pi : ℂ) * (2 * (((r : ℤ) * k : ℤ) : ℂ)) by push_cast; ring]
      exact exp_i_pi_two_mul_int _
    rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_range]
    norm_num
  · rw [if_neg hd]
    set ζ : ℂ := Complex.exp ((I * (Real.pi : ℂ) / 4) * (m : ℂ))
    have hpow : ∀ r : ℕ,
        Complex.exp ((I * (Real.pi : ℂ) / 4) * ((r : ℂ) * (m : ℂ))) = ζ ^ r := fun r => by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have hmul : (m : ℂ) = (8 * k : ℂ) := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hpi)
        linear_combination 4 * hk
      have hmz : m = 8 * k := by exact_mod_cast hmul
      exact hd ⟨k, hmz⟩
    have hζ8 : ζ ^ 8 = 1 := by
      dsimp only [ζ]
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using exp_i_pi_div4_pow8 m
    have hsum : (∑ r ∈ Finset.range 8,
        Complex.exp ((I * (Real.pi : ℂ) / 4) * ((r : ℂ) * (m : ℂ)))) = 0 := by
      simp_rw [hpow]
      rw [geom_sum_eq hζ_ne, hζ8, sub_self, zero_div]
    rw [hsum, mul_zero, zero_mul]

private lemma hasQuarterFourier_avgProj {g : ℕ} {f : Matrix (Fin g) (Fin g) ℂ → ℂ}
    {C : Matrix (Fin g) (Fin g) ℤ → ℂ} (hf : HasQuarterFourier f C)
    (hT_inv : ∀ S : Matrix (Fin g) (Fin g) ℤ, S.IsSymm → ∀ Z ∈ SiegelUpperHalfSpace g,
      f (Z + S.map (Int.cast : ℤ → ℂ)) = f Z)
    {S : Matrix (Fin g) (Fin g) ℤ} (hS : S.IsSymm) :
    HasQuarterFourier f (avgProj S C) := by
  refine ⟨fun T hT => ?_, fun Z hZ => ?_, fun Z hZ => ?_⟩
  · rw [avgProj_apply] at hT; split_ifs at hT with hd
    · exact hf.1 T hT
    · exact (hT rfl).elim
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun T => ?_) (hf.2.1 Z hZ)
    rw [avgProj_apply]; split_ifs
    · exact le_rfl
    · rw [zero_mul, norm_zero]; exact norm_nonneg _
  · have hshift : ∀ r : ℕ,
        HasSum (fun T => (Complex.exp ((I * (Real.pi : ℂ) / 4) *
          ((r : ℂ) * ((T * S).trace : ℂ))) * C T) * qExp4 T Z) (f Z) := fun r => by
      have hSr : ((r : ℤ) • S).IsSymm := by
        change ((r : ℤ) • S).transpose = (r : ℤ) • S; rw [Matrix.transpose_smul, hS.eq]
      have hZr : Z + ((r : ℤ) • S).map (Int.cast : ℤ → ℂ) ∈ SiegelUpperHalfSpace g := by
        refine ⟨hZ.1.add (by change _ = _; rw [← Matrix.transpose_map, hSr.eq]), ?_⟩
        have him : (Z + ((r : ℤ) • S).map (Int.cast : ℤ → ℂ)).map Complex.im =
            Z.map Complex.im := by ext i j; simp
        rw [him]; exact hZ.2
      have hs := hf.2.2 _ hZr
      rw [hT_inv ((r : ℤ) • S) hSr Z hZ] at hs
      refine hs.congr_fun fun T => ?_
      dsimp only [qExp4]
      have hcomm : ∀ e1 e2 c : ℂ, (e1 * c) * e2 = c * (e1 * e2) := fun _ _ _ => by ring
      rw [hcomm, ← Complex.exp_add]; congr 2
      have htr : (T.map (Int.cast : ℤ → ℂ) *
          (Z + ((r : ℤ) • S).map (Int.cast : ℤ → ℂ))).trace =
          (T.map (Int.cast : ℤ → ℂ) * Z).trace + (r : ℂ) * ((T * S).trace : ℂ) := by
        rw [Matrix.mul_add, Matrix.trace_add]; congr 1
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply,
          Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [htr, mul_add, add_comm]
    have hsum : HasSum (fun T => ∑ r ∈ Finset.range 8,
        (Complex.exp ((I * (Real.pi : ℂ) / 4) * ((r : ℂ) * ((T * S).trace : ℂ))) * C T) *
          qExp4 T Z) (∑ _r ∈ Finset.range 8, f Z) :=
      hasSum_sum fun r _ => hshift r
    have hsc := hsum.const_smul ((8 : ℂ)⁻¹)
    have hrhs : (8 : ℂ)⁻¹ • (∑ _r ∈ Finset.range 8, f Z) = f Z := by
      simp [smul_eq_mul]
    rw [hrhs] at hsc
    refine hsc.congr_fun fun T => ?_
    dsimp only [avgProj, smul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

/-- Upgrade a translation-invariant `HasQuarterFourier f C` to a genuine Fourier expansion
over `EvenPosSemidef g`, preserving all values at `8 • M` and support in `C`. -/
private lemma upgrade_to_evenPosSemidef {g : ℕ} {f : Matrix (Fin g) (Fin g) ℂ → ℂ}
    {C : Matrix (Fin g) (Fin g) ℤ → ℂ} (hf : HasQuarterFourier f C)
    (hT_inv : ∀ S : Matrix (Fin g) (Fin g) ℤ, S.IsSymm → ∀ Z ∈ SiegelUpperHalfSpace g,
      f (Z + S.map (Int.cast : ℤ → ℂ)) = f Z) :
    ∃ a : EvenPosSemidef g → ℂ,
      (∀ Z ∈ SiegelUpperHalfSpace g,
        HasSum (fun T : EvenPosSemidef g =>
          a T * Complex.exp (I * (Real.pi : ℂ) *
            (T.1.map (Int.cast : ℤ → ℂ) * Z).trace)) (f Z)) ∧
      (∀ T : EvenPosSemidef g, a T ≠ 0 → C ((4 : ℤ) • T.1) ≠ 0) ∧
      (∀ T : EvenPosSemidef g, (∀ i j, 2 ∣ T.1 i j) → a T = C ((4 : ℤ) • T.1)) := by
  let symBasis : Fin g × Fin g → Matrix (Fin g) (Fin g) ℤ := fun ⟨i, j⟩ =>
    if i = j then Matrix.single i i 1 else Matrix.single i j 1 + Matrix.single j i 1
  have hsymB : ∀ p : Fin g × Fin g, (symBasis p).IsSymm := fun ⟨i, j⟩ => by
    dsimp only [symBasis]
    split_ifs with h
    · subst h; ext u v
      simp only [Matrix.transpose_apply, Matrix.single, Matrix.of_apply]
      by_cases hu : i = u <;> by_cases hv : i = v <;> simp [hu, hv]
    · ext u v
      simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.single, Matrix.of_apply]
      by_cases h1 : i = u <;> by_cases h2 : j = v <;>
        by_cases h3 : i = v <;> by_cases h4 : j = u <;> by_cases h5 : u = v <;>
          simp [h1, h2, h3, h4, h5, add_comm]
  have hfold : ∀ L : List (Fin g × Fin g), ∃ C' : Matrix (Fin g) (Fin g) ℤ → ℂ,
      HasQuarterFourier f C' ∧
      (∀ T, C' T = if ∀ p ∈ L, 8 ∣ (T * symBasis p).trace then C T else 0) := by
    intro L
    induction L with
    | nil => exact ⟨C, hf, fun T => by simp⟩
    | cons p L ih =>
      obtain ⟨C', hC', hval⟩ := ih
      refine ⟨avgProj (symBasis p) C', hasQuarterFourier_avgProj hC' hT_inv (hsymB p), fun T => ?_⟩
      rw [avgProj_apply, hval T]
      simp only [List.forall_mem_cons]
      by_cases hp : 8 ∣ (T * symBasis p).trace
      · simp [hp]
      · simp [hp]
  obtain ⟨C', hC', hval⟩ := hfold (Finset.univ : Finset (Fin g × Fin g)).toList
  have hdiv : ∀ T : Matrix (Fin g) (Fin g) ℤ, C' T ≠ 0 →
      IsSymmPSDInt T ∧ (∀ i, 8 ∣ T i i) ∧ (∀ i j, 4 ∣ T i j) := by
    intro T hT
    have hp := hC'.1 T hT
    have hall : ∀ p : Fin g × Fin g, 8 ∣ (T * symBasis p).trace := by
      by_contra hnot
      have : ¬ ∀ p ∈ (Finset.univ : Finset (Fin g × Fin g)).toList,
          8 ∣ (T * symBasis p).trace := fun h =>
        hnot fun p => h p (Finset.mem_toList.mpr (Finset.mem_univ p))
      rw [hval T, if_neg this] at hT; exact hT rfl
    have hsym : ∀ i j, T j i = T i j := fun i j => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hp.1 i) j
    have hdiag : ∀ i, 8 ∣ T i i := fun i => by
      have h := hall (i, i)
      have htr : (T * symBasis (i, i)).trace = T i i := by
        simp only [symBasis, if_true, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.single, Matrix.of_apply, mul_ite, mul_one, mul_zero]
        have hrow : ∀ k : Fin g, (∑ l : Fin g, if i = l ∧ i = k then T k l else 0) =
            if i = k then T k i else 0 := fun k => by
          by_cases hk : i = k <;> simp [hk]
        simp [hrow]
      rwa [htr] at h
    have hoff : ∀ i j, 4 ∣ T i j := fun i j => by
      by_cases hij : i = j
      · subst hij; obtain ⟨k, hk⟩ := hdiag i; exact ⟨2 * k, by omega⟩
      · have h := hall (i, j)
        have htr : (T * symBasis (i, j)).trace = 2 * T i j := by
          simp only [symBasis, if_neg hij, Matrix.mul_add, Matrix.trace_add]
          have hsingle : ∀ a b : Fin g, (T * Matrix.single a b 1).trace = T b a := fun a b => by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single,
              Matrix.of_apply, mul_ite, mul_one, mul_zero]
            have hrow : ∀ k : Fin g, (∑ l : Fin g, if a = l ∧ b = k then T k l else 0) =
                if b = k then T k a else 0 := fun k => by
              by_cases hk : b = k <;> simp [hk]
            simp [hrow]
          have h1 := hsingle i j
          have h2 := hsingle j i
          rw [h1, h2, hsym i j]; ring
        rw [htr] at h; obtain ⟨k, hk⟩ := h; exact ⟨k, by omega⟩
    exact ⟨hp, hdiag, hoff⟩
  let a : EvenPosSemidef g → ℂ := fun T => C' ((4 : ℤ) • T.1)
  refine ⟨a, fun Z hZ => ?_, fun T ha => ?_, fun T hev => ?_⟩
  · let emb : EvenPosSemidef g → Matrix (Fin g) (Fin g) ℤ := fun T => (4 : ℤ) • T.1
    have hemb_inj : Function.Injective emb := fun T₁ T₂ h => Subtype.ext <| by
      ext i j; have := congr_fun (congr_fun h i) j
      simp only [emb, Matrix.smul_apply, smul_eq_mul] at this; omega
    have hsupp : ∀ T : Matrix (Fin g) (Fin g) ℤ, T ∉ Set.range emb →
        C' T * qExp4 T Z = 0 := by
      intro T hnot
      by_cases hc : C' T = 0
      · simp [hc]
      · exfalso; apply hnot
        obtain ⟨hp, hdiag, hoff⟩ := hdiv T hc
        let T₀ : Matrix (Fin g) (Fin g) ℤ := fun i j => T i j / 4
        have h4 : (4 : ℤ) • T₀ = T := by
          ext i j; obtain ⟨k, hk⟩ := hoff i j
          change 4 * (T i j / 4) = T i j; omega
        have hsym₀ : T₀.IsSymm := by
          ext i j
          have := congr_fun (congr_fun hp.1 i) j
          simp only [Matrix.transpose_apply, ← h4, Matrix.smul_apply, smul_eq_mul] at this
          dsimp only [Matrix.transpose_apply]; omega
        have hev₀ : ∀ i, Even (T₀ i i) := fun i => by
          obtain ⟨k, hk⟩ := hdiag i
          refine ⟨k, ?_⟩; dsimp only [T₀]; omega
        have hpsd₀ : (T₀.map (Int.cast : ℤ → ℝ)).PosSemidef := by
          have hh₀ : (T₀.map (Int.cast : ℤ → ℝ)).IsHermitian := by
            change (T₀.map (Int.cast : ℤ → ℝ)).conjTranspose = _
            ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.map_apply]
            exact congrArg Int.cast (congr_fun (congr_fun hsym₀ i) j)
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨hh₀, fun x => ?_⟩
          simp only [star_trivial]
          have h := hp.2.re_dotProduct_nonneg x
          have hrel : dotProduct x ((T.map (Int.cast : ℤ → ℝ)).mulVec x) =
              4 * dotProduct x ((T₀.map (Int.cast : ℤ → ℝ)).mulVec x) := by
            rw [← h4]
            simp only [dotProduct, mulVec, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
              Int.cast_mul, Int.cast_ofNat, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          have hnn : 0 ≤ dotProduct x ((T.map (Int.cast : ℤ → ℝ)).mulVec x) := by simpa using h
          linarith
        exact ⟨⟨T₀, hsym₀, hev₀, hpsd₀⟩, h4⟩
    have hcomp := (Function.Injective.hasSum_iff hemb_inj hsupp).mpr (hC'.2.2 Z hZ)
    refine hcomp.congr_fun fun T => ?_
    dsimp only [Function.comp_def, a, emb, qExp4]
    congr 2
    have : ((4 : ℤ) • T.1).map (Int.cast : ℤ → ℂ) = (4 : ℂ) • T.1.map (Int.cast : ℤ → ℂ) := by
      ext i j; change (((4 : ℤ) * T.1 i j : ℤ) : ℂ) = (4 : ℂ) * (T.1 i j : ℂ); push_cast; rfl
    rw [this, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]; ring
  · dsimp only [a] at ha; rw [hval] at ha
    split_ifs at ha
    · exact ha
    · exact (ha rfl).elim
  · dsimp only [a]; rw [hval]
    refine if_pos fun ⟨i, j⟩ _ => ?_
    have h8 : ∀ u v, 8 ∣ ((4 : ℤ) • T.1) u v := fun u v => by
      obtain ⟨k, hk⟩ := hev u v
      exact ⟨k, by change 4 * T.1 u v = 8 * k; omega⟩
    dsimp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact Finset.dvd_sum fun u _ => Finset.dvd_sum fun v _ => dvd_mul_of_dvd_left (h8 u v) _

/-! ### Section 7. Combinatorics of `EvenChar g`, trace/lex uniqueness, and `OMA.solution` -/

/-- Exact count of `EvenChar g` with `∑ a_i y_i` odd for any `y : Fin g → ℤ` not in `2 ℤ^g`:
for every `g ≥ 1`, there are exactly `2 ^ (2 * g - 2)` such even characteristics. -/
private lemma card_evenChar_odd_dot {g : ℕ} (hg : 1 ≤ g) {y : Fin g → ℤ}
    (hy : ∃ i : Fin g, ¬ (2 ∣ y i)) :
    (Finset.univ.filter (fun c : EvenChar g =>
      ¬ (2 ∣ ∑ i : Fin g, ((c.1.1 i).1 : ℤ) * y i))).card = 2 ^ (2 * g - 2) := by
  obtain ⟨i₀, hi₀⟩ := hy
  let oddA : Finset (Fin g → Fin 2) :=
    Finset.univ.filter (fun a : Fin g → Fin 2 => ¬ (2 ∣ ∑ i : Fin g, ((a i).1 : ℤ) * y i))
  have hoddA_card : oddA.card = 2 ^ (g - 1) := by
    let flip : (Fin g → Fin 2) → (Fin g → Fin 2) :=
      fun a j => if j = i₀ then ⟨1 - (a i₀).1, by omega⟩ else a j
    have hflip_iff : ∀ a : Fin g → Fin 2, a ∈ oddA ↔ flip a ∉ oddA := by
      intro a
      simp only [oddA, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      have hdiff : (∑ i : Fin g, ((flip a i).1 : ℤ) * y i) -
          (∑ i : Fin g, ((a i).1 : ℤ) * y i) = (1 - 2 * ((a i₀).1 : ℤ)) * y i₀ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
        · dsimp only [flip]; rw [if_pos rfl]
          have hle : (a i₀).1 ≤ 1 := by omega
          have : (((1 - (a i₀).1 : ℕ) : ℤ)) = 1 - ((a i₀).1 : ℤ) := by omega
          rw [this]; ring
        · intro j _ hj; dsimp only [flip]; rw [if_neg hj, sub_self]
        · simp
      have hodd_d : ¬ (2 ∣ (1 - 2 * ((a i₀).1 : ℤ)) * y i₀) := by
        intro hd; apply hi₀
        have : 2 ∣ y i₀ - (1 - 2 * ((a i₀).1 : ℤ)) * y i₀ :=
          ⟨((a i₀).1 : ℤ) * y i₀, by ring⟩
        have hsum := dvd_add hd this; ring_nf at hsum; exact hsum
      constructor
      · intro hna; by_contra hnf
        rcases Int.emod_two_eq_zero_or_one (∑ i, ((a i).1 : ℤ) * y i) with ha | ha
        · exact hna (Int.dvd_of_emod_eq_zero ha)
        · rcases Int.emod_two_eq_zero_or_one (∑ i, ((flip a i).1 : ℤ) * y i) with hf | hf
          · exact hnf (Int.dvd_of_emod_eq_zero hf)
          · exact hodd_d ⟨((∑ i, ((flip a i).1 : ℤ) * y i) - (∑ i, ((a i).1 : ℤ) * y i)) / 2,
              by omega⟩
      · intro hfa hna; exact hodd_d (hdiff ▸ dvd_sub hfa hna)
    have hcomp_eq : (Finset.univ \ oddA).card = oddA.card :=
      Finset.card_bij (fun a _ => flip a)
        (fun a ha => by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at ha
          by_contra hnot; exact ha ((hflip_iff a).mpr hnot))
        (fun a₁ _ a₂ _ h => funext fun j => by
          have hj := congr_fun h j; dsimp only [flip] at hj
          by_cases hji : j = i₀
          · subst hji; simp only [if_true, Fin.mk.injEq] at hj; ext; omega
          · rwa [if_neg hji, if_neg hji] at hj)
        (fun a ha => ⟨flip a, by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact (hflip_iff a).mp ha,
          funext fun j => by
            dsimp only [flip]
            by_cases hji : j = i₀
            · subst hji; simp only [if_true]; ext; dsimp only; omega
            · simp [hji]⟩)
    have htot : oddA.card + (Finset.univ \ oddA).card = 2 ^ g := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ oddA)]
      simp [Fintype.card_fin]
    have hpow : 2 ^ g = 2 * 2 ^ (g - 1) := by
      cases g with
      | zero => omega
      | succ r => simp [pow_succ, mul_comm]
    omega
  have hfiber : ∀ a ∈ oddA,
      (Finset.univ.filter (fun b : Fin g → Fin 2 =>
        Even (∑ i : Fin g, (a i).1 * (b i).1))).card = 2 ^ (g - 1) := by
    intro a ha
    have hne : ∃ j₀ : Fin g, (a j₀).1 = 1 := by
      by_contra hall
      have h0 : ∀ j, (a j).1 = 0 := fun j => by have := not_exists.mp hall j; omega
      simp only [oddA, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      apply ha; simp [h0]
    obtain ⟨j₀, hj₀⟩ := hne
    let evB := Finset.univ.filter (fun b : Fin g → Fin 2 => Even (∑ i, (a i).1 * (b i).1))
    let flipB : (Fin g → Fin 2) → (Fin g → Fin 2) :=
      fun b j => if j = j₀ then ⟨1 - (b j₀).1, by omega⟩ else b j
    have hflipB : ∀ b : Fin g → Fin 2, b ∈ evB ↔ flipB b ∉ evB := by
      intro b
      simp only [evB, Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_even_iff_odd]
      have hsum_b : (∑ i : Fin g, (a i).1 * (b i).1) =
          (b j₀).1 + ∑ i ∈ Finset.univ.erase j₀, (a i).1 * (b i).1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀, one_mul]
      have hsum_f : (∑ i : Fin g, (a i).1 * (flipB b i).1) =
          (1 - (b j₀).1) + ∑ i ∈ Finset.univ.erase j₀, (a i).1 * (b i).1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        dsimp only [flipB]; rw [if_pos rfl, hj₀, one_mul]
        congr 1; exact Finset.sum_congr rfl fun i hi => by
          rw [if_neg (Finset.mem_erase.mp hi).1]
      rw [hsum_b, hsum_f, Nat.even_iff, Nat.odd_iff]
      set r : ℕ := ∑ i ∈ Finset.univ.erase j₀, (a i).1 * (b i).1
      have hb2 : (b j₀).1 < 2 := (b j₀).2
      rcases (show (b j₀).1 = 0 ∨ (b j₀).1 = 1 by omega) with h0 | h1
      · rw [h0]; omega
      · rw [h1]; omega
    have hcomp : (Finset.univ \ evB).card = evB.card :=
      Finset.card_bij (fun b _ => flipB b)
        (fun b hb => by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hb
          by_contra hnot; exact hb ((hflipB b).mpr hnot))
        (fun b₁ _ b₂ _ h => funext fun j => by
          have hj := congr_fun h j; dsimp only [flipB] at hj
          by_cases hjj : j = j₀
          · subst hjj; simp only [if_true, Fin.mk.injEq] at hj; ext; omega
          · rwa [if_neg hjj, if_neg hjj] at hj)
        (fun b hb => ⟨flipB b, by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; exact (hflipB b).mp hb,
          funext fun j => by
            dsimp only [flipB]
            by_cases hjj : j = j₀
            · subst hjj; simp only [if_true]; ext; dsimp only; omega
            · simp [hjj]⟩)
    have htot : evB.card + (Finset.univ \ evB).card = 2 ^ g := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ evB)]
      simp [Fintype.card_fin]
    have hpow : 2 ^ g = 2 * 2 ^ (g - 1) := by
      cases g with
      | zero => omega
      | succ r => simp [pow_succ, mul_comm]
    change evB.card = 2 ^ (g - 1); omega
  let S := Finset.univ.filter (fun c : EvenChar g =>
    ¬ (2 ∣ ∑ i : Fin g, ((c.1.1 i).1 : ℤ) * y i))
  let Sigma_set := oddA.sigma fun a =>
    Finset.univ.filter (fun b : Fin g → Fin 2 => Even (∑ i : Fin g, (a i).1 * (b i).1))
  have hcard_eq : S.card = Sigma_set.card :=
    Finset.card_bij (fun c _ => ⟨c.1.1, c.1.2⟩)
      (fun c hc => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩⟩)
      (fun c₁ _ c₂ _ h => by
        simp only [Sigma.mk.inj_iff] at h
        exact Subtype.ext (Prod.ext h.1 (eq_of_heq h.2)))
      (fun ⟨a, b⟩ hab => by
        simp only [Sigma_set, Finset.mem_sigma, oddA, Finset.mem_filter, Finset.mem_univ,
          true_and] at hab
        exact ⟨⟨(a, b), hab.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.1⟩, rfl⟩)
  change S.card = 2 ^ (2 * g - 2)
  rw [hcard_eq, Finset.card_sigma, Finset.sum_congr rfl hfiber, Finset.sum_const,
    hoddA_card, smul_eq_mul, ← pow_add, show g - 1 + (g - 1) = 2 * g - 2 by omega]

/-- Exact cardinality of `EvenChar g`: `2 ^ (g - 1) * (2 ^ g + 1)` for `g ≥ 1`. -/
private lemma card_evenChar {g : ℕ} (hg : 1 ≤ g) :
    Fintype.card (EvenChar g) = 2 ^ (g - 1) * (2 ^ g + 1) := by
  have hsplit : Fintype.card (EvenChar g) =
      (Finset.univ.filter (fun c : EvenChar g => c.1.1 = 0)).card +
        (Finset.univ.filter (fun c : EvenChar g => c.1.1 ≠ 0)).card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    exact congrArg Finset.card (Finset.ext fun c => by simp [em])
  have hzero : (Finset.univ.filter (fun c : EvenChar g => c.1.1 = 0)).card = 2 ^ g := by
    have hbij : (Finset.univ.filter (fun c : EvenChar g => c.1.1 = 0)).card =
        (Finset.univ : Finset (Fin g → Fin 2)).card :=
      Finset.card_bij (fun c _ => c.1.2)
        (fun _ _ => Finset.mem_univ _)
        (fun c₁ h₁ c₂ h₂ h => by
          have a1 : c₁.1.1 = 0 := (Finset.mem_filter.mp h₁).2
          have a2 : c₂.1.1 = 0 := (Finset.mem_filter.mp h₂).2
          exact Subtype.ext (Prod.ext (a1.trans a2.symm) h))
        (fun b _ => ⟨⟨(0, b), by simp⟩, by simp, rfl⟩)
    rw [hbij]; simp [Fintype.card_fin]
  have hnz : (Finset.univ.filter (fun c : EvenChar g => c.1.1 ≠ 0)).card =
      (2 ^ g - 1) * 2 ^ (g - 1) := by
    let nzA : Finset (Fin g → Fin 2) := Finset.univ.erase 0
    have hnzA : nzA.card = 2 ^ g - 1 := by
      simp [nzA, Finset.card_erase_of_mem (Finset.mem_univ _), Fintype.card_fin]
    have hfib : ∀ a ∈ nzA,
        (Finset.univ.filter (fun b : Fin g → Fin 2 =>
          Even (∑ i : Fin g, (a i).1 * (b i).1))).card = 2 ^ (g - 1) := by
      intro a ha
      have hne : a ≠ 0 := (Finset.mem_erase.mp ha).1
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
      have hj1 : (a j₀).1 = 1 := by
        have h0 : (a j₀).1 ≠ 0 := fun h => hj₀ (Fin.ext h)
        have h2 : (a j₀).1 < 2 := (a j₀).2
        omega
      let evB := Finset.univ.filter (fun b : Fin g → Fin 2 => Even (∑ i, (a i).1 * (b i).1))
      let flipB : (Fin g → Fin 2) → (Fin g → Fin 2) :=
        fun b j => if j = j₀ then ⟨1 - (b j₀).1, by omega⟩ else b j
      have hcomp : (Finset.univ \ evB).card = evB.card :=
        Finset.card_bij (fun b _ => flipB b)
          (fun b hb => by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, evB, Finset.mem_filter,
              even_iff_two_dvd] at hb ⊢
            have hs1 : (∑ i, (a i).1 * (b i).1) =
                (b j₀).1 + ∑ i ∈ Finset.univ.erase j₀, (a i).1 * (b i).1 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj1, one_mul]
            have hs2 : (∑ i, (a i).1 * (flipB b i).1) =
                (1 - (b j₀).1) + ∑ i ∈ Finset.univ.erase j₀, (a i).1 * (b i).1 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
              dsimp only [flipB]; rw [if_pos rfl, hj1, one_mul]
              congr 1; exact Finset.sum_congr rfl fun i hi => by
                rw [if_neg (Finset.mem_erase.mp hi).1]
            have : (b j₀).1 < 2 := (b j₀).2
            omega)
          (fun b₁ _ b₂ _ h => funext fun j => by
            have hj := congr_fun h j; dsimp only [flipB] at hj
            by_cases hjj : j = j₀
            · subst hjj; simp only [if_true, Fin.mk.injEq] at hj; ext; omega
            · rwa [if_neg hjj, if_neg hjj] at hj)
          (fun b hb => ⟨flipB b, by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, evB, Finset.mem_filter,
              even_iff_two_dvd] at hb ⊢
            have hs1 : (∑ i, (a i).1 * (b i).1) =
                (b j₀).1 + ∑ i ∈ Finset.univ.erase j₀, (a i).1 * (b i).1 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj1, one_mul]
            have hs2 : (∑ i, (a i).1 * (flipB b i).1) =
                (1 - (b j₀).1) + ∑ i ∈ Finset.univ.erase j₀, (a i).1 * (b i).1 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
              dsimp only [flipB]; rw [if_pos rfl, hj1, one_mul]
              congr 1; exact Finset.sum_congr rfl fun i hi => by
                rw [if_neg (Finset.mem_erase.mp hi).1]
            have : (b j₀).1 < 2 := (b j₀).2
            omega,
            funext fun j => by
              dsimp only [flipB]
              by_cases hjj : j = j₀
              · subst hjj; simp only [if_true]; ext; dsimp only; omega
              · simp [hjj]⟩)
      have htot : evB.card + (Finset.univ \ evB).card = 2 ^ g := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ evB)]
        simp [Fintype.card_fin]
      have hpow : 2 ^ g = 2 * 2 ^ (g - 1) := by
        cases g with
        | zero => omega
        | succ r => simp [pow_succ, mul_comm]
      change evB.card = 2 ^ (g - 1); omega
    let Sig := nzA.sigma fun a =>
      Finset.univ.filter (fun b : Fin g → Fin 2 => Even (∑ i, (a i).1 * (b i).1))
    have hbij : (Finset.univ.filter (fun c : EvenChar g => c.1.1 ≠ 0)).card = Sig.card :=
      Finset.card_bij (fun c _ => ⟨c.1.1, c.1.2⟩)
        (fun c hc => Finset.mem_sigma.mpr
          ⟨Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hc).2, Finset.mem_univ _⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩⟩)
        (fun c₁ _ c₂ _ h => by
          simp only [Sigma.mk.inj_iff] at h
          exact Subtype.ext (Prod.ext h.1 (eq_of_heq h.2)))
        (fun ⟨a, b⟩ hab => by
          simp only [Sig, Finset.mem_sigma, nzA, Finset.mem_erase, Finset.mem_filter,
            Finset.mem_univ, and_true, true_and] at hab
          exact ⟨⟨(a, b), hab.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.1⟩, rfl⟩)
    rw [hbij, Finset.card_sigma, Finset.sum_congr rfl hfib, Finset.sum_const, hnzA, smul_eq_mul]
  rw [hsplit, hzero, hnz]
  have hpow : 2 ^ g = 2 * 2 ^ (g - 1) := by
    cases g with
    | zero => omega
    | succ r => simp [pow_succ, mul_comm]
  have hge1 : 1 ≤ 2 ^ g := Nat.one_le_pow g 2 two_pos
  zify [hge1]; linarith

/-- Every nonzero `x : Fin g → ℤ` factors as `x = 2^e • y` with `∃ i, ¬ (2 ∣ y i)`. -/
private lemma exists_odd_prim {g : ℕ} :
    ∀ x : Fin g → ℤ, x ≠ 0 →
      ∃ (m : ℤ) (y : Fin g → ℤ), 1 ≤ m ∧ x = m • y ∧ ∃ i : Fin g, ¬ (2 ∣ y i) := by
  have haux : ∀ N : ℕ, ∀ x : Fin g → ℤ, (∑ i : Fin g, (x i).natAbs) = N → x ≠ 0 →
      ∃ (m : ℤ) (y : Fin g → ℤ), 1 ≤ m ∧ x = m • y ∧ ∃ i : Fin g, ¬ (2 ∣ y i) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro x hN hx
      by_cases hall : ∀ i : Fin g, 2 ∣ x i
      · let x' : Fin g → ℤ := fun i => x i / 2
        have hx_eq : ∀ i, x i = 2 * x' i := fun i => by
          obtain ⟨k, hk⟩ := hall i; dsimp only [x']; omega
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
        have hx'_ne : x' ≠ 0 := fun h0 => hi₀ (by rw [hx_eq i₀, h0]; simp)
        have hlt : (∑ i : Fin g, (x' i).natAbs) < N := by
          rw [← hN]
          refine Finset.sum_lt_sum
            (fun i _ => by
              have h1 : (x i).natAbs = 2 * (x' i).natAbs := by
                have := congrArg Int.natAbs (hx_eq i)
                simpa [Int.natAbs_mul] using this
              omega)
            ⟨i₀, Finset.mem_univ i₀, by
              have h1 : (x i₀).natAbs = 2 * (x' i₀).natAbs := by
                have := congrArg Int.natAbs (hx_eq i₀)
                simpa [Int.natAbs_mul] using this
              have hxi₀' : x' i₀ ≠ 0 := fun h0 => hi₀ (by simp [hx_eq i₀, h0])
              have h2 : 0 < (x' i₀).natAbs := Int.natAbs_pos.mpr hxi₀'
              omega⟩
        obtain ⟨m, y, hm, hxy, hodd⟩ := ih _ hlt x' rfl hx'_ne
        refine ⟨2 * m, y, by linarith, funext fun i => ?_, hodd⟩
        have := congr_fun hxy i
        simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
        rw [hx_eq i, this]; ring
      · obtain ⟨i, hi⟩ := not_forall.mp hall
        exact ⟨1, x, le_rfl, (one_smul ℤ x).symm, ⟨i, hi⟩⟩
  exact fun x hx => haux _ x rfl hx

/-- Additive lexicographic encoding `M_g(ℤ) → Lex (Fin (g * g) → ℤ)`. -/
private def matLexEnc {g : ℕ} (T : Matrix (Fin g) (Fin g) ℤ) : Lex (Fin (g * g) → ℤ) :=
  toLex (fun k => T (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)

private lemma matLexEnc_injective (g : ℕ) : Function.Injective (matLexEnc (g := g)) := by
  intro T₁ T₂ h
  ext i j
  have := congr_fun (toLex.injective h) (finProdFinEquiv (i, j))
  simpa using this

private lemma matLexEnc_add {g : ℕ} (A B : Matrix (Fin g) (Fin g) ℤ) :
    matLexEnc (A + B) = matLexEnc A + matLexEnc B := rfl

/-- Minimal-trace properties and unique lex-minimal nonzero Fourier term of `ϑ_c` for `c : EvenChar
    g`. -/
private lemma singleCoeff_min_props {g : ℕ} (c : EvenChar g) :
    let a := c.1.1; let b := c.1.2
    let wt : ℕ := ∑ i : Fin g, (a i).1
    (∀ T, singleCoeff a b T ≠ 0 → (wt : ℤ) ≤ T.trace) ∧
      ∃ M : Matrix (Fin g) (Fin g) ℤ,
        singleCoeff a b M ≠ 0 ∧
        M.trace = (wt : ℤ) ∧
        (∀ i : Fin g, M i i = ((a i).1 : ℤ)) ∧
        (∀ T, singleCoeff a b T ≠ 0 → T.trace = (wt : ℤ) → T ≠ M →
          matLexEnc M < matLexEnc T) := by
  intro a b wt
  have hsq_ge : ∀ (u : Fin 2) (k : ℤ), (u.1 : ℤ) ≤ (2 * k + (u.1 : ℤ)) ^ 2 := fun u k => by
    rcases (show u.1 = 0 ∨ u.1 = 1 by have := u.2; omega) with h0 | h1
    · rw [h0]; push_cast; nlinarith [sq_nonneg k]
    · rw [h1]; push_cast
      have : 1 ≤ |2 * k + 1| := Int.one_le_abs (by omega)
      nlinarith [sq_abs (2 * k + 1)]
  have htr_ge : ∀ T, singleCoeff a b T ≠ 0 → (wt : ℤ) ≤ T.trace := fun T hT => by
    obtain ⟨n, rfl⟩ := singleCoeff_support a b hT
    dsimp only [wt, Matrix.trace, Matrix.diag, vecGram]; push_cast
    exact Finset.sum_le_sum fun i _ => by simpa only [sq] using hsq_ge (a i) (n i)
  have hdiag_eq : ∀ T, singleCoeff a b T ≠ 0 → T.trace = (wt : ℤ) →
      ∀ i : Fin g, T i i = ((a i).1 : ℤ) := fun T hT htr i => by
    obtain ⟨n, rfl⟩ := singleCoeff_support a b hT
    have hle : ∀ j : Fin g, ((a j).1 : ℤ) ≤ vecGram a n j j := fun j => by
      simpa only [vecGram, sq] using hsq_ge (a j) (n j)
    have hsum : (∑ j : Fin g, vecGram a n j j) = ∑ j : Fin g, ((a j).1 : ℤ) := by
      simpa [wt, Matrix.trace, Matrix.diag] using htr
    have hdiff : (∑ j : Fin g, (vecGram a n j j - ((a j).1 : ℤ))) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, sub_self]
    have h0 := le_antisymm
      (hdiff ▸ Finset.single_le_sum (f := fun j => vecGram a n j j - ((a j).1 : ℤ))
        (fun j _ => sub_nonneg.mpr (hle j)) (Finset.mem_univ i))
      (sub_nonneg.mpr (hle i))
    linarith
  -- Show `M₀ i j = a_i * a_j` has `M₀.trace = wt` and `singleCoeff a b M₀ ≠ 0`.
  let M₀ : Matrix (Fin g) (Fin g) ℤ := vecGram a 0
  have hM₀_tr : M₀.trace = (wt : ℤ) := by
    dsimp only [M₀, vecGram, Matrix.trace, Matrix.diag, wt]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (a i).1 = 0 ∨ (a i).1 = 1 := by omega
    rcases this with h | h <;> simp [h]
  have hM₀_nz : singleCoeff a b M₀ ≠ 0 := by
    dsimp only [singleCoeff]
    by_cases ha0 : a = 0
    · have hfib : vecGramFiber a M₀ = {0} := by
        ext n; rw [mem_vecGramFiber, Finset.mem_singleton]
        constructor
        · intro hn; ext i
          have := congr_fun (congr_fun hn i) i
          simp [M₀, vecGram, ha0] at this; exact this
        · rintro rfl; rfl
      rw [hfib, Finset.sum_singleton]; dsimp only [vecPhase]; simp [ha0]
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha0
      have hai₀ : (a i₀).1 = 1 := by
        have h0 : (a i₀).1 ≠ 0 := fun h => hi₀ (Fin.ext h)
        have h2 : (a i₀).1 < 2 := (a i₀).2; omega
      let n₁ : Fin g → ℤ := fun i => -((a i).1 : ℤ)
      have hne01 : (0 : Fin g → ℤ) ≠ n₁ := fun h => by
        have := congr_fun h i₀; simp [n₁, hai₀] at this
      have hfib : vecGramFiber a M₀ = {0, n₁} := by
        ext n; rw [mem_vecGramFiber, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hn
          have h0 : (2 * n i₀ + 1) * (2 * n i₀ + 1) = 1 := by
            simpa [M₀, vecGram, hai₀] using congr_fun (congr_fun hn i₀) i₀
          have hcases : n i₀ = 0 ∨ n i₀ = -1 := by
            have : (2 * n i₀ + 1 - 1) * (2 * n i₀ + 1 + 1) = 0 := by linarith
            rcases mul_eq_zero.mp this with h | h <;> omega
          rcases hcases with hpos | hneg
          · left; ext j
            have hj := congr_fun (congr_fun hn j) i₀
            simp [M₀, vecGram, hai₀, hpos] at hj; omega
          · right; ext j
            have hj := congr_fun (congr_fun hn j) i₀
            dsimp only [n₁]; simp only [M₀, vecGram, Pi.zero_apply, hai₀, hneg] at hj; omega
        · rintro (rfl | rfl)
          · rfl
          · ext i j; simp only [M₀, vecGram, n₁, Pi.zero_apply]; ring
      rw [hfib, Finset.sum_pair hne01]
      obtain ⟨k, hk⟩ := c.2
      have hck : (∑ i : Fin g, ((a i).1 : ℂ) * ((b i).1 : ℂ)) = 2 * (k : ℂ) := by
        exact_mod_cast (show (∑ i, (a i).1 * (b i).1) = 2 * k by linarith)
      have hp0 : vecPhase a b 0 = Complex.exp (I * (Real.pi : ℂ) * (k : ℂ)) := by
        dsimp only [vecPhase]; congr 1
        simp only [Pi.zero_apply, Int.cast_zero, zero_add, div_eq_mul_inv,
            mul_right_comm _ (2 : ℂ)⁻¹,
          ← Finset.sum_mul, hck]; ring
      have hp1 : vecPhase a b n₁ = Complex.exp (I * (Real.pi : ℂ) * (-(k : ℂ))) := by
        dsimp only [vecPhase]; congr 1
        have : (∑ i : Fin g, ((n₁ i : ℂ) + ((a i).1 : ℂ) / 2) * ((b i).1 : ℂ)) =
            -(1 / 2 : ℂ) * ∑ i : Fin g, ((a i).1 : ℂ) * ((b i).1 : ℂ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [n₁]; ring
        rw [this, hck]; ring
      rw [hp0, hp1]
      have heq : Complex.exp (I * (Real.pi : ℂ) * (-(k : ℂ))) =
          Complex.exp (I * (Real.pi : ℂ) * (k : ℂ)) := by
        have hmul : Complex.exp (I * (Real.pi : ℂ) * (k : ℂ)) =
            Complex.exp (I * (Real.pi : ℂ) * (-(k : ℂ))) *
              Complex.exp (I * (Real.pi : ℂ) * (2 * (k : ℂ))) := by
          rw [← Complex.exp_add]; congr 1; ring
        have hk1 : Complex.exp (I * (Real.pi : ℂ) * (2 * (k : ℂ))) = 1 := by
          simpa using exp_i_pi_two_mul_int (k : ℤ)
        rw [hmul, hk1, mul_one]
      rw [heq, ← two_mul]
      exact mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  -- Pick the unique `matLexEnc`-minimal element of the finite nonempty minimal-trace support.
  let cand : Finset (Matrix (Fin g) (Fin g) ℤ) :=
    (psdBox g wt).filter (fun T => T.trace = (wt : ℤ) ∧ singleCoeff a b T ≠ 0)
  have hM₀_mem : M₀ ∈ cand := Finset.mem_filter.mpr
    ⟨mem_psdBox_of_trace_le (isSymmPSDInt_vecGram a 0) (by rw [hM₀_tr]), hM₀_tr, hM₀_nz⟩
  let lexSet : Finset (Lex (Fin (g * g) → ℤ)) := cand.image matLexEnc
  have hmin_mem : lexSet.min' ⟨matLexEnc M₀, Finset.mem_image_of_mem _ hM₀_mem⟩ ∈ lexSet :=
    Finset.min'_mem _ _
  obtain ⟨M, hMcand, hMmin⟩ := Finset.mem_image.mp hmin_mem
  obtain ⟨_, hMtr, hMnz⟩ := Finset.mem_filter.mp hMcand
  refine ⟨htr_ge, M, hMnz, hMtr, hdiag_eq M hMnz hMtr, fun T hTnz hTtr hTne => ?_⟩
  obtain ⟨n, hn⟩ := singleCoeff_support a b hTnz
  have hTcand : T ∈ cand := Finset.mem_filter.mpr
    ⟨mem_psdBox_of_trace_le (hn ▸ isSymmPSDInt_vecGram a n) (by rw [hTtr]), hTtr, hTnz⟩
  have hle : matLexEnc M ≤ matLexEnc T := by
    rw [hMmin]; exact Finset.min'_le lexSet _ (Finset.mem_image_of_mem _ hTcand)
  exact lt_of_le_of_ne hle fun heq => hTne (matLexEnc_injective g heq.symm)

/-- Quarter-integral Fourier package for `igusaE g` with `C(0) = 2^g` and minimal trace `0`. -/
private lemma hasQuarterFourier_igusaE (g : ℕ) :
    ∃ CE : Matrix (Fin g) (Fin g) ℤ → ℂ,
      HasQuarterFourier (igusaE g) CE ∧
      CE 0 = (2 : ℂ) ^ g ∧
      (∀ T, CE T ≠ 0 → 0 ≤ T.trace) ∧
      (∀ T, CE T ≠ 0 → T.trace = 0 → T = 0) := by
  have h8 : ∀ c : EvenChar g, ∃ Cc : Matrix (Fin g) (Fin g) ℤ → ℂ,
      HasQuarterFourier (fun Z => thetaChar c.1.1 c.1.2 Z ^ 8) Cc ∧
      (∀ T, Cc T ≠ 0 → ((8 * ∑ i : Fin g, (c.1.1 i).1 : ℕ) : ℤ) ≤ T.trace) ∧
      Cc 0 = if c.1.1 = 0 then 1 else 0 := by
    intro c
    obtain ⟨Cc, hCc, htr, _, hlex⟩ :=
      hasQuarterFourier_pow (hasQuarterFourier_thetaChar c.1.1 c.1.2) 8
    refine ⟨Cc, hCc, htr _ (singleCoeff_min_props c).1, ?_⟩
    by_cases ha0 : c.1.1 = 0
    · rw [if_pos ha0]
      have h0eq : (8 : ℕ) • (0 : Matrix (Fin g) (Fin g) ℤ) = 0 := smul_zero 8
      have htr0 : ∀ T, singleCoeff c.1.1 c.1.2 T ≠ 0 →
          (0 : Matrix (Fin g) (Fin g) ℤ).trace ≤ T.trace := fun T hT => by
        have := (singleCoeff_min_props c).1 T hT; simpa [ha0] using this
      have hmin0 : ∀ T, singleCoeff c.1.1 c.1.2 T ≠ 0 → T.trace = 0 → T ≠ 0 →
          matLexEnc 0 < matLexEnc T := fun T hT htrT hne => by
        obtain ⟨n, rfl⟩ := singleCoeff_support _ _ hT
        exfalso; apply hne
        have hsum : (∑ i : Fin g, (2 * n i) ^ 2) = 0 := by
          simpa [ha0, Matrix.trace, Matrix.diag, vecGram, sq] using htrT
        have hn0 : ∀ i, n i = 0 := fun i => by
          have := le_antisymm
            (hsum ▸ Finset.single_le_sum (f := fun j => (2 * n j) ^ 2)
              (fun j _ => sq_nonneg _) (Finset.mem_univ i)) (sq_nonneg _)
          have : 2 * n i = 0 := sq_eq_zero_iff.mp this; omega
        ext i j; simp [vecGram, ha0, hn0]
      have hc_val := (hlex 0 matLexEnc matLexEnc_add htr0
        (fun T hT htrT hne => hmin0 T hT (by simpa using htrT) hne)).1
      rw [h0eq] at hc_val; rw [hc_val]
      have hs0 : singleCoeff c.1.1 c.1.2 0 = 1 := by
        dsimp only [singleCoeff]
        have hfib : vecGramFiber c.1.1 0 = {0} := by
          ext n; rw [mem_vecGramFiber, Finset.mem_singleton]
          constructor
          · intro hn; ext i
            have := congr_fun (congr_fun hn i) i
            simp [vecGram, ha0] at this; exact this
          · rintro rfl; ext i j; simp [vecGram, ha0]
        rw [hfib, Finset.sum_singleton]; dsimp only [vecPhase]; simp [ha0]
      rw [hs0, one_pow]
    · rw [if_neg ha0]
      by_contra hnz
      have hge := htr _ (singleCoeff_min_props c).1 0 hnz
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha0
      have hpos : 0 < ∑ i : Fin g, (c.1.1 i).1 :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero fun h => hi₀ (Fin.ext h))
          (Finset.single_le_sum (f := fun i => (c.1.1 i).1) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i₀))
      simp only [Matrix.trace_zero] at hge
      have hlt : (0 : ℤ) < (8 : ℤ) * ((∑ i, (c.1.1 i).1 : ℕ) : ℤ) :=
        mul_pos (by norm_num) (Int.natCast_pos.mpr hpos)
      exact not_le.mpr hlt hge
  choose Cc hCc htr_c h0_c using h8
  have hsum : ∀ s : Finset (EvenChar g),
      HasQuarterFourier (fun Z => ∑ c ∈ s, thetaChar c.1.1 c.1.2 Z ^ 8)
        (fun T => ∑ c ∈ s, Cc c T) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ h => (h (by simp)).elim,
        fun _ _ => by simp, fun _ _ => by simp [hasSum_zero]⟩
    | @insert c s hc ih =>
      simpa only [Finset.sum_insert hc] using hasQuarterFourier_add (hCc c) ih
  let CE : Matrix (Fin g) (Fin g) ℤ → ℂ := fun T => ∑ c : EvenChar g, Cc c T
  have hCE : HasQuarterFourier (igusaE g) CE := hsum Finset.univ
  refine ⟨CE, hCE, ?_, fun T hT => ?_, fun T hT htr0 => ?_⟩
  · dsimp only [CE]; simp_rw [h0_c]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun c : EvenChar g => c.1.1 = 0)).card = 2 ^ g := by
      have hbij : (Finset.univ.filter (fun c : EvenChar g => c.1.1 = 0)).card =
          (Finset.univ : Finset (Fin g → Fin 2)).card :=
        Finset.card_bij (fun c _ => c.1.2) (fun _ _ => Finset.mem_univ _)
          (fun c₁ h₁ c₂ h₂ h => Subtype.ext (Prod.ext
            ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) h))
          (fun b _ => ⟨⟨(0, b), by simp⟩, by simp, rfl⟩)
      rw [hbij]; simp [Fintype.card_fin]
    rw [hcard]; push_cast; rfl
  · exact Finset.sum_nonneg fun i _ => (isSymmPSDInt_entry_bound (hCE.1 T hT)).1 i
  · obtain ⟨hdiag, hoff⟩ := isSymmPSDInt_entry_bound (hCE.1 T hT)
    have hdi0 : ∀ i : Fin g, T i i = 0 := fun i => le_antisymm
      (htr0 ▸ Finset.single_le_sum (f := fun j => T j j) (fun j _ => hdiag j) (Finset.mem_univ i))
      (hdiag i)
    ext i j
    have h := hoff i j; rw [hdi0 i, hdi0 j, add_zero] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

/-- Quarter-integral Fourier package for `igusaF g` (`g ≥ 1`) with exact cusp lower bound
`8 * 2^(2g-2) ≤ xᵀ T x` and an explicit minimal-trace witness `8 • M*` with `CF (8 • M*) ≠ 0`
and `M* 0 0 = 2^(2g-2)`. -/
private lemma hasQuarterFourier_igusaF {g : ℕ} (hg : 1 ≤ g) :
    ∃ (CF : Matrix (Fin g) (Fin g) ℤ → ℂ) (Mstar : Matrix (Fin g) (Fin g) ℤ),
      HasQuarterFourier (igusaF g) CF ∧
      IsSymmPSDInt Mstar ∧
      CF ((8 : ℕ) • Mstar) ≠ 0 ∧
      Mstar ⟨0, hg⟩ ⟨0, hg⟩ = ((2 ^ (2 * g - 2) : ℕ) : ℤ) ∧
      (∀ T, CF T ≠ 0 → ((8 : ℕ) • Mstar).trace ≤ T.trace) ∧
      (∀ T, CF T ≠ 0 → T.trace = ((8 : ℕ) • Mstar).trace → T ≠ (8 : ℕ) • Mstar →
        matLexEnc ((8 : ℕ) • Mstar) < matLexEnc T) ∧
      (∀ T, CF T ≠ 0 → ∀ x : Fin g → ℤ, x ≠ 0 →
        ((8 * 2 ^ (2 * g - 2) : ℕ) : ℤ) ≤ dotProduct x (T.mulVec x)) := by
  have hfac : ∀ c : EvenChar g,
      ∃ (Cc : Matrix (Fin g) (Fin g) ℤ → ℂ) (Mc : Matrix (Fin g) (Fin g) ℤ),
        HasQuarterFourier (fun Z => thetaChar c.1.1 c.1.2 Z ^ 8) Cc ∧
        IsSymmPSDInt Mc ∧
        Cc ((8 : ℕ) • Mc) ≠ 0 ∧
        Mc ⟨0, hg⟩ ⟨0, hg⟩ = ((c.1.1 ⟨0, hg⟩).1 : ℤ) ∧
        (∀ T, Cc T ≠ 0 → ((8 : ℕ) • Mc).trace ≤ T.trace) ∧
        (∀ T, Cc T ≠ 0 → T.trace = ((8 : ℕ) • Mc).trace → T ≠ (8 : ℕ) • Mc →
          matLexEnc ((8 : ℕ) • Mc) < matLexEnc T) ∧
        (∀ T, Cc T ≠ 0 → ∀ (x y : Fin g → ℤ) (m : ℤ), 1 ≤ m → x = m • y →
          ¬ (2 ∣ ∑ i : Fin g, ((c.1.1 i).1 : ℤ) * y i) →
            8 ≤ dotProduct x (T.mulVec x)) := by
    intro c
    obtain ⟨htr_s, Mc, hMc_nz, hMc_tr, hMc_diag, hMc_lex⟩ := singleCoeff_min_props c
    obtain ⟨Cc, hCc, htr8, hquad8, hlex8⟩ :=
      hasQuarterFourier_pow (hasQuarterFourier_thetaChar c.1.1 c.1.2) 8
    have hMc_psd : IsSymmPSDInt Mc := (hasQuarterFourier_thetaChar c.1.1 c.1.2).1 Mc hMc_nz
    obtain ⟨hCc_val, hCc_lex⟩ :=
      hlex8 Mc matLexEnc matLexEnc_add (fun T hT => hMc_tr ▸ htr_s T hT)
        (fun T hT htrT hne => hMc_lex T hT (hMc_tr ▸ htrT) hne)
    refine ⟨Cc, Mc, hCc, hMc_psd, ?_, hMc_diag ⟨0, hg⟩, ?_, hCc_lex, ?_⟩
    · rw [hCc_val]; exact pow_ne_zero 8 hMc_nz
    · intro T hT
      have := htr8 _ htr_s T hT
      rw [Matrix.trace_smul, hMc_tr, nsmul_eq_mul]; exact this
    · intro T hT x y m hm hxy hodd
      have h1 : ∀ S, singleCoeff c.1.1 c.1.2 S ≠ 0 → (1 : ℤ) ≤ dotProduct x (S.mulVec x) := by
        intro S hS
        obtain ⟨n, rfl⟩ := singleCoeff_support _ _ hS
        have hform : dotProduct x ((vecGram c.1.1 n).mulVec x) =
            (m * ∑ i : Fin g, (2 * n i + ((c.1.1 i).1 : ℤ)) * y i) ^ 2 := by
          rw [hxy]
          simp only [dotProduct, mulVec, vecGram, Pi.smul_apply, smul_eq_mul, sq,
            Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hform]
        have hnz_sum : (∑ i : Fin g, (2 * n i + ((c.1.1 i).1 : ℤ)) * y i) ≠ 0 := by
          intro h0; apply hodd
          have hdvd : 2 ∣ (∑ i, (2 * n i + ((c.1.1 i).1 : ℤ)) * y i) -
              (∑ i, ((c.1.1 i).1 : ℤ) * y i) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.dvd_sum fun i _ => ⟨n i * y i, by ring⟩
          rw [h0, zero_sub, dvd_neg] at hdvd; exact hdvd
        have hprod_ne : m * (∑ i, (2 * n i + ((c.1.1 i).1 : ℤ)) * y i) ≠ 0 :=
          mul_ne_zero (by omega) hnz_sum
        have habs : 1 ≤ |m * ∑ i, (2 * n i + ((c.1.1 i).1 : ℤ)) * y i| := Int.one_le_abs hprod_ne
        nlinarith [sq_abs (m * ∑ i, (2 * n i + ((c.1.1 i).1 : ℤ)) * y i)]
      simpa using hquad8 1 x h1 T hT
  choose Cc Mc hCc hMc_psd hCc_nz hMc_00 hCc_tr hCc_lex hCc_odd using hfac
  -- Induct over `s : Finset (EvenChar g)` to multiply all factors.
  have hprod : ∀ s : Finset (EvenChar g),
      ∃ Cs : Matrix (Fin g) (Fin g) ℤ → ℂ,
        let Ms := ∑ c ∈ s, Mc c
        HasQuarterFourier (fun Z => ∏ c ∈ s, thetaChar c.1.1 c.1.2 Z ^ 8) Cs ∧
        IsSymmPSDInt Ms ∧
        Cs ((8 : ℕ) • Ms) ≠ 0 ∧
        (∀ T, Cs T ≠ 0 → ((8 : ℕ) • Ms).trace ≤ T.trace) ∧
        (∀ T, Cs T ≠ 0 → T.trace = ((8 : ℕ) • Ms).trace → T ≠ (8 : ℕ) • Ms →
          matLexEnc ((8 : ℕ) • Ms) < matLexEnc T) ∧
        (∀ T, Cs T ≠ 0 → ∀ (x y : Fin g → ℤ) (m : ℤ), 1 ≤ m → x = m • y →
          8 * ((s.filter (fun c => ¬ (2 ∣ ∑ i, ((c.1.1 i).1 : ℤ) * y i))).card : ℤ) ≤
            dotProduct x (T.mulVec x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun T => if T = 0 then 1 else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using hasQuarterFourier_one g
      · simpa using isSymmPSDInt_zero g
      · simp
      · intro T hT; by_cases h0 : T = 0 <;> simp_all
      · intro T hT _ hne; simp only [Finset.sum_empty, smul_zero] at hne
        exact (hT (if_neg hne)).elim
      · intro T hT x y m _ _; by_cases h0 : T = 0 <;> simp_all
    | @insert c s hc ih =>
      obtain ⟨Cs, hCs, hMs_psd, hCs_nz, hCs_tr, hCs_lex, hCs_odd⟩ := ih
      set Ms := ∑ d ∈ s, Mc d
      set Mi := ∑ d ∈ insert c s, Mc d
      have hMi : Mi = Mc c + Ms := Finset.sum_insert hc
      have h8Mi : (8 : ℕ) • Mi = (8 : ℕ) • Mc c + (8 : ℕ) • Ms := by rw [hMi, smul_add]
      have hstep : ∀ T T₁, Cc c T₁ ≠ 0 → Cs (T - T₁) ≠ 0 → T.trace = ((8 : ℕ) • Mi).trace →
          (T₁ = (8 : ℕ) • Mc c ∧ T - T₁ = (8 : ℕ) • Ms) ∨
            matLexEnc ((8 : ℕ) • Mi) < matLexEnc T := by
        intro T T₁ h1 h2 htrT
        have ht1 := hCc_tr c T₁ h1; have ht2 := hCs_tr (T - T₁) h2
        have hsum : T₁.trace + (T - T₁).trace = ((8 : ℕ) • Mc c).trace + ((8 : ℕ) • Ms).trace := by
          rw [← Matrix.trace_add, add_sub_cancel, htrT, h8Mi, Matrix.trace_add]
        have he1 : T₁.trace = ((8 : ℕ) • Mc c).trace := by linarith
        have he2 : (T - T₁).trace = ((8 : ℕ) • Ms).trace := by linarith
        by_cases ha : T₁ = (8 : ℕ) • Mc c
        · by_cases hb : T - T₁ = (8 : ℕ) • Ms
          · exact Or.inl ⟨ha, hb⟩
          · right
            rw [h8Mi, matLexEnc_add, show T = T₁ + (T - T₁) from (add_sub_cancel _ _).symm,
              matLexEnc_add, ha]
            exact add_lt_add_right (hCs_lex (T - (8 : ℕ) • Mc c) (ha ▸ h2) (ha ▸ he2) (ha ▸ hb)) _
        · right
          have hle2 : matLexEnc ((8 : ℕ) • Ms) ≤ matLexEnc (T - T₁) :=
            if hb : T - T₁ = (8 : ℕ) • Ms then hb ▸ le_rfl
            else (hCs_lex (T - T₁) h2 he2 hb).le
          rw [h8Mi, matLexEnc_add, show T = T₁ + (T - T₁) from (add_sub_cancel _ _).symm,
            matLexEnc_add]
          exact add_lt_add_of_lt_of_le (hCc_lex c T₁ h1 he1 ha) hle2
      refine ⟨convCoeff (Cc c) Cs, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [Finset.prod_insert hc] using hasQuarterFourier_mul (hCc c) hCs
      · rw [hMi]; exact isSymmPSDInt_add (hMc_psd c) hMs_psd
      · have h8c_psd : IsSymmPSDInt ((8 : ℕ) • Mc c) := (hCc c).1 _ (hCc_nz c)
        have h8s_psd : IsSymmPSDInt ((8 : ℕ) • Ms) := hCs.1 _ hCs_nz
        have htrc : 0 ≤ ((8 : ℕ) • Mc c).trace :=
          Finset.sum_nonneg fun i _ => (isSymmPSDInt_entry_bound h8c_psd).1 i
        have htrs : 0 ≤ ((8 : ℕ) • Ms).trace :=
          Finset.sum_nonneg fun i _ => (isSymmPSDInt_entry_bound h8s_psd).1 i
        have htri : 0 ≤ ((8 : ℕ) • Mi).trace := by rw [h8Mi, Matrix.trace_add]; linarith
        have hmem : (8 : ℕ) • Mc c ∈ psdBox g ((8 : ℕ) • Mi).trace.toNat :=
          mem_psdBox_of_trace_le h8c_psd
            (by rw [Int.toNat_of_nonneg htri, h8Mi, Matrix.trace_add]; linarith)
        dsimp only [convCoeff]; rw [if_pos htri, Finset.sum_eq_single ((8 : ℕ) • Mc c)]
        · rw [h8Mi, add_sub_cancel_left]; exact mul_ne_zero (hCc_nz c) hCs_nz
        · intro T₁ _ hne1
          by_cases h1 : Cc c T₁ = 0
          · simp [h1]
          · by_cases h2 : Cs ((8 : ℕ) • Mi - T₁) = 0
            · rw [h2, mul_zero]
            · rcases hstep ((8 : ℕ) • Mi) T₁ h1 h2 rfl with ⟨ha, _⟩ | hlt
              · exact (hne1 ha).elim
              · exact (lt_irrefl _ hlt).elim
        · intro hnot; exact (hnot hmem).elim
      · intro T hT
        dsimp only [convCoeff] at hT; split_ifs at hT with htr
        · obtain ⟨T₁, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
          have h1 := hCc_tr c T₁ (left_ne_zero_of_mul hne)
          have h2 := hCs_tr (T - T₁) (right_ne_zero_of_mul hne)
          rw [h8Mi, Matrix.trace_add]
          have : T.trace = T₁.trace + (T - T₁).trace := by
            rw [← Matrix.trace_add, add_sub_cancel]
          linarith
        · exact (hT rfl).elim
      · intro T hT htrT hne
        dsimp only [convCoeff] at hT; split_ifs at hT with htr
        · obtain ⟨T₁, _, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
          rcases hstep T T₁ (left_ne_zero_of_mul hne1) (right_ne_zero_of_mul hne1) htrT
            with ⟨ha, hb⟩ | hlt
          · exfalso; apply hne; rw [← add_sub_cancel T₁ T, hb, ha, ← h8Mi]
          · exact hlt
        · exact (hT rfl).elim
      · intro T hT x y m hm hxy
        dsimp only [convCoeff] at hT; split_ifs at hT with htr
        · obtain ⟨T₁, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
          have h2 := hCs_odd (T - T₁) (right_ne_zero_of_mul hne) x y m hm hxy
          have hdecomp : dotProduct x (T.mulVec x) =
              dotProduct x (T₁.mulVec x) + dotProduct x ((T - T₁).mulVec x) := by
            rw [← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel]
          rw [hdecomp, Finset.filter_insert]
          by_cases hdvd : 2 ∣ ∑ i : Fin g, ((c.1.1 i).1 : ℤ) * y i
          · rw [if_neg (not_not.mpr hdvd)]
            have h1_psd := (hCc c).1 T₁ (left_ne_zero_of_mul hne)
            have h1_nn : 0 ≤ dotProduct x (T₁.mulVec x) := by
              have h := h1_psd.2.re_dotProduct_nonneg (fun i => (x i : ℝ))
              have hr : (0 : ℝ) ≤ ((dotProduct x (T₁.mulVec x) : ℤ) : ℝ) := by
                simpa [dotProduct, mulVec] using h
              exact_mod_cast hr
            linarith
          · rw [if_pos hdvd, Finset.card_insert_of_notMem (fun h => hc (Finset.mem_filter.mp h).1)]
            have h1 := hCc_odd c T₁ (left_ne_zero_of_mul hne) x y m hm hxy hdvd
            push_cast; linarith
        · exact (hT rfl).elim
  obtain ⟨CF, hCF, hMs_psd, hCF_nz, hCF_tr, hCF_lex, hCF_odd⟩ := hprod Finset.univ
  set Mstar := ∑ c : EvenChar g, Mc c
  have hM00 : Mstar ⟨0, hg⟩ ⟨0, hg⟩ = ((2 ^ (2 * g - 2) : ℕ) : ℤ) := by
    have hsum : Mstar ⟨0, hg⟩ ⟨0, hg⟩ = ∑ c : EvenChar g, Mc c ⟨0, hg⟩ ⟨0, hg⟩ := by
      simp [Mstar, Matrix.sum_apply]
    rw [hsum, Finset.sum_congr rfl fun c _ => hMc_00 c]
    let y0 : Fin g → ℤ := Pi.single ⟨0, hg⟩ 1
    have hy0 : ∃ i, ¬ (2 ∣ y0 i) := ⟨⟨0, hg⟩, by simp [y0]⟩
    have hcard := card_evenChar_odd_dot hg hy0
    have heq : (∑ c : EvenChar g, ((c.1.1 ⟨0, hg⟩).1 : ℤ)) =
        ((Finset.univ.filter (fun c : EvenChar g =>
          ¬ (2 ∣ ∑ i : Fin g, ((c.1.1 i).1 : ℤ) * y0 i))).card : ℤ) := by
      have hfilt : ∀ c : EvenChar g,
          (¬ (2 ∣ ∑ i : Fin g, ((c.1.1 i).1 : ℤ) * y0 i)) ↔ (c.1.1 ⟨0, hg⟩).1 = 1 := fun c => by
        simp only [y0, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        have : (c.1.1 ⟨0, hg⟩).1 < 2 := (c.1.1 ⟨0, hg⟩).2
        omega
      simp_rw [hfilt]
      rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun c _ => ?_
      have : (c.1.1 ⟨0, hg⟩).1 = 0 ∨ (c.1.1 ⟨0, hg⟩).1 = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [heq, hcard]
  refine ⟨CF, Mstar, hCF, hMs_psd, hCF_nz, hM00, hCF_tr, hCF_lex, fun T hT x hx => ?_⟩
  obtain ⟨m, y, hm, hxy, hy_odd⟩ := exists_odd_prim x hx
  have h := hCF_odd T hT x y m hm hxy
  rw [card_evenChar_odd_dot hg hy_odd] at h
  push_cast; exact h

/-- Complete construction of a genus-`g` Siegel cusp form `E_g^α * F_g^β` (`g ≥ 1`, `β ≥ 1`)
with weight `k = 4 α + 4 |EvenChar g| β` and exact vanishing order `2^(2g-2) * β`. -/
private lemma exists_cusp_form_alpha_beta {g : ℕ} (hg : 1 ≤ g) (α β : ℕ) (hβ : 1 ≤ β) :
    let k : ℕ := 4 * α + 4 * Fintype.card (EvenChar g) * β
    ∃ (f : Matrix (Fin g) (Fin g) ℂ → ℂ) (a : EvenPosSemidef g → ℂ),
      IsSiegelCuspForm g k f a ∧
      vanishingOrder a = ((2 ^ (2 * g - 2) * β : ℕ) : ℚ) := by
  intro k
  let f : Matrix (Fin g) (Fin g) ℂ → ℂ := fun Z => igusaE g Z ^ α * igusaF g Z ^ β
  obtain ⟨hdiff, hmod⟩ := igusaEF_modular g α β
  obtain ⟨CE, hCE, hCE0, hCE_tr, hCE_zero⟩ := hasQuarterFourier_igusaE g
  obtain ⟨CF, Mstar, hCF, hMs_psd, hCF_nz, hMs_00, hCF_tr, hCF_lex, hCF_odd⟩ :=
    hasQuarterFourier_igusaF hg
  obtain ⟨CEa, hCEa, hCEa_tr, _, hCEa_lex⟩ := hasQuarterFourier_pow hCE α
  obtain ⟨CFb, hCFb, hCFb_tr, hCFb_quad, hCFb_lex⟩ := hasQuarterFourier_pow hCF β
  have hCEa0 : CEa 0 = ((2 : ℂ) ^ g) ^ α := by
    have h := (hCEa_lex 0 matLexEnc matLexEnc_add
      (fun T hT => by simpa using hCE_tr T hT)
      (fun T hT htr0 hne => (hne (hCE_zero T hT (by simpa using htr0))).elim)).1
    simpa [hCE0] using h
  have hCEa_zero : ∀ T, CEa T ≠ 0 → T.trace = 0 → T = 0 := fun T hT htr0 => by
    obtain ⟨hdiag, hoff⟩ := isSymmPSDInt_entry_bound (hCEa.1 T hT)
    have hdi0 : ∀ i, T i i = 0 := fun i => le_antisymm
      (htr0 ▸ Finset.single_le_sum (f := fun j => T j j) (fun j _ => hdiag j) (Finset.mem_univ i))
      (hdiag i)
    ext i j
    exact abs_eq_zero.mp (le_antisymm (by simpa [hdi0] using hoff i j) (abs_nonneg _))
  have hCFb_nz : CFb (β • ((8 : ℕ) • Mstar)) ≠ 0 := by
    rw [(hCFb_lex ((8 : ℕ) • Mstar) matLexEnc matLexEnc_add hCF_tr hCF_lex).1]
    exact pow_ne_zero β hCF_nz
  let C : Matrix (Fin g) (Fin g) ℤ → ℂ := convCoeff CEa CFb
  have hC : HasQuarterFourier f C := hasQuarterFourier_mul hCEa hCFb
  -- Witness `T_wit = (2 * β) • Mstar ∈ EvenPosSemidef g` with `4 • T_wit = β • (8 • Mstar)`.
  have hnsmul_psd : ∀ r : ℕ, IsSymmPSDInt (r • Mstar) := fun r => by
    induction r with
    | zero => simpa using isSymmPSDInt_zero g
    | succ r ihr => rw [succ_nsmul]; exact isSymmPSDInt_add ihr hMs_psd
  let T_wit : EvenPosSemidef g :=
    ⟨(2 * β) • Mstar, (hnsmul_psd (2 * β)).1,
     fun i => ⟨(β : ℤ) * (Mstar i i), by
       simp only [Matrix.smul_apply, nsmul_eq_mul]; push_cast; ring⟩,
     (hnsmul_psd (2 * β)).2⟩
  have h4Twit : (4 : ℤ) • T_wit.1 = β • ((8 : ℕ) • Mstar) := by
    ext i j; change (4 : ℤ) * (((2 * β : ℕ) : ℤ) * Mstar i j) = (β : ℤ) * ((8 : ℤ) * Mstar i j)
    push_cast; ring
  have hCTwit_nz : C ((4 : ℤ) • T_wit.1) ≠ 0 := by
    rw [h4Twit]
    set T₀ := β • ((8 : ℕ) • Mstar)
    have htr0 : 0 ≤ T₀.trace :=
      Finset.sum_nonneg fun i _ => (isSymmPSDInt_entry_bound (hCFb.1 T₀ hCFb_nz)).1 i
    have h0mem : (0 : Matrix (Fin g) (Fin g) ℤ) ∈ psdBox g T₀.trace.toNat :=
      mem_psdBox_of_trace_le (isSymmPSDInt_zero g) (by simp)
    dsimp only [C, convCoeff]; rw [if_pos htr0, Finset.sum_eq_single 0]
    · rw [sub_zero, hCEa0]
      exact mul_ne_zero (pow_ne_zero α (pow_ne_zero g two_ne_zero)) hCFb_nz
    · intro T₁ _ hne1
      by_cases h1 : CEa T₁ = 0
      · simp [h1]
      · by_cases h2 : CFb (T₀ - T₁) = 0
        · simp [h2]
        · exfalso; apply hne1
          have ht1 : 0 ≤ T₁.trace :=
            Finset.sum_nonneg fun i _ => (isSymmPSDInt_entry_bound (hCEa.1 T₁ h1)).1 i
          have hMtr_nn : 0 ≤ ((8 : ℕ) • Mstar).trace :=
            Finset.sum_nonneg fun i _ => (isSymmPSDInt_entry_bound (hCF.1 _ hCF_nz)).1 i
          have hMtr_nat : ((8 : ℕ) • Mstar).trace = (((8 : ℕ) • Mstar).trace.toNat : ℤ) :=
            (Int.toNat_of_nonneg hMtr_nn).symm
          have ht2 : T₀.trace ≤ (T₀ - T₁).trace := by
            have := hCFb_tr _ (fun S hS => hMtr_nat ▸ hCF_tr S hS) (T₀ - T₁) h2
            dsimp only [T₀]; rw [Matrix.trace_smul, nsmul_eq_mul, hMtr_nat]
            exact this
          have hadd : T₀.trace = T₁.trace + (T₀ - T₁).trace := by
            rw [← Matrix.trace_add, add_sub_cancel]
          exact hCEa_zero T₁ h1 (by linarith)
    · intro hnot; exact (hnot h0mem).elim
  have hT_inv : ∀ S : Matrix (Fin g) (Fin g) ℤ, S.IsSymm → ∀ Z ∈ SiegelUpperHalfSpace g,
      f (Z + S.map (Int.cast : ℤ → ℂ)) = f Z := by
    intro S hS Z hZ
    have hM : spTrans S ∈ SiegelModularGroup g := spGen_mem_group (SpGen.trans S hS)
    have hm := hmod (spTrans S) hM Z hZ
    have haut : siegelAut (spTrans S) Z = 1 := by simp [siegelAut, spTrans]
    have hact : siegelAct (spTrans S) Z = Z + S.map (Int.cast : ℤ → ℂ) := by
      rw [siegelAct, haut]; simp [spTrans]
    simpa [haut, hact] using hm
  obtain ⟨a, hhas, hsupp_a, hev_a⟩ := upgrade_to_evenPosSemidef hC hT_inv
  have ha_wit_nz : a T_wit ≠ 0 := by
    rw [hev_a T_wit (fun i j => ⟨(β : ℤ) * Mstar i j, by
      simp only [T_wit, Matrix.smul_apply, nsmul_eq_mul]; push_cast; ring⟩)]
    exact hCTwit_nz
  -- Compute exact `vanishingOrder a = 2^(2g-2) * β`.
  set v : ℕ := 2 ^ (2 * g - 2) * β
  have hv_pos : 0 < v := mul_pos (pow_pos two_pos _) (by omega)
  let Sset : Set ℕ := {n : ℕ | ∃ T : EvenPosSemidef g, a T ≠ 0 ∧
    ∃ x : Fin g → ℤ, x ≠ 0 ∧ dotProduct x (T.1.mulVec x) = (n : ℤ)}
  have h2v_mem : 2 * v ∈ Sset := by
    let e0 : Fin g → ℤ := Pi.single ⟨0, hg⟩ 1
    have he0 : e0 ≠ 0 := fun h => one_ne_zero (α := ℤ) (by simpa [e0] using congr_fun h ⟨0, hg⟩)
    refine ⟨T_wit, ha_wit_nz, e0, he0, ?_⟩
    have hq : dotProduct e0 (T_wit.1.mulVec e0) = T_wit.1 ⟨0, hg⟩ ⟨0, hg⟩ := by
      simp [e0, dotProduct, mulVec, Pi.single_apply]
    rw [hq]; dsimp only [T_wit, v]
    simp only [Matrix.smul_apply, hMs_00, nsmul_eq_mul]; push_cast; ring
  have hlb : ∀ n ∈ Sset, 2 * v ≤ n := by
    rintro n ⟨T, haT, x, hx, hxn⟩
    have hCT := hsupp_a T haT
    dsimp only [C, convCoeff] at hCT; split_ifs at hCT with htr
    · obtain ⟨T₁, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hCT
      have h1_psd := hCEa.1 T₁ (left_ne_zero_of_mul hne)
      have h1_nn : 0 ≤ dotProduct x (T₁.mulVec x) := by
        have h := h1_psd.2.re_dotProduct_nonneg (fun i => (x i : ℝ))
        have hr : (0 : ℝ) ≤ ((dotProduct x (T₁.mulVec x) : ℤ) : ℝ) := by
          simpa [dotProduct, mulVec] using h
        exact_mod_cast hr
      have h2_ge : ((β * (8 * 2 ^ (2 * g - 2)) : ℕ) : ℤ) ≤
          dotProduct x (((4 : ℤ) • T.1 - T₁).mulVec x) :=
        hCFb_quad _ x (fun S hS => hCF_odd S hS x hx) _ (right_ne_zero_of_mul hne)
      have hsum : 4 * dotProduct x (T.1.mulVec x) =
          dotProduct x (T₁.mulVec x) + dotProduct x (((4 : ℤ) • T.1 - T₁).mulVec x) := by
        rw [← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel]
        simp only [dotProduct, mulVec, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h8v : (4 : ℤ) * ((2 * v : ℕ) : ℤ) ≤ 4 * (n : ℤ) := by
        rw [← hxn, hsum]; dsimp only [v]; push_cast at h2_ge ⊢; linarith
      exact_mod_cast (show ((2 * v : ℕ) : ℤ) ≤ (n : ℤ) by linarith)
    · exact (hCT rfl).elim
  have hsInf_eq : sInf Sset = 2 * v :=
    le_antisymm (Nat.sInf_le h2v_mem) (le_csInf ⟨2 * v, h2v_mem⟩ hlb)
  have hvo : vanishingOrder a = (v : ℚ) := by
    dsimp only [vanishingOrder]; change (1 / 2 : ℚ) * ((sInf Sset : ℕ) : ℚ) = (v : ℚ)
    rw [hsInf_eq]; push_cast; ring
  refine ⟨f, a, ⟨⟨hdiff, hmod, hhas⟩, ⟨T_wit, ha_wit_nz⟩, ?_⟩, hvo⟩
  rw [hvo]; exact_mod_cast hv_pos

end Mo111132

theorem OMA.solution : type_of% @OMA.S_mo_111132.main := by
  intro g hg
  refine ⟨8 + 8 / (2 : ℚ) ^ g, fun q hq => ?_⟩
  set qBar : ℚ := 8 + 8 / (2 : ℚ) ^ g
  have hqBar_eq : ((4 * Fintype.card (Mo111132.EvenChar g) : ℕ) : ℚ) /
      ((2 ^ (2 * g - 2) : ℕ) : ℚ) = qBar := by
    rw [Mo111132.card_evenChar hg]; dsimp only [qBar]; push_cast
    have h1 : (2 : ℚ) ^ (2 * g - 2) = (2 : ℚ) ^ (g - 1) * (2 : ℚ) ^ (g - 1) := by
      rw [← pow_add, show g - 1 + (g - 1) = 2 * g - 2 by omega]
    have h2 : (2 : ℚ) ^ g = 2 * (2 : ℚ) ^ (g - 1) := by
      cases g with
      | zero => omega
      | succ r => simp [pow_succ, mul_comm]
    have hp : (2 : ℚ) ^ (g - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [h1, h2]; field_simp [hp]; ring
  set δ : ℚ := q - qBar
  have hδ : 0 < δ := sub_pos.mpr hq
  set r : ℕ := δ.num.toNat
  set s : ℕ := δ.den
  have hs_pos : 0 < s := δ.den_pos
  have hr_cast : (r : ℚ) = (δ.num : ℚ) := by
    have hnum_pos : 0 < δ.num := Rat.num_pos.mpr hδ
    exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
  have hδ_eq : (r : ℚ) / (s : ℚ) = δ := by
    rw [hr_cast]; exact Rat.num_div_den δ
  set α : ℕ := 2 ^ (2 * g - 2) * r
  set β : ℕ := 4 * s
  have hβ : 1 ≤ β := by dsimp only [β]; omega
  set k : ℕ := 4 * α + 4 * Fintype.card (Mo111132.EvenChar g) * β
  have hk_pos : 0 < k := by
    have hc_pos : 0 < Fintype.card (Mo111132.EvenChar g) := by
      rw [Mo111132.card_evenChar hg]; positivity
    have hβ_pos : 0 < β := by omega
    dsimp only [k]; positivity
  obtain ⟨f, a, hcusp, hvo⟩ := Mo111132.exists_cusp_form_alpha_beta hg α β hβ
  refine ⟨k, f, a, hk_pos, hcusp, ?_⟩
  dsimp only [OMA.S_mo_111132.slope]
  rw [hvo]
  have hs_ne : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
  have hp_ne : ((2 : ℚ) ^ (2 * g - 2)) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsplit : (k : ℚ) / ((2 ^ (2 * g - 2) * β : ℕ) : ℚ) =
      (r : ℚ) / (s : ℚ) +
        ((4 * Fintype.card (Mo111132.EvenChar g) : ℕ) : ℚ) / ((2 ^ (2 * g - 2) : ℕ) : ℚ) := by
    dsimp only [k, α, β]; push_cast
    field_simp [hs_ne, hp_ne]
  rw [hsplit, hδ_eq, hqBar_eq]; exact sub_add_cancel q qBar
