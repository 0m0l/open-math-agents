import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2
import Mathlib

/-! The order-four orthogonal support reduction. The squared minors of a
unitary are represented by a finite mixture of real frames, obtained from
the convex hull of real trace-one PSD triples. -/

-- Credit: @1tomaszmiller

/- Squared minors of unitary matrices determine all determinants of diagonal sums
under finite mixtures. -/

namespace DeterminantalOrthogonal

open Matrix
open scoped ComplexConjugate

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant of a sum of diagonal matrices in bases related by `U`. -/
def diagonalSumDet (U : unitary (Matrix n n ℂ)) (a b : n → ℂ) : ℂ :=
  (diagonal a + U.val * diagonal b * U.val.conjTranspose).det

/-- Two unitarily diagonalized matrices have the diagonal-sum determinant
of the relative change of basis. -/
theorem det_sum_unitary_diagonals_eq_diagonalSumDet
    (U₁ U₂ : unitary (Matrix n n ℂ)) (a b : n → ℂ) :
    (U₁.val * diagonal a * star U₁.val + U₂.val * diagonal b * star U₂.val).det =
      diagonalSumDet (star U₁ * U₂) a b := by
  let X := U₁.val * diagonal a * star U₁.val
  let Y := U₂.val * diagonal b * star U₂.val
  have hU := Unitary.star_mul_self_of_mem U₁.prop
  have hX : star U₁.val * X * U₁.val = diagonal a := by
    calc
      _ = (star U₁.val * U₁.val) * diagonal a * (star U₁.val * U₁.val) := by
        dsimp only [X]
        noncomm_ring
      _ = _ := by rw [hU, one_mul, mul_one]
  have hY : star U₁.val * Y * U₁.val =
      (star U₁ * U₂).val * diagonal b * (star U₁ * U₂).val.conjTranspose := by
    change star U₁.val * Y * U₁.val =
      (star U₁.val * U₂.val) * diagonal b * (star U₁.val * U₂.val).conjTranspose
    rw [← Matrix.star_eq_conjTranspose, star_mul, star_star]
    dsimp only [Y]
    noncomm_ring
  have h : (star U₁.val * (X + Y) * U₁.val).det =
      diagonalSumDet (star U₁ * U₂) a b := by
    rw [mul_add, add_mul, hX, hY, diagonalSumDet]
  have hd := congrArg Matrix.det hU
  simp only [Matrix.det_mul, Matrix.det_one] at hd
  change (X + Y).det = _
  rw [← h, Matrix.det_mul, Matrix.det_mul]
  linear_combination -(X + Y).det * hd

/-- The squared absolute value of a minor, with its columns ordered by `e`. -/
def minorSquare (U : unitary (Matrix n n ℂ)) (I J : Finset n) (e : I ≃ J) : ℝ :=
  ‖(U.val.submatrix Subtype.val (fun i => (e i).val)).det‖ ^ 2

private def signedWeight (U : unitary (Matrix n n ℂ)) (σ : Equiv.Perm n) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * U.val.conjTranspose.det

private theorem signedExpansion (U : unitary (Matrix n n ℂ)) (a b : n → ℂ)
    (S : Finset n) :
    let M : Matrix n n ℂ := fun i =>
      if i ∈ S then (diagonal a + U.val * diagonal b * U.val.conjTranspose) i
      else (1 : Matrix n n ℂ) i
    M.det = ∑ σ, signedWeight U σ * ∏ i ∈ S, (a i + b (σ i)) := by
  classical
  intro M
  let V := U.val
  let W := V.conjTranspose
  have hWV : W * V = 1 := by
    simpa only [W, V, ← Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem U.prop
  have entries (i j : n) : (M * V) i j = (if i ∈ S then a i + b j else 1) * V i j := by
    have e : (diagonal a + V * diagonal b * W) * V = diagonal a * V + V * diagonal b := by
      rw [add_mul, Matrix.mul_assoc (V * diagonal b), hWV, mul_one]
    by_cases hi : i ∈ S
    · calc
        (M * V) i j = ((diagonal a + V * diagonal b * W) * V) i j := by
          rw [Matrix.mul_apply, Matrix.mul_apply]
          simp only [M, hi, if_true, V, W]
        _ = _ := by rw [e]; simp [hi, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
    · calc
        (M * V) i j = ((1 : Matrix n n ℂ) * V) i j := by
          rw [Matrix.mul_apply, Matrix.mul_apply]
          simp only [M, hi, if_false]
        _ = _ := by simp [hi]
  have hv := congrArg Matrix.det hWV
  simp only [det_mul, det_one] at hv
  calc
    M.det = (M * V).transpose.det * W.det := by
      rw [det_transpose, det_mul]
      linear_combination -M.det * hv
    _ = _ := by
      rw [det_apply', Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ _
      simp only [transpose_apply, entries, Finset.prod_mul_distrib]
      rw [Finset.prod_ite_mem]
      simp only [signedWeight, V, W, Finset.univ_inter]
      ring

private def blockMass (U : unitary (Matrix n n ℂ)) (I J : Finset n) : ℂ :=
  ∑ σ : Equiv.Perm n, if I.image σ = J then signedWeight U σ else 0

private theorem blockMass_eq_minorSquare (U : unitary (Matrix n n ℂ))
    (I J : Finset n) (e : I ≃ J) : blockMass U I J = (minorSquare U I J e : ℂ) := by
  classical
  let b (i : n) : ℂ := if i ∈ J then 1 else 0
  let G := U.val * diagonal b * U.val.conjTranspose
  let M : Matrix n n ℂ := fun i => if i ∈ I then G i else (1 : Matrix n n ℂ) i
  have hcard : I.card = J.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  have hdet : M.det = blockMass U I J := by
    have hexp := signedExpansion U (fun _ => 0) b I
    dsimp at hexp
    simp only [diagonal_zero, zero_add] at hexp
    change M.det = _ at hexp
    rw [hexp, blockMass]
    apply Finset.sum_congr rfl
    intro σ _
    have hall : (∀ i ∈ I, σ i ∈ J) ↔ I.image σ = J := by
      constructor
      · intro h
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.image_subset_iff.mpr h
        · rw [Finset.card_image_of_injective I σ.injective, hcard]
      · intro h i hi
        rw [← h]
        exact Finset.mem_image_of_mem σ hi
    simp only [b, Finset.prod_boole]
    simp [hall]
  let V : Matrix I I ℂ := U.val.submatrix Subtype.val (fun i => (e i).val)
  have hGram : G.submatrix (fun i : I => i.val) (fun i : I => i.val) =
      V * V.conjTranspose := by
    ext i j
    simp only [G, Matrix.submatrix_apply]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [V, Matrix.submatrix_apply, Matrix.mul_diagonal,
      Matrix.conjTranspose_apply, b, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    exact (Equiv.sum_comp e (fun k : J => U.val i.val k.val * star (U.val j.val k.val))).symm
  have hcompress : M.det = (V * V.conjTranspose).det := by
    rw [← hGram]
    have hm : M = Matrix.of (I.piecewise G.row (1 : Matrix n n ℂ).row) := by
      ext i j
      by_cases hi : i ∈ I <;> simp [M, hi, Finset.piecewise, Matrix.row]
    rw [hm, Matrix.det_piecewise_one_eq_submatrix_det]
  rw [← hdet, hcompress, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rfl

private theorem blockMass_eq_zero (U : unitary (Matrix n n ℂ))
    (I J : Finset n) (h : I.card ≠ J.card) : blockMass U I J = 0 := by
  rw [blockMass]
  apply Finset.sum_eq_zero
  intro σ _
  rw [if_neg]
  intro he
  apply h
  rw [← he, Finset.card_image_of_injective I σ.injective]

private theorem fiberSum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (v : ι → κ) (F : κ → ℂ) (w : ι → ℂ) :
    (∑ i, w i * F (v i)) = ∑ j, (∑ i, if v i = j then w i else 0) * F j := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem diagonalSumBlockExpansion
    (U : unitary (Matrix n n ℂ)) (a b : n → ℂ) :
    diagonalSumDet U a b = ∑ S : Finset n, ∑ J : Finset n,
      blockMass U (Finset.univ \ S) J * ((∏ i ∈ S, a i) * ∏ j ∈ J, b j) := by
  classical
  have hexp := signedExpansion U a b Finset.univ
  simp only [Finset.mem_univ, if_true] at hexp
  unfold diagonalSumDet
  rw [hexp]
  have expn (σ : Equiv.Perm n) : (∏ i, (a i + b (σ i))) =
      ∑ S : Finset n, (∏ i ∈ S, a i) * ∏ j ∈ (Finset.univ \ S).image σ, b j := by
    rw [Finset.prod_add, ← Finset.powerset_univ]
    apply Finset.sum_congr rfl
    intro S _
    simp only [Finset.prod_image σ.injective.injOn]
  simp_rw [expn, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [fiberSum (fun σ : Equiv.Perm n => (Finset.univ \ S).image σ)
    (fun J => (∏ i ∈ S, a i) * ∏ j ∈ J, b j)]
  rfl

/-- Matching all squared minors in a finite real-weighted mixture of unitary
matrices implies matching every determinant of diagonal sums. In particular, this
transfers any convex combination of squared-minor arrays to the same convex
combination of determinants. -/
theorem diagonalSumDet_eq_sum_of_minorSquare_eq_sum {ι : Type*} [Fintype ι]
    (U : unitary (Matrix n n ℂ)) (V : ι → unitary (Matrix n n ℂ)) (w : ι → ℝ)
    (h : ∀ (I J : Finset n) (e : I ≃ J),
      minorSquare U I J e = ∑ k, w k * minorSquare (V k) I J e)
    (a b : n → ℂ) :
    diagonalSumDet U a b = ∑ k, (w k : ℂ) * diagonalSumDet (V k) a b := by
  classical
  have hm (I J : Finset n) :
      blockMass U I J = ∑ k, (w k : ℂ) * blockMass (V k) I J := by
    by_cases hc : I.card = J.card
    · let e : I ≃ J := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hc)
      simp only [blockMass_eq_minorSquare _ I J e]
      exact_mod_cast h I J e
    · simp [blockMass_eq_zero _ I J hc]
  simp_rw [diagonalSumBlockExpansion, hm, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := ι))]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_comm (s := Finset.univ (α := ι))]
  exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun k _ => by ring

/-- Convex-set membership for determinants passes from a finite family of
unitaries to any unitary whose squared minors are their weighted average. -/
theorem diagonalSumDet_mem_of_minorSquare_eq_sum {ι : Type*} [Fintype ι]
    (U : unitary (Matrix n n ℂ)) (V : ι → unitary (Matrix n n ℂ)) (w : ι → ℝ)
    (hw₀ : ∀ k, 0 ≤ w k) (hw₁ : ∑ k, w k = 1)
    (h : ∀ (I J : Finset n) (e : I ≃ J),
      minorSquare U I J e = ∑ k, w k * minorSquare (V k) I J e)
    (a b : n → ℂ) {C : Set ℂ} (hC : Convex ℝ C)
    (hV : ∀ k, diagonalSumDet (V k) a b ∈ C) : diagonalSumDet U a b ∈ C := by
  rw [diagonalSumDet_eq_sum_of_minorSquare_eq_sum U V w h a b]
  simpa only [Complex.real_smul] using
    (hC.sum_mem (t := Finset.univ) (w := w) (fun k _ => hw₀ k) hw₁ (fun k _ => hV k))

end

end DeterminantalOrthogonal

/- The squared determinant magnitudes of complementary submatrices of
a unitary matrix agree. Rectangular Sylvester supplies the equality. -/

open Matrix
open scoped ComplexConjugate

namespace DeterminantalOrthogonal

private theorem complementary_blocks_det_sq {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ)
    (h₁ : (Matrix.fromBlocks A B C D).conjTranspose * Matrix.fromBlocks A B C D = 1)
    (h₂ : Matrix.fromBlocks A B C D * (Matrix.fromBlocks A B C D).conjTranspose = 1) :
    ‖A.det‖ ^ 2 = ‖D.det‖ ^ 2 := by
  have hA : A.conjTranspose * A + C.conjTranspose * C = 1 := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at h₁
    exact congrArg Matrix.toBlocks₁₁ h₁
  have hD : C * C.conjTranspose + D * D.conjTranspose = 1 := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at h₂
    exact congrArg Matrix.toBlocks₂₂ h₂
  have hA' : A.conjTranspose * A = 1 - C.conjTranspose * C := eq_sub_iff_add_eq.mpr hA
  have hD' : D * D.conjTranspose = 1 - C * C.conjTranspose :=
    eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hD)
  have he : (A.conjTranspose * A).det = (D * D.conjTranspose).det := by
    rw [hA', hD']
    exact Matrix.det_one_sub_mul_comm C.conjTranspose C
  apply Complex.ofReal_injective
  simpa only [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def,
    mul_comm (conj A.det) A.det, Complex.mul_conj, Complex.normSq_eq_norm_sq] using he

/-- The row and column partitions can be chosen independently. Corresponding
diagonal blocks have equal determinant magnitudes squared. -/
theorem unitary_complementary_submatrix_sq {m n k : Type*}
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq m] [DecidableEq n] [DecidableEq k]
    (U : unitary (Matrix k k ℂ)) (rows cols : m ⊕ n ≃ k) :
    ‖(U.val.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl)).det‖ ^ 2 =
      ‖(U.val.submatrix (rows ∘ Sum.inr) (cols ∘ Sum.inr)).det‖ ^ 2 := by
  let Z := U.val.submatrix rows cols
  have h₁ : Z.conjTranspose * Z = 1 := by
    dsimp only [Z]
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      ← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.prop,
      Matrix.submatrix_one_equiv]
  have h₂ : Z * Z.conjTranspose = 1 := by
    dsimp only [Z]
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem U.prop,
      Matrix.submatrix_one_equiv]
  have hZ := Matrix.fromBlocks_toBlocks Z
  exact complementary_blocks_det_sq Z.toBlocks₁₁ Z.toBlocks₁₂ Z.toBlocks₂₁ Z.toBlocks₂₂
    (by rw [hZ]; exact h₁) (by rw [hZ]; exact h₂)

end DeterminantalOrthogonal

/- Squared minors of sizes one and two suffice to transfer determinants of
diagonal sums in orders up to five. -/

namespace DeterminantalOrthogonal

open Matrix

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Complementary minors of a unitary have identical squared absolute values. -/
theorem minorSquare_eq_compl (U : unitary (Matrix n n ℂ)) (I J : Finset n)
    (e : I ≃ J) (e' : (Iᶜ : Finset n) ≃ (Jᶜ : Finset n)) :
    minorSquare U I J e = minorSquare U Iᶜ Jᶜ e' := by
  classical
  let r (S : Finset n) : S ⊕ (Sᶜ : Finset n) ≃ n :=
    (Equiv.sumCongr (Equiv.refl S) (Equiv.subtypeEquivRight fun _ => Finset.mem_compl)).trans
      (Equiv.sumCompl (fun i => i ∈ S))
  let c := (Equiv.sumCongr e e').trans (r J)
  have h₁ : U.val.submatrix (r I ∘ Sum.inl) (c ∘ Sum.inl) =
      U.val.submatrix Subtype.val (fun i : I => (e i).val) := by
    ext i j
    rfl
  have h₂ : U.val.submatrix (r I ∘ Sum.inr) (c ∘ Sum.inr) =
      U.val.submatrix Subtype.val (fun i : (Iᶜ : Finset n) => (e' i).val) := by
    ext i j
    rfl
  have h := unitary_complementary_submatrix_sq (m := I) (n := (Iᶜ : Finset n)) U (r I) c
  rw [h₁, h₂] at h
  exact h

/-- Matching the squared minors of sizes one and two in a normalized finite
mixture also matches the squared minors of every size in orders up to five. -/
theorem minorSquare_eq_sum_of_smallMinorSquare_eq_sum {ι : Type*} [Fintype ι]
    (hn : Fintype.card n ≤ 5)
    (U : unitary (Matrix n n ℂ)) (V : ι → unitary (Matrix n n ℂ)) (w : ι → ℝ)
    (hw : ∑ k, w k = 1)
    (h : ∀ (I J : Finset n) (e : I ≃ J), 1 ≤ I.card → I.card ≤ 2 →
      minorSquare U I J e = ∑ k, w k * minorSquare (V k) I J e)
    (I J : Finset n) (e : I ≃ J) :
    minorSquare U I J e = ∑ k, w k * minorSquare (V k) I J e := by
  have hsmall : ∀ (A B : Finset n) (f : A ≃ B), A.card ≤ 2 →
      minorSquare U A B f = ∑ k, w k * minorSquare (V k) A B f := by
    intro A B f hA
    by_cases hA₁ : 1 ≤ A.card
    · exact h A B f hA₁ hA
    · have hzero : Fintype.card A = 0 := by simpa using (show A.card = 0 by omega)
      let _ : IsEmpty A := Fintype.card_eq_zero_iff.mp hzero
      simp only [minorSquare, Matrix.det_isEmpty, norm_one, one_pow, mul_one, hw]
  by_cases hI : I.card ≤ 2
  · exact hsmall I J e hI
  · have hcard : I.card = J.card := by
      simpa only [Fintype.card_coe] using Fintype.card_congr e
    have hcI := I.card_compl_add_card
    have hcJ := J.card_compl_add_card
    let e' : (Iᶜ : Finset n) ≃ (Jᶜ : Finset n) :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; omega)
    simp_rw [minorSquare_eq_compl _ I J e e']
    exact hsmall Iᶜ Jᶜ e' (by omega)

/-- Determinants of diagonal sums in orders up to five respect any normalized
mixture that matches the squared minors of sizes one and two. -/
theorem diagonalSumDet_eq_sum_of_smallMinorSquare_eq_sum {ι : Type*} [Fintype ι]
    (hn : Fintype.card n ≤ 5)
    (U : unitary (Matrix n n ℂ)) (V : ι → unitary (Matrix n n ℂ)) (w : ι → ℝ)
    (hw : ∑ k, w k = 1)
    (h : ∀ (I J : Finset n) (e : I ≃ J), 1 ≤ I.card → I.card ≤ 2 →
      minorSquare U I J e = ∑ k, w k * minorSquare (V k) I J e)
    (a b : n → ℂ) :
    diagonalSumDet U a b = ∑ k, (w k : ℂ) * diagonalSumDet (V k) a b :=
  diagonalSumDet_eq_sum_of_minorSquare_eq_sum U V w
    (minorSquare_eq_sum_of_smallMinorSquare_eq_sum hn U V w hw h) a b

/-- Convex-set membership for determinants in orders up to five transfers
through a convex mixture that matches squared minors of sizes one and two. -/
theorem diagonalSumDet_mem_of_smallMinorSquare_eq_sum {ι : Type*} [Fintype ι]
    (hn : Fintype.card n ≤ 5)
    (U : unitary (Matrix n n ℂ)) (V : ι → unitary (Matrix n n ℂ)) (w : ι → ℝ)
    (hw₀ : ∀ k, 0 ≤ w k) (hw₁ : ∑ k, w k = 1)
    (h : ∀ (I J : Finset n) (e : I ≃ J), 1 ≤ I.card → I.card ≤ 2 →
      minorSquare U I J e = ∑ k, w k * minorSquare (V k) I J e)
    (a b : n → ℂ) {C : Set ℂ} (hC : Convex ℝ C)
    (hV : ∀ k, diagonalSumDet (V k) a b ∈ C) : diagonalSumDet U a b ∈ C :=
  diagonalSumDet_mem_of_minorSquare_eq_sum U V w hw₀ hw₁
    (minorSquare_eq_sum_of_smallMinorSquare_eq_sum hn U V w hw₁ h) a b hC hV

/-- The Marcus–de Oliveira conclusion for two unitarily diagonalized matrices
follows from the conclusion for a convex family that matches the first- and
second-order squared minors of the relative change of basis. -/
theorem det_sum_unitary_diagonals_mem_convexHull_of_smallMinorSquare_eq_sum
    {ι : Type*} [Fintype ι] (hn : Fintype.card n ≤ 5)
    (U₁ U₂ : unitary (Matrix n n ℂ)) (V : ι → unitary (Matrix n n ℂ)) (w : ι → ℝ)
    (hw₀ : ∀ k, 0 ≤ w k) (hw₁ : ∑ k, w k = 1)
    (h : ∀ (I J : Finset n) (e : I ≃ J), 1 ≤ I.card → I.card ≤ 2 →
      minorSquare (star U₁ * U₂) I J e = ∑ k, w k * minorSquare (V k) I J e)
    (a b : n → ℂ)
    (hV : ∀ k, diagonalSumDet (V k) a b ∈
      convexHull ℝ { ∏ i, (a i + b (σ i)) | σ : Equiv.Perm n }) :
    (U₁.val * diagonal a * star U₁.val + U₂.val * diagonal b * star U₂.val).det ∈
      convexHull ℝ { ∏ i, (a i + b (σ i)) | σ : Equiv.Perm n } := by
  rw [det_sum_unitary_diagonals_eq_diagonalSumDet]
  exact diagonalSumDet_mem_of_smallMinorSquare_eq_sum hn (star U₁ * U₂) V w hw₀ hw₁ h a b
    (convex_convexHull ℝ _) hV

/-- In order four, at the second order it is enough to match those minors that
include a fixed row. -/
theorem smallMinorSquare_eq_sum_of_markedMinorSquare_eq_sum {ι : Type*} [Fintype ι]
    (hn : Fintype.card n = 4) (r : n)
    (U : unitary (Matrix n n ℂ)) (V : ι → unitary (Matrix n n ℂ)) (w : ι → ℝ)
    (h : ∀ (I J : Finset n) (e : I ≃ J), (I.card = 1 ∨ I.card = 2 ∧ r ∈ I) →
      minorSquare U I J e = ∑ k, w k * minorSquare (V k) I J e)
    (I J : Finset n) (e : I ≃ J) (h₀ : 1 ≤ I.card) (h₁ : I.card ≤ 2) :
    minorSquare U I J e = ∑ k, w k * minorSquare (V k) I J e := by
  by_cases hI₁ : I.card = 1
  · exact h I J e (Or.inl hI₁)
  have hI₂ : I.card = 2 := by omega
  by_cases hr : r ∈ I
  · exact h I J e (Or.inr ⟨hI₂, hr⟩)
  have hcard : I.card = J.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  have hcI := I.card_compl_add_card
  have hcJ := J.card_compl_add_card
  let e' : (Iᶜ : Finset n) ≃ (Jᶜ : Finset n) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; omega)
  simp_rw [minorSquare_eq_compl _ I J e e']
  exact h Iᶜ Jᶜ e' (Or.inr ⟨by omega, Finset.mem_compl.mpr hr⟩)

/-- In order four, matching singleton minors and the two-minors through a
fixed row also matches every other squared minor. -/
theorem minorSquare_eq_sum_of_markedMinorSquare_eq_sum {ι : Type*} [Fintype ι]
    (hn : Fintype.card n = 4) (r : n)
    (U : unitary (Matrix n n ℂ)) (V : ι → unitary (Matrix n n ℂ)) (w : ι → ℝ)
    (hw : ∑ k, w k = 1)
    (h : ∀ (I J : Finset n) (e : I ≃ J), (I.card = 1 ∨ I.card = 2 ∧ r ∈ I) →
      minorSquare U I J e = ∑ k, w k * minorSquare (V k) I J e)
    (I J : Finset n) (e : I ≃ J) :
    minorSquare U I J e = ∑ k, w k * minorSquare (V k) I J e :=
  minorSquare_eq_sum_of_smallMinorSquare_eq_sum (by omega) U V w hw
    (smallMinorSquare_eq_sum_of_markedMinorSquare_eq_sum hn r U V w h) I J e

/-- Order-four determinant membership transfers through a normalized convex
mixture checking singleton minors and the two-minors through a fixed row. -/
theorem diagonalSumDet_mem_of_markedMinorSquare_eq_sum {ι : Type*} [Fintype ι]
    (hn : Fintype.card n = 4) (r : n)
    (U : unitary (Matrix n n ℂ)) (V : ι → unitary (Matrix n n ℂ)) (w : ι → ℝ)
    (hw₀ : ∀ k, 0 ≤ w k) (hw₁ : ∑ k, w k = 1)
    (h : ∀ (I J : Finset n) (e : I ≃ J), (I.card = 1 ∨ I.card = 2 ∧ r ∈ I) →
      minorSquare U I J e = ∑ k, w k * minorSquare (V k) I J e)
    (a b : n → ℂ) {C : Set ℂ} (hC : Convex ℝ C)
    (hV : ∀ k, diagonalSumDet (V k) a b ∈ C) : diagonalSumDet U a b ∈ C :=
  diagonalSumDet_mem_of_minorSquare_eq_sum U V w hw₀ hw₁
    (minorSquare_eq_sum_of_markedMinorSquare_eq_sum hn r U V w hw₁ h) a b hC hV

end

end DeterminantalOrthogonal

/- Real rank-two effects encode the squared amplitudes of complex rows
under real linear tests. A fixed real row makes the anchored minors such tests. -/

open Matrix
open scoped BigOperators ComplexConjugate

namespace DeterminantalOrthogonal

/-- The real part of the Hermitian rank-one row projector. Its displayed
outer-product decomposition shows its range is spanned by two real vectors. -/
noncomputable def realRowEffect {n : Type*} (q : n → ℂ) : Matrix n n ℝ :=
  Matrix.vecMulVec (fun j => (q j).re) (fun j => (q j).re) +
    Matrix.vecMulVec (fun j => (q j).im) (fun j => (q j).im)

theorem realRowEffect_apply {n : Type*} (q : n → ℂ) (j k : n) :
    realRowEffect q j k = (q j * conj (q k)).re := by
  simp [realRowEffect, Matrix.vecMulVec_apply, Complex.mul_re]

theorem realRowEffect_posSemidef {n : Type*} [Fintype n] (q : n → ℂ) :
    (realRowEffect q).PosSemidef := by
  unfold realRowEffect
  apply Matrix.PosSemidef.add
  · simpa using Matrix.posSemidef_vecMulVec_self_star (fun j => (q j).re)
  · simpa using Matrix.posSemidef_vecMulVec_self_star (fun j => (q j).im)

theorem realRowEffect_rank_le_two {n : Type*} [Fintype n] (q : n → ℂ) :
    (realRowEffect q).rank ≤ 2 := by
  let A : Matrix n (Fin 2) ℝ := Matrix.of (fun i j =>
    if j = 0 then (q i).re else (q i).im)
  have h : realRowEffect q = A * A.transpose := by
    ext i j
    simp [realRowEffect, A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply]
  rw [h]
  exact (Matrix.rank_mul_le_left A A.transpose).trans (Matrix.rank_le_card_width A)

/-- Evaluation at a real quadratic form is linear in the matrix being tested. -/
noncomputable def realFormEval {n : Type*} [Fintype n]
    (r : n → ℝ) : Matrix n n ℝ →ₗ[ℝ] ℝ where
  toFun E := r ⬝ᵥ (E *ᵥ r)
  map_add' E F := by simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' c E := by simp [Matrix.smul_mulVec, dotProduct_smul]

theorem normSq_real_linear {n : Type*} [Fintype n] (q : n → ℂ) (r : n → ℝ) :
    Complex.normSq (∑ j, q j * (r j : ℂ)) = realFormEval r (realRowEffect q) := by
  simp only [Complex.normSq_apply, Complex.re_sum, Complex.im_sum, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add,
    LinearMap.coe_mk, AddHom.coe_mk, realFormEval, Matrix.mulVec, dotProduct, realRowEffect,
    Matrix.add_apply, Matrix.vecMulVec_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  ring

theorem norm_sq_real_linear {n : Type*} [Fintype n] (q : n → ℂ) (r : n → ℝ) :
    ‖∑ j, q j * (r j : ℂ)‖ ^ 2 = realFormEval r (realRowEffect q) :=
  (Complex.normSq_eq_norm_sq _).symm.trans (normSq_real_linear q r)

theorem realRowEffect_trace_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (W : unitary (Matrix n n ℂ)) (i : n) : (realRowEffect (W.val i)).trace = 1 := by
  have he := congrArg (fun A : Matrix n n ℂ => (A i i).re) (Unitary.mul_star_self_of_mem W.prop)
  simpa only [Matrix.trace, Matrix.diag_apply, realRowEffect_apply, Matrix.mul_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum,
    Matrix.one_apply_eq, Complex.one_re] using he

theorem realRowEffect_sum_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (W : unitary (Matrix n n ℂ)) : (∑ i, realRowEffect (W.val i)) = 1 := by
  ext j k
  have he := congrArg (fun A : Matrix n n ℂ => (A k j).re) (Unitary.star_mul_self_of_mem W.prop)
  change ((star W.val * W.val) k j).re = ((1 : Matrix n n ℂ) k j).re at he
  rw [Matrix.sum_apply]
  simp only [realRowEffect_apply] 
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.re_sum, mul_comm (conj _) (_ : ℂ)] at he
  by_cases h : j = k
  · subst k
    simpa only [Matrix.one_apply_eq, Complex.one_re] using he
  · simpa only [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h), Complex.zero_re] using he

/-- An entry of the reconstructed row is a real linear test of the complex
coordinate row, so its squared magnitude is linear in the effect. -/
theorem reconstructed_entry_sq {m n : Type*} [Fintype m]
    (q : m → ℂ) (R : m → n → ℝ) (j : n) :
    ‖∑ ℓ, q ℓ * (R ℓ j : ℂ)‖ ^ 2 = realFormEval (fun ℓ => R ℓ j) (realRowEffect q) :=
  norm_sq_real_linear q _

/-- A 2×2 minor with one fixed real row is another real linear test. -/
theorem fixed_real_row_minor_sq {m n : Type*} [Fintype m]
    (q : m → ℂ) (R : m → n → ℝ) (r₀ : n → ℝ) (j k : n) :
    ‖(r₀ j : ℂ) * (∑ ℓ, q ℓ * (R ℓ k : ℂ)) -
      (r₀ k : ℂ) * (∑ ℓ, q ℓ * (R ℓ j : ℂ))‖ ^ 2 =
      realFormEval (fun ℓ => r₀ j * R ℓ k - r₀ k * R ℓ j) (realRowEffect q) := by
  rw [← norm_sq_real_linear q]
  congr 1
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  push_cast
  ring

end DeterminantalOrthogonal

/- Squared singleton and marked two-row minors are determined by real row
effects when the chosen row and the reconstruction matrix are real. -/

namespace DeterminantalOrthogonal

open Matrix

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem minorSquare_finOne (U : unitary (Matrix n n ℂ))
    (I J : Finset n) (e : I ≃ J) (p : Fin 1 ≃ I) :
    minorSquare U I J e = ‖U.val (p 0).val (e (p 0)).val‖ ^ 2 := by
  unfold minorSquare
  rw [← Matrix.det_submatrix_equiv_self p, Matrix.det_fin_one]
  rfl

private theorem minorSquare_finTwo (U : unitary (Matrix n n ℂ))
    (I J : Finset n) (e : I ≃ J) (p : Fin 2 ≃ I) :
    minorSquare U I J e =
      ‖U.val (p 0).val (e (p 0)).val * U.val (p 1).val (e (p 1)).val -
        U.val (p 0).val (e (p 1)).val * U.val (p 1).val (e (p 0)).val‖ ^ 2 := by
  unfold minorSquare
  rw [← Matrix.det_submatrix_equiv_self p, Matrix.det_fin_two]
  rfl

/-- Matching the real row effects after a common real reconstruction gives
the corresponding squared-minor identities for all singletons and all
two-row minors through the fixed real row. -/
theorem markedMinorSquare_eq_sum_of_realRowEffect_eq_sum {ι m : Type*}
    [Fintype ι] [Fintype m]
    (r : n) (v : n → ℝ) (R : m → n → ℝ)
    (U : unitary (Matrix n n ℂ)) (V : ι → unitary (Matrix n n ℂ))
    (q : n → m → ℂ) (Q : ι → n → m → ℂ) (w : ι → ℝ)
    (hw : ∑ k, w k = 1)
    (hU₀ : ∀ j, U.val r j = (v j : ℂ))
    (hV₀ : ∀ k j, (V k).val r j = (v j : ℂ))
    (hU : ∀ i ≠ r, ∀ j, U.val i j = ∑ l, q i l * (R l j : ℂ))
    (hV : ∀ k i, i ≠ r → ∀ j, (V k).val i j = ∑ l, Q k i l * (R l j : ℂ))
    (hE : ∀ i ≠ r, realRowEffect (q i) = ∑ k, w k • realRowEffect (Q k i))
    (I J : Finset n) (e : I ≃ J) (hIJ : I.card = 1 ∨ I.card = 2 ∧ r ∈ I) :
    minorSquare U I J e = ∑ k, w k * minorSquare (V k) I J e := by
  have hform (i : n) (hi : i ≠ r) (s : m → ℝ) :
      realFormEval s (realRowEffect (q i)) = ∑ k, w k * realFormEval s (realRowEffect (Q k i)) := by
    rw [hE i hi, map_sum]
    simp only [map_smul, smul_eq_mul]
  rcases hIJ with hI | ⟨hI, hr⟩
  · let p : Fin 1 ≃ I := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin, Fintype.card_coe] using hI.symm)
    simp only [minorSquare_finOne _ I J e p]
    by_cases hi : (p 0).val = r
    · simp only [hi, hU₀, hV₀, ← Finset.sum_mul, hw, one_mul]
    · simp_rw [hU _ hi, hV _ _ hi, reconstructed_entry_sq]
      exact hform _ hi _
  · let p₀ : Fin 2 ≃ I := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin, Fintype.card_coe] using hI.symm)
    let p : Fin 2 ≃ I := (Equiv.swap 0 (p₀.symm ⟨r, hr⟩)).trans p₀
    have hp₀ : p 0 = ⟨r, hr⟩ := by simp [p]
    have hp₁ : (p 1).val ≠ r := by
      intro he
      have hEq : p 1 = p 0 := Subtype.ext (he.trans (congrArg Subtype.val hp₀).symm)
      exact (by decide : (1 : Fin 2) ≠ 0) (p.injective hEq)
    simp_rw [minorSquare_finTwo _ I J e p, congrArg Subtype.val hp₀, hU₀, hV₀,
      hU _ hp₁, hV _ _ hp₁, fixed_real_row_minor_sq]
    exact hform _ hp₁ _

end

end DeterminantalOrthogonal

/- The perturbation space for three rank-two real effects has more directions
than the space of traceless symmetric 3×3 matrices. -/

open Matrix
open scoped BigOperators

namespace DeterminantalOrthogonal

private noncomputable def symmTraceCoordinates :
    Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] (Fin 5 → ℝ) :=
  LinearMap.pi ![Matrix.entryLinearMap ℝ ℝ 0 0,
    Matrix.entryLinearMap ℝ ℝ 1 1, Matrix.entryLinearMap ℝ ℝ 0 1,
    Matrix.entryLinearMap ℝ ℝ 0 2, Matrix.entryLinearMap ℝ ℝ 1 2]

private theorem symmTraceCoordinates_eq_zero
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hs : A.IsSymm) (ht : A.trace = 0)
    (hc : symmTraceCoordinates A = 0) : A = 0 := by
  have h00 : A 0 0 = 0 := congrFun hc 0
  have h11 : A 1 1 = 0 := congrFun hc 1
  have h01 : A 0 1 = 0 := congrFun hc 2
  have h02 : A 0 2 = 0 := congrFun hc 3
  have h12 : A 1 2 = 0 := congrFun hc 4
  have h22 : A 2 2 = 0 := by simpa [Matrix.trace_fin_three, h00, h11] using ht
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h02
  · exact (hs.apply 0 1).trans h01
  · exact h11
  · exact h12
  · exact (hs.apply 0 2).trans h02
  · exact (hs.apply 1 2).trans h12
  · exact h22

/-- Any six traceless symmetric real 3×3 matrices are linearly dependent. -/
theorem symm_trace_zero_six_dep
    (M : Fin 3 ⊕ Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hs : ∀ i, (M i).IsSymm) (ht : ∀ i, (M i).trace = 0) :
    ∃ c : Fin 3 ⊕ Fin 3 → ℝ, (∑ i, c i • M i) = 0 ∧ ∃ i, c i ≠ 0 := by
  have hdep : ¬LinearIndependent ℝ (fun i => symmTraceCoordinates (M i)) := by
    intro hind
    have h := hind.fintype_card_le_finrank
    norm_num [Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at h
  obtain ⟨c, hc, hne⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let A : Matrix (Fin 3) (Fin 3) ℝ := ∑ i, c i • M i
  have hAs : A.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [A, Matrix.sum_apply, Matrix.smul_apply, (hs _).apply i j]
  have hAt : A.trace = 0 := by simp [A, Matrix.trace_sum, Matrix.trace_smul, ht]
  have hAc : symmTraceCoordinates A = 0 := by simpa [A, map_sum, map_smul] using hc
  exact ⟨c, symmTraceCoordinates_eq_zero A hAs hAt hAc, hne⟩

/-- Two independent traceless symmetric directions in each of three effects
always admit a nonzero perturbation that keeps their sum fixed. -/
theorem three_effects_perturbation
    (G H : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hGs : ∀ i, (G i).IsSymm) (hHs : ∀ i, (H i).IsSymm)
    (hGt : ∀ i, (G i).trace = 0) (hHt : ∀ i, (H i).trace = 0)
    (hInd : ∀ (i : Fin 3) (x y : ℝ), x • G i + y • H i = 0 → x = 0 ∧ y = 0) :
    ∃ (c d : Fin 3 → ℝ), (∑ i, (c i • G i + d i • H i)) = 0 ∧
      ∃ i, c i • G i + d i • H i ≠ 0 := by
  obtain ⟨z, hz, hne⟩ := symm_trace_zero_six_dep (Sum.elim G H)
    (fun i => Sum.rec hGs hHs i) (fun i => Sum.rec hGt hHt i)
  refine ⟨fun i => z (.inl i), fun i => z (.inr i), ?_, ?_⟩
  · simpa [Fintype.sum_sum_type, Finset.sum_add_distrib] using hz
  · obtain ⟨i, hi⟩ := hne
    cases i with
    | inl i => exact ⟨i, fun h => hi (hInd i _ _ h).1⟩
    | inr i => exact ⟨i, fun h => hi (hInd i _ _ h).2⟩

/-- Each real two-plane carries two independent symmetric traceless
perturbation matrices supported in that plane. -/
theorem orthonormal_plane_directions
    (u v : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    let G := Matrix.vecMulVec u u - Matrix.vecMulVec v v
    let H := Matrix.vecMulVec u v + Matrix.vecMulVec v u
    G.IsSymm ∧ H.IsSymm ∧ G.trace = 0 ∧ H.trace = 0 ∧
      (∀ x y : ℝ, x • G + y • H = 0 → x = 0 ∧ y = 0) := by
  intro G H
  have hvu : v ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans huv
  refine ⟨?_, ?_, ?_, ?_, fun x y he => ?_⟩
  · change G.transpose = G
    simp [G, Matrix.transpose_sub, Matrix.transpose_vecMulVec]
  · change H.transpose = H
    simp [H, Matrix.transpose_add, Matrix.transpose_vecMulVec, add_comm]
  · simp [G, Matrix.trace_sub, hu, hv]
  · simp [H, Matrix.trace_add, huv, hvu]
  have hm : (x • G + y • H) *ᵥ u = x • u + y • v := by
    simp [G, H, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec, hu, hvu]
  rw [he, Matrix.zero_mulVec] at hm
  have hx := congrArg (fun a => u ⬝ᵥ a) hm
  have hy := congrArg (fun a => v ⬝ᵥ a) hm
  exact ⟨(by simpa [dotProduct_add, dotProduct_smul, hu, huv] using hx.symm),
    (by simpa [dotProduct_add, dotProduct_smul, hv, hvu] using hy.symm)⟩


private theorem plane_directions_psd_bound {n : Type} [Fintype n]
    (u v : n → ℝ) (ρ x y : ℝ) (hxy : |x| + |y| ≤ ρ) :
    let P := Matrix.vecMulVec u u + Matrix.vecMulVec v v
    let G := Matrix.vecMulVec u u - Matrix.vecMulVec v v
    let H := Matrix.vecMulVec u v + Matrix.vecMulVec v u
    (ρ • P + x • G + y • H).PosSemidef := by
  intro P G H
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [Matrix.isHermitian_iff_isSymm]
    change (ρ • P + x • G + y • H).transpose = _
    simp only [P, G, H, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_vecMulVec]
    rw [add_comm (Matrix.vecMulVec v u)]
  · intro z
    let p := z ⬝ᵥ u
    let q := z ⬝ᵥ v
    have hform :
        star z ⬝ᵥ ((ρ • P + x • G + y • H) *ᵥ z) =
          ρ * (p ^ 2 + q ^ 2) + (x * (p ^ 2 - q ^ 2) + y * (2 * p * q)) := by
      simp only [star_trivial, P, G, H, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_add, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, dotProduct_comm u z, dotProduct_comm v z, p, q]
      ring
    rw [hform]
    have hp : |p ^ 2 - q ^ 2| ≤ p ^ 2 + q ^ 2 := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg p, sq_nonneg q]
    have hq : |2 * p * q| ≤ p ^ 2 + q ^ 2 := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (p + q), sq_nonneg (p - q)]
    have habs : |x * (p ^ 2 - q ^ 2) + y * (2 * p * q)| ≤ ρ * (p ^ 2 + q ^ 2) := by
      calc
        _ ≤ |x * (p ^ 2 - q ^ 2)| + |y * (2 * p * q)| := abs_add_le _ _
        _ = |x| * |p ^ 2 - q ^ 2| + |y| * |2 * p * q| := by rw [abs_mul, abs_mul]
        _ ≤ |x| * (p ^ 2 + q ^ 2) + |y| * (p ^ 2 + q ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hp (abs_nonneg x))
            (mul_le_mul_of_nonneg_left hq (abs_nonneg y))
        _ = (|x| + |y|) * (p ^ 2 + q ^ 2) := by ring
        _ ≤ ρ * (p ^ 2 + q ^ 2) := mul_le_mul_of_nonneg_right hxy (by positivity)
    linarith only [(abs_le.mp habs).1]

/-- If an effect dominates `ρ` times the plane projector, perturbations in
both signs of these two directions are feasible whenever `|x|+|y| ≤ ρ`. -/
theorem positive_plane_perturbation {n : Type} [Fintype n]
    (E : Matrix n n ℝ) (u v : n → ℝ) (ρ x y : ℝ) (hxy : |x| + |y| ≤ ρ)
    (hE : (E - ρ • (Matrix.vecMulVec u u + Matrix.vecMulVec v v)).PosSemidef) :
    let G := Matrix.vecMulVec u u - Matrix.vecMulVec v v
    let H := Matrix.vecMulVec u v + Matrix.vecMulVec v u
    (E + (x • G + y • H)).PosSemidef ∧ (E - (x • G + y • H)).PosSemidef := by
  intro G H
  let P := Matrix.vecMulVec u u + Matrix.vecMulVec v v
  let T := x • G + y • H
  have hplus : (ρ • P + x • G + y • H).PosSemidef :=
    plane_directions_psd_bound u v ρ x y hxy
  have hminus : (ρ • P + (-x) • G + (-y) • H).PosSemidef :=
    plane_directions_psd_bound u v ρ (-x) (-y) (by simpa using hxy)
  constructor
  · convert hE.add hplus using 1
    change E + T = E - ρ • P + (ρ • P + x • G + y • H)
    dsimp only [T]
    abel
  · convert hE.add hminus using 1
    change E - T = E - ρ • P + (ρ • P + (-x) • G + (-y) • H)
    simp only [T, neg_smul]
    abel


/-- Three effects that are positive in two orthonormal directions each
cannot be an extreme trace-one triple: a common small perturbation leaves
the sum and all traces fixed, while preserving positivity in either sign. -/
theorem nonzero_effect_triple_perturbation
    (E : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (u v : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hu : ∀ i, u i ⬝ᵥ u i = 1) (hv : ∀ i, v i ⬝ᵥ v i = 1)
    (huv : ∀ i, u i ⬝ᵥ v i = 0)
    (hE : ∀ i, (E i - ρ • (Matrix.vecMulVec (u i) (u i) +
      Matrix.vecMulVec (v i) (v i))).PosSemidef) :
    ∃ H : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ, (∑ i, H i) = 0 ∧
      (∀ i, (H i).trace = 0) ∧ (∃ i, H i ≠ 0) ∧
      ∀ i, (E i + H i).PosSemidef ∧ (E i - H i).PosSemidef := by
  let G (i : Fin 3) := Matrix.vecMulVec (u i) (u i) - Matrix.vecMulVec (v i) (v i)
  let J (i : Fin 3) := Matrix.vecMulVec (u i) (v i) + Matrix.vecMulVec (v i) (u i)
  have hdirs (i : Fin 3) : (G i).IsSymm ∧ (J i).IsSymm ∧
      (G i).trace = 0 ∧ (J i).trace = 0 ∧
      (∀ x y : ℝ, x • G i + y • J i = 0 → x = 0 ∧ y = 0) :=
    orthonormal_plane_directions (u i) (v i) (hu i) (hv i) (huv i)
  obtain ⟨c,d,hs,hne⟩ := three_effects_perturbation G J (fun i => (hdirs i).1)
    (fun i => (hdirs i).2.1) (fun i => (hdirs i).2.2.1)
    (fun i => (hdirs i).2.2.2.1) (fun i => (hdirs i).2.2.2.2)
  let C : ℝ := ∑ i, (|c i| + |d i|)
  have hC : 0 < 1 + C := by
    dsimp only [C]
    positivity
  let ε := ρ / (1 + C)
  have hε : 0 < ε := div_pos hρ hC
  have hsmall (i : Fin 3) : |ε * c i| + |ε * d i| ≤ ρ := by
    rw [abs_mul, abs_mul, abs_of_pos hε, ← mul_add]
    have hi : |c i| + |d i| ≤ C :=
      Finset.single_le_sum (fun j _ => add_nonneg (abs_nonneg (c j)) (abs_nonneg (d j)))
        (Finset.mem_univ i)
    calc
      _ ≤ ε * (1 + C) := mul_le_mul_of_nonneg_left (by linarith only [hi]) hε.le
      _ = ρ := div_mul_cancel₀ _ hC.ne'
  let H (i : Fin 3) := (ε * c i) • G i + (ε * d i) • J i
  have hH (i : Fin 3) : H i = ε • (c i • G i + d i • J i) := by
    simp only [H, smul_add, smul_smul]
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · simp only [hH, ← Finset.smul_sum, hs, smul_zero]
  · intro i
    simp only [H, Matrix.trace_add, Matrix.trace_smul,
      (hdirs i).2.2.1, (hdirs i).2.2.2.1, smul_zero, add_zero]
  · obtain ⟨i, hi⟩ := hne
    exact ⟨i, by rw [hH]; exact smul_ne_zero hε.ne' hi⟩
  · intro i
    exact positive_plane_perturbation (E i) (u i) (v i) ρ (ε * c i) (ε * d i)
      (hsmall i) (hE i)


private theorem unitary_real_columns_dot {n : Type} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℝ)) (i j : n) :
    (fun k => U.val k i) ⬝ᵥ (fun k => U.val k j) = (1 : Matrix n n ℝ) i j := by
  have h := congrArg (fun A : Matrix n n ℝ => A i j) (Unitary.star_mul_self_of_mem U.prop)
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, dotProduct]
    using h

private theorem conjugated_single_diagonal {n : Type} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℝ)) (i : n) :
    U.val * Matrix.diagonal (Pi.single i 1) * star U.val =
      Matrix.vecMulVec (fun k => U.val k i) (fun k => U.val k i) := by
  classical
  ext p q
  rw [Matrix.mul_apply]
  simp [Matrix.mul_diagonal, Matrix.vecMulVec_apply, Pi.single_apply, ite_mul, mul_ite]

/-- Two positive eigenvalues yield a quantitative lower bound on their plane. -/
theorem two_positive_spectral_directions {n : Type} [Fintype n] [DecidableEq n]
    (E : Matrix n n ℝ) (hE : E.PosSemidef) (hrank : 2 ≤ E.rank) :
    ∃ (u v : n → ℝ) (ρ : ℝ), 0 < ρ ∧
      u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ u ⬝ᵥ v = 0 ∧
      (E - ρ • (Matrix.vecMulVec u u + Matrix.vecMulVec v v)).PosSemidef := by
  classical
  let S := hE.isHermitian
  let ev := S.eigenvalues
  have hr : 1 < Fintype.card {i // ev i ≠ 0} := by
    change 1 < Fintype.card {i // S.eigenvalues i ≠ 0}
    rw [← S.rank_eq_card_non_zero_eigs]
    omega
  let hNontrivial : Nontrivial {i // ev i ≠ 0} := Fintype.one_lt_card_iff_nontrivial.mp hr
  obtain ⟨i, j, hij⟩ := exists_pair_ne {i // ev i ≠ 0}
  have hij' : i.val ≠ j.val := fun eq => hij (Subtype.ext eq)
  let U := S.eigenvectorUnitary
  let u (k : n) := U.val k i.val
  let v (k : n) := U.val k j.val
  let ρ := min (ev i.val) (ev j.val)
  have hρ : 0 < ρ := lt_min
    (lt_of_le_of_ne (hE.eigenvalues_nonneg i.val) i.prop.symm)
    (lt_of_le_of_ne (hE.eigenvalues_nonneg j.val) j.prop.symm)
  refine ⟨u, v, ρ, hρ, ?_, ?_, ?_, ?_⟩
  · simpa [u] using unitary_real_columns_dot U i.val i.val
  · simpa [v] using unitary_real_columns_dot U j.val j.val
  · simpa [u, v, Matrix.one_apply_ne hij'] using unitary_real_columns_dot U i.val j.val
  let L := ((Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U).toAlgEquiv.toAlgHom).comp
    (Matrix.diagonalAlgHom ℝ)
  have hL : L ev = E := S.spectral_theorem.symm
  let d : n → ℝ := Pi.single i.val 1 + Pi.single j.val 1
  have hD : L d = Matrix.vecMulVec u u + Matrix.vecMulVec v v := by
    rw [show d = Pi.single i.val 1 + Pi.single j.val 1 from rfl, map_add]
    exact congrArg₂ (· + ·) (conjugated_single_diagonal U i.val) (conjugated_single_diagonal U j.val)
  have h0 : (Matrix.diagonal (ev - ρ • d)).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro k
    by_cases hi : k = i.val
    · subst k
      simp [d, ρ, hij']
    by_cases hj : k = j.val
    · subst k
      simp [d, ρ, Ne.symm hij']
    simpa [d, Pi.single_apply, hi, hj, Ne.symm hi, Ne.symm hj] using hE.eigenvalues_nonneg k
  have hpos : (L (ev - ρ • d)).PosSemidef := by
    change (U.val * Matrix.diagonal (ev - ρ • d) * star U.val).PosSemidef
    simpa only [Matrix.star_eq_conjTranspose] using h0.mul_mul_conjTranspose_same U.val
  simpa only [map_sub, map_smul, hL, hD] using hpos

/-- A trace-one rank-one positive semidefinite matrix is the projector onto a
unit real vector. -/
theorem rank_one_effect_is_projection {n : Type} [Fintype n] [DecidableEq n]
    (E : Matrix n n ℝ) (hE : E.PosSemidef) (hrank : E.rank = 1) (ht : E.trace = 1) :
    ∃ u : n → ℝ, u ⬝ᵥ u = 1 ∧ E = Matrix.vecMulVec u u := by
  classical
  let S := hE.isHermitian
  let ev := S.eigenvalues
  have hr : Fintype.card {i // ev i ≠ 0} = 1 := S.rank_eq_card_non_zero_eigs.symm.trans hrank
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp hr
  have hz (j : n) (hj : j ≠ i.val) : ev j = 0 := by
    by_contra h
    exact hj (congrArg Subtype.val (hi ⟨j,h⟩))
  let U := S.eigenvectorUnitary
  have hDiag : E = U.val * Matrix.diagonal ev * star U.val := S.spectral_theorem
  have htrace := congrArg Matrix.trace hDiag
  rw [ht, Matrix.trace_mul_cycle, Unitary.star_mul_self_of_mem U.prop,
    Matrix.one_mul, Matrix.trace_diagonal] at htrace
  have he : ev i.val = 1 := by
    rw [Finset.sum_eq_single i.val (fun j _ hj => hz j hj) (by simp)] at htrace
    exact htrace.symm
  have heq : ev = Pi.single i.val 1 := by
    funext j
    by_cases h : j = i.val
    · subst j
      simpa using he
    · simpa only [Pi.single_eq_of_ne h] using hz j h
  refine ⟨fun k => U.val k i.val, ?_, ?_⟩
  · simpa using unitary_real_columns_dot U i.val i.val
  · calc
      E = U.val * Matrix.diagonal ev * star U.val := hDiag
      _ = U.val * Matrix.diagonal (Pi.single i.val 1) * star U.val :=
        congrArg (fun d => U.val * Matrix.diagonal d * star U.val) heq
      _ = _ := conjugated_single_diagonal U i.val


/-- Three real PSD effects of rank at least two admit a common nonzero
traceless perturbation in both signs. -/
theorem nonzero_rank_two_triple_perturbation
    (E : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hE : ∀ i, (E i).PosSemidef) (hrank : ∀ i, 2 ≤ (E i).rank) :
    ∃ H : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ, (∑ i, H i) = 0 ∧
      (∀ i, (H i).trace = 0) ∧ (∃ i, H i ≠ 0) ∧
      ∀ i, (E i + H i).PosSemidef ∧ (E i - H i).PosSemidef := by
  choose u v ρ hρ hu hv huv hd using fun i =>
    two_positive_spectral_directions (E i) (hE i) (hrank i)
  let τ := min (ρ 0) (min (ρ 1) (ρ 2))
  have hτ : 0 < τ := lt_min (hρ 0) (lt_min (hρ 1) (hρ 2))
  have hle (i : Fin 3) : τ ≤ ρ i := by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  apply nonzero_effect_triple_perturbation E u v τ hτ hu hv huv
  intro i
  let P := Matrix.vecMulVec (u i) (u i) + Matrix.vecMulVec (v i) (v i)
  have hp : P.PosSemidef := by
    apply Matrix.PosSemidef.add
    · simpa using Matrix.posSemidef_vecMulVec_self_star (u i)
    · simpa using Matrix.posSemidef_vecMulVec_self_star (v i)
  convert (hd i).add (hp.smul (sub_nonneg.mpr (hle i))) using 1
  change E i - τ • P = E i - ρ i • P + (ρ i - τ) • P
  rw [sub_smul]
  abel

/-- The trace-one real PSD triples summing to the identity. -/
def traceOneEffects : Set (Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :=
  {E | (∀ i, (E i).PosSemidef ∧ (E i).trace = 1) ∧ (∑ i, E i) = 1}

/-- Any extreme trace-one triple must have a rank-one member. -/
theorem extreme_effect_triple_has_projector
    (E : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hE : E ∈ traceOneEffects.extremePoints ℝ) :
    ∃ (i : Fin 3) (u : Fin 3 → ℝ), u ⬝ᵥ u = 1 ∧ E i = Matrix.vecMulVec u u := by
  obtain ⟨⟨hpsd, hsum⟩, hext⟩ := (mem_extremePoints_iff_left.mp hE)
  have not_all_rank : ¬∀ i, 2 ≤ (E i).rank := by
    intro h
    obtain ⟨D, hDsum, hDtrace, ⟨i, hi⟩, hD⟩ :=
      nonzero_rank_two_triple_perturbation E (fun j => (hpsd j).1) h
    have hp : E + D ∈ traceOneEffects := by
      refine ⟨fun j => ⟨(hD j).1, ?_⟩, ?_⟩
      · simp [Pi.add_apply, Matrix.trace_add, (hpsd j).2, hDtrace j]
      · simp [Pi.add_apply, Finset.sum_add_distrib, hsum, hDsum]
    have hm : E - D ∈ traceOneEffects := by
      refine ⟨fun j => ⟨(hD j).2, ?_⟩, ?_⟩
      · simp [Pi.sub_apply, Matrix.trace_sub, (hpsd j).2, hDtrace j]
      · simp [Pi.sub_apply, Finset.sum_sub_distrib, hsum, hDsum]
    have hs : E ∈ openSegment ℝ (E + D) (E - D) := by
      refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
      module
    have hED : E + D = E := hext (E + D) hp (E - D) hm hs
    have hzero : E i + D i = E i + 0 := (congrFun hED i).trans (add_zero _).symm
    exact hi (add_left_cancel hzero)
  push Not at not_all_rank
  obtain ⟨i, hi⟩ := not_all_rank
  have hne : (E i).rank ≠ 0 := by
    intro h
    let S := (hpsd i).1.isHermitian
    have hcard : Fintype.card {j // S.eigenvalues j ≠ 0} = 0 :=
      S.rank_eq_card_non_zero_eigs.symm.trans h
    let hEmpty := Fintype.card_eq_zero_iff.mp hcard
    have hzero : S.eigenvalues = 0 := by
      funext j
      by_contra h'
      exact hEmpty.false ⟨j, h'⟩
    have hn : E i = 0 := S.eigenvalues_eq_zero_iff.mp hzero
    have ht := (hpsd i).2
    rw [hn, Matrix.trace_zero] at ht
    norm_num at ht
  obtain ⟨u, hu, huE⟩ := rank_one_effect_is_projection (E i) (hpsd i).1 (by omega) (hpsd i).2
  exact ⟨i, u, hu, huE⟩

/-- Other effects in an identity sum annihilate the unit vector of a
rank-one projector member. -/
theorem other_effects_annihilate_projector {n m : Type}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (E : m → Matrix n n ℝ) (hE : ∀ j, (E j).PosSemidef) (hs : (∑ j, E j) = 1)
    (k : m) (u : n → ℝ) (hu : u ⬝ᵥ u = 1) (hk : E k = Matrix.vecMulVec u u)
    (j : m) (hj : j ≠ k) :
    E j *ᵥ u = 0 := by
  let f (j : m) := u ⬝ᵥ (E j *ᵥ u)
  have hnon (j : m) : 0 ≤ f j := by simpa [f] using (hE j).dotProduct_mulVec_nonneg u
  have hfk : f k = 1 := by
    simp [f, hk, Matrix.vecMulVec_mulVec, hu]
  have hsum : (∑ j, f j) = 1 := by
    simpa [f, Matrix.sum_mulVec, dotProduct_sum, hu] using
      congrArg (fun A : Matrix n n ℝ => u ⬝ᵥ (A *ᵥ u)) hs
  have he := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)).trans hsum
  rw [hfk] at he
  have hzero : (∑ i ∈ Finset.univ.erase k, f i) = 0 := by linarith only [he]
  have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnon i)).mp hzero j
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
  apply ((hE j).dotProduct_mulVec_zero_iff u).mp
  simpa [f] using hj0


end DeterminantalOrthogonal

/- Real trace-one effect triples on a three-dimensional space. -/

open Matrix Set
open scoped BigOperators Matrix

namespace DeterminantalOrthogonal

private abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ
private abbrev V3 := Fin 3 → ℝ

/-- Orthonormal vectors in three dimensions resolve the identity. -/
theorem three_projectors_sum_one (u v w : V3)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (huv : u ⬝ᵥ v = 0) (huw : u ⬝ᵥ w = 0) (hvw : v ⬝ᵥ w = 0) :
    vecMulVec u u + vecMulVec v v + vecMulVec w w = 1 := by
  let B : M3 := Matrix.of ![u,v,w]
  have hB : B * B.transpose = 1 := by
    ext i j
    have hprod : (B * B.transpose) i j = (fun k => B i k) ⬝ᵥ (fun k => B j k) := rfl
    rw [hprod]
    fin_cases i <;> fin_cases j <;>
      simp [B, hu, hv, hw, huv, huw, hvw, dotProduct_comm v u, dotProduct_comm w u,
        dotProduct_comm w v]
  have hBt : B.transpose * B = 1 := mul_eq_one_comm.mp hB
  have hdecomp : B.transpose * B = vecMulVec u u + vecMulVec v v + vecMulVec w w := by
    ext i j
    simp [Matrix.mul_apply, B, Fin.sum_univ_three, Matrix.vecMulVec_apply]
  exact hdecomp.symm.trans hBt

private theorem pos_plane_orthogonal (E : M3) (w u v : V3) (ρ : ℝ)
    (hρ : 0 < ρ) (hw : E *ᵥ w = 0)
    (h : (E - ρ • (vecMulVec u u + vecMulVec v v)).PosSemidef) :
    w ⬝ᵥ u = 0 ∧ w ⬝ᵥ v = 0 := by
  have he := h.dotProduct_mulVec_nonneg w
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, hw,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_sub, dotProduct_add,
    dotProduct_smul, dotProduct_zero, smul_eq_mul, dotProduct_comm u w,
    dotProduct_comm v w] at he
  have hsum : (w ⬝ᵥ u) * (w ⬝ᵥ u) + (w ⬝ᵥ v) * (w ⬝ᵥ v) ≤ 0 :=
    nonpos_of_mul_nonpos_right (sub_nonneg.mp he) hρ
  constructor <;> nlinarith [sq_nonneg (w ⬝ᵥ u), sq_nonneg (w ⬝ᵥ v)]

private theorem orthogonal_of_projector_annihilates (u v : V3)
    (hu : u ⬝ᵥ u = 1) (h : vecMulVec u u *ᵥ v = 0) :
    u ⬝ᵥ v = 0 := by
  have h' := congrArg (fun x => u ⬝ᵥ x) h
  simpa [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, hu] using h'

private theorem rank_pos_of_trace_one (E : M3) (hE : E.PosSemidef) (ht : E.trace = 1) :
    0 < E.rank := by
  by_contra! h
  let S := hE.isHermitian
  have hcard : Fintype.card {i // S.eigenvalues i ≠ 0} = 0 :=
    S.rank_eq_card_non_zero_eigs.symm.trans (Nat.eq_zero_of_le_zero h)
  have hEig : S.eigenvalues = 0 := by
    funext j
    by_contra h'
    exact (Fintype.card_eq_zero_iff.mp hcard).false ⟨j,h'⟩
  have hz : E = 0 := S.eigenvalues_eq_zero_iff.mp hEig
  rw [hz, Matrix.trace_zero] at ht
  norm_num at ht

private theorem remaining_index {R : Type*} [AddCommMonoid R]
    (i j : Fin 3) (h : j ≠ i) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ f : Fin 3 → R, (∑ l, f l) = f i + f j + f k := by
  let s : Finset (Fin 3) := {i, j}
  have hs : s.card = 2 := by simp [s, h.symm]
  have hc : (Finset.univ \ s).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hs]
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
  have hks : k ∉ s := by
    exact (Finset.mem_sdiff.mp (hk.symm ▸ Finset.mem_singleton_self k)).2
  simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hks
  refine ⟨k, hks.1, hks.2, fun f => ?_⟩
  calc
    (∑ l, f l) = ∑ l ∈ Finset.univ \ s, f l + ∑ l ∈ s, f l :=
      (Finset.sum_sdiff (Finset.subset_univ _) (f := f)).symm
    _ = f i + f j + f k := by rw [hk, Finset.sum_singleton, add_comm (f k), Finset.sum_pair h.symm]

/-- A projector triple from an extreme point of the trace-one PSD effect set. -/
theorem extreme_effect_triple_all_projectors (E : Fin 3 → M3)
    (hE : E ∈ traceOneEffects.extremePoints ℝ) :
    ∀ j : Fin 3, ∃ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ E j = vecMulVec u u := by
  obtain ⟨i, w, hw, hi⟩ := extreme_effect_triple_has_projector E hE
  obtain ⟨⟨hpsd, hsum⟩, hext⟩ := mem_extremePoints_iff_left.mp hE
  intro j
  by_cases hji : j = i
  · subst j
    exact ⟨w, hw, hi⟩
  let hjpos := rank_pos_of_trace_one (E j) (hpsd j).1 (hpsd j).2
  by_cases hj1 : (E j).rank = 1
  · exact rank_one_effect_is_projection (E j) (hpsd j).1 hj1 (hpsd j).2
  have hj2 : 2 ≤ (E j).rank := by omega
  obtain ⟨k, hki, hkj, hs⟩ := remaining_index (R := M3) i j hji
  have hdecomp : E i + E j + E k = 1 := (hs E).symm.trans hsum
  have hnullj := other_effects_annihilate_projector E (fun q => (hpsd q).1) hsum i w hw hi j hji
  have hnullk := other_effects_annihilate_projector E (fun q => (hpsd q).1) hsum i w hw hi k hki
  have hkpos := rank_pos_of_trace_one (E k) (hpsd k).1 (hpsd k).2
  have hk2 : 2 ≤ (E k).rank := by
    by_contra! hh
    have hk1 : (E k).rank = 1 := by omega
    obtain ⟨z,hz,hk⟩ := rank_one_effect_is_projection (E k) (hpsd k).1 hk1 (hpsd k).2
    have hzw : z ⬝ᵥ w = 0 := orthogonal_of_projector_annihilates z w hz (hk ▸ hnullk)
    let x := z ⨯₃ w
    have hx : x ⬝ᵥ x = 1 := by
      dsimp [x]
      simp [cross_dot_cross, hz, hw, hzw, dotProduct_comm w z]
    have hzX : z ⬝ᵥ x = 0 := dot_self_cross z w
    have hwX : w ⬝ᵥ x = 0 := dot_cross_self z w
    have hp := three_projectors_sum_one z w x hz hw hx hzw hzX hwX
    have hxj : E j = vecMulVec x x := by
      rw [hi,hk] at hdecomp
      exact add_left_cancel (show vecMulVec w w + vecMulVec z z + E j =
        vecMulVec w w + vecMulVec z z + vecMulVec x x from
          (by rw [add_right_comm, hdecomp, add_comm (vecMulVec w w), hp]))
    have hr := Matrix.rank_vecMulVec_le x x
    rw [hxj] at hj2
    omega
  obtain ⟨u,v,ρ,hρ,hu,hv,huv,hj⟩ := two_positive_spectral_directions (E j) (hpsd j).1 hj2
  obtain ⟨u',v',ρ',hρ',hu',hv',huv',hk⟩ := two_positive_spectral_directions (E k) (hpsd k).1 hk2
  obtain ⟨hwu,hwv⟩ := pos_plane_orthogonal (E j) w u v ρ hρ hnullj hj
  obtain ⟨hwu',hwv'⟩ := pos_plane_orthogonal (E k) w u' v' ρ' hρ' hnullk hk
  have hp := three_projectors_sum_one u v w hu hv hw huv
    ((dotProduct_comm u w).trans hwu) ((dotProduct_comm v w).trans hwv)
  have hp' := three_projectors_sum_one u' v' w hu' hv' hw huv'
    ((dotProduct_comm u' w).trans hwu') ((dotProduct_comm v' w).trans hwv')
  have hplane : vecMulVec u' u' + vecMulVec v' v' = vecMulVec u u + vecMulVec v v :=
    add_right_cancel (hp'.trans hp.symm)
  rw [hplane] at hk
  let t := min ρ ρ'
  have ht : 0 < t := lt_min hρ hρ'
  let P := t • (vecMulVec u u - vecMulVec v v)
  have hjpm : (E j + P).PosSemidef ∧ (E j - P).PosSemidef := by
    simpa [P] using positive_plane_perturbation (E j) u v ρ t 0
      (by simp [abs_of_pos ht, t]) hj
  have hkpm : (E k + P).PosSemidef ∧ (E k - P).PosSemidef := by
    simpa [P] using positive_plane_perturbation (E k) u v ρ' t 0
      (by simp [abs_of_pos ht, t]) hk
  have hPtrace : P.trace = 0 := by
    simp [P, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_vecMulVec, hu, hv]
  have hPne : P ≠ 0 := by
    intro h
    have hh := congrArg (fun M : M3 => u ⬝ᵥ (M *ᵥ u)) h
    simp [P, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
      dotProduct_smul, hu, dotProduct_comm v u, huv, ht.ne'] at hh
  let D (l : Fin 3) := if l = j then P else if l = k then -P else 0
  have hDi : D i = 0 := by simp [D, Ne.symm hji, hki.symm]
  have hDj : D j = P := by simp [D]
  have hDk : D k = -P := by simp [D, hkj]
  have hDsum : (∑ l, D l) = 0 := by simp [hs D, hDi, hDj, hDk]
  have hDtrace (l : Fin 3) : (D l).trace = 0 := by
    by_cases hl : l = j
    · subst l
      simpa [hDj] using hPtrace
    by_cases hh : l = k
    · subst l
      simp [hDk, hPtrace]
    simp [D, hl, hh]
  have hpm (l : Fin 3) : (E l + D l).PosSemidef ∧ (E l - D l).PosSemidef := by
    by_cases hl : l = j
    · subst l
      simpa [hDj] using hjpm
    by_cases hh : l = k
    · subst l
      simpa [hDk, and_comm, sub_eq_add_neg, add_comm] using hkpm
    simpa [D, hl, hh] using (hpsd l).1
  have hpE : E + D ∈ traceOneEffects := by
    refine ⟨fun l => ⟨(hpm l).1, ?_⟩, ?_⟩
    · simp [Matrix.trace_add, (hpsd l).2, hDtrace l]
    · simp [Finset.sum_add_distrib, hsum, hDsum]
  have hmE : E - D ∈ traceOneEffects := by
    refine ⟨fun l => ⟨(hpm l).2, ?_⟩, ?_⟩
    · simp [Matrix.trace_sub, (hpsd l).2, hDtrace l]
    · simp [Finset.sum_sub_distrib, hsum, hDsum]
  have hseg : E ∈ openSegment ℝ (E + D) (E - D) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have hED := hext (E + D) hpE (E - D) hmE hseg
  have h' : E j + P = E j + 0 := by simpa [hDj] using congrFun hED j
  exact (hPne (add_left_cancel h')).elim


end DeterminantalOrthogonal

/- Closed convex hull of real orthonormal-frame effects. -/

open Matrix Set
open scoped BigOperators Matrix

namespace DeterminantalOrthogonal


/-- Effect triples obtained from the rows of a real orthogonal matrix. -/
def realFrameEffects : Set (Fin 3 → M3) :=
  {E | ∃ x : Fin 3 → V3,
    (∀ i j, x i ⬝ᵥ x j = if i = j then 1 else 0) ∧
    ∀ i, E i = vecMulVec (x i) (x i)}

theorem extreme_effects_subset_real_frames :
    traceOneEffects.extremePoints ℝ ⊆ realFrameEffects := by
  intro E hE
  choose x hx hproject using extreme_effect_triple_all_projectors E hE
  refine ⟨x, fun i j => ?_, hproject⟩
  by_cases h : i = j
  · subst j
    simpa using hx i
  have he : E ∈ traceOneEffects := extremePoints_subset hE
  have hkill := other_effects_annihilate_projector E (fun k => (he.1 k).1) he.2
    j (x j) (hx j) (hproject j) i h
  rw [hproject i] at hkill
  have hdot := congrArg (fun v => x i ⬝ᵥ v) hkill
  simpa [h, Matrix.vecMulVec_mulVec, dotProduct_smul, hx i] using hdot

theorem real_frames_subset_effects : realFrameEffects ⊆ traceOneEffects := by
  rintro E ⟨x, hx, hE⟩
  have hd (i : Fin 3) : x i ⬝ᵥ x i = 1 := by simpa using hx i i
  refine ⟨fun i => ?_, ?_⟩
  · rw [hE i]
    exact ⟨by simpa using Matrix.posSemidef_vecMulVec_self_star (x i),
      (Matrix.trace_vecMulVec _ _).trans (hd i)⟩
  · simp only [hE, Fin.sum_univ_three]
    simpa [← add_assoc] using three_projectors_sum_one (x 0) (x 1) (x 2)
      (hd 0) (hd 1) (hd 2)
      (by simpa using hx 0 1) (by simpa using hx 0 2) (by simpa using hx 1 2)

theorem convex_traceOneEffects : Convex ℝ traceOneEffects := by
  rintro X ⟨hX, hXs⟩ Y ⟨hY, hYs⟩ a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · change (a • X i + b • Y i).PosSemidef ∧ (a • X i + b • Y i).trace = 1
    refine ⟨((hX i).1.smul ha).add ((hY i).1.smul hb), ?_⟩
    simp [Matrix.trace_add, Matrix.trace_smul, (hX i).2, (hY i).2, hab]
  · change (∑ i, (a • X i + b • Y i)) = 1
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hXs, hYs,
      ← add_smul, hab, one_smul]

theorem isClosed_traceOneEffects : IsClosed traceOneEffects := by
  let herm (i j k : Fin 3) : Set (Fin 3 → M3) := {E | E i j k = E i k j}
  let pos (i : Fin 3) (v : V3) : Set (Fin 3 → M3) := {E | 0 ≤ v ⬝ᵥ (E i *ᵥ v)}
  let tr (i : Fin 3) : Set (Fin 3 → M3) := {E | (E i).trace = 1}
  let res : Set (Fin 3 → M3) := {E | ∑ i, E i = 1}
  have hherm (i j k) : IsClosed (herm i j k) := isClosed_eq (by fun_prop) (by fun_prop)
  have hpos (i) (v) : IsClosed (pos i v) := by
    apply isClosed_le continuous_const
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have htr i : IsClosed (tr i) := by
    apply isClosed_eq _ continuous_const
    simp only [Matrix.trace, Matrix.diag]
    fun_prop
  have hres : IsClosed res := isClosed_eq (by fun_prop) continuous_const
  have heq : traceOneEffects = ((⋂ i, ⋂ j, ⋂ k, herm i j k) ∩ (⋂ i, ⋂ v, pos i v)) ∩
      ((⋂ i, tr i) ∩ res) := by
    ext E
    simp only [traceOneEffects, mem_ofPred_eq, mem_inter_iff, mem_iInter, herm, pos, tr, res]
    constructor
    · rintro ⟨hE, hsum⟩
      refine ⟨⟨fun i j k => ?_, fun i v => ?_⟩, ⟨fun i => (hE i).2, hsum⟩⟩
      · have hh := congrFun (congrFun (hE i).1.isHermitian j) k
        simpa using hh.symm
      · simpa using (hE i).1.dotProduct_mulVec_nonneg v
    · rintro ⟨⟨hsym, hpos⟩, ⟨htr, hsum⟩⟩
      refine ⟨fun i => ⟨.of_dotProduct_mulVec_nonneg ?_ (by simpa using hpos i), htr i⟩, hsum⟩
      ext j k
      simpa using hsym i k j
  rw [heq]
  exact ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter (hherm i j)).inter
    (isClosed_iInter fun i => isClosed_iInter (hpos i))).inter ((isClosed_iInter htr).inter hres)

private theorem traceOne_entry_mem_Icc (A : M3) (hA : A.PosSemidef) (htr : A.trace = 1)
    (j k : Fin 3) : A j k ∈ Icc (-1) 1 := by
  have hdiag (i : Fin 3) : A i i ≤ 1 := by
    rw [← htr, Matrix.trace]
    exact Finset.single_le_sum (f := fun l => A l l) (fun _ _ => hA.diag_nonneg)
      (Finset.mem_univ i)
  by_cases h : j = k
  · subst k
    exact ⟨by linarith [hA.diag_nonneg (i := j)], hdiag j⟩
  have hsym : A k j = A j k := by
    simpa using congrFun (congrFun hA.isHermitian j) k
  have hquad (t : ℝ) : 0 ≤ A j j + t * A j k + t * A k j + t * t * A k k := by
    let v : V3 := Pi.single j 1 + Pi.single k t
    have hv := hA.dotProduct_mulVec_nonneg v
    simp only [star_trivial, v, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
      Matrix.mulVec_single, single_dotProduct, op_smul_eq_smul, Pi.smul_apply,
      smul_eq_mul, Matrix.col_apply, one_mul] at hv
    nlinarith only [hv]
  have hp := hquad 1
  have hm := hquad (-1)
  norm_num [hsym] at hp hm
  exact ⟨by linarith [hdiag j, hdiag k], by linarith [hdiag j, hdiag k]⟩

theorem isCompact_traceOneEffects : IsCompact traceOneEffects := by
  let C : Set (Fin 3 → M3) := Set.pi univ (fun _ => Set.pi univ (fun _ =>
    Set.pi univ (fun _ => Icc (-1 : ℝ) 1)))
  have hC : IsCompact C :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hC.of_isClosed_subset isClosed_traceOneEffects ?_
  rintro E ⟨hE, _⟩ i _ j _ k _
  exact traceOne_entry_mem_Icc (E i) (hE i).1 (hE i).2 j k

/-- Every real PSD trace-one triple lies in the closed convex hull of real frames. -/
theorem closure_convexHull_realFrameEffects :
    closure (convexHull ℝ realFrameEffects) = traceOneEffects := by
  let _ : LocallyConvexSpace ℝ (Fin 3 → M3) :=
    inferInstanceAs (LocallyConvexSpace ℝ (Fin 3 → Fin 3 → Fin 3 → ℝ))
  apply Subset.antisymm
  · exact closure_minimal (convexHull_min real_frames_subset_effects convex_traceOneEffects)
      isClosed_traceOneEffects
  · rw [← closure_convexHull_extremePoints isCompact_traceOneEffects convex_traceOneEffects]
    exact closure_mono (convexHull_mono extreme_effects_subset_real_frames)


end DeterminantalOrthogonal

/- Finite mixtures of orthonormal-frame effects. -/

open Matrix Set
open scoped BigOperators Matrix

namespace DeterminantalOrthogonal


private theorem sum_embedding_with_zeros {ι κ M : Type} [Fintype ι] [Fintype κ] [AddCommMonoid M]
    (e : ι ↪ κ) (f : κ → M) (hf : ∀ i, (¬∃ j, e j = i) → f i = 0) :
    (∑ i, f i) = ∑ j, f (e j) := by
  classical
  rw [← Finset.sum_map Finset.univ e]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hf i ?_
  rintro ⟨j, rfl⟩
  exact hi (Finset.mem_map_of_mem e (Finset.mem_univ _))

/-- Carathéodory's bound makes the convex hull of a compact set compact in finite dimensions. -/
theorem isCompact_convexHull_of_finiteDimensional {E : Type} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  by_cases hs' : s.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hs'
    let N := Fin (Module.finrank ℝ E + 1)
    let D : Set ((N → ℝ) × (N → E)) := stdSimplex ℝ N ×ˢ {z | ∀ i, z i ∈ s}
    let C (p : (N → ℝ) × (N → E)) := ∑ i, p.1 i • p.2 i
    have hD : IsCompact D := (isCompact_stdSimplex ℝ N).prod (isCompact_pi_infinite fun _ => hs)
    have hC : Continuous C := by
      dsimp [C]
      fun_prop
    have heq : convexHull ℝ s = C '' D := by
      apply Subset.antisymm
      · intro x hx
        obtain ⟨ι, hι, z, w, hz, ha, hw, hws, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
        have hcard : Fintype.card ι ≤ Fintype.card N := by
          simp only [N, Fintype.card_fin]
          exact ha.card_le_finrank_succ.trans <| Nat.add_le_add_right (Submodule.finrank_le _) 1
        obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
        let w' := Function.extend e w (fun _ => (0 : ℝ))
        let z' := Function.extend e z (fun _ => x₀)
        have hw' i : w' (e i) = w i := e.injective.extend_apply ..
        have hz' i : z' (e i) = z i := e.injective.extend_apply ..
        have hw'0 i (hi : ¬∃ j, e j = i) : w' i = 0 := Function.extend_apply' w _ i hi
        have hz'0 i (hi : ¬∃ j, e j = i) : z' i = x₀ := Function.extend_apply' z _ i hi
        refine ⟨(w', z'), ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩, ?_⟩
        · change 0 ≤ w' i
          by_cases hi : ∃ j, e j = i
          · obtain ⟨j, rfl⟩ := hi
            rw [hw']
            exact (hw j).le
          · simp [hw'0 i hi]
        · change (∑ i, w' i) = 1
          rw [sum_embedding_with_zeros e w' hw'0]
          simpa only [hw'] using hws
        · change z' i ∈ s
          by_cases hi : ∃ j, e j = i
          · obtain ⟨j, rfl⟩ := hi
            rw [hz']
            exact hz (mem_range_self j)
          · simpa [hz'0 i hi] using hx₀
        · change (∑ i, w' i • z' i) = x
          rw [sum_embedding_with_zeros e (fun i => w' i • z' i) (fun i hi => by simp [hw'0 i hi])]
          simpa only [hw', hz'] using hsum
      · rintro x ⟨⟨w, z⟩, ⟨⟨hw, hws⟩, hz⟩, rfl⟩
        exact mem_convexHull_of_exists_fintype w z hw hws hz rfl
    exact heq ▸ hD.image hC
  · rw [Set.not_nonempty_iff_eq_empty.mp hs', convexHull_empty]
    exact isCompact_empty

theorem isCompact_realFrameEffects : IsCompact realFrameEffects := by
  let S : Set (Fin 3 → V3) := {x | ∀ i j, x i ⬝ᵥ x j = if i = j then 1 else 0}
  let C : Set (Fin 3 → V3) := {x | ∀ i j, x i j ∈ Icc (-1 : ℝ) 1}
  let Φ (x : Fin 3 → V3) : Fin 3 → M3 := fun i => vecMulVec (x i) (x i)
  have hΦ : Continuous Φ := by
    apply continuous_pi
    intro i
    change Continuous (fun x : Fin 3 → V3 => (fun j k => x i j * x i k))
    fun_prop
  have hCT : IsCompact C := by
    exact isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  have hST : IsClosed S := by
    change IsClosed {x : Fin 3 → V3 | ∀ i j, x i ⬝ᵥ x j = if i = j then 1 else 0}
    simp only [ofPred_forall]
    refine isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_eq ?_ continuous_const))
    simp only [dotProduct]
    fun_prop
  have hsub : S ⊆ C := by
    intro x hx i j
    have hi : ∑ k, x i k * x i k = 1 := by simpa [dotProduct] using hx i i
    have hj : x i j * x i j ≤ 1 := by
      rw [← hi]
      exact Finset.single_le_sum (fun (k : Fin 3) _ => mul_self_nonneg (x i k)) (Finset.mem_univ _)
    constructor <;> nlinarith [sq_nonneg (x i j - 1), sq_nonneg (x i j + 1)]
  have hSC := hCT.of_isClosed_subset hST hsub
  have heq : realFrameEffects = Φ '' S := by
    ext E
    constructor
    · rintro ⟨x, hx, hE⟩
      exact ⟨x, hx, funext fun i => (hE i).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, fun _ => rfl⟩
  rw [heq]
  exact hSC.image hΦ

/-- The trace-one real PSD triples are precisely finite convex mixtures of orthonormal frames. -/
theorem convexHull_realFrameEffects : convexHull ℝ realFrameEffects = traceOneEffects := by
  let _ : FiniteDimensional ℝ (Fin 3 → M3) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin 3 → Fin 3 → Fin 3 → ℝ))
  have hcompact := isCompact_convexHull_of_finiteDimensional isCompact_realFrameEffects
  rw [← closure_convexHull_realFrameEffects, hcompact.isClosed.closure_eq]

/-- Barycentric form of the effect decomposition, with each summand given as a real frame. -/
theorem exists_frame_mixture (E : Fin 3 → M3) (hE : E ∈ traceOneEffects) :
    ∃ (κ : Type) (_ : Fintype κ) (w : κ → ℝ) (x : κ → Fin 3 → V3),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧
      (∀ k i j, x k i ⬝ᵥ x k j = if i = j then 1 else 0) ∧
      ∀ i, E i = ∑ k, w k • vecMulVec (x k i) (x k i) := by
  rw [← convexHull_realFrameEffects] at hE
  obtain ⟨κ, hk, w, z, hw, hws, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hE
  choose x hx hx' using hz
  refine ⟨κ, hk, w, x, hw, hws, hx, fun i => ?_⟩
  simpa only [Finset.sum_apply, Pi.smul_apply, hx'] using (congrFun hsum i).symm


end DeterminantalOrthogonal

/- Alignment of a real marked row and reconstruction of real unitary mixtures. -/

open Matrix Set
open scoped BigOperators Matrix ComplexConjugate

namespace DeterminantalOrthogonal

/-- An orthonormal real row table, viewed over the complex numbers, is unitary. -/
noncomputable def complexUnitaryOfRealFrame {n : Type} [Fintype n] [DecidableEq n]
    (B : n → n → ℝ) (hB : ∀ i j, B i ⬝ᵥ B j = if i = j then 1 else 0) :
    unitary (Matrix n n ℂ) := by
  let C : Matrix n n ℂ := Matrix.of fun i j => (B i j : ℂ)
  refine ⟨C, ?_⟩
  have hC : C * star C = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      C, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum]
    change ((B i ⬝ᵥ B j : ℝ) : ℂ) = (1 : Matrix n n ℂ) i j
    rw [hB]
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  exact Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp hC, hC⟩

@[simp] theorem complexUnitaryOfRealFrame_apply {n : Type} [Fintype n] [DecidableEq n]
    (B : n → n → ℝ) (hB : ∀ i j, B i ⬝ᵥ B j = if i = j then 1 else 0) (i j : n) :
    (complexUnitaryOfRealFrame B hB).val i j = (B i j : ℂ) := rfl

/-- Extend a real unit row to a real orthonormal frame. -/
theorem exists_real_frame_with_first_row {n : ℕ} (r : Fin (n+1) → ℝ)
    (hr : r ⬝ᵥ r = 1) :
    ∃ B : Fin (n+1) → Fin (n+1) → ℝ, (∀ i j, B i ⬝ᵥ B j = if i = j then 1 else 0) ∧
      B 0 = r := by
  classical
  let v : Fin (n+1) → EuclideanSpace ℝ (Fin (n+1)) := fun _ => WithLp.toLp 2 r
  let s : Set (Fin (n+1)) := {0}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val = 0 := i.property
    have hj : j.val = 0 := j.property
    have h : i = j := Subtype.ext (hi.trans hj.symm)
    subst j
    change inner ℝ (WithLp.toLp 2 r) (WithLp.toLp 2 r) = if i = i then 1 else 0
    rw [if_pos rfl, EuclideanSpace.inner_eq_star_dotProduct]
    simpa only [star_trivial] using hr
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  refine ⟨fun i => (b i).ofLp, ?_, ?_⟩
  · intro i j
    have h := (orthonormal_iff_ite.mp b.orthonormal) j i
    simpa [EuclideanSpace.inner_eq_star_dotProduct, eq_comm] using h
  · exact congrArg WithLp.ofLp (hb 0 rfl)

private theorem unitary_entry_inner {n : Type} [Fintype n] [DecidableEq n]
    (G : unitary (Matrix n n ℂ)) (i j : n) :
    (∑ l, G.val i l * conj (G.val j l)) = (1 : Matrix n n ℂ) i j := by
  have h := congrArg (fun M : Matrix n n ℂ => M i j) (Unitary.mul_star_self_of_mem G.property)
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Complex.star_def] using h

/-- Removing the first row and column from a unitary with first row `e₀`
leaves a unitary, and the removed column is `e₀`. -/
theorem unitary_tail_of_first_row_e0 {n : ℕ}
    (G : unitary (Matrix (Fin (n+1)) (Fin (n+1)) ℂ))
    (hG : ∀ j, G.val 0 j = (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) 0 j) :
    (∀ i : Fin n, G.val i.succ 0 = 0) ∧
    ∃ W : unitary (Matrix (Fin n) (Fin n) ℂ), ∀ i j, W.val i j = G.val i.succ j.succ := by
  have hzero (i : Fin n) : G.val i.succ 0 = 0 := by
    simpa [hG, Fin.sum_univ_succ, Matrix.one_apply, Fin.succ_ne_zero, Ne.symm] using
      unitary_entry_inner G i.succ 0
  refine ⟨hzero, ?_⟩
  let W : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => G.val i.succ j.succ
  have hW : W * star W = 1 := by
    ext i j
    have h := unitary_entry_inner G i.succ j.succ
    rw [Fin.sum_univ_succ] at h
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Complex.star_def, W,
      hzero, Matrix.one_apply] using h
  exact ⟨⟨W, Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp hW, hW⟩⟩, fun _ _ => rfl⟩

private def withUnitFirstRow (x : Fin 3 → Fin 3 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (x i))

private theorem withUnitFirstRow_orthonormal (x : Fin 3 → Fin 3 → ℝ)
    (hx : ∀ i j, x i ⬝ᵥ x j = if i = j then 1 else 0) :
    ∀ i j, withUnitFirstRow x i ⬝ᵥ withUnitFirstRow x j = if i = j then 1 else 0 := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [withUnitFirstRow, dotProduct, Fin.sum_univ_succ, Fin.succ_ne_zero, Ne.symm]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [withUnitFirstRow, dotProduct, Fin.sum_univ_succ]
    · simpa [withUnitFirstRow, dotProduct, Fin.sum_univ_succ] using hx i j

/-- For an order-four unitary with a real first row, one finite convex mixture
of real orthogonal matrices matches every squared minor. -/
theorem real_unitary_minor_mixture_of_real_row
    (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (r : Fin 4 → ℝ)
    (hUr : ∀ j, U.val 0 j = (r j : ℂ)) :
    ∃ (κ : Type) (_ : Fintype κ) (V : κ → unitary (Matrix (Fin 4) (Fin 4) ℂ)) (w : κ → ℝ),
      (∀ k i j, ((V k).val i j).im = 0) ∧ (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧
      ∀ (I J : Finset (Fin 4)) (e : I ≃ J),
        minorSquare U I J e = ∑ k, w k * minorSquare (V k) I J e := by
  classical
  have hr : r ⬝ᵥ r = 1 := by
    have h := unitary_entry_inner U 0 0
    simpa [hUr, Matrix.one_apply_eq, ← Complex.ofReal_mul, ← Complex.ofReal_sum, dotProduct] using h
  obtain ⟨B, hB, hBr⟩ := exists_real_frame_with_first_row r hr
  let Q := complexUnitaryOfRealFrame B hB
  let G := U * star Q
  have hG (j : Fin 4) : G.val 0 j = (1 : Matrix (Fin 4) (Fin 4) ℂ) 0 j := by
    have hi := unitary_entry_inner Q 0 j
    change (U.val * star Q.val) 0 j = _
    simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, hUr, Q, hBr] at hi ⊢
    exact hi
  obtain ⟨hGcol, W, hW⟩ := unitary_tail_of_first_row_e0 G hG
  let E (i : Fin 3) := realRowEffect (W.val i)
  have hE : E ∈ traceOneEffects :=
    ⟨fun i => ⟨realRowEffect_posSemidef _, realRowEffect_trace_unitary W i⟩,
      realRowEffect_sum_unitary W⟩
  obtain ⟨κ, hκ, w, x, hw, hws, hx, hmix⟩ := exists_frame_mixture E hE
  let F (k : κ) := complexUnitaryOfRealFrame (withUnitFirstRow (x k))
    (withUnitFirstRow_orthonormal (x k) (hx k))
  let V (k : κ) := F k * Q
  have hVreal (k : κ) (i j : Fin 4) : ((V k).val i j).im = 0 := by
    change (((F k).val * Q.val) i j).im = 0
    simp [Matrix.mul_apply, F, Q, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  let R (l : Fin 3) := B l.succ
  let q (i : Fin 4) : Fin 3 → ℂ := Fin.cases (fun _ => 0) (fun l j => W.val l j) i
  let p (k : κ) (i : Fin 4) : Fin 3 → ℂ := Fin.cases (fun _ => 0) (fun l j => (x k l j : ℂ)) i
  have hV₀ (k : κ) (j : Fin 4) : (V k).val 0 j = (r j : ℂ) := by
    change ((F k).val * Q.val) 0 j = _
    simp [Matrix.mul_apply, F, Q, withUnitFirstRow, Fin.sum_univ_succ, hBr]
  have hU' (i : Fin 4) (hi : i ≠ 0) (j : Fin 4) :
      U.val i j = ∑ l, q i l * (R l j : ℂ) := by
    refine Fin.cases (fun h => (h rfl).elim) (fun l _ => ?_) i hi
    have h := congrArg (fun M : unitary (Matrix (Fin 4) (Fin 4) ℂ) => M.val l.succ j)
      (show G * Q = U by simp [G, mul_assoc])
    change (G.val * Q.val) l.succ j = U.val l.succ j at h
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, hGcol, q, R, Q, ← hW] using h.symm
  have hV' (k : κ) (i : Fin 4) (hi : i ≠ 0) (j : Fin 4) :
      (V k).val i j = ∑ l, p k i l * (R l j : ℂ) := by
    refine Fin.cases (fun h => (h rfl).elim) (fun l _ => ?_) i hi
    change ((F k).val * Q.val) l.succ j = _
    simp [Matrix.mul_apply, Fin.sum_univ_succ, F, Q, withUnitFirstRow, p, R]
  have hEp (i : Fin 4) (hi : i ≠ 0) :
      realRowEffect (q i) = ∑ k, w k • realRowEffect (p k i) := by
    refine Fin.cases (fun h => (h rfl).elim) (fun l _ => ?_) i hi
    change E l = ∑ k, w k • realRowEffect (fun j => (x k l j : ℂ))
    rw [hmix l]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    ext a b
    simp [realRowEffect, Matrix.vecMulVec_apply]
  have hm := markedMinorSquare_eq_sum_of_realRowEffect_eq_sum 0 r R U V q p w hws
    hUr hV₀ hU' hV' hEp
  exact ⟨κ, hκ, V, w, hVreal, hw, hws,
    minorSquare_eq_sum_of_markedMinorSquare_eq_sum (by decide) 0 U V w hws hm⟩

/-- The same mixture works for every diagonal spectral pair. -/
theorem real_unitary_determinant_mixture_of_real_row
    (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (r : Fin 4 → ℝ)
    (hUr : ∀ j, U.val 0 j = (r j : ℂ)) :
    ∃ (κ : Type) (_ : Fintype κ) (V : κ → unitary (Matrix (Fin 4) (Fin 4) ℂ)) (w : κ → ℝ),
      (∀ k i j, ((V k).val i j).im = 0) ∧ (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧
      ∀ a b, diagonalSumDet U a b = ∑ k, (w k : ℂ) * diagonalSumDet (V k) a b := by
  obtain ⟨κ, hκ, V, w, hVreal, hw, hws, hm⟩ := real_unitary_minor_mixture_of_real_row U r hUr
  exact ⟨κ, hκ, V, w, hVreal, hw, hws, diagonalSumDet_eq_sum_of_minorSquare_eq_sum U V w hm⟩


end DeterminantalOrthogonal

/- Column phases can make any marked row real without changing a determinant
of diagonal sums. -/

namespace DeterminantalOrthogonal

open Matrix
open scoped ComplexConjugate

noncomputable section

private def rowPhase (z : ℂ) : ℂ := if z = 0 then 1 else (‖z‖ : ℂ) / z

private theorem mul_rowPhase (z : ℂ) : z * rowPhase z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [rowPhase, if_neg hz, mul_comm]
    exact div_mul_cancel₀ _ hz

private theorem norm_rowPhase (z : ℂ) : ‖rowPhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [rowPhase, hz]
  · rw [rowPhase, if_neg hz, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)

private theorem rowPhase_mul_conj (z : ℂ) : rowPhase z * conj (rowPhase z) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_rowPhase]
  simp

/-- Right multiplication by a diagonal unitary can make any chosen row real
and nonnegative while preserving squared minors and determinants of diagonal
sums. -/
theorem exists_rephased_real_row_preserving_minors {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) (r : n) :
    ∃ V : unitary (Matrix n n ℂ),
      (∀ j, V.val r j = (‖U.val r j‖ : ℂ)) ∧
      (∀ a b, diagonalSumDet V a b = diagonalSumDet U a b) ∧
      (∀ (I J : Finset n) (e : I ≃ J), minorSquare V I J e = minorSquare U I J e) := by
  let d (j : n) : ℂ := rowPhase (U.val r j)
  let D : Matrix n n ℂ := diagonal d
  have hD₂ : D * D.conjTranspose = 1 := by
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    have h (i : n) : d i * conj (d i) = 1 := rowPhase_mul_conj _
    simp [h]
  have hD₁ : D.conjTranspose * D = 1 := by
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    have h (i : n) : conj (d i) * d i = 1 := by rw [mul_comm]; exact rowPhase_mul_conj _
    simp [h]
  let Du : unitary (Matrix n n ℂ) := ⟨D, Unitary.mem_iff.mpr
    ⟨by simpa only [Matrix.star_eq_conjTranspose] using hD₁,
      by simpa only [Matrix.star_eq_conjTranspose] using hD₂⟩⟩
  refine ⟨U * Du, ?_, ?_, ?_⟩
  · intro j
    change (U.val * diagonal d) r j = _
    rw [Matrix.mul_diagonal]
    exact mul_rowPhase _
  · intro a b
    have hcomm : D * diagonal b = diagonal b * D := by
      simp only [D, Matrix.diagonal_mul_diagonal, mul_comm]
    have h : U.val * D * diagonal b * (U.val * D).conjTranspose =
        U.val * diagonal b * U.val.conjTranspose := by
      rw [Matrix.conjTranspose_mul]
      calc
        _ = U.val * (D * diagonal b) * D.conjTranspose * U.val.conjTranspose := by
          simp only [Matrix.mul_assoc]
        _ = U.val * diagonal b * (D * D.conjTranspose) * U.val.conjTranspose := by
          rw [hcomm]
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [hD₂, mul_one]
    change (diagonal a + U.val * D * diagonal b * (U.val * D).conjTranspose).det = _
    rw [h, diagonalSumDet]
  · intro I J e
    let M : Matrix I I ℂ := U.val.submatrix Subtype.val (fun i => (e i).val)
    let p (i : I) : ℂ := d (e i).val
    have hM : (U.val * D).submatrix Subtype.val (fun i => (e i).val) = M * diagonal p := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.mul_diagonal]
      rfl
    change ‖((U.val * D).submatrix Subtype.val (fun i => (e i).val)).det‖ ^ 2 = ‖M.det‖ ^ 2
    have hp (i : I) : ‖p i‖ = 1 := norm_rowPhase _
    rw [hM, Matrix.det_mul, norm_mul, Matrix.det_diagonal, Complex.norm_prod]
    simp [hp]

/-- Any chosen row can be made real and nonnegative while all determinants
of diagonal sums are preserved. -/
theorem exists_rephased_real_row {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) (r : n) :
    ∃ V : unitary (Matrix n n ℂ),
      (∀ j, V.val r j = (‖U.val r j‖ : ℂ)) ∧
      ∀ a b, diagonalSumDet V a b = diagonalSumDet U a b := by
  obtain ⟨V, hrow, hdet, _⟩ := exists_rephased_real_row_preserving_minors U r
  exact ⟨V, hrow, hdet⟩

/-- The absolute values of the entries of a unitary row form a real unit
vector. -/
theorem unitary_row_sum_norm_sq {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) (r : n) : ∑ j, ‖U.val r j‖ ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix n n ℂ => M r r) (Unitary.mul_star_self_of_mem U.prop)
  change (U.val * star U.val) r r = (1 : Matrix n n ℂ) r r at h
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Matrix.one_apply_eq] at h
  exact_mod_cast h

end

end DeterminantalOrthogonal

/- The real Leibniz response is the real part of the relative determinant.
This identifies the exact signed support test covered by the spectral base cases. -/

open scoped BigOperators ComplexConjugate
open Matrix

namespace DeterminantalFour

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem complex_signed_expansion (V W : Matrix n n ℂ) (hWV : W * V = 1)
    (a b : n → ℂ) :
    (diagonal a + V * diagonal b * W).det = ∑ σ : Equiv.Perm n,
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, V i (σ i)) * W.det) *
        ∏ i, (a i + b (σ i)) := by
  let M := diagonal a + V * diagonal b * W
  have entries (i j : n) : (M * V) i j = (a i + b j) * V i j := by
    have he : M * V = diagonal a * V + V * diagonal b := by
      dsimp only [M]
      rw [add_mul, Matrix.mul_assoc (V * diagonal b), hWV, mul_one]
    rw [he]
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hv := congrArg Matrix.det hWV
  simp only [det_mul, det_one] at hv
  calc
    M.det = (M * V).transpose.det * W.det := by
      rw [det_transpose, det_mul]
      linear_combination -M.det * hv
    _ = _ := by
      rw [det_apply', Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ _
      simp only [transpose_apply, entries, Finset.prod_mul_distrib]
      ring

/-- The real Leibniz weights reproduce the entire relative determinant. -/
theorem relative_det_eq_signed_matching_sum (U : unitary (Matrix n n ℂ)) (a b : n → ℂ) :
    let w (σ : Equiv.Perm n) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
    (diagonal a + U.val * diagonal b * star U.val).det =
      ∑ σ, w σ • (∏ i, (a i + b (σ i))) := by
  let V := U.val
  let W := star U.val
  let q (σ : Equiv.Perm n) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, V i (σ i)) * W.det
  let p (σ : Equiv.Perm n) : ℂ := ∏ i, (a i + b (σ i))
  let M := diagonal a + V * diagonal b * W
  change M.det = ∑ σ, (q σ).re • p σ
  have hWV : W * V = 1 := Unitary.coe_star_mul_self U
  have hd : M.det = ∑ σ, q σ * p σ := complex_signed_expansion V W hWV a b
  have ht := complex_signed_expansion W.transpose V.transpose
    (show V.transpose * W.transpose = 1 by rw [← transpose_mul, hWV, transpose_one]) a b
  have hM : diagonal a + W.transpose * diagonal b * V.transpose = M.transpose := by
    simp only [M, transpose_add, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  rw [hM, Matrix.det_transpose] at ht
  have hq (σ : Equiv.Perm n) :
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, W.transpose i (σ i)) * V.transpose.det =
        conj (q σ) := by
    simp only [q, V, W, Matrix.star_eq_conjTranspose, transpose_apply, conjTranspose_apply,
      det_transpose, det_conjTranspose, map_mul, map_prod, map_intCast, Complex.star_def,
      Complex.conj_conj]
  simp_rw [hq] at ht
  change M.det = ∑ σ, conj (q σ) * p σ at ht
  apply (mul_right_inj' (show (2 : ℂ) ≠ 0 by norm_num)).mp
  calc
    2 * M.det = (∑ σ, q σ * p σ) + (∑ σ, conj (q σ) * p σ) := by rw [← hd, ← ht]; ring
    _ = _ := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [← add_mul, Complex.add_conj]
      simp [Complex.real_smul, mul_assoc]

/-- The real support objective in the order-four reduction equals the real part
of the relative determinant, for every unitary. -/
theorem relative_det_re_eq_signed_response (U : unitary (Matrix n n ℂ)) (a b : n → ℂ) :
    let w (σ : Equiv.Perm n) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
    let p (σ : Equiv.Perm n) := (∏ i, (a i + b (σ i))).re
    (diagonal a + U.val * diagonal b * star U.val).det.re =
      ∑ σ, w σ * p σ := by
  rw [relative_det_eq_signed_matching_sum]
  simp only [Complex.re_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

end DeterminantalFour

/- Bridges from real frame mixtures to the first order-four reduction hypothesis. -/

open scoped BigOperators
open Matrix

namespace DeterminantalOrthogonal

open OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2 (H1)

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private theorem reindex_star (e : n ≃ m) (X : Matrix n n ℂ) :
    star (Matrix.reindexAlgEquiv ℂ ℂ e X) = Matrix.reindexAlgEquiv ℂ ℂ e (star X) := by
  change star (Matrix.reindex e e X) = Matrix.reindex e e (star X)
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex]

def reindexUnitary (e : n ≃ m) (U : unitary (Matrix n n ℂ)) : unitary (Matrix m m ℂ) :=
  ⟨Matrix.reindexAlgEquiv ℂ ℂ e U.val, by
    rw [Unitary.mem_iff, reindex_star, ← map_mul, ← map_mul,
      Unitary.star_mul_self_of_mem U.prop, Unitary.mul_star_self_of_mem U.prop, map_one]
    exact ⟨rfl, rfl⟩⟩

theorem relative_det_reindex (e : n ≃ m) (U : unitary (Matrix n n ℂ)) (a b : n → ℂ) :
    diagonalSumDet (reindexUnitary e U) (a ∘ e.symm) (b ∘ e.symm) =
      diagonalSumDet U a b := by
  let L := Matrix.reindexAlgEquiv ℂ ℂ e
  have hstar : star (L U.val) = L (star U.val) := by
    change star (Matrix.reindex e e U.val) = Matrix.reindex e e (star U.val)
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex]
  have hdiag (d : n → ℂ) : L (Matrix.diagonal d) = Matrix.diagonal (d ∘ e.symm) := by
    ext i j
    change Matrix.diagonal d (e.symm i) (e.symm j) = Matrix.diagonal (d ∘ e.symm) i j
    simp [Matrix.diagonal_apply, e.symm.injective.eq_iff]
  unfold diagonalSumDet
  change (Matrix.diagonal (a ∘ e.symm) +
    L U.val * Matrix.diagonal (b ∘ e.symm) * star (L U.val)).det = _
  rw [← hdiag a, ← hdiag b, hstar, ← map_mul, ← map_mul, ← map_add]
  exact Matrix.det_reindexAlgEquiv _ _ _ _

/-- Maximizing a real support test over a finite frame mixture gives one
real-entry witness. This eliminates the need to bound the number of frames. -/
theorem real_support_of_det_mixture {κ : Type} [Fintype κ]
    (U : unitary (Matrix n n ℂ)) (V : κ → unitary (Matrix n n ℂ)) (w : κ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hws : ∑ k, w k = 1) (a b : n → ℂ)
    (hm : diagonalSumDet U a b = ∑ k, (w k : ℂ) * diagonalSumDet (V k) a b) :
    ∃ k, (diagonalSumDet U a b).re ≤ (diagonalSumDet (V k) a b).re := by
  classical
  have hne : Nonempty κ := by
    by_contra hn
    let _ : IsEmpty κ := not_nonempty_iff.mp hn
    simp at hws
  let t (k : κ) := (diagonalSumDet (V k) a b).re
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset κ) t Finset.univ_nonempty
  refine ⟨k, ?_⟩
  rw [hm]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  change (∑ j, w j * t j) ≤ t k
  calc
    _ ≤ ∑ j, w j * t k := Finset.sum_le_sum (fun j hj =>
      mul_le_mul_of_nonneg_left (hk j hj) (hw j))
    _ = t k := by rw [← Finset.sum_mul, hws, one_mul]

theorem H1_of_fin4_determinant_mixture
    (mix : ∀ U : unitary (Matrix (Fin 4) (Fin 4) ℂ),
      ∃ (κ : Type) (_ : Fintype κ)
        (V : κ → unitary (Matrix (Fin 4) (Fin 4) ℂ)) (w : κ → ℝ),
        (∀ k i j, ((V k).val i j).im = 0) ∧ (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧
        ∀ a b, diagonalSumDet U a b = ∑ k, (w k : ℂ) * diagonalSumDet (V k) a b) :
    H1 := by
  classical
  intro n _ _ hn U a b
  let e : n ≃ Fin 4 := Fintype.equivFinOfCardEq hn
  let V₀ := reindexUnitary e U
  let a' := a ∘ e.symm
  let b' := b ∘ e.symm
  obtain ⟨κ, _, V, w, hreal, hw, hws, he⟩ := mix V₀
  obtain ⟨k, hk⟩ := real_support_of_det_mixture V₀ V w hw hws a' b' (he a' b')
  let G := reindexUnitary e.symm (V k)
  refine ⟨G, fun i j => hreal k (e i) (e j), ?_⟩
  have hU : diagonalSumDet V₀ a' b' = diagonalSumDet U a b :=
    relative_det_reindex e U a b
  have hG : diagonalSumDet G a b = diagonalSumDet (V k) a' b' := by
    simpa [a', b', G, Function.comp_assoc] using relative_det_reindex e.symm (V k) a' b'
  rw [hU, ← hG] at hk
  change (Matrix.diagonal a + U.val * Matrix.diagonal b * star U.val).det.re ≤
    (Matrix.diagonal a + G.val * Matrix.diagonal b * star G.val).det.re at hk
  simpa only [DeterminantalFour.relative_det_re_eq_signed_response] using hk

theorem orthogonal_support : H1 := by
  apply H1_of_fin4_determinant_mixture
  intro U
  obtain ⟨U', hu, he⟩ := exists_rephased_real_row U 0
  obtain ⟨κ, hκ, V, w, hV, hw, hws, hm⟩ :=
    real_unitary_determinant_mixture_of_real_row U' (fun j => ‖U.val 0 j‖) hu
  exact ⟨κ, hκ, V, w, hV, hw, hws, fun a b => (he a b).symm.trans (hm a b)⟩


end DeterminantalOrthogonal

theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2.H1 := by
  exact DeterminantalOrthogonal.orthogonal_support
