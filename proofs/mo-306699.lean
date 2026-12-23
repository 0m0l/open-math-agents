import OMAStatements.S_mo_306699

/-!
# Cayley transform and a square-zero perturbation

Source: https://mathoverflow.net/questions/306699 (Gabriel Mitchell)
Credit: @QYshen-0521
The same reduction over ℚ was proposed by @ihor-sokoliuk in
https://github.com/lefttosolve2/open-math-agents/pull/155918.
-/

namespace PMatrixReduction
open Matrix OMA.S_mo_306699
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [LinearOrder K] [IsOrderedRing K]

private abbrev Mat (ι K : Type) := Matrix ι ι K

-- Replace rows outside s by rows of the identity. The determinant is the
-- principal minor on s, by expansion along the replaced rows.
private def mask (A : Mat ι K) (s : Finset ι) := of (s.piecewise A.row (1 : Mat ι K).row)

omit [Fintype ι] [LinearOrder K] [IsOrderedRing K] in
private theorem mask_eq (A : Mat ι K) (s : Finset ι) (i j : ι) :
    mask A s i j = if i ∈ s then A i j else (1 : Mat ι K) i j := by
  by_cases h : i ∈ s <;> simp [mask, Finset.piecewise, h]

omit [IsOrderedRing K] in
private theorem masked (A : Mat ι K) :
    IsP A ↔ ∀ s, 0 < (mask A s).det := by
  simp only [IsP, principalMinor, mask, det_piecewise_one_eq_submatrix_det]

omit [LinearOrder K] [IsOrderedRing K] in
private theorem spectrum (H : Mat ι K) :
    (doubled H - 1) ^ 2 = 0 ∧
    (doubled H).charpoly = (Polynomial.X - 1) ^ (2 * Fintype.card ι) := by
  let U := fromRows H (-H)
  let V := fromCols (1 : Mat ι K) (1 : Mat ι K)
  have h : V * U = 0 := by simp [V, U, fromCols_mul_fromRows]
  change (1 + U * V - 1) ^ 2 = 0 ∧ (1 + U * V).charpoly = _
  constructor
  · rw [add_sub_cancel_left, pow_two, Matrix.mul_assoc, ← Matrix.mul_assoc V, h]
    simp
  · have hs : 1 + U * V = U * V - scalar (ι ⊕ ι) (-1 : K) := by
      rw [map_neg, map_one, sub_neg_eq_add, add_comm]
    rw [hs, charpoly_sub_scalar, charpoly_mul_comm_of_le U V (by simp), h]
    simp [charpoly_zero, ← pow_add, two_mul, sub_eq_add_neg]

-- By row multilinearity this determinant is a sum of principal minors.
private theorem sum_pos (A : Mat ι K) (hA : IsP A) (s t : Finset ι) :
    0 < (mask A s + mask A t).det := by
  let D := (detRowAlternating : (ι → K) [⋀^ι]→ₗ[K] K)
  change 0 < D ((mask A s).row + (mask A t).row)
  rw [D.map_add_univ]
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro u _
  have he : u.piecewise (mask A s).row (mask A t).row = (mask A (u ∩ s ∪ (t \ u))).row := by
    funext i j
    by_cases hi : i ∈ u <;> simp [hi, mask, Finset.piecewise]
  rw [he]
  exact (masked _).mp hA _

private def pick {κ : Type} (A : Matrix ι κ K) (s : Finset ι) : Matrix ι κ K :=
  of fun i j => if i ∈ s then A i j else 0

private def left (s : Finset (ι ⊕ ι)) := Finset.univ.filter (fun i => Sum.inl i ∈ s)
private def right (s : Finset (ι ⊕ ι)) := Finset.univ.filter (fun i => Sum.inr i ∈ s)
-- Sylvester's determinant identity returns us to the original size.
private def small (H : Mat ι K) (s : Finset (ι ⊕ ι)) :=
  1 + (pick H (left s) + pick (-H) (right s))

omit [Fintype ι] [LinearOrder K] [IsOrderedRing K] in
private theorem pick_mul {κ μ : Type} [Fintype κ]
    (A : Matrix ι κ K) (B : Matrix κ μ K) (s : Finset ι) :
    pick A s * B = pick (A * B) s := by
  ext i j
  by_cases h : i ∈ s <;> simp [pick, h, Matrix.mul_apply]

omit [LinearOrder K] [IsOrderedRing K] in
private theorem compress (H : Mat ι K) (s : Finset (ι ⊕ ι)) :
    (mask (doubled H) s).det = (small H s).det := by
  let U := fromRows H (-H)
  let V := fromCols (1 : Mat ι K) (1 : Mat ι K)
  have he : mask (doubled H) s = 1 + pick U s * V := by
    rw [pick_mul]
    ext i j
    rw [mask_eq]
    by_cases h : i ∈ s <;> simp [pick, doubled, U, V, h]
  have hu : pick U s = fromRows (pick H (left s)) (pick (-H) (right s)) := by
    ext i j
    cases i <;> simp [pick, U, left, right]
  rw [he, det_one_add_mul_comm, hu]
  simp [V, small, fromCols_mul_fromRows]

-- Clearing the denominator leaves a sum of two masked matrices. On a
-- lifted set the masks agree, so the numerator is a scaled principal minor.
omit [LinearOrder K] [IsOrderedRing K] in
private theorem numerator (A H : Mat ι K) (h : H * (A + 1) = A - 1)
    (s : Finset (ι ⊕ ι)) :
    small H s * (A + 1) = mask A (left s) + mask A (right s)ᶜ := by
  rw [small, add_mul, one_mul, add_mul, pick_mul, pick_mul, neg_mul, h]
  ext i j
  by_cases hl : i ∈ left s <;> by_cases hr : i ∈ right s <;>
    simp [pick, mask_eq, hl, hr] <;> ring

private theorem lift_lr (s : Finset ι) :
    left (liftSet s) = s ∧ right (liftSet s) = sᶜ := by
  constructor <;> ext i <;> simp [liftSet, left, right]

private theorem denominator (A : Mat ι K) (h : IsP A) : 0 < (A + 1).det := by
  have h₁ : mask A Finset.univ = A := by ext; simp [mask_eq]
  have h₂ : mask A ∅ = 1 := by ext; simp [mask_eq]
  simpa only [h₁, h₂] using sum_pos A h Finset.univ ∅

omit [LinearOrder K] [IsOrderedRing K] in
private theorem transfer (A H : Mat ι K) (h : H * (A + 1) = A - 1)
    (s : Finset ι) :
    (mask (doubled H) (liftSet s)).det * (A + 1).det =
      2 ^ Fintype.card ι * (mask A s).det := by
  rw [compress, ← det_mul, numerator A H h, (lift_lr s).1, (lift_lr s).2, compl_compl,
    ← two_smul K, det_smul]

private theorem positive_case (A H : Mat ι K) (hD : 0 < (A + 1).det)
    (h : H * (A + 1) = A - 1) : IsP (doubled H) ↔ IsP A := by
  constructor
  · intro hp
    apply (masked A).mpr
    intro s
    have hh := mul_pos ((masked _).mp hp (liftSet s)) hD
    rw [transfer A H h] at hh
    exact (mul_pos_iff_of_pos_left (by positivity)).mp hh
  · intro hp
    apply (masked _).mpr
    intro s
    apply (mul_pos_iff_of_pos_right hD).mp
    rw [compress, ← det_mul, numerator A H h]
    exact sum_pos A hp _ _

omit [IsOrderedRing K] in
private theorem bad [Nonempty ι] : ¬ IsP (doubled (1 : Mat ι K)) := by
  intro h
  have hp := (masked _).mp h (liftSet ∅)
  have he : small (1 : Mat ι K) (liftSet ∅) = 0 := by
    rw [small, (lift_lr _).1, (lift_lr _).2]
    ext i j
    simp [pick]
  rw [compress, he, det_zero] at hp
  exact lt_irrefl _ hp

private theorem transfer_iff (A : Mat ι K) : IsP (reduction A) ↔ IsP A := by
  unfold reduction
  split_ifs with h
  · exact positive_case _ _ h (nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr h.ne'))
  · cases isEmpty_or_nonempty ι
    · exact (h (by rw [det_isEmpty]; exact zero_lt_one)).elim
    · exact iff_of_false bad (fun hp => h (denominator A hp))

end PMatrixReduction

open OMA.S_mo_306699 PMatrixReduction

theorem OMA.solution : type_of% @OMA.S_mo_306699.main := by
  intro K _ _ _ n A
  obtain ⟨h, hc⟩ := spectrum (if 0 < (A + 1).det then (A - 1) * (A + 1)⁻¹ else 1)
  refine ⟨h, by simpa only [Fintype.card_fin, reduction] using hc, transfer_iff A, ?_⟩
  intro hD s
  have hh := Matrix.nonsing_inv_mul_cancel_right (A + 1) (A - 1) (isUnit_iff_ne_zero.mpr hD.ne')
  simpa only [mask, reduction, if_pos hD, Matrix.det_piecewise_one_eq_submatrix_det,
    principalMinor, Fintype.card_fin] using transfer A _ hh s
