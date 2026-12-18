import OMAStatements.S_mo_401597

/-!
The border-rank argument is from Kay0k1 and Claude Opus 5.5, PR #170875.
The rank bound below uses a direct factorization through the value of the
only potentially active row coordinate among the first three. Its left
factor also enforces the fixed fourth coordinate when that is on the row side.
-/

open scoped BigOperators
open Matrix

namespace OMA.S_mo_401597

private def fullFlatten (mask : Fin 4 → Bool) : Matrix (Fin 4 → Fin 3) (Fin 4 → Fin 3) ℂ :=
  Matrix.of fun row col => exampleTensor (fun i => if mask i then row i else col i)

private theorem full_flatten_row_bound (mask : Fin 4 → Bool) (a : Fin 3)
    (hrow : ∀ i : Fin 3, mask i.castSucc = true → i = a) :
    (fullFlatten mask).rank ≤ 3 := by
  let L : Matrix (Fin 4 → Fin 3) (Fin 3) ℂ :=
    fun row k => if k = row a.castSucc ∧ (mask 3 = true → row 3 = 0) then 1 else 0
  let R : Matrix (Fin 3) (Fin 4 → Fin 3) ℂ := fun k col =>
    exampleTensor (fun i => if mask i then (if i = 3 then 0 else k) else col i)
  have h : fullFlatten mask = L * R := by
    ext row col
    let x (i : Fin 4) : Fin 3 := if mask i then row i else col i
    let y (i : Fin 4) : Fin 3 :=
      if mask i then (if i = 3 then 0 else row a.castSucc) else col i
    have hh (i : Fin 3) : y i.castSucc = x i.castSucc := by
      by_cases hi : mask i.castSucc = true
      · have := hrow i hi
        subst a
        simp [x, y, hi, show i.castSucc ≠ (3 : Fin 4) from Fin.castSucc_ne_last i]
      · simp [x, y, hi]
    change exampleTensor x = (L * R) row col
    rw [Matrix.mul_apply]
    by_cases hz : mask 3 = true → row 3 = 0
    · simp [L, and_iff_left hz, ite_mul]
      change exampleTensor x = exampleTensor y
      congr 1
      funext i
      refine Fin.lastCases ?_ (fun j => (hh j).symm) i
      change x 3 = y 3
      by_cases ht : mask 3 = true
      · simp [x, y, ht, hz ht]
      · simp [x, y, ht]
    · push Not at hz
      simp [L, exampleTensor, x, hz.1, hz.2]
  rw [h]
  exact (rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)

private theorem flatten_bound (mask : Fin 4 → Bool) :
    (flatten exampleTensor mask).rank ≤ 3 := by
  have split : ∀ s : Fin 4 → Bool,
      (∃ i : Fin 3, ∀ j : Fin 3, s j.castSucc = true → j = i) ∨
      (∃ i : Fin 3, ∀ j : Fin 3, (!s j.castSucc) = true → j = i) := by decide
  have full : (fullFlatten mask).rank ≤ 3 := by
    obtain ⟨a, ha⟩ | ⟨a, ha⟩ := split mask
    · exact full_flatten_row_bound mask a ha
    · let mask' : Fin 4 → Bool := fun i => !mask i
      have h' := full_flatten_row_bound mask' a ha
      have ht : fullFlatten mask' = (fullFlatten mask)ᵀ := by
        ext row col
        simp only [fullFlatten, Matrix.of_apply, Matrix.transpose_apply]
        congr 1
        funext i
        cases hi : mask i <;> simp [mask', hi]
      rwa [ht, rank_transpose] at h'
  let r (row : {i : Fin 4 // mask i = true} → Fin 3) (i : Fin 4) : Fin 3 :=
    if h : mask i = true then row ⟨i, h⟩ else 0
  let c (col : {i : Fin 4 // mask i = false} → Fin 3) (i : Fin 4) : Fin 3 :=
    if h : mask i = true then 0 else col ⟨i, Bool.eq_false_of_not_eq_true h⟩
  have heq : flatten exampleTensor mask = (fullFlatten mask).submatrix r c := by
    ext row col
    simp only [flatten, fullFlatten, Matrix.of_apply, Matrix.submatrix_apply]
    congr 1
    funext i
    by_cases hi : mask i = true <;> simp [r, c, hi]
  rw [heq]
  exact (rank_submatrix_le _ _ _).trans full

private def slice (T : Tensor4) (a : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => T ![a, i, j, 0]

private theorem slice_pureSum (u : Fin 3 → Fin 4 → Fin 3 → ℂ) (a : Fin 3) :
    slice (pureSum u) a =
      Matrix.of (fun i k => u k 1 i) *
        diagonal (fun k => u k 0 a * u k 3 0) *
        Matrix.of (fun k j => u k 2 j) := by
  ext i j
  simp only [slice, pureSum, of_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, of_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp [Fin.prod_univ_succ]
  ring

private theorem collapse (U V D₀ D₁ D₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    (U * D₁ * V) * (U * D₀ * V).adjugate * (U * D₂ * V) =
      (V.det * U.det) • (U * (D₁ * D₀.adjugate * D₂) * V) := by
  calc
    _ = U * D₁ * (V * V.adjugate) * D₀.adjugate * (U.adjugate * U) * D₂ * V := by
      simp only [adjugate_mul_distrib]
      noncomm_ring
    _ = _ := by
      rw [mul_adjugate, adjugate_mul]
      simp [smul_smul, Matrix.mul_assoc, mul_comm V.det U.det]

private theorem slice_identity (u : Fin 3 → Fin 4 → Fin 3 → ℂ) :
    slice (pureSum u) 1 * (slice (pureSum u) 0).adjugate * slice (pureSum u) 2 =
      slice (pureSum u) 2 * (slice (pureSum u) 0).adjugate * slice (pureSum u) 1 := by
  simp only [slice_pureSum, collapse, adjugate_diagonal, diagonal_mul_diagonal]
  congr 3
  ext j
  simp only [Matrix.diagonal_apply]
  split <;> ring

private theorem continuous_slice (a : Fin 3) : Continuous (fun T => slice T a) :=
  continuous_matrix fun i j => continuous_apply ![a, i, j, 0]

private theorem example_slice (i : Fin 3) : slice exampleTensor i = threeSlices i := by
  ext j k
  simp [slice, exampleTensor]

private theorem border_bound : exampleTensor ∉ closure (Set.range pureSum) := by
  let S : Set Tensor4 := {T |
    slice T 1 * (slice T 0).adjugate * slice T 2 =
      slice T 2 * (slice T 0).adjugate * slice T 1}
  have closed : IsClosed S :=
    isClosed_eq (((continuous_slice 1).mul (continuous_slice 0).matrix_adjugate).mul
      (continuous_slice 2)) (((continuous_slice 2).mul (continuous_slice 0).matrix_adjugate).mul
      (continuous_slice 1))
  have contains : Set.range pureSum ⊆ S := by
    rintro _ ⟨u, rfl⟩
    exact slice_identity u
  intro hx
  have h := closure_minimal contains closed hx
  change _ = _ at h
  simp only [example_slice] at h
  have hs0 : threeSlices 0 = 1 := rfl
  have hs1 : threeSlices 1 = Matrix.single 0 1 1 := rfl
  have hs2 : threeSlices 2 = Matrix.single 1 0 1 := rfl
  rw [hs0, hs1, hs2, adjugate_one, Matrix.mul_one, Matrix.mul_one] at h
  have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply] at h0

end OMA.S_mo_401597

open OMA.S_mo_401597

theorem OMA.solution : type_of% @OMA.S_mo_401597.main :=
  ⟨flatten_bound, border_bound⟩
