import OMAStatements.S_mo_101538
import Mathlib

-- Problem: mo-101538
-- Upstream: https://mathoverflow.net/questions/101538
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_101538

namespace OMA.Aux_mo_101538

variable {g : ℕ}

lemma sum_eq (f : Fin g → ℤ) : finSumInt f = ∑ i, f i := by
  induction g with
  | zero => simp [finSumInt]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, finSumInt, ih]
    rfl

lemma mul_eq (A B : Mat g ℤ) : Matrix.of (matMul A B) = Matrix.of A * Matrix.of B := by
  ext i j
  exact sum_eq _

lemma assoc (A B C : Mat g ℤ) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  apply Matrix.of.injective
  simp only [mul_eq, Matrix.mul_assoc]

lemma left_id (A : Mat g ℤ) : matMul (matId g) A = A := by
  funext i j
  simp [matMul, matId, sum_eq]

lemma right_id (A : Mat g ℤ) : matMul A (matId g) = A := by
  funext i j
  simp [matMul, matId, sum_eq]

lemma tr_mul (A B : Mat g ℤ) :
    matMul (matTranspose B) (matTranspose A) = matTranspose (matMul A B) := by
  funext i j
  simp [matMul, matTranspose, sum_eq, mul_comm]

lemma tr_id : matTranspose (matId g) = matId g := by
  funext i j
  simp [matTranspose, matId, eq_comm]

lemma split_mul (A B : Mat (g + g) ℤ) (i j : Fin (g + g)) :
    matMul A B i j =
      (∑ k : Fin g, A i (k.castAdd g) * B (k.castAdd g) j) +
      ∑ k : Fin g, A i (k.natAdd g) * B (k.natAdd g) j := by
  rw [matMul, sum_eq, Fin.sum_univ_add]

lemma m0 (H : Mat g ℤ) (i j : Fin g) :
    realInvMat H (i.castAdd g) (j.castAdd g) =
      if i = j then 1 else 0 := by
  simp [realInvMat, i.isLt, j.isLt, Fin.ext_iff]

lemma m1 (H : Mat g ℤ) (i j : Fin g) :
    realInvMat H (i.castAdd g) (j.natAdd g) =
      H i j := by
  simp [realInvMat, i.isLt]

lemma m2 (H : Mat g ℤ) (i j : Fin g) :
    realInvMat H (i.natAdd g) (j.castAdd g) =
      0 := by
  simp [realInvMat, j.isLt]

lemma m3 (H : Mat g ℤ) (i j : Fin g) :
    realInvMat H (i.natAdd g) (j.natAdd g) =
      if i = j then -1 else 0 := by
  simp [realInvMat, Fin.ext_iff]

lemma j0 (i j : Fin g) :
    sympJ g (i.castAdd g) (j.castAdd g) =
      0 := by
  simp [sympJ, i.isLt, j.isLt]

lemma j1 (i j : Fin g) :
    sympJ g (i.castAdd g) (j.natAdd g) =
      if i = j then 1 else 0 := by
  simp [sympJ, i.isLt, Fin.ext_iff]

lemma j2 (i j : Fin g) :
    sympJ g (i.natAdd g) (j.castAdd g) =
      if i = j then -1 else 0 := by
  simp [sympJ, j.isLt, Fin.ext_iff]

lemma j3 (i j : Fin g) :
    sympJ g (i.natAdd g) (j.natAdd g) =
      0 := by
  simp [sympJ]

lemma e0 (i j : Fin g) :
    matId (g + g) (i.castAdd g) (j.castAdd g) =
      if i = j then 1 else 0 := by
  simp [matId, Fin.ext_iff]

lemma e1 (i j : Fin g) :
    matId (g + g) (i.castAdd g) (j.natAdd g) =
      0 := by
  simp [matId, Fin.ext_iff]
  omega

lemma e2 (i j : Fin g) :
    matId (g + g) (i.natAdd g) (j.castAdd g) =
      0 := by
  simp [matId, Fin.ext_iff]
  omega

lemma e3 (i j : Fin g) :
    matId (g + g) (i.natAdd g) (j.natAdd g) =
      if i = j then 1 else 0 := by
  simp [matId, Fin.ext_iff]

lemma square (H : Mat g ℤ) :
    matMul (realInvMat H) (realInvMat H) = matId (g + g) := by
  funext i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [split_mul, m0, m1, m2, m3, e0, e1, e2, e3] <;> simp [mul_ite, ite_mul]
  split <;> simp

lemma anti (H : Mat g ℤ) :
    matMul (matMul (matTranspose (realInvMat H)) (sympJ g)) (realInvMat H) =
      matNeg (sympJ g) ↔ IsSymmetric H := by
  constructor
  · intro h i j
    have e := congrFun (congrFun h (i.natAdd g)) (j.natAdd g)
    simp only [split_mul, matTranspose, matNeg, m1, m3, j0, j1, j2, j3] at e
    simp [mul_ite, ite_mul] at e
    omega
  · intro h
    funext i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [split_mul, matTranspose, matNeg, m0, m1, m2, m3, j0, j1, j2, j3] <;> simp [mul_ite, ite_mul]
    all_goals grind [IsSymmetric]

lemma even_mul (A B : Mat g ℤ) (h : IsEvenMat A ∨ IsEvenMat B) :
    IsEvenMat (matMul A B) := by
  intro i j
  change (2 : ℤ) ∣ matMul A B i j
  rw [matMul, sum_eq]
  apply Finset.dvd_sum
  intro k _
  rcases h with ha | hb
  · exact dvd_mul_of_dvd_left (ha i k) _
  · exact dvd_mul_of_dvd_right (hb k j) _

lemma invariant (A B H : Mat g ℤ) (ha : IsGLInt A) :
    IsEvenMat (sympAct A B H) ↔ IsEvenMat H := by
  let C := matMul (matMul A H) (matTranspose A)
  have shift : IsEvenMat (sympAct A B H) ↔ IsEvenMat C := by
    unfold IsEvenMat
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    change (∃ m : ℤ, C i j + 2 * B i j = 2 * m) ↔ _
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨m - B i j, by omega⟩
    · rintro ⟨m, hm⟩
      exact ⟨m + B i j, by omega⟩
  rw [shift]
  constructor
  · intro hc
    obtain ⟨D, hd, _⟩ := ha
    have e := even_mul (matMul D C) (matTranspose D)
      (Or.inl (even_mul D C (Or.inr hc)))
    unfold C at e
    rw [← assoc D, ← assoc D, hd, left_id, assoc, tr_mul, hd, tr_id, right_id] at e
    exact e
  · intro hh
    exact even_mul _ _ (Or.inl (even_mul _ _ (Or.inr hh)))

lemma shift_zero (H : Mat g ℤ) :
    (∃ B : Mat g ℤ, IsSymmetric B ∧ sympAct (matId g) B H = matZero g) ↔
      IsSymmetric H ∧ IsEvenMat H := by
  simp only [sympAct, left_id, tr_id, right_id]
  constructor
  · rintro ⟨B, hb, e⟩
    have eq (i j : Fin g) : H i j + 2 * B i j = 0 := congrFun (congrFun e i) j
    constructor
    · intro i j
      have := hb i j
      have := eq i j
      have := eq j i
      omega
    · intro i j
      exact ⟨-B i j, by have := eq i j; omega⟩
  · rintro ⟨hs, he⟩
    choose M hm using he
    refine ⟨matNeg M, ?_, ?_⟩
    · intro i j
      have e := hs i j
      rw [hm i j, hm j i] at e
      unfold matNeg
      omega
    · funext i j
      simp [matAdd, matScale, matNeg, matZero, hm]

lemma obstruct (H : Mat g ℤ) (i j : Fin g) (ho : H i j = 1)
    (A B : Mat g ℤ) (ha : IsGLInt A) : sympAct A B H ≠ matZero g := by
  intro e
  have he : IsEvenMat H := (invariant A B H ha).mp (by
    rw [e]
    exact fun _ _ => ⟨0, rfl⟩)
  obtain ⟨m, hm⟩ := he i j
  omega

end OMA.Aux_mo_101538

open OMA.Aux_mo_101538

theorem OMA.solution : type_of% @OMA.S_mo_101538.main := by
  refine ⟨fun _ H => ⟨square H, anti H⟩, ?_, ⟨fun _ => invariant, fun _ => shift_zero⟩,
    ⟨fun _ _ => rfl, obstruct rhombicH1 0 0 rfl⟩,
    ⟨?_, obstruct nonDividingH2 0 1 rfl⟩⟩
  · intro g k inst h
    have eq (H : Mat g ℤ) (Z : ComplexMat g k) :
        IsRealPeriodFor H Z ↔ ∀ i j, ((2 : ℤ) : k) * Z.re i j = (H i j : k) := by
      unfold IsRealPeriodFor
      simp only [Int.cast_ofNat, two_mul, eq_neg_add_iff_add_eq]
    refine ⟨eq, ?_⟩
    intro Z
    rw [eq]
    simp only [matZero, Int.cast_zero, mul_eq_zero, h, false_or, IsPurelyImaginary]
  · intro i j
    simp [nonDividingH2, eq_comm]
