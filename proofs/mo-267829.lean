import OMAStatements.S_mo_267829

open Matrix OMA.S_mo_267829
open scoped Kronecker

namespace MixedTranspose

private def selectedBlock (A : Qubit) (j : Fin 2) : Qubit :=
  if j = 0 then A else Aᵀ

private def mixed (A : Qubit) : TwoQubits :=
  blockDiagonal (selectedBlock A)

private def onSecond (B : Qubit) : TwoQubits := (1 : Qubit) ⊗ₖ B

private lemma mixed_add (A B : Qubit) : mixed (A + B) = mixed A + mixed B := by
  unfold mixed
  rw [← blockDiagonal_add]
  congr 1
  funext j
  by_cases h : j = 0 <;> simp [selectedBlock, h]

private lemma mixed_smul (c : ℂ) (A : Qubit) : mixed (c • A) = c • mixed A := by
  unfold mixed
  rw [← blockDiagonal_smul]
  congr 1
  funext j
  by_cases h : j = 0 <;> simp [selectedBlock, h]

private def preserver : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubits :=
  LinearMap.mk₂ ℂ (fun A B => mixed A * onSecond B)
    (by intro A B C; rw [mixed_add, add_mul])
    (by intro c A B; rw [mixed_smul, smul_mul_assoc])
    (by intro A B C; simp only [onSecond, kronecker_add, mul_add])
    (by intro c A B; simp only [onSecond, kronecker_smul, mul_smul_comm])

private lemma mixed_unitary (A : Qubit) (hA : A ∈ unitaryGroup (Fin 2) ℂ) :
    mixed A ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
  have hb (j : Fin 2) : selectedBlock A j * (selectedBlock A j)ᴴ = 1 := by
    have hu : selectedBlock A j ∈ unitaryGroup (Fin 2) ℂ := by
      by_cases h : j = 0
      · simpa [selectedBlock, h] using hA
      · simpa [selectedBlock, h, transpose_mem_unitaryGroup_iff] using hA
    exact mem_unitaryGroup_iff.mp hu
  apply mem_unitaryGroup_iff.mpr
  rw [star_eq_conjTranspose, mixed, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  have he : (fun j => selectedBlock A j * (selectedBlock A j)ᴴ) = 1 := funext hb
  rw [he, blockDiagonal_one]

private lemma onSecond_unitary (A : Qubit) (hA : A ∈ unitaryGroup (Fin 2) ℂ) :
    onSecond A ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
  have hA' : A * Aᴴ = 1 := mem_unitaryGroup_iff.mp hA
  apply mem_unitaryGroup_iff.mpr
  simp [onSecond, star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul, hA']

private lemma preserves_unitarity (A B : Qubit) (hA : A ∈ unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ unitaryGroup (Fin 2) ℂ) : preserver A B ∈ unitaryGroup (Fin 2 × Fin 2) ℂ :=
  mul_mem (mixed_unitary A hA) (onSecond_unitary B hB)

private lemma preserver_right_one (A : Qubit) : preserver A 1 = mixed A := by
  change mixed A * ((1 : Qubit) ⊗ₖ (1 : Qubit)) = _
  rw [one_kronecker_one, mul_one]

private lemma first_one : onFirst 1 = 1 := one_kronecker_one

private lemma mixed_one : mixed 1 = 1 := by
  have h : selectedBlock 1 = 1 := by
    funext j
    simp [selectedBlock]
  rw [mixed, h, blockDiagonal_one]

private lemma first_mul (A B : Qubit) : onFirst (A * B) = onFirst A * onFirst B := by
  simpa only [onFirst, mul_one] using mul_kronecker_mul A B (1 : Qubit) (1 : Qubit)

private def X : Qubit := fun i j => if i = j then 0 else 1

private def Z : Qubit := fun i j => if i = j then if i = 0 then 1 else -1 else 0

private lemma X_transpose : Xᵀ = X := by
  ext i j
  simp [X, eq_comm]

private lemma Z_transpose : Zᵀ = Z := by
  ext i j
  by_cases h : i = j
  · subst j
    rfl
  · simp [Z, h, Ne.symm h]

private lemma X_unitary : X ∈ unitaryGroup (Fin 2) ℂ := by
  apply mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, star_eq_conjTranspose,
      Matrix.conjTranspose_apply, X]

private lemma Z_unitary : Z ∈ unitaryGroup (Fin 2) ℂ := by
  apply mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Z]

private lemma mixed_product_ne : mixed (X * Z) ≠ mixed X * mixed Z := by
  intro h
  have he := congrArg (fun A : TwoQubits => A (0, 1) (1, 1)) h
  simp only [mixed, ← blockDiagonal_mul, blockDiagonal_apply] at he
  norm_num [selectedBlock, Matrix.mul_apply, Fin.sum_univ_two, X, Z] at he

private lemma mixed_product_ne_reverse : mixed (X * Z) ≠ mixed Z * mixed X := by
  intro h
  have he := congrArg (fun A : TwoQubits => A (0, 0) (1, 0)) h
  simp only [mixed, ← blockDiagonal_mul, blockDiagonal_apply] at he
  norm_num [selectedBlock, Matrix.mul_apply, Fin.sum_univ_two, X, Z] at he

private lemma no_left_right :
    ¬ ∃ L R : TwoQubits,
      L ∈ unitaryGroup (Fin 2 × Fin 2) ℂ ∧ R ∈ unitaryGroup (Fin 2 × Fin 2) ℂ ∧
      ∀ U : Qubit, U ∈ unitaryGroup (Fin 2) ℂ →
        preserver U 1 = L * onFirst U * R ∨ preserver U 1 = L * onFirst Uᵀ * R := by
  rintro ⟨L, R, hL, _, h⟩
  simp only [preserver_right_one] at h
  have hLR : L * R = 1 := by
    symm
    simpa only [transpose_one, first_one, mixed_one, mul_one, or_self] using
      h 1 (one_mem _)
  have hRL : R * L = 1 := by
    have hl := mem_unitaryGroup_iff'.mp hL
    calc
      R * L = (star L * (L * R)) * L := by rw [← mul_assoc (star L) L, hl, one_mul]
      _ = 1 := by rw [hLR, mul_one, hl]
  have hX : mixed X = L * onFirst X * R := by
    simpa only [X_transpose, or_self] using h X X_unitary
  have hZ : mixed Z = L * onFirst Z * R := by
    simpa only [Z_transpose, or_self] using h Z Z_unitary
  have hmul (A B : Qubit) :
      (L * onFirst A * R) * (L * onFirst B * R) = L * onFirst (A * B) * R := by
    calc
      _ = L * onFirst A * (R * L) * onFirst B * R := by simp only [mul_assoc]
      _ = _ := by rw [hRL, mul_one, first_mul, mul_assoc L]
  rcases h (X * Z) (mul_mem X_unitary Z_unitary) with ha | ha
  · apply mixed_product_ne
    simpa only [hX, hZ, hmul] using ha
  · apply mixed_product_ne_reverse
    simpa only [transpose_mul, X_transpose, Z_transpose, hX, hZ, hmul] using ha

end MixedTranspose

open MixedTranspose in
theorem OMA.solution : type_of% @OMA.S_mo_267829.main := by
  exact ⟨preserver, preserves_unitarity, no_left_right⟩
