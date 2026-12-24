import OMAStatements.S_mo_353812
import Mathlib

open OMA.S_mo_353812
open scoped Matrix

@[local simp]
private lemma vecMul_fin4 (v : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) :
    Matrix.vecMul v M j = v 0 * M 0 j + v 1 * M 1 j + v 2 * M 2 j + v 3 * M 3 j := by
  change (∑ i : Fin 4, v i * M i j) = _
  exact Fin.sum_univ_four (fun i => v i * M i j)

private lemma J4_mul_J4 : J4 * J4 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J4, Matrix.mul_apply, Fin.sum_univ_four]

private lemma inv_of_symplectic {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsSymplectic4 M) :
    (-J4 * Mᵀ * J4) * M = 1 := by
  calc
    (-J4 * Mᵀ * J4) * M = -J4 * (Mᵀ * J4 * M) := by simp [Matrix.mul_assoc]
    _ = -J4 * J4 := by rw [hM]
    _ = -(J4 * J4) := by simp
    _ = 1 := by rw [J4_mul_J4, neg_neg]

private lemma gl_inv_val_of_symplectic {M : Matrix.GeneralLinearGroup (Fin 4) ℝ}
    (hM : IsSymplectic4 M.val) :
    (M⁻¹).val = -J4 * M.valᵀ * J4 := by
  have h1 : (-J4 * M.valᵀ * J4) * M.val = 1 := inv_of_symplectic hM
  have h2 : M.val * (M⁻¹).val = 1 := by
    exact congr_arg Units.val (mul_inv_cancel M)
  calc
    (M⁻¹).val = 1 * (M⁻¹).val := by simp
    _ = ((-J4 * M.valᵀ * J4) * M.val) * (M⁻¹).val := by rw [h1]
    _ = (-J4 * M.valᵀ * J4) * (M.val * (M⁻¹).val) := by rw [Matrix.mul_assoc]
    _ = -J4 * M.valᵀ * J4 := by rw [h2, Matrix.mul_one]

private lemma inv_entry_formula {M : Matrix.GeneralLinearGroup (Fin 4) ℝ}
    (hM : IsSymplectic4 M.val) :
    (M⁻¹).val =
      !![M.val 2 2, M.val 3 2, -M.val 0 2, -M.val 1 2;
         M.val 2 3, M.val 3 3, -M.val 0 3, -M.val 1 3;
         -M.val 2 0, -M.val 3 0, M.val 0 0, M.val 1 0;
         -M.val 2 1, -M.val 3 1, M.val 0 1, M.val 1 1] := by
  rw [gl_inv_val_of_symplectic hM]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J4, Matrix.mul_apply, Fin.sum_univ_four]

private lemma isSymplectic4_one : IsSymplectic4 1 := by
  simp [IsSymplectic4]

private lemma isSymplectic4_mul {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsSymplectic4 A) (hB : IsSymplectic4 B) : IsSymplectic4 (A * B) := by
  unfold IsSymplectic4 at *
  calc
    (A * B)ᵀ * J4 * (A * B) = Bᵀ * (Aᵀ * J4 * A) * B := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Bᵀ * J4 * B := by rw [hA]
    _ = J4 := hB

private lemma isSymplectic4_inv {M : Matrix.GeneralLinearGroup (Fin 4) ℝ}
    (hM : IsSymplectic4 M.val) : IsSymplectic4 (M⁻¹).val := by
  unfold IsSymplectic4 at *
  have h1 : (M.val * (M⁻¹).val) = 1 := by exact congr_arg Units.val (mul_inv_cancel M)
  have h2 : ((M⁻¹).valᵀ * M.valᵀ) = 1 := by
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  calc
    (M⁻¹).valᵀ * J4 * (M⁻¹).val = (M⁻¹).valᵀ * (M.valᵀ * J4 * M.val) * (M⁻¹).val := by rw [hM]
    _ = ((M⁻¹).valᵀ * M.valᵀ) * J4 * (M.val * (M⁻¹).val) := by simp [Matrix.mul_assoc]
    _ = J4 := by rw [h2, h1, Matrix.one_mul, Matrix.mul_one]

private lemma one_mem_paramodular (N : ℕ) :
    (1 : Matrix.GeneralLinearGroup (Fin 4) ℝ) ∈ paramodularSet N := by
  refine ⟨isSymplectic4_one, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma mul_mem_paramodular {N : ℕ} (hN : 0 < N)
    {M₁ M₂ : Matrix.GeneralLinearGroup (Fin 4) ℝ}
    (h₁ : M₁ ∈ paramodularSet N) (h₂ : M₂ ∈ paramodularSet N) :
    M₁ * M₂ ∈ paramodularSet N := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rcases h₁ with ⟨hs₁, a₁, b₁, c₁, d₁, e₁, f₁, g₁, h₁', i₁, j₁, k₁, l₁, m₁, n₁, p₁, q₁, hm₁⟩
  rcases h₂ with ⟨hs₂, a₂, b₂, c₂, d₂, e₂, f₂, g₂, h₂', i₂, j₂, k₂, l₂, m₂, n₂, p₂, q₂, hm₂⟩
  refine ⟨isSymplectic4_mul hs₁ hs₂,
    a₁*a₂ + b₁*N*e₂ + c₁*i₂ + d₁*m₂*N,
    a₁*b₂ + b₁*f₂ + c₁*j₂ + d₁*n₂,
    a₁*c₂ + b₁*N*g₂ + c₁*k₂ + d₁*p₂*N,
    a₁*d₂ + b₁*h₂' + c₁*l₂ + d₁*q₂,
    e₁*a₂ + f₁*e₂ + g₁*i₂ + h₁'*m₂,
    e₁*b₂*N + f₁*f₂ + g₁*j₂*N + h₁'*n₂,
    e₁*c₂ + f₁*g₂ + g₁*k₂ + h₁'*p₂,
    e₁*d₂*N + f₁*h₂' + g₁*l₂*N + h₁'*q₂,
    i₁*a₂ + j₁*N*e₂ + k₁*i₂ + l₁*m₂*N,
    i₁*b₂ + j₁*f₂ + k₁*j₂ + l₁*n₂,
    i₁*c₂ + j₁*N*g₂ + k₁*k₂ + l₁*p₂*N,
    i₁*d₂ + j₁*h₂' + k₁*l₂ + l₁*q₂,
    m₁*a₂ + n₁*e₂ + p₁*i₂ + q₁*m₂,
    m₁*b₂*N + n₁*f₂ + p₁*j₂*N + q₁*n₂,
    m₁*c₂ + n₁*g₂ + p₁*k₂ + q₁*p₂,
    m₁*d₂*N + n₁*h₂' + p₁*l₂*N + q₁*q₂, ?_⟩
  change M₁.val * M₂.val = _
  rw [hm₁, hm₂]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> (try field_simp [hNr]) <;> try ring

private lemma inv_mem_paramodular {N : ℕ}
    {M : Matrix.GeneralLinearGroup (Fin 4) ℝ}
    (hM : M ∈ paramodularSet N) :
    M⁻¹ ∈ paramodularSet N := by
  rcases hM with ⟨hs, a, b, c, d, e, f, g, h, i, j, k, l, m, n, p, q, hm⟩
  refine ⟨isSymplectic4_inv hs,
    k, p, -c, -g,
    l, q, -d, -h,
    -i, -m, a, e,
    -j, -n, b, f, ?_⟩
  rw [inv_entry_formula hs, hm]
  ext r s
  fin_cases r <;> fin_cases s <;> simp [neg_div]

private def paramodularSubgroup (N : ℕ) (hN : 0 < N) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℝ) where
  carrier := paramodularSet N
  one_mem' := one_mem_paramodular N
  mul_mem' h₁ h₂ := mul_mem_paramodular hN h₁ h₂
  inv_mem' h := inv_mem_paramodular h

private lemma atkinLehnerMat_sq (N : ℕ) (hN : 0 < N) :
    atkinLehnerMat N * atkinLehnerMat N = -1 := by
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNp
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hNp)
  unfold atkinLehnerMat
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNp)
  have hinv : (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹ * (N : ℝ) = 1 := by
    field_simp [hsne]; linarith [hsq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hinv]

private lemma atkinLehnerMat_symplectic (N : ℕ) (hN : 0 < N) :
    IsSymplectic4 (atkinLehnerMat N) := by
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hNp)
  have hsne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNp)
  unfold IsSymplectic4 atkinLehnerMat
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J4, Matrix.mul_apply, Fin.sum_univ_four] <;>
    try (field_simp [hsne]; nlinarith [hsq])

private noncomputable def makeVN (N : ℕ) (hN : 0 < N) :
    Matrix.GeneralLinearGroup (Fin 4) ℝ where
  val := atkinLehnerMat N
  inv := -atkinLehnerMat N
  val_inv := by rw [Matrix.mul_neg, atkinLehnerMat_sq N hN, neg_neg]
  inv_val := by rw [Matrix.neg_mul, atkinLehnerMat_sq N hN, neg_neg]

private lemma vn_conj_formula {N : ℕ} (hN : 0 < N)
    (M : Matrix (Fin 4) (Fin 4) ℝ) :
    atkinLehnerMat N * M * (-atkinLehnerMat N) =
      !![M 1 1, -(N : ℝ) * M 1 0, (N : ℝ) * M 1 3, -M 1 2;
         -(N : ℝ)⁻¹ * M 0 1, M 0 0, -M 0 3, (N : ℝ)⁻¹ * M 0 2;
         (N : ℝ)⁻¹ * M 3 1, -M 3 0, M 3 3, -(N : ℝ)⁻¹ * M 3 2;
         -M 2 1, (N : ℝ) * M 2 0, -(N : ℝ) * M 2 3, M 2 2] := by
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNp
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hNp)
  have hsne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNp)
  unfold atkinLehnerMat
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
    (try rw [← hsq]; try rw [Real.sqrt_mul_self (le_of_lt (Real.sqrt_pos.mpr hNp))]; try field_simp [hsne])

private lemma vn_conj_mem_paramodular {N : ℕ} (hN : 0 < N)
    {M : Matrix.GeneralLinearGroup (Fin 4) ℝ} (hM : M ∈ paramodularSet N) :
    makeVN N hN * M * (makeVN N hN)⁻¹ ∈ paramodularSet N := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rcases hM with ⟨hs, a, b, c, d, e, f, g, h, i, j, k, l, m, n, p, q, hm⟩
  refine ⟨isSymplectic4_mul (isSymplectic4_mul (atkinLehnerMat_symplectic N hN) hs)
            (isSymplectic4_inv (atkinLehnerMat_symplectic N hN)),
    f, -e, h, -g,
    -b, a, -d, c,
    n, -m, q, -p,
    -j, i, -l, k, ?_⟩
  change atkinLehnerMat N * M.val * (-atkinLehnerMat N) = _
  rw [vn_conj_formula hN, hm]
  ext r s
  fin_cases r <;> fin_cases s <;> simp <;> field_simp [hNne]

private def S1GL : Matrix.GeneralLinearGroup (Fin 4) ℝ where
  val := !![(0 : ℝ), 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1]
  inv := !![(0 : ℝ), 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

private def T1GL (k : ℤ) : Matrix.GeneralLinearGroup (Fin 4) ℝ where
  val := !![(1 : ℝ), 0, (k : ℝ), 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  inv := !![(1 : ℝ), 0, (-k : ℝ), 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

private def E1GL (k : ℤ) : Matrix.GeneralLinearGroup (Fin 4) ℝ where
  val := !![(1 : ℝ), 0, 0, (k : ℝ); 0, 1, (k : ℝ), 0; 0, 0, 1, 0; 0, 0, 0, 1]
  inv := !![(1 : ℝ), 0, 0, (-k : ℝ); 0, 1, (-k : ℝ), 0; 0, 0, 1, 0; 0, 0, 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

private def E2GL (k : ℤ) : Matrix.GeneralLinearGroup (Fin 4) ℝ where
  val := !![(1 : ℝ), 0, 0, 0; (k : ℝ), 1, 0, 0; 0, 0, 1, (-k : ℝ); 0, 0, 0, 1]
  inv := !![(1 : ℝ), 0, 0, 0; (-k : ℝ), 1, 0, 0; 0, 0, 1, (k : ℝ); 0, 0, 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

private lemma T1GL_zpow (k : ℤ) : (T1GL 1) ^ k = T1GL k := by
  induction k using Int.induction_on with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [T1GL]
  | succ n ih =>
    rw [zpow_add, zpow_one, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [T1GL, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  | pred n ih =>
    rw [zpow_sub, zpow_one, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [T1GL, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma E1GL_zpow (k : ℤ) : (E1GL 1) ^ k = E1GL k := by
  induction k using Int.induction_on with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [E1GL]
  | succ n ih =>
    rw [zpow_add, zpow_one, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E1GL, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  | pred n ih =>
    rw [zpow_sub, zpow_one, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E1GL, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma E2GL_zpow (k : ℤ) : (E2GL 1) ^ k = E2GL k := by
  induction k using Int.induction_on with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [E2GL]
  | succ n ih =>
    rw [zpow_add, zpow_one, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E2GL, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  | pred n ih =>
    rw [zpow_sub, zpow_one, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E2GL, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private noncomputable def S2GL (N : ℕ) (hN : 0 < N) : Matrix.GeneralLinearGroup (Fin 4) ℝ :=
  makeVN N hN * S1GL * (makeVN N hN)⁻¹

private noncomputable def T2GL (N : ℕ) (hN : 0 < N) (k : ℤ) :
    Matrix.GeneralLinearGroup (Fin 4) ℝ :=
  makeVN N hN * T1GL k * (makeVN N hN)⁻¹

private lemma S2GL_val {N : ℕ} (hN : 0 < N) :
    (S2GL N hN).val =
      !![(1 : ℝ), 0, 0, 0; 0, 0, 0, -(N : ℝ)⁻¹; 0, 0, 1, 0; 0, (N : ℝ), 0, 0] := by
  change atkinLehnerMat N * S1GL.val * (-atkinLehnerMat N) = _
  rw [vn_conj_formula hN]
  ext i j; fin_cases i <;> fin_cases j <;> simp [S1GL]

private lemma S2GL_inv_val {N : ℕ} (hN : 0 < N) :
    ((S2GL N hN)⁻¹).val =
      !![(1 : ℝ), 0, 0, 0; 0, 0, 0, (N : ℝ)⁻¹; 0, 0, 1, 0; 0, -(N : ℝ), 0, 0] := by
  have h1 : S2GL N hN * (makeVN N hN * S1GL⁻¹ * (makeVN N hN)⁻¹) = 1 := by
    simp [S2GL, mul_assoc]
  have heq : (S2GL N hN)⁻¹ = makeVN N hN * S1GL⁻¹ * (makeVN N hN)⁻¹ := by
    exact inv_eq_of_mul_eq_one_right h1
  rw [heq]
  change atkinLehnerMat N * S1GL⁻¹.val * (-atkinLehnerMat N) = _
  rw [vn_conj_formula hN]
  ext i j; fin_cases i <;> fin_cases j <;> simp [S1GL]

private lemma T2GL_val {N : ℕ} (hN : 0 < N) (k : ℤ) :
    (T2GL N hN k).val =
      !![(1 : ℝ), 0, 0, 0; 0, 1, 0, (k : ℝ) / (N : ℝ); 0, 0, 1, 0; 0, 0, 0, 1] := by
  change atkinLehnerMat N * (T1GL k).val * (-atkinLehnerMat N) = _
  rw [vn_conj_formula hN]
  ext i j; fin_cases i <;> fin_cases j <;> simp [T1GL, div_eq_mul_inv, mul_comm]

private lemma T2GL_zpow {N : ℕ} (hN : 0 < N) (k : ℤ) : (T2GL N hN 1) ^ k = T2GL N hN k := by
  have hconj : ∀ (a b : Matrix.GeneralLinearGroup (Fin 4) ℝ) (m : ℤ),
      (a * b * a⁻¹) ^ m = a * b ^ m * a⁻¹ := by
    intro a b m
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add, zpow_one, ih, zpow_add, zpow_one]; group
    | pred n ih => rw [zpow_sub, zpow_one, ih, zpow_sub, zpow_one]; group
  simp [T2GL, ← T1GL_zpow k, hconj]

private lemma S1_mem_K (N : ℕ) : S1GL ∈ paramodularSet N := by
  refine ⟨?_, 0, 0, -1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [J4, S1GL, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [S1GL]

private lemma T1_mem_K (N : ℕ) (k : ℤ) : T1GL k ∈ paramodularSet N := by
  refine ⟨?_, 1, 0, k, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [J4, T1GL, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [T1GL]

private lemma E1_mem_K (N : ℕ) (k : ℤ) : E1GL k ∈ paramodularSet N := by
  refine ⟨?_, 1, 0, 0, k, 0, 1, k, 0, 0, 0, 1, 0, 0, 0, 0, 1, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [J4, E1GL, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [E1GL]

private lemma E2_mem_K (N : ℕ) (k : ℤ) : E2GL k ∈ paramodularSet N := by
  refine ⟨?_, 1, 0, 0, 0, k, 1, 0, 0, 0, 0, 1, -k, 0, 0, 0, 1, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [J4, E2GL, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [E2GL]

private lemma sl2_mem_K {N : ℕ} {M : Matrix.GeneralLinearGroup (Fin 4) ℝ}
    (hM : IsEmbeddedSL2 M.val) : M ∈ paramodularSet N := by
  rcases hM with ⟨a, b, c, d, hdet, hm⟩
  have hdetR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hdet
  refine ⟨?_, a, 0, b, 0, 0, 1, 0, 0, c, 0, d, 0, 0, 0, 0, 1, ?_⟩
  · unfold IsSymplectic4; rw [hm]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [J4, Matrix.mul_apply, Fin.sum_univ_four] <;> try linarith
  · rw [hm]; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma S1_mem_H (N : ℕ) : S1GL ∈ Subgroup.closure (parabolicGenSet N) :=
  Subgroup.subset_closure (Or.inl ⟨0, -1, 1, 0, by norm_num, by ext i j; fin_cases i <;> fin_cases j <;> simp [S1GL]⟩)

private lemma T1_mem_H (N : ℕ) (k : ℤ) : T1GL k ∈ Subgroup.closure (parabolicGenSet N) :=
  Subgroup.subset_closure (Or.inl ⟨1, k, 0, 1, by ring, by ext i j; fin_cases i <;> fin_cases j <;> simp [T1GL]⟩)

private lemma E1_mem_H (N : ℕ) (k : ℤ) : E1GL k ∈ Subgroup.closure (parabolicGenSet N) := by
  have h1 : E1GL 1 ∈ Subgroup.closure (parabolicGenSet N) :=
    Subgroup.subset_closure (Or.inr (Or.inl (by ext i j; fin_cases i <;> fin_cases j <;> simp [E1GL, heisenberg1Mat])))
  rw [← E1GL_zpow k]
  exact zpow_mem h1 k

private lemma E2_mem_H (N : ℕ) (k : ℤ) : E2GL k ∈ Subgroup.closure (parabolicGenSet N) := by
  have h1 : E2GL 1 ∈ Subgroup.closure (parabolicGenSet N) :=
    Subgroup.subset_closure (Or.inr (Or.inr (Or.inl (by ext i j; fin_cases i <;> fin_cases j <;> simp [E2GL, heisenberg2Mat]))))
  rw [← E2GL_zpow k]
  exact zpow_mem h1 k

private lemma VN_mem_H (N : ℕ) (hN : 0 < N) :
    makeVN N hN ∈ Subgroup.closure (parabolicGenSet N) :=
  Subgroup.subset_closure (Or.inr (Or.inr (Or.inr rfl)))

private lemma gcd_pair_reduce (L : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℝ))
    (s t : Matrix.GeneralLinearGroup (Fin 4) ℝ) (hs : s ∈ L) (ht : t ∈ L)
    (P : Matrix.GeneralLinearGroup (Fin 4) ℝ → Prop)
    (hPs : ∀ M, P M → P (s * M))
    (hPtz : ∀ k : ℤ, ∀ M, P M → P (t ^ k * M))
    (f g : Matrix.GeneralLinearGroup (Fin 4) ℝ → ℤ)
    (hfs : ∀ M, P M → f (s * M) = -g M)
    (hgs : ∀ M, P M → g (s * M) = f M)
    (hftz : ∀ k : ℤ, ∀ M, P M → f (t ^ k * M) = f M + k * g M)
    (hgtz : ∀ k : ℤ, ∀ M, P M → g (t ^ k * M) = g M) :
    ∀ n : ℕ, ∀ M, P M → (f M).natAbs = n →
      ∃ h ∈ L, P (h * M) ∧ f (h * M) = 0 ∧ g (h * M) = (Int.gcd (f M) (g M) : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M hPM hfn
    by_cases hf0 : f M = 0
    · by_cases hg0 : 0 ≤ g M
      · refine ⟨1, L.one_mem, by simpa, by simpa, ?_⟩
        simp [hf0, Int.gcd, Int.natAbs_of_nonneg hg0]
      · refine ⟨s * s, L.mul_mem hs hs, by rw [mul_assoc]; exact hPs _ (hPs _ hPM), ?_, ?_⟩
        · rw [mul_assoc, hfs _ (hPs _ hPM), hgs _ hPM, hf0, neg_zero]
        · rw [mul_assoc, hgs _ (hPs _ hPM), hfs _ hPM]
          rw [hf0, Int.gcd_zero_left, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hg0)]
    · let q : ℤ := g M / f M
      let r : ℤ := g M % f M
      have hdiv : g M = f M * q + r := (Int.mul_ediv_add_emod (g M) (f M)).symm
      have hr_nonneg : 0 ≤ r := Int.emod_nonneg (g M) hf0
      have hr_lt : r.natAbs < (f M).natAbs := by
        have hlt : r < ((f M).natAbs : ℤ) := Int.emod_lt (g M) hf0
        omega
      let h1 := t ^ q * s
      have hh1L : h1 ∈ L := L.mul_mem (L.zpow_mem ht q) hs
      have hP1 : P (h1 * M) := by
        change P (t ^ q * s * M); rw [mul_assoc]; exact hPtz q _ (hPs _ hPM)
      have hf1 : f (h1 * M) = -r := by
        change f (t ^ q * s * M) = -r
        rw [mul_assoc, hftz q _ (hPs _ hPM), hfs _ hPM, hgs _ hPM]
        linarith
      have hg1 : g (h1 * M) = f M := by
        change g (t ^ q * s * M) = f M
        rw [mul_assoc, hgtz q _ (hPs _ hPM), hgs _ hPM]
      have hlt : (f (h1 * M)).natAbs < n := by
        rw [hf1, Int.natAbs_neg, ← hfn]; exact hr_lt
      rcases ih (f (h1 * M)).natAbs hlt (h1 * M) hP1 rfl with ⟨h2, hh2L, hP2, hf2, hg2⟩
      refine ⟨h2 * h1, L.mul_mem hh2L hh1L, by rwa [mul_assoc], by rwa [mul_assoc], ?_⟩
      rw [mul_assoc, hg2, hf1, hg1]
      congr 1
      have hgcd_eq : Int.gcd (-r) (f M) = Int.gcd (f M) (g M) := by
        apply Nat.dvd_antisymm
        · apply Int.dvd_gcd
          · exact Int.gcd_dvd_right (-r) (f M)
          · rw [hdiv]
            have h1 : (Int.gcd (-r) (f M) : ℤ) ∣ f M := Int.gcd_dvd_right (-r) (f M)
            have h2 : (Int.gcd (-r) (f M) : ℤ) ∣ r := dvd_neg.mp (Int.gcd_dvd_left (-r) (f M))
            exact dvd_add (dvd_mul_of_dvd_left h1 q) h2
        · apply Int.dvd_gcd
          · have hr_eq : -r = f M * q - g M := by linarith
            rw [hr_eq]
            have h1 : (Int.gcd (f M) (g M) : ℤ) ∣ f M := Int.gcd_dvd_left (f M) (g M)
            have h2 : (Int.gcd (f M) (g M) : ℤ) ∣ g M := Int.gcd_dvd_right (f M) (g M)
            exact dvd_sub (dvd_mul_of_dvd_left h1 q) h2
          · exact Int.gcd_dvd_left (f M) (g M)
      exact hgcd_eq

private lemma paramodular_entry_int {N : ℕ} (hN : 0 < N)
    {M : Matrix.GeneralLinearGroup (Fin 4) ℝ} (hM : M ∈ paramodularSet N) :
    ∃ (b f j n : ℤ),
      M.val 0 1 = b * N ∧ M.val 1 1 = f ∧ M.val 2 1 = j * N ∧ M.val 3 1 = n * N ∧
      Int.gcd (Int.gcd b j) (Int.gcd f n) = 1 ∧
      Nat.Coprime (Int.gcd f n) N := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rcases hM with ⟨hs, a, b, c, d, e, f, g, h, i, j, k, l, m, n, p, q, hm⟩
  refine ⟨b, f, j, n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hm]
  · simp [hm]
  · simp [hm]
  · simp [hm]
  all_goals
    have hmul : (M⁻¹).val * M.val = 1 := by exact congr_arg Units.val (inv_mul_cancel M)
    have h11 : ((M⁻¹).val * M.val) 1 1 = 1 := by rw [hmul]; simp
    rw [inv_entry_formula hs, hm] at h11
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h11
    have h11R : ((l * (N : ℤ) * b + q * f - d * (N : ℤ) * j - h * n : ℤ) : ℝ) = 1 := by
      push_cast; field_simp [hNne] at h11; linarith
    have h11Z : l * (N : ℤ) * b + q * f - d * (N : ℤ) * j - h * n = 1 := by
      exact_mod_cast h11R
  · set u : ℕ := Nat.gcd (Int.gcd b j) (Int.gcd f n)
    have hdb : (u : ℤ) ∣ b := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) (Int.gcd_dvd_left b j)
    have hdj : (u : ℤ) ∣ j := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) (Int.gcd_dvd_right b j)
    have hdf : (u : ℤ) ∣ f := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) (Int.gcd_dvd_left f n)
    have hdn : (u : ℤ) ∣ n := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) (Int.gcd_dvd_right f n)
    have hd1 : (u : ℤ) ∣ 1 := by
      rw [← h11Z]
      exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right hdb _) (dvd_mul_of_dvd_right hdf _))
        (dvd_mul_of_dvd_right hdj _)) (dvd_mul_of_dvd_right hdn _)
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd1)
  · rw [Nat.Coprime]
    set u : ℕ := Nat.gcd (Int.gcd f n) N
    have hdN : (u : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hdf : (u : ℤ) ∣ f := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) (Int.gcd_dvd_left f n)
    have hdn : (u : ℤ) ∣ n := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) (Int.gcd_dvd_right f n)
    have hd1 : (u : ℤ) ∣ 1 := by
      rw [← h11Z]
      exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdN l) b)
        (dvd_mul_of_dvd_right hdf q))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdN d) j)) (dvd_mul_of_dvd_right hdn h)
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd1)

private noncomputable def col2B (N : ℕ) (M : Matrix.GeneralLinearGroup (Fin 4) ℝ) : ℤ :=
  ⌊M.val 0 1 / (N : ℝ)⌋

private noncomputable def col2F (M : Matrix.GeneralLinearGroup (Fin 4) ℝ) : ℤ :=
  ⌊M.val 1 1⌋

private noncomputable def col2J (N : ℕ) (M : Matrix.GeneralLinearGroup (Fin 4) ℝ) : ℤ :=
  ⌊M.val 2 1 / (N : ℝ)⌋

private noncomputable def col2N (N : ℕ) (M : Matrix.GeneralLinearGroup (Fin 4) ℝ) : ℤ :=
  ⌊M.val 3 1 / (N : ℝ)⌋

private noncomputable def col0A (M : Matrix.GeneralLinearGroup (Fin 4) ℝ) : ℤ := ⌊M.val 0 0⌋
private noncomputable def col0I (M : Matrix.GeneralLinearGroup (Fin 4) ℝ) : ℤ := ⌊M.val 2 0⌋

private lemma floor_mul_div_cancel {N : ℕ} (hN : 0 < N) (x : ℤ) :
    ⌊(x : ℝ) * (N : ℝ) / (N : ℝ)⌋ = x := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [mul_div_cancel_right₀ _ hNne, Int.floor_intCast]

private lemma S1_col_action {N : ℕ} (hN : 0 < N) {M : Matrix.GeneralLinearGroup (Fin 4) ℝ}
    (hM : M ∈ paramodularSet N) :
    col2B N (S1GL * M) = -col2J N M ∧ col2J N (S1GL * M) = col2B N M ∧
    col2F (S1GL * M) = col2F M ∧ col2N N (S1GL * M) = col2N N M := by
  rcases paramodular_entry_int hN hM with ⟨b, f, j, n, hb, hf, hj, hn, _, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [col2B, col2J, Units.val_mul]
    rw [show (S1GL.val * M.val) 0 1 = ((-j : ℤ) : ℝ) * (N : ℝ) by
      simp [S1GL, Matrix.mul_apply, Fin.sum_univ_four, hj]]
    rw [hj, floor_mul_div_cancel hN, floor_mul_div_cancel hN]
  · simp [col2B, col2J, S1GL, Matrix.mul_apply, Fin.sum_univ_four, hb, floor_mul_div_cancel hN]
  · simp [col2F, S1GL, Matrix.mul_apply, Fin.sum_univ_four, hf]
  · simp [col2N, S1GL, Matrix.mul_apply, Fin.sum_univ_four, hn, floor_mul_div_cancel hN]

private lemma T1z_col_action {N : ℕ} (hN : 0 < N) (k : ℤ) {M : Matrix.GeneralLinearGroup (Fin 4) ℝ}
    (hM : M ∈ paramodularSet N) :
    col2B N (T1GL 1 ^ k * M) = col2B N M + k * col2J N M ∧
    col2J N (T1GL 1 ^ k * M) = col2J N M ∧
    col2F (T1GL 1 ^ k * M) = col2F M ∧
    col2N N (T1GL 1 ^ k * M) = col2N N M := by
  rw [T1GL_zpow]
  rcases paramodular_entry_int hN hM with ⟨b, f, j, n, hb, hf, hj, hn, _, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [col2B, col2J, Units.val_mul]
    rw [show ((T1GL k).val * M.val) 0 1 = ((b + k * j : ℤ) : ℝ) * (N : ℝ) by
      simp [T1GL, Matrix.mul_apply, Fin.sum_univ_four, hb, hj]; push_cast; ring]
    rw [hb, hj, floor_mul_div_cancel hN, floor_mul_div_cancel hN, floor_mul_div_cancel hN]
  · simp only [col2J, Units.val_mul]
    rw [show ((T1GL k).val * M.val) 2 1 = M.val 2 1 by
      simp [T1GL, Matrix.mul_apply, Fin.sum_univ_four]]
  · simp only [col2F, Units.val_mul]
    rw [show ((T1GL k).val * M.val) 1 1 = M.val 1 1 by
      simp [T1GL, Matrix.mul_apply, Fin.sum_univ_four]]
  · simp only [col2N, Units.val_mul]
    rw [show ((T1GL k).val * M.val) 3 1 = M.val 3 1 by
      simp [T1GL, Matrix.mul_apply, Fin.sum_univ_four]]

private lemma S2_col_action {N : ℕ} (hN : 0 < N) {M : Matrix.GeneralLinearGroup (Fin 4) ℝ}
    (hM : M ∈ paramodularSet N) :
    col2F (S2GL N hN * M) = -col2N N M ∧ col2N N (S2GL N hN * M) = col2F M ∧
    col2B N (S2GL N hN * M) = col2B N M ∧ col2J N (S2GL N hN * M) = col2J N M := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rcases paramodular_entry_int hN hM with ⟨b, f, j, n, hb, hf, hj, hn, _, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [col2F, col2N, Units.val_mul, S2GL_val hN]
    rw [show (!![(1 : ℝ), 0, 0, 0; 0, 0, 0, -(N : ℝ)⁻¹; 0, 0, 1, 0; 0, (N : ℝ), 0, 0] * M.val) 1 1 =
          ((-n : ℤ) : ℝ) by
      simp [Matrix.mul_apply, Fin.sum_univ_four, hn]; field_simp [hNne]]
    rw [hn, Int.floor_intCast, floor_mul_div_cancel hN]
  · simp only [col2F, col2N, Units.val_mul, S2GL_val hN]
    rw [show (!![(1 : ℝ), 0, 0, 0; 0, 0, 0, -(N : ℝ)⁻¹; 0, 0, 1, 0; 0, (N : ℝ), 0, 0] * M.val) 3 1 =
          (f : ℝ) * (N : ℝ) by
      simp [Matrix.mul_apply, Fin.sum_univ_four, hf]; ring]
    rw [hf, Int.floor_intCast, floor_mul_div_cancel hN]
  · simp only [col2B, Units.val_mul, S2GL_val hN]
    rw [show (!![(1 : ℝ), 0, 0, 0; 0, 0, 0, -(N : ℝ)⁻¹; 0, 0, 1, 0; 0, (N : ℝ), 0, 0] * M.val) 0 1 =
          M.val 0 1 by simp [Matrix.mul_apply, Fin.sum_univ_four]]
  · simp only [col2J, Units.val_mul, S2GL_val hN]
    rw [show (!![(1 : ℝ), 0, 0, 0; 0, 0, 0, -(N : ℝ)⁻¹; 0, 0, 1, 0; 0, (N : ℝ), 0, 0] * M.val) 2 1 =
          M.val 2 1 by simp [Matrix.mul_apply, Fin.sum_univ_four]]

private lemma T2z_col_action {N : ℕ} (hN : 0 < N) (k : ℤ) {M : Matrix.GeneralLinearGroup (Fin 4) ℝ}
    (hM : M ∈ paramodularSet N) :
    col2F (T2GL N hN 1 ^ k * M) = col2F M + k * col2N N M ∧
    col2N N (T2GL N hN 1 ^ k * M) = col2N N M ∧
    col2B N (T2GL N hN 1 ^ k * M) = col2B N M ∧
    col2J N (T2GL N hN 1 ^ k * M) = col2J N M := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [T2GL_zpow hN]
  rcases paramodular_entry_int hN hM with ⟨b, f, j, n, hb, hf, hj, hn, _, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [col2F, col2N, Units.val_mul, T2GL_val hN]
    rw [show (!![(1 : ℝ), 0, 0, 0; 0, 1, 0, (k : ℝ) / (N : ℝ); 0, 0, 1, 0; 0, 0, 0, 1] * M.val) 1 1 =
          ((f + k * n : ℤ) : ℝ) by
      simp [Matrix.mul_apply, Fin.sum_univ_four, hf, hn]; field_simp [hNne]]
    rw [hf, hn, Int.floor_intCast, Int.floor_intCast, floor_mul_div_cancel hN]
  · simp only [col2N, Units.val_mul, T2GL_val hN]
    rw [show (!![(1 : ℝ), 0, 0, 0; 0, 1, 0, (k : ℝ) / (N : ℝ); 0, 0, 1, 0; 0, 0, 0, 1] * M.val) 3 1 =
          M.val 3 1 by simp [Matrix.mul_apply, Fin.sum_univ_four]]
  · simp only [col2B, Units.val_mul, T2GL_val hN]
    rw [show (!![(1 : ℝ), 0, 0, 0; 0, 1, 0, (k : ℝ) / (N : ℝ); 0, 0, 1, 0; 0, 0, 0, 1] * M.val) 0 1 =
          M.val 0 1 by simp [Matrix.mul_apply, Fin.sum_univ_four]]
  · simp only [col2J, Units.val_mul, T2GL_val hN]
    rw [show (!![(1 : ℝ), 0, 0, 0; 0, 1, 0, (k : ℝ) / (N : ℝ); 0, 0, 1, 0; 0, 0, 0, 1] * M.val) 2 1 =
          M.val 2 1 by simp [Matrix.mul_apply, Fin.sum_univ_four]]

private lemma row3_eq_e3_of_col1_eq_e1 {M : Matrix.GeneralLinearGroup (Fin 4) ℝ}
    (hS : IsSymplectic4 M.val)
    (h01 : M.val 0 1 = 0) (h11 : M.val 1 1 = 1) (h21 : M.val 2 1 = 0) (h31 : M.val 3 1 = 0) :
    M.val 3 0 = 0 ∧ M.val 3 1 = 0 ∧ M.val 3 2 = 0 ∧ M.val 3 3 = 1 := by
  have hcol : ∀ j : Fin 4, (M.valᵀ * J4 * M.val) 1 j = J4 1 j := fun j => by rw [hS]
  have h0 := hcol 0; have h2 := hcol 2; have h3 := hcol 3
  simp [Matrix.mul_apply, Fin.sum_univ_four, J4, h01, h11, h21, h31] at h0 h2 h3
  exact ⟨by linarith, h31, by linarith, by linarith⟩

private lemma reduce_to_one {N : ℕ} (hN : 0 < N)
    {M : Matrix.GeneralLinearGroup (Fin 4) ℝ} (hM : M ∈ paramodularSet N) :
    M ∈ Subgroup.closure (parabolicGenSet N) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  let H := Subgroup.closure (parabolicGenSet N)
  let L : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℝ) := H ⊓ paramodularSubgroup N hN
  have hS1L : S1GL ∈ L := ⟨S1_mem_H N, S1_mem_K N⟩
  have hT1L : T1GL 1 ∈ L := ⟨T1_mem_H N 1, T1_mem_K N 1⟩
  have hE1L : E1GL 1 ∈ L := ⟨E1_mem_H N 1, E1_mem_K N 1⟩
  have hE2L : E2GL 1 ∈ L := ⟨E2_mem_H N 1, E2_mem_K N 1⟩
  have hS2L : S2GL N hN ∈ L :=
    ⟨H.mul_mem (H.mul_mem (VN_mem_H N hN) (S1_mem_H N)) (H.inv_mem (VN_mem_H N hN)),
     vn_conj_mem_paramodular hN (S1_mem_K N)⟩
  have hT2L : T2GL N hN 1 ∈ L :=
    ⟨H.mul_mem (H.mul_mem (VN_mem_H N hN) (T1_mem_H N 1)) (H.inv_mem (VN_mem_H N hN)),
     vn_conj_mem_paramodular hN (T1_mem_K N 1)⟩
  -- Step 1: reduce (col2B, col2J) to (0, d1)
  rcases gcd_pair_reduce L S1GL (T1GL 1) hS1L hT1L (fun X => X ∈ paramodularSet N)
    (fun X hX => mul_mem_paramodular hN (S1_mem_K N) hX)
    (fun k X hX => by rw [T1GL_zpow]; exact mul_mem_paramodular hN (T1_mem_K N k) hX)
    (col2B N) (col2J N)
    (fun X hX => (S1_col_action hN hX).1)
    (fun X hX => (S1_col_action hN hX).2.1)
    (fun k X hX => (T1z_col_action hN k hX).1)
    (fun k X hX => (T1z_col_action hN k hX).2.1)
    (col2B N M).natAbs M hM rfl with ⟨h1, hh1L, hM1K, hb1, hj1⟩
  set M1 := h1 * M
  set d1 : ℤ := col2J N M1
  -- Step 2: reduce (col2F, col2N) to (0, d2) keeping col2B = 0, col2J = d1
  rcases gcd_pair_reduce L (S2GL N hN) (T2GL N hN 1) hS2L hT2L
    (fun X => X ∈ paramodularSet N ∧ col2B N X = 0 ∧ col2J N X = d1)
    (fun X ⟨hX, hb, hj⟩ => ⟨mul_mem_paramodular hN hS2L.2 hX,
      by rw [(S2_col_action hN hX).2.2.1, hb], by rw [(S2_col_action hN hX).2.2.2, hj]⟩)
    (fun k X ⟨hX, hb, hj⟩ => ⟨mul_mem_paramodular hN (by exact (L.zpow_mem hT2L k).2) hX,
      by rw [(T2z_col_action hN k hX).2.2.1, hb], by rw [(T2z_col_action hN k hX).2.2.2, hj]⟩)
    col2F (col2N N)
    (fun X ⟨hX, _, _⟩ => (S2_col_action hN hX).1)
    (fun X ⟨hX, _, _⟩ => (S2_col_action hN hX).2.1)
    (fun k X ⟨hX, _, _⟩ => (T2z_col_action hN k hX).1)
    (fun k X ⟨hX, _, _⟩ => (T2z_col_action hN k hX).2.1)
    (col2F M1).natAbs M1 ⟨hM1K, hb1, rfl⟩ rfl with ⟨h2, hh2L, ⟨hM2K, hb2, hj2⟩, hf2, _⟩
  set M2 := h2 * M1
  set d2 : ℤ := col2N N M2
  -- Extract exact col2 of M2 and coprimality
  have hM2_col : M2.val 0 1 = 0 ∧ M2.val 1 1 = 0 ∧
      M2.val 2 1 = (d1 : ℝ) * (N : ℝ) ∧ M2.val 3 1 = (d2 : ℝ) * (N : ℝ) := by
    rcases paramodular_entry_int hN hM2K with ⟨b, f, j, n, hb, hf, hj, hn, _, _⟩
    have hb0 : b = 0 := by have := hb2; simp [col2B, hb, floor_mul_div_cancel hN] at this; exact this
    have hf0 : f = 0 := by have := hf2; simp [col2F, hf] at this; exact this
    have hjd : j = d1 := by have := hj2; simp [col2J, hj, floor_mul_div_cancel hN] at this; exact this
    have hnd : n = d2 := by simp [d2, col2N, hn, floor_mul_div_cancel hN]
    exact ⟨by simp [hb, hb0], by simp [hf, hf0], by simp [hj, hjd], by simp [hn, hnd]⟩
  have hcop : Int.gcd (d1 * (N : ℤ)) d2 = 1 := by
    rcases paramodular_entry_int hN hM2K with ⟨b, f, j, n, hb, hf, hj, hn, hg1, hgN⟩
    have hb0 : b = 0 := by
      have : (b : ℝ) * (N : ℝ) = 0 := by linarith [hb, hM2_col.1]
      exact_mod_cast (mul_eq_zero.mp this).resolve_right (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))
    have hf0 : f = 0 := by exact_mod_cast (by linarith [hf, hM2_col.2.1] : (f : ℝ) = 0)
    have hjd : j = d1 := by
      have : (j : ℝ) * (N : ℝ) = (d1 : ℝ) * (N : ℝ) := by linarith [hj, hM2_col.2.2.1]
      exact_mod_cast mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)) this
    have hnd : n = d2 := by
      have : (n : ℝ) * (N : ℝ) = (d2 : ℝ) * (N : ℝ) := by linarith [hn, hM2_col.2.2.2]
      exact_mod_cast mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)) this
    subst hb0; subst hf0; subst hjd; subst hnd
    have hc1 : Nat.Coprime d1.natAbs d2.natAbs := by
      simpa [Int.gcd, Nat.Coprime, Int.natAbs_natCast, Int.natAbs_abs] using hg1
    have hcN : Nat.Coprime N d2.natAbs := by
      simpa [Int.gcd, Nat.Coprime, Nat.gcd_comm] using hgN
    have hc_prod : Nat.Coprime (d1.natAbs * N) d2.natAbs := hc1.mul_left hcN
    simpa [Int.gcd, Int.natAbs_mul] using hc_prod
  -- Step 3: M3 = E1 * M2 has col2 = (d2*N, d1*N, d1*N, d2*N)
  set M3 := E1GL 1 * M2
  have hM3K : M3 ∈ paramodularSet N := mul_mem_paramodular hN (E1_mem_K N 1) hM2K
  have hM3_b : col2B N M3 = d2 := by
    simp only [col2B, M3, Units.val_mul]
    rw [show ((E1GL 1).val * M2.val) 0 1 = (d2 : ℝ) * (N : ℝ) by
      simp [E1GL, Matrix.mul_apply, Fin.sum_univ_four, hM2_col.1, hM2_col.2.2.2]]
    exact floor_mul_div_cancel hN d2
  have hM3_f : col2F M3 = d1 * (N : ℤ) := by
    simp only [col2F, M3, Units.val_mul]
    rw [show ((E1GL 1).val * M2.val) 1 1 = ((d1 * (N : ℤ) : ℤ) : ℝ) by
      simp [E1GL, Matrix.mul_apply, Fin.sum_univ_four, hM2_col.2.1, hM2_col.2.2.1]]
    exact Int.floor_intCast _
  have hM3_j : col2J N M3 = d1 := by
    simp only [col2J, M3, Units.val_mul]
    rw [show ((E1GL 1).val * M2.val) 2 1 = (d1 : ℝ) * (N : ℝ) by
      simp [E1GL, Matrix.mul_apply, Fin.sum_univ_four, hM2_col.2.2.1]]
    exact floor_mul_div_cancel hN d1
  have hM3_n : col2N N M3 = d2 := by
    simp only [col2N, M3, Units.val_mul]
    rw [show ((E1GL 1).val * M2.val) 3 1 = (d2 : ℝ) * (N : ℝ) by
      simp [E1GL, Matrix.mul_apply, Fin.sum_univ_four, hM2_col.2.2.2]]
    exact floor_mul_div_cancel hN d2
  -- Step 4: reduce (col2F, col2N) of M3 to (0, 1) keeping col2B = d2, col2J = d1
  rcases gcd_pair_reduce L (S2GL N hN) (T2GL N hN 1) hS2L hT2L
    (fun X => X ∈ paramodularSet N ∧ col2B N X = d2 ∧ col2J N X = d1)
    (fun X ⟨hX, hb, hj⟩ => ⟨mul_mem_paramodular hN hS2L.2 hX,
      by rw [(S2_col_action hN hX).2.2.1, hb], by rw [(S2_col_action hN hX).2.2.2, hj]⟩)
    (fun k X ⟨hX, hb, hj⟩ => ⟨mul_mem_paramodular hN (L.zpow_mem hT2L k).2 hX,
      by rw [(T2z_col_action hN k hX).2.2.1, hb], by rw [(T2z_col_action hN k hX).2.2.2, hj]⟩)
    col2F (col2N N)
    (fun X ⟨hX, _, _⟩ => (S2_col_action hN hX).1)
    (fun X ⟨hX, _, _⟩ => (S2_col_action hN hX).2.1)
    (fun k X ⟨hX, _, _⟩ => (T2z_col_action hN k hX).1)
    (fun k X ⟨hX, _, _⟩ => (T2z_col_action hN k hX).2.1)
    (col2F M3).natAbs M3 ⟨hM3K, hM3_b, hM3_j⟩ rfl with ⟨h4, hh4L, ⟨hM4K, hb4, hj4⟩, hf4, hn4⟩
  set M4 := h4 * M3
  have hn4_one : col2N N M4 = 1 := by
    rw [hn4, hM3_f, hM3_n, hcop]; norm_num
  have hM4_col : M4.val 0 1 = (d2 : ℝ) * (N : ℝ) ∧ M4.val 1 1 = 0 ∧
      M4.val 2 1 = (d1 : ℝ) * (N : ℝ) ∧ M4.val 3 1 = (N : ℝ) := by
    rcases paramodular_entry_int hN hM4K with ⟨b, f, j, n, hb, hf, hj, hn, _, _⟩
    have hbd : b = d2 := by have := hb4; simp [col2B, hb, floor_mul_div_cancel hN] at this; exact this
    have hf0 : f = 0 := by have := hf4; simp [col2F, hf] at this; exact this
    have hjd : j = d1 := by have := hj4; simp [col2J, hj, floor_mul_div_cancel hN] at this; exact this
    have hn1 : n = 1 := by have := hn4_one; simp [col2N, hn, floor_mul_div_cancel hN] at this; exact this
    exact ⟨by simp [hb, hbd], by simp [hf, hf0], by simp [hj, hjd], by simp [hn, hn1]⟩
  -- Step 5-8: apply S2⁻¹ * T2^(-d1*d2*N) * E1^(-d2) * E2^(d1) to send col2 to (0, 1, 0, 0)
  let h5 := (S2GL N hN)⁻¹ * T2GL N hN (-(d1 * d2 * (N : ℤ))) * E1GL (-d2) * E2GL d1
  have hh5L : h5 ∈ L := by
    apply L.mul_mem
    · apply L.mul_mem
      · apply L.mul_mem (L.inv_mem hS2L)
        rw [← T2GL_zpow hN]; exact L.zpow_mem hT2L _
      · rw [← E1GL_zpow]; exact L.zpow_mem hE1L _
    · rw [← E2GL_zpow]; exact L.zpow_mem hE2L _
  set M8 := h5 * M4
  have hM8K : M8 ∈ paramodularSet N := mul_mem_paramodular hN hh5L.2 hM4K
  have hM8_col1 : M8.val 0 1 = 0 ∧ M8.val 1 1 = 1 ∧ M8.val 2 1 = 0 ∧ M8.val 3 1 = 0 := by
    have hM5 : ((E2GL d1).val * M4.val) 0 1 = (d2 : ℝ) * (N : ℝ) ∧
               ((E2GL d1).val * M4.val) 1 1 = (d1 : ℝ) * (d2 : ℝ) * (N : ℝ) ∧
               ((E2GL d1).val * M4.val) 2 1 = 0 ∧
               ((E2GL d1).val * M4.val) 3 1 = (N : ℝ) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_four]; simp [E2GL, hM4_col.1, hM4_col.2.1, hM4_col.2.2.1, hM4_col.2.2.2]; try ring)
    have hM6 : ((E1GL (-d2)).val * ((E2GL d1).val * M4.val)) 0 1 = 0 ∧
               ((E1GL (-d2)).val * ((E2GL d1).val * M4.val)) 1 1 = (d1 : ℝ) * (d2 : ℝ) * (N : ℝ) ∧
               ((E1GL (-d2)).val * ((E2GL d1).val * M4.val)) 2 1 = 0 ∧
               ((E1GL (-d2)).val * ((E2GL d1).val * M4.val)) 3 1 = (N : ℝ) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_four]; simp [E1GL, hM5.1, hM5.2.1, hM5.2.2.1, hM5.2.2.2])
    have hM7 : ((T2GL N hN (-(d1 * d2 * (N : ℤ)))).val *
                  ((E1GL (-d2)).val * ((E2GL d1).val * M4.val))) 0 1 = 0 ∧
               ((T2GL N hN (-(d1 * d2 * (N : ℤ)))).val *
                  ((E1GL (-d2)).val * ((E2GL d1).val * M4.val))) 1 1 = 0 ∧
               ((T2GL N hN (-(d1 * d2 * (N : ℤ)))).val *
                  ((E1GL (-d2)).val * ((E2GL d1).val * M4.val))) 2 1 = 0 ∧
               ((T2GL N hN (-(d1 * d2 * (N : ℤ)))).val *
                  ((E1GL (-d2)).val * ((E2GL d1).val * M4.val))) 3 1 = (N : ℝ) := by
      rw [T2GL_val hN]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_four]; simp [hM6.1, hM6.2.1, hM6.2.2.1, hM6.2.2.2]; try (field_simp [hNne]; ring))
    have heq : M8.val = ((S2GL N hN)⁻¹).val *
        ((T2GL N hN (-(d1 * d2 * (N : ℤ)))).val *
          ((E1GL (-d2)).val * ((E2GL d1).val * M4.val))) := by
      simp [M8, h5, mul_assoc]
    rw [heq, S2GL_inv_val hN]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_four]; simp [hM7.1, hM7.2.1, hM7.2.2.1, hM7.2.2.2, hNne])
  -- Step 9: row 3 is (0,0,0,1); reduce (col0A, col0I) to (1, 0) using (S1, T1)
  have hQ_pres_S1 : ∀ X, (X ∈ paramodularSet N ∧
      X.val 0 1 = 0 ∧ X.val 1 1 = 1 ∧ X.val 2 1 = 0 ∧ X.val 3 1 = 0) →
      (S1GL * X ∈ paramodularSet N ∧
      (S1GL * X).val 0 1 = 0 ∧ (S1GL * X).val 1 1 = 1 ∧
      (S1GL * X).val 2 1 = 0 ∧ (S1GL * X).val 3 1 = 0) := by
    intro X ⟨hX, h0, h1, h2, h3⟩
    exact ⟨mul_mem_paramodular hN (S1_mem_K N) hX, by
      simp [S1GL, Matrix.mul_apply, Fin.sum_univ_four, h0, h1, h2, h3]⟩
  have hQ_pres_T1 : ∀ k : ℤ, ∀ X, (X ∈ paramodularSet N ∧
      X.val 0 1 = 0 ∧ X.val 1 1 = 1 ∧ X.val 2 1 = 0 ∧ X.val 3 1 = 0) →
      (T1GL 1 ^ k * X ∈ paramodularSet N ∧
      (T1GL 1 ^ k * X).val 0 1 = 0 ∧ (T1GL 1 ^ k * X).val 1 1 = 1 ∧
      (T1GL 1 ^ k * X).val 2 1 = 0 ∧ (T1GL 1 ^ k * X).val 3 1 = 0) := by
    intro k X ⟨hX, h0, h1, h2, h3⟩
    rw [T1GL_zpow]
    exact ⟨mul_mem_paramodular hN (T1_mem_K N k) hX, by
      simp [T1GL, Matrix.mul_apply, Fin.sum_univ_four, h0, h1, h2, h3]⟩
  have hS1_col0 : ∀ X, X ∈ paramodularSet N →
      col0A (S1GL * X) = -col0I X ∧ col0I (S1GL * X) = col0A X := by
    intro X ⟨_, a, b, c, d, e, f, g, h, i, j, k, l, m, n, p, q, hm⟩
    simp [col0A, col0I, S1GL, Matrix.mul_apply, Fin.sum_univ_four, hm, ← Int.cast_neg, Int.floor_intCast]
  have hT1_col0 : ∀ (r : ℤ) X, X ∈ paramodularSet N →
      col0A (T1GL 1 ^ r * X) = col0A X + r * col0I X ∧ col0I (T1GL 1 ^ r * X) = col0I X := by
    intro r X ⟨_, a, b, c, d, e, f, g, h, i, j, k, l, m, n, p, q, hm⟩
    rw [T1GL_zpow]
    constructor
    · simp only [col0A, col0I, Units.val_mul]
      rw [show ((T1GL r).val * X.val) 0 0 = ((a + r * i : ℤ) : ℝ) by
        simp [T1GL, Matrix.mul_apply, Fin.sum_univ_four, hm]]
      rw [hm]; simp [← Int.cast_mul, Int.floor_intCast]
    · simp [col0I, T1GL, Matrix.mul_apply, Fin.sum_univ_four, hm]
  -- Step 9: reduce (col0A, col0I) to (0, 1) using (S1, T1) keeping col1 = e1
  rcases gcd_pair_reduce L S1GL (T1GL 1) hS1L hT1L
    (fun X => X ∈ paramodularSet N ∧
      X.val 0 1 = 0 ∧ X.val 1 1 = 1 ∧ X.val 2 1 = 0 ∧ X.val 3 1 = 0)
    hQ_pres_S1 hQ_pres_T1
    col0A col0I
    (fun X hX => (hS1_col0 X hX.1).1)
    (fun X hX => (hS1_col0 X hX.1).2)
    (fun r X hX => (hT1_col0 r X hX.1).1)
    (fun r X hX => (hT1_col0 r X hX.1).2)
    (col0A M8).natAbs M8 ⟨hM8K, hM8_col1⟩ rfl with ⟨h9, hh9L, ⟨hM9K, hM9_col1⟩, ha9, hi9⟩
  -- Coprimality of col0A M8 and col0I M8 (from row3 = e3 and (M8ᵀ J4 M8) 0 2 = 1)
  have hcop0 : Int.gcd (col0A M8) (col0I M8) = 1 := by
    have hr3 := row3_eq_e3_of_col1_eq_e1 hM8K.1 hM8_col1.1 hM8_col1.2.1 hM8_col1.2.2.1 hM8_col1.2.2.2
    rcases hM8K with ⟨hs, a, b, c, d, e, f, g, h, i, j, k, l, m, n, p, q, hm⟩
    have hm0 : col0A M8 = a := by simp [col0A, hm]
    have hm2 : col0I M8 = i := by simp [col0I, hm]
    have h02 : (M8.valᵀ * J4 * M8.val) 0 2 = J4 0 2 := by rw [hs]
    have h30 : M8.val 3 0 = 0 := hr3.1
    have h32 : M8.val 3 2 = 0 := hr3.2.2.1
    simp [Matrix.mul_apply, Fin.sum_univ_four, J4, h30, h32] at h02
    simp [hm] at h02
    have hdetZ : a * k - c * i = 1 := by exact_mod_cast (by linarith : (a : ℝ) * k - c * i = 1)
    rw [hm0, hm2]
    set u : ℕ := Int.gcd a i
    have hda : (u : ℤ) ∣ a := Int.gcd_dvd_left a i
    have hdi : (u : ℤ) ∣ i := Int.gcd_dvd_right a i
    have hd1 : (u : ℤ) ∣ 1 := by
      rw [← hdetZ]
      exact dvd_sub (dvd_mul_of_dvd_left hda k) (dvd_mul_of_dvd_right hdi c)
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd1)
  -- Apply S1⁻¹ to map (a, i) = (0, 1) to (1, 0)
  set M9 := S1GL⁻¹ * (h9 * M8)
  have hM9K' : M9 ∈ paramodularSet N := mul_mem_paramodular hN (inv_mem_paramodular (S1_mem_K N)) hM9K
  have hM9_col1' : M9.val 0 1 = 0 ∧ M9.val 1 1 = 1 ∧ M9.val 2 1 = 0 ∧ M9.val 3 1 = 0 := by
    change (S1GL⁻¹.val * (h9 * M8).val) 0 1 = 0 ∧
           (S1GL⁻¹.val * (h9 * M8).val) 1 1 = 1 ∧
           (S1GL⁻¹.val * (h9 * M8).val) 2 1 = 0 ∧
           (S1GL⁻¹.val * (h9 * M8).val) 3 1 = 0
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_four];
       simp [S1GL];
       first | exact hM9_col1.1 | exact hM9_col1.2.1 | exact hM9_col1.2.2.1 | exact hM9_col1.2.2.2 | (rw [hM9_col1.1]; simp))
  have hM9_r3 := row3_eq_e3_of_col1_eq_e1 hM9K'.1 hM9_col1'.1 hM9_col1'.2.1 hM9_col1'.2.2.1 hM9_col1'.2.2.2
  have hM9_a : M9.val 0 0 = 1 := by
    have h1 : col0I (h9 * M8) = 1 := by rw [hi9, hcop0]; norm_num
    rcases hM9K with ⟨_, a, b, c, d, e, f, g, h, i, j, k, l, m, n, p, q, hm⟩
    have hi1 : i = 1 := by simp [col0I, hm] at h1; exact h1
    change (S1GL⁻¹.val * (h9 * M8).val) 0 0 = 1
    simp [S1GL, hm, Matrix.mul_apply, Fin.sum_univ_four, hi1]
  have hM9_i : M9.val 2 0 = 0 := by
    rcases hM9K with ⟨_, a, b, c, d, e, f, g, h, i, j, k, l, m, n, p, q, hm⟩
    have ha0 : a = 0 := by simp [col0A, hm] at ha9; exact ha9
    change (S1GL⁻¹.val * (h9 * M8).val) 2 0 = 0
    simp [S1GL, hm, Matrix.mul_apply, Fin.sum_univ_four, ha0]
  -- Extract remaining entries of M9 and cancel c, d, e, h'
  rcases hM9K' with ⟨hs9, a, b, c, d, e, f, g, h, i, j, k, l, m, n, p, q, hm9⟩
  have ha1 : (a : ℝ) = 1 := by simpa [hm9] using hM9_a
  have hi0 : (i : ℝ) = 0 := by simpa [hm9] using hM9_i
  have hb0 : (b : ℝ) * (N : ℝ) = 0 := by simpa [hm9] using hM9_col1'.1
  have hf1 : (f : ℝ) = 1 := by simpa [hm9] using hM9_col1'.2.1
  have hj0 : (j : ℝ) * (N : ℝ) = 0 := by simpa [hm9] using hM9_col1'.2.2.1
  have hn0 : (n : ℝ) * (N : ℝ) = 0 := by simpa [hm9] using hM9_col1'.2.2.2
  have hm0 : (m : ℝ) * (N : ℝ) = 0 := by simpa [hm9] using hM9_r3.1
  have hp0 : (p : ℝ) * (N : ℝ) = 0 := by simpa [hm9] using hM9_r3.2.2.1
  have hq1 : (q : ℝ) = 1 := by simpa [hm9] using hM9_r3.2.2.2
  have hM9_simp : M9.val = !![(1 : ℝ), 0, (c : ℝ), (d : ℝ);
                              (e : ℝ), 1, (g : ℝ), ((h : ℝ) / (N : ℝ));
                              0, 0, (k : ℝ), (l : ℝ);
                              0, 0, 0, 1] := by
    rw [hm9]
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [ha1, hi0, hb0, hf1, hj0, hn0, hm0, hp0, hq1]
  have hs9_eq := hs9
  rw [hM9_simp] at hs9_eq
  have hk1 : (k : ℝ) = 1 := by
    have := congr_fun (congr_fun hs9_eq 0) 2
    simp [J4, Matrix.mul_apply, Fin.sum_univ_four] at this; exact_mod_cast this
  have hle : (l : ℝ) = -(e : ℝ) := by
    have := congr_fun (congr_fun hs9_eq 0) 3
    simp [J4, Matrix.mul_apply, Fin.sum_univ_four] at this; linarith
  have hgd : (g : ℝ) = (d : ℝ) + (c : ℝ) * (e : ℝ) := by
    have := congr_fun (congr_fun hs9_eq 2) 3
    simp [J4, Matrix.mul_apply, Fin.sum_univ_four, hk1, hle] at this; linarith
  let hfin := T2GL N hN (-(h + g * e * (N : ℤ))) * E2GL (-e) * E1GL (-g) * T1GL (-c)
  have hhfinL : hfin ∈ L := by
    apply L.mul_mem
    · apply L.mul_mem
      · apply L.mul_mem
        · rw [← T2GL_zpow hN]; exact L.zpow_mem hT2L _
        · rw [← E2GL_zpow]; exact L.zpow_mem hE2L _
      · rw [← E1GL_zpow]; exact L.zpow_mem hE1L _
    · rw [← T1GL_zpow]; exact L.zpow_mem hT1L _
  have hprod_one : hfin * M9 = 1 := by
    ext r s
    change (hfin.val * M9.val) r s = (1 : Matrix (Fin 4) (Fin 4) ℝ) r s
    rw [hM9_simp]
    simp only [hfin, Units.val_mul, T2GL_val hN, E2GL, E1GL, T1GL]
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, hk1, hle, hgd] <;>
      try (field_simp [hNne]; push_cast; ring)
  have htot : (hfin * S1GL⁻¹ * h9 * h5 * h4 * E1GL 1 * h2 * h1) * M = 1 := by
    have : hfin * S1GL⁻¹ * h9 * h5 * h4 * E1GL 1 * h2 * h1 * M = hfin * M9 := by
      simp [M9, M8, M4, M3, M2, M1, mul_assoc]
    rw [this, hprod_one]
  have htotL : hfin * S1GL⁻¹ * h9 * h5 * h4 * E1GL 1 * h2 * h1 ∈ L := by
    exact L.mul_mem (L.mul_mem (L.mul_mem (L.mul_mem (L.mul_mem (L.mul_mem
      (L.mul_mem hhfinL (L.inv_mem hS1L)) hh9L) hh5L) hh4L) hE1L) hh2L) hh1L
  have hML : M ∈ L := by
    have : M = (hfin * S1GL⁻¹ * h9 * h5 * h4 * E1GL 1 * h2 * h1)⁻¹ :=
      (inv_eq_of_mul_eq_one_right htot).symm
    rw [this]; exact L.inv_mem htotL
  exact hML.1

theorem OMA.solution : type_of% @OMA.S_mo_353812.main := by
  intro N hN
  refine ⟨one_mem_paramodular N,
    fun M₁ h₁ M₂ h₂ => mul_mem_paramodular hN h₁ h₂,
    fun M hM => inv_mem_paramodular hM,
    makeVN N hN, rfl, atkinLehnerMat_symplectic N hN, atkinLehnerMat_sq N hN,
    fun M hM => vn_conj_mem_paramodular hN hM, ?_⟩
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro M hM
    rcases hM with hK | rfl
    · exact reduce_to_one hN hK
    · exact VN_mem_H N hN
  · rw [Subgroup.closure_le]
    intro M hM
    rcases hM with hSL | hE1 | hE2 | hV
    · exact Subgroup.subset_closure (Or.inl (sl2_mem_K hSL))
    · have : M = E1GL 1 := by ext i j; rw [hE1]; simp [E1GL, heisenberg1Mat]
      rw [this]; exact Subgroup.subset_closure (Or.inl (E1_mem_K N 1))
    · have : M = E2GL 1 := by ext i j; rw [hE2]; simp [E2GL, heisenberg2Mat]
      rw [this]; exact Subgroup.subset_closure (Or.inl (E2_mem_K N 1))
    · have : M = makeVN N hN := by ext i j; rw [hV]; rfl
      rw [this]; exact Subgroup.subset_closure (Or.inr rfl)
