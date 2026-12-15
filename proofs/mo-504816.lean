import OMAStatements.S_mo_504816

open OMA.S_mo_504816 Matrix

namespace OMA.P_mo_504816

set_option maxHeartbeats 8000000 in
lemma gamma_table (v : V) : gamma v =
  !![0, v 3, v 4, 0, v 5, 0, 0, 0;
    v 0, 0, 0, -v 4, 0, -v 5, 0, 0;
    v 1, 0, 0, v 3, 0, 0, -v 5, 0;
    0, -v 1, v 0, 0, 0, 0, 0, v 5;
    v 2, 0, 0, 0, 0, v 3, v 4, 0;
    0, -v 2, 0, 0, v 0, 0, 0, -v 4;
    0, 0, -v 2, 0, v 1, 0, 0, v 3;
    0, 0, 0, v 2, 0, -v 1, v 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gamma, LinearMap.sum_apply, LinearMap.smulRight_apply, Matrix.sum_apply,
      Fin.sum_univ_succ, generator, generatorZ, Matrix.map_apply] <;> rfl

set_option maxHeartbeats 8000000 in
lemma gamma_sq (v : V) : gamma v * gamma v = algebraMap ℝ Mat (Q v) := by
  rw [gamma_table]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Q, _root_.add_apply,
      QuadraticMap.linMulLin_apply, Matrix.algebraMap_matrix_apply] <;> ring

noncomputable def ρ : CliffordAlgebra Q →ₐ[ℝ] Mat := CliffordAlgebra.lift Q ⟨gamma, gamma_sq⟩

lemma ρ_i (v : V) : ρ (CliffordAlgebra.ι Q v) = gamma v :=
  CliffordAlgebra.lift_ι_apply gamma gamma_sq v

lemma ρ_gen (k : Fin 6) : generator k ∈ ρ.range := by
  refine ⟨CliffordAlgebra.ι Q (Pi.single k 1), ?_⟩
  change ρ (CliffordAlgebra.ι Q (Pi.single k 1)) = generator k
  rw [ρ_i]
  simp [gamma, LinearMap.sum_apply, LinearMap.smulRight_apply, Pi.single_apply]

abbrev ZMat := Matrix (Fin 8) (Fin 8) ℤ

def castM : ZMat →+* Mat := (Int.castRingHom ℝ).mapMatrix

lemma cast_gen (k : Fin 6) : castM (generatorZ k) ∈ ρ.range := ρ_gen k

lemma cast_single (i j : Fin 8) : castM (Matrix.single i j 1) = Matrix.single i j 1 := by
  change (Matrix.single i j (1 : ℤ)).map (Int.castRingHom ℝ) = _
  ext a b
  by_cases h : i = a ∧ j = b <;> simp [Matrix.single_apply, Matrix.map_apply, h]

def P (k : Fin 3) : ZMat := generatorZ ⟨k.val+3, by omega⟩ * generatorZ ⟨k.val, by omega⟩

lemma p_mem (k : Fin 3) : castM (P k) ∈ ρ.range := by
  rw [P, map_mul]
  exact mul_mem (cast_gen _) (cast_gen _)

lemma p0 : P 0 = diagonal (fun i => if i.val % 2 = 0 then 1 else 0) := by decide
lemma p1 : P 1 = diagonal (fun i => if i.val / 2 % 2 = 0 then 1 else 0) := by decide
lemma p2 : P 2 = diagonal (fun i => if i.val / 4 % 2 = 0 then 1 else 0) := by decide

lemma vacuum : castM (Matrix.single 0 0 1) ∈ ρ.range := by
  have h : P 0 * P 1 * P 2 = Matrix.single 0 0 1 := by
    rw [p0, p1, p2, diagonal_mul_diagonal, diagonal_mul_diagonal]
    decide
  rw [← h, map_mul, map_mul]
  exact mul_mem (mul_mem (p_mem 0) (p_mem 1)) (p_mem 2)

lemma stepL (i j : Fin 8) (k : Fin 6)
    (h : generatorZ k * Matrix.single i 0 1 = Matrix.single j 0 1)
    (hi : castM (Matrix.single i 0 1) ∈ ρ.range) :
    castM (Matrix.single j 0 1) ∈ ρ.range := by
  rw [← h, map_mul]
  exact mul_mem (cast_gen _) hi

lemma stepR (i j : Fin 8) (k : Fin 6)
    (h : Matrix.single 0 i 1 * generatorZ k = Matrix.single 0 j 1)
    (hi : castM (Matrix.single 0 i 1) ∈ ρ.range) :
    castM (Matrix.single 0 j 1) ∈ ρ.range := by
  rw [← h, map_mul]
  exact mul_mem hi (cast_gen _)

lemma column (i : Fin 8) : castM (Matrix.single i 0 1) ∈ ρ.range := by
  have h0 := vacuum
  have h1 := stepL 0 1 0 (by decide) h0
  have h2 := stepL 0 2 1 (by decide) h0
  have h3 := stepL 2 3 0 (by decide) h2
  have h4 := stepL 0 4 2 (by decide) h0
  have h5 := stepL 4 5 0 (by decide) h4
  have h6 := stepL 4 6 1 (by decide) h4
  have h7 := stepL 6 7 0 (by decide) h6
  fin_cases i <;> assumption

lemma row (i : Fin 8) : castM (Matrix.single 0 i 1) ∈ ρ.range := by
  have h0 := vacuum
  have h1 := stepR 0 1 3 (by decide) h0
  have h2 := stepR 0 2 4 (by decide) h0
  have h3 := stepR 2 3 3 (by decide) h2
  have h4 := stepR 0 4 5 (by decide) h0
  have h5 := stepR 4 5 3 (by decide) h4
  have h6 := stepR 4 6 4 (by decide) h4
  have h7 := stepR 6 7 3 (by decide) h6
  fin_cases i <;> assumption

lemma surj : Function.Surjective ρ := by
  intro A
  change A ∈ ρ.range
  have h (i j : Fin 8) : Matrix.single i j (1 : ℝ) ∈ ρ.range := by
    have hc := column i
    have hr := row j
    rw [cast_single] at hc hr
    simpa using mul_mem hc hr
  rw [matrix_eq_sum_single A]
  apply Subalgebra.sum_mem
  intro i _
  apply Subalgebra.sum_mem
  intro j _
  simpa [Matrix.smul_single] using (ρ.range.smul_mem (h i j) (A i j))

noncomputable def d (i : Fin 8) : ℝ := if i.val = 0 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 6 then 2 else 1/2
noncomputable def e (i : Fin 8) : ℝ := if i.val = 0 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 6 then 1/2 else 2

lemma de (i : Fin 8) : d i * e i = 1 := by
  fin_cases i <;> norm_num [d, e]

noncomputable def U : Matˣ :=
  ⟨diagonal d, diagonal e,
   by
     rw [diagonal_mul_diagonal, diagonal_eq_one]
     funext i
     exact de i,
   by
     rw [diagonal_mul_diagonal, diagonal_eq_one]
     funext i
     rw [mul_comm]
     exact de i⟩

lemma commute (v : V) : gamma v * diagonal d = diagonal e * gamma v := by
  ext i j
  rw [mul_diagonal, diagonal_mul, gamma_table]
  fin_cases i <;> fin_cases j <;> norm_num [d, e] <;> ring

end OMA.P_mo_504816

open OMA.P_mo_504816

theorem OMA.solution : type_of% @OMA.S_mo_504816.main := by
  refine ⟨ρ, U, surj, ρ_i, ?_, ?_, ?_⟩
  · change (diagonal d).det = 1
    rw [det_diagonal]
    norm_num [Fin.prod_univ_succ, d]
  · intro s v
    change gamma v *ᵥ (diagonal d *ᵥ s) = 0 ↔ gamma v *ᵥ s = 0
    rw [mulVec_mulVec, commute, ← mulVec_mulVec]
    constructor
    · intro h
      have hh := congrArg (fun w => diagonal d *ᵥ w) h
      rw [mulVec_mulVec, diagonal_mul_diagonal] at hh
      simpa [de] using hh
    · intro h
      simp [h]
  · intro x hx h
    obtain ⟨w, hw⟩ := lipschitzGroup.conjAct_smul_ι_mem_range_ι hx.1 (Pi.single (0 : Fin 6) 1)
    rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct] at hw
    have hh := congrArg ρ hw
    simp only [ρ_i, map_mul] at hh
    change gamma w = ρ (x : CliffordAlgebra Q) * gamma (Pi.single 0 1) * ρ (↑x⁻¹) at hh
    have he : ρ (↑x⁻¹) * ρ (x : CliffordAlgebra Q) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have hh' := congrArg (fun a => a * (U : Mat)) hh
    rw [← h] at hh'
    simp only [mul_assoc, he, mul_one] at hh'
    rw [h] at hh'
    change gamma w * diagonal d = diagonal d * gamma (Pi.single 0 1) at hh'
    have h1 := congrFun (congrFun hh' (1 : Fin 8)) (0 : Fin 8)
    have h2 := congrFun (congrFun hh' (3 : Fin 8)) (2 : Fin 8)
    simp [mul_diagonal, diagonal_mul, gamma_table, d] at h1 h2
    linarith
