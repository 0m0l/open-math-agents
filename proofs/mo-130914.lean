import OMAStatements.S_mo_130914

open OMA.S_mo_130914
open scoped BigOperators

namespace OMA.P_mo_130914

abbrev V (n : ℕ) := Fin n → ℂ
abbrev C (n : ℕ) := CliffordAlgebra (splitForm n)

noncomputable def E (n : ℕ) : V n →ₗ[ℂ] C n :=
  (CliffordAlgebra.ι (splitForm n)).comp (LinearMap.inl ℂ (V n) (V n))

noncomputable def F (n : ℕ) : V n →ₗ[ℂ] C n :=
  (CliffordAlgebra.ι (splitForm n)).comp (LinearMap.inr ℂ (V n) (V n))

lemma qval {n : ℕ} (x : V n × V n) :
    splitForm n x = ∑ i, x.1 i * x.2 i := by
  simp [splitForm, QuadraticMap.sum_apply, QuadraticMap.linMulLin_apply]

lemma pol {n : ℕ} (x y : V n × V n) :
    QuadraticMap.polar (splitForm n) x y =
      ∑ i, (x.1 i * y.2 i + y.1 i * x.2 i) := by
  simp only [QuadraticMap.polar, qval, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  change (x.1 i + y.1 i) * (x.2 i + y.2 i) - x.1 i * x.2 i -
    y.1 i * y.2 i = _
  ring

lemma comm_three {n : ℕ} (u g v f : V n) :
    (E n u * F n g) * CliffordAlgebra.ι (splitForm n) (v,f) -
      CliffordAlgebra.ι (splitForm n) (v,f) * (E n u * F n g) =
      (∑ i, v i * g i) • E n u - (∑ i, u i * f i) • F n g := by
  let w := CliffordAlgebra.ι (splitForm n) (v,f)
  have h1 : F n g * w + w * F n g =
      algebraMap ℂ (C n) (∑ i, v i * g i) := by
    change CliffordAlgebra.ι (splitForm n) (0,g) * w +
      w * CliffordAlgebra.ι (splitForm n) (0,g) = _
    rw [CliffordAlgebra.ι_mul_ι_add_swap, pol]
    simp
  have h2 : w * E n u + E n u * w =
      algebraMap ℂ (C n) (∑ i, u i * f i) := by
    change w * CliffordAlgebra.ι (splitForm n) (u,0) +
      CliffordAlgebra.ι (splitForm n) (u,0) * w = _
    rw [CliffordAlgebra.ι_mul_ι_add_swap, pol]
    simp
  change E n u * F n g * w - w * (E n u * F n g) = _
  calc
    _ = E n u * (F n g * w + w * F n g) -
        (w * E n u + E n u * w) * F n g := by noncomm_ring
    _ = _ := by
      rw [h1, h2]
      simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

noncomputable def rho (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] C n where
  toFun A := ∑ j, E n (A.col j) * F n (Pi.single j 1)
  map_add' A B := by
    change (∑ j, E n (A.col j + B.col j) * F n (Pi.single j 1)) = _
    simp [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a A := by
    change (∑ j, E n (a • A.col j) * F n (Pi.single j 1)) = _
    simp [map_smul, smul_mul_assoc, Finset.smul_sum]

lemma rho_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    rho n A = ∑ j, E n (A.col j) * F n (Pi.single j 1) := rfl

lemma expand_vec {n : ℕ} (v : V n) :
    (∑ j, v j • Pi.single j (1 : ℂ)) = v := by
  classical
  ext i
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]

lemma act {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v f : V n) :
    rho n A * CliffordAlgebra.ι (splitForm n) (v,f) -
      CliffordAlgebra.ι (splitForm n) (v,f) * rho n A =
      CliffordAlgebra.ι (splitForm n) (A.mulVec v, -(A.transpose.mulVec f)) := by
  rw [rho_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [comm_three]
  have hv (j : Fin n) : (∑ i, v i * (Pi.single j (1 : ℂ) : V n) i) = v j :=
    dotProduct_single_one v j
  simp_rw [hv]
  rw [Finset.sum_sub_distrib]
  have h : (∑ j, v j • A.col j) = A.mulVec v := by
    ext i
    simp [Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, mul_comm]
  have h' : (∑ j, (∑ i, A.col j i * f i) • Pi.single j (1 : ℂ)) =
      A.transpose.mulVec f := by
    exact expand_vec (A.transpose.mulVec f)
  simp_rw [← map_smul, ← map_sum]
  rw [h, h']
  change CliffordAlgebra.ι (splitForm n) (A.mulVec v,0) -
    CliffordAlgebra.ι (splitForm n) (0,A.transpose.mulVec f) = _
  rw [← map_sub]
  simp

lemma second_sum {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (∑ j, E n (B.col j) * F n (A.transpose.mulVec (Pi.single j 1))) =
      rho n (B*A) := by
  simp_rw [Matrix.mulVec_single_one]
  calc
    _ = ∑ j, ∑ k, A j k • (E n (B.col j) * F n (Pi.single k 1)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← expand_vec (A.transpose.col j), map_sum, Finset.mul_sum]
      simp [map_smul, mul_smul_comm]
    _ = ∑ k, ∑ j, A j k • (E n (B.col j) * F n (Pi.single k 1)) :=
      Finset.sum_comm
    _ = _ := by
      rw [rho_apply]
      apply Finset.sum_congr rfl
      intro k hk
      simp_rw [← smul_mul_assoc, ← map_smul, ← Finset.sum_mul, ← map_sum]
      apply congrArg (fun u => E n u * F n (Pi.single k 1))
      ext i
      simp [Finset.sum_apply, Pi.smul_apply, Matrix.mul_apply, mul_comm]

lemma bracket {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    rho n (A*B - B*A) = rho n A * rho n B - rho n B * rho n A := by
  rw [map_sub]
  conv_rhs => rw [rho_apply B, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have he (u : V n) : rho n A * E n u - E n u * rho n A = E n (A.mulVec u) := by
    simpa [E, Matrix.mulVec_zero] using act A u 0
  have hf (f : V n) : rho n A * F n f - F n f * rho n A = -F n (A.transpose.mulVec f) := by
    simpa [F, Matrix.mulVec_zero, ← map_neg] using act A 0 f
  calc
    _ = (∑ j, E n (A.mulVec (B.col j)) * F n (Pi.single j 1)) -
          (∑ j, E n (B.col j) * F n (A.transpose.mulVec (Pi.single j 1))) := by
      rw [second_sum, rho_apply (A*B)]
      congr 1
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← he, ← neg_neg (F n (A.transpose.mulVec (Pi.single j 1))), ← hf]
      noncomm_ring

end OMA.P_mo_130914

theorem OMA.solution : type_of% @OMA.S_mo_130914.main := by
  intro n
  exact ⟨OMA.P_mo_130914.rho n, OMA.P_mo_130914.bracket, OMA.P_mo_130914.act⟩
