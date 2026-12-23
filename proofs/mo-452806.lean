import OMAStatements.S_mo_452806
import Mathlib

-- MathOverflow 452806, the example f = xy + y². In A the relations give x² = 0, xy = -y² and
-- y³ = (xy + y²)y - x(xy + y²) + x²y = 0. So the images of 1, x, y, yx, y², y²x span a
-- subspace closed under left multiplication by x and y, hence all of A; every word of length 4
-- reduces to 0. These 6 elements are linearly independent: the left-regular action on K^6 gives
-- matrices X, Y with X² = 0 and XY + Y² = 0, and the 6 words applied to e0 give e0, ..., e5.

namespace OMA.Proof_mo_452806

open OMA.S_mo_452806

variable (K : Type) [Field K]

noncomputable abbrev mk : FreeAlgebra K (Fin 2) →ₐ[K] A K := RingQuot.mkAlgHom K (rel K)

noncomputable def X : A K := mk K (x K)
noncomputable def Y : A K := mk K (y K)

lemma hXX : X K * X K = 0 := by
  have h := RingQuot.mkAlgHom_rel K (show rel K (x K * x K) 0 from ⟨rfl, Or.inl rfl⟩)
  rw [map_mul, map_zero] at h
  exact h

lemma hs : X K * Y K + Y K * Y K = 0 := by
  have h := RingQuot.mkAlgHom_rel K
    (show rel K (x K * y K + y K * y K) 0 from ⟨rfl, Or.inr rfl⟩)
  rw [map_add, map_mul, map_mul, map_zero] at h
  exact h

lemma hXY : X K * Y K = -(Y K * Y K) := eq_neg_of_add_eq_zero_left (hs K)

lemma hYYY : Y K * (Y K * Y K) = 0 := by
  have h : Y K * (Y K * Y K) =
      (X K * Y K + Y K * Y K) * Y K - X K * (X K * Y K + Y K * Y K) + (X K * X K) * Y K := by
    noncomm_ring
  rw [h, hs, hXX]
  simp

lemma hXX' (z : A K) : X K * (X K * z) = 0 := by rw [← mul_assoc, hXX, zero_mul]

lemma hXY' (z : A K) : X K * (Y K * z) = -(Y K * (Y K * z)) := by
  have h : X K * (Y K * z) = (X K * Y K + Y K * Y K) * z - Y K * (Y K * z) := by noncomm_ring
  rw [h, hs, zero_mul]
  exact zero_sub _

lemma hXYs (z : A K) : X K * (Y K * z) = (-1 : K) • (Y K * (Y K * z)) := by
  rw [hXY' K z]
  exact (neg_one_smul K _).symm

lemma hXYs0 : X K * Y K = (-1 : K) • (Y K * Y K) := by
  rw [hXY K]
  exact (neg_one_smul K _).symm

lemma hYYY' (z : A K) : Y K * (Y K * (Y K * z)) = 0 := by
  rw [← mul_assoc, ← mul_assoc, mul_assoc (Y K), hYYY, zero_mul]

noncomputable def S : Fin 6 → A K :=
  ![1, X K, Y K, Y K * X K, Y K * Y K, Y K * (Y K * X K)]

noncomputable abbrev V : Submodule K (A K) := Submodule.span K (Set.range (S K))

lemma memS (i : Fin 6) : S K i ∈ V K := Submodule.subset_span ⟨i, rfl⟩

lemma mulX_mem (v : A K) (hv : v ∈ V K) : X K * v ∈ V K := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    fin_cases i
    · simpa [S] using memS K 1
    · simp [S, hXX]
    · simpa [S, hXY] using (V K).neg_mem (memS K 4)
    · simpa [S, hXY'] using (V K).neg_mem (memS K 5)
    · simp [S, hXY', hYYY]
    · simp [S, hXY', hYYY']
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact (V K).add_mem ha hb
  | smul r a _ ha => rw [mul_smul_comm]; exact (V K).smul_mem r ha

lemma mulY_mem (v : A K) (hv : v ∈ V K) : Y K * v ∈ V K := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    fin_cases i
    · simpa [S] using memS K 2
    · simpa [S] using memS K 3
    · simpa [S] using memS K 4
    · simpa [S, mul_assoc] using memS K 5
    · simp [S, hYYY]
    · simp [S, hYYY']
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact (V K).add_mem ha hb
  | smul r a _ ha => rw [mul_smul_comm]; exact (V K).smul_mem r ha

lemma mul_mem (a : FreeAlgebra K (Fin 2)) : ∀ v ∈ V K, mk K a * v ∈ V K := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    intro v hv
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (V K).smul_mem r hv
  | grade1 i =>
    intro v hv
    fin_cases i
    · exact mulX_mem K v hv
    · exact mulY_mem K v hv
  | mul a b ha hb =>
    intro v hv
    rw [map_mul, mul_assoc]
    exact ha _ (hb _ hv)
  | add a b ha hb =>
    intro v hv
    rw [map_add, add_mul]
    exact (V K).add_mem (ha v hv) (hb v hv)

lemma span_top : V K = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective K (rel K) z
  simpa using mul_mem K a 1 (by simpa [S] using memS K 0)

/-- Left multiplication by x on the basis 1, x, y, yx, y², y²x. -/
def MX : Matrix (Fin 6) (Fin 6) K :=
  !![0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, -1, 0, 0, 0;
     0, 0, 0, -1, 0, 0]

/-- Left multiplication by y on the basis 1, x, y, yx, y², y²x. -/
def MY : Matrix (Fin 6) (Fin 6) K :=
  !![0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0]

lemma MXX : MX K * MX K = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MX, Matrix.mul_apply, Fin.sum_univ_succ]

lemma MXY : MX K * MY K + MY K * MY K = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MX, MY, Matrix.mul_apply, Fin.sum_univ_succ]

noncomputable def gen : FreeAlgebra K (Fin 2) →ₐ[K] Matrix (Fin 6) (Fin 6) K :=
  FreeAlgebra.lift K ![MX K, MY K]

lemma gen_rel : ∀ ⦃a b : FreeAlgebra K (Fin 2)⦄, rel K a b → gen K a = gen K b := by
  rintro a b ⟨rfl, rfl | rfl⟩
  · simp [gen, x, MXX]
  · simp [gen, x, y, MXY]

noncomputable def rho : A K →ₐ[K] Matrix (Fin 6) (Fin 6) K :=
  RingQuot.liftAlgHom K ⟨gen K, gen_rel K⟩

lemma rhoX : rho K (X K) = MX K := by
  simp [rho, X, gen, x]

lemma rhoY : rho K (Y K) = MY K := by
  simp [rho, Y, gen, y]

lemma col (i j : Fin 6) : rho K (S K i) j 0 = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [S, rhoX, rhoY, MX, MY, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

lemma linIndep : LinearIndependent K (S K) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (fun v => rho K v j 0) hg
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, col, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, map_zero,
    Matrix.zero_apply] at h
  exact h

theorem main_proof : ∀ (K : Type) [Field K],
    FiniteDimensional K (A K) ∧ Module.finrank K (A K) = 6 ∧
    ∀ a b c d : Fin 2, RingQuot.mkAlgHom K (rel K)
      (FreeAlgebra.ι K a * FreeAlgebra.ι K b * FreeAlgebra.ι K c * FreeAlgebra.ι K d) = 0 := by
  intro K _
  let b : Module.Basis (Fin 6) K (A K) :=
    Module.Basis.mk (linIndep K) (by exact (span_top K).ge)
  refine ⟨Module.Finite.of_basis b, ?_, ?_⟩
  · rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  · intro a b c d
    have e0 : RingQuot.mkAlgHom K (rel K) (FreeAlgebra.ι K 0) = X K := rfl
    have e1 : RingQuot.mkAlgHom K (rel K) (FreeAlgebra.ι K 1) = Y K := rfl
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [e0, e1, mul_assoc, hXX', hXYs, hXYs0, hYYY', hXX, hYYY, mul_smul_comm, smul_mul_assoc]

end OMA.Proof_mo_452806

open OMA.Proof_mo_452806 in
theorem OMA.solution : type_of% @OMA.S_mo_452806.main := main_proof
