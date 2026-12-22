import OMAStatements.S_mo_132400
import Mathlib

namespace H132400

open Polynomial IsLocalRing

theorem prod_dvd {R : Type} [CommRing R] {n : ℕ} (r : Fin n → R)
    (hr : ∀ i j, i ≠ j → IsUnit (r i - r j)) (p : R[X]) (hp : ∀ i, p.IsRoot (r i)) :
    ∀ s : Finset (Fin n), (∏ i ∈ s, (X - C (r i))) ∣ p := by
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨q, hq⟩ := ih
    rw [Finset.prod_insert ha]
    have hroot : q.IsRoot (r a) := by
      have h := hp a
      rw [hq, IsRoot, eval_mul, eval_prod] at h
      have hu : IsUnit (∏ i ∈ s, eval (r a) (X - C (r i))) := by
        apply IsUnit.prod_iff.mpr
        intro i hi
        simp only [eval_sub, eval_X, eval_C]
        exact hr a i (fun h => ha (h ▸ hi))
      exact (hu.mul_right_eq_zero).mp h
    obtain ⟨q', hq'⟩ := dvd_iff_isRoot.mpr hroot
    exact ⟨q', by rw [hq, hq']; ring⟩

theorem eigen_basis {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (u : Fin n → K)
    (hu : Function.Injective u) (hroot : ∀ i, A.charpoly.IsRoot (u i)) :
    ∃ x : Fin n → Fin n → K, (∀ i, Module.End.HasEigenvector (Matrix.toLin' A) (u i) (x i)) ∧
      IsUnit (Matrix.of fun a i => x i a) := by
  have hev : ∀ i, Module.End.HasEigenvalue (Matrix.toLin' A) (u i) := by
    intro i
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
      Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact hroot i
  choose x hx using fun i => (hev i).exists_hasEigenvector
  refine ⟨x, hx, ?_⟩
  rw [← Matrix.linearIndependent_cols_iff_isUnit]
  exact Module.End.eigenvectors_linearIndependent' _ u hu x hx

theorem aeval_mulVec {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (μ : K)
    (x : Fin n → K) (hx : Module.End.HasEigenvector (Matrix.toLin' A) μ x) (p : K[X]) :
    Matrix.mulVec (aeval A p) x = p.eval μ • x := by
  have h := Module.End.aeval_apply_of_hasEigenvector (p := p) hx
  have e : aeval (Matrix.toLin' A) p = Matrix.toLin' (aeval A p) := by
    have := aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)).toAlgHom A p
    exact this
  rw [e, Matrix.toLin'_apply] at h
  exact h

theorem map_aeval {R : Type} [CommRing R] [IsLocalRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    (aeval A p).map (residue R) = aeval (A.map (residue R)) (p.map (residue R)) := by
  have h := aeval_algHom_apply
    (AlgHom.mapMatrix (m := Fin n) (Algebra.ofId R (ResidueField R))) A p
  have e : p.map (residue R) = p.map (algebraMap R (ResidueField R)) := rfl
  rw [e, aeval_map_algebraMap]
  exact h.symm

theorem core {R : Type} [CommRing R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (P : (Matrix (Fin n) (Fin n) (ResidueField R))ˣ)
    (U : Matrix (Fin n) (Fin n) (ResidueField R)) (hU : U.IsUpperTriangular)
    (hinj : Function.Injective (fun i => U i i))
    (hMU : (residue R).mapMatrix A = P.val * U * (P⁻¹).val) :
    ∃ (Q : (Matrix (Fin n) (Fin n) R)ˣ) (r : Fin n → R),
      A = Q.val * Matrix.diagonal r * (Q⁻¹).val := by
  classical
  set u : Fin n → ResidueField R := fun i => U i i with hu
  have hchar : (A.map (residue R)).charpoly = ∏ i, (X - C (u i)) := by
    have e : A.map (residue R) = (residue R).mapMatrix A := rfl
    rw [e, hMU, Matrix.coe_units_inv, Matrix.charpoly_units_conj,
      Matrix.charpoly_of_isUpperTriangular _ hU]
  have hroot : ∀ i, (A.map (residue R)).charpoly.IsRoot (u i) := by
    intro i
    rw [hchar, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hderiv : ∀ i, (A.map (residue R)).charpoly.derivative.eval (u i) ≠ 0 := by
    intro i
    have e : (∏ j, (X - C (u j))) = Lagrange.nodal Finset.univ u := rfl
    rw [hchar, e, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i)]
    simp only [Lagrange.nodal, eval_prod, eval_sub, eval_X, eval_C]
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj) (hinj h).symm)
  have hmap : A.charpoly.map (residue R) = (A.map (residue R)).charpoly :=
    (Matrix.charpoly_map A (residue R)).symm
  have hens : ∀ i, ∃ r : R, A.charpoly.IsRoot r ∧ residue R r = u i := by
    intro i
    obtain ⟨a₀, ha₀⟩ := residue_surjective (u i)
    have h1 : A.charpoly.eval a₀ ∈ maximalIdeal R := by
      rw [← residue_eq_zero_iff, ← eval₂_at_apply, ← eval_map, hmap, ha₀]
      exact hroot i
    have h2 : IsUnit (Ideal.Quotient.mk (maximalIdeal R) (A.charpoly.derivative.eval a₀)) := by
      have : residue R (A.charpoly.derivative.eval a₀) ≠ 0 := by
        rw [← eval₂_at_apply, ← eval_map, ← derivative_map, hmap, ha₀]
        exact hderiv i
      exact isUnit_iff_ne_zero.mpr this
    obtain ⟨r, hr, hr'⟩ :=
      HenselianRing.is_henselian A.charpoly (Matrix.charpoly_monic A) a₀ h1 h2
    refine ⟨r, hr, ?_⟩
    rw [← ha₀, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact hr'
  choose r hr hru using hens
  have hunit : ∀ i j, i ≠ j → IsUnit (r i - r j) := by
    intro i j hij
    rw [← residue_ne_zero_iff_isUnit, map_sub, hru, hru]
    exact sub_ne_zero.mpr (fun h => hij (hinj h))
  set N : R[X] := ∏ i, (X - C (r i)) with hN
  have hNmonic : N.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (r i))
  have hχ : A.charpoly = N := by
    apply eq_of_monic_of_dvd_of_natDegree_le hNmonic (Matrix.charpoly_monic A)
      (prod_dvd r hunit _ hr Finset.univ)
    rw [Matrix.charpoly_natDegree_eq_dim, hN,
      natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (r i))]
    simp
  have hCH : aeval A N = 0 := by rw [← hχ]; exact Matrix.aeval_self_charpoly A
  set L : Fin n → R[X] := fun i => ∏ j ∈ Finset.univ.erase i, (X - C (r j)) with hL
  set c : Fin n → R := fun i => ∏ j ∈ Finset.univ.erase i, (r i - r j) with hc
  have hcu : ∀ i, IsUnit (c i) := fun i =>
    IsUnit.prod_iff.mpr (fun j hj => hunit i j (Finset.ne_of_mem_erase hj).symm)
  have hAL : ∀ i, A * aeval A (L i) = r i • aeval A (L i) := by
    intro i
    have h1 : (X - C (r i)) * L i = N :=
      Finset.mul_prod_erase _ (fun j => X - C (r j)) (Finset.mem_univ i)
    have h2 := congrArg (aeval A) h1
    rw [map_mul, hCH, map_sub, aeval_X, aeval_C, sub_mul, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul] at h2
    exact sub_eq_zero.mp h2
  obtain ⟨x, hx, hxu⟩ := eigen_basis (A.map (residue R)) u hinj hroot
  have hlift : ∀ i a, ∃ y : R, residue R y = x i a := fun i a => residue_surjective _
  choose e he using hlift
  set d : Fin n → R := fun i => (((hcu i).unit⁻¹ : Rˣ) : R) with hd
  have hdc : ∀ i, d i * c i = 1 := fun i => (hcu i).val_inv_mul
  set v : Fin n → Fin n → R := fun i => d i • Matrix.mulVec (aeval A (L i)) (e i) with hv
  have hAv : ∀ i, Matrix.mulVec A (v i) = r i • v i := by
    intro i
    simp only [hv, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAL i, Matrix.smul_mulVec]
    rw [smul_comm]
  have hvres : ∀ i a, residue R (v i a) = x i a := by
    intro i a
    simp only [hv, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [RingHom.map_mulVec, map_aeval]
    have he' : (residue R) ∘ e i = x i := funext (fun a => he i a)
    rw [he', aeval_mulVec _ (u i) (x i) (hx i)]
    have hLm : ((L i).map (residue R)).eval (u i) = residue R (c i) := by
      simp only [hL, hc, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod,
        eval_sub, eval_X, eval_C, map_prod, map_sub, hru]
    rw [hLm, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← map_mul, hdc, map_one, one_mul]
  set Q : Matrix (Fin n) (Fin n) R := Matrix.of fun a i => v i a with hQ
  have hQmap : (residue R).mapMatrix Q = Matrix.of fun a i => x i a := by
    ext a i
    simp [hQ, hvres]
  have hQu : IsUnit Q := by
    rw [Matrix.isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det, hQmap]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hxu).ne_zero
  have hAQ : A * Q = Q * Matrix.diagonal r := by
    ext a i
    rw [Matrix.mul_diagonal]
    have := congrFun (hAv i) a
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mul_apply, hQ, Matrix.of_apply]
    rw [this, mul_comm]
  refine ⟨hQu.unit, r, ?_⟩
  calc A = A * (hQu.unit.val * (hQu.unit⁻¹).val) := by rw [Units.mul_inv, mul_one]
    _ = (A * Q) * (hQu.unit⁻¹).val := by rw [IsUnit.unit_spec, mul_assoc]
    _ = hQu.unit.val * Matrix.diagonal r * (hQu.unit⁻¹).val := by rw [hAQ, IsUnit.unit_spec]

theorem main_proof : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsReduced R] [IsNoetherianRing R]
      [IsAdicComplete (maximalIdeal R) R] (n : ℕ) (M : (Matrix (Fin n) (Fin n) R)ˣ),
      (∀ p : Ideal R, p.IsPrime → p.height = 1 →
        OMA.S_mo_132400.Triangularizable (M.val.map (Ideal.Quotient.mk p))) →
      (∃ (P : (Matrix (Fin n) (Fin n) (ResidueField R))ˣ)
        (U : Matrix (Fin n) (Fin n) (ResidueField R)),
        U.IsUpperTriangular ∧ Function.Injective (fun i => U i i) ∧
          (residue R).mapMatrix M.val = P.val * U * (P⁻¹).val) →
      ∃ (Q : (Matrix (Fin n) (Fin n) R)ˣ) (r : Fin n → R),
        M.val = Q.val * Matrix.diagonal r * (Q⁻¹).val := by
  intro R _ _ _ _ _ n M _ hres
  obtain ⟨P, U, hU, hinj, hMU⟩ := hres
  exact core M.val P U hU hinj hMU

end H132400

theorem OMA.solution : type_of% @OMA.S_mo_132400.main := H132400.main_proof
