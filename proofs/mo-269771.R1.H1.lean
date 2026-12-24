import OMAReductions.R_mo_269771_R1
import Mathlib

-- Credit: @vavo
open Matrix OMA.S_mo_269771 OMA.R_mo_269771_R1
open scoped ComplexOrder NNReal Kronecker
noncomputable section

private abbrev Mat (n : ℕ) (V : Type) := Matrix (Fin n) (Fin n) V
variable {m l n : ℕ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private theorem expand (f : Mat m ℂ →ₗ[ℂ] Mat n ℂ) (Y : Mat m ℂ) (i j : Fin n) :
    f Y i j = ∑ a, ∑ b, Y a b * f (single a b 1) i j := by
  have h : Y = ∑ a, ∑ b, Y a b • single a b (1 : ℂ) := by
    ext a b
    simp [Matrix.sum_apply, single_apply, ite_and]
  conv => lhs; rw [h]
  simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

private theorem composeAmpl (f : Mat m ℂ →ₗ[ℂ] Mat n ℂ) (g : Mat l ℂ →ₗ[ℂ] Mat m ℂ)
    (Y : Mat l K) : ampl (f.comp g) Y = ampl f (ampl g Y) := by
  ext i j
  simp only [ampl, of_apply, LinearMap.comp_apply, Finset.smul_sum, smul_smul]
  simp_rw [expand f (g _) i j]
  simp only [Finset.sum_smul]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type' (f := fun a b =>
    ∑ x, ∑ y, (f (single a b 1) i j * g (single x y 1) a b) • Y x y)]
  simp_rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Equiv.prodComm _ _)
  intro x
  simp [mul_comm]

private def tensorLeft (A : Mat m ℂ) : Mat l ℂ →ₗ[ℂ] Mat (m*l) ℂ where
  toFun B := (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  map_add' B C := by ext; simp [Matrix.kroneckerMap_apply,mul_add]
  map_smul' c B := by ext; simp [Matrix.kroneckerMap_apply,mul_left_comm]

private theorem positiveComp (A : Mat m ℂ) (ha : A.PosSemidef)
    (f : Mat (m*l) ℂ →ₗ[ℂ] Mat n ℂ) (hf : IsCompletelyPositive f) :
    IsCompletelyPositive (f.comp (tensorLeft A)) := by
  intro k X hx
  let r (p : Fin k × Fin (m*l)) :=
    ((finProdFinEquiv.symm p.2).1, p.1, (finProdFinEquiv.symm p.2).2)
  exact hf k _ ((ha.kronecker hx).submatrix r)


private def restrictTo (r : Fin n → Fin m) : Mat m ℂ →ₗ[ℂ] Mat n ℂ where
  toFun A := A.submatrix r r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem cpRestrict (r : Fin n → Fin m) : IsCompletelyPositive (restrictTo r) := by
  intro k X hx
  exact hx.submatrix (fun p : Fin k × Fin n => (p.1,r p.2))

private theorem restrictAmpl (r : Fin n → Fin m) (Y : Mat m K) :
    ampl (restrictTo r) Y = Y.submatrix r r := by
  ext i j
  change (∑ a, ∑ b, single a b (1 : ℂ) (r i) (r j) • Y a b) = Y (r i) (r j)
  simp [single_apply,ite_smul,ite_and]

theorem OMA.solution : OMA.R_mo_269771_R1.H1 := by
  intro H K L _ _ _ _ _ _ _ _ _ P Q τ ht d e he n X
  obtain ⟨D,adj,proj,reconstruct⟩ := coordinates ht e
  constructor
  · intro hx
    refine ⟨fun i => X.map (D i), ?_, ?_⟩
    · intro i
      rw [Q.isSelfDual n]
      intro Y hY
      have pair (Z : Mat n L) : matInner (Z.map (D i)) Y = matInner Z (Y.map (τ (e i))) := by
        simp [matInner,adj]
      rw [pair]
      refine testSpan ?_ hx
      rintro Z ⟨m,l,U,V,f,hU,hV,hf,rfl⟩
      rw [← pair]
      let A := U.map (fun x => inner ℂ (e i) x)
      have ha : A.PosSemidef := (he m U).mp hU i
      have eq : (ampl f (tmulMat τ U V)).map (D i) =
          ampl (f.comp (tensorLeft A)) V := by
        rw [composeAmpl]
        ext a b
        simp only [Matrix.map_apply, ampl, of_apply, map_sum, map_smul, tmulMat, proj]
        simp [A,tensorLeft,Matrix.kroneckerMap_apply,single_apply,mul_ite,ite_smul,ite_and]
      rw [eq]
      have hz := Q.mapsTo _ _ _ (positiveComp A ha f hf) hV
      rw [Q.isSelfDual n] at hz
      exact hz _ hY
    · ext a b
      simp [Matrix.sum_apply,reconstruct]
  · rintro ⟨Y,hY,rfl⟩
    apply subset_closure
    apply Submodule.sum_mem
    intro i _
    let U : Mat 1 H := Matrix.of fun _ _ => e i
    have hu : U ∈ P.cone 1 := by
      rw [he]
      intro j
      by_cases h : j = i
      · subst j
        convert (Matrix.PosSemidef.one : (1 : Mat 1 ℂ).PosSemidef)
        ext a b
        simp [U, Matrix.one_apply, Subsingleton.elim a b]
      · convert (Matrix.PosSemidef.zero : (0 : Mat 1 ℂ).PosSemidef)
        ext a b
        simp [U, e.inner_eq_ite, h]
    let r (a : Fin n) := finProdFinEquiv ((0 : Fin 1),a)
    apply Submodule.subset_span
    refine ⟨1,n,U,Y i,restrictTo r,hu,hY i,cpRestrict r,?_⟩
    rw [restrictAmpl]
    ext a b
    simp only [r,U,tmulMat,submatrix_apply,of_apply,Matrix.map_apply,Equiv.symm_apply_apply]
