import OMAStatements.S_mo_311812

noncomputable section

namespace OMA.S_mo_311812

open Coalgebra Matrix Module TensorProduct WithConv
open scoped Kronecker TensorProduct

universe v

variable {A : Type v} [CommRing A] [HopfAlgebra ℂ A]

private abbrev blockRep (D : CoordinateDecomposition A) (b : D.Block) : Corep A where
  Index := Fin (D.size b)
  coeff := of fun i j => D.basis ⟨b, i, j⟩
  counit_coeff := D.counit_basis b
  comul_coeff := D.comul_basis b

/-- Reconstruct the functional by extending the component on each matrix coalgebra
along the coordinate basis, then applying the counit. -/
private lemma coefficient_reconstruction (D : CoordinateDecomposition A) (E : Family A)
    (hE : IsTensorDerivation E) : ∃ d : Dual A, differentiate d = E := by
  classical
  let B := D.basis
  let block := blockRep D
  let L : A →ₗ[ℂ] A :=
    B.constr ℂ fun a => ∑ i, E (block a.1) i a.2.2 • B ⟨a.1, a.2.1, i⟩
  let coordinate (b : D.Block) (r i : Fin (D.size b)) := B.coord ⟨b, r, i⟩
  let slice (b : D.Block) (r i : Fin (D.size b)) :
      (A ⊗[ℂ] A) →ₗ[ℂ] A :=
    Finsupp.lapply ⟨b, r, i⟩ ∘ₗ (TensorProduct.equivFinsuppOfBasisLeft B).toLinearMap
  have slice_tmul (b : D.Block) (r i : Fin (D.size b)) (x y : A) :
      slice b r i (x ⊗ₜ[ℂ] y) = coordinate b r i x • y :=
    TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply B x y _
  have coaction (b : D.Block) (r i : Fin (D.size b)) :
      slice b r i ∘ₗ comul =
        ∑ k, (coordinate b r k).smulRight (B ⟨b, i, k⟩) := by
    apply B.ext
    rintro ⟨s, p, q⟩
    change slice b r i (comul (R := ℂ) (D.basis ⟨s, p, q⟩)) = _
    rw [D.comul_basis]
    simp only [map_sum, slice_tmul, LinearMap.sum_apply, LinearMap.smulRight_apply]
    by_cases hs : s = b
    · subst s
      by_cases h : r = p
      · subst p
        simp [coordinate, B, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq]
      · simp [coordinate, B, Basis.coord_apply, Basis.repr_self, Prod.mk.injEq, h]
    · simp [coordinate, B, Basis.coord_apply, Basis.repr_self, Ne.symm hs]
  have action (b : D.Block) (r i : Fin (D.size b)) :
      coordinate b r i ∘ₗ L =
        ∑ k, E (block b) i k • coordinate b r k := by
    apply B.ext
    rintro ⟨s, p, q⟩
    simp only [LinearMap.comp_apply, L, Basis.constr_basis, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply]
    by_cases hs : s = b
    · subst s
      by_cases h : r = p
      · subst p
        simp [coordinate, B, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq]
      · simp [coordinate, B, Basis.coord_apply, Basis.repr_self, Prod.mk.injEq, h]
    · simp [coordinate, B, Basis.coord_apply, Basis.repr_self, Ne.symm hs]
  refine ⟨toConv ((counit (R := ℂ)).comp L), ?_⟩
  funext V
  apply Matrix.ext
  intro r j
  have hL : L (V.coeff r j) = ∑ k, E V k j • V.coeff r k := by
    apply B.repr.injective
    ext z
    obtain ⟨b, s, i⟩ := z
    change coordinate b s i (L (V.coeff r j)) = coordinate b s i (∑ k, E V k j • V.coeff r k)
    -- Slicing comultiplication in the first factor gives an intertwiner to the block.
    let f : Matrix (block b).Index V.Index ℂ := of fun l k => coordinate b s l (V.coeff r k)
    have hf : Intertwines (V := V) (W := block b) f := by
      unfold Intertwines
      apply Matrix.ext
      intro l k
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have h := DFunLike.congr_fun (coaction b s l) (V.coeff r k)
      change slice b s l (comul (R := ℂ) (V.coeff r k)) = _ at h
      rw [V.comul_coeff] at h
      simp only [map_sum, slice_tmul, LinearMap.sum_apply, LinearMap.smulRight_apply] at h
      simpa only [Matrix.map_apply, f, Matrix.of_apply, block, blockRep,
        Algebra.smul_def, mul_comm] using h
    have hn := congrArg (fun M : Matrix (block b).Index V.Index ℂ => M i j) (hE.1 f hf)
    change (E (block b) * f) i j = (f * E V) i j at hn
    have h := DFunLike.congr_fun (action b s i) (V.coeff r j)
    change coordinate b s i (L (V.coeff r j)) = _ at h
    rw [h]
    simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Matrix.mul_apply, f, Matrix.of_apply, smul_eq_mul, mul_comm] using hn
  change counit (R := ℂ) (L (V.coeff r j)) = E V r j
  rw [hL]
  have h := congrArg (fun M : Matrix V.Index V.Index ℂ => M r j) (Matrix.one_mul (E V))
  simpa only [map_sum, map_smul, smul_eq_mul, V.counit_coeff, Matrix.mul_apply, mul_comm] using h

private lemma differentiate_injective (D : CoordinateDecomposition A) :
    Function.Injective (differentiate (A := A)) := by
  intro d e h
  apply WithConv.ofConv_injective
  apply D.basis.ext
  rintro ⟨b, i, j⟩
  exact congrArg (fun E : Family A => E (blockRep D b) i j) h

private lemma differentiate_natural (d : Dual A) {V W : Corep A}
    (f : Matrix W.Index V.Index ℂ) (hf : Intertwines f) :
    differentiate d W * f = f * differentiate d V := by
  apply Matrix.ext
  intro i j
  have h := congrArg (fun M : Matrix W.Index V.Index A => d.ofConv (M i j)) hf
  change d.ofConv ((f.map (algebraMap ℂ A) * V.coeff) i j) =
    d.ofConv ((W.coeff * f.map (algebraMap ℂ A)) i j) at h
  have eval (c : ℂ) (a : A) : d.ofConv (algebraMap ℂ A c * a) = c * d.ofConv a := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum] at h
  simp only [mul_comm (W.coeff i _) _, eval] at h
  change (W.coeff.map d * f) i j = (f * V.coeff.map d) i j
  simpa only [Matrix.mul_apply, Matrix.map_apply, mul_comm] using h.symm

private lemma differentiate_tensor (D : CoordinateDecomposition A) (d : Dual A) :
    IsTensorDerivation (differentiate d) ↔ IsIdentityDerivation d := by
  constructor
  · intro hd
    -- It is enough to check this bilinear identity on basis coefficients.
    let diff : A →ₗ[ℂ] A →ₗ[ℂ] ℂ :=
      (LinearMap.mul ℂ A).compr₂ d.ofConv -
      (LinearMap.mul ℂ ℂ).compl₁₂ d.ofConv counit -
      (LinearMap.mul ℂ ℂ).compl₁₂ counit d.ofConv
    have hd0 : diff = 0 := by
      apply D.basis.ext
      rintro ⟨b, i, j⟩
      apply D.basis.ext
      rintro ⟨c, k, l⟩
      have h := congrArg (fun M : Matrix ((blockRep D b).Index × (blockRep D c).Index)
          ((blockRep D b).Index × (blockRep D c).Index) ℂ => M (i, k) (j, l))
        (hd.2 (blockRep D b) (blockRep D c))
      change d (D.basis ⟨b, i, j⟩ * D.basis ⟨c, k, l⟩) =
        d (D.basis ⟨b, i, j⟩) * (1 : Matrix (Fin (D.size c)) (Fin (D.size c)) ℂ) k l +
          (1 : Matrix (Fin (D.size b)) (Fin (D.size b)) ℂ) i j * d (D.basis ⟨c, k, l⟩) at h
      rw [← D.counit_basis, ← D.counit_basis] at h
      change d (D.basis ⟨b, i, j⟩ * D.basis ⟨c, k, l⟩) -
        d (D.basis ⟨b, i, j⟩) * counit (D.basis ⟨c, k, l⟩) -
          counit (D.basis ⟨b, i, j⟩) * d (D.basis ⟨c, k, l⟩) = 0
      rw [h]
      ring
    intro a b
    have h := DFunLike.congr_fun (DFunLike.congr_fun hd0 a) b
    change d (a * b) - d a * counit b - counit a * d b = 0 at h
    linear_combination h
  · intro hd
    refine ⟨fun f hf => differentiate_natural d f hf, ?_⟩
    intro V W
    apply Matrix.ext
    rintro ⟨i, k⟩ ⟨j, l⟩
    change d (V.coeff i j * W.coeff k l) =
      d (V.coeff i j) * (1 : Matrix W.Index W.Index ℂ) k l +
        (1 : Matrix V.Index V.Index ℂ) i j * d (W.coeff k l)
    rw [hd, V.counit_coeff, W.counit_coeff]

end OMA.S_mo_311812

open OMA.S_mo_311812 in
theorem OMA.solution : type_of% @OMA.S_mo_311812.main := by
  intro A _ _ _ _ hD
  obtain ⟨D⟩ := hD
  let T := TensorDerivations A
  let f := (differentiate (A := A)).toLieHom
  let g := T.comap f
  let dF : g →ₗ⁅ℂ⁆ T :=
    { toFun x := ⟨f x.1, x.2⟩
      map_add' x y := Subtype.ext (map_add f x.1 y.1)
      map_smul' c x := Subtype.ext (map_smul f c x.1)
      map_lie' := fun {x y} => Subtype.ext (f.map_lie x.1 y.1) }
  have hdF : Function.Bijective dF := by
    constructor
    · intro d e h
      exact Subtype.ext (differentiate_injective D (congrArg Subtype.val h))
    · intro E
      obtain ⟨d, hd⟩ := coefficient_reconstruction D E.1 E.2
      have hdg : d ∈ g := by
        change differentiate d ∈ T
        rw [hd]
        exact E.2
      exact ⟨⟨d, hdg⟩, Subtype.ext hd⟩
  refine ⟨g, LieEquiv.ofBijective dF hdF, ?_, fun d => rfl⟩
  exact differentiate_tensor D
