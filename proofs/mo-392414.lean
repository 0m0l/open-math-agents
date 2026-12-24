import OMAStatements.S_mo_392414
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_392414.Proof

open Module

lemma aux {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (D : E →ₗ[ℝ] F) (hD : Function.Surjective D)
    (sV : E [⋀^ (Fin (finrank ℝ F) ⊕ Fin (finrank ℝ D.ker))]→ₗ[ℝ] ℝ)
    (tV : F [⋀^Fin (finrank ℝ F)]→ₗ[ℝ] ℝ) (hs0 : sV ≠ 0) (ht0 : tV ≠ 0) :
    ∃! fV : D.ker [⋀^Fin (finrank ℝ D.ker)]→ₗ[ℝ] ℝ,
      fV ≠ 0 ∧
      ∀ (v : Fin (finrank ℝ F) → E) (w : Fin (finrank ℝ D.ker) → D.ker),
        sV (Sum.elim v (fun i => (w i : E))) = tV (D ∘ v) * fV w := by
  obtain ⟨s, hs'⟩ := LinearMap.exists_rightInverse_of_surjective D (LinearMap.range_eq_top.mpr hD)
  have hDs : ∀ y, D (s y) = y := fun y => LinearMap.congr_fun hs' y
  let bF := Module.finBasis ℝ F
  let bK := Module.finBasis ℝ D.ker
  let p : E →ₗ[ℝ] D.ker := LinearMap.codRestrict D.ker (LinearMap.id - s ∘ₗ D)
    (fun x => by simp [hDs])
  have hp : ∀ x, (p x : E) = x - s (D x) := fun x => rfl
  have hDk : ∀ z : D.ker, D z = 0 := fun z => z.2
  have hpk : ∀ z : D.ker, p z = z := fun z => Subtype.ext (by simp [hp, hDk])
  let φ : E ≃ₗ[ℝ] F × D.ker := LinearEquiv.ofLinear (LinearMap.prod D p)
    (LinearMap.coprod s D.ker.subtype)
    (by
      apply LinearMap.ext
      rintro ⟨y, z⟩
      ext
      · simp [hDs, hDk]
      · simp [hp, hDs, hDk])
    (by
      apply LinearMap.ext
      intro x
      simp [hp])
  let bE := (bF.prod bK).map φ.symm
  have hrl : ∀ x i, bE.repr x (Sum.inl i) = bF.repr (D x) i := by
    intro x i; simp [bE, φ]
  have hrr : ∀ x i, bE.repr x (Sum.inr i) = bK.repr (p x) i := by
    intro x i; simp [bE, φ]
  have hdet : ∀ (v : Fin (finrank ℝ F) → E) (w : Fin (finrank ℝ D.ker) → D.ker),
      bE.det (Sum.elim v (fun i => (w i : E))) = bF.det (D ∘ v) * bK.det w := by
    intro v w
    rw [Basis.det_apply, Basis.det_apply, Basis.det_apply]
    have : bE.toMatrix (Sum.elim v (fun i => (w i : E))) =
        Matrix.fromBlocks (bF.toMatrix (D ∘ v)) 0
          (Matrix.of fun i j => bK.repr (p (v j)) i) (bK.toMatrix w) := by
      ext (i|i) (j|j) <;> simp [Basis.toMatrix_apply, hrl, hrr, hDk, hpk]
    rw [this, Matrix.det_fromBlocks_zero₁₂]
  have hsE : sV bE ≠ 0 := by
    intro h
    apply hs0
    rw [AlternatingMap.eq_smul_basis_det bE sV, h, zero_smul]
  have htF : tV bF ≠ 0 := by
    intro h
    apply ht0
    rw [AlternatingMap.eq_smul_basis_det bF tV, h, zero_smul]
  have hv0 : D ∘ (fun i => s (bF i)) = bF := funext fun i => hDs (bF i)
  set fV : D.ker [⋀^Fin (finrank ℝ D.ker)]→ₗ[ℝ] ℝ := (sV bE / tV bF) • bK.det with hfV
  have hid : ∀ (v : Fin (finrank ℝ F) → E) (w : Fin (finrank ℝ D.ker) → D.ker),
      sV (Sum.elim v (fun i => (w i : E))) = tV (D ∘ v) * fV w := by
    intro v w
    have e1 := AlternatingMap.eq_smul_basis_det bE sV
    have e2 := AlternatingMap.eq_smul_basis_det bF tV
    rw [e1, AlternatingMap.smul_apply, hdet, e2, hfV]
    simp only [AlternatingMap.smul_apply, smul_eq_mul]
    field_simp
  refine ⟨fV, ⟨?_, hid⟩, ?_⟩
  · intro h
    have := congrArg (fun g => g bK) h
    simp only [hfV, AlternatingMap.smul_apply, Basis.det_self, AlternatingMap.zero_apply,
      smul_eq_mul, mul_one] at this
    exact div_ne_zero hsE htF this
  · rintro g ⟨-, hg⟩
    ext w
    have h1 := hg (fun i => s (bF i)) w
    have h2 := hid (fun i => s (bF i)) w
    rw [hv0] at h1 h2
    exact mul_left_cancel₀ htF (h1.symm.trans h2)

end OMA.S_mo_392414.Proof

theorem OMA.solution : type_of% @OMA.S_mo_392414.main := by
  intro E F _ _ _ _ _ _ D hD sV tV hs ht
  exact OMA.S_mo_392414.Proof.aux D hD sV tV hs ht
