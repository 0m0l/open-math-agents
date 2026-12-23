import OMAStatements.S_mo_72928
import Mathlib

noncomputable def psiT (G : Type) [Group G] : MonoidAlgebra ℤ G →+ Additive (Abelianization G) :=
  (Finsupp.liftAddHom fun g =>
    zmultiplesHom (Additive (Abelianization G)) (Additive.ofMul (Abelianization.of g))).comp
      (MonoidAlgebra.coeffAddEquiv (R := ℤ) (M := G)).toAddMonoidHom

lemma psiT_single (G : Type) [Group G] (g : G) (r : ℤ) :
    psiT G (MonoidAlgebra.single g r) = r • Additive.ofMul (Abelianization.of g) := by
  simp [psiT]

open OMA.S_mo_72928 in
lemma aug_single (G : Type) [Group G] (g : G) (r : ℤ) :
    augmentation G (MonoidAlgebra.single g r) = r := by
  simp [augmentation, MonoidAlgebra.lift_single]

open OMA.S_mo_72928 in
lemma psiT_mul (G : Type) [Group G] (a b : MonoidAlgebra ℤ G) :
    psiT G (a * b) = augmentation G b • psiT G a + augmentation G a • psiT G b := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [add_mul, map_add, hx, hy, map_add, map_add, add_smul, smul_add]
    abel
  | single g r =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [mul_add, map_add, hx, hy, map_add, map_add, add_smul, smul_add]
      abel
    | single h s =>
      rw [MonoidAlgebra.single_mul_single, psiT_single, psiT_single, psiT_single, aug_single,
        aug_single, map_mul, ofMul_mul, smul_add, smul_smul, smul_smul, mul_comm s r]

open OMA.S_mo_72928 in
lemma mem_aug (G : Type) [Group G] (x : MonoidAlgebra ℤ G) :
    x - augmentation G x • (1 : MonoidAlgebra ℤ G) ∈ AugIdeal G := by
  rw [LinearMap.mem_ker]
  simp

open OMA.S_mo_72928 in
noncomputable def psiQ (G : Type) [Group G] : (AugIdeal G ⧸ augSquare G) →+ Additive (Abelianization G) :=
  ((augSquare G).liftQ ((psiT G).toIntLinearMap ∘ₗ (AugIdeal G).subtype) (by
    rw [augSquare, Submodule.span_le]
    rintro z ⟨a, b, hz⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, AddMonoidHom.coe_toIntLinearMap]
    rw [hz, psiT_mul]
    have ha := a.2
    have hb := b.2
    rw [LinearMap.mem_ker] at ha hb
    simp only [AlgHom.toLinearMap_apply] at ha hb
    rw [ha, hb]
    simp)).toAddMonoidHom

open OMA.S_mo_72928 in
lemma psiQ_mk (G : Type) [Group G] (z : AugIdeal G) :
    psiQ G ((augSquare G).mkQ z) = psiT G z := rfl

open OMA.S_mo_72928 in
noncomputable def phi0 (G : Type) [Group G] : G →* Multiplicative (AugIdeal G ⧸ augSquare G) where
  toFun g := Multiplicative.ofAdd ((augSquare G).mkQ (delta G g))
  map_one' := by
    have : delta G 1 = 0 := by
      apply Subtype.ext
      simp [delta, MonoidAlgebra.one_def]
    simp [this]
  map_mul' g h := by
    rw [← ofAdd_add, ← map_add]
    congr 1
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    apply Submodule.subset_span
    refine ⟨delta G g, delta G h, ?_⟩
    simp only [delta, Submodule.coe_sub, Submodule.coe_add, map_mul]
    noncomm_ring

open OMA.S_mo_72928 in
noncomputable def phiQ (G : Type) [Group G] : Additive (Abelianization G) →+ (AugIdeal G ⧸ augSquare G) :=
  MonoidHom.toAdditiveLeft (Abelianization.lift (phi0 G))

open OMA.S_mo_72928 in
lemma phiQ_of (G : Type) [Group G] (g : G) :
    phiQ G (Additive.ofMul (Abelianization.of g)) = (augSquare G).mkQ (delta G g) := by
  simp [phiQ, phi0]

open OMA.S_mo_72928 in
lemma phi_psiT (G : Type) [Group G] (x : MonoidAlgebra ℤ G) :
    phiQ G (psiT G x) = (augSquare G).mkQ ⟨_, mem_aug G x⟩ := by
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    symm
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have : (⟨_, mem_aug G 0⟩ : AugIdeal G) = 0 := Subtype.ext (by simp)
    rw [this]
    exact Submodule.zero_mem _
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, ← map_add]
    congr 1
    apply Subtype.ext
    simp only [Submodule.coe_add, map_add, add_smul]
    abel
  | single g r =>
    rw [psiT_single, map_zsmul, phiQ_of, ← map_zsmul]
    congr 1
    apply Subtype.ext
    simp only [delta, SetLike.val_smul, aug_single, smul_sub, MonoidAlgebra.of_apply]
    simp [MonoidAlgebra.smul_single]

open OMA.S_mo_72928 in
theorem OMA.solution : type_of% @OMA.S_mo_72928.main := by
  intro G _
  have hpd : ∀ g, psiQ G ((augSquare G).mkQ (delta G g)) = Additive.ofMul (Abelianization.of g) := by
    intro g
    rw [psiQ_mk]
    have h1 : psiT G 1 = 0 := by
      rw [MonoidAlgebra.one_def, psiT_single]
      simp
    simp [delta, MonoidAlgebra.of_apply, psiT_single, h1]
  refine ⟨⟨⟨psiQ G, phiQ G, ?_, ?_⟩, map_add (psiQ G)⟩, hpd⟩
  · intro q
    induction q using Submodule.Quotient.induction_on with
    | H z =>
      show phiQ G (psiQ G ((augSquare G).mkQ z)) = (augSquare G).mkQ z
      rw [psiQ_mk, phi_psiT]
      congr 1
      apply Subtype.ext
      have hz := z.2
      rw [LinearMap.mem_ker] at hz
      simp only [AlgHom.toLinearMap_apply] at hz
      simp [hz]
  · intro a
    induction a using Additive.rec with
    | ofMul b =>
      induction b using QuotientGroup.induction_on with
      | H g =>
        show psiQ G (phiQ G (Additive.ofMul (Abelianization.of g))) = _
        rw [phiQ_of, hpd]
        rfl
