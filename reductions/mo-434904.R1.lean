import OMAStatements.S_mo_434904

-- Credit: @bigdegenenergy

open CategoryTheory MonoidalCategory Limits
open OMA.S_mo_434904
open scoped BigOperators

namespace OMA.R_mo_434904_R1

/-- Pointed receiving categories have the Frobenius property independently of the source. -/
def H1 : Prop :=
  ∀ (D : Type) [Category.{0} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D],
    IsSphericalFusionCategory D →
    (∀ X : D, Simple X → ∃ Y : D,
      Nonempty (X ⊗ Y ≅ 𝟙_ D) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ D)) →
    HasFrobeniusProperty D

/-- The remaining Morita transfer problem, with nonpointed receiving category. -/
def H2 : Prop :=
  ∀ (C : Type) [Category.{0} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    (D : Type) [Category.{0} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D],
    IsSphericalFusionCategory C → IsSphericalFusionCategory D →
    AreMoritaEquivalent C D → HasFrobeniusProperty C →
    (¬ (∀ X : D, Simple X → ∃ Y : D,
      Nonempty (X ⊗ Y ≅ 𝟙_ D) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ D))) →
    HasFrobeniusProperty D

section

/-- An invertible object acts by an equivalence under left tensoring. -/
private theorem leftTensor_isEquivalence {D : Type} [Category D] [MonoidalCategory D]
    {X Y : D} (hXY : X ⊗ Y ≅ 𝟙_ D) (hYX : Y ⊗ X ≅ 𝟙_ D) :
    (tensorLeft X).IsEquivalence := by
  let cancel : ∀ (A B : D), (A ⊗ B ≅ 𝟙_ D) →
      ((tensorLeft B ⋙ tensorLeft A) ≅ 𝟭 D) := fun A B h =>
    NatIso.ofComponents (fun Z => (α_ A B Z).symm ≪≫
      (tensorRight Z).mapIso h ≪≫ λ_ Z) (by
      intro U V f
      dsimp
      simp only [Category.assoc, leftUnitor_naturality, associator_inv_naturality_right_assoc,
        whisker_exchange_assoc])
  let e : D ≌ D := CategoryTheory.Equivalence.mk (tensorLeft X) (tensorLeft Y)
    (cancel Y X hYX).symm (cancel X Y hXY)
  change e.functor.IsEquivalence
  infer_instance

/-- The finite product of positive simple dimensions is unchanged by permuting the factors. -/
theorem pointed_case : H1 := by
  classical
  intro D _ _ _ _ _ _ _ hD hpointed
  intro d hd n S hS X hX
  obtain ⟨hiso, _, hmul, hpos⟩ := hd
  obtain ⟨hsimple, hdistinct, hcover⟩ := hS
  have hunit : Simple (𝟙_ D) := hD.1.2.2.2
  obtain ⟨i₀, _⟩ := hcover (𝟙_ D) hunit
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i₀.isLt)
  have hone (A : D) (hA : Simple A) : d A = 1 := by
    obtain ⟨B, ⟨hAB⟩, ⟨hBA⟩⟩ := hpointed A hA
    letI : (tensorLeft A).IsEquivalence := leftTensor_isEquivalence hAB hBA
    have hex (i : Fin n) : ∃ j, Nonempty (A ⊗ S i ≅ S j) := by
      letI : Simple (S i) := hsimple i
      exact hcover _ (simple_obj (tensorLeft A) (S i))
    choose p hp using hex
    have hinj : Function.Injective p := by
      intro i j hij
      obtain ⟨ei⟩ := hp i
      obtain ⟨ej⟩ := hp j
      have e : (tensorLeft A).obj (S i) ≅ (tensorLeft A).obj (S j) :=
        ei ≪≫ (eqToIso (congrArg S hij)) ≪≫ ej.symm
      exact hdistinct i j ⟨(tensorLeft A).preimageIso e⟩
    let σ : Fin n ≃ Fin n := Equiv.ofBijective p
      ⟨hinj, (Finite.injective_iff_surjective_of_equiv (Equiv.refl (Fin n))).mp hinj⟩
    have hfactor (i : Fin n) : d (S (σ i)) = d A * d (S i) :=
      (hiso _ _ (hp i)).symm.trans (hmul _ _)
    have hprod : (∏ i, d (S i)) = d A ^ n * (∏ i, d (S i)) := by
      calc
        (∏ i, d (S i)) = ∏ i, d (S (σ i)) := (Equiv.prod_comp σ (fun i => d (S i))).symm
        _ = ∏ i, d A * d (S i) := Finset.prod_congr rfl (fun i _ => hfactor i)
        _ = _ := by rw [Finset.prod_mul_distrib]; simp
    have hP : 0 < ∏ i, d (S i) := Finset.prod_pos (fun i _ => hpos _ (hsimple i))
    have hpow : d A ^ n = 1 := by nlinarith
    apply (pow_left_inj₀ (hpos A hA).le zero_le_one hn).mp
    simpa using hpow
  have hsum : (∑ i, d (S i) ^ 2) = (n : ℝ) := by
    simp [fun i => hone (S i) (hsimple i)]
  rw [hsum, hone X hX, div_one]
  exact isIntegral_natCast n

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_434904.main := by
  classical
  intro h₁ h₂ C _ _ _ _ _ _ _ D _ _ _ _ _ _ _ hC hD hM hF
  by_cases hp : ∀ X : D, Simple X → ∃ Y : D,
      Nonempty (X ⊗ Y ≅ 𝟙_ D) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ D)
  · exact h₁ D hD hp
  · exact h₂ C D hC hD hM hF hp

end OMA.R_mo_434904_R1
