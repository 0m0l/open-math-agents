import OMAStatements.S_mo_478954
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated CategoryTheory.Pretriangulated
open scoped DirectSum

universe w u

namespace OMA_mo_478954_proof

private lemma bounded_isTriangSubcat (R : Type u) [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    let t : TStructure (DerivedCategory (ModuleCat.{u} R)) := DerivedCategory.TStructure.t
    t.bounded.IsClosedUnderIsomorphisms ∧
    (∀ Z, IsZero Z → t.bounded Z) ∧
    (∀ (k : ℤ) (X), t.bounded X → t.bounded (X⟦k⟧)) ∧
    (∀ T ∈ distTriang (DerivedCategory (ModuleCat.{u} R)),
      t.bounded T.obj₁ → t.bounded T.obj₃ → t.bounded T.obj₂) := by
  intro t
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun e ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ?_⟩
    exact ⟨⟨a, t.isGE_of_iso e a⟩, ⟨b, t.isLE_of_iso e b⟩⟩
  · intro Z hZ
    refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩
    · rw [t.isGE_iff_isZero_truncLE_obj (-1) 0 (by omega)]
      exact (t.truncLE (-1)).map_isZero hZ
    · rw [t.isLE_iff_isZero_truncGT_obj 0]
      exact (t.truncGT 0).map_isZero hZ
  · intro k X ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨a - k, t.isGE_shift X a k (a - k) (by omega)⟩,
           ⟨b - k, t.isLE_shift X b k (b - k) (by omega)⟩⟩
  · intro T hT ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₃, ha₃⟩, ⟨b₃, hb₃⟩⟩
    let a := min a₁ a₃
    let b := max b₁ b₃
    have : t.IsGE T.obj₁ a := t.isGE_of_ge T.obj₁ a a₁ (min_le_left _ _)
    have : t.IsGE T.obj₃ a := t.isGE_of_ge T.obj₃ a a₃ (min_le_right _ _)
    have : t.IsLE T.obj₁ b := t.isLE_of_le T.obj₁ b₁ b (le_max_left _ _)
    have : t.IsLE T.obj₃ b := t.isLE_of_le T.obj₃ b₃ b (le_max_right _ _)
    refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩⟩
    · rw [t.isGE_iff_isZero_truncLE_obj (a - 1) a (by omega)]
      set Z := (t.truncLE (a - 1)).obj T.obj₂
      have hcomp0 : (t.truncLEι (a - 1)).app T.obj₂ ≫ T.mor₂ = 0 :=
        t.zero_of_isLE_of_isGE _ (a - 1) a (by omega) inferInstance inferInstance
      rcases Triangle.coyoneda_exact₂ T hT ((t.truncLEι (a - 1)).app T.obj₂) hcomp0 with ⟨g, hg⟩
      have hg0 : g = 0 := t.zero_of_isLE_of_isGE g (a - 1) a (by omega) inferInstance inferInstance
      have hι0 : (t.truncLEι (a - 1)).app T.obj₂ = 0 := by rw [hg, hg0, zero_comp]
      exact (Limits.IsZero.iff_id_eq_zero Z).mpr
        (t.to_truncLE_obj_ext (by rw [Category.id_comp, zero_comp, hι0]))
    · rw [t.isLE_iff_isZero_truncGT_obj b]
      set W := (t.truncGT b).obj T.obj₂
      have hcomp0 : T.mor₁ ≫ (t.truncGTπ b).app T.obj₂ = 0 :=
        t.zero_of_isLE_of_isGE _ b (b + 1) (by omega) inferInstance inferInstance
      rcases Triangle.yoneda_exact₂ T hT ((t.truncGTπ b).app T.obj₂) hcomp0 with ⟨g, hg⟩
      have hg0 : g = 0 := t.zero_of_isLE_of_isGE g b (b + 1) (by omega) inferInstance inferInstance
      have hπ0 : (t.truncGTπ b).app T.obj₂ = 0 := by rw [hg, hg0, comp_zero]
      exact (Limits.IsZero.iff_id_eq_zero W).mpr
        (t.from_truncGE_obj_ext (by
          change (t.truncGTπ b).app T.obj₂ ≫ 𝟙 W = (t.truncGTπ b).app T.obj₂ ≫ 0
          rw [Category.comp_id, comp_zero, hπ0]))

private lemma unbounded_exists (R : Type u) [Ring R] [Nontrivial R] [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    let t : TStructure (DerivedCategory (ModuleCat.{u} R)) := DerivedCategory.TStructure.t
    ∃ X : DerivedCategory (ModuleCat.{u} R), ¬ t.plus X ∧ ¬ t.minus X ∧ ¬ t.bounded X := by
  intro t
  let K : CochainComplex (ModuleCat.{u} R) ℤ :=
    { X := fun _ => ModuleCat.of R R
      d := fun _ _ => 0
      shape := fun _ _ _ => rfl
      d_comp_d' := fun _ _ _ _ _ => zero_comp }
  have hH_nontriv : ∀ i : ℤ, ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
      (DerivedCategory.Q.obj K)) := by
    intro i hZ
    have hZ_K : IsZero (K.homology i) :=
      hZ.of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).app K).symm
    have hZ_sc : IsZero (K.sc' (i - 1) i (i + 1)).homology :=
      hZ_K.of_iso (K.homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp)).symm
    have hZ_X : IsZero (K.X i) := by
      let S := K.sc' (i - 1) i (i + 1)
      have hSf : S.f = 0 := rfl
      have hSg : S.g = 0 := rfl
      have hwi : (𝟙 S.X₂ : S.X₂ ⟶ S.X₂) ≫ S.g = 0 := by rw [hSg, comp_zero]
      let hiK : IsLimit (KernelFork.ofι (𝟙 S.X₂) hwi) :=
        KernelFork.IsLimit.ofι (𝟙 S.X₂) hwi (fun k _ => k)
          (fun _ _ => by simp) (fun _ _ _ hm => by simpa using hm)
      have hlift0 : hiK.lift (KernelFork.ofι S.f S.zero) = 0 := by
        apply Fork.IsLimit.hom_ext hiK
        exact hSf
      have hwπ : hiK.lift (KernelFork.ofι S.f S.zero) ≫ (𝟙 S.X₂ : S.X₂ ⟶ S.X₂) = 0 := by
        rw [hlift0, zero_comp]
      let lhd : S.LeftHomologyData :=
        { K := S.X₂
          H := S.X₂
          i := 𝟙 S.X₂
          π := 𝟙 S.X₂
          wi := hwi
          hi := hiK
          wπ := hwπ
          hπ := CokernelCofork.IsColimit.ofπ (𝟙 S.X₂) hwπ (fun k _ => k)
            (fun _ _ => by simp) (fun _ _ _ hm => by simpa using hm) }
      exact hZ_sc.of_iso lhd.homologyIso.symm
    have h10 : (𝟙 (ModuleCat.of R R) : ModuleCat.of R R ⟶ ModuleCat.of R R) = 0 :=
      (Limits.IsZero.iff_id_eq_zero _).mp hZ_X
    have := congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R => f (1 : R)) h10
    exact one_ne_zero this
  have hnp : ¬ t.plus (DerivedCategory.Q.obj K) := by
    rintro ⟨a, ha⟩
    have : (DerivedCategory.Q.obj K).IsGE a := ha
    exact hH_nontriv (a - 1) (DerivedCategory.isZero_of_isGE _ a (a - 1) (by omega))
  have hnm : ¬ t.minus (DerivedCategory.Q.obj K) := by
    rintro ⟨b, hb⟩
    have : (DerivedCategory.Q.obj K).IsLE b := hb
    exact hH_nontriv (b + 1) (DerivedCategory.isZero_of_isLE _ b (b + 1) (by omega))
  exact ⟨DerivedCategory.Q.obj K, hnp, hnm, fun h => hnp h.1⟩

end OMA_mo_478954_proof

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated CategoryTheory.Pretriangulated
open scoped DirectSum

theorem OMA.solution : type_of% @OMA.S_mo_478954.main := by
  intro R _ _ _
  refine ⟨OMA_mo_478954_proof.bounded_isTriangSubcat R, ?_, OMA_mo_478954_proof.unbounded_exists R, ?_⟩
  · intro ι M _ _ _
    exact ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩
  · intro P _ _ hmin
    have hle : P ≤ DerivedCategory.TStructure.t.bounded :=
      hmin _ (OMA_mo_478954_proof.bounded_isTriangSubcat R) (fun ι M _ _ _ =>
        ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩)
    refine ⟨hle, fun htop => ?_⟩
    rcases OMA_mo_478954_proof.unbounded_exists R with ⟨X, _, _, hnb⟩
    exact hnb (hle X (by rw [htop]; trivial))
