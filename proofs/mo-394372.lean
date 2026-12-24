import OMAStatements.S_mo_394372
import Mathlib

open OMA.S_mo_394372

universe u

private lemma subsingleton_measurableSet {α : Type*} [Subsingleton α] [MeasurableSpace α]
    (s : Set α) : MeasurableSet s := by
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · exact MeasurableSet.empty
  · have : s = Set.univ := Set.eq_univ_iff_forall.mpr fun y => by
      rwa [Subsingleton.elim y x]
    rw [this]
    exact MeasurableSet.univ

private lemma main_proof :
    IsTestSpace PUnit.{u + 1} ∧
    ¬ @IsTestSpace (ULift.{u} (Fin 3)) ⊥ ∧
    ∀ (X Y : Type u) [MeasurableSpace X] [MeasurableSpace Y] (f : X → Y),
      Measurable f ↔
        ∀ (A : Type u) [MeasurableSpace A], IsTestSpace A →
          ∀ a : A → X, Measurable a → Measurable (f ∘ a) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · right
    refine ⟨PEmpty.{u + 1}, Set.univ, ⟨?_⟩⟩
    exact
      { toFun := fun _ => ⟨fun x => PEmpty.elim x, Set.mem_univ _⟩
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun y => Subtype.ext (funext fun x => PEmpty.elim x)
        measurable_toFun := fun s _ => subsingleton_measurableSet _
        measurable_invFun := fun s _ => subsingleton_measurableSet _ }
  · rintro (h | ⟨I, S, ⟨e⟩⟩)
    · rcases h with ⟨e⟩
      have hcard := Fintype.card_congr (@MeasurableEquiv.toEquiv _ _ ⊥ ⊥ e)
      simp at hcard
    · let x₀ : S := e ⟨0⟩
      let x₁ : S := e ⟨1⟩
      have hne : x₀ ≠ x₁ := fun h => by
        have hinj := (@MeasurableEquiv.toEquiv _ _ ⊥ _ e).injective h
        simp at hinj
      have hne' : x₀.1 ≠ x₁.1 := fun h => hne (Subtype.ext h)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne'
      let U : Set S := { z : S | z.1 i = x₀.1 i }
      have hU : MeasurableSet U :=
        (measurableSet_singleton (x₀.1 i)).preimage
          ((measurable_pi_apply i).comp measurable_subtype_coe)
      have hpre : @MeasurableSet (ULift.{u} (Fin 3)) ⊥ (e ⁻¹' U) :=
        @MeasurableEquiv.measurable_toFun _ _ ⊥ _ e U hU
      rw [MeasurableSpace.measurableSet_bot_iff] at hpre
      rcases hpre with h | h
      · have hx₀ : (⟨0⟩ : ULift.{u} (Fin 3)) ∈ e ⁻¹' U := rfl
        rw [h] at hx₀
        exact hx₀
      · have hx₁ : (⟨1⟩ : ULift.{u} (Fin 3)) ∈ e ⁻¹' U := by
          rw [h]
          exact Set.mem_univ _
        exact hi.symm hx₁
  · intro X Y _ _ f
    constructor
    · intro hf A _ _ a ha
      exact hf.comp ha
    · intro htest B hB
      let I : Type u := { s : Set X // MeasurableSet s }
      let φ : X → (I → Bool) := fun x s => if x ∈ s.1 then true else false
      have hφ_meas : Measurable φ := by
        refine measurable_pi_iff.mpr fun s => ?_
        exact Measurable.ite s.2 measurable_const measurable_const
      have hsat : ∀ x₁ x₂ : X, φ x₁ = φ x₂ → (f x₁ ∈ B ↔ f x₂ ∈ B) := by
        intro x₁ x₂ hφ
        let a : ULift.{u} Bool → X := fun b => if b.down then x₁ else x₂
        have ha_meas : @Measurable (ULift.{u} Bool) X ⊥ _ a := by
          intro U hU
          rw [MeasurableSpace.measurableSet_bot_iff]
          have heq : x₁ ∈ U ↔ x₂ ∈ U := by
            have h := congrFun hφ ⟨U, hU⟩
            dsimp [φ] at h
            by_cases hx1 : x₁ ∈ U <;> by_cases hx2 : x₂ ∈ U <;> simp_all
          by_cases hx1 : x₁ ∈ U
          · right
            ext b
            simp only [Set.mem_preimage, Set.mem_univ, iff_true, a]
            split_ifs <;> [exact hx1; exact heq.mp hx1]
          · left
            ext b
            simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, a]
            split_ifs <;> [exact hx1; exact fun h => hx1 (heq.mpr h)]
        have hbot_test : @IsTestSpace (ULift.{u} Bool) ⊥ :=
          Or.inl ⟨@MeasurableEquiv.refl (ULift.{u} Bool) ⊥⟩
        have hfa := @htest (ULift.{u} Bool) ⊥ hbot_test a ha_meas
        have hpre := hfa hB
        rw [MeasurableSpace.measurableSet_bot_iff] at hpre
        rcases hpre with h | h
        · have h1 : (⟨true⟩ : ULift.{u} Bool) ∉ (f ∘ a) ⁻¹' B := by rw [h]; exact id
          have h2 : (⟨false⟩ : ULift.{u} Bool) ∉ (f ∘ a) ⁻¹' B := by rw [h]; exact id
          simp [a] at h1 h2
          exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
        · have h1 : (⟨true⟩ : ULift.{u} Bool) ∈ (f ∘ a) ⁻¹' B := by rw [h]; exact Set.mem_univ _
          have h2 : (⟨false⟩ : ULift.{u} Bool) ∈ (f ∘ a) ⁻¹' B := by rw [h]; exact Set.mem_univ _
          simp [a] at h1 h2
          exact ⟨fun _ => h2, fun _ => h1⟩
      let S : Set (I → Bool) := Set.range φ
      have hS_ex : ∀ y : S, ∃ x : X, φ x = y.1 := fun y => y.2
      let a : S → X := fun y => Classical.choose (hS_ex y)
      have ha_spec : ∀ y : S, φ (a y) = y.1 := fun y => Classical.choose_spec (hS_ex y)
      have ha_meas : Measurable a := by
        intro U hU
        have heq : a ⁻¹' U = Subtype.val ⁻¹' (Function.eval ⟨U, hU⟩ ⁻¹' ({true} : Set Bool)) := by
          ext y
          simp only [Set.mem_preimage, Function.eval, Set.mem_singleton_iff]
          have h := congrFun (ha_spec y) ⟨U, hU⟩
          dsimp [φ] at h
          by_cases haU : a y ∈ U <;> simp_all
        rw [heq]
        exact (measurableSet_singleton true).preimage
          ((measurable_pi_apply (⟨U, hU⟩ : I)).comp measurable_subtype_coe)
      have hS_test : IsTestSpace S :=
        Or.inr ⟨I, S, ⟨MeasurableEquiv.refl S⟩⟩
      have hfa := htest S hS_test a ha_meas
      have hfaB : MeasurableSet ((f ∘ a) ⁻¹' B) := hfa hB
      obtain ⟨W, hW, hW_eq⟩ := MeasurableSpace.measurableSet_comap.mp hfaB
      have hpre_eq : f ⁻¹' B = φ ⁻¹' W := by
        ext x
        let y : S := ⟨φ x, x, rfl⟩
        have hxy : f (a y) ∈ B ↔ f x ∈ B := hsat (a y) x (ha_spec y)
        change f x ∈ B ↔ φ x ∈ W
        rw [← hxy]
        have hy : y ∈ Subtype.val ⁻¹' W ↔ φ x ∈ W := Iff.rfl
        rw [← hy, hW_eq]
        rfl
      rw [hpre_eq]
      exact hW.preimage hφ_meas

theorem OMA.solution : type_of% @OMA.S_mo_394372.main := main_proof
