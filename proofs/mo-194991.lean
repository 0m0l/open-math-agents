import OMAStatements.S_mo_194991

open MeasureTheory
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_194991.main := by
  constructor
  · intro Ω m d 𝓕 f hcontinuous
    constructor
    · intro hsections X hX T
      let : MeasurableSpace (Set.Iic T × Ω) := Subtype.instMeasurableSpace.prod (𝓕 T)
      have hjoint : Measurable (fun p : (Fin d → ℝ) × (Set.Iic T × Ω) =>
          f p.1 p.2.1 p.2.2) :=
        measurable_uncurry_of_continuous_of_measurable
          (fun (p : Set.Iic T × Ω) => hcontinuous p.1 p.2) (fun x => hsections x T)
      exact hjoint.comp ((hX T).prodMk measurable_id)
    · intro hsubstitution x
      exact hsubstitution (fun _ _ => x) (isProgressive_const 𝓕 x)
  · let 𝓕 : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool) := Filtration.const ℝ≥0 ⊥ bot_le
    refine ⟨𝓕, fun _ _ b => if b then 1 else 0, fun _ _ => 0,
      fun _ _ => continuous_const, isProgressive_const 𝓕 0, ?_⟩
    intro h
    have h₀ : Measurable[⊥] (fun b : Bool => if b then (1 : ℝ) else 0) := h.adapted 0
    have hset : MeasurableSet[⊥] ({true} : Set Bool) := by
      convert h₀ (measurableSet_singleton (1 : ℝ)) using 1
      ext b
      cases b <;> simp
    rcases MeasurableSpace.measurableSet_bot_iff.mp hset with hempty | huniv
    · have htrue : true ∈ ({true} : Set Bool) := by simp
      rw [hempty] at htrue
      exact htrue
    · have hfalse : false ∉ ({true} : Set Bool) := by simp
      rw [huniv] at hfalse
      exact hfalse (Set.mem_univ false)
