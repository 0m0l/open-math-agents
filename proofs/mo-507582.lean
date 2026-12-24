import OMAStatements.S_mo_507582

open OMA.S_mo_507582
open TopologicalSpace


noncomputable def pointSections (K : Subfield ℝ) (U : Opens PUnit) : Subring C(U, ℝ) where
  carrier := {f | ∀ x, f x ∈ K}
  zero_mem' := fun _ => K.zero_mem
  one_mem' := fun _ => K.one_mem
  add_mem' hf hg := fun x => K.add_mem (hf x) (hg x)
  mul_mem' hf hg := fun x => K.mul_mem (hf x) (hg x)
  neg_mem' hf := fun x => K.neg_mem (hf x)

private theorem pointUnit (K : Subfield ℝ) {U : Opens PUnit}
    (x : U) (f : C(U, ℝ)) (hf : f ∈ pointSections K U)
    (hn : f x ≠ 0) : UnitNear (pointSections K) x f := by
  refine ⟨U, le_rfl, x.property, ContinuousMap.const U (f x)⁻¹, ?_, ?_⟩
  · change ∀ y : U, (f x)⁻¹ ∈ K
    exact fun _ => K.inv_mem (hf x)
  · ext y
    have hy : y = x := Subsingleton.elim _ _
    subst y
    change f x * (f x)⁻¹ = 1
    exact mul_inv_cancel₀ hn

noncomputable def pointSheaf (K : Subfield ℝ) : FunctionSheaf PUnit where
  sections := pointSections K
  restrict_mem := by
    intro U V i f hf x
    exact hf ⟨x, i x.property⟩
  mem_of_locally h := by
    intro x
    obtain ⟨V, i, hx, hf⟩ := h x
    exact hf ⟨x, hx⟩
  stalk_local := by
    intro U x f hf
    by_cases hz : f x = 0
    · right
      apply pointUnit K x (1 - f)
      · exact sub_mem (one_mem _) hf
      · change 1 - f x ≠ 0
        simp [hz]
    · exact Or.inl (pointUnit K x f hf hz)

private theorem allPreserve (K : Subfield ℝ) (U V : Opens PUnit)
    (e : U ≃ₜ V) : e ∈ preservingHomeomorphisms (pointSheaf K) U V := by
  intro f
  change (∀ y : V, f y ∈ K) ↔ (∀ x : U, f (e x) ∈ K)
  constructor
  · exact fun h x => h (e x)
  · intro h y
    simpa using h (e.symm y)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507582.main) := by
  intro h
  let K : Subfield ℝ := (Rat.castHom ℝ).fieldRange
  have he : preservingHomeomorphisms (pointSheaf K) =
      preservingHomeomorphisms (pointSheaf ⊤) := by
    funext U V
    ext e
    exact ⟨fun _ => allPreserve ⊤ U V e, fun _ => allPreserve K U V e⟩
  have hs : pointSheaf K = pointSheaf ⊤ := h PUnit he
  let U : Opens PUnit := ⊤
  let f : C(U, ℝ) := ContinuousMap.const U (Real.sqrt 2)
  have hf : f ∈ (pointSheaf (⊤ : Subfield ℝ)).sections U := by
    change ∀ x : U, f x ∈ (⊤ : Subfield ℝ)
    simp
  rw [← hs] at hf
  have hm : Real.sqrt 2 ∈ K := hf ⟨PUnit.unit, by trivial⟩
  exact irrational_sqrt_two hm

