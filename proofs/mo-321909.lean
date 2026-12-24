import OMAStatements.S_mo_321909

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

private abbrev Target := Set (Fin 4)

private inductive Source
  | single0 | single1 | single2 | single3 | pair01 | pair12 | full
  deriving DecidableEq

private instance : Fintype Source where
  elems := {.single0, .single1, .single2, .single3, .pair01, .pair12, .full}
  complete a := by cases a <;> decide

private def points : Source → Finset (Fin 4)
  | .single0 => {0}
  | .single1 => {1}
  | .single2 => {2}
  | .single3 => {3}
  | .pair01 => {0, 1}
  | .pair12 => {1, 2}
  | .full => {0, 1, 2, 3}

private instance : Preorder Source := Preorder.lift points

private theorem include_monotone : Monotone (fun a => ((points a : Finset (Fin 4)) : Target)) := by
  intro a b hab
  exact Finset.coe_subset.mpr hab

private def inclusion : Source ⥤ Target := include_monotone.functor

private def includeFullyFaithful : inclusion.FullyFaithful where
  preimage f := homOfLE (Finset.coe_subset.mp f.le)
  map_preimage _ := Subsingleton.elim _ _
  preimage_map _ := Subsingleton.elim _ _

private def singletonObject : Fin 4 → Source := ![.single0, .single1, .single2, .single3]

private theorem include_singleton (i : Fin 4) : inclusion.obj (singletonObject i) = {i} := by
  change ((points (singletonObject i) : Finset (Fin 4)) : Target) = {i}
  fin_cases i <;> simp [singletonObject, points]

private theorem includeDense : inclusion.IsDense := by
  rw [Functor.isDense_iff_nonempty_isPointwiseLeftKanExtension]
  refine ⟨fun b => Preorder.isColimitOfIsLUB _ _ ?_⟩
  change IsLUB (Set.range fun a : CostructuredArrow inclusion b => inclusion.obj a.left) b
  constructor
  · rintro _ ⟨a, rfl⟩
    exact a.hom.le
  · intro S hS i hi
    have h : inclusion.obj (singletonObject i) ≤ b := by
      rw [include_singleton]
      exact Set.singleton_subset_iff.mpr hi
    have hsub := hS (Set.mem_range_self (CostructuredArrow.mk (homOfLE h)))
    have hi' : i ∈ inclusion.obj (singletonObject i) := by simp [include_singleton]
    exact hsub hi'

private theorem targetCocomplete : HasColimits Target where
  has_colimits_of_shape _J :=
    { has_colimit := fun F => (Preorder.hasColimit_iff_hasLUB F).mpr ⟨_, isLUB_sSup _⟩ }

private def close : Source → Source
  | .single2 => .pair12
  | .pair01 => .full
  | a => a

private theorem close_monotone : Monotone close := by
  have h : ∀ a b : Source, points a ⊆ points b → points (close a) ⊆ points (close b) := by
    decide
  intro a b hab
  exact h a b hab

private theorem close_extensive (a : Source) : a ≤ close a := by
  have h : ∀ a : Source, points a ⊆ points (close a) := by decide
  exact h a

private theorem close_idempotent (a : Source) : close (close a) ≤ close a := by
  have h : ∀ a : Source, points (close (close a)) ⊆ points (close a) := by decide
  exact h a

private def T : Monad Source where
  toFunctor := close_monotone.functor
  η := { app a := homOfLE (close_extensive a), naturality := by intros; apply Subsingleton.elim }
  μ := { app a := homOfLE (close_idempotent a), naturality := by intros; apply Subsingleton.elim }
  assoc _ := Subsingleton.elim _ _
  left_unit _ := Subsingleton.elim _ _
  right_unit _ := Subsingleton.elim _ _

private def extendObject (b : Target) : Target :=
  {i | ∃ a : Source, inclusion.obj a ⊆ b ∧ i ∈ inclusion.obj (close a)}

private theorem extend_monotone : Monotone extendObject := by
  rintro b b' h i ⟨a, ha, hi⟩
  exact ⟨a, ha.trans h, hi⟩

private def extend : Target ⥤ Target := extend_monotone.functor

private def extensionUnit : T.toFunctor ⋙ inclusion ⟶ inclusion ⋙ extend where
  app a := homOfLE (by intro i hi; exact ⟨a, Set.Subset.rfl, hi⟩)
  naturality := by intros; apply Subsingleton.elim

private theorem extendIsLeftKan : extend.IsLeftKanExtension extensionUnit := by
  have h : (LeftExtension.mk extend extensionUnit).IsPointwiseLeftKanExtension := by
    intro b
    refine Preorder.isColimitOfIsLUB _ _ ?_
    change IsLUB (Set.range fun a : CostructuredArrow inclusion b =>
      inclusion.obj (close a.left)) (extendObject b)
    constructor
    · rintro _ ⟨a, rfl⟩ i hi
      exact ⟨a.left, a.hom.le, hi⟩
    · intro S hS i hi
      obtain ⟨a, ha, hmem⟩ := hi
      exact hS (Set.mem_range_self (CostructuredArrow.mk (homOfLE ha))) hmem
  exact h.isLeftKanExtension

private def testObject : Target := (({0, 2} : Finset (Fin 4)) : Target)

private theorem missing_after_one : (3 : Fin 4) ∉ extendObject testObject := by
  have checked : ∀ a : Source, points a ⊆ {0, 2} → (3 : Fin 4) ∉ points (close a) := by
    decide
  rintro ⟨a, ha, hi⟩
  exact checked a (Finset.coe_subset.mp ha) hi

private theorem present_after_two : (3 : Fin 4) ∈ extendObject (extendObject testObject) := by
  refine ⟨.pair01, ?_, ?_⟩
  · intro i hi
    change i ∈ ({0, 1} : Finset (Fin 4)) at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · refine ⟨.single0, Finset.coe_subset.mpr (by decide), ?_⟩
      change (0 : Fin 4) ∈ points (close .single0)
      decide
    · refine ⟨.single2, Finset.coe_subset.mpr (by decide), ?_⟩
      change (1 : Fin 4) ∈ points (close .single2)
      decide
  · change (3 : Fin 4) ∈ points (close .pair01)
    decide

theorem OMA.solution : type_of% @OMA.S_mo_321909.main := by
  refine ⟨Source, inferInstance, targetCocomplete, inclusion, T, extend, extensionUnit,
    ⟨includeFullyFaithful⟩, includeDense, extendIsLeftKan, ?_⟩
  rintro ⟨S, ⟨e⟩⟩
  let f : extend.obj (extend.obj testObject) ⟶ extend.obj testObject :=
    e.inv.app (extend.obj testObject) ≫ S.toFunctor.map (e.inv.app testObject) ≫
      S.μ.app testObject ≫ e.hom.app testObject
  exact missing_after_one (f.le present_after_two)
