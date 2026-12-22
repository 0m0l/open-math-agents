import OMAStatements.S_mo_77949

open OMA.S_mo_77949

theorem OMA.solution : type_of% @OMA.S_mo_77949.main := by
  intro V inst k F
  classical
  let R : V → Finset V := fun v => Finset.univ.filter (Reaches F v)
  have memR (v w : V) : w ∈ R v ↔ Reaches F v w := by
    simp [R]
  have subR {v w : V} (h : Reaches F v w) : R w ⊆ R v := by
    intro z hz
    exact (memR v z).mpr (h.trans ((memR w z).mp hz))
  constructor
  · constructor
    · intro v w hv hw
      have h : Reaches F v w := Relation.ReflTransGen.single hw
      change ∀ ⦃z⦄, Reaches F w z → Reaches F z w
      change ∀ ⦃z⦄, Reaches F v z → Reaches F z v at hv
      intro z hz
      exact (hv (h.trans hz)).trans h
    · intro v
      have hne : (R v).Nonempty :=
        ⟨v, (memR v v).mpr Relation.ReflTransGen.refl⟩
      obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image (R v) (fun x => (R x).card) hne
      refine ⟨w, ?_, (memR v w).mp hw⟩
      change ∀ ⦃z⦄, Reaches F w z → Reaches F z w
      intro z hz
      have heq : R z = R w :=
        Finset.eq_of_subset_of_card_le (subR hz) (hmin z (subR ((memR v w).mp hw) ((memR w z).mpr hz)))
      apply (memR z w).mp
      rw [heq]
      exact (memR w w).mpr Relation.ReflTransGen.refl
  · intro S hS v hv
    obtain ⟨w, hw, h⟩ := hS.2 v
    change ∀ ⦃z⦄, Reaches F v z → Reaches F z v at hv
    have hback := hv h
    clear hv h
    induction hback with
    | refl => exact hw
    | tail _ hstep ih => exact hS.1 ih hstep
