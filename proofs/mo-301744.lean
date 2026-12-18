import OMAStatements.S_mo_301744
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_301744.main := by
  intro codes leTest hc hrefl hanti
  have hdisc : DiscreteTopology codes := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have h1 : IsOpen {y : codes | leTest (x, y) = true} :=
      (isOpen_discrete ({true} : Set Bool)).preimage
        (hc.comp (Continuous.prodMk_right x))
    have h2 : IsOpen {y : codes | leTest (y, x) = true} :=
      (isOpen_discrete ({true} : Set Bool)).preimage
        (hc.comp (Continuous.prodMk_left x))
    have : ({x} : Set codes) = {y : codes | leTest (x, y) = true} ∩ {y : codes | leTest (y, x) = true} := by
      ext y
      constructor
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨hrefl y, hrefl y⟩
      · rintro ⟨h1, h2⟩
        exact (hanti x y h1 h2).symm
    rw [this]
    exact h1.inter h2
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance
