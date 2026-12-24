import OMAStatements.S_mo_286171
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286171.main := by
  intro K X Y Z _ _ _ _ _ _ u v c hu hud hv hvd h
  have us : Function.Surjective u := by
    have := (Set.finite_range u).isClosed.closure_eq
    rw [hud.closure_range] at this
    exact Set.range_eq_univ.mp this.symm
  have vs : Function.Surjective v := by
    have := (Set.finite_range v).isClosed.closure_eq
    rw [hvd.closure_range] at this
    exact Set.range_eq_univ.mp this.symm
  have : Finite Y := Finite.of_surjective u us
  have : Finite Z := Finite.of_surjective v vs
  have bij : Function.Bijective c := by
    constructor
    · intro a b hab
      obtain ⟨f, rfl⟩ := vs a
      obtain ⟨g, rfl⟩ := vs b
      congr 1
      funext k
      apply hu
      rw [← h, ← h, hab]
    · intro g
      choose f hf using fun k => us (g k)
      exact ⟨v f, funext fun k => (h f k).trans (hf k)⟩
  let e := Equiv.ofBijective c bij
  exact ⟨⟨e, continuous_of_discreteTopology, continuous_of_discreteTopology⟩, rfl⟩
