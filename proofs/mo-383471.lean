import OMAStatements.S_mo_383471

/-! Recursion determines the images of the generators, and the free-monoid
universal property extends those images to a unique homomorphism. -/

theorem OMA.solution : type_of% @OMA.S_mo_383471.main := by
  intro M _ s a
  let b : ℕ → M := Nat.rec a (fun _ x => s x)
  refine ⟨FreeMonoid.lift b, ⟨rfl, fun _ => rfl⟩, ?_⟩
  intro h hh
  apply FreeMonoid.lift.symm.injective
  funext n
  change h (FreeMonoid.of n) = b n
  induction n with
  | zero => exact hh.1
  | succ n ih => rw [hh.2 n, ih]
