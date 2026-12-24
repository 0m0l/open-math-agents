import OMAStatements.S_mo_228366

theorem OMA.solution : type_of% @OMA.S_mo_228366.main := by
  classical
  intro X _ _ _
  constructor
  · intro h
    have : Finite X := finite_of_compact_of_discrete
    exact not_finite X
  intro A B C _ _ _ d e
  constructor
  · intro h x y
    constructor
    · intro hy
      let b : ∀ t, B t := Function.update (fun _ => 0) x y
      have hb : ∀ t, e t (b t) = 0 := by
        intro t
        by_cases ht : t = x
        · subst t
          simpa [b] using hy
        · simp [b, ht]
      obtain ⟨a, ha⟩ := (h b).mp hb
      exact ⟨a x, by simpa [b] using ha x⟩
    · rintro ⟨z, rfl⟩
      let a : ∀ t, A t := Function.update (fun _ => 0) x z
      have he := (h (fun t => d t (a t))).mpr ⟨a, fun _ => rfl⟩
      simpa [a] using he x
  · intro h b
    constructor
    · intro hb
      exact Classical.skolem.mp fun x => (h x (b x)).mp (hb x)
    · rintro ⟨a, ha⟩ x
      exact (h x (b x)).mpr ⟨a x, ha x⟩
