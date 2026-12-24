import OMAStatements.S_mo_403451

open OMA.S_mo_403451

theorem OMA.solution : type_of% @OMA.S_mo_403451.main := by
  intro k _ _ P hP K _ _ j hdense hsmall hunit L _ _ _ hext θ hθ
  obtain ⟨p, hp, n, hprime, hcard⟩ := FiniteField.card' k
  letI : CharP k p := hp
  letI : Fact p.Prime := ⟨hprime⟩
  letI : CharP K p := charP_of_injective_ringHom j.injective p
  letI : CharP L p := charP_of_injective_ringHom (algebraMap K L).injective p
  let s : L →+* L := iterateFrobenius L p (n : ℕ)
  have hs (z : L) : s z = z ^ Fintype.card k := by
    rw [hcard]
    rfl
  let f : L →+* UniformSpace.Completion L := UniformSpace.Completion.coeRingHom
  refine ⟨fun z => z ^ Fintype.card k, continuous_id.pow _, ?_, s, hs, ?_⟩
  · intro x
    change f (algebraMap K L x) ^ Fintype.card k = f (algebraMap K L (θ x))
    rw [hθ, map_pow, map_pow]
  · intro z
    change f z ^ Fintype.card k = f (s z)
    rw [hs, map_pow]
