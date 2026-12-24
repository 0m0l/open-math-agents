import OMAStatements.S_mo_356351

open OMA.S_mo_356351

private def mo356351SignHom : Multiplicative (ZMod 2) →* ℤˣ where
  toFun x := if x.toAdd = 0 then 1 else -1
  map_one' := by decide
  map_mul' x y := by
    change (if x.toAdd + y.toAdd = 0 then (1 : ℤˣ) else -1) =
      (if x.toAdd = 0 then 1 else -1) * (if y.toAdd = 0 then 1 else -1)
    generalize x.toAdd = a
    generalize y.toAdd = b
    fin_cases a <;> fin_cases b <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_356351.main := by
  intro A _ _
  classical
  constructor
  · rintro ⟨χ, hχ⟩
    have hx : ∃ x, χ x ≠ 1 := by
      by_contra! h
      apply hχ
      apply MonoidHom.ext
      intro x
      exact h x
    obtain ⟨x, hx⟩ := hx
    have hn : χ x = -1 := (Int.units_eq_one_or (χ x)).resolve_left hx
    have ho : orderOf (χ x) = 2 := by
      apply orderOf_eq_prime _ hx
      rw [hn]
      simp
    have hd := orderOf_map_dvd χ x
    rw [ho] at hd
    exact dvd_trans hd (orderOf_dvd_card (x := x))
  · intro h
    obtain ⟨ι, inst, n, hn, ⟨e⟩⟩ :=
      CommGroup.equiv_prod_multiplicative_zmod_of_finite A
    letI : ∀ i, NeZero (n i) := fun i => ⟨by have := hn i; omega⟩
    have hc : Fintype.card A = ∏ i, n i := by
      rw [Fintype.card_congr e.toEquiv]
      simp
    rw [hc] at h
    obtain ⟨i, _, hi⟩ := ((Nat.prime_iff.mp Nat.prime_two).dvd_finsetProd_iff n).mp h
    let f := (ZMod.castHom hi (ZMod 2)).toAddMonoidHom.toMultiplicative
    let χ := mo356351SignHom.comp (f.comp ((Pi.evalMonoidHom _ i).comp e.toMonoidHom))
    refine ⟨χ, ?_⟩
    intro he
    have hs : Function.Surjective f := ZMod.castHom_surjective hi
    obtain ⟨z, hz⟩ := hs (Multiplicative.ofAdd (1 : ZMod 2))
    let a := e.symm (Function.update 1 i z)
    have ha : χ a = mo356351SignHom (Multiplicative.ofAdd (1 : ZMod 2)) := by
      change mo356351SignHom (f ((e a) i)) = _
      simp [a, hz]
    rw [he] at ha
    change (1 : ℤˣ) = mo356351SignHom (Multiplicative.ofAdd (1 : ZMod 2)) at ha
    exact (by decide : (1 : ℤˣ) ≠ mo356351SignHom (Multiplicative.ofAdd (1 : ZMod 2))) ha
