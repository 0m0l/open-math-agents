import OMAStatements.S_mo_383048

section

open OMA.S_mo_383048 Polynomial

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The polynomial `X^2 + X + 1` has no root in the 2-adic field.
adapted from `no_root` in proofs/mo-370696.lean. -/
private lemma no_root_two (t : ℚ_[2]) : t ^ 2 + t + 1 ≠ 0 := by
  intro h
  have ht : ‖t‖ ≤ 1 := by
    by_contra hlt
    have ht' : 1 < ‖t‖ := lt_of_not_ge hlt
    have h1 : ‖t + 1‖ ≤ ‖t‖ := by
      simpa [max_eq_left ht'.le] using Padic.nonarchimedean t 1
    have h2 : t ^ 2 = -(t + 1) := by linear_combination h
    have h3 : ‖t‖ ^ 2 ≤ ‖t‖ := by
      calc
        ‖t‖ ^ 2 = ‖t ^ 2‖ := (norm_pow _ _).symm
        _ = ‖t + 1‖ := by rw [h2, norm_neg]
        _ ≤ ‖t‖ := h1
    nlinarith
  let s : ℤ_[2] := ⟨t, ht⟩
  have hs : s ^ 2 + s + 1 = 0 := by
    apply Subtype.ext
    show ((s ^ 2 + s + 1 : ℤ_[2]) : ℚ_[2]) = ((0 : ℤ_[2]) : ℚ_[2])
    push_cast
    exact h
  have hz := congrArg (PadicInt.toZMod (p := 2)) hs
  simp only [map_add, map_pow, map_one, map_zero] at hz
  generalize PadicInt.toZMod s = z at hz
  revert z
  decide

/-- The simple root `2` modulo `7` lifts to a 7-adic integer. -/
private lemma exists_root_seven : ∃ z : ℤ_[7], z ^ 2 + z + 1 = 0 := by
  let F : ℤ_[7][X] := X ^ 2 + X + 1
  have hval : F.aeval (2 : ℤ_[7]) = (7 : ℤ_[7]) := by
    norm_num [F]
  have hderiv : F.derivative.aeval (2 : ℤ_[7]) = (5 : ℤ_[7]) := by
    norm_num [F, Polynomial.derivative_X_pow]
  have hnorm : ‖F.aeval (2 : ℤ_[7])‖ < ‖F.derivative.aeval (2 : ℤ_[7])‖ ^ 2 := by
    rw [hval, hderiv]
    have h5 : ‖(5 : ℤ_[7])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
    rw [h5, one_pow]
    exact PadicInt.norm_natCast_lt_one_iff.mpr (dvd_refl 7)
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  exact ⟨z, by simpa [F] using hz⟩

theorem OMA.solution : type_of% @OMA.S_mo_383048.main := by
  rintro ⟨S, _, _, h⟩
  let M (p : ℕ) : Submonoid S := (denominators p).map (Int.castRingHom S)
  obtain ⟨e₂⟩ := h 2
  obtain ⟨e₇⟩ := h 7
  let f : S →+* ℚ_[2] :=
    PadicInt.Coe.ringHom.comp (e₂.toRingHom.comp (algebraMap S (Localization (M 2))))
  -- Each denominator is a nonzero integer and becomes a unit in the 2-adic field.
  have hunit (s : M 7) : IsUnit (f s) := by
    rcases s with ⟨s, hs⟩
    rcases Submonoid.mem_map.mp hs with ⟨n, hn, rfl⟩
    change IsUnit (f (n : S))
    rw [map_intCast, isUnit_iff_ne_zero, Int.cast_ne_zero]
    intro hn0
    subst n
    change IsUnit (Int.castRingHom (ZMod 7) 0) at hn
    exact not_isUnit_zero (M₀ := ZMod 7) (by simpa only [map_zero] using hn)
  let g : ℤ_[7] →+* ℚ_[2] :=
    (IsLocalization.lift (M := M 7) hunit).comp e₇.symm.toRingHom
  obtain ⟨z, hz⟩ := exists_root_seven
  exact no_root_two (g z) (by simpa using congrArg g hz)

end
