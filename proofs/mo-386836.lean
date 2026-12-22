import OMAStatements.S_mo_386836

open OMA.S_mo_386836

theorem OMA.solution : type_of% @OMA.S_mo_386836.main := by
  intro p l hp hl hne
  refine ⟨inferInstance, ?_, ?_⟩
  · apply isUnit_iff_ne_zero.mpr
    intro hz
    exact hne ((Nat.prime_dvd_prime_iff_eq hp.out hl).mp
      ((CharP.cast_eq_zero_iff (FunctionField p) p l).mp hz)).symm
  let f : RatFunc (ZMod p) →+* Constants p := algebraMap _ _
  let g : Constants p →+* FunctionField p := algebraMap _ _
  let t : Constants p := f RatFunc.X
  have ht : t ≠ 0 := (map_ne_zero f).mpr RatFunc.X_ne_zero
  refine ⟨Units.mk0 (g t) ((map_ne_zero g).mpr ht), ?_, ?_⟩
  · intro n
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq t (pow_pos hl.pos n)
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, zero_pow (pow_ne_zero n hl.ne_zero)] at hz
      exact ht hz.symm
    refine ⟨Units.mk0 (g z) ((map_ne_zero g).mpr hz0), ?_⟩
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [← map_pow, hz]
  · intro m hm h
    have h1 : (g t) ^ m = 1 := by
      simpa using congrArg (fun u : (FunctionField p)ˣ => (u : FunctionField p)) h
    have h2 : t ^ m = 1 := g.injective (by simpa using h1)
    have h3 : (RatFunc.X : RatFunc (ZMod p)) ^ m = 1 :=
      f.injective (by simpa [t] using h2)
    have h4 : (Polynomial.X : Polynomial (ZMod p)) ^ m = 1 :=
      (RatFunc.algebraMap_injective (ZMod p)) (by
        simpa [RatFunc.algebraMap_X] using h3)
    exact hm.ne' (by simpa using congrArg Polynomial.natDegree h4)
