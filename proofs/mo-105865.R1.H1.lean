import OMAReductions.R_mo_105865_R1

/- Localize at the kernel of the chosen field-valued point.
Clearing a denominator outside this prime produces an annihilator
which remains nonzero even after evaluating at the point. -/

theorem OMA.solution : OMA.R_mo_105865_R1.H1 := by
  intro R K ring field f vanish
  let P := RingHom.ker f
  letI : P.IsPrime := RingHom.ker_isPrime f
  let A := Localization.AtPrime P
  have inv (s : P.primeCompl) : IsUnit (f s) :=
    isUnit_iff_ne_zero.mpr fun h => s.property (RingHom.mem_ker.mpr h)
  let h : A →+* K := IsLocalization.lift inv
  have fact : h.comp (algebraMap R A) = f := by
    ext x
    exact IsLocalization.lift_eq inv x
  have z : algebraMap R A 2 = 0 := by
    rw [map_ofNat]
    exact vanish A (algebraMap R A) h fact
  obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl A (2:R)).mp z
  exact ⟨s,fun e => s.property (show (s:R) ∈ P by rw [e];exact P.zero_mem),by rw [mul_comm];exact hs⟩
