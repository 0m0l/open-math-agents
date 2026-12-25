import OMAStatements.S_mo_373622

open OMA.S_mo_373622 MvPolynomial

private theorem recoverFraction {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (x y : R) (h : IsRelPrime x y) (hx : x ≠ 0) (q : FractionRing R)
    (hq : inLocAway x q) (hq' : inLocAway y q) :
    ∃ r : R, algebraMap R (FractionRing R) r = q := by
  obtain ⟨a, m, ha⟩ := hq
  obtain ⟨b, k, hb⟩ := hq'
  let F := algebraMap R (FractionRing R)
  have hinj := IsFractionRing.injective R (FractionRing R)
  have eq : a * y ^ k = b * x ^ m := by
    apply hinj
    simp only [map_mul]
    rw [← ha, ← hb]
    ring
  have hdiv : x ^ m ∣ a := by
    apply h.pow.dvd_of_dvd_mul_right
    rw [eq]
    exact dvd_mul_left _ _
  obtain ⟨r, hr⟩ := hdiv
  refine ⟨r, ?_⟩
  have hne : F (x ^ m) ≠ 0 := by
    exact fun hz => pow_ne_zero m hx (hinj (hz.trans F.map_zero.symm))
  apply mul_right_cancel₀ hne
  change F r * F (x ^ m) = q * F (x ^ m)
  rw [ha, hr, map_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_373622.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ _ _ S hfin q hq
    letI := hfin
    have hi : IsIntegral R (⟨q, hq⟩ : S) := Algebra.IsIntegral.isIntegral _
    exact IsIntegrallyClosed.isIntegral_iff.mp (hi.map S.val)
  · intro R _ _ _ x y h hx _ q ha hb
    exact recoverFraction x y h hx q ha hb
  · intro K _ n hn
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by
      intro he
      have := congrArg Fin.val he
      simp [i, j] at this
    change IsRelPrime (X i : MvPolynomial (Fin n) K) (X j) ∧ _
    have hp : IsRelPrime (X i : MvPolynomial (Fin n) K) (X j) := by
      apply (MvPolynomial.X_prime (i := i)).irreducible.isRelPrime_iff_not_dvd.mpr
      intro hd
      let f := eval (fun l : Fin n => if l = i then (0 : K) else 1)
      have hh := map_dvd f hd
      simpa [f, Ne.symm hij] using hh
    exact ⟨hp, fun q ha hb => recoverFraction _ _ hp (X_ne_zero i) q ha hb⟩
  · intro R S _ _ _ f g hcomp hg him
    refine ⟨RingEquiv.ofBijective f ⟨?_, ?_⟩⟩
    · intro a b hab
      apply IsFractionRing.injective R (FractionRing R)
      simpa only [hcomp] using congrArg g hab
    · intro s
      obtain ⟨r, hr⟩ := him s
      exact ⟨r, hg ((hcomp r).trans hr)⟩
  · intro K _ h
    obtain ⟨r, hr⟩ := h
    let P := MvPolynomial (Fin 1) K
    let F := algebraMap P (FractionRing P)
    have hinj := IsFractionRing.injective P (FractionRing P)
    have hX : F (X 0) ≠ 0 := by
      exact fun h => X_ne_zero 0 (hinj (h.trans F.map_zero.symm))
    have hr' : r * X 0 = 1 := by
      apply hinj
      rw [map_mul, map_one, hr, inv_mul_cancel₀ hX]
    have hzero := congrArg (eval (fun _ : Fin 1 => (0 : K))) hr'
    simpa using hzero
