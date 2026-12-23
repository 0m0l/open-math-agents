import OMAStatements.S_mo_235793

open Polynomial OMA.S_mo_235793

private noncomputable def cusp : Subalgebra ℚ ℚ[X] :=
  Algebra.adjoin ℚ {X ^ 2, X ^ 3}

private lemma cusp_coeff_one (p : cusp) : (p : ℚ[X]).coeff 1 = 0 := by
  refine Algebra.adjoin_induction (p := fun q _ => q.coeff 1 = 0)
    ?_ ?_ ?_ ?_ p.property
  · intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · simp [coeff_X_pow]
    · rw [Set.mem_singleton_iff.mp hq]
      simp [coeff_X_pow]
  · intro q
    change (C q).coeff 1 = 0
    simp
  · intro p q _ _ hp hq
    simp [hp, hq]
  · intro p q _ _ hp hq
    simp [mul_coeff_one, hp, hq]

private lemma not_X_pow_dvd_X_pow {j k : ℕ} (h : j < k) :
    ¬ (X : ℚ[X]) ^ k ∣ X ^ j := by
  intro hdvd
  have hzero := X_pow_dvd_iff.mp hdvd j h
  simp at hzero

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235793.main) := by
  intro proposed
  let : Algebra.FiniteType ℚ cusp :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_singleton _).insert _)
  let : IsNoetherianRing cusp := Algebra.FiniteType.isNoetherianRing ℚ cusp
  let i : cusp →+* ℚ[X] := cusp.val.toRingHom
  let ev : cusp →+* ℚ := constantCoeff.comp i
  let m := RingHom.ker ev
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective ev (by
    intro q
    refine ⟨algebraMap ℚ cusp q, ?_⟩
    change (C q).coeff 0 = q
    simp)
  let a : cusp := ⟨X ^ 2, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let f : cusp := ⟨X ^ 3, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  have ha : a ∈ m := by
    rw [RingHom.mem_ker]
    change ((X : ℚ[X]) ^ 2).coeff 0 = 0
    simp [coeff_X_pow]
  have hf : f ∈ m := by
    rw [RingHom.mem_ker]
    change ((X : ℚ[X]) ^ 3).coeff 0 = 0
    simp [coeff_X_pow]
  have ha_ne : a ≠ 0 := fun h =>
    pow_ne_zero 2 (X_ne_zero (R := ℚ)) (congrArg i h)
  have hf_ne : f ≠ 0 := fun h =>
    pow_ne_zero 3 (X_ne_zero (R := ℚ)) (congrArg i h)
  have hdiv (x : cusp) (hx : x ∈ m) : (X : ℚ[X]) ^ 2 ∣ i x := by
    rw [RingHom.mem_ker] at hx
    apply X_pow_dvd_iff.mpr
    intro j hj
    interval_cases j
    · exact hx
    · exact cusp_coeff_one x
  have hmap : Ideal.map i m ≤ Ideal.span {((X : ℚ[X]) ^ 2)} :=
    Ideal.map_le_iff_le_comap.mpr fun x hx => Ideal.mem_span_singleton.mpr (hdiv x hx)
  have hf_not : f ∉ m ^ 2 := by
    intro h
    have hmem := Ideal.mem_map_of_mem i h
    rw [Ideal.map_pow] at hmem
    have hmem' := pow_le_pow_left' hmap 2 hmem
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← pow_mul] at hmem'
    exact not_X_pow_dvd_X_pow (by decide : 3 < 4) hmem'
  have hfractions (x : cusp) (hx : x ∈ m) : ∃ b : ℚ[X], i a * b = i x := by
    obtain ⟨b, hb⟩ := hdiv x hx
    exact ⟨b, hb.symm⟩
  let B := chart i m a
  let aB : B := ⟨i a, Subring.subset_closure (Or.inl ⟨a, rfl⟩)⟩
  let fB : B := ⟨i f, Subring.subset_closure (Or.inl ⟨f, rfl⟩)⟩
  have heq : Ideal.span {fB} = saturation (Ideal.span {fB}) aB * Ideal.span {aB} := by
    simpa only [pow_one] using proposed cusp ℚ[X] i Subtype.val_injective m hm
      a f ha ha_ne hf hf_ne hfractions
      1 (by simpa only [pow_one] using hf) hf_not
  -- The chart contains X = X³ / X², so the saturation contains 1.
  let t : B := ⟨X, Subring.subset_closure (Or.inr ⟨f, hf, (pow_succ X 2).symm⟩)⟩
  have hone : (1 : B) ∈ saturation (Ideal.span {fB}) aB := by
    refine ⟨2, Ideal.mem_span_singleton.mpr ⟨t, Subtype.ext ?_⟩⟩
    change ((X : ℚ[X]) ^ 2) ^ 2 * 1 = X ^ 3 * X
    ring
  have hamem : aB ∈ Ideal.span {fB} := by
    rw [heq]
    simpa only [one_mul] using Ideal.mul_mem_mul hone (Ideal.mem_span_singleton_self aB)
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hamem
  exact not_X_pow_dvd_X_pow (by decide : 2 < 3) ⟨q.val, congrArg Subtype.val hq⟩
