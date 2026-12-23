import OMAStatements.S_mo_514532

-- Problem: Galois elements preserving rational Betti cohomology
-- Upstream: formal-conjectures statements/mo-514532.lean:0 (declaration OMA.S_mo_514532.main)
-- Credit: @cenyejinxi (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Helper: if `K` is algebraically closed and `ι : K →+* ℂ`, then every complex root of a
-- nonzero rational polynomial lies in the image of `ι` (the roots in `K` map onto the roots
-- in `ℂ`, because the polynomial already splits over `K`).
theorem OMA.mo514532_mem_range {K : Type*} [Field K] [Algebra ℚ K] [IsAlgClosed K]
    (ι : K →+* ℂ) (p : Polynomial ℚ) (hp : p ≠ 0) (z : ℂ) (hz : Polynomial.aeval z p = 0) :
    ∃ y : K, ι y = z := by
  set pK : Polynomial K := p.map (algebraMap ℚ K) with hpK
  have hroots : Multiset.card pK.roots = pK.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hmap := Polynomial.roots_map_of_injective_of_card_eq_natDegree ι.injective hroots
  have hpC : pK.map ι = p.map (algebraMap ℚ ℂ) := by
    rw [hpK, Polynomial.map_map]
    congr 1
    exact Subsingleton.elim _ _
  have hz' : z ∈ (pK.map ι).roots := by
    rw [hpC, Polynomial.mem_roots (Polynomial.map_ne_zero hp), Polynomial.IsRoot,
      Polynomial.eval_map_algebraMap]
    exact hz
  rw [← hmap] at hz'
  obtain ⟨y, -, hy⟩ := Multiset.mem_map.mp hz'
  exact ⟨y, hy⟩

theorem OMA.solution : type_of% @OMA.S_mo_514532.main := by
  intro K _ _ _ ι
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed (R := ℚ)
  have hconj : ∀ x : K, ∃ y : K, ι y = starRingEnd ℂ (ι x) := by
    intro x
    obtain ⟨p, hp0, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x
    refine OMA.mo514532_mem_range ι p hp0 _ ?_
    have h1 : Polynomial.aeval (ι x) p = ι (Polynomial.aeval x p) :=
      Polynomial.aeval_algHom_apply ι.toRatAlgHom x p
    have h2 : Polynomial.aeval (starRingEnd ℂ (ι x)) p =
        starRingEnd ℂ (Polynomial.aeval (ι x) p) :=
      Polynomial.aeval_algHom_apply (starRingEnd ℂ).toRatAlgHom (ι x) p
    rw [h2, h1, hpx, map_zero, map_zero]
  choose f hf using hconj
  have hinj : Function.Injective ι := ι.injective
  have hff : ∀ x, f (f x) = x := fun x => hinj (by rw [hf, hf, Complex.conj_conj])
  let c : K ≃ₐ[ℚ] K :=
    { toFun := f
      invFun := f
      left_inv := hff
      right_inv := hff
      map_mul' := fun x y => hinj (by simp only [hf, map_mul])
      map_add' := fun x y => hinj (by simp only [hf, map_add])
      commutes' := fun q => hinj (by
        show ι (f (algebraMap ℚ K q)) = ι (algebraMap ℚ K q)
        rw [hf, ι.map_rat_algebraMap]
        exact (starRingEnd ℂ).map_rat_algebraMap q) }
  have hc : ∀ x, ι (c x) = starRingEnd ℂ (ι x) := hf
  refine ⟨c, ?_, hc, ?_⟩
  · intro h1
    have hX : (Polynomial.X ^ 2 + 1 : Polynomial ℚ) ≠ 0 := by
      intro h
      have := congrArg (Polynomial.eval 0) h
      simp at this
    obtain ⟨i, hi⟩ := OMA.mo514532_mem_range ι (Polynomial.X ^ 2 + 1) hX Complex.I
      (by simp [Complex.I_sq])
    have key : ι (c i) = ι i := by rw [h1]; rfl
    rw [hc, hi, Complex.conj_I] at key
    have := congrArg Complex.im key
    norm_num at this
  · intro g
    constructor
    · rintro ⟨σ, hσc, hσ⟩
      rcases Complex.ringHom_eq_id_or_conj_of_continuous (f := σ.toRingHom) hσc with h | h
      · left
        ext x
        apply hinj
        rw [← hσ x]
        have := RingHom.congr_fun h (ι x)
        simpa using this
      · right
        ext x
        apply hinj
        rw [← hσ x, hc]
        exact RingHom.congr_fun h (ι x)
    · rintro (rfl | rfl)
      · exact ⟨RingEquiv.refl ℂ, continuous_id, fun x => rfl⟩
      · exact ⟨starRingAut, continuous_star, fun x => (hc x).symm⟩
