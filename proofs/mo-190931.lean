import OMAStatements.S_mo_190931

-- Problem: (Affine) Schemes and the point of view of morphisms with values in a field
-- Upstream: formal-conjectures statements/mo-190931.lean:0 (declaration OMA.S_mo_190931.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_190931.main := by
  intro A _
  -- factorization of a field point through the fraction field of A ⧸ p
  have factor : ∀ (p : Ideal A) [p.IsPrime] (K : Type _) [Field K] (f : A →+* K),
      RingHom.ker f = p → ∃ φ : FractionRing (A ⧸ p) →+* K,
        φ.comp ((algebraMap (A ⧸ p) (FractionRing (A ⧸ p))).comp (Ideal.Quotient.mk p)) = f := by
    intro p _ K _ f hf
    have H : ∀ a : A, a ∈ p → f a = 0 := fun a ha => by
      rw [← hf] at ha; exact ha
    have hinj : Function.Injective (Ideal.Quotient.lift p f H) :=
      (Ideal.injective_lift_iff H).2 hf
    refine ⟨IsFractionRing.lift hinj, ?_⟩
    ext a
    simp [IsFractionRing.lift_algebraMap]
  have kerprime : ∀ x : OMA.S_mo_190931.Point A, (RingHom.ker x.map).IsPrime :=
    fun x => RingHom.ker_isPrime _
  have kercomp : ∀ (x z : OMA.S_mo_190931.Point A) (i : z.K →+* x.K), i.comp z.map = x.map →
      RingHom.ker z.map = RingHom.ker x.map := by
    intro x z i h
    rw [← h, RingHom.ker_comp_of_injective _ i.injective]
  refine ⟨fun x y => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · rintro ⟨z, i, j, hi, hj⟩
    rw [← kercomp x z i hi, ← kercomp y z j hj]
  · intro hxy
    have := kerprime x
    set p := RingHom.ker x.map
    obtain ⟨φ, hφ⟩ := factor p x.K x.map rfl
    obtain ⟨ψ, hψ⟩ := factor p y.K y.map hxy.symm
    exact ⟨⟨FractionRing (A ⧸ p),
      (algebraMap (A ⧸ p) (FractionRing (A ⧸ p))).comp (Ideal.Quotient.mk p)⟩, φ, ψ, hφ, hψ⟩
  · rintro ⟨z, i, j, hi, hj⟩
    rw [kercomp z x i hi, kercomp z y j hj]
  · intro hxy
    have := kerprime x
    set p := RingHom.ker x.map
    obtain ⟨φ, hφ⟩ := factor p x.K x.map rfl
    obtain ⟨ψ, hψ⟩ := factor p y.K y.map hxy.symm
    letI : Algebra (FractionRing (A ⧸ p)) x.K := φ.toAlgebra
    letI : Algebra (FractionRing (A ⧸ p)) y.K := ψ.toAlgebra
    have hinj : Function.Injective (algebraMap (FractionRing (A ⧸ p)) y.K) := ψ.injective
    have : Nontrivial (TensorProduct (FractionRing (A ⧸ p)) x.K y.K) :=
      Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left _ _ _ hinj
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (TensorProduct (FractionRing (A ⧸ p)) x.K y.K)
    letI : Field ((TensorProduct (FractionRing (A ⧸ p)) x.K y.K) ⧸ M) := Ideal.Quotient.field M
    let iL : x.K →+* (TensorProduct (FractionRing (A ⧸ p)) x.K y.K) ⧸ M :=
      (Ideal.Quotient.mk M).comp
        (Algebra.TensorProduct.includeLeft : x.K →ₐ[FractionRing (A ⧸ p)] _).toRingHom
    let iR : y.K →+* (TensorProduct (FractionRing (A ⧸ p)) x.K y.K) ⧸ M :=
      (Ideal.Quotient.mk M).comp
        (Algebra.TensorProduct.includeRight : y.K →ₐ[FractionRing (A ⧸ p)] _).toRingHom
    refine ⟨⟨(TensorProduct (FractionRing (A ⧸ p)) x.K y.K) ⧸ M, iL.comp x.map⟩, iL, iR, rfl, ?_⟩
    rw [← hφ, ← hψ]
    ext a
    simp only [RingHom.comp_apply]
    show iR (algebraMap _ y.K _) = iL (algebraMap _ x.K _)
    simp only [iL, iR, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.commutes]
  · let f : Quotient (OMA.S_mo_190931.kernelSetoid A) → PrimeSpectrum A :=
      Quotient.lift (fun x : OMA.S_mo_190931.Point A =>
          (⟨RingHom.ker x.map, kerprime x⟩ : PrimeSpectrum A))
        (fun x y (h : OMA.S_mo_190931.kernelSetoid A x y) => by
          ext1
          exact h)
    have hf : Function.Bijective f := by
      constructor
      · intro a b hab
        induction a using Quotient.ind
        induction b using Quotient.ind
        apply Quotient.sound
        exact congrArg PrimeSpectrum.asIdeal hab
      · intro P
        refine ⟨Quotient.mk _ ⟨FractionRing (A ⧸ P.asIdeal),
          (algebraMap (A ⧸ P.asIdeal) (FractionRing (A ⧸ P.asIdeal))).comp
            (Ideal.Quotient.mk P.asIdeal)⟩, ?_⟩
        ext1
        show RingHom.ker _ = P.asIdeal
        rw [RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ _), Ideal.mk_ker]
    exact ⟨Equiv.ofBijective f hf, fun x => rfl⟩
