import OMAStatements.S_mo_413119
import Mathlib

universe u

theorem OMA.solution : type_of% @OMA.S_mo_413119.main := by
  intro k S R _ _ _ _ _ _ _ f sq nil
  have h1 : Algebra.FormallyEtale S R → nil := by
    intro het Bt B _ _ _ _ π hπ hn
    constructor
    · intro g1 g2 h
      have ha : π.comp g1 = π.comp g2 := congrArg (fun p => p.1.1) h
      have hb : g1.comp f = g2.comp f := congrArg (fun p => p.1.2) h
      letI : Algebra S Bt := (g1.comp f).toRingHom.toAlgebra
      let G1 : R →ₐ[S] Bt := { g1.toRingHom with commutes' := fun s => rfl }
      let G2 : R →ₐ[S] Bt := { g2.toRingHom with commutes' := fun s => (AlgHom.congr_fun hb s).symm }
      have : G1 = G2 := by
        apply Algebra.FormallyUnramified.ext (RingHom.ker π.toRingHom) hn
        intro x
        apply Ideal.Quotient.eq.mpr
        rw [RingHom.mem_ker, map_sub, sub_eq_zero]
        exact AlgHom.congr_fun ha x
      apply AlgHom.ext
      intro x
      exact AlgHom.congr_fun this x
    · rintro ⟨⟨a, b⟩, hab⟩
      letI : Algebra S Bt := b.toRingHom.toAlgebra
      letI : Algebra S B := (π.comp b).toRingHom.toAlgebra
      let P : Bt →ₐ[S] B := { π.toRingHom with commutes' := fun s => rfl }
      let A : R →ₐ[S] B := { a.toRingHom with commutes' := fun s => AlgHom.congr_fun hab s }
      have hP : Function.Surjective P := hπ
      let e := Ideal.quotientKerAlgEquivOfSurjective hP
      have hn' : IsNilpotent (RingHom.ker P) := hn
      let g := Algebra.FormallySmooth.lift (RingHom.ker P) hn' (e.symm.toAlgHom.comp A)
      have hg : ∀ x, P (g x) = A x := by
        intro x
        have h2 := Algebra.FormallySmooth.mk_lift (RingHom.ker P) hn' (e.symm.toAlgHom.comp A) x
        have h3 := congrArg e h2
        have h4 : e (e.symm (A x)) = A x := e.apply_symm_apply _
        exact h3.trans h4
      let g' : R →ₐ[k] Bt :=
        { g.toRingHom with
          commutes' := fun c => by
            change g (algebraMap k R c) = algebraMap k Bt c
            rw [IsScalarTower.algebraMap_apply k S R, g.commutes]
            exact b.commutes c }
      refine ⟨g', ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · apply AlgHom.ext
        intro x
        exact hg x
      · apply AlgHom.ext
        intro s
        exact g.commutes s
  have h2 : nil → sq := by
    intro h Bt B _ _ _ _ π hπ h0
    exact h Bt B π hπ ⟨2, h0⟩
  have h3 : sq → Algebra.FormallyEtale S R := by
    intro h
    rw [Algebra.FormallyEtale.iff_comp_bijective]
    intro B _ _ I hI
    letI : Algebra k B := ((algebraMap S B).comp (algebraMap k S)).toAlgebra
    haveI : IsScalarTower k S B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hb := h B (B ⧸ I) (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective (by
      have : RingHom.ker (Ideal.Quotient.mkₐ k I).toRingHom = I := Ideal.mk_ker
      rw [this]; exact hI)
    constructor
    · intro g1 g2 hg
      have : g1.restrictScalars k = g2.restrictScalars k := by
        apply hb.1
        apply Subtype.ext
        apply Prod.ext
        · apply AlgHom.ext
          intro x
          exact AlgHom.congr_fun hg x
        · apply AlgHom.ext
          intro s
          exact (g1.commutes s).trans (g2.commutes s).symm
      apply AlgHom.ext
      intro x
      exact AlgHom.congr_fun this x
    · intro a
      obtain ⟨g, hg⟩ := hb.2 ⟨(a.restrictScalars k, IsScalarTower.toAlgHom k S B), by
        apply AlgHom.ext
        intro s
        exact a.commutes s⟩
      have hg1 : (Ideal.Quotient.mkₐ k I).comp g = a.restrictScalars k := congrArg (fun p => p.1.1) hg
      have hg2 : g.comp f = IsScalarTower.toAlgHom k S B := congrArg (fun p => p.1.2) hg
      let G : R →ₐ[S] B := { g.toRingHom with commutes' := fun s => AlgHom.congr_fun hg2 s }
      refine ⟨G, ?_⟩
      apply AlgHom.ext
      intro x
      exact AlgHom.congr_fun hg1 x
  refine ⟨?_, ⟨fun h => h2 (h1 h), h3⟩, ⟨h1, fun h => h3 (h2 h)⟩, ?_⟩
  · constructor
    · intro h
      exact ⟨inferInstance, inferInstance, inferInstance⟩
    · rintro ⟨_, _, _⟩
      exact Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mpr ⟨⟨inferInstance⟩, inferInstance⟩
  · intro _ h
    have hb := h (DualNumber k) k (TrivSqZeroExt.fstHom k k k) (fun x => ⟨TrivSqZeroExt.inl x, rfl⟩) (by
      rw [pow_two, eq_bot_iff, Ideal.mul_le]
      intro x hx y hy
      have hx' : TrivSqZeroExt.fst x = 0 := hx
      have hy' : TrivSqZeroExt.fst y = 0 := hy
      rw [Ideal.mem_bot]
      apply TrivSqZeroExt.ext
      · simp [hx', hy']
      · simp [hx', hy'])
    have : AlgHom.id k (DualNumber k) = (Algebra.ofId k (DualNumber k)).comp (TrivSqZeroExt.fstHom k k k) := by
      apply hb.1
      apply Subtype.ext
      apply Prod.ext
      · apply AlgHom.ext
        intro x
        rfl
      · apply Subsingleton.elim
    have h5 := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun this DualNumber.eps)
    simp [Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl] at h5
