import OMAStatements.S_mo_319484
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319484.main := by
  constructor
  · intro R S _ _ _ _ hsurj
    have : Algebra.HasGoingDown R S := Algebra.HasGoingDown.of_flat
    have hle1 : ringKrullDim R ≤ ringKrullDim S := by
      refine iSup_le fun s => ?_
      obtain ⟨Q, hQ⟩ := hsurj s.last
      have : Q.asIdeal.LiesOver s.last.asIdeal :=
        ⟨congrArg (fun p : PrimeSpectrum R => p.asIdeal) hQ.symm⟩
      obtain ⟨t, htlen, _, _⟩ :=
        Ideal.exists_ltSeries_of_hasGoingDown (R := R) (S := S) s Q.asIdeal
      calc (s.length : WithBot ℕ∞) = (t.length : WithBot ℕ∞) := by
            exact_mod_cast htlen.symm
        _ ≤ ⨆ u : LTSeries (PrimeSpectrum S), (u.length : WithBot ℕ∞) :=
            le_iSup (fun u : LTSeries (PrimeSpectrum S) => (u.length : WithBot ℕ∞)) t
    have hstrict : ∀ P Q : PrimeSpectrum S, P < Q →
        PrimeSpectrum.comap (algebraMap R S) P < PrimeSpectrum.comap (algebraMap R S) Q := by
      intro P Q hPQ
      have hle : PrimeSpectrum.comap (algebraMap R S) P ≤
          PrimeSpectrum.comap (algebraMap R S) Q :=
        Ideal.comap_mono hPQ.le
      refine lt_of_le_of_ne hle fun heq => ?_
      let p : Ideal R := (PrimeSpectrum.comap (algebraMap R S) Q).asIdeal
      have hpP : P.asIdeal.comap (algebraMap R S) = p :=
        congrArg PrimeSpectrum.asIdeal heq
      have hpQ : Q.asIdeal.comap (algebraMap R S) = p := rfl
      have : p.IsPrime := (PrimeSpectrum.comap (algebraMap R S) Q).isPrime
      let Rp := Localization.AtPrime p
      let SQ := Localization.AtPrime Q.asIdeal
      let φ : Rp →+* SQ := Localization.localRingHom p Q.asIdeal (algebraMap R S) hpQ.symm
      let : Algebra Rp SQ := φ.toAlgebra
      have : IsLocalHom (algebraMap Rp SQ) :=
        Localization.isLocalHom_localRingHom p Q.asIdeal (algebraMap R S) hpQ.symm
      have : IsScalarTower R Rp SQ := IsScalarTower.of_algebraMap_eq fun r => by
        change algebraMap R SQ r = φ (algebraMap R Rp r)
        rw [IsScalarTower.algebraMap_apply R S SQ r]
        exact (Localization.localRingHom_to_map p Q.asIdeal (algebraMap R S) hpQ.symm r).symm
      have : Algebra.FormallyUnramified R SQ :=
        Algebra.FormallyUnramified.comp R S SQ
      have : Algebra.FormallyUnramified Rp SQ :=
        Algebra.FormallyUnramified.of_restrictScalars R Rp SQ
      have : Algebra.EssFiniteType S SQ :=
        Algebra.EssFiniteType.of_isLocalization SQ Q.asIdeal.primeCompl
      have : Algebra.EssFiniteType R SQ := Algebra.EssFiniteType.comp R S SQ
      have : Algebra.EssFiniteType Rp SQ := Algebra.EssFiniteType.of_comp R Rp SQ
      have hfield : IsField (SQ ⧸ (IsLocalRing.maximalIdeal Rp).map (algebraMap Rp SQ)) :=
        Algebra.FormallyUnramified.isField_quotient_map_maximalIdeal
      let m : Ideal SQ := (IsLocalRing.maximalIdeal Rp).map (algebraMap Rp SQ)
      have hm_le_P : m ≤ P.asIdeal.map (algebraMap S SQ) := by
        rw [show m = (p.map (algebraMap R Rp)).map (algebraMap Rp SQ) by
          rw [IsLocalization.AtPrime.map_eq_maximalIdeal p Rp]]
        rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R Rp SQ,
          IsScalarTower.algebraMap_eq R S SQ, ← Ideal.map_map]
        refine Ideal.map_mono ?_
        rw [Ideal.map_le_iff_le_comap, ← hpP]
      have hdisj : Disjoint (Q.asIdeal.primeCompl : Set S) (P.asIdeal : Set S) := by
        rw [Set.disjoint_left]
        intro s hs hPs
        exact hs (hPQ.le hPs)
      have hP_prime : (P.asIdeal.map (algebraMap S SQ)).IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint Q.asIdeal.primeCompl SQ P.asIdeal P.isPrime hdisj
      have hI_eq_m : ∀ (I : Ideal SQ), I.IsPrime → m ≤ I → I = m := by
        intro I hI hmI
        let : Field (SQ ⧸ m) := hfield.toField
        have hmap_ne_top : I.map (Ideal.Quotient.mk m) ≠ ⊤ := by
          intro htop
          have h1 : (1 : SQ ⧸ m) ∈ I.map (Ideal.Quotient.mk m) := by rw [htop]; trivial
          obtain ⟨x, hx, hxeq⟩ :=
            (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h1
          have hsub : x - 1 ∈ m := Ideal.Quotient.eq.mp hxeq
          exact hI.ne_top (Ideal.eq_top_of_isUnit_mem I
            (by simpa using I.sub_mem hx (hmI hsub)) isUnit_one)
        have hbot : I.map (Ideal.Quotient.mk m) = ⊥ :=
          (eq_bot_or_eq_top _).resolve_right hmap_ne_top
        refine le_antisymm ?_ hmI
        intro x hx
        have h0 : Ideal.Quotient.mk m x = 0 := by
          have : Ideal.Quotient.mk m x ∈ I.map (Ideal.Quotient.mk m) :=
            Ideal.mem_map_of_mem _ hx
          rwa [hbot, Ideal.mem_bot] at this
        exact Ideal.Quotient.eq_zero_iff_mem.mp h0
      have hP_eq_m : P.asIdeal.map (algebraMap S SQ) = m := hI_eq_m _ hP_prime hm_le_P
      have hQ_disj : Disjoint (Q.asIdeal.primeCompl : Set S) (Q.asIdeal : Set S) := by
        rw [Set.disjoint_left]
        intro s hs hQs
        exact hs hQs
      have hQ_eq_m : Q.asIdeal.map (algebraMap S SQ) = m :=
        hI_eq_m _ (IsLocalization.isPrime_of_isPrime_disjoint Q.asIdeal.primeCompl SQ Q.asIdeal
          Q.isPrime hQ_disj)
          (le_trans hm_le_P (Ideal.map_mono hPQ.le))
      have hPQ_eq : P.asIdeal = Q.asIdeal := by
        have hcomap := congrArg (Ideal.comap (algebraMap S SQ)) (hP_eq_m.trans hQ_eq_m.symm)
        have hcp : (P.asIdeal.map (algebraMap S SQ)).comap (algebraMap S SQ) = P.asIdeal :=
          IsLocalization.under_map_of_isPrime_disjoint Q.asIdeal.primeCompl SQ P.isPrime hdisj
        have hcq : (Q.asIdeal.map (algebraMap S SQ)).comap (algebraMap S SQ) = Q.asIdeal :=
          IsLocalization.under_map_of_isPrime_disjoint Q.asIdeal.primeCompl SQ Q.isPrime hQ_disj
        rw [hcp, hcq] at hcomap
        exact hcomap
      exact hPQ.ne (PrimeSpectrum.ext hPQ_eq)
    have hle2 : ringKrullDim S ≤ ringKrullDim R := by
      refine iSup_le fun s => ?_
      let t : LTSeries (PrimeSpectrum R) :=
        ⟨s.length, fun i => PrimeSpectrum.comap (algebraMap R S) (s i),
          fun i => hstrict _ _ (s.step i)⟩
      exact le_iSup (fun u : LTSeries (PrimeSpectrum R) => (u.length : WithBot ℕ∞)) t
    exact le_antisymm hle2 hle1
  · intro K _
    have h0 : ringKrullDim K = 0 := ringKrullDim_eq_zero_of_field K
    have h1 : ringKrullDim (Polynomial K) = 1 :=
      IsPrincipalIdealRing.ringKrullDim_eq_one (Polynomial K) (Polynomial.not_isField K)
    refine ⟨h0, h1, ?_⟩
    rw [h0, h1]
    decide
