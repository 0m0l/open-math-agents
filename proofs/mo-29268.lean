import OMAStatements.S_mo_29268
import Mathlib

namespace OMA.MO29268

open OMA.S_mo_29268

open OMA.S_mo_29268

theorem part1 {R : Type u} [CommRing R] {ι : Type u} [Finite ι]
    (S : ι → Type u) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    (hflat : ∀ i, Module.Flat R (S i))
    (hsurj : ∀ x : PrimeSpectrum R, ∃ i, x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (S i))))
    (hN : ∀ i, IsNoetherianRing (S i)) : IsNoetherianRing R := by
  classical
  cases nonempty_fintype ι
  have hF : Module.Flat R (∀ i, S i) :=
    Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype R ι S).symm
  have hs : Function.Surjective (PrimeSpectrum.comap (algebraMap R (∀ i, S i))) := by
    intro x
    obtain ⟨i, y, hy⟩ := hsurj x
    refine ⟨PrimeSpectrum.comap (Pi.evalRingHom S i) y, ?_⟩
    rw [← hy, ← PrimeSpectrum.comap_comp_apply]
    rfl
  have hFF : Module.FaithfullyFlat R (∀ i, S i) := Module.FaithfullyFlat.of_comap_surjective hs
  have hNT : IsNoetherianRing (∀ i, S i) := inferInstance
  rw [IsNoetherianRing, ← monotone_stabilizes_iff_noetherian]
  intro f
  obtain ⟨n, hn⟩ := (monotone_stabilizes_iff_noetherian.mpr hNT)
    ⟨fun k => Ideal.map (algebraMap R (∀ i, S i)) (f k), fun a b hab => Ideal.map_mono (f.monotone hab)⟩
  exact ⟨n, fun m hm => Ideal.map_injective_of_faithfullyFlat (B := ∀ i, S i) (hn m hm)⟩

theorem part2 {R : Type u} [CommRing R] [Nontrivial R] : ¬ IsNoetherianRing (MvPolynomial ℕ R) := by
  intro hN
  obtain ⟨n, hn⟩ := (monotone_stabilizes_iff_noetherian.mpr hN)
    ⟨fun k => Ideal.span ((MvPolynomial.X : ℕ → MvPolynomial ℕ R) '' {i : ℕ | i < k}),
      fun a b hab => Ideal.span_mono (Set.image_mono (fun i hi => lt_of_lt_of_le hi hab))⟩
  have h1 : Ideal.span ((MvPolynomial.X : ℕ → MvPolynomial ℕ R) '' {i : ℕ | i < n})
      = Ideal.span ((MvPolynomial.X : ℕ → MvPolynomial ℕ R) '' {i : ℕ | i < n + 1}) := hn (n + 1) (Nat.le_succ n)
  have hX : (MvPolynomial.X n : MvPolynomial ℕ R) ∈
      Ideal.span ((MvPolynomial.X : ℕ → MvPolynomial ℕ R) '' {i : ℕ | i < n}) := by
    rw [h1]
    exact Ideal.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩
  have hle : Ideal.span ((MvPolynomial.X : ℕ → MvPolynomial ℕ R) '' {i : ℕ | i < n})
      ≤ RingHom.ker (MvPolynomial.eval (fun i : ℕ => if i < n then (0 : R) else 1)) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hi' : i < n := hi
    simp [RingHom.mem_ker, hi']
  have h2 := hle hX
  rw [RingHom.mem_ker, MvPolynomial.eval_X] at h2
  simp at h2

theorem surj3 (p : ℕ) (hp : p.Prime) [hP : (Ideal.span {(p : ℤ)}).IsPrime] :
    Function.Surjective (PrimeSpectrum.comap
      (algebraMap ℤ (Localization.Away (p : ℤ) × Localization.AtPrime (Ideal.span {(p : ℤ)})))) := by
  intro x
  by_cases hpx : (p : ℤ) ∈ x.asIdeal
  · have hle : Ideal.span {(p : ℤ)} ≤ x.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr hpx
    have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact_mod_cast hp.ne_zero
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := hP.isMaximal hne
    have heq : Ideal.span {(p : ℤ)} = x.asIdeal := hmax.eq_of_le x.2.ne_top hle
    have hx : x ∈ Set.range (PrimeSpectrum.comap (algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})))) := by
      rw [PrimeSpectrum.localization_comap_range _ (Ideal.span {(p : ℤ)}).primeCompl, Set.mem_ofPred_eq, ← heq]
      exact disjoint_compl_left
    obtain ⟨y, hy⟩ := hx
    refine ⟨PrimeSpectrum.comap (RingHom.snd _ _) y, ?_⟩
    rw [← hy, ← PrimeSpectrum.comap_comp_apply]
    congr 1
  · have hx : x ∈ Set.range (PrimeSpectrum.comap (algebraMap ℤ (Localization.Away (p : ℤ)))) := by
      rw [PrimeSpectrum.localization_comap_range _ (Submonoid.powers (p : ℤ)), Set.mem_ofPred_eq, Set.disjoint_left]
      rintro _ ⟨k, rfl⟩ h
      exact hpx (x.2.mem_of_pow_mem k h)
    obtain ⟨y, hy⟩ := hx
    refine ⟨PrimeSpectrum.comap (RingHom.fst _ _) y, ?_⟩
    rw [← hy, ← PrimeSpectrum.comap_comp_apply]
    congr 1

theorem tf_aux (M : Submonoid ℤ) (hM : M ≤ nonZeroDivisors ℤ) (r : ℤ) (a : Localization M)
    (h : (r : Localization M) * a = 0) : r = 0 ∨ a = 0 := by
  have hd : IsDomain (Localization M) := IsLocalization.isDomain_localization hM
  have hc : CharZero (Localization M) :=
    charZero_of_injective_algebraMap (IsLocalization.injective (Localization M) hM)
  rcases mul_eq_zero.mp h with h1 | h1
  · exact Or.inl (Int.cast_eq_zero.mp h1)
  · exact Or.inr h1

theorem flat3 (p : ℕ) (hp : p.Prime) [hP : (Ideal.span {(p : ℤ)}).IsPrime] :
    Module.Flat ℤ (Localization.Away (p : ℤ) × Localization.AtPrime (Ideal.span {(p : ℤ)})) := by
  have t3 : Module.IsTorsionFree ℤ (Localization.Away (p : ℤ) × Localization.AtPrime (Ideal.span {(p : ℤ)})) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
    rw [zsmul_eq_mul] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_intCast, Prod.snd_intCast, Prod.fst_zero, Prod.snd_zero] at h1 h2
    rcases tf_aux _ (powers_le_nonZeroDivisors_of_noZeroDivisors (by exact_mod_cast hp.ne_zero)) r m.1 h1 with h3 | h3
    · exact Or.inl h3
    · rcases tf_aux _ (Ideal.primeCompl_le_nonZeroDivisors _) r m.2 h2 with h4 | h4
      · exact Or.inl h4
      · exact Or.inr (Prod.ext h3 h4)
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  exact t3

theorem notopen3 (p : ℕ) (hp : p.Prime) [hP : (Ideal.span {(p : ℤ)}).IsPrime] :
    ¬ IsOpenMap (PrimeSpectrum.comap
      (algebraMap ℤ (Localization.Away (p : ℤ) × Localization.AtPrime (Ideal.span {(p : ℤ)})))) := by
  intro hopen
  have hU := hopen _ (PrimeSpectrum.isOpen_basicOpen
    (a := ((0, 1) : Localization.Away (p : ℤ) × Localization.AtPrime (Ideal.span {(p : ℤ)}))))
  have hsub : ∀ x ∈ (PrimeSpectrum.comap
      (algebraMap ℤ (Localization.Away (p : ℤ) × Localization.AtPrime (Ideal.span {(p : ℤ)})))) ''
      (PrimeSpectrum.basicOpen ((0, 1) : Localization.Away (p : ℤ) × Localization.AtPrime (Ideal.span {(p : ℤ)})) :
        Set _), x.asIdeal ≤ Ideal.span {(p : ℤ)} := by
    rintro _ ⟨y, hy, rfl⟩ n hn
    by_contra hnP
    have hunit : IsUnit (algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})) n) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff _ (Ideal.span {(p : ℤ)}) n).mpr hnP
    obtain ⟨b, hb⟩ := hunit.exists_right_inv
    apply hy
    have hn' : algebraMap ℤ (Localization.Away (p : ℤ) × Localization.AtPrime (Ideal.span {(p : ℤ)})) n
        ∈ y.asIdeal := hn
    have he : ((0, 1) : Localization.Away (p : ℤ) × Localization.AtPrime (Ideal.span {(p : ℤ)})) =
        algebraMap ℤ (Localization.Away (p : ℤ) × Localization.AtPrime (Ideal.span {(p : ℤ)})) n * (0, b) := by
      ext
      · simp
      · simpa using hb.symm
    show ((0, 1) : Localization.Away (p : ℤ) × Localization.AtPrime (Ideal.span {(p : ℤ)})) ∈ y.asIdeal
    rw [he]
    exact y.asIdeal.mul_mem_right _ hn'
  have h1 : (1 : Localization.AtPrime (Ideal.span {(p : ℤ)})) ∉
      (IsLocalRing.closedPoint (Localization.AtPrime (Ideal.span {(p : ℤ)}))).asIdeal :=
    (Ideal.ne_top_iff_one _).mp (IsLocalRing.closedPoint _).isPrime.ne_top
  have hv : PrimeSpectrum.comap
      (algebraMap ℤ (Localization.Away (p : ℤ) × Localization.AtPrime (Ideal.span {(p : ℤ)})))
      (PrimeSpectrum.comap (RingHom.snd _ _) (IsLocalRing.closedPoint (Localization.AtPrime (Ideal.span {(p : ℤ)}))))
      ∈ (PrimeSpectrum.comap
      (algebraMap ℤ (Localization.Away (p : ℤ) × Localization.AtPrime (Ideal.span {(p : ℤ)})))) ''
      (PrimeSpectrum.basicOpen ((0, 1) : Localization.Away (p : ℤ) × Localization.AtPrime (Ideal.span {(p : ℤ)})) :
        Set _) := ⟨_, h1, rfl⟩
  have hbot : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ) ∈ (PrimeSpectrum.comap
      (algebraMap ℤ (Localization.Away (p : ℤ) × Localization.AtPrime (Ideal.span {(p : ℤ)})))) ''
      (PrimeSpectrum.basicOpen ((0, 1) : Localization.Away (p : ℤ) × Localization.AtPrime (Ideal.span {(p : ℤ)})) :
        Set _) :=
    Specializes.mem_open ((PrimeSpectrum.le_iff_specializes _ _).mp (by
      show (⊥ : Ideal ℤ) ≤ _
      exact bot_le)) hU hv
  obtain ⟨_, ⟨n, rfl⟩, hn1, hn2⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hbot hU
  have hn0 : n ≠ 0 := fun h => hn1 (by
    show n ∈ (⊥ : Ideal ℤ)
    rw [h]
    exact Submodule.zero_mem _)
  obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (n.natAbs + p + 1)
  have hqP : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hq2.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hq2)
  have hxq : (⟨Ideal.span {(q : ℤ)}, hqP⟩ : PrimeSpectrum ℤ) ∈ (PrimeSpectrum.basicOpen n : Set _) := by
    show n ∉ Ideal.span {(q : ℤ)}
    rw [Ideal.mem_span_singleton]
    intro hdvd
    have h2 := Int.natAbs_dvd_natAbs.mpr hdvd
    rw [Int.natAbs_natCast] at h2
    have h3 : q ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn0) h2
    omega
  have h6 := hsub _ (hn2 hxq)
  have hqp : (q : ℤ) ∈ Ideal.span {(p : ℤ)} := h6 (Ideal.mem_span_singleton_self _)
  rw [Ideal.mem_span_singleton] at hqp
  have h4 : p ∣ q := Int.natCast_dvd_natCast.mp hqp
  have h5 := (Nat.prime_dvd_prime_iff_eq hp hq2).mp h4
  omega

theorem flat_transport {S : Type*} [AddCommGroup S] (m1 m2 : Module ℤ S)
    (h : @Module.Flat ℤ S _ _ m1) : @Module.Flat ℤ S _ _ m2 := by
  have e : m1 = m2 := Subsingleton.elim _ _
  subst e
  exact h

theorem ff_transport {S : Type*} [AddCommGroup S] (m1 m2 : Module ℤ S)
    (h : @Module.FaithfullyFlat ℤ S _ _ m1) : @Module.FaithfullyFlat ℤ S _ _ m2 := by
  have e : m1 = m2 := Subsingleton.elim _ _
  subst e
  exact h

theorem main' : 
    (∀ {R : Type u} [CommRing R] {ι : Type u} [Finite ι]
        (S : ι → Type u) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)],
        (∀ i, Module.Flat R (S i)) →
        (∀ x : PrimeSpectrum R, ∃ i, x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (S i)))) →
        (∀ i, IsNoetherianRing (S i)) →
        IsNoetherianRing R) ∧
    (∀ {R : Type u} [CommRing R] [IsNoetherianRing R] [Nontrivial R],
        Module.FaithfullyFlat R (MvPolynomial ℕ R) ∧
        ¬ IsNoetherianRing (MvPolynomial ℕ R)) ∧
    (∀ (p : ℕ), p.Prime → ∀ [hP : (Ideal.span {(p : ℤ)}).IsPrime],
        let S := Localization.Away (p : ℤ) × Localization.AtPrime (Ideal.span {(p : ℤ)})
        Module.FaithfullyFlat ℤ S ∧
        ¬ IsOpenMap (PrimeSpectrum.comap (algebraMap ℤ S)))
    := by
  refine ⟨fun {R} _ {ι} _ S _ _ hflat hsurj hN => part1 S hflat hsurj hN,
    fun {R} _ _ _ => ⟨inferInstance, part2⟩, ?_⟩
  intro p hp hP
  have hF := flat3 p hp
  have hFF := @Module.FaithfullyFlat.of_comap_surjective ℤ _ _ _ _ (flat_transport _ _ hF) (surj3 p hp)
  exact ⟨ff_transport _ _ hFF, notopen3 p hp⟩

end OMA.MO29268

theorem OMA.solution : type_of% @OMA.S_mo_29268.main := by
  exact OMA.MO29268.main'
