import OMAStatements.S_mo_373893

open MvPolynomial

namespace OMA.S_mo_373893

noncomputable section

private theorem height_le_polynomial_extension {R : Type*} [CommRing R]
    (q : Ideal R) [q.IsPrime] :
    q.height ≤ (q.map (Polynomial.C : R →+* Polynomial R)).height := by
  let e : PrimeSpectrum R → PrimeSpectrum (Polynomial R) :=
    fun p => ⟨p.asIdeal.map Polynomial.C, inferInstance⟩
  have he : StrictMono e := by
    intro a b hab
    refine lt_of_le_not_ge (Ideal.map_mono hab.le) ?_
    intro h
    apply not_le_of_gt hab
    intro x hx
    have hx' : Polynomial.C x ∈ (e a).asIdeal :=
      h (Ideal.mem_map_of_mem Polynomial.C hx)
    simpa using (Ideal.mem_map_C_iff.mp hx') 0
  simpa only [← PrimeSpectrum.height_eq_orderHeight] using
    Order.height_le_height_apply_of_strictMono e he ⟨q, inferInstance⟩

variable {k : Type*} [Field k]

private theorem rename_empty (n : ℕ) (p : Ideal (MvPolynomial (Fin n) k)) [p.IsPrime] :
    ∃ e : Fin 0 → Fin n, ∀ g, rename e g ∈ p → g = 0 := by
  refine ⟨Fin.elim0, fun g hg => ?_⟩
  obtain ⟨c, rfl⟩ := (isEmptyAlgEquiv k (Fin 0)).symm.surjective g
  simp only [isEmptyAlgEquiv_symm_apply, rename_C] at hg ⊢
  by_cases hc : c = 0
  · simp [hc]
  · exact (p.notMem_of_isUnit (IsUnit.map C (isUnit_iff_ne_zero.mpr hc)) hg).elim

/-- Enough coordinate variables remain algebraically independent modulo a prime of bounded height. -/
private theorem find_variables (n : ℕ) :
    ∀ (p : Ideal (MvPolynomial (Fin n) k)) [p.IsPrime] (m : ℕ),
      p.height + (m : ℕ∞) ≤ n →
      ∃ e : Fin m → Fin n, ∀ g, rename e g ∈ p → g = 0 := by
  induction n with
  | zero =>
    intro p hp m hm
    have hle : (m : ℕ∞) ≤ p.height + (m : ℕ∞) := by
      simpa only [zero_add] using add_le_add (zero_le : 0 ≤ p.height) (le_refl (m : ℕ∞))
    have hz : (m : ℕ∞) ≤ 0 := hle.trans hm
    have : m = 0 := by exact_mod_cast (nonpos_iff_eq_zero.mp hz)
    subst m
    exact rename_empty 0 p
  | succ n ih =>
    intro p hp m hm
    let E := finSuccEquiv k n
    let P := p.map E.toRingEquiv
    have : P.IsPrime := by
      dsimp [P]
      rw [← Ideal.comap_symm E.toRingEquiv]
      exact Ideal.comap_isPrime _ p
    have hP : P.height = p.height := E.toRingEquiv.height_map p
    let q := P.comap Polynomial.C
    have : q.IsPrime := Ideal.comap_isPrime Polynomial.C P
    let J := q.map Polynomial.C
    have : J.IsPrime := inferInstance
    have hJ : J ≤ P := Ideal.map_le_iff_le_comap.mpr le_rfl
    have hh : q.height ≤ J.height := height_le_polynomial_extension q
    -- Equality leaves the distinguished variable free. Strict containment costs a step in height.
    by_cases h : J = P
    · cases m with
      | zero => exact rename_empty _ p
      | succ m =>
        have hq : q.height + (m : ℕ∞) ≤ n := by
          apply (ENat.add_le_add_iff_right (k := 1) (by simp)).mp
          calc
            q.height + (m : ℕ∞) + 1 ≤ p.height + (m : ℕ∞) + 1 := by
              gcongr
              exact hh.trans (by rw [h, hP])
            _ ≤ (n : ℕ∞) + 1 := by simpa only [Nat.cast_succ, add_assoc] using hm
        obtain ⟨e, he⟩ := ih q m hq
        let E₀ := finSuccEquiv k m
        let e' : Fin (m + 1) → Fin (n + 1) := Fin.cases 0 (Fin.succ ∘ e)
        let ρ := Polynomial.mapRingHom (rename (R := k) e).toRingHom
        have hcomm : E.toRingEquiv.toRingHom.comp (rename e').toRingHom =
            ρ.comp E₀.toRingEquiv.toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c
            simp [E, E₀, ρ, finSuccEquiv_apply]
          · intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · simp [E, E₀, ρ, e', finSuccEquiv_X_zero]
            · simp [E, E₀, ρ, e', finSuccEquiv_X_succ]
        refine ⟨e', fun g hg => E₀.injective ?_⟩
        rw [map_zero]
        apply Polynomial.ext
        intro i
        have hmem : ρ (E₀ g) ∈ J := by
          rw [h]
          have hmem' := Ideal.mem_map_of_mem E.toRingEquiv hg
          change (E.toRingEquiv.toRingHom.comp (rename e').toRingHom) g ∈ P at hmem'
          rwa [hcomm] at hmem'
        have hi := (Ideal.mem_map_C_iff.mp hmem) i
        simpa [ρ] using he _ (by simpa [ρ] using hi)
    · have hq : q.height + (m : ℕ∞) ≤ n := by
        apply (ENat.add_le_add_iff_right (k := 1) (by simp)).mp
        calc
          q.height + (m : ℕ∞) + 1 = q.height + 1 + (m : ℕ∞) := by ac_rfl
          _ ≤ p.height + (m : ℕ∞) := by
            gcongr
            rw [← hP]
            exact (add_le_add hh (le_refl (1 : ℕ∞))).trans
              (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hJ h))
          _ ≤ (n : ℕ∞) + 1 := by simpa only [Nat.cast_succ] using hm
      obtain ⟨e, he⟩ := ih q m hq
      have hcomm : E.toRingEquiv.toRingHom.comp (rename (Fin.succ ∘ e)).toRingHom =
          Polynomial.C.comp (rename e).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp [E, finSuccEquiv_apply]
        · intro i
          simp [E, finSuccEquiv_X_succ]
      refine ⟨Fin.succ ∘ e, fun g hg => he g ?_⟩
      have ht := Ideal.mem_map_of_mem E.toRingEquiv hg
      change (E.toRingEquiv.toRingHom.comp (rename (Fin.succ ∘ e)).toRingHom) g ∈ P at ht
      rw [hcomm] at ht
      exact ht


private theorem homogeneous_finrank (N d : ℕ) :
    Module.finrank k (homogeneousSubmodule (Fin N) k d) = N.multichoose d := by
  classical
  rw [homogeneousSubmodule_eq_finsupp_supported]
  let S := (Finset.univ : Finset (Fin N)).finsuppAntidiag d
  have hS : {a : Fin N →₀ ℕ | a.degree = d} = (S : Set (Fin N →₀ ℕ)) := by
    ext a
    simp [S, Finsupp.degree_eq_sum]
  rw [hS, (AddMonoidAlgebra.supportedEquivFinsupp (R := k) (S := k) (S : Set (Fin N →₀ ℕ))).finrank_eq,
    Module.finrank_finsupp_self]
  rw [Fintype.card_of_finset' S (fun _ => Iff.rfl)]
  simp [S, Finset.card_finsuppAntidiag_nat_eq_multichoose]

private theorem hilbert_bounds (N r : ℕ) (hr : r ≤ N)
    (f : Fin r → MvPolynomial (Fin N) k) (p : Ideal (MvPolynomial (Fin N) k))
    (hp : p ∈ (Ideal.span (Set.range f)).minimalPrimes) (d : ℕ) :
    Module.finrank k (idealPiece (Ideal.span (Set.range f)) d) ≤
      Module.finrank k (idealPiece p d) ∧
    Module.finrank k (idealPiece p d) ≤ N.multichoose d - (N - r).multichoose d := by
  classical
  let H := homogeneousSubmodule (Fin N) k d
  let H₀ := homogeneousSubmodule (Fin (N - r)) k d
  let U := idealPiece p d
  have : Module.Finite k H := Module.Finite.of_fg (homogeneousSubmodule_fg (Fin N) k d)
  have hUH : U ≤ H := inf_le_right
  have : Module.Finite k U :=
    Module.Finite.of_injective (Submodule.inclusion hUH) (Submodule.inclusion_injective _)
  constructor
  · apply Submodule.finrank_mono
    exact inf_le_inf (fun _ hx => hp.le hx) le_rfl
  have : p.IsPrime := hp.isPrime
  have hspan : (↑(Finset.univ.image f) : Set (MvPolynomial (Fin N) k)) = Set.range f := by
    simp
  have hp' : p ∈ (Ideal.span ↑(Finset.univ.image f)).minimalPrimes := by rwa [hspan]
  have hheight : p.height ≤ (r : ℕ∞) := by
    refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp').trans ?_
    exact_mod_cast (Finset.card_image_le (s := Finset.univ) (f := f)).trans_eq (by simp)
  have hh : p.height + (↑(N - r) : ℕ∞) ≤ (N : ℕ∞) := by
    calc
      _ ≤ (r : ℕ∞) + (↑(N - r) : ℕ∞) := add_le_add hheight le_rfl
      _ = (N : ℕ∞) := by exact_mod_cast Nat.add_sub_of_le hr
  obtain ⟨e, he⟩ := find_variables N p (N - r) hh
  let L : H₀ →ₗ[k] H :=
    ((rename e).toLinearMap.comp H₀.subtype).codRestrict H
      (fun g => g.property.rename_isHomogeneous)
  have hL : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro a ha
    have hz : rename e (a : MvPolynomial (Fin (N - r)) k) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp ha)
    exact Subtype.ext (he _ (hz ▸ p.zero_mem))
  -- No nonzero polynomial in the selected variables lies in the prime ideal.
  have hdisj : Disjoint (U.comap H.subtype) L.range := by
    rw [Submodule.disjoint_def]
    rintro a ha ⟨b, rfl⟩
    have hb : (b : MvPolynomial (Fin (N - r)) k) = 0 := he _ ha.1
    have hb' : b = 0 := Subtype.ext hb
    simp [hb']
  have hbound := Submodule.finrank_add_finrank_le_of_disjoint hdisj
  rw [(Submodule.comapSubtypeEquivOfLe hUH).finrank_eq, LinearMap.finrank_range_of_inj hL] at hbound
  change Module.finrank k U + Module.finrank k (homogeneousSubmodule (Fin (N - r)) k d) ≤
    Module.finrank k (homogeneousSubmodule (Fin N) k d) at hbound
  rw [homogeneous_finrank, homogeneous_finrank] at hbound
  change Module.finrank k U ≤ _
  omega

private abbrev CubicRing := MvPolynomial (Fin 3) ℚ

/-- A principal homogeneous ideal may have two minimal primes with different Hilbert series. -/
theorem hilbertNotDetermined :
    ∃ (f : CubicRing) (p q : Ideal CubicRing),
      f.IsHomogeneous 3 ∧ f ≠ 0 ∧
      p ∈ (Ideal.span {f}).minimalPrimes ∧ q ∈ (Ideal.span {f}).minimalPrimes ∧
      Module.finrank ℚ (idealPiece p 1) ≠ Module.finrank ℚ (idealPiece q 1) := by
  let x : CubicRing := X 0
  let y : CubicRing := X 1
  let z : CubicRing := X 2
  let g := y * x + z ^ 2
  let p : Ideal CubicRing := Ideal.span {x}
  let q : Ideal CubicRing := Ideal.span {g}
  have hx : Prime x := X_prime
  have hy : Prime y := X_prime
  have hyz : IsRelPrime y z := hy.irreducible.isRelPrime_iff_not_dvd.mpr (by
    simp [y, z, X_dvd_X])
  have hg : Irreducible g := by
    apply irreducible_mul_X_add y (z ^ 2) 0 hy.ne_zero
    · simp [y]
    · intro h
      have hz := vars_pow z 2 h
      simp [z] at hz
    · exact hyz.pow_right
  have hg₂ : g.IsHomogeneous 2 := by
    have hx₁ : x.IsHomogeneous 1 := isHomogeneous_X ℚ 0
    have hy₁ : y.IsHomogeneous 1 := isHomogeneous_X ℚ 1
    have hz₁ : z.IsHomogeneous 1 := isHomogeneous_X ℚ 2
    simpa [g, pow_two] using (hy₁.mul hx₁).add (hz₁.mul hz₁)
  have hdeg {a : CubicRing} (ha : a.IsHomogeneous 1) (ham : a ∈ q) : a = 0 := by
    by_contra haz
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ham
    have hbz : b ≠ 0 := by
      rintro rfl
      simp [haz] at hb
    have h := ha.totalDegree haz
    rw [hb, totalDegree_mul_of_isDomain hg.ne_zero hbz, hg₂.totalDegree hg.ne_zero] at h
    omega
  have hx₁ : x.IsHomogeneous 1 := isHomogeneous_X ℚ 0
  have hxq : x ∉ q := fun h => hx.ne_zero (hdeg hx₁ h)
  have hgp : g ∉ p := by
    intro h
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp h
    let ev : CubicRing →+* ℚ := eval (fun i => if i = 2 then 1 else 0)
    have hh := congrArg ev hb
    simp [ev, g, x, y, z] at hh
  have hpPrime : p.IsPrime := (Ideal.span_singleton_prime hx.ne_zero).2 hx
  have hqPrime : q.IsPrime :=
    (Ideal.span_singleton_prime hg.ne_zero).2 hg.prime
  have hmin {a b : CubicRing} {P : Ideal CubicRing} (hP : P.IsPrime)
      (haP : P = Ideal.span {a}) (hbP : b ∉ P) :
      P ∈ (Ideal.span {a * b}).minimalPrimes := by
    refine ⟨⟨hP, (Ideal.span_singleton_le_iff_mem _).2 ?_⟩, ?_⟩
    · rw [haP, Ideal.mem_span_singleton]
      exact dvd_mul_right a b
    · intro Q hQ hQP
      have hab : a * b ∈ Q := hQ.2 (Ideal.mem_span_singleton_self _)
      have ha : a ∈ Q := (hQ.1.mem_or_mem hab).resolve_right (fun hb => hbP (hQP hb))
      rw [haP]
      exact (Ideal.span_singleton_le_iff_mem _).2 ha
  refine ⟨x * g, p, q, hx₁.mul hg₂, mul_ne_zero hx.ne_zero hg.ne_zero,
    hmin hpPrime rfl hgp, ?_, ?_⟩
  · simpa [mul_comm] using hmin hqPrime rfl hxq
  have hqbot : idealPiece q 1 = ⊥ := by
    apply le_antisymm _ bot_le
    intro a ha
    exact hdeg ha.2 ha.1
  have : Module.Finite ℚ (homogeneousSubmodule (Fin 3) ℚ 1) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) ℚ 1)
  have : Module.Finite ℚ (idealPiece p 1) :=
    Module.Finite.of_injective
      (Submodule.inclusion (inf_le_right : idealPiece p 1 ≤ homogeneousSubmodule (Fin 3) ℚ 1))
      (Submodule.inclusion_injective _)
  let u : idealPiece p 1 := ⟨x, Ideal.mem_span_singleton_self _, hx₁⟩
  have : Nontrivial (idealPiece p 1) :=
    nontrivial_of_ne u 0 (fun hu => hx.ne_zero (congrArg Subtype.val hu))
  rw [hqbot, finrank_bot]
  exact ne_of_gt Module.finrank_pos

end

end OMA.S_mo_373893

open OMA.S_mo_373893 in
theorem OMA.solution : type_of% @OMA.S_mo_373893.main :=
  ⟨@hilbert_bounds, hilbertNotDetermined⟩
