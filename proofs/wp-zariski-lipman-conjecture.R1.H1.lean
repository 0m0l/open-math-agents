import OMAReductions.R_wp_zariski_lipman_conjecture_R1

/-!
# Proof of `wp-zariski-lipman-conjecture.R1.H1` (Lipman's 1965 Theorem for Rank-1 Derivation Modules)

We prove that if `R` is a finitely generated `ℂ`-algebra integral domain with
`¬ Function.Surjective (algebraMap ℂ R)`, `Module.Free R (Derivation ℂ R R)`, and
`Module.finrank R (Derivation ℂ R R) ≤ 1`, then `Algebra.Smooth ℂ R`.

The proof follows Lipman (1965, Amer. J. Math. 87: 874-898) via five self-contained steps:
1. **Derivation lifting and uniqueness across formally etale maps**: using `TrivSqZeroExt`
   (dual numbers) together with `Algebra.FormallySmooth.comp_surjective` and
   `Algebra.FormallyUnramified.ext`, every `ℂ`-derivation lifts uniquely across any formally etale
   algebra map.
2. **Smoothness and uniformizer derivations on finite-type complex Dedekind domains**: for any
   nonzero prime `P` of a finite-type `ℂ`-Dedekind domain `S` with uniformizer `t ∈ P`, the map
   `ℂ[X] → S` sending `X ↦ t` is flat (torsion-free over a PID) and unramified at `P`
   (`Algebra.isUnramifiedAt_iff_map_eq`), hence etale at `P` (`Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat`).
   This both proves `Algebra.Smooth ℂ S` (via `Algebra.smoothLocus_eq_univ_iff`) and supplies a
   derivation `∂_t : Derivation ℂ S_P S_P` with `∂_t(t) = 1`.
3. **Noether normalization pins transcendence degree to `1`**: applying
   `exists_integral_inj_algHom_of_fg ℂ R` yields an injective integral map
   `MvPolynomial (Fin s) ℂ →ₐ[ℂ] R`. Since `ℂ` is algebraically closed and `algebraMap ℂ R` is
   not surjective, `s ≠ 0`. Lifting the `s` partial derivatives `MvPolynomial.pderiv i` to
   `FractionRing R` and clearing denominators produces `s` `R`-linearly independent derivations in
   `Derivation ℂ R R`, forcing `s = 1` and `Module.finrank R (Derivation ℂ R R) = 1`, so
   `Derivation ℂ R R` has a single free generator `D`.
4. **Seidenberg's lemma for the normalization `S = integralClosure ℂ[X] (FractionRing R)`**:
   `S` is a finite-type complex Dedekind domain, module-finite over `R`. At each nonzero prime `P`
   of `S`, the extended derivation `D_K` satisfies `D_K = D_K(t) • ∂_t`; if `D_K(t) ∉ S_P` had
   pole order `k ≥ 1`, minimal-order descent among elements of `R` with order `≡ 1 (mod k + 1)`
   yields a contradiction. Hence `D_K(S) ⊆ S_P` for all maximal `P`, so `D_K(S) ⊆ S`.
5. **Conductor argument (`R = S`)**: if `R ≠ S`, choose a maximal ideal `P` of `S` containing the
   conductor `I = {x ∈ S : x * S ⊆ R}` and `c ∈ I` of minimal `P`-adic order `e ≥ 1`. Clearing
   denominators of `∂_t` on a finite `ℂ`-generating set of `S` by `u ∈ S \ P` gives
   `(y * c * u) • ∂_t ∈ Der(R, R) = R • D` for every `y ∈ S`, forcing `c * u / D_K(t) ∈ I` and
   hence `D_K(t) ∈ S_Pˣ`. Then `D_K(c) ∈ I` has order `≥ e`, whereas `D_K(c) = D_K(t) * ∂_t(c)`
   has order `e - 1`, contradiction. Thus `R ≃ₐ[ℂ] S` is a Dedekind domain, hence `Algebra.Smooth ℂ R`.
-/

namespace ZariskiLipmanH1

/- ### Part 1: Lifting and uniqueness of derivations via TrivSqZeroExt -/

private lemma ker_fstHom_sq_eq_bot (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    (RingHom.ker (TrivSqZeroExt.fstHom R A A).toRingHom) ^ 2 = ⊥ := by
  rw [eq_bot_iff, sq, Ideal.mul_le]
  intro x hx y hy
  rw [RingHom.mem_ker] at hx hy
  change TrivSqZeroExt.fst x = 0 at hx
  change TrivSqZeroExt.fst y = 0 at hy
  rw [Ideal.mem_bot]
  ext
  · simp [hx, hy]
  · simp [hx, hy]

private def pushDeriv {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (d : Derivation R A A) : Derivation R A B where
  toFun a := algebraMap A B (d a)
  map_add' x y := by simp
  map_smul' r x := by
    rw [d.map_smul r x, RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply R A B]
  map_one_eq_zero' := by
    change algebraMap A B (d 1) = 0
    simp
  leibniz' x y := by
    change algebraMap A B (d (x * y)) = x • algebraMap A B (d y) + y • algebraMap A B (d x)
    rw [Derivation.leibniz, map_add]
    simp only [smul_eq_mul, map_mul, Algebra.smul_def]

private noncomputable def polyDeriv : Derivation ℂ (Polynomial ℂ) (Polynomial ℂ) where
  toFun := Polynomial.derivative
  map_add' := fun f g => Polynomial.derivative_add
  map_smul' := fun c f => by simp
  map_one_eq_zero' := by
    change Polynomial.derivative (1 : Polynomial ℂ) = 0
    exact Polynomial.derivative_one
  leibniz' := fun f g => by
    change Polynomial.derivative (f * g) = f • Polynomial.derivative g + g • Polynomial.derivative f
    rw [Polynomial.derivative_mul]
    simp [smul_eq_mul, mul_comm, add_comm]

private def derivToTrivAlgHom {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (d : Derivation R A B) : A →ₐ[R] TrivSqZeroExt B B where
  toFun a := TrivSqZeroExt.inl (algebraMap A B a) + TrivSqZeroExt.inr (d a)
  map_one' := by simp
  map_mul' a b := by
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        add_zero, Derivation.leibniz, Algebra.smul_def, smul_eq_mul]
      change algebraMap A B a * d b + algebraMap A B b * d a =
        algebraMap A B a * d b + d a * algebraMap A B b
      ring
  map_zero' := by simp
  map_add' a b := by
    ext
    · simp
    · simp
  commutes' r := by
    ext
    · change TrivSqZeroExt.fst (TrivSqZeroExt.inl (algebraMap A B (algebraMap R A r)) +
          TrivSqZeroExt.inr (d (algebraMap R A r))) =
        TrivSqZeroExt.fst (TrivSqZeroExt.inl (algebraMap R B r))
      simp [IsScalarTower.algebraMap_apply R A B]
    · change TrivSqZeroExt.snd (TrivSqZeroExt.inl (algebraMap A B (algebraMap R A r)) +
          TrivSqZeroExt.inr (d (algebraMap R A r))) =
        TrivSqZeroExt.snd (TrivSqZeroExt.inl (algebraMap R B r))
      simp

private lemma exists_liftDeriv_of_formallySmooth {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.FormallySmooth A B] (d : Derivation R A B) :
    ∃ D : Derivation R B B, ∀ a : A, D (algebraMap A B a) = d a := by
  let g : A →ₐ[R] TrivSqZeroExt B B := derivToTrivAlgHom d
  letI : Algebra A (TrivSqZeroExt B B) := g.toRingHom.toAlgebra
  have htower_RA : ∀ r : R, algebraMap R (TrivSqZeroExt B B) r =
      algebraMap A (TrivSqZeroExt B B) (algebraMap R A r) := fun r => (g.commutes r).symm
  let I : Ideal (TrivSqZeroExt B B) := RingHom.ker (TrivSqZeroExt.fstHom R B B).toRingHom
  have hI2 : I ^ 2 = ⊥ := ker_fstHom_sq_eq_bot R B
  let fstA : TrivSqZeroExt B B →ₐ[A] B :=
    { toRingHom := (TrivSqZeroExt.fstHom R B B).toRingHom
      commutes' := fun a => by
        change TrivSqZeroExt.fst (g a) = algebraMap A B a
        simp [g, derivToTrivAlgHom] }
  have hfst_surj : Function.Surjective fstA := fun b => ⟨TrivSqZeroExt.inl b, rfl⟩
  let qEquiv : (TrivSqZeroExt B B ⧸ I) ≃ₐ[A] B :=
    Ideal.quotientKerAlgEquivOfSurjective (f := fstA) hfst_surj
  obtain ⟨h, hh⟩ := Algebra.FormallySmooth.comp_surjective A B I hI2 qEquiv.symm.toAlgHom
  have hfst_h : ∀ b : B, TrivSqZeroExt.fst (h b) = b := by
    intro b
    have hq := congr_arg (fun φ : B →ₐ[A] (TrivSqZeroExt B B ⧸ I) => qEquiv (φ b)) hh
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] at hq
    have hq' : qEquiv (Ideal.Quotient.mkₐ A I (h b)) = fstA (h b) := rfl
    rw [hq'] at hq
    exact hq
  let D : Derivation R B B :=
    { toFun := fun b => TrivSqZeroExt.snd (h b)
      map_add' := fun x y => by simp
      map_smul' := fun r x => by
        have hr : h (r • x) = algebraMap R (TrivSqZeroExt B B) r * h x := by
          rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply R A B,
            h.commutes, ← htower_RA r]
        rw [hr, TrivSqZeroExt.snd_mul]
        have h1 : TrivSqZeroExt.fst (algebraMap R (TrivSqZeroExt B B) r) = algebraMap R B r := by
          change TrivSqZeroExt.fst (TrivSqZeroExt.inl (algebraMap R B r)) = algebraMap R B r
          simp
        have h2 : TrivSqZeroExt.snd (algebraMap R (TrivSqZeroExt B B) r) = 0 := by
          change TrivSqZeroExt.snd (TrivSqZeroExt.inl (algebraMap R B r)) = 0
          simp
        rw [h1, h2, smul_zero, add_zero, smul_eq_mul]
        simp [Algebra.smul_def]
      map_one_eq_zero' := by simp
      leibniz' := fun x y => by
        change TrivSqZeroExt.snd (h (x * y)) =
          x • TrivSqZeroExt.snd (h y) + y • TrivSqZeroExt.snd (h x)
        rw [map_mul h x y, TrivSqZeroExt.snd_mul, hfst_h x, hfst_h y]
        change x * TrivSqZeroExt.snd (h y) + TrivSqZeroExt.snd (h x) * y =
          x * TrivSqZeroExt.snd (h y) + y * TrivSqZeroExt.snd (h x)
        ring }
  refine ⟨D, fun a => ?_⟩
  change TrivSqZeroExt.snd (h (algebraMap A B a)) = d a
  rw [h.commutes]
  change TrivSqZeroExt.snd (g a) = d a
  simp [g, derivToTrivAlgHom]

private lemma deriv_ext_of_formallyUnramified {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.FormallyUnramified A B] {D₁ D₂ : Derivation R B B}
    (heq : ∀ a : A, D₁ (algebraMap A B a) = D₂ (algebraMap A B a)) :
    D₁ = D₂ := by
  let dA : Derivation R A B :=
    { toFun := fun a => D₁ (algebraMap A B a)
      map_add' := fun x y => by simp
      map_smul' := fun r x => by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R A B,
          ← Algebra.smul_def, D₁.map_smul]
      map_one_eq_zero' := by simp
      leibniz' := fun x y => by
        change D₁ (algebraMap A B (x * y)) = _
        rw [map_mul, Derivation.leibniz]
        simp [Algebra.smul_def, smul_eq_mul] }
  let g : A →ₐ[R] TrivSqZeroExt B B := derivToTrivAlgHom dA
  letI : Algebra A (TrivSqZeroExt B B) := g.toRingHom.toAlgebra
  let h₁ : B →ₐ[A] TrivSqZeroExt B B :=
    { toRingHom := (derivToTrivAlgHom (A := B) D₁).toRingHom
      commutes' := fun a => by
        change TrivSqZeroExt.inl (algebraMap A B a) + TrivSqZeroExt.inr (D₁ (algebraMap A B a)) =
          TrivSqZeroExt.inl (algebraMap A B a) + TrivSqZeroExt.inr (D₁ (algebraMap A B a))
        rfl }
  let h₂ : B →ₐ[A] TrivSqZeroExt B B :=
    { toRingHom := (derivToTrivAlgHom (A := B) D₂).toRingHom
      commutes' := fun a => by
        change TrivSqZeroExt.inl (algebraMap A B a) + TrivSqZeroExt.inr (D₂ (algebraMap A B a)) =
          TrivSqZeroExt.inl (algebraMap A B a) + TrivSqZeroExt.inr (D₁ (algebraMap A B a))
        rw [heq a] }
  let I : Ideal (TrivSqZeroExt B B) := RingHom.ker (TrivSqZeroExt.fstHom R B B).toRingHom
  have hI_nil : IsNilpotent I := ⟨2, ker_fstHom_sq_eq_bot R B⟩
  have h12 : h₁ = h₂ := by
    apply Algebra.FormallyUnramified.ext I hI_nil
    intro b
    rw [Ideal.Quotient.eq]
    change TrivSqZeroExt.fst (h₁ b - h₂ b) = 0
    simp [h₁, h₂, derivToTrivAlgHom]
  ext b
  have hb := congr_arg (fun φ : B →ₐ[A] TrivSqZeroExt B B => TrivSqZeroExt.snd (φ b)) h12
  simpa [h₁, h₂, derivToTrivAlgHom] using hb

/- ### Part 2: Dedekind domains of finite type over `ℂ` are smooth and have uniformizer derivations -/

private lemma polynomial_injective_of_mem_proper_prime {S : Type*} [CommRing S] [IsDomain S]
    [Algebra ℂ S] {P : Ideal S} [P.IsPrime] {t : S} (htP : t ∈ P) (ht0 : t ≠ 0) :
    Function.Injective (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] S) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hf0
  have hnat : ∀ n : ℕ, ∀ g : Polynomial ℂ, g.natDegree ≤ n → g ≠ 0 → Polynomial.aeval t g = 0 → False := by
    intro n
    induction n with
    | zero =>
      intro g hdeg hg0 hgt
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)] at hg0 hgt
      have hc0 : g.coeff 0 ≠ 0 := by simpa using hg0
      rw [Polynomial.aeval_C] at hgt
      exact hc0 ((algebraMap ℂ S).injective (by simpa using hgt))
    | succ n ih =>
      intro g hdeg hg0 hgt
      by_cases h0 : g.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hg0 hgt
        have hc0 : g.coeff 0 ≠ 0 := by simpa using hg0
        rw [Polynomial.aeval_C] at hgt
        exact hc0 ((algebraMap ℂ S).injective (by simpa using hgt))
      · have hg_deg : g.degree ≠ 0 := by
          intro hd
          exact h0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd))
        obtain ⟨c, hc⟩ := IsAlgClosed.exists_root g hg_deg
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hc
        have hq0 : q ≠ 0 := by
          intro hq0
          rw [hq0, mul_zero] at hq
          exact hg0 hq
        have hmul : (t - algebraMap ℂ S c) * Polynomial.aeval t q = 0 := by
          have := congr_arg (Polynomial.aeval t) hq
          simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
          rw [← this, hgt]
        rcases mul_eq_zero.mp hmul with hlin | hqt
        · have htc : t = algebraMap ℂ S c := sub_eq_zero.mp hlin
          have hc0 : c = 0 := by
            by_contra hcne
            have h1 : (1 : S) ∈ P := by
              have : algebraMap ℂ S c⁻¹ * t = 1 := by
                rw [htc, ← map_mul, inv_mul_cancel₀ hcne, map_one]
              rw [← this]
              exact P.mul_mem_left _ htP
            exact P.ne_top_iff_one.mp (Ideal.IsPrime.ne_top inferInstance) h1
          rw [hc0, map_zero] at htc
          exact ht0 htc
        · have hqdeg : q.natDegree ≤ n := by
            have h1 : g.natDegree = (Polynomial.X - Polynomial.C c).natDegree + q.natDegree := by
              rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hq0]
            rw [Polynomial.natDegree_X_sub_C] at h1
            omega
          exact ih q hqdeg hq0 hqt
  exact hnat f.natDegree f le_rfl hf0 hf

private lemma exists_uniformizer_mem_prime {S : Type*} [CommRing S] [IsDomain S]
    [IsDedekindDomain S] (P : Ideal S) [P.IsPrime] (hP0 : P ≠ ⊥) :
    ∃ t : S, t ∈ P ∧ t ≠ 0 ∧ Irreducible (algebraMap S (Localization.AtPrime P) t) := by
  haveI : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hP0 (Localization.AtPrime P)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime P)
  obtain ⟨⟨t, s⟩, hts⟩ := IsLocalization.surj P.primeCompl ϖ
  have hs_unit : IsUnit (algebraMap S (Localization.AtPrime P) s) :=
    IsLocalization.map_units (Localization.AtPrime P) s
  have hassoc : Associated (algebraMap S (Localization.AtPrime P) t) ϖ := by
    refine ⟨hs_unit.unit⁻¹, ?_⟩
    have h1 : algebraMap S (Localization.AtPrime P) t = ϖ * algebraMap S (Localization.AtPrime P) s :=
      hts.symm
    calc algebraMap S (Localization.AtPrime P) t * (hs_unit.unit⁻¹ : (Localization.AtPrime P)ˣ)
        = ϖ * (algebraMap S (Localization.AtPrime P) s * (hs_unit.unit⁻¹ : (Localization.AtPrime P)ˣ)) := by
            rw [h1, mul_assoc]
      _ = ϖ * 1 := by simp [IsUnit.unit_spec]
      _ = ϖ := mul_one ϖ
  have ht_irr : Irreducible (algebraMap S (Localization.AtPrime P) t) :=
    hassoc.symm.irreducible hϖ
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, map_zero] at ht_irr
    exact ht_irr.ne_zero rfl
  have htP : t ∈ P := by
    by_contra hnot
    have ht_mem : t ∈ P.primeCompl := hnot
    have hu : IsUnit (algebraMap S (Localization.AtPrime P) t) :=
      IsLocalization.map_units (Localization.AtPrime P) ⟨t, ht_mem⟩
    exact ht_irr.not_isUnit hu
  exact ⟨t, htP, ht0, ht_irr⟩

private lemma isAlgebraic_of_field_finiteType {L : Type*} [Field L] [Algebra ℂ L]
    [Algebra.FiniteType ℂ L] : Algebra.IsAlgebraic ℂ L := by
  obtain ⟨s, g, hg_inj, hg_int⟩ := exists_integral_inj_algHom_of_fg ℂ L
  have hs0 : s = 0 := by
    by_contra hsne
    have hpos : 0 < s := Nat.pos_of_ne_zero hsne
    let i0 : Fin s := ⟨0, hpos⟩
    let x : MvPolynomial (Fin s) ℂ := MvPolynomial.X i0
    have hx0 : x ≠ 0 := MvPolynomial.X_ne_zero i0
    have hgx0 : g x ≠ 0 := fun h => hx0 (hg_inj (by simpa using h))
    let y : L := (g x)⁻¹
    obtain ⟨p, hp_mon, hp_eval⟩ := hg_int y
    let n : ℕ := p.natDegree
    have hsum : ∑ k ∈ Finset.range (n + 1), g (p.coeff k) * y ^ k = 0 := by
      simpa [Polynomial.eval₂_eq_sum_range, n] using hp_eval
    have hlead : p.coeff n = 1 := hp_mon
    have hsplit : y ^ n + ∑ k ∈ Finset.range n, g (p.coeff k) * y ^ k = 0 := by
      rw [Finset.sum_range_succ, hlead, map_one, one_mul, add_comm] at hsum
      exact hsum
    have hmul : y + ∑ k ∈ Finset.range n, g (p.coeff k) * (g x) ^ (n - 1 - k) = 0 := by
      have h1 : (g x) ^ (n - 1) * (y ^ n + ∑ k ∈ Finset.range n, g (p.coeff k) * y ^ k) = 0 := by
        rw [hsplit, mul_zero]
      have hn_pos : 1 ≤ n := by
        by_contra hn0
        have hn_eq0 : n = 0 := by omega
        rw [hn_eq0, Finset.range_zero, Finset.sum_empty, add_zero, pow_zero] at hsplit
        exact one_ne_zero hsplit
      rw [mul_add, Finset.mul_sum] at h1
      have hyn : (g x) ^ (n - 1) * y ^ n = y := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn_pos
        rw [hm]
        simp only [Nat.add_sub_cancel, pow_succ, ← mul_assoc]
        rw [← mul_pow, mul_inv_cancel₀ hgx0, one_pow, one_mul]
      rw [hyn] at h1
      have hterms : ∑ k ∈ Finset.range n, (g x) ^ (n - 1) * (g (p.coeff k) * y ^ k) =
          ∑ k ∈ Finset.range n, g (p.coeff k) * (g x) ^ (n - 1 - k) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkn : k ≤ n - 1 := by have := Finset.mem_range.mp hk; omega
        have hpow : (g x) ^ (n - 1) = (g x) ^ (n - 1 - k) * (g x) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkn]
        rw [hpow]
        calc (g x) ^ (n - 1 - k) * (g x) ^ k * (g (p.coeff k) * y ^ k)
            = g (p.coeff k) * (g x) ^ (n - 1 - k) * ((g x * y) ^ k) := by rw [mul_pow]; ring
          _ = g (p.coeff k) * (g x) ^ (n - 1 - k) * 1 := by rw [mul_inv_cancel₀ hgx0, one_pow]
          _ = g (p.coeff k) * (g x) ^ (n - 1 - k) := mul_one _
      rwa [hterms] at h1
    let z : MvPolynomial (Fin s) ℂ := -∑ k ∈ Finset.range n, p.coeff k * x ^ (n - 1 - k)
    have hgz : g z = y := by
      have hgz1 : g z = -(∑ k ∈ Finset.range n, g (p.coeff k) * (g x) ^ (n - 1 - k)) := by
        simp [z, map_neg, map_sum, map_mul, map_pow]
      rw [hgz1]
      exact (eq_neg_of_add_eq_zero_left hmul).symm
    have hxz : x * z = 1 := hg_inj (by rw [map_mul, map_one, hgz, mul_inv_cancel₀ hgx0])
    have hdeg := congr_arg (MvPolynomial.coeff (0 : Fin s →₀ ℕ)) hxz
    simp only [MvPolynomial.coeff_one, if_pos rfl] at hdeg
    have h0 : MvPolynomial.coeff (0 : Fin s →₀ ℕ) (x * z) = 0 := by
      dsimp [x]
      rw [MvPolynomial.coeff_X_mul']
      simp
    rw [h0] at hdeg
    exact zero_ne_one hdeg
  subst hs0
  have hint : Algebra.IsIntegral ℂ L := by
    refine ⟨fun r => ?_⟩
    obtain ⟨p, hp_mon, hp_eval⟩ := hg_int r
    let e0 : MvPolynomial (Fin 0) ℂ ≃ₐ[ℂ] ℂ := MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)
    refine ⟨p.map e0.toRingHom, hp_mon.map e0.toRingHom, ?_⟩
    have heq : (g.toRingHom).comp (e0.symm.toRingHom) = algebraMap ℂ L := by
      ext c
      simp [e0]
    have h1 : Polynomial.eval₂ (algebraMap ℂ L) r (p.map e0.toRingHom) =
        Polynomial.eval₂ g.toRingHom r p := by
      rw [Polynomial.eval₂_map]
      congr 1
      ext c
      · change algebraMap ℂ L (e0 (MvPolynomial.C c)) = g (MvPolynomial.C c)
        rw [← MvPolynomial.algebraMap_eq, e0.commutes, g.commutes]
        rfl
      · exact Fin.elim0 c
    change Polynomial.eval₂ (algebraMap ℂ L) r (p.map e0.toRingHom) = 0
    rw [h1]
    exact hp_eval
  exact hint.isAlgebraic

private lemma isFractionRing_localization_atPrime {S : Type*} [CommRing S] [IsDomain S]
    (P : Ideal S) [P.IsPrime]
    (locToK : Localization.AtPrime P →ₐ[S] FractionRing S)
    (hloc : ∀ s : S, locToK (algebraMap S (Localization.AtPrime P) s) = algebraMap S (FractionRing S) s) :
    letI : Algebra (Localization.AtPrime P) (FractionRing S) := locToK.toAlgebra
    IsFractionRing (Localization.AtPrime P) (FractionRing S) := by
  let V := Localization.AtPrime P
  let K := FractionRing S
  letI : Algebra V K := locToK.toAlgebra
  have hSVK : ∀ s : S, algebraMap V K (algebraMap S V s) = algebraMap S K s := hloc
  have hVK_inj : Function.Injective (algebraMap V K) := by
    intro x y hxy
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj P.primeCompl x
    obtain ⟨⟨b, t⟩, hbt⟩ := IsLocalization.surj P.primeCompl y
    have hs0 : algebraMap S K s.1 ≠ 0 := by
      intro h0
      exact s.2 ((IsFractionRing.injective S K (by simpa using h0)) ▸ P.zero_mem)
    have ht0 : algebraMap S K t.1 ≠ 0 := by
      intro h0
      exact t.2 ((IsFractionRing.injective S K (by simpa using h0)) ▸ P.zero_mem)
    have h1 : algebraMap S K a * algebraMap S K t.1 = algebraMap S K b * algebraMap S K s.1 := by
      have hx : algebraMap V K x * algebraMap S K s.1 = algebraMap S K a := by
        rw [← hSVK, ← hSVK, ← map_mul, has]
      have hy : algebraMap V K y * algebraMap S K t.1 = algebraMap S K b := by
        rw [← hSVK, ← hSVK, ← map_mul, hbt]
      rw [← hx, ← hy, hxy]
      ring
    have hab : a * t.1 = b * s.1 := IsFractionRing.injective S K (by simpa [map_mul] using h1)
    have hsU : IsUnit (algebraMap S V s.1) := IsLocalization.map_units V s
    have htU : IsUnit (algebraMap S V t.1) := IsLocalization.map_units V t
    have hmul : x * (algebraMap S V s.1 * algebraMap S V t.1) =
        y * (algebraMap S V s.1 * algebraMap S V t.1) := by
      calc x * (algebraMap S V s.1 * algebraMap S V t.1)
          = (x * algebraMap S V s.1) * algebraMap S V t.1 := by ring
        _ = algebraMap S V a * algebraMap S V t.1 := by rw [has]
        _ = algebraMap S V (a * t.1) := (map_mul _ _ _).symm
        _ = algebraMap S V (b * s.1) := by rw [hab]
        _ = (y * algebraMap S V t.1) * algebraMap S V s.1 := by rw [map_mul, hbt]
        _ = y * (algebraMap S V s.1 * algebraMap S V t.1) := by ring
    exact mul_right_cancel₀ (hsU.mul htU).ne_zero hmul
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨v, hv⟩
    have hv0 : v ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hv
    have hvk0 : algebraMap V K v ≠ 0 := fun h => hv0 (hVK_inj (by rw [h, map_zero]))
    exact isUnit_iff_ne_zero.mpr hvk0
  · intro z
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors S) z
    have hbV0 : algebraMap S V b.1 ≠ 0 := by
      intro h0
      exact mem_nonZeroDivisors_iff_ne_zero.mp b.2 (IsFractionRing.injective S K (by
        rw [← hSVK, h0, map_zero, map_zero]))
    refine ⟨⟨algebraMap S V a, ⟨algebraMap S V b.1, mem_nonZeroDivisors_of_ne_zero hbV0⟩⟩, ?_⟩
    rw [hSVK, hSVK]
    exact hab
  · intro x y hxy
    exact ⟨1, by simp [hVK_inj hxy]⟩

private lemma formallyEtale_of_uniformizer {S : Type*} [CommRing S] [IsDomain S]
    [Algebra ℂ S] [Algebra.FiniteType ℂ S] [IsDedekindDomain S]
    (P : Ideal S) [P.IsPrime] (hP0 : P ≠ ⊥)
    {t : S} (htP : t ∈ P) (ht0 : t ≠ 0)
    (ht_irr : Irreducible (algebraMap S (Localization.AtPrime P) t)) :
    letI : Algebra (Polynomial ℂ) S := (Polynomial.aeval t).toAlgebra
    Algebra.FormallyEtale (Polynomial ℂ) (Localization.AtPrime P) := by
  letI : Algebra (Polynomial ℂ) S := (Polynomial.aeval t).toAlgebra
  haveI : IsScalarTower ℂ (Polynomial ℂ) S :=
    IsScalarTower.of_algebraMap_eq' (Polynomial.aeval t).comp_algebraMap.symm
  haveI : IsScalarTower ℂ (Polynomial ℂ) (Localization.AtPrime P) :=
    IsScalarTower.to₁₂₄ ℂ (Polynomial ℂ) S (Localization.AtPrime P)
  have hinj : Function.Injective (algebraMap (Polynomial ℂ) S) :=
    polynomial_injective_of_mem_proper_prime htP ht0
  haveI : Module.IsTorsionFree (Polynomial ℂ) S := by
    constructor
    intro a ha x y hxy
    simp only [Algebra.smul_def] at hxy
    have ha0 : a ≠ 0 := by
      intro h0
      subst h0
      exact one_ne_zero (ha.left (by simp : (0 : Polynomial ℂ) * 1 = 0 * 0))
    have ha' : algebraMap (Polynomial ℂ) S a ≠ 0 := by
      intro h0
      exact ha0 (hinj (by simpa using h0))
    exact mul_left_cancel₀ ha' hxy
  haveI : Module.Flat (Polynomial ℂ) S := inferInstance
  haveI : Algebra.FiniteType (Polynomial ℂ) S := Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  haveI : Algebra.FinitePresentation (Polynomial ℂ) S :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : Algebra.EssFiniteType (Polynomial ℂ) S := inferInstance
  let p : Ideal (Polynomial ℂ) := P.under (Polynomial ℂ)
  haveI : p.IsPrime := Ideal.IsPrime.under (Polynomial ℂ) P
  haveI : P.LiesOver p := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver p P
  haveI : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hP0 (Localization.AtPrime P)
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0
  haveI : CharZero p.ResidueField := by
    haveI : Algebra ℂ p.ResidueField :=
      RingHom.toAlgebra ((algebraMap (Polynomial ℂ) p.ResidueField).comp (algebraMap ℂ (Polynomial ℂ)))
    exact charZero_of_injective_algebraMap (algebraMap ℂ p.ResidueField).injective
  haveI : Algebra.FiniteType ℂ P.ResidueField := by
    have hsurj : Function.Surjective (IsScalarTower.toAlgHom ℂ S P.ResidueField) := by
      intro z
      obtain ⟨v, rfl⟩ := IsLocalRing.residue_surjective z
      obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj P.primeCompl v
      have hsP : s.1 ∉ P := s.2
      obtain ⟨b, hp_ex⟩ := Ideal.IsMaximal.exists_inv inferInstance hsP
      obtain ⟨q_el, hqP, hsb⟩ := hp_ex
      refine ⟨a * b, ?_⟩
      have hsq : algebraMap S P.ResidueField s.1 * algebraMap S P.ResidueField b = 1 := by
        have hq0 : algebraMap S P.ResidueField q_el = 0 :=
          (Ideal.algebraMap_residueField_eq_zero (I := P)).mpr hqP
        have h1 := congr_arg (algebraMap S P.ResidueField) hsb
        rw [map_add, map_mul, map_one, hq0, add_zero] at h1
        simpa [mul_comm] using h1
      have hvs : IsLocalRing.residue (Localization.AtPrime P) v * algebraMap S P.ResidueField s.1 =
          algebraMap S P.ResidueField a := by
        have h1 := congr_arg (IsLocalRing.residue (Localization.AtPrime P)) has
        rw [map_mul] at h1
        exact h1
      change algebraMap S P.ResidueField (a * b) = IsLocalRing.residue (Localization.AtPrime P) v
      rw [map_mul, ← hvs, mul_assoc, hsq, mul_one]
    exact Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom ℂ S P.ResidueField) hsurj
  have hAlg_C : Algebra.IsAlgebraic ℂ P.ResidueField := isAlgebraic_of_field_finiteType
  haveI : Algebra.IsAlgebraic p.ResidueField P.ResidueField := by
    letI : Algebra ℂ p.ResidueField :=
      RingHom.toAlgebra ((algebraMap (Polynomial ℂ) p.ResidueField).comp (algebraMap ℂ (Polynomial ℂ)))
    haveI : IsScalarTower ℂ p.ResidueField P.ResidueField :=
      IsScalarTower.of_algebraMap_eq fun c => by
        rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) P.ResidueField,
          IsScalarTower.algebraMap_apply (Polynomial ℂ) p.ResidueField P.ResidueField]
        rfl
    refine ⟨fun x => ?_⟩
    exact (hAlg_C.isAlgebraic x).tower_top p.ResidueField
  haveI : Algebra.IsSeparable p.ResidueField P.ResidueField := inferInstance
  have hmap_eq : p.map (algebraMap (Polynomial ℂ) (Localization.AtPrime P)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf
      rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply (Polynomial ℂ) S (Localization.AtPrime P),
        ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hf
    · rw [IsDiscreteValuationRing.irreducible_iff_uniformizer] at ht_irr
      rw [ht_irr, Ideal.span_singleton_le_iff_mem]
      have hXp : Polynomial.X ∈ p := by
        change (Polynomial.aeval t) Polynomial.X ∈ P
        simpa using htP
      have hXeq : algebraMap (Polynomial ℂ) (Localization.AtPrime P) Polynomial.X =
          algebraMap S (Localization.AtPrime P) t := by
        rw [IsScalarTower.algebraMap_apply (Polynomial ℂ) S (Localization.AtPrime P)]
        change algebraMap S (Localization.AtPrime P) ((Polynomial.aeval t) Polynomial.X) = _
        simp
      rw [← hXeq]
      exact Ideal.mem_map_of_mem _ hXp
  haveI : Algebra.IsUnramifiedAt (Polynomial ℂ) P :=
    (Algebra.isUnramifiedAt_iff_map_eq (Polynomial ℂ) p P).mpr ⟨inferInstance, hmap_eq⟩
  haveI : Algebra.IsEtaleAt (Polynomial ℂ) P :=
    Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat P
  exact inferInstance

private lemma formallySmooth_polynomial_complex : Algebra.FormallySmooth ℂ (Polynomial ℂ) :=
  Algebra.FormallySmooth.of_equiv (MvPolynomial.pUnitAlgEquiv.{0, 0} ℂ)

private lemma smooth_of_isDedekindDomain {S : Type*} [CommRing S] [IsDomain S]
    [Algebra ℂ S] [Algebra.FiniteType ℂ S] [IsDedekindDomain S] :
    Algebra.Smooth ℂ S := by
  haveI : Algebra.FinitePresentation ℂ S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr fun q => ?_), inferInstance⟩
  change Algebra.FormallySmooth ℂ (Localization.AtPrime q.asIdeal)
  by_cases hbot : q.asIdeal = ⊥
  · haveI : IsFractionRing S (Localization.AtPrime q.asIdeal) := by
      unfold IsFractionRing
      have heq : q.asIdeal.primeCompl = nonZeroDivisors S := by
        ext x
        simp [Ideal.primeCompl, hbot, mem_nonZeroDivisors_iff_ne_zero]
      rw [← heq]
      exact Localization.isLocalization
    letI : Field (Localization.AtPrime q.asIdeal) :=
      IsFractionRing.toField (A := S) (K := Localization.AtPrime q.asIdeal)
    haveI : Algebra.EssFiniteType ℂ (Localization.AtPrime q.asIdeal) :=
      Algebra.EssFiniteType.comp ℂ S (Localization.AtPrime q.asIdeal)
    exact Algebra.FormallySmooth.of_perfectField
  · obtain ⟨t, htP, ht0, ht_irr⟩ := exists_uniformizer_mem_prime q.asIdeal hbot
    letI : Algebra (Polynomial ℂ) S := (Polynomial.aeval t).toAlgebra
    haveI : IsScalarTower ℂ (Polynomial ℂ) S :=
      IsScalarTower.of_algebraMap_eq' (Polynomial.aeval t).comp_algebraMap.symm
    haveI : IsScalarTower ℂ (Polynomial ℂ) (Localization.AtPrime q.asIdeal) :=
      IsScalarTower.to₁₂₄ ℂ (Polynomial ℂ) S (Localization.AtPrime q.asIdeal)
    haveI : Algebra.FormallyEtale (Polynomial ℂ) (Localization.AtPrime q.asIdeal) :=
      formallyEtale_of_uniformizer q.asIdeal hbot htP ht0 ht_irr
    haveI : Algebra.FormallySmooth ℂ (Polynomial ℂ) := formallySmooth_polynomial_complex
    exact Algebra.FormallySmooth.comp ℂ (Polynomial ℂ) (Localization.AtPrime q.asIdeal)

private lemma exists_uniformizer_derivation {S : Type*} [CommRing S] [IsDomain S]
    [Algebra ℂ S] [Algebra.FiniteType ℂ S] [IsDedekindDomain S]
    (P : Ideal S) [P.IsPrime] (hP0 : P ≠ ⊥) :
    ∃ (t : S) (dt : Derivation ℂ (Localization.AtPrime P) (Localization.AtPrime P)),
      t ∈ P ∧ t ≠ 0 ∧ Irreducible (algebraMap S (Localization.AtPrime P) t) ∧
      dt (algebraMap S (Localization.AtPrime P) t) = 1 ∧
      (∀ (D₁ D₂ : Derivation ℂ (FractionRing S) (FractionRing S)),
        D₁ (algebraMap S (FractionRing S) t) = D₂ (algebraMap S (FractionRing S) t) → D₁ = D₂) := by
  obtain ⟨t, htP, ht0, ht_irr⟩ := exists_uniformizer_mem_prime P hP0
  letI : Algebra (Polynomial ℂ) S := (Polynomial.aeval t).toAlgebra
  haveI : IsScalarTower ℂ (Polynomial ℂ) S :=
    IsScalarTower.of_algebraMap_eq' (Polynomial.aeval t).comp_algebraMap.symm
  haveI : IsScalarTower ℂ (Polynomial ℂ) (Localization.AtPrime P) :=
    IsScalarTower.to₁₂₄ ℂ (Polynomial ℂ) S (Localization.AtPrime P)
  haveI : Algebra.FormallyEtale (Polynomial ℂ) (Localization.AtPrime P) :=
    formallyEtale_of_uniformizer P hP0 htP ht0 ht_irr
  let dX : Derivation ℂ (Polynomial ℂ) (Localization.AtPrime P) :=
    pushDeriv (R := ℂ) (A := Polynomial ℂ) (B := Localization.AtPrime P) polyDeriv
  obtain ⟨dt, hdt⟩ := exists_liftDeriv_of_formallySmooth (R := ℂ) (A := Polynomial ℂ)
    (B := Localization.AtPrime P) dX
  have hdt_t : dt (algebraMap S (Localization.AtPrime P) t) = 1 := by
    have hX := hdt Polynomial.X
    have hmap : algebraMap (Polynomial ℂ) (Localization.AtPrime P) Polynomial.X =
        algebraMap S (Localization.AtPrime P) t := by
      rw [IsScalarTower.algebraMap_apply (Polynomial ℂ) S (Localization.AtPrime P)]
      change algebraMap S (Localization.AtPrime P) ((Polynomial.aeval t) Polynomial.X) = _
      simp
    rw [hmap] at hX
    simpa [dX, pushDeriv, polyDeriv] using hX
  refine ⟨t, dt, htP, ht0, ht_irr, hdt_t, ?_⟩
  intro D₁ D₂ hD
  haveI : IsScalarTower ℂ (Polynomial ℂ) (FractionRing S) :=
    IsScalarTower.to₁₂₄ ℂ (Polynomial ℂ) S (FractionRing S)
  let locToFrac : Localization.AtPrime P →ₐ[S] FractionRing S :=
    IsLocalization.liftAlgHom (M := P.primeCompl) (f := Algebra.ofId S (FractionRing S)) (by
      rintro ⟨x, hx⟩
      have hx0 : x ≠ 0 := fun h => hx (h ▸ P.zero_mem)
      exact IsLocalization.map_units (FractionRing S) ⟨x, mem_nonZeroDivisors_of_ne_zero hx0⟩)
  letI : Algebra (Localization.AtPrime P) (FractionRing S) := locToFrac.toAlgebra
  haveI : IsScalarTower S (Localization.AtPrime P) (FractionRing S) :=
    IsScalarTower.of_algebraMap_eq' locToFrac.comp_algebraMap.symm
  haveI : IsScalarTower (Polynomial ℂ) (Localization.AtPrime P) (FractionRing S) :=
    IsScalarTower.of_algebraMap_eq fun f => by
      rw [IsScalarTower.algebraMap_apply (Polynomial ℂ) S (FractionRing S),
        IsScalarTower.algebraMap_apply (Polynomial ℂ) S (Localization.AtPrime P),
        IsScalarTower.algebraMap_apply S (Localization.AtPrime P) (FractionRing S)]
  haveI : IsFractionRing (Localization.AtPrime P) (FractionRing S) :=
    isFractionRing_localization_atPrime P locToFrac (fun s => by simp [locToFrac])
  haveI : Algebra.FormallyEtale (Localization.AtPrime P) (FractionRing S) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Localization.AtPrime P))
  haveI : Algebra.FormallyEtale (Polynomial ℂ) (FractionRing S) :=
    Algebra.FormallyEtale.comp (Polynomial ℂ) (Localization.AtPrime P) (FractionRing S)
  apply deriv_ext_of_formallyUnramified (R := ℂ) (A := Polynomial ℂ) (B := FractionRing S)
  intro f
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c =>
    have hX : algebraMap (Polynomial ℂ) (FractionRing S) Polynomial.X =
        algebraMap S (FractionRing S) t := by
      rw [IsScalarTower.algebraMap_apply (Polynomial ℂ) S (FractionRing S)]
      change algebraMap S (FractionRing S) ((Polynomial.aeval t) Polynomial.X) = _
      simp
    have hmon : Polynomial.monomial n c = Polynomial.C c * Polynomial.X ^ n := by
      rw [Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, map_mul, map_pow, hX, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (FractionRing S),
      ← Algebra.smul_def, D₁.map_smul, D₂.map_smul, Derivation.leibniz_pow,
      Derivation.leibniz_pow, hD]

/- ### Part 3: DVR order arithmetic under `dt` -/

private lemma exists_unique_dvr_pow {V : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] {ϖ : V} (hϖ : Irreducible ϖ) {x : V} (hx : x ≠ 0) :
    ∃ n : ℕ, Associated x (ϖ ^ n) :=
  IsDiscreteValuationRing.associated_pow_irreducible hx hϖ

private lemma dvr_pow_eq_of_associated {V : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] {ϖ : V} (hϖ : Irreducible ϖ) {m n : ℕ}
    (h : Associated (ϖ ^ m) (ϖ ^ n)) : m = n := by
  by_contra hne
  wlog hlt : m < n generalizing m n
  · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  obtain ⟨u, hu⟩ := h
  have h1 : ϖ ^ m * ((u : V) - ϖ ^ (n - m)) = 0 := by
    have hpow : ϖ ^ n = ϖ ^ m * ϖ ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le]
    rw [hpow] at hu
    linear_combination hu
  have h2 : (u : V) = ϖ ^ (n - m) :=
    sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero m hϖ.ne_zero))
  have hu_unit : IsUnit (ϖ ^ (n - m)) := h2 ▸ u.isUnit
  have hpos : n - m ≠ 0 := by omega
  have hϖ_unit : IsUnit ϖ := isUnit_of_pow_eq_one_or_isUnit hpos hu_unit
  exact hϖ.not_isUnit hϖ_unit
where
  isUnit_of_pow_eq_one_or_isUnit {k : ℕ} (hk : k ≠ 0) (hu : IsUnit (ϖ ^ k)) : IsUnit ϖ := by
    cases k with
    | zero => exact absurd rfl hk
    | succ k =>
      rw [pow_succ] at hu
      exact isUnit_of_mul_isUnit_right hu

private lemma deriv_dvr_pow_associated {V : Type*} [CommRing V] [IsDomain V]
    [Algebra ℂ V] [IsDiscreteValuationRing V]
    {ϖ : V} (hϖ : Irreducible ϖ) (dt : Derivation ℂ V V) (hdt : dt ϖ = 1)
    {x : V} {n : ℕ} (hn : 1 ≤ n) (hx : Associated x (ϖ ^ n)) :
    Associated (dt x) (ϖ ^ (n - 1)) := by
  obtain ⟨u, hu⟩ := hx
  have hx_eq : x = (u⁻¹ : Vˣ) * ϖ ^ n := by
    calc x = x * ((u : V) * (u⁻¹ : Vˣ)) := by simp
      _ = (x * (u : V)) * (u⁻¹ : Vˣ) := by rw [mul_assoc]
      _ = ϖ ^ n * (u⁻¹ : Vˣ) := by rw [hu]
      _ = (u⁻¹ : Vˣ) * ϖ ^ n := mul_comm _ _
  let v : Vˣ := u⁻¹
  have hdv : dt x = (dt (v : V) * ϖ + (v : V) * (n : V)) * ϖ ^ (n - 1) := by
    rw [hx_eq, Derivation.leibniz, Derivation.leibniz_pow, hdt]
    simp only [smul_eq_mul, mul_one, nsmul_eq_mul]
    have hpow : ϖ ^ n = ϖ * ϖ ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    rw [hpow]
    ring
  have hn_unit : IsUnit (n : V) := by
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : (n : V) = algebraMap ℂ V (n : ℂ) := by simp
    rw [this]
    exact (IsUnit.mk0 (n : ℂ) hn0).map (algebraMap ℂ V)
  have hvn_unit : IsUnit ((v : V) * (n : V)) := v.isUnit.mul hn_unit
  have hϖ_mem : ϖ ∈ IsLocalRing.maximalIdeal V :=
    (IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit
  have hterm_mem : dt (v : V) * ϖ ∈ IsLocalRing.maximalIdeal V :=
    Ideal.mul_mem_left _ _ hϖ_mem
  have hsum_unit : IsUnit (dt (v : V) * ϖ + (v : V) * (n : V)) := by
    by_contra hnot
    have hsum_mem : dt (v : V) * ϖ + (v : V) * (n : V) ∈ IsLocalRing.maximalIdeal V :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnot
    have hvn_mem : (v : V) * (n : V) ∈ IsLocalRing.maximalIdeal V := by
      have : (v : V) * (n : V) = (dt (v : V) * ϖ + (v : V) * (n : V)) - dt (v : V) * ϖ := by ring
      rw [this]
      exact Ideal.sub_mem _ hsum_mem hterm_mem
    exact ((IsLocalRing.mem_maximalIdeal _).mp hvn_mem) hvn_unit
  rw [hdv]
  refine ⟨hsum_unit.unit⁻¹, ?_⟩
  calc (dt (v : V) * ϖ + (v : V) * (n : V)) * ϖ ^ (n - 1) * (hsum_unit.unit⁻¹ : Vˣ)
      = ((dt (v : V) * ϖ + (v : V) * (n : V)) * (hsum_unit.unit⁻¹ : Vˣ)) * ϖ ^ (n - 1) := by ring
    _ = 1 * ϖ ^ (n - 1) := by simp [IsUnit.unit_spec]
    _ = ϖ ^ (n - 1) := one_mul _

/- ### Part 4: Noether normalization and transcendence degree 1 -/

private lemma surjective_of_isIntegral_complex {R : Type*} [CommRing R] [IsDomain R]
    [Algebra ℂ R] (hint : Algebra.IsIntegral ℂ R) :
    Function.Surjective (algebraMap ℂ R) := by
  intro x
  have hx : IsIntegral ℂ x := hint.isIntegral x
  obtain ⟨p, hp_mon, hp_eval⟩ := hx
  have hnat : ∀ n : ℕ, ∀ g : Polynomial ℂ, g.natDegree ≤ n → g ≠ 0 → Polynomial.aeval x g = 0 →
      ∃ c : ℂ, algebraMap ℂ R c = x := by
    intro n
    induction n with
    | zero =>
      intro g hdeg hg0 hgx
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)] at hg0 hgx
      have hc0 : g.coeff 0 ≠ 0 := by simpa using hg0
      rw [Polynomial.aeval_C] at hgx
      exact absurd ((algebraMap ℂ R).injective (by simpa using hgx)) hc0
    | succ n ih =>
      intro g hdeg hg0 hgx
      by_cases h0 : g.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hg0 hgx
        have hc0 : g.coeff 0 ≠ 0 := by simpa using hg0
        rw [Polynomial.aeval_C] at hgx
        exact absurd ((algebraMap ℂ R).injective (by simpa using hgx)) hc0
      · have hg_deg : g.degree ≠ 0 := by
          intro hd
          exact h0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd))
        obtain ⟨c, hc⟩ := IsAlgClosed.exists_root g hg_deg
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hc
        have hq0 : q ≠ 0 := by
          intro hq0
          rw [hq0, mul_zero] at hq
          exact hg0 hq
        have hmul : (x - algebraMap ℂ R c) * Polynomial.aeval x q = 0 := by
          have := congr_arg (Polynomial.aeval x) hq
          simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
          rw [← this, hgx]
        rcases mul_eq_zero.mp hmul with hlin | hqx
        · exact ⟨c, (sub_eq_zero.mp hlin).symm⟩
        · have hqdeg : q.natDegree ≤ n := by
            have h1 : g.natDegree = (Polynomial.X - Polynomial.C c).natDegree + q.natDegree := by
              rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hq0]
            rw [Polynomial.natDegree_X_sub_C] at h1
            omega
          exact ih q hqdeg hq0 hqx
  exact hnat p.natDegree p le_rfl hp_mon.ne_zero hp_eval

private lemma clear_denom_deriv {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    [hft : Algebra.FiniteType ℂ R] (D : Derivation ℂ (FractionRing R) (FractionRing R)) :
    ∃ (c : R) (E : Derivation ℂ R R), c ≠ 0 ∧
      ∀ r : R, algebraMap R (FractionRing R) (E r) =
        algebraMap R (FractionRing R) c * D (algebraMap R (FractionRing R) r) := by
  rcases hft.out with ⟨s, hs⟩
  have hden : ∀ x : R, ∃ d : R, d ≠ 0 ∧
      ∃ y : R, algebraMap R (FractionRing R) d * D (algebraMap R (FractionRing R) x) =
        algebraMap R (FractionRing R) y := by
    intro x
    obtain ⟨⟨y, d⟩, hyd⟩ := IsLocalization.surj (nonZeroDivisors R) (D (algebraMap R (FractionRing R) x))
    refine ⟨d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, y, ?_⟩
    rw [mul_comm]
    exact hyd
  choose df hdf0 yf hyf using hden
  let c : R := ∏ x ∈ s, df x
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => hdf0 x
  have hmem : ∀ r : R, ∃ y : R, algebraMap R (FractionRing R) c * D (algebraMap R (FractionRing R) r) =
      algebraMap R (FractionRing R) y := by
    intro r
    have hr : r ∈ Algebra.adjoin ℂ (s : Set R) := by rw [hs]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hr
    · intro x hx
      have hdvd : df x ∣ c := Finset.dvd_prod_of_mem df hx
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q * yf x, ?_⟩
      rw [hq, map_mul, mul_comm (algebraMap R (FractionRing R) (df x)), mul_assoc, hyf x, ← map_mul]
    · intro z
      refine ⟨0, ?_⟩
      rw [← IsScalarTower.algebraMap_apply ℂ R (FractionRing R), Derivation.map_algebraMap,
        mul_zero, map_zero]
    · rintro a b _ _ ⟨ya, hya⟩ ⟨yb, hyb⟩
      refine ⟨ya + yb, ?_⟩
      rw [map_add, map_add, mul_add, hya, hyb, ← map_add]
    · rintro a b _ _ ⟨ya, hya⟩ ⟨yb, hyb⟩
      refine ⟨a * yb + b * ya, ?_⟩
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
      have h1 : algebraMap R (FractionRing R) c *
          (algebraMap R (FractionRing R) a * D (algebraMap R (FractionRing R) b)) =
          algebraMap R (FractionRing R) (a * yb) := by
        rw [map_mul, ← hyb]; ring
      have h2 : algebraMap R (FractionRing R) c *
          (algebraMap R (FractionRing R) b * D (algebraMap R (FractionRing R) a)) =
          algebraMap R (FractionRing R) (b * ya) := by
        rw [map_mul, ← hya]; ring
      rw [h1, h2, ← map_add]
  choose Efun hEfun using hmem
  have hinj : Function.Injective (algebraMap R (FractionRing R)) :=
    IsFractionRing.injective R (FractionRing R)
  let E : Derivation ℂ R R :=
    { toFun := Efun
      map_add' := fun a b => hinj (by
        rw [← hEfun, map_add, map_add, mul_add, hEfun, hEfun, ← map_add])
      map_smul' := fun z a => hinj (by
        have hz : algebraMap R (FractionRing R) (z • a) = z • algebraMap R (FractionRing R) a := by
          simp [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ R (FractionRing R)]
        rw [← hEfun, hz, D.map_smul, mul_smul_comm, hEfun]
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ R (FractionRing R)])
      map_one_eq_zero' := by
        change Efun 1 = 0
        exact hinj (by rw [← hEfun, map_one, Derivation.map_one_eq_zero, mul_zero, map_zero])
      leibniz' := fun a b => by
        change Efun (a * b) = a • Efun b + b • Efun a
        exact hinj (by
          rw [← hEfun, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add,
            map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, ← hEfun a, ← hEfun b]
          ring) }
  exact ⟨c, E, hc0, fun r => (hEfun r).symm⟩

private lemma exists_linearIndependent_derivs_of_noether {R : Type*} [CommRing R] [IsDomain R]
    [Algebra ℂ R] [Algebra.FiniteType ℂ R] (s : ℕ)
    (g : MvPolynomial (Fin s) ℂ →ₐ[ℂ] R) (hg_inj : Function.Injective g) (hg_int : g.IsIntegral) :
    ∃ E : Fin s → Derivation ℂ R R, LinearIndependent R E := by
  let A := MvPolynomial (Fin s) ℂ
  letI : Algebra A R := g.toAlgebra
  haveI : IsScalarTower ℂ A R := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  let F := FractionRing A
  let K := FractionRing R
  let gF : F →ₐ[ℂ] K :=
    IsLocalization.liftAlgHom (M := nonZeroDivisors A) (f := (IsScalarTower.toAlgHom ℂ R K).comp g) (by
      rintro ⟨a, ha⟩
      have ha0 : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
      have hga0 : g a ≠ 0 := fun h => ha0 (hg_inj (by simpa using h))
      exact IsLocalization.map_units K ⟨g a, mem_nonZeroDivisors_of_ne_zero hga0⟩)
  letI : Algebra F K := gF.toAlgebra
  haveI : IsScalarTower A F K := IsScalarTower.of_algebraMap_eq fun a => by
    change (algebraMap R K) (g a) = gF (algebraMap A F a)
    simp [gF]
  haveI : IsScalarTower ℂ A K := IsScalarTower.to₁₂₄ ℂ A R K
  haveI : IsScalarTower ℂ F K := IsScalarTower.of_algebraMap_eq' gF.comp_algebraMap.symm
  have hFK_alg : Algebra.IsAlgebraic F K := by
    refine ⟨fun x => ?_⟩
    obtain ⟨⟨r, d⟩, hrd⟩ := IsLocalization.surj (nonZeroDivisors R) x
    have hr_intR : IsIntegral A r := hg_int r
    have hd_intR : IsIntegral A d.1 := hg_int d.1
    have hr_int : IsIntegral A (algebraMap R K r) :=
      hr_intR.map (IsScalarTower.toAlgHom A R K)
    have hd_int : IsIntegral A (algebraMap R K d.1) :=
      hd_intR.map (IsScalarTower.toAlgHom A R K)
    have hr_alg : IsAlgebraic F (algebraMap R K r) :=
      (hr_int.tower_top (R := A) (A := F)).isAlgebraic
    have hd_alg : IsAlgebraic F (algebraMap R K d.1) :=
      (hd_int.tower_top (R := A) (A := F)).isAlgebraic
    have hx_eq : x = algebraMap R K r * (algebraMap R K d.1)⁻¹ := by
      have hd_ne : algebraMap R K d.1 ≠ 0 := by
        intro h0
        exact mem_nonZeroDivisors_iff_ne_zero.mp d.2 (IsFractionRing.injective R K (by simpa using h0))
      rw [eq_mul_inv_iff_mul_eq₀ hd_ne]
      exact hrd
    rw [hx_eq]
    exact hr_alg.mul hd_alg.inv
  haveI : Algebra.IsAlgebraic F K := hFK_alg
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  haveI : Algebra.IsSeparable F K := inferInstance
  haveI : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  haveI : Algebra.FormallyEtale A F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  haveI : Algebra.FormallyEtale A K := Algebra.FormallyEtale.comp A F K
  have hlift : ∀ i : Fin s, ∃ (c : R) (E : Derivation ℂ R R), c ≠ 0 ∧
      ∀ j : Fin s, E (g (MvPolynomial.X j)) = if j = i then c else 0 := by
    intro i
    let di : Derivation ℂ A K := pushDeriv (R := ℂ) (A := A) (B := K) (MvPolynomial.pderiv i)
    obtain ⟨Di, hDi⟩ := exists_liftDeriv_of_formallySmooth (R := ℂ) (A := A) (B := K) di
    obtain ⟨c, Ei, hc0, hEi⟩ := clear_denom_deriv (R := R) Di
    refine ⟨c, Ei, hc0, fun j => ?_⟩
    apply IsFractionRing.injective R K
    rw [hEi (g (MvPolynomial.X j))]
    have hmap : algebraMap R K (g (MvPolynomial.X j)) = algebraMap A K (MvPolynomial.X j) := rfl
    rw [hmap, hDi (MvPolynomial.X j)]
    change algebraMap R K c * algebraMap A K (MvPolynomial.pderiv i (MvPolynomial.X j)) = _
    rw [MvPolynomial.pderiv_X, Pi.single_apply]
    split_ifs with hji
    · simp
    · simp
  choose cf Ef hcf0 hEf using hlift
  refine ⟨Ef, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro coeff hsum j
  have hsum_apply : ∀ (T : Finset (Fin s)) (x : R),
      (∑ i ∈ T, coeff i • Ef i) x = ∑ i ∈ T, coeff i * Ef i x := by
    intro T x
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
        Derivation.smul_apply, smul_eq_mul]
  have hev := congr_arg (fun D : Derivation ℂ R R => D (g (MvPolynomial.X j))) hsum
  rw [hsum_apply, Derivation.zero_apply] at hev
  rw [Finset.sum_eq_single j] at hev
  · rw [hEf j j, if_pos rfl] at hev
    exact (mul_eq_zero.mp hev).resolve_right (hcf0 j)
  · intro i _ hij
    rw [hEf i j, if_neg (Ne.symm hij), mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma exists_single_generator_of_rank_one {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (h1 : Module.finrank R M ≤ 1) (hne : ∃ m : M, m ≠ 0) :
    ∃ D : M, ∀ δ : M, ∃ r : R, δ = r • D := by
  let b := Module.Free.chooseBasis R M
  have hcard_le : Fintype.card (Module.Free.ChooseBasisIndex R M) ≤ 1 := by
    rwa [← Module.finrank_eq_card_chooseBasisIndex R M]
  have hne_idx : Nonempty (Module.Free.ChooseBasisIndex R M) := by
    by_contra hemp
    haveI : IsEmpty (Module.Free.ChooseBasisIndex R M) := not_nonempty_iff.mp hemp
    obtain ⟨m, hm⟩ := hne
    have h0 : m = 0 := by
      rw [← b.sum_repr m]
      simp
    exact hm h0
  obtain ⟨i₀⟩ := hne_idx
  have huniq : ∀ i : Module.Free.ChooseBasisIndex R M, i = i₀ := by
    intro i
    by_contra hne'
    have h2 : 2 ≤ Fintype.card (Module.Free.ChooseBasisIndex R M) := by
      have : ({i, i₀} : Finset (Module.Free.ChooseBasisIndex R M)).card = 2 :=
        Finset.card_pair hne'
      rw [← this]
      exact Finset.card_le_univ _
    omega
  refine ⟨b i₀, fun δ => ⟨b.repr δ i₀, ?_⟩⟩
  conv_lhs => rw [← b.sum_repr δ]
  rw [Finset.sum_eq_single i₀]
  · intro i _ hi
    exact absurd (huniq i) hi
  · intro h
    exact absurd (Finset.mem_univ i₀) h

/- ### Part 5: Normalization `S`, Seidenberg's lemma, and Lipman's conductor argument -/

private lemma mem_of_mem_all_localizations {S : Type*} [CommRing S] [IsDomain S]
    {x : FractionRing S}
    (hx : ∀ P : Ideal S, P.IsMaximal → ∃ a : S, ∃ s : S, s ∉ P ∧
      algebraMap S (FractionRing S) s * x = algebraMap S (FractionRing S) a) :
    x ∈ Set.range (algebraMap S (FractionRing S)) := by
  let J : Ideal S :=
    { carrier := {s : S | ∃ a : S, algebraMap S (FractionRing S) s * x = algebraMap S (FractionRing S) a}
      add_mem' := by
        rintro s₁ s₂ ⟨a₁, h1⟩ ⟨a₂, h2⟩
        refine ⟨a₁ + a₂, ?_⟩
        rw [map_add, add_mul, h1, h2, ← map_add]
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c s ⟨a, ha⟩
        refine ⟨c * a, ?_⟩
        simp only [smul_eq_mul, map_mul, mul_assoc, ha] }
  have htop : J = ⊤ := by
    by_contra hne
    obtain ⟨P, hPmax, hJP⟩ := Ideal.exists_le_maximal J hne
    obtain ⟨a, s, hsP, hsx⟩ := hx P hPmax
    have hsJ : s ∈ J := ⟨a, hsx⟩
    exact hsP (hJP hsJ)
  have h1J : (1 : S) ∈ J := htop ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := h1J
  refine ⟨a, ?_⟩
  simpa using ha.symm

private lemma seidenberg_dvr {R S : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S]
    [IsDedekindDomain S] [Algebra.FiniteType ℂ S]
    (hRS_inj : Function.Injective (algebraMap R S))
    (hcond_ex : ∃ c₀ : R, c₀ ≠ 0 ∧ ∀ y : S, ∃ r : R, algebraMap R S r = algebraMap R S c₀ * y)
    (D : Derivation ℂ R R) (D_K : Derivation ℂ (FractionRing S) (FractionRing S))
    (hDK_R : ∀ r : R, D_K (algebraMap S (FractionRing S) (algebraMap R S r)) =
      algebraMap S (FractionRing S) (algebraMap R S (D r)))
    (P : Ideal S) [P.IsPrime] (hP0 : P ≠ ⊥) :
    ∀ x : S, ∃ a : S, ∃ w : S, w ∉ P ∧
      algebraMap S (FractionRing S) w * D_K (algebraMap S (FractionRing S) x) =
        algebraMap S (FractionRing S) a := by
  obtain ⟨t, dt, htP, ht0, ht_irr, hdt_t, huniq_K⟩ := exists_uniformizer_derivation P hP0
  let V := Localization.AtPrime P
  haveI : IsDiscreteValuationRing V :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hP0 V
  let K := FractionRing S
  let locToK : V →ₐ[S] K :=
    IsLocalization.liftAlgHom (M := P.primeCompl) (f := Algebra.ofId S K) (by
      rintro ⟨s, hs⟩
      have hs0 : s ≠ 0 := fun h => hs (h ▸ P.zero_mem)
      exact IsLocalization.map_units K ⟨s, mem_nonZeroDivisors_of_ne_zero hs0⟩)
  letI : Algebra V K := locToK.toAlgebra
  haveI : IsScalarTower S V K := IsScalarTower.of_algebraMap_eq' locToK.comp_algebraMap.symm
  haveI : IsScalarTower ℂ V K := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ S K, IsScalarTower.algebraMap_apply ℂ S V,
      IsScalarTower.algebraMap_apply S V K]
  haveI : IsFractionRing V K :=
    isFractionRing_localization_atPrime P locToK (fun s => locToK.commutes s)
  haveI : Algebra.FormallyEtale V K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors V)
  let dt_toK : Derivation ℂ V K := pushDeriv (R := ℂ) (A := V) (B := K) dt
  obtain ⟨dt_K, hdt_K⟩ := exists_liftDeriv_of_formallySmooth (R := ℂ) (A := V) (B := K) dt_toK
  let sK : K := D_K (algebraMap S K t)
  have hDK_eq : D_K = sK • dt_K := by
    apply huniq_K
    rw [Derivation.smul_apply, smul_eq_mul]
    have htV : algebraMap S K t = algebraMap V K (algebraMap S V t) :=
      IsScalarTower.algebraMap_apply S V K t
    rw [htV, hdt_K]
    change D_K (algebraMap V K (algebraMap S V t)) = sK * algebraMap V K (dt (algebraMap S V t))
    rw [← htV]
    have h1 : dt (algebraMap S V t) = 1 := hdt_t
    rw [h1, map_one, mul_one]
  have hsK_in_V : sK ∈ Set.range (algebraMap V K) := by
    by_contra hnot
    have hval := ValuationRing.isInteger_or_isInteger V sK
    have hsK_inv_in_V : sK⁻¹ ∈ Set.range (algebraMap V K) := by
      rcases hval with h1 | h2
      · exact absurd h1 hnot
      · exact h2
    obtain ⟨z, hz⟩ := hsK_inv_in_V
    have hsK_ne0 : sK ≠ 0 := by
      intro h0
      exact hnot ⟨0, by simp [h0]⟩
    have hz_ne0 : z ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hz
      exact inv_ne_zero hsK_ne0 hz.symm
    obtain ⟨k, hk_assoc⟩ := exists_unique_dvr_pow ht_irr hz_ne0
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk_eq0 : k = 0 := by omega
      rw [hk_eq0, pow_zero] at hk_assoc
      have hz_unit : IsUnit z := associated_one_iff_isUnit.mp hk_assoc
      refine hnot ⟨(hz_unit.unit⁻¹ : Vˣ), ?_⟩
      have : algebraMap V K z * algebraMap V K (hz_unit.unit⁻¹ : Vˣ) = 1 := by
        rw [← map_mul]
        simp [IsUnit.unit_spec]
      rw [hz] at this
      calc algebraMap V K (hz_unit.unit⁻¹ : Vˣ)
          = sK * (sK⁻¹ * algebraMap V K (hz_unit.unit⁻¹ : Vˣ)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hsK_ne0, one_mul]
        _ = sK * 1 := by rw [this]
        _ = sK := mul_one sK
    obtain ⟨c₀, hc₀_ne, hc₀_cond⟩ := hcond_ex
    have hc₀S_ne : algebraMap R S c₀ ≠ 0 := fun h => hc₀_ne (hRS_inj (by simpa using h))
    have hc₀V_ne : algebraMap S V (algebraMap R S c₀) ≠ 0 := by
      intro h
      exact hc₀S_ne (IsFractionRing.injective S K (by
        rw [IsScalarTower.algebraMap_apply S V K, h, map_zero, map_zero]))
    obtain ⟨n₀, hn₀_assoc⟩ := exists_unique_dvr_pow ht_irr hc₀V_ne
    let Pred : ℕ → Prop := fun m =>
      ∃ y : R, y ≠ 0 ∧ Associated (algebraMap S V (algebraMap R S y)) (algebraMap S V t ^ m) ∧
        m % (k + 1) = 1
    have hPred_ne : ∃ m : ℕ, Pred m := by
      let j : ℕ := (k + 1) - n₀ % (k + 1) + 1
      obtain ⟨y, hy⟩ := hc₀_cond (t ^ j)
      have hy0 : y ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hy
        exact mul_ne_zero hc₀S_ne (pow_ne_zero j ht0) hy.symm
      refine ⟨n₀ + j, y, hy0, ?_, ?_⟩
      · rw [hy, map_mul, map_pow, pow_add (algebraMap S V t) n₀ j]
        have h1 : Associated (algebraMap S V (algebraMap R S c₀)) (algebraMap S V t ^ n₀) := hn₀_assoc
        exact h1.mul_right (algebraMap S V t ^ j)
      · dsimp [j]
        have hlt : n₀ % (k + 1) < k + 1 := Nat.mod_lt n₀ (by omega)
        have hdiv : (k + 1) ∣ n₀ + ((k + 1) - n₀ % (k + 1)) := by
          have h1 := Nat.div_add_mod n₀ (k + 1)
          refine ⟨n₀ / (k + 1) + 1, ?_⟩
          rw [mul_add, mul_one]
          omega
        obtain ⟨q, hq⟩ := hdiv
        have heq : n₀ + ((k + 1) - n₀ % (k + 1) + 1) = (k + 1) * q + 1 := by omega
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    classical
    set m : ℕ := Nat.find hPred_ne
    obtain ⟨y, hy0, hy_assoc, hm_mod⟩ := Nat.find_spec hPred_ne
    change m % (k + 1) = 1 at hm_mod
    have hm_ge1 : 1 ≤ m := by
      by_contra hlt
      have hm0 : m = 0 := by omega
      rw [hm0, Nat.zero_mod] at hm_mod
      omega
    have hdy_assoc : Associated (dt (algebraMap S V (algebraMap R S y)))
        (algebraMap S V t ^ (m - 1)) :=
      deriv_dvr_pow_associated ht_irr dt hdt_t hm_ge1 hy_assoc
    have hzDy : z * algebraMap S V (algebraMap R S (D y)) =
        dt (algebraMap S V (algebraMap R S y)) := by
      apply IsFractionRing.injective V K
      rw [map_mul, hz, ← IsScalarTower.algebraMap_apply S V K, ← hDK_R y, hDK_eq,
        Derivation.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hsK_ne0, one_mul,
        IsScalarTower.algebraMap_apply S V K, hdt_K]
      rfl
    have hprod_assoc : Associated (algebraMap S V t ^ k * algebraMap S V (algebraMap R S (D y)))
        (algebraMap S V t ^ (m - 1)) := by
      have h1 : Associated (z * algebraMap S V (algebraMap R S (D y)))
          (algebraMap S V t ^ k * algebraMap S V (algebraMap R S (D y))) :=
        hk_assoc.mul_right _
      exact h1.symm.trans (hzDy ▸ hdy_assoc)
    by_cases hm1 : m = 1
    · rw [hm1, Nat.sub_self, pow_zero] at hprod_assoc
      have hu : IsUnit (algebraMap S V t ^ k * algebraMap S V (algebraMap R S (D y))) :=
        associated_one_iff_isUnit.mp hprod_assoc
      have huk : IsUnit (algebraMap S V t ^ k) := isUnit_of_mul_isUnit_left hu
      cases k with
      | zero => omega
      | succ k' =>
        rw [pow_succ] at huk
        exact ht_irr.not_isUnit (isUnit_of_mul_isUnit_right huk)
    · have hm_ge : k + 2 ≤ m := by
        have hdiv := Nat.div_add_mod m (k + 1)
        have hq_ge : 1 ≤ m / (k + 1) := by
          by_contra hq0
          have hq_eq0 : m / (k + 1) = 0 := Nat.lt_one_iff.mp (not_le.mp hq0)
          rw [hq_eq0, mul_zero, zero_add] at hdiv
          omega
        nlinarith
      have hsub_pow : algebraMap S V t ^ (m - 1) =
          algebraMap S V t ^ k * algebraMap S V t ^ (m - 1 - k) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hsub_pow] at hprod_assoc
      have hDy_assoc : Associated (algebraMap S V (algebraMap R S (D y)))
          (algebraMap S V t ^ (m - 1 - k)) := by
        obtain ⟨u, hu⟩ := hprod_assoc
        refine ⟨u, ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero k ht_irr.ne_zero)
        linear_combination hu
      have hDy0 : D y ≠ 0 := by
        intro h0
        rw [h0, map_zero, map_zero] at hDy_assoc
        have := (associated_zero_iff_eq_zero _).mp hDy_assoc.symm
        exact pow_ne_zero (m - 1 - k) ht_irr.ne_zero this
      have hmod' : (m - 1 - k) % (k + 1) = 1 := by
        have h1 : m = (m - 1 - k) + (k + 1) := by omega
        have hm_mod' : m % (k + 1) = 1 := hm_mod
        rw [h1, Nat.add_mod_right] at hm_mod'
        exact hm_mod'
      have hlt : m - 1 - k < m := by omega
      exact Nat.find_min hPred_ne hlt ⟨D y, hDy0, hDy_assoc, hmod'⟩
  obtain ⟨sV, hsV⟩ := hsK_in_V
  intro x
  have hDKx : D_K (algebraMap S K x) = algebraMap V K (sV * dt (algebraMap S V x)) := by
    rw [hDK_eq, Derivation.smul_apply, smul_eq_mul, ← hsV, map_mul,
      IsScalarTower.algebraMap_apply S V K x, hdt_K]
    rfl
  obtain ⟨⟨a, w⟩, haw⟩ := IsLocalization.surj P.primeCompl (sV * dt (algebraMap S V x))
  refine ⟨a, w.1, w.2, ?_⟩
  rw [hDKx, IsScalarTower.algebraMap_apply S V K w.1, ← map_mul, mul_comm, haw,
    ← IsScalarTower.algebraMap_apply S V K a]

private lemma lipman_conductor_contradiction {R S : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S]
    [IsDedekindDomain S] [Algebra.FiniteType ℂ S]
    (hRS_inj : Function.Injective (algebraMap R S))
    (hcond_ex : ∃ c₀ : R, c₀ ≠ 0 ∧ ∀ y : S, ∃ r : R, algebraMap R S r = algebraMap R S c₀ * y)
    (D : Derivation ℂ R R) (hD_gen : ∀ δ : Derivation ℂ R R, ∃ r : R, δ = r • D)
    (hnot_surj : ¬ Function.Surjective (algebraMap R S)) :
    False := by
  let K := FractionRing S
  haveI : IsScalarTower ℂ R K := IsScalarTower.to₁₂₄ ℂ R S K
  haveI : IsFractionRing R K := by
    have hinj : Function.Injective (algebraMap R K) :=
      (IsFractionRing.injective S K).comp hRS_inj
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨r, hr⟩
      have hr0 : r ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hr
      have hsr0 : algebraMap R S r ≠ 0 := fun h => hr0 (hRS_inj (by simpa using h))
      exact IsLocalization.map_units K ⟨algebraMap R S r, mem_nonZeroDivisors_of_ne_zero hsr0⟩
    · intro z
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors S) z
      obtain ⟨c₀, hc₀_ne, hc₀_cond⟩ := hcond_ex
      obtain ⟨ra, hra⟩ := hc₀_cond a
      obtain ⟨rb, hrb⟩ := hc₀_cond b.1
      have hrb0 : rb ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hrb
        have hc₀S : algebraMap R S c₀ ≠ 0 := fun h => hc₀_ne (hRS_inj (by simpa using h))
        exact mul_ne_zero hc₀S (mem_nonZeroDivisors_iff_ne_zero.mp b.2) hrb.symm
      refine ⟨⟨ra, ⟨rb, mem_nonZeroDivisors_of_ne_zero hrb0⟩⟩, ?_⟩
      change z * algebraMap S K (algebraMap R S rb) = algebraMap S K (algebraMap R S ra)
      rw [hrb, hra, map_mul, map_mul]
      calc z * (algebraMap S K (algebraMap R S c₀) * algebraMap S K b.1)
          = algebraMap S K (algebraMap R S c₀) * (z * algebraMap S K b.1) := by ring
        _ = algebraMap S K (algebraMap R S c₀) * algebraMap S K a := by rw [hab]
    · intro x y hxy
      exact ⟨1, by simp [hinj hxy]⟩
  haveI : Algebra.FormallyEtale R K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  let D_toK : Derivation ℂ R K := pushDeriv (R := ℂ) (A := R) (B := K) D
  obtain ⟨D_K, hDK_R⟩ := exists_liftDeriv_of_formallySmooth (R := ℂ) (A := R) (B := K) D_toK
  have hDK_R' : ∀ r : R, D_K (algebraMap S K (algebraMap R S r)) =
      algebraMap S K (algebraMap R S (D r)) := by
    intro r
    exact hDK_R r
  have hDK_S_mem : ∀ x : S, D_K (algebraMap S K x) ∈ Set.range (algebraMap S K) := by
    intro x
    apply mem_of_mem_all_localizations
    intro P hPmax
    have hP0 : P ≠ ⊥ := by
      intro hbot
      obtain ⟨c₀, hc₀_ne, hc₀_cond⟩ := hcond_ex
      have hc₀S : algebraMap R S c₀ ≠ 0 := fun h => hc₀_ne (hRS_inj (by simpa using h))
      have hc₀_notP : algebraMap R S c₀ ∉ P := by
        rw [hbot, Ideal.mem_bot]
        exact hc₀S
      obtain ⟨inv_c, p_el, hp_el, hinv_eq⟩ := Ideal.IsMaximal.exists_inv hPmax hc₀_notP
      rw [hbot, Ideal.mem_bot] at hp_el
      rw [hp_el, add_zero, mul_comm] at hinv_eq
      apply hnot_surj
      intro y
      obtain ⟨r, hr⟩ := hc₀_cond (inv_c * y)
      refine ⟨r, ?_⟩
      rw [hr, ← mul_assoc, hinv_eq, one_mul]
    haveI : P.IsPrime := hPmax.isPrime
    obtain ⟨a, w, hwP, hwa⟩ := seidenberg_dvr hRS_inj hcond_ex D D_K hDK_R' P hP0 x
    exact ⟨a, w, hwP, hwa⟩
  choose DS_fun hDS_fun using hDK_S_mem
  have hSK_inj : Function.Injective (algebraMap S K) := IsFractionRing.injective S K
  let D_S : Derivation ℂ S S :=
    { toFun := DS_fun
      map_add' := fun a b => hSK_inj (by
        rw [hDS_fun (a + b), map_add, map_add, ← hDS_fun a, ← hDS_fun b, map_add])
      map_smul' := fun z a => hSK_inj (by
        have hz : algebraMap S K (z • a) = z • algebraMap S K a := by
          simp [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ S K]
        rw [hDS_fun (z • a), hz, D_K.map_smul, ← hDS_fun a]
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ S K])
      map_one_eq_zero' := by
        change DS_fun 1 = 0
        exact hSK_inj (by rw [hDS_fun, map_one, Derivation.map_one_eq_zero, map_zero])
      leibniz' := fun a b => by
        change DS_fun (a * b) = a • DS_fun b + b • DS_fun a
        exact hSK_inj (by
          rw [hDS_fun, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
            map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hDS_fun, hDS_fun]) }
  have hDS_R : ∀ r : R, D_S (algebraMap R S r) = algebraMap R S (D r) := by
    intro r
    apply hSK_inj
    change algebraMap S K (DS_fun (algebraMap R S r)) = algebraMap S K (algebraMap R S (D r))
    rw [hDS_fun, hDK_R' r]
  let I : Ideal S :=
    { carrier := {x : S | ∀ y : S, ∃ r : R, algebraMap R S r = x * y}
      add_mem' := by
        intro a b ha hb y
        obtain ⟨ra, hra⟩ := ha y
        obtain ⟨rb, hrb⟩ := hb y
        exact ⟨ra + rb, by rw [map_add, hra, hrb, add_mul]⟩
      zero_mem' := fun _ => ⟨0, by simp⟩
      smul_mem' := by
        intro s a ha y
        obtain ⟨r, hr⟩ := ha (s * y)
        exact ⟨r, by rw [hr]; simp only [smul_eq_mul]; ring⟩ }
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : S) ∈ I := htop ▸ Submodule.mem_top
    apply hnot_surj
    intro y
    obtain ⟨r, hr⟩ := h1 y
    exact ⟨r, by simpa using hr⟩
  have hI_ne_bot : I ≠ ⊥ := by
    obtain ⟨c₀, hc₀_ne, hc₀_cond⟩ := hcond_ex
    intro hbot
    have hc₀I : algebraMap R S c₀ ∈ I := hc₀_cond
    rw [hbot, Ideal.mem_bot] at hc₀I
    exact hc₀_ne (hRS_inj (by simpa using hc₀I))
  obtain ⟨P, hPmax, hIP⟩ := Ideal.exists_le_maximal I hI_ne_top
  haveI : P.IsPrime := hPmax.isPrime
  have hP0 : P ≠ ⊥ := fun hbot => hI_ne_bot (le_bot_iff.mp (hbot ▸ hIP))
  have hDS_I : ∀ a ∈ I, D_S a ∈ I := by
    intro a ha y
    obtain ⟨r1, hr1⟩ := ha y
    obtain ⟨r2, hr2⟩ := ha (D_S y)
    refine ⟨D r1 - r2, ?_⟩
    rw [map_sub, ← hDS_R r1, hr1, Derivation.leibniz, hr2]
    simp only [smul_eq_mul]
    ring
  obtain ⟨t, dt, htP, ht0, ht_irr, hdt_t, huniq_K⟩ := exists_uniformizer_derivation P hP0
  let V := Localization.AtPrime P
  haveI : IsDiscreteValuationRing V :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hP0 V
  let locToK : V →ₐ[S] K :=
    IsLocalization.liftAlgHom (M := P.primeCompl) (f := Algebra.ofId S K) (by
      rintro ⟨s, hs⟩
      have hs0 : s ≠ 0 := fun h => hs (h ▸ P.zero_mem)
      exact IsLocalization.map_units K ⟨s, mem_nonZeroDivisors_of_ne_zero hs0⟩)
  letI : Algebra V K := locToK.toAlgebra
  haveI : IsScalarTower S V K := IsScalarTower.of_algebraMap_eq' locToK.comp_algebraMap.symm
  haveI : IsScalarTower ℂ V K := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ S K, IsScalarTower.algebraMap_apply ℂ S V,
      IsScalarTower.algebraMap_apply S V K]
  haveI : IsFractionRing V K :=
    isFractionRing_localization_atPrime P locToK (fun s => locToK.commutes s)
  haveI : Algebra.FormallyEtale V K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors V)
  let dt_toK : Derivation ℂ V K := pushDeriv (R := ℂ) (A := V) (B := K) dt
  obtain ⟨dt_K, hdt_K⟩ := exists_liftDeriv_of_formallySmooth (R := ℂ) (A := V) (B := K) dt_toK
  have hDK_eq : D_K = algebraMap S K (D_S t) • dt_K := by
    apply huniq_K
    rw [Derivation.smul_apply, smul_eq_mul]
    have htV : algebraMap S K t = algebraMap V K (algebraMap S V t) :=
      IsScalarTower.algebraMap_apply S V K t
    rw [htV, hdt_K]
    change D_K (algebraMap V K (algebraMap S V t)) =
      algebraMap S K (DS_fun t) * algebraMap V K (dt (algebraMap S V t))
    rw [← htV, hDS_fun t]
    have h1 : dt (algebraMap S V t) = 1 := hdt_t
    rw [h1, map_one, mul_one]
  let OrdI : ℕ → Prop := fun n =>
    ∃ a : S, a ∈ I ∧ a ≠ 0 ∧ Associated (algebraMap S V a) (algebraMap S V t ^ n)
  have hOrdI_ne : ∃ n : ℕ, OrdI n := by
    obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_ne_bot
    have haV0 : algebraMap S V a ≠ 0 := fun h => ha0 (hSK_inj (by
      rw [IsScalarTower.algebraMap_apply S V K, h, map_zero, map_zero]))
    obtain ⟨n, hn⟩ := exists_unique_dvr_pow ht_irr haV0
    exact ⟨n, a, haI, ha0, hn⟩
  classical
  set e : ℕ := Nat.find hOrdI_ne
  obtain ⟨c, hcI, hc0, hc_assoc⟩ := Nat.find_spec hOrdI_ne
  change Associated (algebraMap S V c) (algebraMap S V t ^ e) at hc_assoc
  have he_pos : 1 ≤ e := by
    by_contra hlt
    have he0 : e = 0 := by omega
    rw [he0, pow_zero] at hc_assoc
    have hc_unit : IsUnit (algebraMap S V c) := associated_one_iff_isUnit.mp hc_assoc
    have hcP : c ∈ P := hIP hcI
    have hc_nonunit : ¬ IsUnit (algebraMap S V c) := by
      have hmem : algebraMap S V c ∈ IsLocalRing.maximalIdeal V := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ hcP
      exact (IsLocalRing.mem_maximalIdeal _).mp hmem
    exact hc_nonunit hc_unit
  have hSV_inj : Function.Injective (algebraMap S V) := fun a b h =>
    hSK_inj (by rw [IsScalarTower.algebraMap_apply S V K, IsScalarTower.algebraMap_apply S V K, h])
  have hclear_S : ∃ (u : S) (E_S : Derivation ℂ S S), u ∉ P ∧
      ∀ x : S, algebraMap S V (E_S x) = algebraMap S V u * dt (algebraMap S V x) := by
    rcases (inferInstance : Algebra.FiniteType ℂ S).out with ⟨T, hT⟩
    have hden : ∀ x : S, ∃ w : S, w ∉ P ∧
        ∃ y : S, algebraMap S V w * dt (algebraMap S V x) = algebraMap S V y := by
      intro x
      obtain ⟨⟨y, w⟩, hyw⟩ := IsLocalization.surj P.primeCompl (dt (algebraMap S V x))
      refine ⟨w.1, w.2, y, ?_⟩
      rw [mul_comm]
      exact hyw
    choose wf hwf yf hyf using hden
    let u : S := ∏ x ∈ T, wf x
    have huP : u ∉ P := by
      intro hmem
      have : ∃ x ∈ T, wf x ∈ P := (Ideal.IsPrime.prod_mem_iff).mp hmem
      obtain ⟨x, _, hx⟩ := this
      exact hwf x hx
    have hmem : ∀ x : S, ∃ y : S, algebraMap S V u * dt (algebraMap S V x) = algebraMap S V y := by
      intro x
      have hx : x ∈ Algebra.adjoin ℂ (T : Set S) := by rw [hT]; trivial
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
      · intro g hg
        obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem wf hg
        refine ⟨q * yf g, ?_⟩
        have hu_eq : u = wf g * q := hq
        rw [hu_eq, map_mul, mul_comm (algebraMap S V (wf g)), mul_assoc, hyf g, ← map_mul]
      · intro z
        refine ⟨0, ?_⟩
        rw [← IsScalarTower.algebraMap_apply ℂ S V, Derivation.map_algebraMap, mul_zero, map_zero]
      · rintro a b _ _ ⟨ya, hya⟩ ⟨yb, hyb⟩
        refine ⟨ya + yb, ?_⟩
        rw [map_add, map_add, mul_add, hya, hyb, ← map_add]
      · rintro a b _ _ ⟨ya, hya⟩ ⟨yb, hyb⟩
        refine ⟨a * yb + b * ya, ?_⟩
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, map_add, map_mul, map_mul]
        have h1 : algebraMap S V u * (algebraMap S V a * dt (algebraMap S V b)) =
            algebraMap S V a * algebraMap S V yb := by rw [← hyb]; ring
        have h2 : algebraMap S V u * (algebraMap S V b * dt (algebraMap S V a)) =
            algebraMap S V b * algebraMap S V ya := by rw [← hya]; ring
        rw [h1, h2]
    choose Efun hEfun using hmem
    let E_S : Derivation ℂ S S :=
      { toFun := Efun
        map_add' := fun a b => hSV_inj (by rw [← hEfun, map_add, map_add, mul_add, hEfun, hEfun, ← map_add])
        map_smul' := fun z a => hSV_inj (by
          have hz : algebraMap S V (z • a) = z • algebraMap S V a := by
            simp [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ S V]
          rw [← hEfun, hz, dt.map_smul, mul_smul_comm, hEfun]
          simp [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ S V])
        map_one_eq_zero' := by
          change Efun 1 = 0
          exact hSV_inj (by rw [← hEfun, map_one, Derivation.map_one_eq_zero, mul_zero, map_zero])
        leibniz' := fun a b => by
          change Efun (a * b) = a • Efun b + b • Efun a
          exact hSV_inj (by
            rw [← hEfun, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add,
              map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, ← hEfun a, ← hEfun b]
            ring) }
    exact ⟨u, E_S, huP, fun x => (hEfun x).symm⟩
  obtain ⟨u, E_S, huP, hE_S⟩ := hclear_S
  have hDSt_ne0 : D_S t ≠ 0 := by
    intro h0
    have hDK_zero : D_K = 0 := by
      rw [hDK_eq, h0, map_zero, zero_smul]
    have hD_zero : D = 0 := by
      ext r
      apply hRS_inj
      apply hSK_inj
      rw [← hDK_R' r, hDK_zero, Derivation.zero_apply, Derivation.zero_apply, map_zero, map_zero]
    have hcuI : c * u ∈ I := I.mul_mem_right u hcI
    have hfun : ∀ r : R, ∃ r' : R, algebraMap R S r' = (c * u) * E_S (algebraMap R S r) :=
      fun r => hcuI (E_S (algebraMap R S r))
    choose δfun hδfun using hfun
    let δ : Derivation ℂ R R :=
      { toFun := δfun
        map_add' := fun a b => hRS_inj (by rw [hδfun, map_add, map_add, mul_add, ← hδfun, ← hδfun, map_add])
        map_smul' := fun z a => hRS_inj (by
          have hz : algebraMap R S (z • a) = z • algebraMap R S a := by
            simp [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ R S]
          rw [hδfun, hz, E_S.map_smul, mul_smul_comm, ← hδfun]
          simp [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ R S])
        map_one_eq_zero' := by
          change δfun 1 = 0
          exact hRS_inj (by rw [hδfun, map_one, Derivation.map_one_eq_zero, mul_zero, map_zero])
        leibniz' := fun a b => by
          change δfun (a * b) = a • δfun b + b • δfun a
          exact hRS_inj (by
            rw [hδfun, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add,
              map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hδfun, hδfun]
            ring) }
    obtain ⟨r₀, hr₀⟩ := hD_gen δ
    have hδ0 : δ = 0 := by rw [hr₀, hD_zero, smul_zero]
    have hES_R0 : ∀ r : R, E_S (algebraMap R S r) = 0 := by
      intro r
      have h1 : (c * u) * E_S (algebraMap R S r) = 0 := by
        change (c * u) * E_S (algebraMap R S r) = 0
        rw [← hδfun r]
        change algebraMap R S (δ r) = 0
        rw [hδ0, Derivation.zero_apply, map_zero]
      have hu0 : u ≠ 0 := fun h => huP (h ▸ P.zero_mem)
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hc0 hu0)
    have hES_t : E_S t = u := by
      apply hSV_inj
      rw [hE_S t, hdt_t, mul_one]
    have hES_K : ∀ r : R, dt_K (algebraMap S K (algebraMap R S r)) = 0 := by
      intro r
      have h1 : algebraMap S V u * dt (algebraMap S V (algebraMap R S r)) = 0 := by
        rw [← hE_S, hES_R0 r, map_zero]
      have huV0 : algebraMap S V u ≠ 0 := fun h => huP ((hSV_inj (by simpa using h)) ▸ P.zero_mem)
      have h2 := (mul_eq_zero.mp h1).resolve_left huV0
      rw [IsScalarTower.algebraMap_apply S V K, hdt_K]
      change algebraMap V K (dt (algebraMap S V (algebraMap R S r))) = 0
      rw [h2, map_zero]
    have hdt_K_zero : dt_K = 0 := by
      apply deriv_ext_of_formallyUnramified (R := ℂ) (A := R) (B := K)
      intro r
      exact hES_K r
    have h10 : (1 : K) = 0 := by
      have := congr_arg (fun d : Derivation ℂ K K => d (algebraMap S K t)) hdt_K_zero
      rw [IsScalarTower.algebraMap_apply S V K t, hdt_K] at this
      change algebraMap V K (dt (algebraMap S V t)) = 0 at this
      rw [hdt_t, map_one] at this
      exact this
    exact one_ne_zero h10
  have hDSt_unit : IsUnit (algebraMap S V (D_S t)) := by
    have hDSt_V0 : algebraMap S V (D_S t) ≠ 0 := fun h => hDSt_ne0 (hSV_inj (by simpa using h))
    obtain ⟨m, hm_assoc⟩ := exists_unique_dvr_pow ht_irr hDSt_V0
    have hm0 : m = 0 := by
      have hdiv_all : ∀ y : S, ∃ r : R, algebraMap S K (algebraMap R S r) * algebraMap S K (D_S t) =
          algebraMap S K (y * c * u) := by
        intro y
        have hycI : y * c ∈ I := I.mul_mem_left y hcI
        have hfun : ∀ a : R, ∃ b : R, algebraMap R S b = (y * c) * E_S (algebraMap R S a) :=
          fun a => hycI (E_S (algebraMap R S a))
        choose δfun hδfun using hfun
        let δ : Derivation ℂ R R :=
          { toFun := δfun
            map_add' := fun a b => hRS_inj (by rw [hδfun, map_add, map_add, mul_add, ← hδfun, ← hδfun, map_add])
            map_smul' := fun z a => hRS_inj (by
              have hz : algebraMap R S (z • a) = z • algebraMap R S a := by
                simp [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ R S]
              rw [hδfun, hz, E_S.map_smul, mul_smul_comm, ← hδfun]
              simp [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ R S])
            map_one_eq_zero' := by
              change δfun 1 = 0
              exact hRS_inj (by rw [hδfun, map_one, Derivation.map_one_eq_zero, mul_zero, map_zero])
            leibniz' := fun a b => by
              change δfun (a * b) = a • δfun b + b • δfun a
              exact hRS_inj (by
                rw [hδfun, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add,
                  map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hδfun, hδfun]
                ring) }
        obtain ⟨r, hr⟩ := hD_gen δ
        refine ⟨r, ?_⟩
        have hK_eq : (algebraMap S K (algebraMap R S r) * algebraMap S K (D_S t)) • dt_K =
            (algebraMap S K (y * c * u)) • dt_K := by
          apply deriv_ext_of_formallyUnramified (R := ℂ) (A := R) (B := K)
          intro a
          have hL : ((algebraMap S K (algebraMap R S r) * algebraMap S K (D_S t)) • dt_K)
              (algebraMap R K a) = algebraMap S K (algebraMap R S (δ a)) := by
            rw [Derivation.smul_apply, smul_eq_mul, mul_assoc]
            have h1 : algebraMap S K (D_S t) * dt_K (algebraMap R K a) =
                D_K (algebraMap R K a) := by
              rw [hDK_eq, Derivation.smul_apply, smul_eq_mul]
            rw [h1, hDK_R a]
            change algebraMap S K (algebraMap R S r) * algebraMap S K (algebraMap R S (D a)) = _
            rw [← map_mul, ← map_mul, hr, Derivation.smul_apply, smul_eq_mul]
          have hR : ((algebraMap S K (y * c * u)) • dt_K) (algebraMap R K a) =
              algebraMap S K (algebraMap R S (δ a)) := by
            rw [Derivation.smul_apply, smul_eq_mul]
            have h1 : algebraMap S K u * dt_K (algebraMap R K a) =
                algebraMap S K (E_S (algebraMap R S a)) := by
              change algebraMap S K u * dt_K (algebraMap S K (algebraMap R S a)) = _
              rw [IsScalarTower.algebraMap_apply S V K (algebraMap R S a), hdt_K]
              change algebraMap S K u * algebraMap V K (dt (algebraMap S V (algebraMap R S a))) = _
              rw [IsScalarTower.algebraMap_apply S V K u, ← map_mul, ← hE_S,
                ← IsScalarTower.algebraMap_apply S V K]
            calc algebraMap S K (y * c * u) * dt_K (algebraMap R K a)
                = algebraMap S K (y * c) * (algebraMap S K u * dt_K (algebraMap R K a)) := by
                    rw [map_mul]; ring
              _ = algebraMap S K (y * c) * algebraMap S K (E_S (algebraMap R S a)) := by rw [h1]
              _ = algebraMap S K (algebraMap R S (δ a)) := by
                    change algebraMap S K (y * c) * algebraMap S K (E_S (algebraMap R S a)) =
                      algebraMap S K (algebraMap R S (δfun a))
                    rw [← map_mul, hδfun a]
          exact hL.trans hR.symm
        have := congr_arg (fun d : Derivation ℂ K K => d (algebraMap S K t)) hK_eq
        rw [Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul,
          IsScalarTower.algebraMap_apply S V K t, hdt_K] at this
        change (algebraMap S K (algebraMap R S r) * algebraMap S K (D_S t)) *
            algebraMap V K (dt (algebraMap S V t)) =
          algebraMap S K (y * c * u) * algebraMap V K (dt (algebraMap S V t)) at this
        rw [hdt_t, map_one, mul_one, mul_one] at this
        exact this
      obtain ⟨r1, hr1⟩ := hdiv_all 1
      let z : S := algebraMap R S r1
      have hz_mul : z * D_S t = c * u := by
        apply hSK_inj
        simpa [z, one_mul, map_mul] using hr1
      have hzI : z ∈ I := by
        intro y
        obtain ⟨ry, hry⟩ := hdiv_all y
        refine ⟨ry, ?_⟩
        apply mul_right_cancel₀ hDSt_ne0
        apply hSK_inj
        rw [map_mul, hry]
        have h1 : y * c * u = z * y * D_S t := by
          calc y * c * u = y * (c * u) := by ring
            _ = y * (z * D_S t) := by rw [← hz_mul]
            _ = z * y * D_S t := by ring
        rw [h1]
      have hu0 : u ≠ 0 := fun h => huP (h ▸ P.zero_mem)
      have hz0 : z ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hz_mul
        exact mul_ne_zero hc0 hu0 hz_mul.symm
      have hzV0 : algebraMap S V z ≠ 0 := fun h => hz0 (hSV_inj (by simpa using h))
      obtain ⟨n, hn_assoc⟩ := exists_unique_dvr_pow ht_irr hzV0
      have he_le_n : e ≤ n := Nat.find_min' hOrdI_ne ⟨z, hzI, hz0, hn_assoc⟩
      have hu_mem : u ∈ P.primeCompl := huP
      have hu_unit : IsUnit (algebraMap S V u) := IsLocalization.map_units V ⟨u, hu_mem⟩
      have hprod_assoc : Associated (algebraMap S V t ^ (n + m)) (algebraMap S V t ^ e) := by
        have h1 : Associated (algebraMap S V z * algebraMap S V (D_S t))
            (algebraMap S V t ^ n * algebraMap S V t ^ m) :=
          hn_assoc.mul_mul hm_assoc
        rw [← map_mul, hz_mul, map_mul, ← pow_add] at h1
        have h2 : Associated (algebraMap S V c * algebraMap S V u) (algebraMap S V c) :=
          (associated_mul_unit_right _ _ hu_unit).symm
        exact h1.symm.trans (h2.trans hc_assoc)
      have hnm : n + m = e := dvr_pow_eq_of_associated ht_irr hprod_assoc
      omega
    rw [hm0, pow_zero] at hm_assoc
    exact associated_one_iff_isUnit.mp hm_assoc
  have hDcI : D_S c ∈ I := hDS_I c hcI
  have hDcV : algebraMap S V (D_S c) = algebraMap S V (D_S t) * dt (algebraMap S V c) := by
    apply IsFractionRing.injective V K
    rw [← IsScalarTower.algebraMap_apply S V K]
    change algebraMap S K (DS_fun c) = _
    rw [hDS_fun c, hDK_eq, Derivation.smul_apply, smul_eq_mul, map_mul,
      ← IsScalarTower.algebraMap_apply S V K, IsScalarTower.algebraMap_apply S V K c, hdt_K]
    rfl
  have hdc_assoc : Associated (dt (algebraMap S V c)) (algebraMap S V t ^ (e - 1)) :=
    deriv_dvr_pow_associated ht_irr dt hdt_t he_pos hc_assoc
  have hDc_assoc : Associated (algebraMap S V (D_S c)) (algebraMap S V t ^ (e - 1)) := by
    rw [hDcV]
    exact (associated_unit_mul_left _ _ hDSt_unit).trans hdc_assoc
  have hDc0 : D_S c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hDc_assoc
    exact pow_ne_zero (e - 1) ht_irr.ne_zero ((associated_zero_iff_eq_zero _).mp hDc_assoc.symm)
  exact Nat.find_min hOrdI_ne (by omega : e - 1 < e) ⟨D_S c, hDcI, hDc0, hDc_assoc⟩

end ZariskiLipmanH1

theorem OMA.solution : OMA.R_wp_zariski_lipman_conjecture_R1.H1 := by
  intro R _ _ _ hft hfp hnoeth hnot_surj _ hfin hfree hle1
  haveI : Algebra.FiniteType ℂ R := hft
  haveI : Algebra.FinitePresentation ℂ R := hfp
  haveI : IsNoetherianRing R := hnoeth
  haveI : Module.Finite R (Derivation ℂ R R) := hfin
  haveI : Module.Free R (Derivation ℂ R R) := hfree
  obtain ⟨s, g, hg_inj, hg_int⟩ := exists_integral_inj_algHom_of_fg ℂ R
  have hs_ne0 : s ≠ 0 := by
    intro hs0
    subst hs0
    have hint : Algebra.IsIntegral ℂ R := by
      refine ⟨fun r => ?_⟩
      obtain ⟨p, hp_mon, hp_eval⟩ := hg_int r
      let e0 : MvPolynomial (Fin 0) ℂ ≃ₐ[ℂ] ℂ := MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)
      refine ⟨p.map e0.toRingHom, hp_mon.map e0.toRingHom, ?_⟩
      have heq : (g.toRingHom).comp (e0.symm.toRingHom) = algebraMap ℂ R := by
        ext c
        simp [e0]
      have h1 : Polynomial.eval₂ (algebraMap ℂ R) r (p.map e0.toRingHom) =
          Polynomial.eval₂ g.toRingHom r p := by
        rw [Polynomial.eval₂_map]
        congr 1
        ext c
        · change algebraMap ℂ R (e0 (MvPolynomial.C c)) = g (MvPolynomial.C c)
          rw [← MvPolynomial.algebraMap_eq, e0.commutes, g.commutes]
          rfl
        · exact Fin.elim0 c
      change Polynomial.eval₂ (algebraMap ℂ R) r (p.map e0.toRingHom) = 0
      rw [h1]
      exact hp_eval
    exact hnot_surj (ZariskiLipmanH1.surjective_of_isIntegral_complex hint)
  obtain ⟨E, hE_li⟩ := ZariskiLipmanH1.exists_linearIndependent_derivs_of_noether s g hg_inj hg_int
  have hs_le1 : s ≤ 1 := by
    have hcard : Fintype.card (Fin s) ≤ Module.finrank R (Derivation ℂ R R) :=
      hE_li.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    omega
  have hs1 : s = 1 := by omega
  subst hs1
  have hE0_ne : E 0 ≠ 0 := hE_li.ne_zero 0
  obtain ⟨D, hD_gen⟩ := ZariskiLipmanH1.exists_single_generator_of_rank_one hle1 ⟨E 0, hE0_ne⟩
  let eq1 : PUnit.{1} ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun i => (Fin.eq_zero i).symm }
  let e1 : Polynomial ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ :=
    (MvPolynomial.pUnitAlgEquiv.{0, 0} ℂ).symm.trans (MvPolynomial.renameEquiv ℂ eq1)
  let g1 : Polynomial ℂ →ₐ[ℂ] R := g.comp e1.toAlgHom
  have hg1_inj : Function.Injective g1 := hg_inj.comp e1.injective
  have hg1_int : g1.IsIntegral := fun r => by
    obtain ⟨p, hp_mon, hp_eval⟩ := hg_int r
    refine ⟨p.map e1.symm.toRingHom, hp_mon.map e1.symm.toRingHom, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : g1.toRingHom.comp e1.symm.toRingHom = g.toRingHom := by
      ext x
      · simp [g1]
      · simp [g1]
    rw [hcomp]
    exact hp_eval
  let A := Polynomial ℂ
  letI : Algebra A R := g1.toAlgebra
  haveI : IsScalarTower ℂ A R := IsScalarTower.of_algebraMap_eq' g1.comp_algebraMap.symm
  haveI : Algebra.IsIntegral A R := ⟨hg1_int⟩
  haveI : Algebra.FiniteType A R := Algebra.FiniteType.of_restrictScalars_finiteType ℂ A R
  haveI : Module.Finite A R := Algebra.IsIntegral.finite
  let F := FractionRing A
  let K := FractionRing R
  let gF : F →ₐ[ℂ] K :=
    IsLocalization.liftAlgHom (M := nonZeroDivisors A)
      (f := (IsScalarTower.toAlgHom ℂ R K).comp g1) (by
        rintro ⟨a, ha⟩
        have ha0 : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
        have hga0 : g1 a ≠ 0 := fun h => ha0 (hg1_inj (by simpa using h))
        exact IsLocalization.map_units K ⟨g1 a, mem_nonZeroDivisors_of_ne_zero hga0⟩)
  letI : Algebra F K := gF.toAlgebra
  haveI : IsScalarTower A F K := IsScalarTower.of_algebraMap_eq fun a => by
    change (algebraMap R K) (g1 a) = gF (algebraMap A F a)
    simp [gF]
  haveI : IsScalarTower ℂ A K := IsScalarTower.to₁₂₄ ℂ A R K
  haveI : IsScalarTower ℂ F K := IsScalarTower.of_algebraMap_eq' gF.comp_algebraMap.symm
  haveI : FiniteDimensional F K := by
    classical
    obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := A) (M := R)
    change Module.Finite F K
    rw [Module.finite_def]
    refine ⟨t.image (algebraMap R K), ?_⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨r, d⟩, hrd⟩ := IsLocalization.surj (nonZeroDivisors R) x
    have hd_intR : IsIntegral A d.1 := hg1_int d.1
    have hd_int : IsIntegral A (algebraMap R K d.1) := hd_intR.map (IsScalarTower.toAlgHom A R K)
    have hd0 : algebraMap R K d.1 ≠ 0 := by
      intro h0
      exact mem_nonZeroDivisors_iff_ne_zero.mp d.2 (IsFractionRing.injective R K (by simpa using h0))
    have hinv_mem : (algebraMap R K d.1)⁻¹ ∈ Submodule.span F (↑(t.image (algebraMap R K)) : Set K) := by
      have hspan_R : ∀ y : R, algebraMap R K y ∈ Submodule.span F (↑(t.image (algebraMap R K)) : Set K) := by
        intro y
        have hy : y ∈ Submodule.span A (t : Set R) := ht ▸ Submodule.mem_top
        refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
          (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb) ?_ hy
        · intro u hu
          exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu))
        · intro a u _ hu
          have : algebraMap R K (a • u) = algebraMap A F a • algebraMap R K u := by
            rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply A F K,
              IsScalarTower.algebraMap_apply A R K]
          rw [this]
          exact Submodule.smul_mem _ _ hu
      let p := minpoly F (algebraMap R K d.1)
      have hp0 : p.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero (hd_int.tower_top (R := A) (A := F)) hd0
      have hpeval : Polynomial.aeval (algebraMap R K d.1) p = 0 := minpoly.aeval F (algebraMap R K d.1)
      have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • (algebraMap R K d.1) ^ i = 0 := by
        simpa [Polynomial.aeval_eq_sum_range] using hpeval
      have hsplit : p.coeff 0 • (1 : K) +
          ∑ i ∈ Finset.range p.natDegree, p.coeff (i + 1) • (algebraMap R K d.1) ^ (i + 1) = 0 := by
        rw [Finset.sum_range_succ'] at hsum
        simpa [add_comm] using hsum
      have hinv_eq : (algebraMap R K d.1)⁻¹ =
          -(p.coeff 0)⁻¹ • ∑ i ∈ Finset.range p.natDegree, p.coeff (i + 1) • (algebraMap R K d.1) ^ i := by
        apply mul_left_cancel₀ hd0
        rw [mul_inv_cancel₀ hd0, Algebra.mul_smul_comm, Finset.mul_sum]
        have h2 : ∑ x ∈ Finset.range p.natDegree,
            algebraMap R K d.1 * (p.coeff (x + 1) • algebraMap R K d.1 ^ x) =
            ∑ i ∈ Finset.range p.natDegree, p.coeff (i + 1) • algebraMap R K d.1 ^ (i + 1) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Algebra.mul_smul_comm, pow_succ']
        rw [h2]
        have hneg : ∑ i ∈ Finset.range p.natDegree, p.coeff (i + 1) • algebraMap R K d.1 ^ (i + 1) =
            -(p.coeff 0 • (1 : K)) := eq_neg_of_add_eq_zero_right hsplit
        rw [hneg, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hp0, one_smul]
      rw [hinv_eq]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
      rw [← map_pow]
      exact hspan_R (d.1 ^ i)
    have hmul_mem : ∀ y : R, ∀ z ∈ Submodule.span F (↑(t.image (algebraMap R K)) : Set K),
        algebraMap R K y * z ∈ Submodule.span F (↑(t.image (algebraMap R K)) : Set K) := by
      intro y z hz
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb)
        (fun c w _ hw => by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c hw) hz
      rintro _ hw
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨u, _, rfl⟩
      rw [← map_mul]
      have hyu : y * u ∈ Submodule.span A (t : Set R) := ht ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb) ?_ hyu
      · intro v hv
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv))
      · intro a v _ hv
        have : algebraMap R K (a • v) = algebraMap A F a • algebraMap R K v := by
          rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply A F K,
            IsScalarTower.algebraMap_apply A R K]
        rw [this]
        exact Submodule.smul_mem _ _ hv
    have hx_eq : x = algebraMap R K r * (algebraMap R K d.1)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hd0]
      exact hrd
    rw [hx_eq]
    exact hmul_mem r _ hinv_mem
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  haveI : Algebra.IsSeparable F K := inferInstance
  let S := integralClosure A K
  haveI : IsDedekindDomain S := integralClosure.isDedekindDomain A F K
  haveI : Module.Finite (Polynomial ℂ) S := by
    let b := Module.Free.chooseBasis F K
    have hint_b : ∀ i, ∃ a : Polynomial ℂ, a ≠ 0 ∧ IsIntegral (Polynomial ℂ) (algebraMap (Polynomial ℂ) K a * b i) := by
      intro i
      have hbi_intF : IsIntegral F (b i) := Algebra.IsIntegral.isIntegral (R := F) (b i)
      obtain ⟨⟨a, ha0⟩, ha_int⟩ :=
        IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors (Polynomial ℂ)) (b i) hbi_intF
      refine ⟨a, mem_nonZeroDivisors_iff_ne_zero.mp ha0, ?_⟩
      simpa [Algebra.smul_def] using ha_int
    choose af haf0 haf_int using hint_b
    let a0 : Polynomial ℂ := ∏ i, af i
    have ha0 : a0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => haf0 i
    have ha0F : algebraMap (Polynomial ℂ) F a0 ≠ 0 := fun h =>
      ha0 (IsFractionRing.injective (Polynomial ℂ) F (by simpa using h))
    let b' : Module.Basis (Module.Free.ChooseBasisIndex F K) F K :=
      b.unitsSMul (fun _ => Units.mk0 (algebraMap (Polynomial ℂ) F a0) ha0F)
    have hb'_int : ∀ i, IsIntegral (Polynomial ℂ) (b' i) := by
      intro i
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem af (Finset.mem_univ i)
      have hbi : b' i = algebraMap (Polynomial ℂ) K q * (algebraMap (Polynomial ℂ) K (af i) * b i) := by
        have ha0_eq : a0 = af i * q := hq
        calc b' i = algebraMap (Polynomial ℂ) F a0 • b i := by
                simp [b', Module.Basis.unitsSMul_apply]
          _ = algebraMap (Polynomial ℂ) K a0 * b i := by
                rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply (Polynomial ℂ) F K]
          _ = algebraMap (Polynomial ℂ) K q * (algebraMap (Polynomial ℂ) K (af i) * b i) := by
                rw [ha0_eq, map_mul]; ring
      rw [hbi]
      exact isIntegral_algebraMap.mul (haf_int i)
    let Mspan : Submodule (Polynomial ℂ) K := Submodule.span (Polynomial ℂ) (Set.range
      ((Algebra.traceForm F K).dualBasis (traceForm_nondegenerate F K) b'))
    have hle : Subalgebra.toSubmodule S ≤ Mspan :=
      integralClosure_le_span_dualBasis (A := Polynomial ℂ) (K := F) (L := K) b' hb'_int
    haveI : Module.Finite (Polynomial ℂ) Mspan :=
      Module.Finite.span_of_finite (Polynomial ℂ) (Set.finite_range _)
    haveI : IsNoetherian (Polynomial ℂ) Mspan :=
      isNoetherian_of_isNoetherianRing_of_finite (Polynomial ℂ) Mspan
    have hcomap_fg : (Submodule.comap Mspan.subtype (Subalgebra.toSubmodule S)).FG :=
      IsNoetherian.noetherian _
    have hmap_eq : Submodule.map Mspan.subtype (Submodule.comap Mspan.subtype (Subalgebra.toSubmodule S)) =
        Subalgebra.toSubmodule S := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle]
    have hfg : (Subalgebra.toSubmodule S).FG := hmap_eq ▸ hcomap_fg.map Mspan.subtype
    exact Module.Finite.iff_fg.mpr hfg
  haveI : Algebra.FiniteType (Polynomial ℂ) S := by
    obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := Polynomial ℂ) (M := S)
    refine ⟨⟨t, top_unique fun x _ => ?_⟩⟩
    have hx : x ∈ Submodule.span (Polynomial ℂ) (t : Set S) := ht ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ (Subalgebra.zero_mem _)
      (fun _ _ _ _ ha hb => Subalgebra.add_mem _ ha hb)
      (fun a y _ hy => by rw [Algebra.smul_def]; exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) hy) hx
    intro y hy
    exact Algebra.subset_adjoin hy
  haveI : Algebra.FiniteType ℂ S :=
    Algebra.FiniteType.trans (R := ℂ) (S := Polynomial ℂ) (A := S) inferInstance inferInstance
  let φ : R →ₐ[ℂ] S :=
    { toFun := fun r =>
        ⟨algebraMap R K r, (show IsIntegral A r from hg1_int r).map (IsScalarTower.toAlgHom A R K)⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp
      commutes' := fun c => by ext; simp [IsScalarTower.algebraMap_apply ℂ R K] }
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    exact IsFractionRing.injective R K (congr_arg Subtype.val hab)
  letI : Algebra R S := φ.toAlgebra
  haveI : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  have hcond_ex : ∃ c₀ : R, c₀ ≠ 0 ∧ ∀ y : S, ∃ r : R, algebraMap R S r = algebraMap R S c₀ * y := by
    obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := A) (M := S)
    have hden : ∀ x : S, ∃ d : R, d ≠ 0 ∧ ∃ r : R, algebraMap R S r = algebraMap R S d * x := by
      intro x
      obtain ⟨⟨r, d⟩, hrd⟩ := IsLocalization.surj (nonZeroDivisors R) x.1
      refine ⟨d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, r, ?_⟩
      ext
      change algebraMap R K r = algebraMap R K d.1 * x.1
      rw [mul_comm]
      exact hrd.symm
    choose df hdf0 rf hrf using hden
    let c₀ : R := ∏ x ∈ t, df x
    have hc₀0 : c₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => hdf0 x
    refine ⟨c₀, hc₀0, fun y => ?_⟩
    have hy : y ∈ Submodule.span A (t : Set S) := ht ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ⟨0, by simp⟩
      (by rintro a b _ _ ⟨ra, hra⟩ ⟨rb, hrb⟩; exact ⟨ra + rb, by rw [map_add, hra, hrb, mul_add]⟩) ?_ hy
    · intro x hx
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem df hx
      refine ⟨q * rf x, ?_⟩
      have hc₀_eq : c₀ = df x * q := hq
      rw [hc₀_eq, map_mul, map_mul, mul_comm (algebraMap R S (df x)), mul_assoc, ← hrf x]
    · rintro a x _ ⟨rx, hrx⟩
      refine ⟨g1 a * rx, ?_⟩
      ext
      change algebraMap R K (g1 a * rx) = algebraMap R K c₀ * (a • x).1
      have h1 : (algebraMap R S rx).1 = (algebraMap R S c₀ * x).1 := congr_arg Subtype.val hrx
      change algebraMap R K rx = algebraMap R K c₀ * x.1 at h1
      have hax : (a • x).1 = algebraMap R K (g1 a) * x.1 := by
        rw [Subalgebra.coe_smul, Algebra.smul_def]
        rfl
      rw [map_mul, h1, hax]
      ring
  have hφ_surj : Function.Surjective (algebraMap R S) := by
    by_contra hnot
    exact ZariskiLipmanH1.lipman_conductor_contradiction hφ_inj hcond_ex D hD_gen hnot
  let eRS : R ≃ₐ[ℂ] S := AlgEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  haveI : Algebra.Smooth ℂ S := ZariskiLipmanH1.smooth_of_isDedekindDomain
  exact Algebra.Smooth.of_equiv eRS.symm

