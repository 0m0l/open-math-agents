import OMAReductions.R_wp_nakai_conjecture_R1

/-!
# Proof of `wp-nakai-conjecture.R1.H1` (Mount-Villamayor 1973 Theorem for Complex Algebraic Curves)

We prove Nakai's conjecture for reduced finitely generated `ℂ`-algebras `A` of Krull dimension
`ringKrullDim A ≤ 1`: if every Grothendieck differential operator on `A` belongs to the subalgebra
`generatedByDerivations A`, then `Algebra.Smooth ℂ A`.

The proof is completely self-contained and handles both irreducible non-normal curves and reducible
curves with singular intersections uniformly:
1. **Minimal-prime decomposition and Dedekind normalization**: since `A` is reduced and Noetherian,
   its minimal primes `ι = minimalPrimes A` are finite with trivial intersection, giving an
   injective map `A ↪ ∏ q : ι, A ⧸ q`. Each quotient `B_q = A ⧸ q` is a finite-type `ℂ`-domain of
   Krull dimension `≤ 1`. If `B_q` is a field, Zariski's lemma gives `B_q ≃ ℂ`; otherwise Noether
   normalization and Going-Up force transcendence degree `1`, so its integral closure `S_q` in
   `FractionRing B_q` is a finite-type `ℂ`-Dedekind domain, hence smooth over `ℂ`, and module-finite
   over `B_q`. The finite product `S = ∏ q : ι, S_q` is formally smooth over `ℂ`
   (`Algebra.FormallySmooth.pi_iff`), and `ψ : A →ₐ[ℂ] S` is injective.
2. **Conductor ideal**: `C = {a ∈ A | ψ a * S ⊆ range ψ}` contains for every minimal prime `q` an
   element `c_q ∈ C \ q` vanishing modulo all other minimal primes `q' ≠ q`. If `C = ⊤`, then `ψ`
   is an isomorphism `A ≃ₐ[ℂ] S`, yielding `Algebra.Smooth ℂ A`.
3. **Seidenberg invariance and valuation preservation**: if `C ≠ ⊤`, choose a maximal ideal `m ≥ C`,
   a minimal prime `q₀ < m` (so `S_{q₀}` is a Dedekind domain), and a maximal ideal `P` of `S_{q₀}`
   lying over `m / q₀` with uniformizer `t ∈ P` and uniformizer derivation `dt` on
   `V = Localization.AtPrime P`. Every `ℂ`-derivation `d` of `A` preserves each minimal prime `q`,
   extends to `S` via Seidenberg's DVR lemma, hence preserves `C`. Minimal `P`-adic valuation in
   `C` forces `ϖ ∣ d_V ϖ`, so every operator in `generatedByDerivations A` preserves the ideal
   `M_N = {a ∈ A | ϖ^N ∣ (ψ a) q₀}` for every `N : ℕ`.
4. **Order-`(e₀ + 1)` differential operator contradiction**: clearing denominators of `dt` on a
   finite `ℂ`-generating set of `S_{q₀}` yields a global derivation `D₁` on `S_{q₀}` with
   `D₁(t) ∈ Vˣ`. For `c₀ ∈ C \ q₀` of `P`-adic valuation `e₀ ≥ 1`, the operator
   `D(a) = c₀ * D₁^(e₀ + 1)(a)` maps `A → A`, satisfies `HasOrderAtMost (e₀ + 1) D` by induction
   and the general Leibniz rule, and sends `a = c₀ * t ∈ M_{e₀ + 1}` to an element of `P`-adic
   valuation `e₀ < e₀ + 1`, contradicting `D ∈ generatedByDerivations A`.
-/

open OMA.S_wp_nakai_conjecture

namespace NakaiH1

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



/- ### Part 5: Normalization of a 1-dimensional finite-type complex domain -/

private lemma s_le_one_of_noether_krullDim_le_one {B : Type} [CommRing B] [IsDomain B]
    [Algebra ℂ B] {s : ℕ} (g : MvPolynomial (Fin s) ℂ →ₐ[ℂ] B)
    (hg_inj : Function.Injective g) (hg_int : g.IsIntegral)
    (hdim : ringKrullDim B ≤ 1) : s ≤ 1 := by
  by_contra hs
  have hs2 : 2 ≤ s := by omega
  let i0 : Fin s := ⟨0, by omega⟩
  let i1 : Fin s := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congr_arg Fin.val h
    simp [i0, i1] at this
  letI : Algebra (MvPolynomial (Fin s) ℂ) B := g.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) B := ⟨hg_int⟩
  let ev1 : MvPolynomial (Fin s) ℂ →ₐ[ℂ] MvPolynomial (Fin s) ℂ :=
    MvPolynomial.aeval (fun i => if i = i0 then 0 else MvPolynomial.X i)
  let ev2 : MvPolynomial (Fin s) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (fun _ => (0 : ℂ))
  let p0 : Ideal (MvPolynomial (Fin s) ℂ) := ⊥
  let p1 : Ideal (MvPolynomial (Fin s) ℂ) := RingHom.ker ev1.toRingHom
  let p2 : Ideal (MvPolynomial (Fin s) ℂ) := RingHom.ker ev2.toRingHom
  haveI : p0.IsPrime := Ideal.bot_prime
  haveI : p1.IsPrime := RingHom.ker_isPrime ev1.toRingHom
  haveI : p2.IsPrime := RingHom.ker_isPrime ev2.toRingHom
  have hp01_le : p0 ≤ p1 := bot_le
  have hp12_le : p1 ≤ p2 := by
    intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    change ev1 f = 0 at hf
    change ev2 f = 0
    have hcomp : ev2.comp ev1 = ev2 := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, ev1, ev2, MvPolynomial.aeval_X]
      split_ifs <;> simp
    calc ev2 f = (ev2.comp ev1) f := by rw [hcomp]
      _ = ev2 (ev1 f) := rfl
      _ = ev2 0 := by rw [hf]
      _ = 0 := map_zero ev2
  have hp01_ne : p0 ≠ p1 := by
    intro h
    have hX0 : MvPolynomial.X i0 ∈ p1 := by
      rw [RingHom.mem_ker]
      change ev1 (MvPolynomial.X i0) = 0
      simp [ev1]
    rw [← h, Ideal.mem_bot] at hX0
    exact MvPolynomial.X_ne_zero i0 hX0
  have hp12_ne : p1 ≠ p2 := by
    intro h
    have hX1_p2 : MvPolynomial.X i1 ∈ p2 := by
      rw [RingHom.mem_ker]
      change ev2 (MvPolynomial.X i1) = 0
      simp [ev2]
    have hX1_p1 : MvPolynomial.X i1 ∈ p1 := h ▸ hX1_p2
    rw [RingHom.mem_ker] at hX1_p1
    change ev1 (MvPolynomial.X i1) = 0 at hX1_p1
    have hne : i1 ≠ i0 := hi01.symm
    simp [ev1, hne] at hX1_p1
  have hcomap0 : Ideal.comap (algebraMap (MvPolynomial (Fin s) ℂ) B) (⊥ : Ideal B) ≤ p1 := by
    intro f hf
    rw [Ideal.mem_comap, Ideal.mem_bot] at hf
    have h0 : g f = 0 := hf
    have hf0 : f = 0 := hg_inj (by simpa using h0)
    rw [hf0]
    exact p1.zero_mem
  obtain ⟨Q1, _, hQ1_prime, hQ1_comap⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := MvPolynomial (Fin s) ℂ) (S := B) p1 ⊥ hcomap0
  have hQ1_le_p2 : Ideal.comap (algebraMap (MvPolynomial (Fin s) ℂ) B) Q1 ≤ p2 := by
    rw [hQ1_comap]
    exact hp12_le
  obtain ⟨Q2, hQ12_le, hQ2_prime, hQ2_comap⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := MvPolynomial (Fin s) ℂ) (S := B) p2 Q1 hQ1_le_p2
  have hQ01_lt : (⟨⊥, Ideal.bot_prime⟩ : PrimeSpectrum B) < ⟨Q1, hQ1_prime⟩ := by
    rw [lt_iff_le_and_ne]
    refine ⟨bot_le, ?_⟩
    intro heq
    have hQ1_bot : Q1 = ⊥ := (congr_arg PrimeSpectrum.asIdeal heq).symm
    apply hp01_ne
    rw [← hQ1_comap, hQ1_bot]
    ext f
    simp only [p0, Ideal.mem_bot, Ideal.mem_comap]
    exact ⟨fun h => by rw [h, map_zero], fun h => hg_inj (by simpa using (show g f = 0 from h))⟩
  have hQ12_lt : (⟨Q1, hQ1_prime⟩ : PrimeSpectrum B) < ⟨Q2, hQ2_prime⟩ := by
    rw [lt_iff_le_and_ne]
    refine ⟨hQ12_le, ?_⟩
    intro heq
    have hQ12 : Q1 = Q2 := congr_arg PrimeSpectrum.asIdeal heq
    apply hp12_ne
    rw [← hQ1_comap, ← hQ2_comap, hQ12]
  let chain : LTSeries (PrimeSpectrum B) :=
    { length := 2
      toFun := ![⟨⊥, Ideal.bot_prime⟩, ⟨Q1, hQ1_prime⟩, ⟨Q2, hQ2_prime⟩]
      step := fun i => by
        fin_cases i
        · exact hQ01_lt
        · exact hQ12_lt }
  have h2le : (2 : WithBot ℕ∞) ≤ ringKrullDim B := by
    change ((chain.length : ℕ) : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum B)
    exact le_iSup (fun p : LTSeries (PrimeSpectrum B) => (p.length : WithBot ℕ∞)) chain
  have h2le1 : (2 : WithBot ℕ∞) ≤ (1 : WithBot ℕ∞) := le_trans h2le hdim
  exact absurd h2le1 (by decide)

private lemma isFractionRing_of_conductor {B S : Type} [CommRing B] [IsDomain B]
    [CommRing S] [IsDomain S] [Algebra B S]
    (hBS_inj : Function.Injective (algebraMap B S))
    (hcond : ∃ b : B, b ≠ 0 ∧ ∀ y : S, ∃ r : B, algebraMap B S r = algebraMap B S b * y) :
    IsFractionRing B (FractionRing S) := by
  let K := FractionRing S
  have hBK_inj : Function.Injective (algebraMap B K) := by
    rw [IsScalarTower.algebraMap_eq B S K]
    exact (IsFractionRing.injective S K).comp hBS_inj
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b, hb⟩
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hbK0 : algebraMap B K b ≠ 0 := fun h => hb0 (hBK_inj (by simpa using h))
    exact isUnit_iff_ne_zero.mpr hbK0
  · intro x
    obtain ⟨c, hc0, hc_cond⟩ := hcond
    obtain ⟨⟨s, d⟩, hsd⟩ := IsLocalization.surj (nonZeroDivisors S) x
    obtain ⟨r1, hr1⟩ := hc_cond s
    obtain ⟨r2, hr2⟩ := hc_cond d.1
    have hd0 : d.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.2
    have hcS0 : algebraMap B S c ≠ 0 := fun h => hc0 (hBS_inj (by simpa using h))
    have hr20 : r2 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hr2
      exact mul_ne_zero hcS0 hd0 hr2.symm
    refine ⟨⟨r1, ⟨r2, mem_nonZeroDivisors_of_ne_zero hr20⟩⟩, ?_⟩
    change x * algebraMap B K r2 = algebraMap B K r1
    rw [IsScalarTower.algebraMap_apply B S K r2, IsScalarTower.algebraMap_apply B S K r1,
      hr2, hr1, map_mul, map_mul]
    calc x * (algebraMap S K (algebraMap B S c) * algebraMap S K d.1)
        = algebraMap S K (algebraMap B S c) * (x * algebraMap S K d.1) := by ring
      _ = algebraMap S K (algebraMap B S c) * algebraMap S K s := by rw [hsd]
  · intro a b hab
    exact ⟨1, by simp [hBK_inj hab]⟩

private structure NormData (B : Type) [CommRing B] [IsDomain B] [Algebra ℂ B] where
  S : Type
  instCR : CommRing S
  instDom : IsDomain S
  instAlgC : Algebra ℂ S
  instFT : Algebra.FiniteType ℂ S
  instSmooth : Algebra.FormallySmooth ℂ S
  toS : B →ₐ[ℂ] S
  toS_inj : Function.Injective toS
  toS_int : toS.IsIntegral
  exists_cond : ∃ b : B, b ≠ 0 ∧ ∀ x : S, ∃ r : B, toS r = toS b * x
  extend_deriv : ∀ d : Derivation ℂ B B, ∃ dS : Derivation ℂ S S, ∀ r : B, dS (toS r) = toS (d r)
  isField_or_dedekind : IsField B ∨ IsDedekindDomain S

private lemma extend_deriv_of_dedekind {B S : Type} [CommRing B] [IsDomain B] [Algebra ℂ B]
    [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra B S] [IsScalarTower ℂ B S]
    [IsDedekindDomain S] [Algebra.FiniteType ℂ S]
    (hfield : ¬ IsField B)
    (hBS_inj : Function.Injective (algebraMap B S))
    (hcond_ex : ∃ c₀ : B, c₀ ≠ 0 ∧ ∀ y : S, ∃ r : B, algebraMap B S r = algebraMap B S c₀ * y)
    (d : Derivation ℂ B B) :
    ∃ dS : Derivation ℂ S S, ∀ r : B, dS (algebraMap B S r) = algebraMap B S (d r) := by
  let KS := FractionRing S
  haveI : IsFractionRing B KS := isFractionRing_of_conductor hBS_inj hcond_ex
  haveI : Algebra.FormallyEtale B KS := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors B)
  let d_toKS : Derivation ℂ B KS := pushDeriv (R := ℂ) (A := B) (B := KS) d
  obtain ⟨D_K, hDK⟩ := exists_liftDeriv_of_formallySmooth (R := ℂ) (A := B) (B := KS) d_toKS
  have hDK_B : ∀ r : B, D_K (algebraMap S KS (algebraMap B S r)) =
      algebraMap S KS (algebraMap B S (d r)) := by
    intro r
    have h := hDK r
    change D_K (algebraMap B KS r) = algebraMap B KS (d r) at h
    rw [← IsScalarTower.algebraMap_apply B S KS r, ← IsScalarTower.algebraMap_apply B S KS (d r)]
    exact h
  have hDK_S : ∀ x : S, D_K (algebraMap S KS x) ∈ Set.range (algebraMap S KS) := by
    intro x
    apply mem_of_mem_all_localizations
    intro P hPmax
    have hP0 : P ≠ ⊥ := by
      intro hbot
      haveI : (⊥ : Ideal S).IsMaximal := hbot ▸ hPmax
      let L := S ⧸ (⊥ : Ideal S)
      letI : Field L := Ideal.Quotient.field ⊥
      haveI : Algebra.IsAlgebraic ℂ L := isAlgebraic_of_field_finiteType
      have hsurjL : Function.Surjective (algebraMap ℂ L) :=
        surjective_of_isIntegral_complex ⟨fun y => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral⟩
      have hsurjB : Function.Surjective (algebraMap ℂ B) := by
        intro r
        obtain ⟨z, hz⟩ := hsurjL (Ideal.Quotient.mk ⊥ (algebraMap B S r))
        refine ⟨z, hBS_inj ?_⟩
        have hmk : Ideal.Quotient.mk (⊥ : Ideal S) (algebraMap B S (algebraMap ℂ B z)) =
            Ideal.Quotient.mk (⊥ : Ideal S) (algebraMap B S r) := by
          rw [← IsScalarTower.algebraMap_apply ℂ B S]
          exact hz
        have hsub : algebraMap B S (algebraMap ℂ B z) - algebraMap B S r ∈ (⊥ : Ideal S) :=
          Ideal.Quotient.eq.mp hmk
        rw [Ideal.mem_bot, sub_eq_zero] at hsub
        exact hsub
      have hinjB : Function.Injective (algebraMap ℂ B) := RingHom.injective (algebraMap ℂ B)
      let eCB : ℂ ≃ₐ[ℂ] B := AlgEquiv.ofBijective (Algebra.ofId ℂ B) ⟨hinjB, hsurjB⟩
      exact hfield (eCB.symm.toRingEquiv.toMulEquiv.isField (Field.toIsField ℂ))
    exact seidenberg_dvr hBS_inj hcond_ex d D_K hDK_B P hP0 x
  choose dSfun hdSfun using hDK_S
  have hSKS_inj : Function.Injective (algebraMap S KS) := IsFractionRing.injective S KS
  let dS : Derivation ℂ S S :=
    { toFun := dSfun
      map_add' := fun a b => hSKS_inj (by
        rw [map_add, hdSfun, hdSfun, hdSfun, map_add, map_add])
      map_smul' := fun z a => hSKS_inj (by
        have hz : algebraMap S KS (z • a) = z • algebraMap S KS a := by
          simp [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ S KS]
        rw [hdSfun, hz, D_K.map_smul, ← hdSfun]
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ S KS])
      map_one_eq_zero' := by
        change dSfun 1 = 0
        exact hSKS_inj (by rw [hdSfun, map_one, Derivation.map_one_eq_zero, map_zero])
      leibniz' := fun a b => by
        change dSfun (a * b) = a • dSfun b + b • dSfun a
        exact hSKS_inj (by
          rw [hdSfun, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
            map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hdSfun, hdSfun]) }
  refine ⟨dS, fun r => hSKS_inj ?_⟩
  change algebraMap S KS (dSfun (algebraMap B S r)) = algebraMap S KS (algebraMap B S (d r))
  rw [hdSfun]
  exact hDK_B r

private lemma finiteDimensional_fractionRing_of_finite {B : Type} [CommRing B] [IsDomain B]
    [Algebra ℂ B] [Algebra (Polynomial ℂ) B] [IsScalarTower ℂ (Polynomial ℂ) B]
    [Algebra.IsIntegral (Polynomial ℂ) B] [Module.Finite (Polynomial ℂ) B]
    [Algebra (FractionRing (Polynomial ℂ)) (FractionRing B)]
    [IsScalarTower (Polynomial ℂ) (FractionRing (Polynomial ℂ)) (FractionRing B)] :
    FiniteDimensional (FractionRing (Polynomial ℂ)) (FractionRing B) := by
  classical
  let P0 := Polynomial ℂ
  let F := FractionRing P0
  let K := FractionRing B
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := P0) (M := B)
  change Module.Finite F K
  rw [Module.finite_def]
  refine ⟨t.image (algebraMap B K), ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨⟨r, d⟩, hrd⟩ := IsLocalization.surj (nonZeroDivisors B) x
  have hd_int : IsIntegral P0 (algebraMap B K d.1) :=
    (Algebra.IsIntegral.isIntegral (R := P0) d.1).map (IsScalarTower.toAlgHom P0 B K)
  have hd0 : algebraMap B K d.1 ≠ 0 := by
    intro h0
    exact mem_nonZeroDivisors_iff_ne_zero.mp d.2 (IsFractionRing.injective B K (by simpa using h0))
  have hspan_B : ∀ y : B, algebraMap B K y ∈ Submodule.span F (↑(t.image (algebraMap B K)) : Set K) := by
    intro y
    have hy : y ∈ Submodule.span P0 (t : Set B) := ht ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb) ?_ hy
    · intro u hu
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu))
    · intro a u _ hu
      have : algebraMap B K (a • u) = algebraMap P0 F a • algebraMap B K u := by
        rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply P0 F K,
          IsScalarTower.algebraMap_apply P0 B K]
      rw [this]
      exact Submodule.smul_mem _ _ hu
  have hinv_mem : (algebraMap B K d.1)⁻¹ ∈ Submodule.span F (↑(t.image (algebraMap B K)) : Set K) := by
    let p := minpoly F (algebraMap B K d.1)
    have hp0 : p.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero (hd_int.tower_top (R := P0) (A := F)) hd0
    have hpeval : Polynomial.aeval (algebraMap B K d.1) p = 0 := minpoly.aeval F (algebraMap B K d.1)
    have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • (algebraMap B K d.1) ^ i = 0 := by
      simpa [Polynomial.aeval_eq_sum_range] using hpeval
    have hsplit : p.coeff 0 • (1 : K) +
        ∑ i ∈ Finset.range p.natDegree, p.coeff (i + 1) • (algebraMap B K d.1) ^ (i + 1) = 0 := by
      rw [Finset.sum_range_succ'] at hsum
      simpa [add_comm] using hsum
    have hinv_eq : (algebraMap B K d.1)⁻¹ =
        -(p.coeff 0)⁻¹ • ∑ i ∈ Finset.range p.natDegree, p.coeff (i + 1) • (algebraMap B K d.1) ^ i := by
      apply mul_left_cancel₀ hd0
      rw [mul_inv_cancel₀ hd0, Algebra.mul_smul_comm, Finset.mul_sum]
      have h2 : ∑ x ∈ Finset.range p.natDegree,
          algebraMap B K d.1 * (p.coeff (x + 1) • algebraMap B K d.1 ^ x) =
          ∑ i ∈ Finset.range p.natDegree, p.coeff (i + 1) • algebraMap B K d.1 ^ (i + 1) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Algebra.mul_smul_comm, pow_succ']
      rw [h2]
      have hneg : ∑ i ∈ Finset.range p.natDegree, p.coeff (i + 1) • algebraMap B K d.1 ^ (i + 1) =
          -(p.coeff 0 • (1 : K)) := eq_neg_of_add_eq_zero_right hsplit
      rw [hneg, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hp0, one_smul]
    rw [hinv_eq]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
    rw [← map_pow]
    exact hspan_B (d.1 ^ i)
  have hmul_mem : ∀ y : B, ∀ z ∈ Submodule.span F (↑(t.image (algebraMap B K)) : Set K),
      algebraMap B K y * z ∈ Submodule.span F (↑(t.image (algebraMap B K)) : Set K) := by
    intro y z hz
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb)
      (fun c w _ hw => by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c hw) hz
    rintro _ hw
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨u, _, rfl⟩
    rw [← map_mul]
    exact hspan_B (y * u)
  have hx_eq : x = algebraMap B K r * (algebraMap B K d.1)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hd0]
    exact hrd
  rw [hx_eq]
  exact hmul_mem r _ hinv_mem

private lemma finite_integralClosure_poly {K : Type} [Field K]
    [Algebra (Polynomial ℂ) K] [Algebra (FractionRing (Polynomial ℂ)) K]
    [IsScalarTower (Polynomial ℂ) (FractionRing (Polynomial ℂ)) K]
    [FiniteDimensional (FractionRing (Polynomial ℂ)) K]
    [Algebra.IsSeparable (FractionRing (Polynomial ℂ)) K] :
    Module.Finite (Polynomial ℂ) (integralClosure (Polynomial ℂ) K) := by
  let F := FractionRing (Polynomial ℂ)
  let S := integralClosure (Polynomial ℂ) K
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

private lemma exists_normData (B : Type) [CommRing B] [IsDomain B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] (hdim : ringKrullDim B ≤ 1) : Nonempty (NormData B) := by
  by_cases hfield : IsField B
  · letI : Field B := hfield.toField
    have hsurj : Function.Surjective (algebraMap ℂ B) := by
      haveI : Algebra.IsAlgebraic ℂ B := isAlgebraic_of_field_finiteType
      exact surjective_of_isIntegral_complex ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩
    have hinj : Function.Injective (algebraMap ℂ B) := (algebraMap ℂ B).injective
    let eCB : ℂ ≃ₐ[ℂ] B := AlgEquiv.ofBijective (Algebra.ofId ℂ B) ⟨hinj, hsurj⟩
    haveI : Algebra.FormallySmooth ℂ B := Algebra.FormallySmooth.of_equiv eCB
    exact ⟨{
      S := B
      instCR := inferInstance
      instDom := inferInstance
      instAlgC := inferInstance
      instFT := inferInstance
      instSmooth := inferInstance
      toS := AlgHom.id ℂ B
      toS_inj := Function.injective_id
      toS_int := fun x => isIntegral_algebraMap (x := x)
      exists_cond := ⟨1, one_ne_zero, fun x => ⟨x, by simp⟩⟩
      extend_deriv := fun d => ⟨d, fun _ => rfl⟩
      isField_or_dedekind := Or.inl hfield }⟩
  · obtain ⟨s, g, hg_inj, hg_int⟩ := exists_integral_inj_algHom_of_fg ℂ B
    have hs_le : s ≤ 1 := s_le_one_of_noether_krullDim_le_one g hg_inj hg_int hdim
    have hs_ne0 : s ≠ 0 := by
      intro hs0
      subst hs0
      haveI : IsEmpty (Fin 0) := inferInstance
      let e0 : MvPolynomial (Fin 0) ℂ ≃ₐ[ℂ] ℂ := MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)
      have hB_intC : ∀ x : B, IsIntegral ℂ x := by
        intro x
        obtain ⟨p, hp_mon, hp_eval⟩ := hg_int x
        refine ⟨p.map e0.toRingHom, hp_mon.map e0.toRingHom, ?_⟩
        rw [Polynomial.eval₂_map]
        have hcomp : (algebraMap ℂ B).comp e0.toRingHom = g.toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c
            change algebraMap ℂ B (e0 (MvPolynomial.C c)) = g (MvPolynomial.C c)
            rw [← MvPolynomial.algebraMap_eq, e0.commutes, g.commutes]
            rfl
          · intro i; exact Fin.elim0 i
        rw [hcomp]
        exact hp_eval
      have hsurj : Function.Surjective (algebraMap ℂ B) := surjective_of_isIntegral_complex ⟨hB_intC⟩
      have hinj : Function.Injective (algebraMap ℂ B) := RingHom.injective (algebraMap ℂ B)
      let eCB : ℂ ≃ₐ[ℂ] B := AlgEquiv.ofBijective (Algebra.ofId ℂ B) ⟨hinj, hsurj⟩
      exact hfield (eCB.symm.toRingEquiv.toMulEquiv.isField (Field.toIsField ℂ))
    have hs1 : s = 1 := by omega
    subst hs1
    let eqv1 : PUnit.{1} ≃ Fin 1 :=
      { toFun := fun _ => 0
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun i => Subsingleton.elim _ _ }
    let e1 : Polynomial ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ :=
      (MvPolynomial.pUnitAlgEquiv ℂ).symm.trans (MvPolynomial.renameEquiv ℂ eqv1)
    let g1 : Polynomial ℂ →ₐ[ℂ] B := g.comp e1.toAlgHom
    have hg1_inj : Function.Injective g1 := hg_inj.comp e1.injective
    have hg1_int : g1.IsIntegral := fun r => by
      obtain ⟨p, hp_mon, hp_eval⟩ := hg_int r
      refine ⟨p.map e1.symm.toRingHom, hp_mon.map e1.symm.toRingHom, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : g1.toRingHom.comp e1.symm.toRingHom = g.toRingHom := by
        ext x <;> simp [g1]
      rw [hcomp]
      exact hp_eval
    let P0 := Polynomial ℂ
    letI : Algebra P0 B := g1.toAlgebra
    haveI : IsScalarTower ℂ P0 B := IsScalarTower.of_algebraMap_eq' g1.comp_algebraMap.symm
    haveI : Algebra.IsIntegral P0 B := ⟨hg1_int⟩
    haveI : Algebra.FiniteType P0 B := Algebra.FiniteType.of_restrictScalars_finiteType ℂ P0 B
    haveI : Module.Finite P0 B := Algebra.IsIntegral.finite
    let F := FractionRing P0
    let K := FractionRing B
    let gF : F →ₐ[ℂ] K :=
      IsLocalization.liftAlgHom (M := nonZeroDivisors P0)
        (f := (IsScalarTower.toAlgHom ℂ B K).comp g1) (by
          rintro ⟨a, ha⟩
          have ha0 : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
          have hga0 : g1 a ≠ 0 := fun h => ha0 (hg1_inj (by simpa using h))
          exact IsLocalization.map_units K ⟨g1 a, mem_nonZeroDivisors_of_ne_zero hga0⟩)
    letI : Algebra F K := gF.toAlgebra
    haveI : IsScalarTower P0 F K := IsScalarTower.of_algebraMap_eq fun a => by
      change (algebraMap B K) (g1 a) = gF (algebraMap P0 F a)
      simp [gF]
    haveI : IsScalarTower ℂ P0 K := IsScalarTower.to₁₂₄ ℂ P0 B K
    haveI : IsScalarTower ℂ F K := IsScalarTower.of_algebraMap_eq' gF.comp_algebraMap.symm
    haveI : FiniteDimensional F K := finiteDimensional_fractionRing_of_finite
    haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
    haveI : Algebra.IsSeparable F K := inferInstance
    let S := integralClosure P0 K
    haveI : IsDedekindDomain S := integralClosure.isDedekindDomain P0 F K
    haveI : Module.Finite (Polynomial ℂ) S := finite_integralClosure_poly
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
    haveI : Algebra.Smooth ℂ S := smooth_of_isDedekindDomain
    let φ : B →ₐ[ℂ] S :=
      { toFun := fun r =>
          ⟨algebraMap B K r, (show IsIntegral P0 r from hg1_int r).map (IsScalarTower.toAlgHom P0 B K)⟩
        map_one' := by ext; simp
        map_mul' := fun a b => by ext; simp
        map_zero' := by ext; simp
        map_add' := fun a b => by ext; simp
        commutes' := fun c => by ext; simp [IsScalarTower.algebraMap_apply ℂ B K] }
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      exact IsFractionRing.injective B K (congr_arg Subtype.val hab)
    letI : Algebra B S := φ.toAlgebra
    haveI : IsScalarTower ℂ B S := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
    have hφ_int : φ.IsIntegral := by
      intro x
      have hx_int : IsIntegral P0 x := by
        obtain ⟨p, hp_mon, hp_eval⟩ := x.2
        refine ⟨p, hp_mon, ?_⟩
        ext
        simpa [Polynomial.eval₂_eq_eval_map] using hp_eval
      obtain ⟨p, hp_mon, hp_eval⟩ := hx_int
      refine ⟨p.map g1.toRingHom, hp_mon.map g1.toRingHom, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : φ.toRingHom.comp g1.toRingHom = algebraMap P0 S := by
        apply RingHom.ext
        intro a
        ext
        change (algebraMap B K (algebraMap P0 B a) : K) = (algebraMap P0 S a).1
        rw [← IsScalarTower.algebraMap_apply P0 B K]
        rfl
      rw [hcomp]
      exact hp_eval
    have hcond_ex : ∃ c₀ : B, c₀ ≠ 0 ∧ ∀ y : S, ∃ r : B, φ r = φ c₀ * y := by
      obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := P0) (M := S)
      have hden : ∀ x : S, ∃ d : B, d ≠ 0 ∧ ∃ r : B, φ r = φ d * x := by
        intro x
        obtain ⟨⟨r, d⟩, hrd⟩ := IsLocalization.surj (nonZeroDivisors B) x.1
        refine ⟨d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, r, ?_⟩
        ext
        change algebraMap B K r = algebraMap B K d.1 * x.1
        rw [mul_comm]
        exact hrd.symm
      choose df hdf0 rf hrf using hden
      let c₀ : B := ∏ x ∈ t, df x
      have hc₀0 : c₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => hdf0 x
      refine ⟨c₀, hc₀0, fun y => ?_⟩
      have hy : y ∈ Submodule.span P0 (t : Set S) := ht ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ ⟨0, by simp⟩
        (by rintro a b _ _ ⟨ra, hra⟩ ⟨rb, hrb⟩; exact ⟨ra + rb, by rw [map_add, hra, hrb, mul_add]⟩) ?_ hy
      · intro x hx
        obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem df hx
        refine ⟨q * rf x, ?_⟩
        have hc₀_eq : c₀ = df x * q := hq
        rw [hc₀_eq, map_mul, map_mul, mul_comm (φ (df x)), mul_assoc, ← hrf x]
      · rintro a x _ ⟨rx, hrx⟩
        refine ⟨g1 a * rx, ?_⟩
        ext
        change algebraMap B K (g1 a * rx) = algebraMap B K c₀ * (a • x).1
        have h1 : (φ rx).1 = (φ c₀ * x).1 := congr_arg Subtype.val hrx
        change algebraMap B K rx = algebraMap B K c₀ * x.1 at h1
        have hax : (a • x).1 = algebraMap B K (g1 a) * x.1 := by
          rw [Subalgebra.coe_smul, Algebra.smul_def]
          rfl
        rw [map_mul, h1, hax]
        ring
    have hextend : ∀ d : Derivation ℂ B B, ∃ dS : Derivation ℂ S S, ∀ r : B, dS (φ r) = φ (d r) :=
      fun d => extend_deriv_of_dedekind (B := B) (S := S) hfield hφ_inj hcond_ex d
    exact ⟨{
      S := S
      instCR := inferInstance
      instDom := inferInstance
      instAlgC := inferInstance
      instFT := inferInstance
      instSmooth := inferInstance
      toS := φ
      toS_inj := hφ_inj
      toS_int := hφ_int
      exists_cond := hcond_ex
      extend_deriv := hextend
      isField_or_dedekind := Or.inr inferInstance }⟩

/- ### Part 6: Differential operator order arithmetic and general Leibniz rule -/

private lemma hasOrderAtMost_zero_op {A : Type} [CommRing A] [Algebra ℂ A] :
    ∀ n : ℕ, HasOrderAtMost n (0 : Module.End ℂ A)
  | 0 => ⟨0, by simp⟩
  | n + 1 => fun a => by simpa using hasOrderAtMost_zero_op n

private lemma hasOrderAtMost_succ {A : Type} [CommRing A] [Algebra ℂ A] :
    ∀ {n : ℕ} {D : Module.End ℂ A}, HasOrderAtMost n D → HasOrderAtMost (n + 1) D := by
  intro n
  induction n with
  | zero =>
    rintro D ⟨b, rfl⟩ a
    have hcomm : Algebra.lmul ℂ A b * Algebra.lmul ℂ A a -
        Algebra.lmul ℂ A a * Algebra.lmul ℂ A b = 0 := by
      ext x
      simp [mul_left_comm]
    rw [hcomm]
    exact hasOrderAtMost_zero_op 0
  | succ n ih =>
    intro D hD a
    exact ih (hD a)

private lemma hasOrderAtMost_mono {A : Type} [CommRing A] [Algebra ℂ A]
    {m n : ℕ} (hmn : m ≤ n) {D : Module.End ℂ A} (hD : HasOrderAtMost m D) :
    HasOrderAtMost n D := by
  induction hmn with
  | refl => exact hD
  | step _ ih => exact hasOrderAtMost_succ ih

private lemma hasOrderAtMost_add {A : Type} [CommRing A] [Algebra ℂ A] :
    ∀ {n : ℕ} {D₁ D₂ : Module.End ℂ A},
      HasOrderAtMost n D₁ → HasOrderAtMost n D₂ → HasOrderAtMost n (D₁ + D₂) := by
  intro n
  induction n with
  | zero =>
    rintro D₁ D₂ ⟨a₁, rfl⟩ ⟨a₂, rfl⟩
    refine ⟨a₁ + a₂, ?_⟩
    ext x
    simp [add_mul]
  | succ n ih =>
    intro D₁ D₂ h1 h2 a
    have heq : (D₁ + D₂) * Algebra.lmul ℂ A a - Algebra.lmul ℂ A a * (D₁ + D₂) =
        (D₁ * Algebra.lmul ℂ A a - Algebra.lmul ℂ A a * D₁) +
        (D₂ * Algebra.lmul ℂ A a - Algebra.lmul ℂ A a * D₂) := by
      ext x
      simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, map_add]
      ring
    rw [heq]
    exact ih (h1 a) (h2 a)

private lemma hasOrderAtMost_sum {A : Type} [CommRing A] [Algebra ℂ A]
    {ι : Type*} (s : Finset ι) (f : ι → Module.End ℂ A) (n : ℕ)
    (hf : ∀ i ∈ s, HasOrderAtMost n (f i)) :
    HasOrderAtMost n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasOrderAtMost_zero_op n
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasOrderAtMost_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma deriv_pow_leibniz {S : Type*} [CommRing S] [Algebra ℂ S]
    (δ : Derivation ℂ S S) (n : ℕ) (y z : S) :
    (δ.toLinearMap ^ n) (y * z) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) • ((δ.toLinearMap ^ j) y * (δ.toLinearMap ^ (n - j)) z) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hstep : (δ.toLinearMap ^ (n + 1)) (y * z) = δ ((δ.toLinearMap ^ n) (y * z)) := by
      rw [pow_succ']
      rfl
    rw [hstep, ih, map_sum]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        δ ((n.choose j : ℂ) • ((δ.toLinearMap ^ j) y * (δ.toLinearMap ^ (n - j)) z)) =
        (n.choose j : ℂ) • ((δ.toLinearMap ^ (j + 1)) y * (δ.toLinearMap ^ (n - j)) z) +
        (n.choose j : ℂ) • ((δ.toLinearMap ^ j) y * (δ.toLinearMap ^ (n - j + 1)) z) := by
      intro j _
      rw [δ.map_smul, δ.leibniz, smul_eq_mul, smul_eq_mul, smul_add]
      have h1 : δ ((δ.toLinearMap ^ j) y) = (δ.toLinearMap ^ (j + 1)) y := by
        rw [pow_succ']; rfl
      have h2 : δ ((δ.toLinearMap ^ (n - j)) z) = (δ.toLinearMap ^ (n - j + 1)) z := by
        rw [pow_succ']; rfl
      rw [h1, h2]
      rw [mul_comm ((δ.toLinearMap ^ (n - j)) z), add_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hS1 : ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) • ((δ.toLinearMap ^ (j + 1)) y * (δ.toLinearMap ^ (n - j)) z) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) • ((δ.toLinearMap ^ (k + 1)) y * (δ.toLinearMap ^ (n + 1 - (k + 1))) z) := by
      apply Finset.sum_congr rfl
      intro k _
      simp
    have hS2 : ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) • ((δ.toLinearMap ^ j) y * (δ.toLinearMap ^ (n - j + 1)) z) =
        (1 : ℂ) • ((δ.toLinearMap ^ 0) y * (δ.toLinearMap ^ (n + 1)) z) +
        ∑ k ∈ Finset.range n,
          (n.choose (k + 1) : ℂ) • ((δ.toLinearMap ^ (k + 1)) y * (δ.toLinearMap ^ (n - k)) z) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      have hsub : 1 + (n - (k + 1)) = n - k := by omega
      rw [hsub]
    have hS1_split : ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) • ((δ.toLinearMap ^ (k + 1)) y * (δ.toLinearMap ^ (n + 1 - (k + 1))) z) =
        (∑ k ∈ Finset.range n,
          (n.choose k : ℂ) • ((δ.toLinearMap ^ (k + 1)) y * (δ.toLinearMap ^ (n - k)) z)) +
        (1 : ℂ) • ((δ.toLinearMap ^ (n + 1)) y * (δ.toLinearMap ^ 0) z) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      simp
    rw [hS1, hS1_split, hS2]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self]
    have hmid : ∑ k ∈ Finset.range n,
        ((n + 1).choose (k + 1) : ℂ) • ((δ.toLinearMap ^ (k + 1)) y * (δ.toLinearMap ^ (n + 1 - (k + 1))) z) =
        (∑ k ∈ Finset.range n,
          (n.choose k : ℂ) • ((δ.toLinearMap ^ (k + 1)) y * (δ.toLinearMap ^ (n - k)) z)) +
        (∑ k ∈ Finset.range n,
          (n.choose (k + 1) : ℂ) • ((δ.toLinearMap ^ (k + 1)) y * (δ.toLinearMap ^ (n - k)) z)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Nat.reduceSubDiff, Nat.choose_succ_succ, Nat.cast_add, add_smul]
    rw [hmid]
    abel

private lemma deriv_pow_comm_mul {S : Type*} [CommRing S] [Algebra ℂ S]
    (δ : Derivation ℂ S S) (n : ℕ) (y z : S) :
    (δ.toLinearMap ^ (n + 1)) (y * z) - y * (δ.toLinearMap ^ (n + 1)) z =
      ∑ j ∈ Finset.range (n + 1),
        (((n + 1).choose (j + 1) : ℂ) • (δ.toLinearMap ^ (j + 1)) y) *
          (δ.toLinearMap ^ (n - j)) z := by
  rw [deriv_pow_leibniz δ (n + 1) y z, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, pow_zero, Module.End.one_apply,
    Nat.sub_zero, add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Nat.reduceSubDiff, smul_mul_assoc]

/- ### Part 7: Main Theorem (Mount-Villamayor 1973) -/

end NakaiH1

theorem OMA.solution : OMA.R_wp_nakai_conjecture_R1.H1 := by
  intro A _ _ _ _ hnt _ hnoeth hfp hdim _ hgen
  classical
  have hmin_fin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  let ι := (minimalPrimes A : Set (Ideal A))
  haveI : Finite ι := hmin_fin.to_subtype
  haveI : Fintype ι := Fintype.ofFinite ι
  haveI : ∀ q : ι, q.1.IsPrime := fun q => q.2.1.1
  have hnorm_ex : ∀ q : ι, Nonempty (NakaiH1.NormData (A ⧸ q.1)) := by
    intro q
    have hdim_q : ringKrullDim (A ⧸ q.1) ≤ 1 := le_trans (ringKrullDim_quotient_le q.1) hdim
    exact NakaiH1.exists_normData (A ⧸ q.1) hdim_q
  let N : ∀ q : ι, NakaiH1.NormData (A ⧸ q.1) := fun q => Classical.choice (hnorm_ex q)
  letI : ∀ q : ι, CommRing (N q).S := fun q => (N q).instCR
  letI : ∀ q : ι, IsDomain (N q).S := fun q => (N q).instDom
  letI : ∀ q : ι, Algebra ℂ (N q).S := fun q => (N q).instAlgC
  letI : ∀ q : ι, Algebra.FiniteType ℂ (N q).S := fun q => (N q).instFT
  letI : ∀ q : ι, Algebra.FormallySmooth ℂ (N q).S := fun q => (N q).instSmooth
  let S := ∀ q : ι, (N q).S
  haveI : Algebra.FormallySmooth ℂ S := (Algebra.FormallySmooth.pi_iff _).mpr fun q => (N q).instSmooth
  let ψ : A →ₐ[ℂ] S := AlgHom.pi fun q => (N q).toS.comp (Ideal.Quotient.mkₐ ℂ q.1)
  have hψ_apply : ∀ (a : A) (q : ι), ψ a q = (N q).toS (Ideal.Quotient.mk q.1 a) :=
    fun _ _ => rfl
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hmem_all : ∀ q ∈ minimalPrimes A, a ∈ q := by
      intro q hq
      have hq0 : ψ a ⟨q, hq⟩ = 0 := congr_fun ha ⟨q, hq⟩
      rw [hψ_apply] at hq0
      have hmk0 : Ideal.Quotient.mk q a = 0 := (N ⟨q, hq⟩).toS_inj (by simpa using hq0)
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    have hmem_inf : a ∈ sInf ((⊥ : Ideal A).minimalPrimes) := by
      rw [Ideal.mem_sInf]
      exact hmem_all
    rw [Ideal.sInf_minimalPrimes] at hmem_inf
    rcases hmem_inf with ⟨n, hn⟩
    rw [Ideal.mem_bot] at hn
    exact IsReduced.eq_zero a ⟨n, hn⟩
  let C : Ideal A :=
    { carrier := {a : A | ∀ x : S, ∃ b : A, ψ b = ψ a * x}
      add_mem' := by
        rintro a₁ a₂ h1 h2 x
        obtain ⟨b₁, hb₁⟩ := h1 x
        obtain ⟨b₂, hb₂⟩ := h2 x
        exact ⟨b₁ + b₂, by rw [map_add, hb₁, hb₂, map_add, add_mul]⟩
      zero_mem' := fun _ => ⟨0, by simp⟩
      smul_mem' := by
        rintro r a ha x
        obtain ⟨b, hb⟩ := ha x
        refine ⟨r * b, ?_⟩
        simp only [smul_eq_mul, map_mul, hb, mul_assoc] }
  have hexists_sep : ∀ q : ι, ∃ r : A, r ∉ q.1 ∧ ∀ q' : ι, q' ≠ q → r ∈ q'.1 := by
    intro q
    haveI : q.1.IsPrime := q.2.1.1
    have hdiff : ∀ q' : ι, q' ≠ q → ∃ r : A, r ∈ q'.1 ∧ r ∉ q.1 := by
      intro q' hne
      by_contra hall
      push_neg at hall
      have hle : q'.1 ≤ q.1 := hall
      have heq : q'.1 = q.1 := le_antisymm hle (q.2.2 ⟨q'.2.1.1, bot_le⟩ hle)
      exact hne (Subtype.ext heq)
    let rfun : ι → A := fun q' =>
      if h : q' = q then 1 else Classical.choose (hdiff q' h)
    let r : A := ∏ q' : ι, rfun q'
    have hr_not_q : r ∉ q.1 := by
      intro hrq
      have hex : ∃ q' ∈ (Finset.univ : Finset ι), rfun q' ∈ q.1 :=
        (Ideal.IsPrime.prod_mem_iff (p := q.1)).mp hrq
      rcases hex with ⟨q', _, hq'⟩
      by_cases h : q' = q
      · simp [rfun, h] at hq'
        exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem q.1 hq' isUnit_one)
      · simp only [rfun, dif_neg h] at hq'
        exact (Classical.choose_spec (hdiff q' h)).2 hq'
    have hr_in_other : ∀ q' : ι, q' ≠ q → r ∈ q'.1 := by
      intro q' hne
      obtain ⟨w, hw⟩ := Finset.dvd_prod_of_mem rfun (Finset.mem_univ q')
      change ∏ i : ι, rfun i ∈ q'.1
      rw [hw]
      have hmem : rfun q' ∈ q'.1 := by
        simp only [rfun, dif_neg hne]
        exact (Classical.choose_spec (hdiff q' hne)).1
      exact Ideal.mul_mem_right w q'.1 hmem
    exact ⟨r, hr_not_q, hr_in_other⟩
  have hexists_cond_at : ∀ q : ι, ∃ c : A, c ∈ C ∧ c ∉ q.1 ∧ ∀ q' : ι, q' ≠ q → c ∈ q'.1 := by
    intro q
    haveI : q.1.IsPrime := q.2.1.1
    obtain ⟨r, hr_not_q, hr_other⟩ := hexists_sep q
    obtain ⟨bq, hbq_ne, hbq_cond⟩ := (N q).exists_cond
    obtain ⟨a0, ha0⟩ := Ideal.Quotient.mk_surjective bq
    have ha0_not_q : a0 ∉ q.1 := by
      intro hmem
      apply hbq_ne
      rw [← ha0]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    refine ⟨r * a0, ?_, q.2.1.1.mul_notMem hr_not_q ha0_not_q, fun q' hne => Ideal.mul_mem_right a0 q'.1 (hr_other q' hne)⟩
    intro x
    obtain ⟨rq, hrq⟩ := hbq_cond (x q)
    obtain ⟨a1, ha1⟩ := Ideal.Quotient.mk_surjective rq
    refine ⟨r * a1, ?_⟩
    funext q'
    by_cases hq' : q' = q
    · subst hq'
      rw [Pi.mul_apply, hψ_apply, hψ_apply, map_mul, map_mul, map_mul, map_mul, ha1, hrq, ← ha0]
      ring
    · have hr0 : Ideal.Quotient.mk q'.1 r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hr_other q' hq')
      rw [Pi.mul_apply, hψ_apply, hψ_apply, map_mul, map_mul, map_mul, map_mul, hr0, map_zero, zero_mul, zero_mul, zero_mul]
  by_cases hC_top : C = ⊤
  · have h1C : (1 : A) ∈ C := hC_top ▸ Submodule.mem_top
    have hψ_surj : Function.Surjective ψ := by
      intro x
      obtain ⟨b, hb⟩ := h1C x
      exact ⟨b, by simpa using hb⟩
    let eAS : A ≃ₐ[ℂ] S := AlgEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
    haveI : Algebra.FormallySmooth ℂ A := Algebra.FormallySmooth.of_equiv eAS.symm
    exact ⟨inferInstance, hfp⟩
  · exfalso
    obtain ⟨m, hm_max, hCm⟩ := Ideal.exists_le_maximal C hC_top
    haveI : m.IsMaximal := hm_max
    haveI : m.IsPrime := hm_max.isPrime
    obtain ⟨q0_id, hq0_min, hq0_le⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := m) bot_le
    let q0 : ι := ⟨q0_id, hq0_min⟩
    haveI : q0.1.IsPrime := q0.2.1.1
    obtain ⟨c0, hc0_C, hc0_not_q0, hc0_other⟩ := hexists_cond_at q0
    have hc0_m : c0 ∈ m := hCm hc0_C
    let B0 := A ⧸ q0.1
    let m0 : Ideal B0 := Ideal.map (Ideal.Quotient.mk q0.1) m
    have hm0_max : m0.IsMaximal := by
      have hsurj : Function.Surjective (Ideal.Quotient.mk q0.1) := Ideal.Quotient.mk_surjective
      have hker : RingHom.ker (Ideal.Quotient.mk q0.1) ≤ m := by
        intro x hx
        exact hq0_le (Ideal.Quotient.eq_zero_iff_mem.mp hx)
      have hne_top : m0 ≠ ⊤ := by
        intro htop
        have h1 : (1 : B0) ∈ m0 := htop ▸ Submodule.mem_top
        rw [Ideal.mem_map_iff_of_surjective _ hsurj] at h1
        rcases h1 with ⟨y, hym, hy1⟩
        have h1sub : 1 - y ∈ q0.1 := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hy1, sub_self]
        have h1m : (1 : A) ∈ m := by
          have := m.add_mem (hq0_le h1sub) hym
          simpa using this
        exact hm_max.ne_top (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)
      refine ⟨⟨hne_top, fun J hJ => ?_⟩⟩
      let K_id : Ideal A := Ideal.comap (Ideal.Quotient.mk q0.1) J
      have hm_lt_K : m < K_id := by
        rw [lt_iff_le_and_ne]
        refine ⟨fun x hx => hJ.le (Ideal.mem_map_of_mem _ hx), ?_⟩
        intro heq
        apply hJ.ne
        have : Ideal.map (Ideal.Quotient.mk q0.1) K_id = J :=
          Ideal.map_comap_of_surjective _ hsurj J
        rw [← this, ← heq]
      have hK_top : K_id = ⊤ := by
        by_contra hne
        exact hm_lt_K.ne (hm_max.eq_of_le hne hm_lt_K.le)
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, rfl⟩ := hsurj y
      have hxK : x ∈ K_id := hK_top ▸ Submodule.mem_top
      exact hxK
    have hB0_not_field : ¬ IsField B0 := by
      intro hf
      have hmem : Ideal.Quotient.mk q0.1 c0 ∈ m0 := Ideal.mem_map_of_mem _ hc0_m
      have hne0 : Ideal.Quotient.mk q0.1 c0 ≠ 0 := fun h => hc0_not_q0 (Ideal.Quotient.eq_zero_iff_mem.mp h)
      obtain ⟨inv, hinv⟩ := hf.mul_inv_cancel hne0
      have h1 : (1 : B0) ∈ m0 := hinv ▸ m0.mul_mem_right inv hmem
      exact hm0_max.ne_top (Ideal.eq_top_of_isUnit_mem m0 h1 isUnit_one)
    haveI : IsDedekindDomain (N q0).S := (N q0).isField_or_dedekind.resolve_left hB0_not_field
    let S0 := (N q0).S
    letI : Algebra B0 S0 := (N q0).toS.toAlgebra
    haveI : Algebra.IsIntegral B0 S0 := ⟨(N q0).toS_int⟩
    have hker_le : RingHom.ker (algebraMap B0 S0) ≤ m0 := by
      intro x hx
      rw [RingHom.mem_ker] at hx
      have hx0 : x = 0 := (N q0).toS_inj (by simpa using (show (N q0).toS x = 0 from hx))
      rw [hx0]
      exact m0.zero_mem
    obtain ⟨P, hP_max, hP_comap⟩ :=
      Ideal.exists_ideal_over_maximal_of_isIntegral (R := B0) (S := S0) m0 hker_le
    haveI : P.IsMaximal := hP_max
    haveI : P.IsPrime := hP_max.isPrime
    have hc0_S0_ne : ψ c0 q0 ≠ 0 := by
      rw [hψ_apply]
      intro h0
      exact hc0_not_q0 (Ideal.Quotient.eq_zero_iff_mem.mp ((N q0).toS_inj (by simpa using h0)))
    have hC_in_P : ∀ a ∈ C, ψ a q0 ∈ P := by
      intro a ha
      have ham : a ∈ m := hCm ha
      have hm0_mem : Ideal.Quotient.mk q0.1 a ∈ m0 := Ideal.mem_map_of_mem _ ham
      rw [← hP_comap, Ideal.mem_comap] at hm0_mem
      exact hm0_mem
    have hc0_in_P : ψ c0 q0 ∈ P := hC_in_P c0 hc0_C
    have hP0 : P ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.mem_bot] at hc0_in_P
      exact hc0_S0_ne hc0_in_P
    obtain ⟨t, dt, htP, ht0, ht_irr, hdt_t, _⟩ := NakaiH1.exists_uniformizer_derivation P hP0
    let V := Localization.AtPrime P
    haveI : IsDiscreteValuationRing V :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S0 hP0 V
    have hS0V_inj : Function.Injective (algebraMap S0 V) :=
      IsLocalization.injective (M := P.primeCompl) V (by
        intro x hx
        exact mem_nonZeroDivisors_of_ne_zero (fun h0 => hx (h0 ▸ P.zero_mem)))
    let ϖ : V := algebraMap S0 V t
    have hϖ_irr : Irreducible ϖ := ht_irr
    -- Step A: Every derivation d on A extends componentwise to S, preserves C, and satisfies ϖ ∣ d_V ϖ
    have hderiv_ext_q : ∀ (d : Derivation ℂ A A) (q : ι),
        ∃ dSq : Derivation ℂ (N q).S (N q).S, ∀ a : A, dSq (ψ a q) = ψ (d a) q := by
      intro d q
      have hd_pres : ∀ a ∈ q.1, d a ∈ q.1 := by
        intro a ha
        obtain ⟨r, hr_not_q, hr_other⟩ := hexists_sep q
        have hra0 : r * a = 0 := by
          apply hψ_inj
          funext q'
          rw [map_zero, Pi.zero_apply, hψ_apply, map_mul]
          by_cases hq' : q' = q
          · subst hq'
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, mul_zero, map_zero]
          · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hr_other q' hq'), zero_mul, map_zero]
        have hleib : r * d a + a * d r = 0 := by
          have := d.leibniz r a
          simp only [smul_eq_mul, hra0, map_zero] at this
          exact this.symm
        have hrda : r * d a ∈ q.1 := by
          have heq : r * d a = -(a * d r) := eq_neg_of_add_eq_zero_left hleib
          rw [heq]
          exact q.1.neg_mem (q.1.mul_mem_right (d r) ha)
        exact (q.2.1.1.mem_or_mem hrda).resolve_left hr_not_q
      let dBfun : (A ⧸ q.1) → (A ⧸ q.1) :=
        Quotient.lift (fun a => Ideal.Quotient.mk q.1 (d a)) (by
          intro a b hab
          have hsub : a - b ∈ q.1 := by
            have hrel : (Submodule.quotientRel q.1).r a b := hab
            rw [Submodule.quotientRel_def] at hrel
            exact hrel
          have hdsub : d (a - b) ∈ q.1 := hd_pres (a - b) hsub
          rw [map_sub] at hdsub
          exact Ideal.Quotient.eq.mpr hdsub)
      let dB : Derivation ℂ (A ⧸ q.1) (A ⧸ q.1) :=
        { toFun := dBfun
          map_add' := fun x y => by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
            change Ideal.Quotient.mk q.1 (d (a + b)) =
              Ideal.Quotient.mk q.1 (d a) + Ideal.Quotient.mk q.1 (d b)
            rw [map_add, map_add]
          map_smul' := fun z x => by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            change Ideal.Quotient.mk q.1 (d (z • a)) = z • Ideal.Quotient.mk q.1 (d a)
            rw [d.map_smul]
            simp [Algebra.smul_def]
          map_one_eq_zero' := by
            change Ideal.Quotient.mk q.1 (d 1) = 0
            rw [Derivation.map_one_eq_zero, map_zero]
          leibniz' := fun x y => by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
            change Ideal.Quotient.mk q.1 (d (a * b)) =
              Ideal.Quotient.mk q.1 a • Ideal.Quotient.mk q.1 (d b) +
              Ideal.Quotient.mk q.1 b • Ideal.Quotient.mk q.1 (d a)
            rw [d.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
              map_add, map_mul, map_mul] }
      obtain ⟨dSq, hdSq⟩ := (N q).extend_deriv dB
      refine ⟨dSq, fun a => ?_⟩
      rw [hψ_apply, hψ_apply, hdSq]
      rfl
    have hderiv_ext_S : ∀ d : Derivation ℂ A A, ∃ dS : Derivation ℂ S S, ∀ a : A, dS (ψ a) = ψ (d a) := by
      intro d
      choose dSq hdSq using hderiv_ext_q d
      let dS : Derivation ℂ S S :=
        { toFun := fun x q => dSq q (x q)
          map_add' := fun x y => by funext q; exact map_add (dSq q) (x q) (y q)
          map_smul' := fun z x => by funext q; exact (dSq q).map_smul z (x q)
          map_one_eq_zero' := by
            funext q
            exact (dSq q).map_one_eq_zero
          leibniz' := fun x y => by
            funext q
            exact (dSq q).leibniz (x q) (y q) }
      exact ⟨dS, fun a => funext fun q => hdSq q a⟩
    have hd_pres_C : ∀ (d : Derivation ℂ A A), ∀ a ∈ C, d a ∈ C := by
      intro d a ha x
      obtain ⟨dS, hdS⟩ := hderiv_ext_S d
      obtain ⟨b1, hb1⟩ := ha x
      obtain ⟨b2, hb2⟩ := ha (dS x)
      refine ⟨d b1 - b2, ?_⟩
      rw [map_sub, ← hdS b1, hb1, hb2, dS.leibniz, smul_eq_mul, smul_eq_mul, hdS a]
      ring
    -- Minimal P-adic valuation in C
    let OrdC : ℕ → Prop := fun n =>
      ∃ a ∈ C, ψ a q0 ≠ 0 ∧ Associated (algebraMap S0 V (ψ a q0)) (ϖ ^ n)
    have hOrdC_ne : ∃ n, OrdC n := by
      have hc0V0 : algebraMap S0 V (ψ c0 q0) ≠ 0 := fun h => hc0_S0_ne (hS0V_inj (by simpa using h))
      obtain ⟨n, hn⟩ := NakaiH1.exists_unique_dvr_pow hϖ_irr hc0V0
      exact ⟨n, c0, hc0_C, hc0_S0_ne, hn⟩
    let e : ℕ := Nat.find hOrdC_ne
    have hfind_spec : OrdC e := Nat.find_spec hOrdC_ne
    obtain ⟨a_min, ha_min_C, ha_min_ne, ha_min_assoc⟩ := hfind_spec
    have he_pos : 1 ≤ e := by
      by_contra h0
      have he0 : e = 0 := by omega
      rw [he0, pow_zero] at ha_min_assoc
      have hunit : IsUnit (algebraMap S0 V (ψ a_min q0)) := associated_one_iff_isUnit.mp ha_min_assoc
      have hmemP : ψ a_min q0 ∈ P := hC_in_P a_min ha_min_C
      have hmem_max : algebraMap S0 V (ψ a_min q0) ∈ IsLocalRing.maximalIdeal V := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P)]
        exact Ideal.mem_map_of_mem _ hmemP
      exact (IsLocalRing.mem_maximalIdeal _).mp hmem_max hunit
    -- For every derivation d on A, lift its q0-component to V and show ϖ ∣ d_V ϖ
    have hderiv_pres_ϖ : ∀ (d : Derivation ℂ A A) (k : ℕ) (a : A),
        ϖ ^ k ∣ algebraMap S0 V (ψ a q0) → ϖ ^ k ∣ algebraMap S0 V (ψ (d a) q0) := by
      intro d k a hdiv
      obtain ⟨dS0, hdS0_A⟩ := hderiv_ext_q d q0
      haveI : Algebra.FormallyEtale S0 V := Algebra.FormallyEtale.of_isLocalization P.primeCompl
      let dS0_V : Derivation ℂ S0 V := NakaiH1.pushDeriv (R := ℂ) (A := S0) (B := V) dS0
      obtain ⟨dV, hdV⟩ := NakaiH1.exists_liftDeriv_of_formallySmooth (R := ℂ) (A := S0) (B := V) dS0_V
      have hdV_A : ∀ b : A, dV (algebraMap S0 V (ψ b q0)) = algebraMap S0 V (ψ (d b) q0) := by
        intro b
        rw [hdV (ψ b q0)]
        change algebraMap S0 V (dS0 (ψ b q0)) = algebraMap S0 V (ψ (d b) q0)
        rw [hdS0_A b]
      have hϖ_dvd_dVϖ : ϖ ∣ dV ϖ := by
        have hd_amin_C : d a_min ∈ C := hd_pres_C d a_min ha_min_C
        have hdiv_e : ϖ ^ e ∣ dV (algebraMap S0 V (ψ a_min q0)) := by
          rw [hdV_A a_min]
          by_cases h0 : ψ (d a_min) q0 = 0
          · rw [h0, map_zero]; exact dvd_zero _
          · have hV0 : algebraMap S0 V (ψ (d a_min) q0) ≠ 0 :=
              fun h => h0 (hS0V_inj (by simpa using h))
            obtain ⟨n, hn_assoc⟩ := NakaiH1.exists_unique_dvr_pow hϖ_irr hV0
            have he_le_n : e ≤ n := Nat.find_min' hOrdC_ne ⟨d a_min, hd_amin_C, h0, hn_assoc⟩
            obtain ⟨u, hu⟩ := hn_assoc.symm
            refine ⟨(u : V) * ϖ ^ (n - e), ?_⟩
            have hne : e + (n - e) = n := by omega
            calc algebraMap S0 V (ψ (d a_min) q0)
                = ϖ ^ n * (u : V) := hu.symm
              _ = ϖ ^ (e + (n - e)) * (u : V) := by rw [hne]
              _ = ϖ ^ e * ((u : V) * ϖ ^ (n - e)) := by rw [pow_add]; ring
        obtain ⟨u, hu⟩ := ha_min_assoc.symm
        have hxeq : algebraMap S0 V (ψ a_min q0) = ϖ ^ e * (u : V) := hu.symm
        rw [hxeq, dV.leibniz, smul_eq_mul, smul_eq_mul] at hdiv_e
        have hpow_deriv : dV (ϖ ^ e) = (e : V) * ϖ ^ (e - 1) * dV ϖ := by
          have : ∀ m : ℕ, dV (ϖ ^ m) = (m : V) * ϖ ^ (m - 1) * dV ϖ := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [pow_succ, dV.leibniz, smul_eq_mul, smul_eq_mul, ih]
              cases m with
              | zero => simp
              | succ m =>
                simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
                rw [pow_succ]
                ring
          exact this e
        rw [hpow_deriv] at hdiv_e
        have hterm1 : ϖ ^ e ∣ ϖ ^ e * dV (u : V) := dvd_mul_right _ _
        have hterm2 : ϖ ^ e ∣ (u : V) * ((e : V) * ϖ ^ (e - 1) * dV ϖ) :=
          (dvd_add_right hterm1).mp hdiv_e
        obtain ⟨w, hw⟩ := hterm2
        have heq : ϖ ^ (e - 1) * (ϖ * w) = ϖ ^ (e - 1) * ((u : V) * (e : V) * dV ϖ) := by
          have hpow : ϖ ^ e = ϖ ^ (e - 1) * ϖ := by
            obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
            rw [he']
            simp [pow_succ]
          calc ϖ ^ (e - 1) * (ϖ * w) = ϖ ^ e * w := by rw [hpow]; ring
            _ = (u : V) * ((e : V) * ϖ ^ (e - 1) * dV ϖ) := hw.symm
            _ = ϖ ^ (e - 1) * ((u : V) * (e : V) * dV ϖ) := by ring
        have hcancel : ϖ * w = (u : V) * (e : V) * dV ϖ :=
          mul_left_cancel₀ (pow_ne_zero (e - 1) hϖ_irr.ne_zero) heq
        have he_unit : IsUnit (e : V) := by
          have heC : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have h1 : (e : V) = algebraMap ℂ V (e : ℂ) := by simp
          rw [h1]
          exact (IsUnit.mk0 (e : ℂ) heC).map (algebraMap ℂ V)
        obtain ⟨v, hv⟩ := (u.isUnit.mul he_unit).exists_left_inv
        refine ⟨v * w, ?_⟩
        calc dV ϖ = 1 * dV ϖ := (one_mul _).symm
          _ = (v * ((u : V) * (e : V))) * dV ϖ := by rw [hv]
          _ = v * ((u : V) * (e : V) * dV ϖ) := by ring
          _ = v * (ϖ * w) := by rw [← hcancel]
          _ = ϖ * (v * w) := by ring
      -- Now deduce ϖ^k ∣ dV(algebraMap S0 V (ψ a q0))
      rw [← hdV_A a]
      obtain ⟨z, hz⟩ := hdiv
      rw [hz, dV.leibniz, smul_eq_mul, smul_eq_mul]
      refine dvd_add (dvd_mul_right _ _) ?_
      cases k with
      | zero => simp
      | succ k' =>
        have hpow_deriv : dV (ϖ ^ (k' + 1)) = ((k' + 1 : ℕ) : V) * ϖ ^ k' * dV ϖ := by
          have : ∀ m : ℕ, dV (ϖ ^ m) = (m : V) * ϖ ^ (m - 1) * dV ϖ := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [pow_succ, dV.leibniz, smul_eq_mul, smul_eq_mul, ih]
              cases m with
              | zero => simp
              | succ m =>
                simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
                rw [pow_succ]
                ring
          simpa using this (k' + 1)
        rw [hpow_deriv]
        obtain ⟨w, hw⟩ := hϖ_dvd_dVϖ
        refine ⟨z * (((k' + 1 : ℕ) : V) * w), ?_⟩
        rw [hw, pow_succ]
        ring
    -- Step B: Every T ∈ generatedByDerivations A preserves M_k := {a | ϖ^k ∣ algebraMap S0 V (ψ a q0)}
    have hgen_pres : ∀ (k : ℕ) (T : Module.End ℂ A), T ∈ generatedByDerivations A →
        ∀ a : A, ϖ ^ k ∣ algebraMap S0 V (ψ a q0) → ϖ ^ k ∣ algebraMap S0 V (ψ (T a) q0) := by
      intro k T hT
      let E : Subalgebra ℂ (Module.End ℂ A) :=
        { carrier := {L : Module.End ℂ A | ∀ a : A, ϖ ^ k ∣ algebraMap S0 V (ψ a q0) →
            ϖ ^ k ∣ algebraMap S0 V (ψ (L a) q0)}
          mul_mem' := fun h1 h2 a ha => h1 _ (h2 a ha)
          one_mem' := fun _ ha => ha
          add_mem' := fun {L₁ L₂} h1 h2 a ha => by
            change ϖ ^ k ∣ algebraMap S0 V (ψ (L₁ a + L₂ a) q0)
            rw [map_add, Pi.add_apply, map_add]
            exact dvd_add (h1 a ha) (h2 a ha)
          zero_mem' := fun _ _ => by
            change ϖ ^ k ∣ algebraMap S0 V (ψ 0 q0)
            rw [map_zero, Pi.zero_apply, map_zero]
            exact dvd_zero _
          algebraMap_mem' := fun z a ha => by
            change ϖ ^ k ∣ algebraMap S0 V (ψ ((algebraMap ℂ (Module.End ℂ A) z) a) q0)
            have hza : (algebraMap ℂ (Module.End ℂ A) z) a = z • a := by
              rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]
            rw [hza]
            have hsmul : algebraMap S0 V (ψ (z • a) q0) = algebraMap ℂ V z * algebraMap S0 V (ψ a q0) := by
              rw [map_smul, Pi.smul_apply, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℂ S0 V]
            rw [hsmul]
            exact dvd_mul_of_dvd_right ha _ }
      have hle : generatedByDerivations A ≤ E := by
        apply Algebra.adjoin_le
        rintro L (⟨r, rfl⟩ | ⟨d, rfl⟩)
        · intro a ha
          change ϖ ^ k ∣ algebraMap S0 V (ψ (r * a) q0)
          rw [map_mul, Pi.mul_apply, map_mul]
          exact dvd_mul_of_dvd_right ha _
        · intro a ha
          exact hderiv_pres_ϖ d k a ha
      exact hle hT
    -- Step C: Build global derivation D1 on S0 with algebraMap S0 V (D1 x) = algebraMap S0 V g * dt (algebraMap S0 V x)
    have hFT_S0 : Algebra.FiniteType ℂ S0 := (N q0).instFT
    obtain ⟨T_gen, hT_gen⟩ := hFT_S0
    have hclear : ∀ x : S0, ∃ g : S0, g ∉ P ∧ ∃ y : S0,
        algebraMap S0 V g * dt (algebraMap S0 V x) = algebraMap S0 V y := by
      intro x
      obtain ⟨⟨y, g⟩, hyg⟩ := IsLocalization.surj P.primeCompl (dt (algebraMap S0 V x))
      exact ⟨g.1, g.2, y, by rw [mul_comm]; exact hyg⟩
    choose gfun hgfun yfun hyfun using hclear
    let g : S0 := ∏ x ∈ T_gen, gfun x
    have hg_not_P : g ∉ P := by
      intro hgP
      rcases (Ideal.IsPrime.prod_mem_iff (p := P)).mp hgP with ⟨x, _, hxg⟩
      exact hgfun x hxg
    let D1_sub : Subalgebra ℂ S0 :=
      { carrier := {x : S0 | ∃ y : S0, algebraMap S0 V g * dt (algebraMap S0 V x) = algebraMap S0 V y}
        mul_mem' := by
          rintro a b ⟨ya, hya⟩ ⟨yb, hyb⟩
          refine ⟨a * yb + b * ya, ?_⟩
          rw [map_mul, dt.leibniz, smul_eq_mul, smul_eq_mul, mul_add, map_add, map_mul, map_mul]
          calc algebraMap S0 V g * (algebraMap S0 V a * dt (algebraMap S0 V b)) +
                algebraMap S0 V g * (algebraMap S0 V b * dt (algebraMap S0 V a))
              = algebraMap S0 V a * (algebraMap S0 V g * dt (algebraMap S0 V b)) +
                algebraMap S0 V b * (algebraMap S0 V g * dt (algebraMap S0 V a)) := by ring
            _ = algebraMap S0 V a * algebraMap S0 V yb + algebraMap S0 V b * algebraMap S0 V ya := by
                rw [hya, hyb]
        one_mem' := ⟨0, by simp⟩
        add_mem' := by
          rintro a b ⟨ya, hya⟩ ⟨yb, hyb⟩
          exact ⟨ya + yb, by rw [map_add, map_add, mul_add, hya, hyb, map_add]⟩
        zero_mem' := ⟨0, by simp⟩
        algebraMap_mem' := fun z => ⟨0, by
          have : algebraMap S0 V (algebraMap ℂ S0 z) = algebraMap ℂ V z :=
            (IsScalarTower.algebraMap_apply ℂ S0 V z).symm
          rw [this, Derivation.map_algebraMap, mul_zero, map_zero]⟩ }
    have hD1_top : D1_sub = ⊤ := by
      rw [eq_top_iff, ← hT_gen]
      apply Algebra.adjoin_le
      intro x hx
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem gfun hx
      refine ⟨q * yfun x, ?_⟩
      have hgeq : g = gfun x * q := hq
      rw [hgeq, map_mul, map_mul]
      calc algebraMap S0 V (gfun x) * algebraMap S0 V q * dt (algebraMap S0 V x)
          = algebraMap S0 V q * (algebraMap S0 V (gfun x) * dt (algebraMap S0 V x)) := by ring
        _ = algebraMap S0 V q * algebraMap S0 V (yfun x) := by rw [hyfun x]
    have hD1_all : ∀ x : S0, ∃ y : S0, algebraMap S0 V g * dt (algebraMap S0 V x) = algebraMap S0 V y := by
      intro x
      have hx : x ∈ D1_sub := hD1_top ▸ Algebra.mem_top
      exact hx
    choose D1fun hD1fun using hD1_all
    let D1 : Derivation ℂ S0 S0 :=
      { toFun := D1fun
        map_add' := fun a b => hS0V_inj (by
          rw [map_add, ← hD1fun, ← hD1fun, ← hD1fun, map_add, map_add, mul_add])
        map_smul' := fun z a => hS0V_inj (by
          have hz : algebraMap S0 V (z • a) = z • algebraMap S0 V a := by
            simp [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ S0 V]
          rw [← hD1fun, hz, dt.map_smul, mul_smul_comm, hD1fun]
          simp [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ S0 V])
        map_one_eq_zero' := by
          change D1fun 1 = 0
          exact hS0V_inj (by rw [← hD1fun, map_one, Derivation.map_one_eq_zero, mul_zero, map_zero])
        leibniz' := fun a b => by
          change D1fun (a * b) = a • D1fun b + b • D1fun a
          exact hS0V_inj (by
            rw [← hD1fun, map_mul, dt.leibniz, smul_eq_mul, smul_eq_mul, mul_add,
              map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, ← hD1fun, ← hD1fun]
            ring) }
    have hD1_V : ∀ x : S0, algebraMap S0 V (D1 x) = algebraMap S0 V g * dt (algebraMap S0 V x) :=
      fun x => (hD1fun x).symm
    let δfun : S → S := fun x q => if h : q = q0 then h ▸ D1 (x q0) else 0
    have hδfun_eq : ∀ x : S, δfun x q0 = D1 (x q0) := fun x => by simp [δfun]
    have hδfun_ne : ∀ (x : S) (q : ι), q ≠ q0 → δfun x q = 0 := fun x q h => by simp [δfun, h]
    let δ : Derivation ℂ S S :=
      { toFun := δfun
        map_add' := fun x y => by
          funext q
          by_cases h : q = q0
          · subst h
            rw [Pi.add_apply, hδfun_eq, hδfun_eq, hδfun_eq, Pi.add_apply, map_add]
          · rw [Pi.add_apply, hδfun_ne _ q h, hδfun_ne _ q h, hδfun_ne _ q h, add_zero]
        map_smul' := fun z x => by
          funext q
          by_cases h : q = q0
          · subst h
            change δfun (z • x) q0 = z • δfun x q0
            rw [hδfun_eq, hδfun_eq, Pi.smul_apply, D1.map_smul]
          · change δfun (z • x) q = z • δfun x q
            rw [hδfun_ne _ q h, hδfun_ne _ q h, smul_zero]
        map_one_eq_zero' := by
          funext q
          by_cases h : q = q0
          · subst h
            change δfun 1 q0 = 0
            rw [hδfun_eq, Pi.one_apply, D1.map_one_eq_zero]
          · change δfun 1 q = 0
            exact hδfun_ne 1 q h
        leibniz' := fun x y => by
          funext q
          by_cases h : q = q0
          · subst h
            change δfun (x * y) q0 = x q0 * δfun y q0 + y q0 * δfun x q0
            rw [hδfun_eq, hδfun_eq, hδfun_eq, Pi.mul_apply]
            simpa [smul_eq_mul] using D1.leibniz (x q0) (y q0)
          · change δfun (x * y) q = x q * δfun y q + y q * δfun x q
            rw [hδfun_ne _ q h, hδfun_ne _ q h, hδfun_ne _ q h, mul_zero, mul_zero, add_zero] }
    have hδ_pow_q0 : ∀ (k : ℕ) (x : S), ((δ.toLinearMap ^ k) x) q0 = (D1.toLinearMap ^ k) (x q0) := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        rw [pow_succ', pow_succ']
        change δfun ((δ.toLinearMap ^ k) x) q0 = D1 ((D1.toLinearMap ^ k) (x q0))
        rw [hδfun_eq, ih x]
    -- Step D: Construct op s k : Module.End ℂ A with ψ (op s k a) = ψ c0 * (s * (δ^k)(ψ a))
    have hop_ex : ∀ (s : S) (k : ℕ) (a : A), ∃ b : A,
        ψ b = ψ c0 * (s * (δ.toLinearMap ^ k) (ψ a)) :=
      fun s k a => hc0_C (s * (δ.toLinearMap ^ k) (ψ a))
    let opFun : S → ℕ → A → A := fun s k a => Classical.choose (hop_ex s k a)
    have hopFun_spec : ∀ (s : S) (k : ℕ) (a : A),
        ψ (opFun s k a) = ψ c0 * (s * (δ.toLinearMap ^ k) (ψ a)) :=
      fun s k a => Classical.choose_spec (hop_ex s k a)
    let op : S → ℕ → Module.End ℂ A := fun s k =>
      { toFun := opFun s k
        map_add' := fun a b => hψ_inj (by
          rw [map_add, hopFun_spec, hopFun_spec, hopFun_spec, map_add, map_add, mul_add, mul_add])
        map_smul' := fun z a => hψ_inj (by
          change ψ (opFun s k (z • a)) = ψ (z • opFun s k a)
          rw [map_smul, hopFun_spec, hopFun_spec, map_smul, map_smul, mul_smul_comm, mul_smul_comm]) }
    have hop_order : ∀ (k : ℕ) (s : S), HasOrderAtMost k (op s k) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        cases k with
        | zero =>
          intro s
          obtain ⟨r, hr⟩ := hc0_C s
          refine ⟨r, ?_⟩
          ext a
          apply hψ_inj
          change ψ (opFun s 0 a) = ψ (r * a)
          rw [hopFun_spec, map_mul, hr]
          simp [mul_assoc]
        | succ k =>
          intro s b
          have hcomm_eq : op s (k + 1) * Algebra.lmul ℂ A b - Algebra.lmul ℂ A b * op s (k + 1) =
              ∑ j ∈ Finset.range (k + 1),
                op (s * (((k + 1).choose (j + 1) : ℂ) • (δ.toLinearMap ^ (j + 1)) (ψ b))) (k - j) := by
            ext a
            apply hψ_inj
            rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
              LinearMap.sum_apply, map_sub, map_sum]
            change ψ (opFun s (k + 1) (b * a)) - ψ (b * opFun s (k + 1) a) =
              ∑ j ∈ Finset.range (k + 1),
                ψ (opFun (s * (((k + 1).choose (j + 1) : ℂ) • (δ.toLinearMap ^ (j + 1)) (ψ b))) (k - j) a)
            rw [hopFun_spec s (k + 1) (b * a), map_mul ψ b a,
              map_mul ψ b (opFun s (k + 1) a), hopFun_spec s (k + 1) a]
            have hL : ψ c0 * (s * (δ.toLinearMap ^ (k + 1)) (ψ b * ψ a)) -
                ψ b * (ψ c0 * (s * (δ.toLinearMap ^ (k + 1)) (ψ a))) =
                ψ c0 * (s * ((δ.toLinearMap ^ (k + 1)) (ψ b * ψ a) -
                  ψ b * (δ.toLinearMap ^ (k + 1)) (ψ a))) := by ring
            rw [hL, NakaiH1.deriv_pow_comm_mul δ k (ψ b) (ψ a), Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            rw [hopFun_spec]
            ring
          rw [hcomm_eq]
          apply NakaiH1.hasOrderAtMost_sum
          intro j _
          exact NakaiH1.hasOrderAtMost_mono (Nat.sub_le k j) (ih (k - j) (by omega) _)
    -- Step E: Valuation contradiction on a = c0 * Pi.single q0 t at order e0 + 1
    have hc0V0 : algebraMap S0 V (ψ c0 q0) ≠ 0 := fun h => hc0_S0_ne (hS0V_inj (by simpa using h))
    obtain ⟨e0, he0_assoc⟩ := NakaiH1.exists_unique_dvr_pow hϖ_irr hc0V0
    let N_ord : ℕ := e0 + 1
    let D : Module.End ℂ A := op 1 N_ord
    have hD_mem : D ∈ generatedByDerivations A := hgen N_ord D (hop_order N_ord 1)
    let tS : S := Pi.single (M := fun q => (N q).S) q0 t
    obtain ⟨a_test, ha_test⟩ := hc0_C tS
    have ha_test_q0 : algebraMap S0 V (ψ a_test q0) = algebraMap S0 V (ψ c0 q0) * ϖ := by
      have h1 := congr_fun ha_test q0
      have htSq0 : tS q0 = t := Pi.single_eq_same (M := fun q => (N q).S) q0 t
      rw [Pi.mul_apply, htSq0] at h1
      rw [h1, map_mul]
    have ha_test_assoc : Associated (algebraMap S0 V (ψ a_test q0)) (ϖ ^ N_ord) := by
      rw [ha_test_q0, pow_succ]
      exact he0_assoc.mul_right ϖ
    have ha_test_div : ϖ ^ N_ord ∣ algebraMap S0 V (ψ a_test q0) := ha_test_assoc.symm.dvd
    have hDa_div : ϖ ^ N_ord ∣ algebraMap S0 V (ψ (D a_test) q0) :=
      hgen_pres N_ord D hD_mem a_test ha_test_div
    have hg_unit : IsUnit (algebraMap S0 V g) := IsLocalization.map_units (M := P.primeCompl) V ⟨g, hg_not_P⟩
    have hD1_iter : ∀ k ≤ N_ord,
        Associated (algebraMap S0 V ((D1.toLinearMap ^ k) (ψ a_test q0))) (ϖ ^ (N_ord - k)) := by
      intro k
      induction k with
      | zero =>
        intro _
        simpa using ha_test_assoc
      | succ k ih =>
        intro hk
        have hstep : (D1.toLinearMap ^ (k + 1)) (ψ a_test q0) = D1 ((D1.toLinearMap ^ k) (ψ a_test q0)) := by
          rw [pow_succ']; rfl
        rw [hstep, hD1_V]
        have hpos : 1 ≤ N_ord - k := by omega
        have hdt_assoc : Associated (dt (algebraMap S0 V ((D1.toLinearMap ^ k) (ψ a_test q0))))
            (ϖ ^ (N_ord - k - 1)) :=
          NakaiH1.deriv_dvr_pow_associated hϖ_irr dt hdt_t hpos (ih (by omega))
        have hsub : N_ord - k - 1 = N_ord - (k + 1) := by omega
        rw [hsub] at hdt_assoc
        exact (associated_unit_mul_left _ _ hg_unit).trans hdt_assoc
    have hD1_N_unit : IsUnit (algebraMap S0 V ((D1.toLinearMap ^ N_ord) (ψ a_test q0))) := by
      have h0 := hD1_iter N_ord le_rfl
      rw [Nat.sub_self, pow_zero] at h0
      exact associated_one_iff_isUnit.mp h0
    have hDa_q0 : algebraMap S0 V (ψ (D a_test) q0) =
        algebraMap S0 V (ψ c0 q0) * algebraMap S0 V ((D1.toLinearMap ^ N_ord) (ψ a_test q0)) := by
      have h1 : ψ (D a_test) = ψ c0 * (1 * (δ.toLinearMap ^ N_ord) (ψ a_test)) := hopFun_spec 1 N_ord a_test
      have h2 := congr_fun h1 q0
      rw [one_mul, Pi.mul_apply, hδ_pow_q0] at h2
      rw [h2, map_mul]
    have hDa_assoc : Associated (algebraMap S0 V (ψ (D a_test) q0)) (ϖ ^ e0) := by
      rw [hDa_q0]
      exact (associated_mul_unit_right (algebraMap S0 V (ψ c0 q0)) _ hD1_N_unit).symm.trans he0_assoc
    have hϖ_dvd_one : ϖ ^ N_ord ∣ ϖ ^ e0 := dvd_trans hDa_div hDa_assoc.dvd
    obtain ⟨w, hw⟩ := hϖ_dvd_one
    have h1 : ϖ ^ e0 * 1 = ϖ ^ e0 * (ϖ * w) := by
      calc ϖ ^ e0 * 1 = ϖ ^ e0 := mul_one _
        _ = ϖ ^ (e0 + 1) * w := hw
        _ = ϖ ^ e0 * (ϖ * w) := by rw [pow_succ]; ring
    have hϖ_unit : IsUnit ϖ :=
      isUnit_iff_exists_inv.mpr ⟨w, (mul_left_cancel₀ (pow_ne_zero e0 hϖ_irr.ne_zero) h1).symm⟩
    exact hϖ_irr.not_isUnit hϖ_unit
