import OMAStatements.S_mo_249512

open OMA.S_mo_249512

namespace OMA.P_mo_249512

section Frobenius

/-- The `p ^ n`-th power map on a commutative ring of prime characteristic `p` as a ring
endomorphism. -/
def powPrimeHom (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] : ℕ → (R →+* R)
  | 0 => RingHom.id R
  | n + 1 => (frobenius R p).comp (powPrimeHom R p n)

lemma powPrimeHom_apply (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (n : ℕ) (x : R) : powPrimeHom R p n x = x ^ (p ^ n) := by
  induction n with
  | zero => simp [powPrimeHom]
  | succ n ih =>
    simp [powPrimeHom, frobenius_def, ih, pow_succ, pow_mul]

/-- Over a finite or algebraically closed field of characteristic `p`, `x ↦ x ^ (p ^ n)` is
a field automorphism. -/
noncomputable def frobPowEquiv (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (hk : Finite k ∨ IsAlgClosed k) (n : ℕ) : k ≃+* k := by
  have hbij : Function.Bijective (powPrimeHom k p n) := by
    refine ⟨(powPrimeHom k p n).injective, ?_⟩
    rcases hk with hfin | halg
    · exact Finite.surjective_of_injective (powPrimeHom k p n).injective
    · intro c
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos (Fact.out : p.Prime).pos n)
      exact ⟨z, by rw [powPrimeHom_apply, hz]⟩
  exact RingEquiv.ofBijective (powPrimeHom k p n) hbij

lemma frobPowEquiv_apply (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (hk : Finite k ∨ IsAlgClosed k) (n : ℕ) (c : k) :
    frobPowEquiv p k hk n c = c ^ (p ^ n) :=
  powPrimeHom_apply k p n c

lemma frobPowEquiv_symm_pow (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (hk : Finite k ∨ IsAlgClosed k) (n : ℕ) (c : k) :
    ((frobPowEquiv p k hk n).symm c) ^ (p ^ n) = c := by
  rw [← frobPowEquiv_apply p k hk n]
  exact (frobPowEquiv p k hk n).apply_symm_apply c

lemma frobPowEquiv_symm_apply_pow (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (hk : Finite k ∨ IsAlgClosed k) (n : ℕ) (c : k) :
    (frobPowEquiv p k hk n).symm (c ^ (p ^ n)) = c := by
  rw [← frobPowEquiv_apply p k hk n]
  exact (frobPowEquiv p k hk n).symm_apply_apply c

end Frobenius

section PureInsepHelper

open Classical

private lemma coeff_pred_X_sub_C_pow {R : Type*} [CommRing R] [Nontrivial R] (y : R) :
    ∀ k : ℕ, 1 ≤ k → ((Polynomial.X - Polynomial.C y) ^ k).coeff (k - 1) = -(k : R) * y
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih' := coeff_pred_X_sub_C_pow y (k + 1) (by omega)
    have hk_sub : k + 1 - 1 = k := rfl
    rw [hk_sub] at ih'
    have hsub : k + 2 - 1 = k + 1 := rfl
    rw [hsub, pow_succ, Polynomial.coeff_mul_X_sub_C]
    have htop : ((Polynomial.X - Polynomial.C y) ^ (k + 1)).coeff (k + 1) = 1 := by
      have hmon : ((Polynomial.X - Polynomial.C y) ^ (k + 1)).Monic :=
        (Polynomial.monic_X_sub_C y).pow (k + 1)
      have hdeg : ((Polynomial.X - Polynomial.C y) ^ (k + 1)).natDegree = k + 1 := by
        rw [(Polynomial.monic_X_sub_C y).natDegree_pow (k + 1), Polynomial.natDegree_X_sub_C, mul_one]
      have hlc := hmon.leadingCoeff
      rw [Polynomial.leadingCoeff, hdeg] at hlc
      exact hlc
    rw [ih', htop]
    push_cast
    ring

private lemma aeval_pow_char {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : ℕ) [Fact p.Prime] [CharP F p] [CharP E p] (y : E) (q : Polynomial F) :
    (Polynomial.aeval y q) ^ p = Polynomial.aeval (y ^ p) (q.map (frobenius F p)) := by
  induction q using Polynomial.induction_on' with
  | add f g ihf ihg =>
    rw [map_add, add_pow_char, ihf, ihg, Polynomial.map_add, map_add]
  | monomial n a =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      mul_pow, ← map_pow, frobenius_def, ← pow_mul, mul_comm n p, pow_mul]

private lemma finrank_and_pow_mem_aux {E : Type} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p] :
    ∀ m : ℕ, ∀ (F₀ : Type) [Field F₀] [CharP F₀ p] [Algebra F₀ E]
      [Module.Finite F₀ E] [IsPurelyInseparable F₀ E],
      Module.finrank F₀ E = m →
      (∃ d : ℕ, Module.finrank F₀ E = p ^ d) ∧
        ∀ x : E, x ^ (Module.finrank F₀ E) ∈ Set.range (algebraMap F₀ E) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro F₀ _ _ _ _ _ hm
    by_cases hm1 : m = 1
    · refine ⟨⟨0, by rw [hm, hm1, pow_zero]⟩, fun x => ?_⟩
      rw [hm, hm1, pow_one]
      have htop : (⊥ : IntermediateField F₀ E).toSubmodule = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        change Module.finrank F₀ (⊥ : IntermediateField F₀ E) = Module.finrank F₀ E
        rw [IntermediateField.finrank_bot, hm, hm1]
      have hx : x ∈ (⊥ : IntermediateField F₀ E) := by
        change x ∈ (⊥ : IntermediateField F₀ E).toSubmodule
        rw [htop]; trivial
      exact hx
    · have hm_pos : 0 < m := hm ▸ Module.finrank_pos
      have hm_gt1 : 1 < m := by omega
      have hex : ∃ y : E, y ∉ Set.range (algebraMap F₀ E) := by
        by_contra hall
        push Not at hall
        let e : F₀ ≃ₐ[F₀] E := AlgEquiv.ofBijective (Algebra.ofId F₀ E)
          ⟨(algebraMap F₀ E).injective, hall⟩
        have h1 : Module.finrank F₀ E = 1 := by
          rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]
        omega
      obtain ⟨y₀, hy₀⟩ := hex
      have hpow : ∃ n : ℕ, y₀ ^ (p ^ n) ∈ Set.range (algebraMap F₀ E) :=
        (isPurelyInseparable_iff_pow_mem F₀ p).mp ‹IsPurelyInseparable F₀ E› y₀
      let n := Nat.find hpow
      have hn_mem : y₀ ^ (p ^ n) ∈ Set.range (algebraMap F₀ E) := Nat.find_spec hpow
      have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
        rw [hn0, pow_zero, pow_one] at hn_mem
        exact hy₀ hn_mem
      set y : E := y₀ ^ (p ^ (n - 1))
      have hy_not : y ∉ Set.range (algebraMap F₀ E) :=
        Nat.find_min hpow (Nat.sub_lt hn_pos one_pos)
      have hy_p : y ^ p ∈ Set.range (algebraMap F₀ E) := by
        have : y ^ p = y₀ ^ (p ^ n) := by
          dsimp [y]
          rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hn_pos]
        rwa [this]
      obtain ⟨c, hc⟩ := hy_p
      have hy_int : IsIntegral F₀ y := Algebra.IsIntegral.isIntegral y
      have hmp_deg : (minpoly F₀ y).natDegree = p := by
        have hdvd : minpoly F₀ y ∣ Polynomial.X ^ p - Polynomial.C c :=
          minpoly.dvd F₀ y (by simp [hc])
        have hdvdE : (minpoly F₀ y).map (algebraMap F₀ E) ∣ (Polynomial.X - Polynomial.C y) ^ p := by
          have hmap := Polynomial.map_dvd (algebraMap F₀ E) hdvd
          simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_C, hc, sub_pow_char] using hmap
        obtain ⟨k, hk_le, hassoc⟩ :=
          (dvd_prime_pow (Polynomial.prime_X_sub_C y) p).mp hdvdE
        obtain ⟨u, hu⟩ := hassoc
        have hmon_mp : ((minpoly F₀ y).map (algebraMap F₀ E)).Monic :=
          (minpoly.monic hy_int).map (algebraMap F₀ E)
        have hmon_pow : ((Polynomial.X - Polynomial.C y) ^ k).Monic :=
          (Polynomial.monic_X_sub_C y).pow k
        have hu_one : (u : Polynomial E) = 1 := by
          have hlc_prod := congrArg Polynomial.leadingCoeff hu
          rw [Polynomial.leadingCoeff_mul, hmon_mp.leadingCoeff, one_mul, hmon_pow.leadingCoeff] at hlc_prod
          obtain ⟨cu, _, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
          rw [← hcu, Polynomial.leadingCoeff_C] at hlc_prod
          rw [← hcu, hlc_prod, map_one]
        have hmap_eq : (minpoly F₀ y).map (algebraMap F₀ E) = (Polynomial.X - Polynomial.C y) ^ k := by
          rw [← hu, hu_one, mul_one]
        have hdeg_eq : (minpoly F₀ y).natDegree = k := by
          rw [← Polynomial.natDegree_map (algebraMap F₀ E), hmap_eq,
            (Polynomial.monic_X_sub_C y).natDegree_pow k, Polynomial.natDegree_X_sub_C, mul_one]
        have hk_pos : 1 ≤ k := by
          rw [← hdeg_eq]
          exact minpoly.natDegree_pos hy_int
        by_contra hkp
        have hk_ne_p : k ≠ p := by rwa [← hdeg_eq]
        have hk_lt : k < p := lt_of_le_of_ne hk_le hk_ne_p
        have hcoeff := congrArg (fun q : Polynomial E => q.coeff (k - 1)) hmap_eq
        rw [Polynomial.coeff_map, coeff_pred_X_sub_C_pow y k hk_pos] at hcoeff
        have hk_ne : (k : F₀) ≠ 0 := by
          intro h0
          rw [CharP.cast_eq_zero_iff F₀ p] at h0
          have hle : p ≤ k := Nat.le_of_dvd hk_pos h0
          omega
        refine hy_not ⟨-((minpoly F₀ y).coeff (k - 1)) / (k : F₀), ?_⟩
        have hke : (k : E) ≠ 0 := by
          rw [← map_natCast (algebraMap F₀ E)]
          exact (map_ne_zero_iff _ (algebraMap F₀ E).injective).mpr hk_ne
        rw [map_div₀, map_neg, map_natCast]
        apply (div_eq_iff hke).mpr
        rw [hcoeff]
        ring
      let F₁ := IntermediateField.adjoin F₀ ({y} : Set E)
      have hF₁_fin : Module.finrank F₀ F₁ = p := by
        rw [IntermediateField.adjoin.finrank hy_int, hmp_deg]
      have : Module.Finite F₁ E := Module.Finite.of_restrictScalars_finite F₀ F₁ E
      have hpi_F₁ : IsPurelyInseparable F₁ E := by
        rw [isPurelyInseparable_iff_pow_mem F₁ p]
        intro z
        obtain ⟨m₀, a, ha⟩ := (isPurelyInseparable_iff_pow_mem F₀ p).mp ‹IsPurelyInseparable F₀ E› z
        exact ⟨m₀, algebraMap F₀ F₁ a, by rw [← IsScalarTower.algebraMap_apply, ha]⟩
      have hmul : Module.finrank F₀ F₁ * Module.finrank F₁ E = Module.finrank F₀ E :=
        Module.finrank_mul_finrank F₀ F₁ E
      rw [hF₁_fin, hm] at hmul
      have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
      have hlt : Module.finrank F₁ E < m := by
        nlinarith [Module.finrank_pos (R := F₁) (M := E)]
      have hchar_F₁ : CharP F₁ p := charP_of_injective_algebraMap (algebraMap F₀ F₁).injective p
      obtain ⟨⟨d', hd'⟩, hpow_F₁⟩ := ih (Module.finrank F₁ E) hlt F₁ rfl
      refine ⟨⟨d' + 1, by rw [hm, ← hmul, hd', pow_succ']⟩, fun x => ?_⟩
      have hw_mem := hpow_F₁ x
      obtain ⟨w, hw⟩ := hw_mem
      have hw_alg : w.1 ∈ Algebra.adjoin F₀ ({y} : Set E) := by
        rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
          (Algebra.IsAlgebraic.isAlgebraic y)]
        exact w.2
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hw_alg
      obtain ⟨q, hq⟩ := hw_alg
      have hxp : x ^ m = (x ^ Module.finrank F₁ E) ^ p := by
        rw [← pow_mul, mul_comm, hmul]
      rw [hm, hxp, ← hw]
      have hq' : Polynomial.aeval y q = w.1 := hq
      change (w.1) ^ p ∈ Set.range (algebraMap F₀ E)
      rw [← hq', aeval_pow_char p y q, ← hc]
      refine ⟨(q.map (frobenius F₀ p)).eval c, ?_⟩
      have hev := Polynomial.hom_eval₂ (q.map (frobenius F₀ p))
        (RingHom.id F₀) (algebraMap F₀ E) c
      rw [RingHom.comp_id] at hev
      rw [Polynomial.aeval_def]
      exact hev

lemma finrank_and_pow_mem_of_isPurelyInseparable (p : ℕ) [Fact p.Prime]
    {F E : Type} [Field F] [Field E] [Algebra F E] [CharP F p] [CharP E p]
    [Module.Finite F E] [IsPurelyInseparable F E] :
    (∃ d : ℕ, Module.finrank F E = p ^ d) ∧
      ∀ x : E, x ^ (Module.finrank F E) ∈ Set.range (algebraMap F E) :=
  finrank_and_pow_mem_aux p (Module.finrank F E) F rfl

end PureInsepHelper

section P2Theory

abbrev P2Poly (k : Type*) [CommRing k] := MvPolynomial (Fin 2) k

/-- The `k`-algebra endomorphism of `k[X_0, X_1]` sending `X_i ↦ X_i ^ (p ^ n)`. -/
noncomputable def frobXPoly (p : ℕ) (k : Type*) [Field k] (n : ℕ) :
    P2Poly k →ₐ[k] P2Poly k :=
  MvPolynomial.aeval (fun i => (MvPolynomial.X i) ^ (p ^ n))

lemma frobXPoly_C (p : ℕ) (k : Type*) [Field k] (n : ℕ) (c : k) :
    frobXPoly p k n (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [frobXPoly]

lemma frobXPoly_X (p : ℕ) (k : Type*) [Field k] (n : ℕ) (i : Fin 2) :
    frobXPoly p k n (MvPolynomial.X i) = (MvPolynomial.X i) ^ (p ^ n) := by
  simp [frobXPoly]

lemma frobXPoly_monomial (p : ℕ) (k : Type*) [Field k] (n : ℕ) (d : Fin 2 →₀ ℕ) (c : k) :
    frobXPoly p k n (MvPolynomial.monomial d c) =
      MvPolynomial.monomial ((p ^ n) • d) c := by
  rw [frobXPoly, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Finsupp.prod_fintype _ _ (fun _ => by simp)]
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← pow_mul]

lemma frobXPoly_injective (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] (n : ℕ) :
    Function.Injective (frobXPoly p k n) := by
  have hq : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  intro f g hfg
  ext d
  have hcoeff := congrArg (MvPolynomial.coeff ((p ^ n) • d)) hfg
  have hcalc : ∀ h : P2Poly k,
      (frobXPoly p k n h).coeff ((p ^ n) • d) = h.coeff d := by
    intro h
    induction h using MvPolynomial.induction_on' with
    | add a b iha ihb => simp [iha, ihb]
    | monomial e a =>
      rw [frobXPoly_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hinj : (p ^ n) • e = (p ^ n) • d ↔ e = d := by
        constructor
        · intro he
          ext i
          have := congrArg (fun s : Fin 2 →₀ ℕ => s i) he
          simpa [smul_eq_mul] using Nat.eq_of_mul_eq_mul_left hq this
        · intro he; rw [he]
      simp [hinj]
  rwa [hcalc f, hcalc g] at hcoeff

private lemma isFractionRing_lift_algebraMap {A K L : Type*} [CommRing A] [IsDomain A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] (g : A →+* L) (hg : Function.Injective g) (x : A) :
    IsFractionRing.lift hg (algebraMap A K x) = g x := by
  dsimp [IsFractionRing.lift]
  rw [IsLocalization.lift_eq]

private lemma isFractionRing_liftAlgHom_algebraMap {R A K L : Type*} [CommRing R]
    [CommRing A] [IsDomain A] [Field K] [Field L] [Algebra R A] [Algebra R K] [Algebra R L]
    [Algebra A K] [IsScalarTower R A K] [IsFractionRing A K]
    (g : A →ₐ[R] L) (hg : Function.Injective g) (x : A) :
    IsFractionRing.liftAlgHom hg (algebraMap A K x) = g x :=
  isFractionRing_lift_algebraMap g.toRingHom hg x

/-- Lifting `frobXPoly` to a `k`-algebra endomorphism of `k(X_0, X_1)`. -/
noncomputable def frobXField (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] (n : ℕ) :
    P2FunctionField k →ₐ[k] P2FunctionField k :=
  IsFractionRing.liftAlgHom
    (g := (IsScalarTower.toAlgHom k (P2Poly k) (P2FunctionField k)).comp (frobXPoly p k n))
    (fun _ _ h => (frobXPoly_injective p k n)
      ((IsFractionRing.injective (P2Poly k) (P2FunctionField k)) h))

lemma frobXField_algebraMap (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] (n : ℕ) (f : P2Poly k) :
    frobXField p k n (algebraMap (P2Poly k) (P2FunctionField k) f) =
      algebraMap (P2Poly k) (P2FunctionField k) (frobXPoly p k n f) :=
  isFractionRing_liftAlgHom_algebraMap _ _ f

/-- Coefficient twist automorphism on `k[X_0, X_1]` via `(frobPowEquiv p k hk n).symm`. -/
noncomputable def twistInvPoly (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (hk : Finite k ∨ IsAlgClosed k) (n : ℕ) : P2Poly k ≃+* P2Poly k :=
  MvPolynomial.mapEquiv (Fin 2) (frobPowEquiv p k hk n).symm

private noncomputable def twistInvFieldToF (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (hk : Finite k ∨ IsAlgClosed k) (n : ℕ) : P2FunctionField k →+* P2FunctionField k :=
  IsFractionRing.lift
    (g := (algebraMap (P2Poly k) (P2FunctionField k)).comp (twistInvPoly p k hk n).toRingHom)
    (fun _ _ h => (twistInvPoly p k hk n).injective
      ((IsFractionRing.injective (P2Poly k) (P2FunctionField k)) h))

private noncomputable def twistInvFieldInvF (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (hk : Finite k ∨ IsAlgClosed k) (n : ℕ) : P2FunctionField k →+* P2FunctionField k :=
  IsFractionRing.lift
    (g := (algebraMap (P2Poly k) (P2FunctionField k)).comp (twistInvPoly p k hk n).symm.toRingHom)
    (fun _ _ h => (twistInvPoly p k hk n).symm.injective
      ((IsFractionRing.injective (P2Poly k) (P2FunctionField k)) h))

/-- Coefficient twist automorphism on `k(X_0, X_1)`. -/
noncomputable def twistInvField (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (hk : Finite k ∨ IsAlgClosed k) (n : ℕ) : P2FunctionField k ≃+* P2FunctionField k := by
  let toF := twistInvFieldToF p k hk n
  let invF := twistInvFieldInvF p k hk n
  have hto : ∀ f : P2Poly k, toF (algebraMap (P2Poly k) (P2FunctionField k) f) =
      algebraMap (P2Poly k) (P2FunctionField k) (twistInvPoly p k hk n f) :=
    fun f => isFractionRing_lift_algebraMap _ _ f
  have hinv : ∀ f : P2Poly k, invF (algebraMap (P2Poly k) (P2FunctionField k) f) =
      algebraMap (P2Poly k) (P2FunctionField k) ((twistInvPoly p k hk n).symm f) :=
    fun f => isFractionRing_lift_algebraMap _ _ f
  have hleft : invF.comp toF = RingHom.id (P2FunctionField k) := by
    apply IsFractionRing.ringHom_ext (A := P2Poly k)
    intro f
    simp [hto, hinv]
  have hright : toF.comp invF = RingHom.id (P2FunctionField k) := by
    apply IsFractionRing.ringHom_ext (A := P2Poly k)
    intro f
    simp [hto, hinv]
  exact
    { toFun := toF
      invFun := invF
      left_inv := RingHom.congr_fun hleft
      right_inv := RingHom.congr_fun hright
      map_mul' := toF.map_mul
      map_add' := toF.map_add }

lemma twistInvField_algebraMap (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (hk : Finite k ∨ IsAlgClosed k) (n : ℕ) (f : P2Poly k) :
    twistInvField p k hk n (algebraMap (P2Poly k) (P2FunctionField k) f) =
      algebraMap (P2Poly k) (P2FunctionField k) (twistInvPoly p k hk n f) := by
  change twistInvFieldToF p k hk n (algebraMap (P2Poly k) (P2FunctionField k) f) = _
  exact isFractionRing_lift_algebraMap _ _ f

lemma frobXPoly_eq_twistInv_pow (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (hk : Finite k ∨ IsAlgClosed k) (n : ℕ) (f : P2Poly k) :
    frobXPoly p k n f = (twistInvPoly p k hk n f) ^ (p ^ n) := by
  have h : (frobXPoly p k n).toRingHom =
      (powPrimeHom (P2Poly k) p n).comp (twistInvPoly p k hk n).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        frobXPoly_C, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, twistInvPoly,
        MvPolynomial.mapEquiv_apply, MvPolynomial.map_C, powPrimeHom_apply, ← map_pow,
        frobPowEquiv_symm_apply_pow]
    · intro i
      simp [frobXPoly_X, twistInvPoly, powPrimeHom_apply]
  have h1 := RingHom.congr_fun h f
  simpa [powPrimeHom_apply] using h1

lemma twistInvPoly_pow_eq_frobX (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (hk : Finite k ∨ IsAlgClosed k) (n : ℕ) (f : P2Poly k) :
    twistInvPoly p k hk n (f ^ (p ^ n)) = frobXPoly p k n f := by
  have h : (twistInvPoly p k hk n).toRingHom.comp (powPrimeHom (P2Poly k) p n) =
      (frobXPoly p k n).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        frobXPoly_C, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, twistInvPoly,
        powPrimeHom_apply, ← map_pow, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C,
        frobPowEquiv_symm_apply_pow]
    · intro i
      simp [frobXPoly_X, twistInvPoly, powPrimeHom_apply]
  have h1 := RingHom.congr_fun h f
  simpa [powPrimeHom_apply] using h1

lemma frobXField_eq_twistInv_pow (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (hk : Finite k ∨ IsAlgClosed k) (n : ℕ) (z : P2FunctionField k) :
    frobXField p k n z = (twistInvField p k hk n z) ^ (p ^ n) := by
  have hchar : CharP (P2FunctionField k) p :=
    charP_of_injective_algebraMap (algebraMap k (P2FunctionField k)).injective p
  have h : (frobXField p k n).toRingHom =
      (powPrimeHom (P2FunctionField k) p n).comp (twistInvField p k hk n).toRingHom := by
    apply IsFractionRing.ringHom_ext (A := P2Poly k)
    intro f
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      frobXField_algebraMap, twistInvField_algebraMap, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, powPrimeHom_apply]
    rw [frobXPoly_eq_twistInv_pow p k hk n, map_pow]
  have h1 := RingHom.congr_fun h z
  simpa [powPrimeHom_apply] using h1

lemma twistInvField_pow_eq_frobX (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (hk : Finite k ∨ IsAlgClosed k) (n : ℕ) (z : P2FunctionField k) :
    twistInvField p k hk n (z ^ (p ^ n)) = frobXField p k n z := by
  have hchar : CharP (P2FunctionField k) p :=
    charP_of_injective_algebraMap (algebraMap k (P2FunctionField k)).injective p
  have h : (twistInvField p k hk n).toRingHom.comp (powPrimeHom (P2FunctionField k) p n) =
      (frobXField p k n).toRingHom := by
    apply IsFractionRing.ringHom_ext (A := P2Poly k)
    intro f
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      frobXField_algebraMap, twistInvField_algebraMap, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, powPrimeHom_apply, ← map_pow]
    congr 1
    exact twistInvPoly_pow_eq_frobX p k hk n f
  have h1 := RingHom.congr_fun h z
  simpa [powPrimeHom_apply] using h1

lemma frobXField_finrank (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (hk : Finite k ∨ IsAlgClosed k) (n : ℕ) :
    Module.finrank (frobXField p k n).toRingHom.fieldRange (P2FunctionField k) = p ^ (2 * n) := by
  classical
  let q := p ^ n
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos n
  let F₀ := (frobXField p k n).toRingHom.fieldRange
  let B : Fin q × Fin q → P2FunctionField k := fun ij =>
    algebraMap (P2Poly k) (P2FunctionField k)
      ((MvPolynomial.X 0) ^ (ij.1 : ℕ) * (MvPolynomial.X 1) ^ (ij.2 : ℕ))
  have hsmul : ∀ (a : F₀) (x : P2FunctionField k), a • x = (a : P2FunctionField k) * x := fun _ _ => rfl
  have hli : LinearIndependent F₀ B := by
    rw [linearIndependent_iff']
    intro s c hsum ij hij
    have hpre : ∀ p0 : Fin q × Fin q, ∃ u : P2FunctionField k, frobXField p k n u = (c p0 : P2FunctionField k) :=
      fun p0 => (c p0).2
    choose u_of hu_of using hpre
    choose num den hden hfrac using fun p0 : Fin q × Fin q =>
      IsFractionRing.div_surjective (A := P2Poly k) (u_of p0)
    let D : P2Poly k := ∏ p0 ∈ s, den p0
    have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p0 _ => mem_nonZeroDivisors_iff_ne_zero.mp (hden p0))
    have hmul0 : frobXField p k n (algebraMap (P2Poly k) (P2FunctionField k) D) *
        (∑ p0 ∈ s, c p0 • B p0) = 0 := by
      rw [hsum, mul_zero]
    rw [Finset.mul_sum] at hmul0
    have hpoly_eq : (∑ p0 ∈ s, frobXField p k n (algebraMap (P2Poly k) (P2FunctionField k)
        (num p0 * ∏ r ∈ s.erase p0, den r)) * B p0) = 0 := by
      rw [← hmul0]
      refine Finset.sum_congr rfl (fun p0 hp0 => ?_)
      rw [hsmul, ← hu_of p0, ← mul_assoc, ← map_mul, ← hfrac p0]
      congr 2
      have hD_split : D = den p0 * ∏ r ∈ s.erase p0, den r :=
        (Finset.mul_prod_erase s den hp0).symm
      rw [hD_split, map_mul]
      have hden0 : algebraMap (P2Poly k) (P2FunctionField k) (den p0) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
          (mem_nonZeroDivisors_iff_ne_zero.mp (hden p0))
      rw [map_mul]
      field_simp [hden0]
    let Psum : P2Poly k := ∑ p0 ∈ s,
      frobXPoly p k n (num p0 * ∏ r ∈ s.erase p0, den r) *
        ((MvPolynomial.X 0) ^ (p0.1 : ℕ) * (MvPolynomial.X 1) ^ (p0.2 : ℕ))
    have hPsum0 : Psum = 0 := by
      apply IsFractionRing.injective (P2Poly k) (P2FunctionField k)
      rw [map_zero, ← hpoly_eq]
      dsimp [Psum, B]
      simp [map_sum, map_mul, frobXField_algebraMap]
    have hcoeff_single : ∀ (P : P2Poly k) (a b : ℕ) (u v : Fin q),
        (frobXPoly p k n P * ((MvPolynomial.X 0) ^ (u : ℕ) * (MvPolynomial.X 1) ^ (v : ℕ))).coeff
          (Finsupp.single 0 (q * a + u) + Finsupp.single 1 (q * b + v)) =
          P.coeff (Finsupp.single 0 a + Finsupp.single 1 b) := by
      intro P a b u v
      induction P using MvPolynomial.induction_on' with
      | add f g ihf ihg =>
        simp only [map_add, add_mul, MvPolynomial.coeff_add, ihf, ihg]
      | monomial d r =>
        rw [frobXPoly_monomial]
        have hmon_prod : MvPolynomial.monomial (q • d) r *
            ((MvPolynomial.X 0 : P2Poly k) ^ (u : ℕ) * (MvPolynomial.X 1) ^ (v : ℕ)) =
            MvPolynomial.monomial (q • d + Finsupp.single 0 (u : ℕ) + Finsupp.single 1 (v : ℕ)) r := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, mul_one, mul_one, add_assoc]
        rw [hmon_prod, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        have heq_iff : q • d + Finsupp.single 0 (u : ℕ) + Finsupp.single 1 (v : ℕ) =
            Finsupp.single 0 (q * a + u) + Finsupp.single 1 (q * b + v) ↔
            d = Finsupp.single 0 a + Finsupp.single 1 b := by
          constructor
          · intro heq
            ext t
            fin_cases t
            · have h0 := Finsupp.ext_iff.mp heq 0
              simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply,
                smul_eq_mul, Finsupp.single_apply] at h0
              norm_num at h0
              have hd0 : d 0 = a := h0.resolve_right hq.ne'
              simp [hd0]
            · have h1 := Finsupp.ext_iff.mp heq 1
              simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply,
                smul_eq_mul, Finsupp.single_apply] at h1
              norm_num at h1
              have hd1 : d 1 = b := h1.resolve_right hq.ne'
              simp [hd1]
          · intro heq
            rw [heq]
            ext t
            fin_cases t <;> simp [smul_eq_mul]
        simp only [heq_iff]
    have hcoeff_other : ∀ (P : P2Poly k) (a b : ℕ) (u v u' v' : Fin q),
        (u, v) ≠ (u', v') →
        (frobXPoly p k n P * ((MvPolynomial.X 0) ^ (u : ℕ) * (MvPolynomial.X 1) ^ (v : ℕ))).coeff
          (Finsupp.single 0 (q * a + u') + Finsupp.single 1 (q * b + v')) = 0 := by
      intro P a b u v u' v' hne
      induction P using MvPolynomial.induction_on' with
      | add f g ihf ihg =>
        simp only [map_add, add_mul, MvPolynomial.coeff_add, ihf, ihg, add_zero]
      | monomial d r =>
        rw [frobXPoly_monomial]
        have hmon_prod : MvPolynomial.monomial (q • d) r *
            ((MvPolynomial.X 0 : P2Poly k) ^ (u : ℕ) * (MvPolynomial.X 1) ^ (v : ℕ)) =
            MvPolynomial.monomial (q • d + Finsupp.single 0 (u : ℕ) + Finsupp.single 1 (v : ℕ)) r := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, mul_one, mul_one, add_assoc]
        rw [hmon_prod, MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exfalso; apply hne
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply,
            smul_eq_mul, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
          have hm0 := congrArg (· % q) h0
          have hm1 := congrArg (· % q) h1
          simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt v.isLt,
            Nat.mod_eq_of_lt u'.isLt, Nat.mod_eq_of_lt v'.isLt] at hm0 hm1
          exact Prod.ext (Fin.ext hm0) (Fin.ext hm1)
        · rfl
    have hnum0 : num ij = 0 := by
      have hprod_ne : (∏ r ∈ s.erase ij, den r) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun r _ => mem_nonZeroDivisors_iff_ne_zero.mp (hden r))
      suffices hsuff : num ij * ∏ r ∈ s.erase ij, den r = 0 from
        (mul_eq_zero.mp hsuff).resolve_right hprod_ne
      ext d
      have hd0 := congrArg (fun f : P2Poly k =>
        f.coeff (Finsupp.single 0 (q * d 0 + ij.1) + Finsupp.single 1 (q * d 1 + ij.2))) hPsum0
      rw [MvPolynomial.coeff_zero] at hd0
      dsimp [Psum] at hd0
      rw [MvPolynomial.coeff_sum] at hd0
      rw [Finset.sum_eq_single ij] at hd0
      · rw [hcoeff_single] at hd0
        have hdeq : Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) = d := by
          ext t; fin_cases t <;> simp
        rwa [hdeq] at hd0
      · intro r _ hrne
        exact hcoeff_other _ (d 0) (d 1) r.1 r.2 ij.1 ij.2 hrne
      · intro hnot; exact absurd hij hnot
    apply Subtype.ext
    rw [← hu_of ij, ← hfrac ij, hnum0, map_zero, zero_div, map_zero, Subfield.coe_zero]
  have hsp : ⊤ ≤ Submodule.span F₀ (Set.range B) := by
    intro z _
    obtain ⟨P, Q, hQ, hz⟩ := IsFractionRing.div_surjective (A := P2Poly k) z
    have hQpoly0 : Q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hQ
    let Q₀ : P2Poly k := (twistInvPoly p k hk n).symm Q
    have hQ₀_pow : frobXPoly p k n Q₀ = Q ^ q := by
      rw [frobXPoly_eq_twistInv_pow p k hk n]
      dsimp [Q₀]
      rw [RingEquiv.apply_symm_apply]
    let cQ : F₀ := ⟨(frobXField p k n (algebraMap (P2Poly k) (P2FunctionField k) Q₀))⁻¹,
      Subfield.inv_mem _ ⟨_, rfl⟩⟩
    have hQ_eq : z = cQ • algebraMap (P2Poly k) (P2FunctionField k) (P * Q ^ (q - 1)) := by
      rw [hsmul]
      dsimp [cQ]
      rw [frobXField_algebraMap, hQ₀_pow, map_pow, inv_mul_eq_div, ← hz, map_mul, map_pow]
      have hQ0 : algebraMap (P2Poly k) (P2FunctionField k) Q ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQpoly0
      rw [div_eq_div_iff hQ0 (pow_ne_zero q hQ0)]
      have hq_pow : (algebraMap (P2Poly k) (P2FunctionField k) Q) ^ q =
          algebraMap (P2Poly k) (P2FunctionField k) Q *
            (algebraMap (P2Poly k) (P2FunctionField k) Q) ^ (q - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hq]
      rw [hq_pow]
      ring
    rw [hQ_eq]
    refine Submodule.smul_mem _ _ ?_
    have hpoly_sp : ∀ R : P2Poly k,
        algebraMap (P2Poly k) (P2FunctionField k) R ∈ Submodule.span F₀ (Set.range B) := by
      intro R
      induction R using MvPolynomial.induction_on' with
      | add a b iha ihb =>
        rw [map_add]
        exact Submodule.add_mem _ iha ihb
      | monomial d r =>
        let d' : Fin 2 →₀ ℕ := Finsupp.single 0 (d 0 / q) + Finsupp.single 1 (d 1 / q)
        let u : Fin q := ⟨d 0 % q, Nat.mod_lt _ hq⟩
        let v : Fin q := ⟨d 1 % q, Nat.mod_lt _ hq⟩
        have hmon_eq : MvPolynomial.monomial d r =
            frobXPoly p k n (MvPolynomial.monomial d' r) *
              ((MvPolynomial.X 0) ^ (u : ℕ) * (MvPolynomial.X 1) ^ (v : ℕ)) := by
          rw [frobXPoly_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, mul_one, mul_one]
          refine congrArg (fun e => MvPolynomial.monomial e r) ?_
          ext t
          fin_cases t
          · simp [d', u, q, smul_eq_mul, Nat.div_add_mod]
          · simp [d', v, q, smul_eq_mul, Nat.div_add_mod]
        rw [hmon_eq, map_mul, ← frobXField_algebraMap]
        let cf : F₀ := ⟨frobXField p k n (algebraMap (P2Poly k) (P2FunctionField k) (MvPolynomial.monomial d' r)),
          ⟨_, rfl⟩⟩
        change (cf : P2FunctionField k) * B (u, v) ∈ Submodule.span F₀ (Set.range B)
        rw [← hsmul cf]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(u, v), rfl⟩)
    exact hpoly_sp _
  let bas : Module.Basis (Fin q × Fin q) F₀ (P2FunctionField k) := Module.Basis.mk hli hsp
  rw [Module.finrank_eq_card_basis bas, Fintype.card_prod, Fintype.card_fin]
  simp only [q, ← pow_add, two_mul]

end P2Theory

section MainReduction

private lemma finite_and_finrank_of_ringEquiv
    {F₁ E₁ F₂ E₂ : Type*} [Field F₁] [Field E₁] [Field F₂] [Field E₂]
    [Algebra F₁ E₁] [Algebra F₂ E₂] [Module.Finite F₁ E₁]
    (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂)
    (hcompat : ∀ (c : F₁) (x : E₁), eE (c • x) = eF c • eE x) :
    Module.Finite F₂ E₂ ∧ Module.finrank F₁ E₁ = Module.finrank F₂ E₂ := by
  have hbas := Module.finBasis F₁ E₁
  have hli : LinearIndependent F₂ (fun i => eE (hbas i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc' : ∑ j, (eF.symm (c j)) • hbas j = 0 := by
      apply eE.injective
      rw [map_zero, map_sum, ← hc]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hcompat, eF.apply_symm_apply]
    exact (RingEquiv.map_eq_zero_iff eF.symm).mp
      (Fintype.linearIndependent_iff.mp hbas.linearIndependent _ hc' i)
  have hsp : ⊤ ≤ Submodule.span F₂ (Set.range (fun i => eE (hbas i))) := by
    intro y _
    obtain ⟨x, rfl⟩ : ∃ x, eE x = y := ⟨eE.symm y, eE.apply_symm_apply y⟩
    have hx : x ∈ Submodule.span F₁ (Set.range hbas) := by rw [hbas.span_eq]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
    obtain ⟨c, rfl⟩ := hx
    refine ⟨fun i => eF (c i), ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => (hcompat (c i) (hbas i)).symm)
  let bas2 := Module.Basis.mk hli hsp
  exact ⟨Module.Finite.of_basis bas2, by
    rw [Module.finrank_eq_card_basis hbas, Module.finrank_eq_card_basis bas2]⟩

private lemma phi_to_psi_step1 (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (hk : Finite k ∨ IsAlgClosed k)
    (K : Type) [Field K] [Algebra k K] [CharP K p]
    (φ : PurelyInsepDomMap k K (P2FunctionField k)) :
    ∃ (n : ℕ) (ψ_comap : K →ₐ[k] P2FunctionField k),
      φ.deg = p ^ n ∧
      ψ_comap.comp φ.comap = frobXField p k n ∧
      (∀ (h : (frobXField p k n).toRingHom.fieldRange ≤ ψ_comap.toRingHom.fieldRange),
         letI : Algebra (frobXField p k n).toRingHom.fieldRange ψ_comap.toRingHom.fieldRange :=
           (Subring.inclusion h).toAlgebra
         Module.finrank (frobXField p k n).toRingHom.fieldRange ψ_comap.toRingHom.fieldRange =
           p ^ n) := by
  have hchar_P2 : CharP (P2FunctionField k) p :=
    charP_of_injective_algebraMap (algebraMap k (P2FunctionField k)).injective p
  letI : Algebra (P2FunctionField k) K := φ.comap.toRingHom.toAlgebra
  have hfin_phi : Module.Finite (P2FunctionField k) K := φ.finite
  have hpi_phi : IsPurelyInseparable (P2FunctionField k) K := φ.purelyInsep
  obtain ⟨⟨n, hn⟩, hpow_mem⟩ :=
    finrank_and_pow_mem_of_isPurelyInseparable p (F := P2FunctionField k) (E := K)
  have hpow_n : ∀ x : K, ∃ z : P2FunctionField k, φ.comap z = x ^ (p ^ n) := by
    intro x
    obtain ⟨z, hz⟩ := hpow_mem x
    change φ.comap z = x ^ Module.finrank (P2FunctionField k) K at hz
    exact ⟨z, by simpa [hn] using hz⟩
  choose z_of hz_of using hpow_n
  have hz_uniq : ∀ x z, φ.comap z = x ^ (p ^ n) → z = z_of x := by
    intro x z hz
    exact φ.comap.injective (hz.trans (hz_of x).symm)
  let ψ_fun : K → P2FunctionField k := fun x => twistInvField p k hk n (z_of x)
  have hψ_one : ψ_fun 1 = 1 := by
    have hz1 : z_of 1 = 1 := (hz_uniq 1 1 (by simp)).symm
    dsimp [ψ_fun]; rw [hz1, map_one]
  have hψ_mul : ∀ x y : K, ψ_fun (x * y) = ψ_fun x * ψ_fun y := by
    intro x y
    have hzm : z_of (x * y) = z_of x * z_of y :=
      (hz_uniq (x * y) (z_of x * z_of y) (by rw [map_mul, hz_of, hz_of, mul_pow])).symm
    dsimp [ψ_fun]; rw [hzm, map_mul]
  have hψ_zero : ψ_fun 0 = 0 := by
    have hz0 : z_of 0 = 0 :=
      (hz_uniq 0 0 (by rw [map_zero, zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)])).symm
    dsimp [ψ_fun]; rw [hz0, map_zero]
  have hψ_add : ∀ x y : K, ψ_fun (x + y) = ψ_fun x + ψ_fun y := by
    intro x y
    have hpow_add : (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n) := by
      have : powPrimeHom K p n (x + y) = powPrimeHom K p n x + powPrimeHom K p n y :=
        map_add _ x y
      simpa [powPrimeHom_apply] using this
    have hza : z_of (x + y) = z_of x + z_of y :=
      (hz_uniq (x + y) (z_of x + z_of y) (by rw [map_add, hz_of, hz_of, hpow_add])).symm
    dsimp [ψ_fun]; rw [hza, map_add]
  have hψ_comm : ∀ c : k, ψ_fun (algebraMap k K c) = algebraMap k (P2FunctionField k) c := by
    intro c
    have hzc : z_of (algebraMap k K c) = algebraMap k (P2FunctionField k) (c ^ (p ^ n)) := by
      apply (hz_uniq _ _ _).symm
      rw [AlgHom.commutes, map_pow]
    dsimp [ψ_fun]
    rw [hzc, IsScalarTower.algebraMap_apply k (P2Poly k) (P2FunctionField k),
      MvPolynomial.algebraMap_eq, twistInvField_algebraMap]
    dsimp [twistInvPoly]
    rw [MvPolynomial.map_C]
    change algebraMap (P2Poly k) (P2FunctionField k)
        (MvPolynomial.C ((frobPowEquiv p k hk n).symm (c ^ (p ^ n)))) = _
    rw [frobPowEquiv_symm_apply_pow,
      IsScalarTower.algebraMap_apply k (P2Poly k) (P2FunctionField k),
      MvPolynomial.algebraMap_eq]
  let ψ_comap : K →ₐ[k] P2FunctionField k :=
    { toFun := ψ_fun
      map_one' := hψ_one
      map_mul' := hψ_mul
      map_zero' := hψ_zero
      map_add' := hψ_add
      commutes' := hψ_comm }
  have hcomp : ψ_comap.comp φ.comap = frobXField p k n := by
    apply AlgHom.coe_ringHom_injective
    apply IsFractionRing.ringHom_ext (A := P2Poly k)
    intro u
    simp only [AlgHom.coe_toRingHom, AlgHom.comp_apply]
    dsimp [ψ_comap, ψ_fun]
    have hzu : z_of (φ.comap (algebraMap (P2Poly k) (P2FunctionField k) u)) =
        (algebraMap (P2Poly k) (P2FunctionField k) u) ^ (p ^ n) :=
      (hz_uniq _ _ (map_pow φ.comap _ (p ^ n))).symm
    rw [hzu, twistInvField_pow_eq_frobX p k hk n]
  refine ⟨n, ψ_comap, hn, hcomp, fun h => ?_⟩
  let F₀ := (frobXField p k n).toRingHom.fieldRange
  let K₀ := ψ_comap.toRingHom.fieldRange
  letI : Algebra F₀ K₀ := (Subring.inclusion h).toAlgebra
  let σ₀ : P2FunctionField k ≃+* F₀ := RingEquiv.ofBijective
    ({ toFun := fun u => ⟨frobXField p k n u, ⟨u, rfl⟩⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun a b => Subtype.ext (map_mul _ a b)
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun a b => Subtype.ext (map_add _ a b) } : P2FunctionField k →+* F₀)
    ⟨fun a b hab => (frobXField p k n).injective (congrArg Subtype.val hab),
     fun ⟨_, u, hu⟩ => ⟨u, Subtype.ext hu⟩⟩
  let σK : K ≃+* K₀ := RingEquiv.ofBijective
    ({ toFun := fun x => ⟨ψ_comap x, ⟨x, rfl⟩⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun a b => Subtype.ext (map_mul _ a b)
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun a b => Subtype.ext (map_add _ a b) } : K →+* K₀)
    ⟨fun a b hab => ψ_comap.injective (congrArg Subtype.val hab),
     fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  have htr := finite_and_finrank_of_ringEquiv σ₀ σK (fun c x => by
    apply Subtype.ext
    rw [Algebra.smul_def, Algebra.smul_def]
    change ψ_comap (φ.comap c * x) = ((Subring.inclusion h (σ₀ c) : K₀).1) * (σK x : K₀).1
    rw [map_mul, ← AlgHom.comp_apply, hcomp]
    rfl)
  rw [← htr.2, hn]

/-- Given `φ : X ⤏ P^2` of degree `d`, construct `ψ : P^2 ⤏ X` of the same degree `d`. -/
lemma phi_to_psi (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (hk : Finite k ∨ IsAlgClosed k)
    (K : Type) [Field K] [Algebra k K] [CharP K p]
    (φ : PurelyInsepDomMap k K (P2FunctionField k)) :
    ∃ ψ : PurelyInsepDomMap k (P2FunctionField k) K, ψ.deg = φ.deg := by
  obtain ⟨n, ψ_comap, hdeg_phi, hcomp, hfin_F₀_K₀_fn⟩ := phi_to_psi_step1 p k hk K φ
  let F₀ := (frobXField p k n).toRingHom.fieldRange
  let K₀ := ψ_comap.toRingHom.fieldRange
  have hF₀_le_K₀ : F₀ ≤ K₀ := by
    rintro y ⟨u, rfl⟩
    exact ⟨φ.comap u, AlgHom.congr_fun hcomp u⟩
  letI : Algebra F₀ K₀ := (Subring.inclusion hF₀_le_K₀).toAlgebra
  have : IsScalarTower F₀ K₀ (P2FunctionField k) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hfin_K₀_P2 : Module.Finite K₀ (P2FunctionField k) := by
    have hr := frobXField_finrank p k hk n
    have hfin_F₀ : Module.Finite F₀ (P2FunctionField k) :=
      Module.finite_of_finrank_pos (hr ▸ pow_pos (Fact.out : p.Prime).pos (2 * n))
    exact Module.Finite.of_restrictScalars_finite F₀ K₀ (P2FunctionField k)
  have hfin_F₀_K₀ : Module.finrank F₀ K₀ = p ^ n := hfin_F₀_K₀_fn hF₀_le_K₀
  have hmul : Module.finrank F₀ K₀ * Module.finrank K₀ (P2FunctionField k) =
      Module.finrank F₀ (P2FunctionField k) := by
    have : Module.Free F₀ K₀ := Module.Free.of_divisionRing F₀ K₀
    have : Module.Free K₀ (P2FunctionField k) := Module.Free.of_divisionRing K₀ (P2FunctionField k)
    exact Module.finrank_mul_finrank F₀ K₀ (P2FunctionField k)
  rw [hfin_F₀_K₀, frobXField_finrank p k hk n] at hmul
  have hp_pow : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have h2n : p ^ (2 * n) = p ^ n * p ^ n := by rw [two_mul, pow_add]
  rw [h2n] at hmul
  have hK₀_P2_deg : Module.finrank K₀ (P2FunctionField k) = p ^ n :=
    Nat.mul_left_cancel hp_pow hmul
  let σK : K ≃+* K₀ := RingEquiv.ofBijective
    ({ toFun := fun x => ⟨ψ_comap x, ⟨x, rfl⟩⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun a b => Subtype.ext (map_mul _ a b)
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun a b => Subtype.ext (map_add _ a b) } : K →+* K₀)
    ⟨fun a b h => ψ_comap.injective (congrArg Subtype.val h),
     fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  letI alg_K_P2 : Algebra K (P2FunctionField k) := ψ_comap.toRingHom.toAlgebra
  have hPure_insep : IsPurelyInseparable K (P2FunctionField k) := by
    rw [isPurelyInseparable_iff_pow_mem K p]
    intro y
    refine ⟨n, φ.comap ((twistInvField p k hk n).symm y), ?_⟩
    change ψ_comap (φ.comap ((twistInvField p k hk n).symm y)) = y ^ (p ^ n)
    rw [← AlgHom.comp_apply, hcomp, frobXField_eq_twistInv_pow p k hk n, RingEquiv.apply_symm_apply]
  have htr_P2 := finite_and_finrank_of_ringEquiv σK.symm (RingEquiv.refl (P2FunctionField k))
    (fun c y => by
      change (c : P2FunctionField k) * y = ψ_comap (σK.symm c) * y
      congr 1
      exact (congrArg Subtype.val (σK.apply_symm_apply c)).symm)
  let ψ : PurelyInsepDomMap k (P2FunctionField k) K :=
    { comap := ψ_comap
      finite := htr_P2.1
      purelyInsep := hPure_insep }
  refine ⟨ψ, ?_⟩
  change Module.finrank K (P2FunctionField k) = φ.deg
  rw [← htr_P2.2, hK₀_P2_deg, hdeg_phi]



private lemma psi_to_phi_step1 (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (hk : Finite k ∨ IsAlgClosed k)
    (K : Type) [Field K] [Algebra k K] [CharP K p]
    (ψ : PurelyInsepDomMap k (P2FunctionField k) K) :
    ∃ (n : ℕ) (φ_comap : P2FunctionField k →ₐ[k] K),
      ψ.deg = p ^ n ∧
      ψ.comap.comp φ_comap = frobXField p k n ∧
      (∀ (h : (frobXField p k n).toRingHom.fieldRange ≤ ψ.comap.toRingHom.fieldRange),
         letI : Algebra (frobXField p k n).toRingHom.fieldRange ψ.comap.toRingHom.fieldRange :=
           (Subring.inclusion h).toAlgebra
         Module.Finite (frobXField p k n).toRingHom.fieldRange ψ.comap.toRingHom.fieldRange ∧
           Module.finrank ψ.comap.toRingHom.fieldRange (P2FunctionField k) = p ^ n) := by
  have hchar_P2 : CharP (P2FunctionField k) p :=
    charP_of_injective_algebraMap (algebraMap k (P2FunctionField k)).injective p
  letI : Algebra K (P2FunctionField k) := ψ.comap.toRingHom.toAlgebra
  have hfin_psi : Module.Finite K (P2FunctionField k) := ψ.finite
  have hpi_psi : IsPurelyInseparable K (P2FunctionField k) := ψ.purelyInsep
  obtain ⟨⟨n, hn⟩, hpow_mem⟩ :=
    finrank_and_pow_mem_of_isPurelyInseparable p (F := K) (E := P2FunctionField k)
  have hfactor : ∀ y : P2FunctionField k, ∃ x : K, ψ.comap x = frobXField p k n y := by
    intro y
    obtain ⟨x, hx⟩ := hpow_mem (twistInvField p k hk n y)
    refine ⟨x, ?_⟩
    change ψ.comap x = _ at hx
    rw [hn] at hx
    rw [frobXField_eq_twistInv_pow p k hk n, hx]
  choose x_of hx_of using hfactor
  have hx_uniq : ∀ y x, ψ.comap x = frobXField p k n y → x = x_of y := by
    intro y x hx
    exact ψ.comap.injective (hx.trans (hx_of y).symm)
  let φ_comap : P2FunctionField k →ₐ[k] K :=
    { toFun := x_of
      map_one' := (hx_uniq 1 1 (by simp)).symm
      map_mul' := fun y₁ y₂ =>
        (hx_uniq (y₁ * y₂) (x_of y₁ * x_of y₂) (by rw [map_mul, hx_of, hx_of, map_mul])).symm
      map_zero' := (hx_uniq 0 0 (by simp)).symm
      map_add' := fun y₁ y₂ =>
        (hx_uniq (y₁ + y₂) (x_of y₁ + x_of y₂) (by rw [map_add, hx_of, hx_of, map_add])).symm
      commutes' := fun c =>
        (hx_uniq (algebraMap k _ c) (algebraMap k K c) (by rw [AlgHom.commutes, AlgHom.commutes])).symm }
  have hcomp : ψ.comap.comp φ_comap = frobXField p k n := AlgHom.ext hx_of
  refine ⟨n, φ_comap, hn, hcomp, fun hF₀_le_K₀ => ?_⟩
  let F₀ := (frobXField p k n).toRingHom.fieldRange
  let K₀ := ψ.comap.toRingHom.fieldRange
  letI : Algebra F₀ K₀ := (Subring.inclusion hF₀_le_K₀).toAlgebra
  have : IsScalarTower F₀ K₀ (P2FunctionField k) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.Finite F₀ (P2FunctionField k) :=
    Module.finite_of_finrank_pos
      ((frobXField_finrank p k hk n) ▸ pow_pos (Fact.out : p.Prime).pos (2 * n))
  have : IsNoetherian F₀ (P2FunctionField k) := inferInstance
  have hfin_F₀_K₀ : Module.Finite F₀ K₀ :=
    Module.Finite.of_injective
      (IsScalarTower.toAlgHom F₀ K₀ (P2FunctionField k)).toLinearMap Subtype.coe_injective
  let σK : K ≃+* K₀ := RingEquiv.ofBijective
    ({ toFun := fun x => ⟨ψ.comap x, ⟨x, rfl⟩⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun a b => Subtype.ext (map_mul _ a b)
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun a b => Subtype.ext (map_add _ a b) } : K →+* K₀)
    ⟨fun a b h => ψ.comap.injective (congrArg Subtype.val h),
     fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  have htr := finite_and_finrank_of_ringEquiv σK (RingEquiv.refl (P2FunctionField k))
    (fun c y => rfl)
  exact ⟨hfin_F₀_K₀, by rw [← htr.2, hn]⟩

/-- Given `ψ : P^2 ⤏ X` of degree `d`, construct `φ : X ⤏ P^2` of the same degree `d`. -/
lemma psi_to_phi (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (hk : Finite k ∨ IsAlgClosed k)
    (K : Type) [Field K] [Algebra k K] [CharP K p]
    (ψ : PurelyInsepDomMap k (P2FunctionField k) K) :
    ∃ φ : PurelyInsepDomMap k K (P2FunctionField k), φ.deg = ψ.deg := by
  obtain ⟨n, φ_comap, hdeg_psi, hcomp, hstep1_sub⟩ := psi_to_phi_step1 p k hk K ψ
  let F₀ := (frobXField p k n).toRingHom.fieldRange
  let K₀ := ψ.comap.toRingHom.fieldRange
  have hF₀_le_K₀ : F₀ ≤ K₀ := by
    rintro y ⟨u, rfl⟩
    exact ⟨φ_comap u, AlgHom.congr_fun hcomp u⟩
  letI : Algebra F₀ K₀ := (Subring.inclusion hF₀_le_K₀).toAlgebra
  obtain ⟨hfin_F₀_K₀, hfin_K₀_eq⟩ := hstep1_sub hF₀_le_K₀
  have : IsScalarTower F₀ K₀ (P2FunctionField k) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hmul : Module.finrank F₀ K₀ * Module.finrank K₀ (P2FunctionField k) =
      Module.finrank F₀ (P2FunctionField k) := by
    have : Module.Free F₀ K₀ := Module.Free.of_divisionRing F₀ K₀
    have : Module.Free K₀ (P2FunctionField k) := Module.Free.of_divisionRing K₀ (P2FunctionField k)
    exact Module.finrank_mul_finrank F₀ K₀ (P2FunctionField k)
  rw [hfin_K₀_eq, frobXField_finrank p k hk n] at hmul
  have hp_pow : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have h2n : p ^ (2 * n) = p ^ n * p ^ n := by rw [two_mul, pow_add]
  rw [h2n] at hmul
  have hF₀_K₀_deg : Module.finrank F₀ K₀ = p ^ n := Nat.mul_right_cancel hp_pow hmul
  let σ₀ : P2FunctionField k ≃+* F₀ := RingEquiv.ofBijective
    ({ toFun := fun u => ⟨frobXField p k n u, ⟨u, rfl⟩⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun a b => Subtype.ext (map_mul _ a b)
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun a b => Subtype.ext (map_add _ a b) } : P2FunctionField k →+* F₀)
    ⟨fun a b h => (frobXField p k n).injective (congrArg Subtype.val h),
     fun ⟨_, u, hu⟩ => ⟨u, Subtype.ext hu⟩⟩
  let σK : K ≃+* K₀ := RingEquiv.ofBijective
    ({ toFun := fun x => ⟨ψ.comap x, ⟨x, rfl⟩⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun a b => Subtype.ext (map_mul _ a b)
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun a b => Subtype.ext (map_add _ a b) } : K →+* K₀)
    ⟨fun a b h => ψ.comap.injective (congrArg Subtype.val h),
     fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  letI alg_P2_K : Algebra (P2FunctionField k) K := φ_comap.toRingHom.toAlgebra
  have hPure_insep : IsPurelyInseparable (P2FunctionField k) K := by
    rw [isPurelyInseparable_iff_pow_mem (P2FunctionField k) p]
    intro x
    refine ⟨n, (twistInvField p k hk n).symm (ψ.comap x), ?_⟩
    change φ_comap ((twistInvField p k hk n).symm (ψ.comap x)) = x ^ (p ^ n)
    apply ψ.comap.injective
    change ψ.comap (φ_comap ((twistInvField p k hk n).symm (ψ.comap x))) = ψ.comap (x ^ (p ^ n))
    rw [← AlgHom.comp_apply, hcomp, frobXField_eq_twistInv_pow p k hk n,
      RingEquiv.apply_symm_apply, map_pow]
  have htr_K := finite_and_finrank_of_ringEquiv σ₀.symm σK.symm (fun c x => by
    apply ψ.comap.injective
    change ψ.comap (σK.symm (c • x)) = ψ.comap (φ_comap (σ₀.symm c) * σK.symm x)
    rw [map_mul, ← AlgHom.comp_apply, hcomp]
    have h1 : ψ.comap (σK.symm (c • x)) = (c • x : K₀).1 := congrArg Subtype.val (σK.apply_symm_apply _)
    have h2 : ψ.comap (σK.symm x) = (x : K₀).1 := congrArg Subtype.val (σK.apply_symm_apply _)
    have h0 : (σ₀ (σ₀.symm c) : F₀).1 = (c : F₀).1 := congrArg Subtype.val (σ₀.apply_symm_apply c)
    rw [h1, h2]
    change (c : F₀).1 * (x : K₀).1 = frobXField p k n (σ₀.symm c) * (x : K₀).1
    congr 1
    exact h0.symm)
  let φ : PurelyInsepDomMap k K (P2FunctionField k) :=
    { comap := φ_comap
      finite := htr_K.1
      purelyInsep := hPure_insep }
  refine ⟨φ, ?_⟩
  change Module.finrank (P2FunctionField k) K = ψ.deg
  rw [← htr_K.2, hF₀_K₀_deg, hdeg_psi]

private noncomputable def gOnePoly (p : ℕ) (k : Type) [Field k] : P2Poly k →ₐ[k] P2Poly k :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (MvPolynomial.X 0) ^ p else MvPolynomial.X 1)

private lemma gOnePoly_monomial (p : ℕ) (k : Type) [Field k] (d : Fin 2 →₀ ℕ) (c : k) :
    gOnePoly p k (MvPolynomial.monomial d c) =
      MvPolynomial.monomial (Finsupp.single 0 (p * d 0) + Finsupp.single 1 (d 1)) c := by
  rw [gOnePoly, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Finsupp.prod_fintype _ _ (fun _ => by simp)]
  simp only [Fin.prod_univ_two, Fin.isValue, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
  simp only [if_true, Fin.reduceEq, if_false, ← pow_mul]

private lemma gOnePoly_injective (p : ℕ) [Fact p.Prime] (k : Type) [Field k] :
    Function.Injective (gOnePoly p k) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  intro a b hab
  ext d
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single 0 (p * d 0) + Finsupp.single 1 (d 1))) hab
  have hcalc : ∀ h : P2Poly k,
      (gOnePoly p k h).coeff (Finsupp.single 0 (p * d 0) + Finsupp.single 1 (d 1)) = h.coeff d := by
    intro h
    induction h using MvPolynomial.induction_on' with
    | add u v ihu ihv =>
      simp only [map_add, MvPolynomial.coeff_add, ihu, ihv]
    | monomial e r =>
      rw [gOnePoly_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have heq_iff : (Finsupp.single 0 (p * e 0) + Finsupp.single 1 (e 1) : Fin 2 →₀ ℕ) =
          Finsupp.single 0 (p * d 0) + Finsupp.single 1 (d 1) ↔ e = d := by
        constructor
        · intro he
          ext t
          fin_cases t
          · have h0 := Finsupp.ext_iff.mp he 0
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at h0
            norm_num at h0
            exact h0.resolve_right hp0.ne'
          · have h1 := Finsupp.ext_iff.mp he 1
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at h1
            norm_num at h1
            exact h1
        · intro he; rw [he]
      simp only [heq_iff]
  rwa [hcalc a, hcalc b] at hcoeff

private noncomputable def gOneField (p : ℕ) [Fact p.Prime] (k : Type) [Field k] :
    P2FunctionField k →ₐ[k] P2FunctionField k :=
  IsFractionRing.liftAlgHom
    (g := (IsScalarTower.toAlgHom k (P2Poly k) (P2FunctionField k)).comp (gOnePoly p k))
    (fun _ _ h => gOnePoly_injective p k
      ((IsFractionRing.injective (P2Poly k) (P2FunctionField k)) h))

private lemma gOneField_algebraMap (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (f : P2Poly k) :
    gOneField p k (algebraMap (P2Poly k) (P2FunctionField k) f) =
      algebraMap (P2Poly k) (P2FunctionField k) (gOnePoly p k f) :=
  isFractionRing_liftAlgHom_algebraMap _ _ f

private lemma gOne_build {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    (g : K →ₐ[k] L) (hg : Function.Injective g)
    [Module.Finite g.toRingHom.fieldRange L]
    (hpi : @IsPurelyInseparable K L _ _ g.toRingHom.toAlgebra) :
    ∃ ψ : PurelyInsepDomMap k L K, Module.finrank g.toRingHom.fieldRange L = ψ.deg := by
  let F₀ := g.toRingHom.fieldRange
  let σg : K ≃+* F₀ := RingEquiv.ofBijective
    ({ toFun := fun u => ⟨g u, ⟨u, rfl⟩⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun a b => Subtype.ext (map_mul _ a b)
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun a b => Subtype.ext (map_add _ a b) } : K →+* F₀)
    ⟨fun a b hab => hg (congrArg Subtype.val hab),
     fun ⟨_, u, hu⟩ => ⟨u, Subtype.ext hu⟩⟩
  letI : Algebra K L := g.toRingHom.toAlgebra
  have htr := finite_and_finrank_of_ringEquiv σg.symm (RingEquiv.refl L) (fun c y => by
    change (c : L) * y = g (σg.symm c) * y
    congr 1
    exact (congrArg Subtype.val (σg.apply_symm_apply c)).symm)
  exact ⟨{ comap := g, finite := htr.1, purelyInsep := hpi }, htr.2⟩

/-- For `X = P^2` over any field `k` of prime characteristic `p`, the identity map has degree `1`
while `(X_0 ↦ X_0 ^ p, X_1 ↦ X_1)` gives a purely inseparable map of degree `> 1`. -/
lemma frobXField_one_deg (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] :
    ∃ (φ ψ : PurelyInsepDomMap k (P2FunctionField k) (P2FunctionField k)), φ.deg ≠ ψ.deg := by
  let φ : PurelyInsepDomMap k (P2FunctionField k) (P2FunctionField k) :=
    { comap := AlgHom.id k (P2FunctionField k)
      finite := by
        letI : Algebra (P2FunctionField k) (P2FunctionField k) :=
          (AlgHom.id k (P2FunctionField k)).toRingHom.toAlgebra
        exact Module.Finite.self (P2FunctionField k)
      purelyInsep := by
        letI : Algebra (P2FunctionField k) (P2FunctionField k) :=
          (AlgHom.id k (P2FunctionField k)).toRingHom.toAlgebra
        exact isPurelyInseparable_self (P2FunctionField k) }
  have hφ_deg : φ.deg = 1 := by
    change @Module.finrank (P2FunctionField k) (P2FunctionField k) _ _
      (AlgHom.id k (P2FunctionField k)).toRingHom.toAlgebra.toModule = 1
    exact Module.finrank_self (P2FunctionField k)
  let F₀ := (gOneField p k).toRingHom.fieldRange
  let x0 : P2FunctionField k := algebraMap (P2Poly k) (P2FunctionField k) (MvPolynomial.X 0)
  have hx0_pow : x0 ^ p = (⟨gOneField p k x0, ⟨x0, rfl⟩⟩ : F₀) := by
    change x0 ^ p = gOneField p k x0
    dsimp [x0]
    rw [gOneField_algebraMap, ← map_pow]
    congr 1
    simp [gOnePoly]
  have hx0_pow' : x0 ^ p = algebraMap F₀ (P2FunctionField k) ⟨gOneField p k x0, ⟨x0, rfl⟩⟩ := hx0_pow
  have hchar_P2 : CharP (P2FunctionField k) p :=
    charP_of_injective_algebraMap (algebraMap k (P2FunctionField k)).injective p
  have hchar_F₀ : CharP F₀ p := ⟨fun m => by
    rw [← Subtype.coe_inj]
    simp [CharP.cast_eq_zero_iff (P2FunctionField k) p m]⟩
  have htop_F₀ : IntermediateField.adjoin F₀ ({x0} : Set (P2FunctionField k)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨P, Q, hQ, hz⟩ := IsFractionRing.div_surjective (A := P2Poly k) z
    have hx0_adj : x0 ∈ IntermediateField.adjoin F₀ ({x0} : Set (P2FunctionField k)) :=
      IntermediateField.subset_adjoin F₀ {x0} rfl
    have hmem_poly : ∀ R : P2Poly k, algebraMap (P2Poly k) (P2FunctionField k) R ∈
        IntermediateField.adjoin F₀ ({x0} : Set (P2FunctionField k)) := by
      intro R
      induction R using MvPolynomial.induction_on' with
      | add a b iha ihb =>
        rw [map_add]
        exact IntermediateField.add_mem _ iha ihb
      | monomial d c =>
        let d' : Fin 2 →₀ ℕ := Finsupp.single 0 (d 0 / p) + Finsupp.single 1 (d 1)
        have hmon : MvPolynomial.monomial d c =
            gOnePoly p k (MvPolynomial.monomial d' c) * (MvPolynomial.X 0) ^ (d 0 % p) := by
          rw [gOnePoly_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
          refine congrArg (fun e => MvPolynomial.monomial e c) ?_
          ext t
          rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) t with rfl | rfl
          · simp only [d', Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.isValue,
              Fin.reduceEq, ite_true, ite_false, add_zero, zero_add]
            exact (Nat.div_add_mod (d 0) p).symm
          · simp only [d', Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.isValue,
              Fin.reduceEq, ite_true, ite_false, add_zero, zero_add]
        have h1 : algebraMap (P2Poly k) (P2FunctionField k)
              (gOnePoly p k (MvPolynomial.monomial d' c)) ∈
            IntermediateField.adjoin F₀ ({x0} : Set (P2FunctionField k)) := by
          rw [← gOneField_algebraMap]
          exact IntermediateField.algebraMap_mem _
            (⟨gOneField p k (algebraMap (P2Poly k) (P2FunctionField k) (MvPolynomial.monomial d' c)),
              ⟨_, rfl⟩⟩ : F₀)
        have h2 : (algebraMap (P2Poly k) (P2FunctionField k) ((MvPolynomial.X 0) ^ (d 0 % p))) ∈
            IntermediateField.adjoin F₀ ({x0} : Set (P2FunctionField k)) := by
          rw [map_pow]
          exact IntermediateField.pow_mem _ hx0_adj (d 0 % p)
        rw [hmon, map_mul]
        exact IntermediateField.mul_mem _ h1 h2
    rw [← hz]
    exact IntermediateField.div_mem _ (hmem_poly P) (hmem_poly Q)
  have hint_x0 : IsIntegral F₀ x0 := by
    refine ⟨Polynomial.X ^ p - Polynomial.C ⟨gOneField p k x0, ⟨x0, rfl⟩⟩,
      Polynomial.monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero, ?_⟩
    simp [← hx0_pow']
  have hfin_F₀ : Module.Finite F₀ (P2FunctionField k) := by
    have e := (IntermediateField.equivOfEq htop_F₀).trans IntermediateField.topEquiv
    have hr : Module.finrank F₀ (P2FunctionField k) = (minpoly F₀ x0).natDegree := by
      rw [← LinearEquiv.finrank_eq e.toLinearEquiv, IntermediateField.adjoin.finrank hint_x0]
    exact Module.finite_of_finrank_pos (hr ▸ minpoly.natDegree_pos hint_x0)
  have hpi_F₀ : IsPurelyInseparable F₀ (P2FunctionField k) := by
    rw [isPurelyInseparable_iff_pow_mem F₀ p]
    intro z
    have hz_in : z ∈ Algebra.adjoin F₀ ({x0} : Set (P2FunctionField k)) := by
      have hz_if : z ∈ IntermediateField.adjoin F₀ ({x0} : Set (P2FunctionField k)) := by
        rw [htop_F₀]; trivial
      rwa [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint_x0.isAlgebraic]
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz_in
    obtain ⟨q, hq⟩ := hz_in
    have hq' : Polynomial.aeval x0 q = z := hq
    refine ⟨1, ?_⟩
    rw [pow_one, ← hq', aeval_pow_char p x0 q, hx0_pow']
    refine ⟨(q.map (frobenius F₀ p)).eval ⟨gOneField p k x0, ⟨x0, rfl⟩⟩, ?_⟩
    have hev := Polynomial.hom_eval₂ (q.map (frobenius F₀ p)) (RingHom.id F₀)
      (algebraMap F₀ (P2FunctionField k)) ⟨gOneField p k x0, ⟨x0, rfl⟩⟩
    rw [RingHom.comp_id] at hev
    rw [Polynomial.aeval_def]
    exact hev
  have hpi : @IsPurelyInseparable (P2FunctionField k) (P2FunctionField k) _ _
      (gOneField p k).toRingHom.toAlgebra := by
    letI : Algebra (P2FunctionField k) (P2FunctionField k) := (gOneField p k).toRingHom.toAlgebra
    rw [isPurelyInseparable_iff_pow_mem (P2FunctionField k) p]
    intro z
    obtain ⟨n₀, ⟨y, u, hu⟩, hzy⟩ := (isPurelyInseparable_iff_pow_mem F₀ p).mp hpi_F₀ z
    refine ⟨n₀, u, ?_⟩
    change gOneField p k u = z ^ (p ^ n₀)
    exact hu.trans hzy
  have : Module.Finite (gOneField p k).toRingHom.fieldRange (P2FunctionField k) := hfin_F₀
  obtain ⟨ψ, hψ_deg⟩ := gOne_build (gOneField p k) (gOneField p k).injective hpi
  refine ⟨φ, ψ, ?_⟩
  rw [hφ_deg]
  intro hψ1
  have hF₀_fin1 : Module.finrank F₀ (P2FunctionField k) = 1 := by
    have hcard : Module.finrank F₀ (P2FunctionField k) = ψ.deg := hψ_deg
    omega
  have hx0_mem : ∃ a : F₀, (a : P2FunctionField k) = x0 := by
    let f := Algebra.linearMap F₀ (P2FunctionField k)
    have hfin_rng : Module.finrank F₀ (LinearMap.range f) =
        Module.finrank F₀ (P2FunctionField k) := by
      rw [← (LinearEquiv.ofInjective f (algebraMap F₀ (P2FunctionField k)).injective).finrank_eq,
        Module.finrank_self, hF₀_fin1]
    have htop_rng : LinearMap.range f = ⊤ := Submodule.eq_top_of_finrank_eq hfin_rng
    have hx0 : x0 ∈ LinearMap.range f := by rw [htop_rng]; trivial
    exact hx0
  obtain ⟨⟨y, u, hu⟩, hux0⟩ := hx0_mem
  have hu' : gOneField p k u = x0 := hu.trans hux0
  obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := P2Poly k) u
  rw [map_div₀, gOneField_algebraMap, gOneField_algebraMap] at hu'
  have hQ0 : gOnePoly p k Q ≠ 0 :=
    fun h0 => mem_nonZeroDivisors_iff_ne_zero.mp hQ (gOnePoly_injective p k (by simpa using h0))
  have hQ0' : algebraMap (P2Poly k) (P2FunctionField k) (gOnePoly p k Q) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ0
  rw [div_eq_iff hQ0'] at hu'
  dsimp [x0] at hu'
  rw [← map_mul] at hu'
  have hpoly_eq : gOnePoly p k P = MvPolynomial.X 0 * gOnePoly p k Q :=
    IsFractionRing.injective (P2Poly k) (P2FunctionField k) hu'
  have hQne : Q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hQ
  have hsupp : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQne
  obtain ⟨d, hd⟩ := hsupp
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single 0 (p * d 0 + 1) + Finsupp.single 1 (d 1))) hpoly_eq
  have hL_aux : ∀ R : P2Poly k,
      (gOnePoly p k R).coeff (Finsupp.single 0 (p * d 0 + 1) + Finsupp.single 1 (d 1)) = 0 := by
    intro R
    induction R using MvPolynomial.induction_on' with
    | add a b iha ihb =>
      simp only [map_add, MvPolynomial.coeff_add, iha, ihb, add_zero]
    | monomial e r =>
      rw [gOnePoly_monomial, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        have h0 := Finsupp.ext_iff.mp heq 0
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at h0
        norm_num at h0
        have hm := congrArg (· % p) h0
        simp [Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt] at hm
      · rfl
  have hR_aux : ∀ R : P2Poly k,
      (MvPolynomial.X 0 * gOnePoly p k R).coeff (Finsupp.single 0 (p * d 0 + 1) + Finsupp.single 1 (d 1)) =
        R.coeff d := by
    intro R
    induction R using MvPolynomial.induction_on' with
    | add a b iha ihb =>
      simp only [map_add, mul_add, MvPolynomial.coeff_add, iha, ihb]
    | monomial e r =>
      rw [gOnePoly_monomial]
      have hX0 : (MvPolynomial.X 0 : P2Poly k) = MvPolynomial.monomial (Finsupp.single 0 1) 1 := by
        rw [← pow_one (MvPolynomial.X 0 : P2Poly k), MvPolynomial.X_pow_eq_monomial]
      have hmul_mon : (MvPolynomial.X 0 : P2Poly k) *
          MvPolynomial.monomial (Finsupp.single 0 (p * e 0) + Finsupp.single 1 (e 1)) r =
          MvPolynomial.monomial (Finsupp.single 0 (p * e 0 + 1) + Finsupp.single 1 (e 1)) r := by
        rw [hX0, MvPolynomial.monomial_mul, one_mul]
        refine congrArg (fun s => MvPolynomial.monomial s r) ?_
        ext t
        fin_cases t <;> simp [add_comm]
      rw [hmul_mon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have heq_iff : (Finsupp.single 0 (p * e 0 + 1) + Finsupp.single 1 (e 1) : Fin 2 →₀ ℕ) =
          Finsupp.single 0 (p * d 0 + 1) + Finsupp.single 1 (d 1) ↔ e = d := by
        constructor
        · intro he
          ext t
          fin_cases t
          · have h0 := Finsupp.ext_iff.mp he 0
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at h0
            norm_num at h0
            exact h0.resolve_right (Fact.out : p.Prime).ne_zero
          · have h1 := Finsupp.ext_iff.mp he 1
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at h1
            norm_num at h1
            exact h1
        · intro he; rw [he]
      simp only [heq_iff]
  rw [hL_aux P, hR_aux Q] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hd) hcoeff.symm

end MainReduction

theorem main : type_of% @OMA.S_mo_249512.main := by
  constructor
  · intro p hp k _ _ hk K _ _ _
    have hcharK : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    constructor
    · constructor
      · rintro ⟨φ⟩
        obtain ⟨ψ, _⟩ := phi_to_psi p k hk K φ
        exact ⟨ψ⟩
      · rintro ⟨ψ⟩
        obtain ⟨φ, _⟩ := psi_to_phi p k hk K ψ
        exact ⟨φ⟩
    · intro d
      constructor
      · rintro ⟨φ, rfl⟩
        exact phi_to_psi p k hk K φ
      · rintro ⟨ψ, rfl⟩
        exact psi_to_phi p k hk K ψ
  · intro p hp k _ _
    exact frobXField_one_deg p k

end OMA.P_mo_249512

theorem OMA.solution : type_of% @OMA.S_mo_249512.main := OMA.P_mo_249512.main
