import OMAStatements.S_mo_248595

open OMA.S_mo_248595
open scoped IntermediateField.algebraAdjoinAdjoin
open Filter Topology

/-- Derivation on a field of characteristic zero with prescribed values on a transcendence basis. -/
lemma mo248595_der {L : Type*} [Field L] [Algebra ℝ L] {ι : Type*} (x : ι → L)
    (hx : IsTranscendenceBasis ℝ x) (i0 : ι) :
    ∃ D : Derivation ℝ L L, D (x i0) = 1 ∧ ∀ i, i ≠ i0 → D (x i) = 0 := by
  classical
  have hind : AlgebraicIndependent ℝ x := hx.1
  let e := hind.aevalEquiv
  let E := IntermediateField.adjoin ℝ (Set.range x)
  have halg : Algebra.IsAlgebraic E L := hx.isAlgebraic_field
  have hEL : Algebra.FormallyEtale E L := Algebra.FormallyEtale.of_isSeparable E L
  have hPE : Algebra.FormallyEtale (Algebra.adjoin ℝ (Set.range x)) E :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Algebra.adjoin ℝ (Set.range x)))
  have hPL : Algebra.FormallyEtale (Algebra.adjoin ℝ (Set.range x)) L :=
    Algebra.FormallyEtale.comp (Algebra.adjoin ℝ (Set.range x)) E L
  let _ : Algebra (MvPolynomial ι ℝ) L := (MvPolynomial.aeval x).toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial ι ℝ) (Algebra.adjoin ℝ (Set.range x)) := e.toRingEquiv.toRingHom.toAlgebra
  have htower : IsScalarTower (MvPolynomial ι ℝ) (Algebra.adjoin ℝ (Set.range x)) L := by
    refine IsScalarTower.of_algebraMap_eq fun p => ?_
    exact (hind.algebraMap_aevalEquiv p).symm
  have hRP : Algebra.FormallyEtale (MvPolynomial ι ℝ) (Algebra.adjoin ℝ (Set.range x)) :=
    Algebra.FormallyEtale.of_equiv (A := MvPolynomial ι ℝ)
      ({ e.toRingEquiv with commutes' := fun r => rfl } :
        MvPolynomial ι ℝ ≃ₐ[MvPolynomial ι ℝ] Algebra.adjoin ℝ (Set.range x))
  have hRL : Algebra.FormallyEtale (MvPolynomial ι ℝ) L :=
    Algebra.FormallyEtale.comp (MvPolynomial ι ℝ) (Algebra.adjoin ℝ (Set.range x)) L
  let D0 : Derivation ℝ (MvPolynomial ι ℝ) L :=
    MvPolynomial.mkDerivation ℝ (fun i => if i = i0 then (1 : L) else 0)
  let Φ : Ω[MvPolynomial ι ℝ⁄ℝ] →ₗ[MvPolynomial ι ℝ] L := D0.liftKaehlerDifferential
  let ρ : Ω[L⁄ℝ] →ₗ[L] L :=
    (LinearMap.liftBaseChange L Φ).comp
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℝ (MvPolynomial ι ℝ) L).symm.toLinearMap
  have key : ∀ p : MvPolynomial ι ℝ,
      ρ.compDer (KaehlerDifferential.D ℝ L) (algebraMap (MvPolynomial ι ℝ) L p) = D0 p := by
    intro p
    change ρ (KaehlerDifferential.D ℝ L (algebraMap (MvPolynomial ι ℝ) L p)) = D0 p
    simp only [ρ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      LinearMap.liftBaseChange_tmul, one_smul]
    exact Derivation.liftKaehlerDifferential_comp_D D0 p
  have hX : ∀ i, algebraMap (MvPolynomial ι ℝ) L (MvPolynomial.X i) = x i := fun i =>
    MvPolynomial.aeval_X x i
  refine ⟨ρ.compDer (KaehlerDifferential.D ℝ L), ?_, ?_⟩
  · have := key (MvPolynomial.X i0)
    rw [hX] at this
    simpa [D0, MvPolynomial.mkDerivation_X] using this
  · intro i hi
    have := key (MvPolynomial.X i)
    rw [hX] at this
    simpa [D0, MvPolynomial.mkDerivation_X, hi] using this


lemma mo248595_decay (k : ℕ) (hk : 1 ≤ k) (N : ℤ) :
    Tendsto (fun t : ℝ => t ^ N * (Real.exp (-t⁻¹)) ^ k) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, N = n ∨ N = -n := by
    rcases Int.eq_nat_or_neg N with ⟨n, h⟩
    exact ⟨n, h⟩
  have h1 : Tendsto (fun s : ℝ => s ^ n * Real.exp (-s)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  have h2 := h1.comp tendsto_inv_nhdsGT_zero
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    positivity
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    obtain ⟨ht0, ht1⟩ := ht
    have hs : 1 ≤ t⁻¹ := one_le_inv_iff₀.2 ⟨ht0, ht1.le⟩
    have hA : t ^ N ≤ (t⁻¹) ^ n := by
      rcases hn with rfl | rfl
      · rw [zpow_natCast, inv_pow]
        have : t ^ n ≤ 1 := pow_le_one₀ ht0.le ht1.le
        calc t ^ n ≤ 1 := this
          _ ≤ (t ^ n)⁻¹ := one_le_inv_iff₀.2 ⟨by positivity, this⟩
      · rw [zpow_neg, zpow_natCast, inv_pow]
    have hB : (Real.exp (-t⁻¹)) ^ k ≤ Real.exp (-t⁻¹) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hC : 0 ≤ t ^ N := by positivity
    calc t ^ N * (Real.exp (-t⁻¹)) ^ k ≤ (t⁻¹) ^ n * Real.exp (-t⁻¹) := by
          apply mul_le_mul hA hB (by positivity) (by positivity)
      _ = _ := rfl
lemma mo248595_nonvanish (P : MvPolynomial (Fin 2) ℝ) (hP : P ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), MvPolynomial.aeval ![t, Real.exp (-t⁻¹)] P ≠ 0 := by
  classical
  have hne : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (fun h => hP (by
    simpa using (MvPolynomial.support_eq_empty (p := P)).1 h))
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image P.support
    (fun d : Fin 2 →₀ ℕ => toLex (d 1, d 0)) hne
  have hcm : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  let S : ℝ → ℝ := fun t => ∑ d ∈ P.support, P.coeff d *
    (t ^ ((d 0 : ℤ) - (m 0 : ℤ)) * (Real.exp (-t⁻¹)) ^ (d 1 - m 1))
  have hS : Tendsto S (𝓝[>] 0) (𝓝 (P.coeff m)) := by
    have : Tendsto S (𝓝[>] 0) (𝓝 (∑ d ∈ P.support, (if d = m then P.coeff m else 0))) := by
      apply tendsto_finsetSum
      intro d hd
      by_cases hdm : d = m
      · subst hdm
        simp
      · simp only [hdm, if_false]
        have hle := hmin d hd
        have hlt : toLex (m 1, m 0) < toLex (d 1, d 0) :=
          lt_of_le_of_ne hle (by
            intro h
            apply hdm
            have h' : (m 1, m 0) = (d 1, d 0) := toLex_inj.1 h
            ext i
            fin_cases i
            · exact (congrArg Prod.snd h').symm
            · exact (congrArg Prod.fst h').symm)
        rw [Prod.Lex.toLex_lt_toLex] at hlt
        have key : Tendsto (fun t : ℝ => t ^ ((d 0 : ℤ) - (m 0 : ℤ)) *
            (Real.exp (-t⁻¹)) ^ (d 1 - m 1)) (𝓝[>] 0) (𝓝 0) := by
          rcases hlt with h1 | ⟨h1, h2⟩
          · exact mo248595_decay (d 1 - m 1) (by omega) _
          · have e0 : d 1 - m 1 = 0 := by omega
            simp only [e0, pow_zero, mul_one]
            have : (d 0 : ℤ) - (m 0 : ℤ) = ((d 0 - m 0 : ℕ) : ℤ) := by omega
            rw [this]
            simp only [zpow_natCast]
            exact ((continuous_pow (d 0 - m 0)).tendsto' 0 0
              (by simp; omega)).mono_left nhdsWithin_le_nhds
        simpa using key.const_mul (P.coeff d)
    simpa [Finset.sum_ite_eq', hm] using this
  filter_upwards [hS.eventually_ne hcm, self_mem_nhdsWithin] with t hSt ht
  have ht' : (0 : ℝ) < t := ht
  have hexp : ∀ d ∈ P.support, P.coeff d * (t ^ (d 0) * (Real.exp (-t⁻¹)) ^ (d 1)) =
      t ^ (m 0) * (Real.exp (-t⁻¹)) ^ (m 1) *
        (P.coeff d * (t ^ ((d 0 : ℤ) - (m 0 : ℤ)) * (Real.exp (-t⁻¹)) ^ (d 1 - m 1))) := by
    intro d hd
    have hle := hmin d hd
    have h1 : m 1 ≤ d 1 := by
      rw [Prod.Lex.toLex_le_toLex] at hle
      rcases hle with h | ⟨h, _⟩ <;> omega
    have e1 : (Real.exp (-t⁻¹)) ^ (d 1) = (Real.exp (-t⁻¹)) ^ (m 1) *
        (Real.exp (-t⁻¹)) ^ (d 1 - m 1) := by
      rw [← pow_add]; congr 1; omega
    have e2 : t ^ (d 0) = t ^ (m 0) * t ^ ((d 0 : ℤ) - (m 0 : ℤ)) := by
      rw [zpow_sub₀ ht'.ne', zpow_natCast, zpow_natCast]
      field_simp
    rw [e1, e2]; ring
  have hval : MvPolynomial.aeval ![t, Real.exp (-t⁻¹)] P =
      t ^ (m 0) * (Real.exp (-t⁻¹)) ^ (m 1) * S t := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp only [S, Finset.mul_sum, Fin.prod_univ_two]
    refine Finset.sum_congr rfl fun d hd => ?_
    simpa using hexp d hd
  rw [hval]
  exact mul_ne_zero (by positivity) hSt
lemma mo248595_indep {L : Type*} [Field L] [Algebra ℝ L] (φ : (ℕ → ℝ) →ₐ[ℝ] L)
    (hφ : ∀ s : ℕ → ℝ, (∀ᶠ n in atTop, s n ≠ 0) → φ s ≠ 0) (a : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝[>] 0)) :
    AlgebraicIndependent ℝ ![φ a, φ (fun n => Real.exp (-(a n)⁻¹))] := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro P hP0
  by_contra hP
  have h1 := ha.eventually (mo248595_nonvanish P hP)
  have h2 := hφ (fun n => MvPolynomial.aeval ![a n, Real.exp (-(a n)⁻¹)] P) h1
  apply h2
  have h3 : (fun n => MvPolynomial.aeval ![a n, Real.exp (-(a n)⁻¹)] P) =
      MvPolynomial.aeval (![a, fun n => Real.exp (-(a n)⁻¹)] : Fin 2 → (ℕ → ℝ)) P := by
    funext n
    have := MvPolynomial.comp_aeval_apply (Pi.evalAlgHom ℝ (fun _ : ℕ => ℝ) n)
      (f := (![a, fun n => Real.exp (-(a n)⁻¹)] : Fin 2 → (ℕ → ℝ))) P
    simp only [Pi.evalAlgHom_apply] at this
    rw [this]
    have hx : (![a n, Real.exp (-(a n)⁻¹)] : Fin 2 → ℝ) =
        fun i => (![a, fun n => Real.exp (-(a n)⁻¹)] : Fin 2 → (ℕ → ℝ)) i n := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
  rw [h3, MvPolynomial.comp_aeval_apply]
  have h4 : (fun i => φ ((![a, fun n => Real.exp (-(a n)⁻¹)] : Fin 2 → (ℕ → ℝ)) i)) =
      ![φ a, φ (fun n => Real.exp (-(a n)⁻¹))] := by
    funext i
    fin_cases i <;> rfl
  rw [h4]
  exact hP0

lemma mo248595_der2 {L : Type*} [Field L] [Algebra ℝ L] (u v : L)
    (h : AlgebraicIndependent ℝ ![u, v]) : ∃ D : Derivation ℝ L L, D u = 0 ∧ D v = 1 := by
  have huv : u ≠ v := by
    intro huv
    have := h.injective (a₁ := 0) (a₂ := 1) (by simpa using huv)
    exact absurd this (by decide)
  have hon : AlgebraicIndepOn ℝ id (Set.range ![u, v]) :=
    (algebraicIndependent_subtype_range h.injective).2 h
  obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_superset hon
  have hu : u ∈ t := hts ⟨0, rfl⟩
  have hv : v ∈ t := hts ⟨1, rfl⟩
  obtain ⟨D, h1, h2⟩ := mo248595_der (fun x : t => (x : L)) ht ⟨v, hv⟩
  refine ⟨D, h2 ⟨u, hu⟩ (fun h' => huv (congrArg Subtype.val h')), h1⟩

theorem OMA.solution : type_of% @OMA.S_mo_248595.main := by
  let _ : Algebra ℝ Hyperreal := Hyperreal.coeRingHom.toRingHom.toAlgebra
  let φ : (ℕ → ℝ) →ₐ[ℝ] Hyperreal :=
    { toFun := Hyperreal.ofSeq
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hφ : ∀ s : ℕ → ℝ, (∀ᶠ n in atTop, s n ≠ 0) → φ s ≠ 0 := by
    intro s hs h0
    have h1 : Hyperreal.ofSeq s = Hyperreal.ofSeq 0 := h0
    have h2 : s =ᶠ[(hyperfilter ℕ : Filter ℕ)] 0 := Filter.Germ.coe_eq.1 h1
    have h3 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), s n ≠ 0 := Nat.hyperfilter_le_atTop hs
    obtain ⟨n, hn1, hn2⟩ := (h2.and h3).exists
    exact hn2 hn1
  let t : ℕ → ℝ := fun n => 1 / (((n + 2 : ℕ) : ℝ) + 1)
  let f0 : ℝ → ℝ := fun x => Real.sin (2 * Real.pi * x)
  have hf0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f0 :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hf0p : Function.Periodic f0 1 := fun x => by
    simp only [f0]
    rw [mul_add, mul_one, Real.sin_add_two_pi]
  have ht0 : Tendsto t atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).comp (tendsto_add_atTop_nat 2)
  have htpos : ∀ n, 0 < t n := fun n => by
    simp only [t]; positivity
  have htle : ∀ n, t n ≤ 1 / 3 := fun n => by
    simp only [t]
    apply one_div_le_one_div_of_le (by norm_num)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hapos : ∀ n, 0 < f0 (t n) := fun n => by
    simp only [f0]
    apply Real.sin_pos_of_pos_of_lt_pi
    · have := htpos n; positivity
    · have := htle n
      nlinarith [Real.pi_pos]
  have ha : Tendsto (fun n => f0 (t n)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall hapos⟩
    have h := (hf0.continuous.tendsto 0).comp ht0
    have h0 : f0 0 = 0 := by simp [f0]
    rw [h0] at h
    exact h
  let g : ℝ → ℝ := expNegInvGlue
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := expNegInvGlue.contDiff
  have hg' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  let fA : A := ⟨f0, hf0, hf0p⟩
  let FA : A := ⟨g ∘ f0, hg.comp hf0, hf0p.comp g⟩
  let GA : A := ⟨deriv g ∘ f0, hg'.comp hf0, hf0p.comp (deriv g)⟩
  let ψ0 : A →ₐ[ℝ] (ℕ → ℝ) := AlgHom.pi
    (fun n => (Pi.evalAlgHom ℝ (fun _ : ℝ => ℝ) (t n)).comp (Subalgebra.val A))
  let ψ : A →ₐ[ℝ] Hyperreal := φ.comp ψ0
  have hu : ψ fA = φ (fun n => f0 (t n)) := rfl
  have hv : ψ FA = φ (fun n => Real.exp (-(f0 (t n))⁻¹)) := by
    show Hyperreal.ofSeq (fun n => g (f0 (t n))) = Hyperreal.ofSeq _
    congr 1
    funext n
    simp [g, expNegInvGlue, not_le.2 (hapos n)]
  have hI := mo248595_indep φ hφ (fun n => f0 (t n)) ha
  obtain ⟨D, hDu, hDv⟩ := mo248595_der2 _ _ hI
  let _ : Algebra A Hyperreal := ψ.toRingHom.toAlgebra
  have : IsScalarTower ℝ A Hyperreal :=
    IsScalarTower.of_algebraMap_eq fun r => (ψ.commutes r).symm
  let Δ : Derivation ℝ A Hyperreal := D.compAlgebraMap A
  refine ⟨fA, FA, GA, g, hg, fun _ => rfl, fun _ => rfl, ?_⟩
  intro hcon
  have h1 := congrArg Δ.liftKaehlerDifferential hcon
  rw [Derivation.liftKaehlerDifferential_comp_D, map_smul,
    Derivation.liftKaehlerDifferential_comp_D] at h1
  have h2 : D (ψ FA) = ψ GA * D (ψ fA) := h1
  rw [hu, hv, hDu, hDv, mul_zero] at h2
  exact one_ne_zero h2
