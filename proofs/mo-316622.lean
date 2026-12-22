import OMAStatements.S_mo_316622

/-! Own disproof of mo-316622 (lane D244). -/
namespace OMA.S_mo_316622
namespace P244

noncomputable section

open Polynomial Topology

/-! ## Classical topology versus Zariski topology -/

theorem cont_eval {A : Type} [CommRing A] [Algebra ℂ A] (a : A) :
    Continuous fun p : ComplexPoint A => p a := by
  have h : Continuous fun p : ComplexPoint A => (fun b : A => p b) := continuous_induced_dom
  exact (continuous_apply a).comp h

theorem cont_schemePoint {A : Type} [CommRing A] [Algebra ℂ A] :
    Continuous (schemePoint : ComplexPoint A → PrimeSpectrum A) := by
  rw [PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff]
  rintro _ ⟨r, rfl⟩
  have hpre : (schemePoint : ComplexPoint A → PrimeSpectrum A) ⁻¹'
      (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)) =
      (fun p : ComplexPoint A => p r) ⁻¹' {0}ᶜ := by
    ext p
    simp [schemePoint, PrimeSpectrum.mem_basicOpen, RingHom.mem_ker]
  show IsOpen ((schemePoint : ComplexPoint A → PrimeSpectrum A) ⁻¹'
    (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)))
  rw [hpre]
  exact isOpen_compl_singleton.preimage (cont_eval r)

/-! ## Complex points of the affine line -/

abbrev A0 := Polynomial ℂ

def psi (z : ℂ) : ComplexPoint A0 := Polynomial.aeval z

theorem psi_X (z : ℂ) : psi z X = z := by
  simp [psi]

theorem psi_e (p : ComplexPoint A0) : psi (p X) = p :=
  Polynomial.algHom_ext (by simp [psi])

theorem cont_psi : Continuous psi := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro a
  exact Polynomial.continuous_aeval a

def Om (U : Set (PrimeSpectrum A0)) : Set ℂ := {z | schemePoint (psi z) ∈ U}

theorem Om_open (U : Set (PrimeSpectrum A0)) (hU : IsOpen U) : IsOpen (Om U) :=
  hU.preimage (cont_schemePoint.comp cont_psi)

def homeo (U : Set (PrimeSpectrum A0)) : OpenPoint U ≃ₜ Om U where
  toFun q := ⟨q.1 X, by
    show schemePoint (psi (q.1 X)) ∈ U
    rw [psi_e]
    exact q.2⟩
  invFun z := ⟨psi z.1, z.2⟩
  left_inv q := Subtype.ext (psi_e q.1)
  right_inv z := Subtype.ext (psi_X z.1)
  continuous_toFun := Continuous.subtype_mk ((cont_eval X).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (cont_psi.comp continuous_subtype_val) _

/-! ## Fundamental groups of open subsets of the plane are countable -/

theorem symm_eq {Y : Type*} [TopologicalSpace Y] {Ω : Set ℂ} (h : Y ≃ₜ Ω) (w : ℂ)
    (hw : w ∈ Ω) (a : Y) (hwa : w = (h a : ℂ)) : h.symm ⟨w, hw⟩ = a := by
  have hh : (⟨w, hw⟩ : Ω) = h a := Subtype.ext hwa
  rw [hh, Homeomorph.symm_apply_apply]

def segH {Y : Type*} [TopologicalSpace Y] {Ω : Set ℂ} (h : Y ≃ₜ Ω) {y : Y}
    (γ₀ γ₁ : Path y y)
    (hmem : ∀ (s t : unitInterval),
      (h (γ₀ t) : ℂ) + (s : ℝ) • ((h (γ₁ t) : ℂ) - (h (γ₀ t) : ℂ)) ∈ Ω) :
    Path.Homotopy γ₀ γ₁ where
  toFun st := h.symm ⟨(h (γ₀ st.2) : ℂ) + (st.1 : ℝ) • ((h (γ₁ st.2) : ℂ) - (h (γ₀ st.2) : ℂ)),
    hmem st.1 st.2⟩
  continuous_toFun := by
    apply h.symm.continuous.comp
    apply Continuous.subtype_mk
    have c0 : Continuous fun t : unitInterval => (h (γ₀ t) : ℂ) :=
      continuous_subtype_val.comp (h.continuous.comp γ₀.continuous)
    have c1 : Continuous fun t : unitInterval => (h (γ₁ t) : ℂ) :=
      continuous_subtype_val.comp (h.continuous.comp γ₁.continuous)
    exact (c0.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul
        ((c1.comp continuous_snd).sub (c0.comp continuous_snd)))
  map_zero_left t := by
    refine symm_eq h _ _ _ ?_
    simp
  map_one_left t := by
    refine symm_eq h _ _ _ ?_
    simp
  prop' s t ht := by
    refine symm_eq h _ _ _ ?_
    rcases ht with rfl | ht
    · simp
    · rw [Set.mem_singleton_iff] at ht
      subst ht
      simp

theorem nhds_hom {Y : Type*} [TopologicalSpace Y] (Ω : Set ℂ) (h : Y ≃ₜ Ω) (hΩ : IsOpen Ω)
    {y : Y} (γ : Path y y) : ∃ N ∈ 𝓝 γ, ∀ γ' ∈ N, γ'.Homotopic γ := by
  let c : C(Y, ℂ) := ⟨fun w => (h w : ℂ), continuous_subtype_val.comp h.continuous⟩
  let Φ : Path y y → C(unitInterval, ℂ) := fun γ' => c.comp γ'.toContinuousMap
  have hcoe : Continuous fun γ' : Path y y => γ'.toContinuousMap := continuous_induced_dom
  have hΦ : Continuous Φ := (ContinuousMap.continuous_postcomp c).comp hcoe
  have hK : IsCompact (Set.range (Φ γ)) := isCompact_range (Φ γ).continuous
  have hKΩ : Set.range (Φ γ) ⊆ Ω := by
    rintro _ ⟨t, rfl⟩
    exact (h (γ t)).2
  obtain ⟨ε, hε, hεΩ⟩ := hK.exists_thickening_subset_open hΩ hKΩ
  refine ⟨Φ ⁻¹' Metric.ball (Φ γ) ε,
    (Metric.isOpen_ball.preimage hΦ).mem_nhds (Metric.mem_ball_self hε), ?_⟩
  intro γ' hγ'
  have hd0 : dist (Φ γ') (Φ γ) < ε := Metric.mem_ball.mp hγ'
  have hd : ∀ t, dist (h (γ' t) : ℂ) (h (γ t) : ℂ) < ε := fun t =>
    lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := Φ γ') (g := Φ γ) t) hd0
  have hmem : ∀ (s t : unitInterval),
      (h (γ t) : ℂ) + (s : ℝ) • ((h (γ' t) : ℂ) - (h (γ t) : ℂ)) ∈ Ω := by
    intro s t
    apply hεΩ
    rw [Metric.mem_thickening_iff]
    refine ⟨(h (γ t) : ℂ), ⟨t, rfl⟩, ?_⟩
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    calc dist ((h (γ t) : ℂ) + (s : ℝ) • ((h (γ' t) : ℂ) - (h (γ t) : ℂ))) (h (γ t) : ℂ)
        = ‖(s : ℝ) • ((h (γ' t) : ℂ) - (h (γ t) : ℂ))‖ := by
          rw [dist_eq_norm, add_sub_cancel_left]
      _ = |(s : ℝ)| * ‖(h (γ' t) : ℂ) - (h (γ t) : ℂ)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖(h (γ' t) : ℂ) - (h (γ t) : ℂ)‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (by rw [abs_of_nonneg hs0]; exact hs1)
      _ = dist (h (γ' t) : ℂ) (h (γ t) : ℂ) := (dist_eq_norm _ _).symm
      _ < ε := hd t
  exact Path.Homotopic.symm ⟨segH h γ γ' hmem⟩

theorem quot_countable {Y : Type*} [TopologicalSpace Y] (Ω : Set ℂ) (h : Y ≃ₜ Ω)
    (hΩ : IsOpen Ω) (y : Y) : Countable (Path.Homotopic.Quotient y y) := by
  haveI : SecondCountableTopology Y := h.isEmbedding.secondCountableTopology
  haveI : SecondCountableTopology (Path y y) := Topology.IsInducing.secondCountableTopology
    (f := ((↑) : Path y y → C(unitInterval, Y))) ⟨rfl⟩
  let s : Path.Homotopic.Quotient y y → Set (Path y y) :=
    fun q => {γ | (Quotient.mk _ γ : Path.Homotopic.Quotient y y) = q}
  refine Pairwise.countable_of_isOpen_disjoint (s := s) ?_ ?_ ?_
  · intro q q' hqq'
    refine Set.disjoint_left.2 fun γ h1 h2 => hqq' ?_
    have e1 : (Quotient.mk _ γ : Path.Homotopic.Quotient y y) = q := h1
    have e2 : (Quotient.mk _ γ : Path.Homotopic.Quotient y y) = q' := h2
    exact e1.symm.trans e2
  · intro q
    rw [isOpen_iff_mem_nhds]
    intro γ hγ
    have e1 : (Quotient.mk _ γ : Path.Homotopic.Quotient y y) = q := hγ
    obtain ⟨N, hN, hN'⟩ := nhds_hom Ω h hΩ γ
    refine Filter.mem_of_superset hN fun γ' hγ' => ?_
    show (Quotient.mk _ γ' : Path.Homotopic.Quotient y y) = q
    exact Eq.trans (Quotient.sound (hN' γ' hγ')) e1
  · intro q
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep q
    exact ⟨γ, rfl⟩

theorem fg_countable {Y : Type*} [TopologicalSpace Y] (Ω : Set ℂ) (h : Y ≃ₜ Ω)
    (hΩ : IsOpen Ω) (y : Y) : Countable (FundamentalGroup Y y) := by
  haveI := quot_countable Ω h hΩ y
  exact Function.Injective.countable (f := FundamentalGroup.toPath)
    (fun _ _ hab => hab)

/-! ## The absolute Galois group of ℂ(x) is uncountable -/

abbrev K0 := FractionRing A0

theorem not_pow (p : ℕ) (hp : 2 ≤ p) : ∀ b : K0, b ^ p ≠ algebraMap A0 K0 X := by
  intro b hb
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective A0 b
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have hg' : algebraMap A0 K0 g ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A0 K0)).mpr hg0
  rw [div_pow, div_eq_iff (pow_ne_zero _ hg')] at hb
  have hb2 : algebraMap A0 K0 (f ^ p) = algebraMap A0 K0 (X * g ^ p) := by
    rw [map_pow, map_mul, map_pow]
    exact hb
  have h2 : f ^ p = X * g ^ p := IsFractionRing.injective A0 K0 hb2
  have hXg : (X * g ^ p : A0) ≠ 0 := mul_ne_zero X_ne_zero (pow_ne_zero _ hg0)
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at h2
    exact hXg h2.symm
  have hd := congrArg Polynomial.natDegree h2
  rw [natDegree_pow, natDegree_mul X_ne_zero (pow_ne_zero _ hg0), natDegree_pow,
    natDegree_X] at hd
  have h3 : (p * f.natDegree) % p = (1 + p * g.natDegree) % p := by rw [hd]
  rw [Nat.mul_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < p)] at h3
  omega

instance : CharZero K0 := charZero_of_injective_algebraMap (IsFractionRing.injective A0 K0)

abbrev L0 := AlgebraicClosure K0

theorem gal_infinite : Infinite (L0 ≃ₐ[K0] L0) := by
  rw [← not_finite_iff_infinite]
  intro hfin
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (Nat.card (L0 ≃ₐ[K0] L0) + 1)
  have hirr : Irreducible (X ^ p - C (algebraMap A0 K0 X) : K0[X]) :=
    X_pow_sub_C_irreducible_of_prime hp (not_pow p hp.two_le)
  have hmon : (X ^ p - C (algebraMap A0 K0 X) : K0[X]).Monic := monic_X_pow_sub_C _ hp.ne_zero
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap K0 L0 (algebraMap A0 K0 X)) hp.pos
  have hroot : aeval α (X ^ p - C (algebraMap A0 K0 X) : K0[X]) = 0 := by
    simp [hα]
  have hmin : (X ^ p - C (algebraMap A0 K0 X) : K0[X]) = minpoly K0 α :=
    minpoly.eq_of_irreducible_of_monic hirr hroot hmon
  have hcard : Fintype.card ((X ^ p - C (algebraMap A0 K0 X) : K0[X]).rootSet L0) = p := by
    rw [card_rootSet_eq_natDegree hirr.separable (IsAlgClosed.splits _), natDegree_X_pow_sub_C]
  have hsurj : ∀ β ∈ (X ^ p - C (algebraMap A0 K0 X) : K0[X]).rootSet L0,
      ∃ σ : L0 ≃ₐ[K0] L0, σ α = β := by
    intro β hβ
    have hβ0 : aeval β (X ^ p - C (algebraMap A0 K0 X) : K0[X]) = 0 := (mem_rootSet'.mp hβ).2
    have hmβ : (X ^ p - C (algebraMap A0 K0 X) : K0[X]) = minpoly K0 β :=
      minpoly.eq_of_irreducible_of_monic hirr hβ0 hmon
    have horb : β ∈ MulAction.orbit (L0 ≃ₐ[K0] L0) α :=
      (Normal.minpoly_eq_iff_mem_orbit L0).mp (hmβ.symm.trans hmin)
    obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp horb
    exact ⟨σ, by rw [← AlgEquiv.smul_def]; exact hσ⟩
  choose! f hf using hsurj
  have hinj : Function.Injective
      (fun β : (X ^ p - C (algebraMap A0 K0 X) : K0[X]).rootSet L0 => f β.1) := by
    intro β β' hββ'
    apply Subtype.ext
    rw [← hf β.1 β.2, ← hf β'.1 β'.2]
    exact congrArg (fun σ : L0 ≃ₐ[K0] L0 => σ α) hββ'
  have hle := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card, hcard] at hle
  omega

theorem finite_of_countable' {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [Countable G] : Finite G := by
  obtain ⟨g, hg⟩ := nonempty_interior_of_iUnion_of_closed (f := fun g : G => ({g} : Set G))
    (fun _ => isClosed_singleton) (by ext x; simp)
  have hopen : IsOpen ({g} : Set G) := by
    obtain ⟨z, hz⟩ := hg
    have hzg : z = g := Set.mem_singleton_iff.mp (interior_subset hz)
    subst hzg
    have hi : interior ({z} : Set G) = {z} :=
      Set.Subset.antisymm interior_subset (Set.singleton_subset_iff.2 hz)
    rw [← hi]
    exact isOpen_interior
  have h1 : IsOpen ({1} : Set G) := by
    have hpre : (fun x => g * x) ⁻¹' ({g} : Set G) = {1} := by
      ext x
      simp
    rw [← hpre]
    exact hopen.preimage (continuous_mul_left g)
  haveI := discreteTopology_of_isOpen_singleton_one h1
  exact finite_of_compact_of_discrete

theorem gal_not_countable : ¬ Countable (L0 ≃ₐ[K0] L0) := by
  intro hc
  haveI : T2Space (L0 ≃ₐ[K0] L0) := krullTopology_t2
  have hfin : Finite (L0 ≃ₐ[K0] L0) := finite_of_countable'
  exact (not_finite_iff_infinite.mpr gal_infinite) hfin

theorem disproofP : ¬ (type_of% @OMA.S_mo_316622.main) := by
  intro hmain
  obtain ⟨U, hU, -, q, -, ⟨φ⟩, -⟩ :=
    hmain A0 Set.univ isOpen_univ Set.univ_nonempty
  haveI : Countable (FundamentalGroup (OpenPoint U) q) :=
    fg_countable (Om U) (homeo U) (Om_open U hU) q
  have hc : Countable (Field.absoluteGaloisGroup K0) :=
    Function.Injective.countable φ.symm.injective
  exact gal_not_countable hc

end

end P244
end OMA.S_mo_316622

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316622.main) := OMA.S_mo_316622.P244.disproofP
