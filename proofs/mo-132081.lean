import OMAStatements.S_mo_132081

/- The crux is the polynomial finiteness assertion used in Bosch, Theorem 7.3.4:
for every commutative valuation domain R, every nonzero t in R, every n : ℕ,
and every ideal K of (R / (t))[X₁, …, Xₙ], if the quotient by K is flat as an
R / (t)-module, then K is finitely generated. -/

open OMA.S_mo_132081

open MvPolynomial

private theorem flat_principal_relation {S σ : Type*} [CommRing S]
    (K : Ideal (MvPolynomial σ S)) [Module.Flat S (MvPolynomial σ S ⧸ K)]
    (c : S) (f : MvPolynomial σ S) (h : C c * f ∈ K) :
    ∃ g ∈ K, C c * f = C c * g := by
  classical
  let q := Ideal.Quotient.mkₐ S K
  have hz : c • q f = 0 := by
    calc
      c • q f = q (c • f) := (q.toLinearMap.map_smul c f).symm
      _ = 0 := by
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        simpa only [Algebra.smul_def, algebraMap_eq] using h
  obtain ⟨k, a, y, h₁, h₂⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
      (ι := Unit) (f := fun _ => c) (x := fun _ => q f) (by simpa using hz)
  have lift (i : Fin k) : ∃ z, q z = y i := Ideal.Quotient.mk_surjective _
  choose z hz using lift
  let g := f - ∑ i, C (a () i) * z i
  refine ⟨g, Ideal.Quotient.eq_zero_iff_mem.mp ?_, ?_⟩
  · change q g = 0
    dsimp [g]
    rw [map_sub, map_sum, sub_eq_zero.mpr]
    simpa only [← algebraMap_eq, ← Algebra.smul_def, map_smul, hz] using h₁ ()
  · dsimp [g]
    rw [mul_sub, Finset.mul_sum]
    have hzero (i : Fin k) : C c * (C (a () i) * z i) = 0 := by
      rw [← mul_assoc, ← map_mul, show c * a () i = 0 by simpa using h₂ i, map_zero, zero_mul]
    simp [hzero]

private theorem valuation_finset_dvd_min {R : Type*} [CommRing R] [IsDomain R]
    [ValuationRing R] (F : Finset R) (hne : F.Nonempty) :
    ∃ c ∈ F, ∀ x ∈ F, c ∣ x := by
  classical
  induction F using Finset.induction_on with
  | empty => simp at hne
  | @insert a F ha ih =>
    by_cases hF : F.Nonempty
    · obtain ⟨c, hc, hcd⟩ := ih hF
      rcases ValuationRing.dvd_total a c with hac | hca
      · exact ⟨a, Finset.mem_insert_self _ _, fun x hx =>
          (Finset.mem_insert.mp hx).elim (fun h => h ▸ dvd_refl a)
            (fun hx => hac.trans (hcd x hx))⟩
      · exact ⟨c, Finset.mem_insert_of_mem hc, fun x hx =>
          (Finset.mem_insert.mp hx).elim (fun h => h ▸ hca) (hcd x)⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF]
      exact ⟨a, by simp, by simp⟩

private theorem coeff_dvd_iff {R σ : Type*} [CommRing R] (c : R) (f : MvPolynomial σ R) :
    (∀ i, c ∣ coeff i f) ↔ ∃ g, f = C c * g := by
  classical
  constructor
  · intro h
    choose a ha using h
    refine ⟨∑ i ∈ f.support, monomial i (a i), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [← support_sum_monomial_coeff f]
    apply Finset.sum_congr rfl
    intro i _
    rw [ha i, C_mul_monomial]
  · rintro ⟨g, rfl⟩ i
    exact ⟨_, coeff_C_mul _ _ _⟩

private theorem valuation_content {R σ : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    (f : MvPolynomial σ R) (hf : f ≠ 0) :
    ∃ (c : R) (g : MvPolynomial σ R), c ≠ 0 ∧ f = C c * g ∧ ∃ i, coeff i g = 1 := by
  classical
  obtain ⟨c, hc, hd⟩ := valuation_finset_dvd_min (f.support.image fun i => coeff i f)
    ((support_nonempty.mpr hf).image _)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
  have hne := mem_support_iff.mp hi
  obtain ⟨g, hg⟩ := (coeff_dvd_iff _ f).mp fun j => by
    by_cases hj : j ∈ f.support
    · exact hd _ (Finset.mem_image_of_mem _ hj)
    · rw [notMem_support_iff.mp hj]
      exact dvd_zero _
  refine ⟨_, g, hne, hg, i, ?_⟩
  have hh := congrArg (coeff i) hg
  rw [coeff_C_mul] at hh
  exact mul_left_cancel₀ hne (hh.symm.trans (mul_one _).symm)

/- Eliminate selected coordinates over the local ring. The same coordinates
detect every residue vector on the given finite set. -/
private theorem coordinate_elimination {R M ι : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] (ev : ι → M →ₗ[R] R) (F : Finset ι) :
    ∀ L : Submodule R M, ∃ P : Finset ι, P ⊆ F ∧
      (∀ x : M, ∃ l ∈ L, ∀ i ∈ P, ev i (x - l) = 0) ∧
      (∀ l ∈ L, (∀ i ∈ P, ev i l ∈ IsLocalRing.maximalIdeal R) →
        ∀ i ∈ F, ev i l ∈ IsLocalRing.maximalIdeal R) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro L
    exact ⟨∅, by simp, fun _ => ⟨0, L.zero_mem, by simp⟩, by simp⟩
  | @insert a F ha ih =>
    intro L
    by_cases h : ∃ l ∈ L, ev a l ∉ IsLocalRing.maximalIdeal R
    · obtain ⟨z, hz, hza⟩ := h
      obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hza
      let e : M := (↑u⁻¹ : R) • z
      have he : e ∈ L := L.smul_mem _ hz
      have hea : ev a e = 1 := by simp [e, ← hu]
      let L' := L ⊓ (ev a).ker
      obtain ⟨P, hP, hex, hinj⟩ := ih L'
      refine ⟨insert a P, Finset.insert_subset_insert a hP, ?_, ?_⟩
      · intro x
        obtain ⟨l, hl, hlP⟩ := hex (x - ev a x • e)
        refine ⟨ev a x • e + l, L.add_mem (L.smul_mem _ he) hl.1, ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with hia | hi
        · subst i
          have hla : ev a l = 0 := hl.2
          simp [hea, hla]
        · simpa only [sub_add_eq_sub_sub] using hlP i hi
      · intro l hl hlP i hi
        have hla : ev a l ∈ IsLocalRing.maximalIdeal R := hlP a (Finset.mem_insert_self _ _)
        rcases Finset.mem_insert.mp hi with hia | hi
        · subst i
          exact hla
        · have hmem (j : ι) : ev j (ev a l • e) ∈ IsLocalRing.maximalIdeal R := by
            rw [map_smul, smul_eq_mul]
            rw [mul_comm]
            exact (IsLocalRing.maximalIdeal R).mul_mem_left _ hla
          have hl' : l - ev a l • e ∈ L' :=
            ⟨L.sub_mem hl (L.smul_mem _ he), by simp [LinearMap.mem_ker, hea]⟩
          have hP' (j : ι) (hj : j ∈ P) :
              ev j (l - ev a l • e) ∈ IsLocalRing.maximalIdeal R := by
            rw [map_sub]
            exact (IsLocalRing.maximalIdeal R).sub_mem (hlP j (Finset.mem_insert_of_mem hj)) (hmem j)
          have hh := (IsLocalRing.maximalIdeal R).add_mem (hinj _ hl' hP' i hi) (hmem i)
          simpa using hh
    · obtain ⟨P, hP, hex, hinj⟩ := ih L
      refine ⟨P, hP.trans (Finset.subset_insert _ _), hex, ?_⟩
      intro l hl hlP i hi
      rcases Finset.mem_insert.mp hi with hia | hi
      · subst i
        exact not_not.mp (fun hla => h ⟨l, hl, hla⟩)
      · exact hinj l hl hlP i hi

private theorem option_degree {σ : Type*} [Fintype σ] (e : Option σ →₀ ℕ) :
    e.degree = e none + e.some.degree := by
  classical
  simp only [Finsupp.degree_eq_sum, Fintype.sum_option, Finsupp.some_apply]

private noncomputable def homogenizeAt {σ R : Type*} [CommRing R]
    (d : ℕ) (f : MvPolynomial σ R) : MvPolynomial (Option σ) R :=
  ∑ e ∈ f.support, monomial (e.optionElim (d - e.degree)) (coeff e f)

private noncomputable def dehomogenize (σ R : Type*) [CommRing R] :
    MvPolynomial (Option σ) R →+* MvPolynomial σ R :=
  (Polynomial.evalRingHom 1).comp (optionEquivLeft R σ).toRingHom

private theorem dehomogenize_monomial {σ R : Type*} [CommRing R]
    (e : Option σ →₀ ℕ) (r : R) :
    dehomogenize σ R (monomial e r) = monomial e.some r := by
  simp [dehomogenize, optionEquivLeft_monomial]

private theorem dehomogenize_homogenizeAt {σ R : Type*} [CommRing R]
    (d : ℕ) (f : MvPolynomial σ R) : dehomogenize σ R (homogenizeAt d f) = f := by
  classical
  simp only [homogenizeAt, map_sum, dehomogenize_monomial, Finsupp.some_optionElim,
    support_sum_monomial_coeff]

private theorem homogenizeAt_grading {σ R : Type*} [Fintype σ] [CommRing R]
    (d : ℕ) (f : MvPolynomial σ R) (hf : f.totalDegree ≤ d) : (homogenizeAt d f).IsHomogeneous d := by
  classical
  change homogenizeAt d f ∈ homogeneousSubmodule (Option σ) R d
  apply Submodule.sum_mem
  intro e he
  apply isHomogeneous_monomial
  rw [option_degree, Finsupp.optionElim_apply_none, Finsupp.some_optionElim]
  have h := (Finset.le_sup (f := fun e : σ →₀ ℕ => e.degree) he).trans hf
  omega

private theorem homogeneous_dehomogenize_mem_span {σ k ι : Type*} [Fintype σ]
    [CommRing k] [Fintype ι] (H : ι → MvPolynomial (Option σ) k) (b : ι → ℕ)
    (hH : ∀ i, (H i).IsHomogeneous (b i)) (d : ℕ)
    (f : MvPolynomial (Option σ) k) (hf : f.IsHomogeneous d)
    (hm : f ∈ Ideal.span (Set.range H)) :
    dehomogenize σ k f ∈ Submodule.span k
      {p | ∃ (i : ι) (e : σ →₀ ℕ), e.degree + b i ≤ d ∧
        p = monomial e 1 * dehomogenize σ k (H i)} := by
  classical
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun (R := MvPolynomial (Option σ) k) (v := H)).mp
    (show f ∈ Submodule.span (MvPolynomial (Option σ) k) (Set.range H) from hm)
  let W := Submodule.span k
    {p | ∃ (i : ι) (e : σ →₀ ℕ), e.degree + b i ≤ d ∧
      p = monomial e 1 * dehomogenize σ k (H i)}
  change dehomogenize σ k f ∈ W
  rw [← homogeneousComponent_eq_self hf, ← hv, map_sum, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [smul_eq_mul]
  rw [← support_sum_monomial_coeff (v i), Finset.sum_mul, map_sum, map_sum]
  apply Submodule.sum_mem
  intro e _
  have hh := (isHomogeneous_monomial (σ := Option σ) (coeff e (v i)) (rfl : e.degree = e.degree)).mul (hH i)
  rw [homogeneousComponent_of_mem hh]
  split
  · rename_i he
    rw [map_mul, dehomogenize_monomial]
    have hmono : monomial e.some (coeff e (v i)) = C (coeff e (v i)) * monomial e.some 1 := by
      rw [C_mul_monomial, mul_one]
    rw [hmono, mul_assoc, ← algebraMap_eq, ← Algebra.smul_def]
    apply W.smul_mem
    apply Submodule.subset_span
    refine ⟨i, e.some, ?_, rfl⟩
    rw [option_degree] at he
    omega
  · simpa using W.zero_mem

/- Adjoin a homogenizing variable and take finite generators over the residue
field. The degree bound is imposed before mapping to that field. -/
private theorem bounded_generators {R S k σ : Type*} [CommRing R] [CommRing S]
    [Field k] [Fintype σ] (p : R →+* S) (hp : Function.Surjective p) (q : S →+* k) (J : Ideal (MvPolynomial σ R)) :
    ∃ (j : ℕ) (g : Fin j → MvPolynomial σ R) (b : Fin j → ℕ),
      (∀ i, g i ∈ J ∧ (map p (g i)).totalDegree ≤ b i) ∧
      ∀ d f, map p f ∈ J.map (map p) → (map p f).totalDegree ≤ d →
        map (q.comp p) f ∈ Submodule.span k
          {v | ∃ (i : Fin j) (e : σ →₀ ℕ), e.degree + b i ≤ d ∧
            v = monomial e 1 * map (q.comp p) (g i)} := by
  classical
  let T : Set (MvPolynomial (Option σ) k) :=
    {h | ∃ (d : ℕ) (f : MvPolynomial σ R), f ∈ J ∧ (map p f).totalDegree ≤ d ∧
      h = homogenizeAt d (map (q.comp p) f)}
  have hfg : (Ideal.span T).FG := IsNoetherian.noetherian _
  obtain ⟨V, hVT, hV⟩ := (Submodule.fg_span_iff_fg_span_finset_subset T).mp hfg
  let j := V.card
  let E : Fin j ≃ V := (Fintype.equivFinOfCardEq (by simp [j])).symm
  have hm (i : Fin j) : (E i).val ∈ T := hVT (E i).property
  choose b g hg hd he using hm
  refine ⟨j, g, b, fun i => ⟨hg i, hd i⟩, ?_⟩
  intro d f hf hfd
  obtain ⟨f', hf', hf'e⟩ := (Ideal.mem_map_iff_of_surjective _ (map_surjective _ hp)).mp hf
  have hmap (f : MvPolynomial σ R) : map (q.comp p) f = map q (map p f) := by
    exact (map_map p q f).symm
  have heq : map (q.comp p) f' = map (q.comp p) f := by simp only [hmap, hf'e]
  let F := homogenizeAt d (map (q.comp p) f)
  have hFT : F ∈ T := ⟨d, f', hf', hf'e.symm ▸ hfd, congrArg (homogenizeAt d) heq.symm⟩
  have hFV : F ∈ Ideal.span (Set.range fun i => (E i).val) := by
    rw [show Set.range (fun i => (E i).val) = (V : Set _) by
      ext v
      constructor
      · rintro ⟨i, rfl⟩
        exact (E i).property
      · intro hv
        obtain ⟨i, hi⟩ := E.surjective ⟨v, hv⟩
        exact ⟨i, congrArg Subtype.val hi⟩]
    change F ∈ Submodule.span (MvPolynomial (Option σ) k) (V : Set _)
    rw [← hV]
    exact Submodule.subset_span hFT
  have hgrade (f : MvPolynomial σ R) (d : ℕ) (hh : (map p f).totalDegree ≤ d) :
      (homogenizeAt d (map (q.comp p) f)).IsHomogeneous d :=
    homogenizeAt_grading _ _ (by rw [hmap]; exact (Finset.sup_mono (support_map_subset q _)).trans hh)
  have hres := homogeneous_dehomogenize_mem_span (fun i => (E i).val) b
    (fun i => he i ▸ hgrade _ _ (hd i)) d F (hgrade _ _ hfd) hFV
  simpa only [F, he, dehomogenize_homogenizeAt] using hres

private theorem valuation_radical_prime {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    (I : Ideal R) (hI : I ≠ ⊤) : I.radical.IsPrime := by
  refine ⟨fun h => hI (Ideal.radical_eq_top.mp h), ?_⟩
  intro x y hxy
  rcases ValuationRing.dvd_total x y with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · right
    apply Ideal.mem_radical_of_pow_mem (m := 2)
    have he : (x * z) ^ 2 = (x * (x * z)) * z := by ring
    rw [he]
    exact I.radical.mul_mem_right _ hxy
  · left
    apply Ideal.mem_radical_of_pow_mem (m := 2)
    have he : (y * z) ^ 2 = ((y * z) * y) * z := by ring
    rw [he]
    exact I.radical.mul_mem_right _ hxy

private theorem radical_division {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    (p : Ideal R) (hp : p.IsPrime) {s c : R} (hs : s ∈ p) (h : ¬ s ∣ c * c) :
    ∃ u ∈ p, s = c * u := by
  rcases ValuationRing.dvd_total c s with ⟨u, hu⟩ | hsc
  · refine ⟨u, ?_, hu⟩
    by_contra hnu
    have hc : c ∈ p := (hp.mem_or_mem (hu ▸ hs : c * u ∈ p)).resolve_right hnu
    rcases ValuationRing.dvd_total u c with ⟨v, hv⟩ | huc
    · apply h
      refine ⟨v, ?_⟩
      rw [hu, mul_assoc, ← hv]
    · exact hnu (p.mem_of_dvd huc hc)
  · exact (h (hsc.trans (dvd_mul_right _ _))).elim

private theorem iterate_principal {R σ : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    (s : R) (N : ℕ) (L J : Ideal (MvPolynomial σ R)) (hLJ : L ≤ J)
    (hN : C (s ^ N) ∈ L)
    (step : ∀ f ∈ J, ∃ l ∈ L, ∃ c : R, s ∣ c * c ∧
      ∃ g ∈ J, f = l + C c * g) :
    J ≤ L := by
  -- Two successive content factors have product divisible by s.
  have step' (f : MvPolynomial σ R) (hf : f ∈ J) :
      ∃ l ∈ L, ∃ g ∈ J, f = l + C s * g := by
    obtain ⟨l, hl, c, hc, g, hg, rfl⟩ := step f hf
    obtain ⟨l', hl', c', hc', g', hg', rfl⟩ := step g hg
    have hmul : s ∣ c * c' := by
      rcases ValuationRing.dvd_total c c' with hcc | hcc
      · exact hc.trans (mul_dvd_mul_left c hcc)
      · exact hc'.trans (mul_dvd_mul_right hcc c')
    obtain ⟨u, hu⟩ := hmul
    refine ⟨l + C c * l', L.add_mem hl (L.mul_mem_left _ hl'), C u * g', J.mul_mem_left _ hg', ?_⟩
    rw [mul_add, ← mul_assoc, ← map_mul, hu, map_mul, add_assoc, mul_assoc]
  have iter (n : ℕ) (f : MvPolynomial σ R) (hf : f ∈ J) :
      ∃ l ∈ L, ∃ g ∈ J, f = l + C (s ^ n) * g := by
    induction n generalizing f with
    | zero => exact ⟨0, L.zero_mem, f, hf, by simp⟩
    | succ n ih =>
      obtain ⟨l, hl, g, hg, rfl⟩ := step' f hf
      obtain ⟨v, hv, g', hg', rfl⟩ := ih _ hg
      refine ⟨l + C s * v, L.add_mem hl (L.mul_mem_left _ hv), g', hg', ?_⟩
      rw [pow_succ', map_mul, mul_add, mul_assoc, add_assoc]
  intro f hf
  obtain ⟨l, hl, g, _, rfl⟩ := iter N f hf
  exact L.add_mem hl (L.mul_mem_right _ hN)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem polynomial_quotient_fg {R : Type*} [CommRing R] [IsDomain R]
    [ValuationRing R] (t : R) (ht : t ≠ 0) (n : ℕ)
    (K : Ideal (MvPolynomial (Fin n) (R ⧸ Ideal.span {t})))
    [Module.Flat (R ⧸ Ideal.span {t}) (MvPolynomial (Fin n) (R ⧸ Ideal.span {t}) ⧸ K)] :
    K.FG := by
  classical
  let σ := Fin n
  let P := MvPolynomial σ R
  let I : Ideal R := Ideal.span {t}
  by_cases hI : I = ⊤
  · haveI : Subsingleton (R ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr hI
    haveI : Subsingleton (MvPolynomial σ (R ⧸ I)) := inferInstance
    have hK : K = ⊥ := Subsingleton.elim _ _
    rw [hK]
    exact Submodule.fg_bot
  let p := I.radical
  let m := IsLocalRing.maximalIdeal R
  have hp : p.IsPrime := valuation_radical_prime I hI
  have hpm : p ≤ m := IsLocalRing.le_maximalIdeal hp.ne_top
  let π := Ideal.Quotient.mk p
  letI : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  let q : R ⧸ p →+* R ⧸ m := Ideal.Quotient.factor hpm
  have hqp : q.comp π = Ideal.Quotient.mk m := Ideal.Quotient.factor_comp_mk hpm
  let ρ : P →+* MvPolynomial σ (R ⧸ I) := map (Ideal.Quotient.mk I)
  have hρ : Function.Surjective ρ := map_surjective _ Ideal.Quotient.mk_surjective
  let J := K.comap ρ
  have hker : RingHom.ker ρ = Ideal.span {C t} := by
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro h
      exact (coeff_dvd_iff t f).mp (fun e => by
        apply Ideal.mem_span_singleton.mp
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        change Ideal.Quotient.mk I (coeff e f) = 0
        rw [← coeff_map]
        change coeff e (ρ f) = 0
        rw [h, coeff_zero])
    · rintro ⟨g, rfl⟩
      rw [map_mul]
      have htzero : Ideal.Quotient.mk I t = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      change map (Ideal.Quotient.mk I) (C t) * ρ g = 0
      rw [map_C, htzero, map_zero, zero_mul]
  have htJ : C t ∈ J := by
    have htker : C t ∈ RingHom.ker ρ := hker.symm ▸ Ideal.mem_span_singleton_self _
    change ρ (C t) ∈ K
    rw [RingHom.mem_ker.mp htker]
    exact K.zero_mem
  obtain ⟨j, g, b, hg, hgen⟩ :=
    bounded_generators (σ := σ) π Ideal.Quotient.mk_surjective q J
  let L : Ideal P := Ideal.span (insert (C t) (Set.range g))
  have hLJ : L ≤ J := Ideal.span_le.mpr (by
    rintro f (rfl | ⟨i, rfl⟩)
    · exact htJ
    · exact (hg i).1)
  have hLt : C t ∈ L := Ideal.subset_span (Set.mem_insert _ _)
  let F : Finset R := insert t
    (Finset.univ.biUnion fun i : Fin j =>
      (((g i).support.filter fun e => b i < e.degree).image fun e => coeff e (g i)))
  have htp : t ∈ p := Ideal.le_radical (Ideal.mem_span_singleton_self t)
  have hFp (x : R) (hx : x ∈ F) : x ∈ p := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact htp
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [← coeff_map]
      exact coeff_eq_zero_of_totalDegree_lt ((hg i).2.trans_lt (Finset.mem_filter.mp he).2)
  obtain ⟨s, hsF, hs⟩ := valuation_finset_dvd_min F ⟨t, Finset.mem_insert_self _ _⟩
  have hsp : s ∈ p := hFp s hsF
  have hst : s ∣ t := hs t (Finset.mem_insert_self _ _)
  obtain ⟨N, hN⟩ := (show ∃ N : ℕ, s ^ N ∈ I from hsp)
  have hsN : C (s ^ N) ∈ L := by
    rcases Ideal.mem_span_singleton.mp hN with ⟨v, hv⟩
    rw [hv, map_mul]
    exact L.mul_mem_right _ hLt
  have htail (i : Fin j) (e : σ →₀ ℕ) (he : b i < e.degree) : s ∣ coeff e (g i) := by
    by_cases h : e ∈ (g i).support
    · apply hs
      apply Finset.mem_insert_of_mem
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨h, he⟩)⟩
    · simp [notMem_support_iff.mp h]
  have hLfg : L.FG := by
    use insert (C t) (Finset.univ.image g)
    simp [L]
  suffices hJL : J ≤ L by
    have hEq : J = L := le_antisymm hJL hLJ
    have hm : J.map ρ = K := Ideal.map_comap_of_surjective ρ hρ K
    rw [← hm, hEq]
    exact hLfg.map ρ
  apply iterate_principal s N L J hLJ hsN
  intro f hf
  let d := f.totalDegree
  -- Corrections may have higher-degree terms with coefficients divisible by s.
  let V : Submodule R P :=
    { carrier := {f | f ∈ L ∧ ∀ e : σ →₀ ℕ, d < e.degree → s ∣ coeff e f}
      zero_mem' := ⟨L.zero_mem, by simp⟩
      add_mem' := by
        intro a b ha hb
        exact ⟨L.add_mem ha.1 hb.1, fun e he => by
          rw [coeff_add]
          exact dvd_add (ha.2 e he) (hb.2 e he)⟩
      smul_mem' := by
        intro c x hx
        change c • x ∈ L ∧ _
        constructor
        · rw [Algebra.smul_def]
          exact L.mul_mem_left _ hx.1
        · intro e he
          rw [coeff_smul, smul_eq_mul]
          exact (hx.2 e he).trans (dvd_mul_left _ _) }
  have hvshift (i : Fin j) (e : σ →₀ ℕ) (he : e.degree + b i ≤ d) :
      monomial e 1 * g i ∈ V := by
    refine ⟨L.mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))), ?_⟩
    intro a ha
    rw [mul_comm, coeff_mul_monomial']
    split
    · rename_i hh
      rw [mul_one]
      apply htail
      have hdeg := congrArg (Finsupp.degree (σ := σ)) (tsub_add_cancel_of_le hh)
      rw [map_add] at hdeg
      omega
    · exact dvd_zero _
  have hres (h : P) (hj : map π h ∈ J.map (map π)) (hd : (map π h).totalDegree ≤ d) :
      ∃ l ∈ V, map (q.comp π) l = map (q.comp π) h := by
    have hn := hgen d h hj hd
    refine Submodule.span_induction (p := fun x _ => ∃ l ∈ V, map (q.comp π) l = x) ?_ ?_ ?_ ?_ hn
    · rintro x ⟨i, e, he, rfl⟩
      exact ⟨_, hvshift i e he, by rw [map_mul, map_monomial, map_one]⟩
    · exact ⟨0, V.zero_mem, map_zero _⟩
    · rintro a b _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x + y, V.add_mem hx hy, map_add _ _ _⟩
    · rintro c _ _ ⟨x, hx, rfl⟩
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective c
      refine ⟨r • x, V.smul_mem _ hx, ?_⟩
      rw [Algebra.smul_def r x, Algebra.smul_def c (map (q.comp π) x)]
      change map (q.comp π) (C r * x) = C c * map (q.comp π) x
      rw [map_mul, map_C, hqp, hr]
  let D := (Finsupp.finite_of_degree_le (σ := σ) d).toFinset
  have hD (e : σ →₀ ℕ) : e ∈ D ↔ e.degree ≤ d := by simp [D]
  obtain ⟨E, hED, hElift, hEtest⟩ := coordinate_elimination (fun e => lcoeff R e) D V
  obtain ⟨l, hl, hEl⟩ := hElift f
  let r := f - l
  have hrJ : r ∈ J := J.sub_mem hf (hLJ hl.1)
  by_cases hr : r = 0
  · exact ⟨l, hl.1, 0, by simp, 0, J.zero_mem, by simpa using sub_eq_zero.mp hr⟩
  obtain ⟨c, h, hc, hch, e₀, he₀⟩ := valuation_content r hr
  have hK : C ((Ideal.Quotient.mk I) c) * ρ h ∈ K := by
    change ρ r ∈ K at hrJ
    rw [hch, map_mul] at hrJ
    change map (Ideal.Quotient.mk I) (C c) * ρ h ∈ K at hrJ
    rw [map_C] at hrJ
    exact hrJ
  obtain ⟨v, hv, heq⟩ := flat_principal_relation K _ (ρ h) hK
  obtain ⟨h', hh'⟩ := hρ v
  have hhJ : h' ∈ J := show ρ h' ∈ K by rw [hh']; exact hv
  have hdiff : r - C c * h' ∈ RingHom.ker ρ := by
    rw [RingHom.mem_ker, hch, map_sub, map_mul, map_mul, hh', sub_eq_zero]
    change map (Ideal.Quotient.mk I) (C c) * ρ h = map (Ideal.Quotient.mk I) (C c) * v
    rw [map_C]
    exact heq
  have hdiff' : r - C c * h' ∈ Ideal.span {C t} := hker ▸ hdiff
  refine ⟨l + (r - C c * h'), L.add_mem hl.1 (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hLt) hdiff'),
    c, ?_, h', hhJ, by dsimp [r]; abel⟩
  -- If s does not divide the square of the content, division by the content
  -- preserves the degree bound modulo p. The chosen coordinates then detect
  -- the residue of the normalized relation, which has a coefficient equal to one.
  by_contra hcs
  obtain ⟨u, hu, hsu⟩ := radical_division p hp hsp hcs
  have hdivide (x : R) (hx : s ∣ c * x) : x ∈ p := by
    obtain ⟨w, hw⟩ := hx
    rw [hsu, mul_assoc] at hw
    rw [mul_left_cancel₀ hc hw]
    exact p.mul_mem_right _ hu
  have hhigh (e : σ →₀ ℕ) (he : d < e.degree) : coeff e h ∈ p := by
    apply hdivide
    rw [← coeff_C_mul, ← hch]
    change s ∣ coeff e (f - l)
    rw [coeff_sub, coeff_eq_zero_of_totalDegree_lt he, zero_sub]
    exact dvd_neg.mpr (hl.2 e he)
  have hmh : map π h = map π h' := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    ext e
    rw [coeff_map, coeff_zero]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply hdivide
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hdiff'
    have hcoe := congrArg (coeff e) hw
    simp only [hch, coeff_sub, coeff_C_mul, ← mul_sub] at hcoe
    exact hst.trans ⟨_, hcoe⟩
  have hdeg : (map π h).totalDegree ≤ d := by
    apply Finset.sup_le
    intro e he
    by_contra! hgt
    apply mem_support_iff.mp he
    rw [coeff_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hhigh e hgt)
  obtain ⟨w, hw, hweq⟩ := hres h (hmh.symm ▸ Ideal.mem_map_of_mem _ hhJ) hdeg
  have hcoe (e : σ →₀ ℕ) : Ideal.Quotient.mk m (coeff e w) = Ideal.Quotient.mk m (coeff e h) := by
    simpa only [coeff_map, hqp] using congrArg (coeff e) hweq
  have hEzero (e : σ →₀ ℕ) (he : e ∈ E) : coeff e h = 0 := by
    apply mul_left_cancel₀ hc
    have hh := hEl e he
    change coeff e r = 0 at hh
    simpa only [← coeff_C_mul, ← hch, mul_zero] using hh
  have hEm (e : σ →₀ ℕ) (he : e ∈ E) : coeff e w ∈ m := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [hcoe, hEzero e he, map_zero]
  have he₀D : e₀ ∈ D := by
    apply (hD e₀).mpr
    by_contra! hgt
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ (he₀ ▸ hhigh e₀ hgt) isUnit_one)
  have hzero : Ideal.Quotient.mk m (coeff e₀ w) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hEtest w hw hEm e₀ he₀D)
  rw [hcoe, he₀, map_one] at hzero
  exact one_ne_zero hzero

private theorem fg_of_reduction {B D : Type*} [CommRing B] [CommRing D]
    (π : B) [IsAdicComplete (Ideal.span {π}) B] (J : Ideal B) (q : B →+* D)
    (hq : Function.Surjective q) (hker : RingHom.ker q = Ideal.span {π})
    (hsat : ∀ x, π * x ∈ J → x ∈ J) (hfg : (J.map q).FG) : J.FG := by
  classical
  obtain ⟨s, hs⟩ := hfg
  have lift_mem (i : s) : ∃ b : B, b ∈ J ∧ q b = i.val := by
    apply (Ideal.mem_map_iff_of_surjective q hq).mp
    rw [← hs]
    exact Ideal.subset_span i.property
  choose g hg hqg using lift_mem
  have hgq : (s : Set D) = Set.range (fun i : s => q (g i)) := by
    ext d
    simp [hqg]
  have step (x : J) : ∃ (u : s → B) (y : J),
      x.val = (∑ i, u i * g i) + π * y.val := by
    have hx : q x.val ∈ Ideal.span (Set.range (fun i : s => q (g i))) := by
      rw [← hgq, hs]
      exact Ideal.mem_map_of_mem q x.property
    obtain ⟨v, hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
    choose u hu using (fun i : s => hq (v i))
    have hw : x.val - ∑ i, u i * g i ∈ RingHom.ker q := by
      rw [RingHom.mem_ker, map_sub, map_sum, sub_eq_zero]
      simpa only [map_mul, hu] using hv.symm
    rw [hker, Ideal.mem_span_singleton] at hw
    obtain ⟨y, hy⟩ := hw
    have hJ : π * y ∈ J := by
      rw [← hy]
      exact J.sub_mem x.property (Ideal.sum_mem J fun i _ => J.mul_mem_left _ (hg i))
    exact ⟨u, ⟨y, hsat y hJ⟩, by linear_combination hy⟩
  choose u next hstep using step
  let L := Ideal.span (Set.range g)
  have hL : L ≤ J := Ideal.span_le.mpr (Set.range_subset_iff.mpr hg)
  suffices J ≤ L by
    rw [le_antisymm this hL]
    exact Submodule.fg_span (Set.finite_range g)
  intro x hx
  let r : ℕ → J := fun n => (next^[n]) ⟨x, hx⟩
  have hr (n : ℕ) : r (n + 1) = next (r n) := Function.iterate_succ_apply' next n _
  let a (n : ℕ) (i : s) : B := ∑ k ∈ Finset.range n, π ^ k * u (r k) i
  have ha (n : ℕ) (i : s) :
      a (n + 1) i = a n i + π ^ n * u (r n) i := by simp [a, Finset.sum_range_succ]
  have hp (n : ℕ) :
      x = (∑ i, a n i * g i) + π ^ n * (r n).val := by
    induction n with
    | zero => simp [a, r]
    | succ n ih =>
      simp only [ha, add_mul, Finset.sum_add_distrib, hr, pow_succ]
      rw [ih]
      have he := hstep (r n)
      simp only [mul_assoc, ← Finset.mul_sum]
      linear_combination π ^ n * he
  have mod_iff (n : ℕ) (b c : B) :
      b ≡ c [SMOD ((Ideal.span {π}) ^ n • ⊤ : Submodule B B)] ↔ π ^ n ∣ b - c := by
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
  have hc (i : s) : ∃ z : B, ∀ n, π ^ n ∣ a n i - z := by
    have hcauchy {m n : ℕ} (hmn : m ≤ n) : π ^ m ∣ a m i - a n i := by
      induction n, hmn using Nat.le_induction with
      | base => simp
      | succ n hmn ih =>
        rw [ha, sub_add_eq_sub_sub]
        exact dvd_sub ih ((pow_dvd_pow π hmn).trans (dvd_mul_right _ _))
    have hcauchy' : ∀ {m n}, m ≤ n →
        a m i ≡ a n i [SMOD ((Ideal.span {π}) ^ m • ⊤ : Submodule B B)] :=
      fun {m n} hmn => (mod_iff m _ _).2 (hcauchy hmn)
    obtain ⟨z, hz⟩ := IsPrecomplete.prec inferInstance hcauchy'
    exact ⟨z, fun n => (mod_iff n _ _).1 (hz n)⟩
  choose z hz using hc
  have he : x = ∑ i, z i * g i := by
    rw [IsHausdorff.eq_iff_smodEq (I := Ideal.span {π})]
    intro n
    apply (mod_iff n _ _).2
    have hsum : π ^ n ∣ ∑ i, (a n i - z i) * g i :=
      Finset.dvd_sum fun i _ => (hz i n).trans (dvd_mul_right _ _)
    rw [hp n]
    simp only [sub_mul, Finset.sum_sub_distrib] at hsum
    convert dvd_add hsum (dvd_mul_right (π ^ n) (r n).val) using 1 <;> ring
  exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨z, he.symm⟩

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 500000 in
theorem OMA.solution : type_of% @OMA.S_mo_132081.main := by
  classical
  intro R A _ _ _ I hI hne _ _ _ hP hflat
  obtain ⟨n, J, ⟨e⟩⟩ := hP
  refine ⟨n, J, ?_, ⟨e⟩⟩
  letI : Module.Flat R (RestrictedPowerSeries I n ⧸ J) :=
    Module.Flat.of_linearEquiv e.toLinearEquiv
  have hpr := IsBezout.isPrincipal_of_FG I hI
  obtain ⟨t, ht⟩ := hpr
  change I = Ideal.span {t} at ht
  have ht0 : t ≠ 0 := fun hz => hne (ht.symm ▸ Ideal.span_singleton_eq_bot.mpr hz)
  subst I
  let P := MvPolynomial (Fin n) R
  let I : Ideal R := Ideal.span {t}
  let U : Ideal P := I.map (algebraMap R P)
  let B := RestrictedPowerSeries I n
  let π : B := algebraMap R B t
  have hU : U.FG := hI.map _
  have hUmap : U.map (algebraMap P B) = Ideal.span {π} := by
    change (I.map (algebraMap R P)).map (algebraMap P B) = _
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R P B]
    simp [I, π, Ideal.map_span]
  letI : IsAdicComplete (Ideal.span {π}) B := by
    rw [← hUmap]
    exact (IsAdicComplete.map_algebraMap_iff U B).mpr (AdicCompletion.isAdicComplete hU)
  let q := (AdicCompletion.evalOneₐ U).toRingHom
  have hq : Function.Surjective q := AdicCompletion.evalOneₐ_surjective U
  have hker : RingHom.ker q = Ideal.span {π} :=
    (AdicCompletion.ker_evalOneₐ_eq_map U hU).trans hUmap
  have hsat (x : B) (hx : π * x ∈ J) : x ∈ J := by
    have hmul : t • (Ideal.Quotient.mk J x) = 0 := by
      rw [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((smul_eq_zero.mp hmul).resolve_left ht0)
  apply fg_of_reduction π J q hq hker hsat
  let C := B ⧸ J
  let IE : Ideal C := I.map (algebraMap R C)
  let E := C ⧸ IE
  letI : Algebra (R ⧸ I) E := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  letI : Module.Flat (R ⧸ I) E :=
    Module.Flat.of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C I).toLinearEquiv
  let p : B →ₐ[R] E := (Ideal.Quotient.mkₐ R IE).comp (Ideal.Quotient.mkₐ R J)
  have hp : Function.Surjective p :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hpker : RingHom.ker p.toRingHom = RingHom.ker q ⊔ J := by
    have hmap : IE = (Ideal.span {π}).map (Ideal.Quotient.mk J) := by
      change (Ideal.span {t}).map (algebraMap R (B ⧸ J)) = _
      simp only [Ideal.map_span, Set.image_singleton]
      rfl
    change RingHom.ker ((Ideal.Quotient.mk IE).comp (Ideal.Quotient.mk J)) = _
    rw [← RingHom.comap_ker, Ideal.mk_ker, hmap, Ideal.comap_map_of_surjective _
      Ideal.Quotient.mk_surjective, ← RingHom.ker, Ideal.mk_ker, hker]
  let qA : B →ₐ[R] P ⧸ U := (AdicCompletion.evalOneₐ U).restrictScalars R
  have hle : RingHom.ker qA.toRingHom ≤ RingHom.ker p.toRingHom := by
    rw [hpker]
    exact le_sup_left
  let f := AlgHom.liftOfSurjective qA hq p hle
  have hf : Function.Surjective f := AlgHom.liftOfSurjective_surjective qA hq p hle hp
  have hfker : RingHom.ker f.toRingHom = J.map q := by
    apply Ideal.comap_injective_of_surjective q hq
    rw [Ideal.comap_map_of_surjective q hq, RingHom.comap_ker]
    change RingHom.ker (f.comp qA).toRingHom = _
    rw [show f.comp qA = p from AlgHom.liftOfSurjective_comp .., hpker]
    exact sup_comm _ _
  let eP : MvPolynomial (Fin n) (R ⧸ I) ≃ₐ[R] P ⧸ U :=
    MvPolynomial.quotientEquivQuotientMvPolynomial I
  let fR := f.comp eP.toAlgHom
  let fK : MvPolynomial (Fin n) (R ⧸ I) →ₐ[R ⧸ I] E :=
    { fR with
      commutes' := by
        intro a
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact fR.commutes r }
  have hfK : Function.Surjective fK := hf.comp eP.surjective
  let K := RingHom.ker fK.toRingHom
  letI : Module.Flat (R ⧸ I) (MvPolynomial (Fin n) (R ⧸ I) ⧸ K) :=
    Module.Flat.of_linearEquiv (Ideal.quotientKerAlgEquivOfSurjective hfK).toLinearEquiv
  have hK : K.FG := polynomial_quotient_fg t ht0 n K
  have hEq : K.map eP.toRingHom = J.map q := by
    change (Ideal.comap eP.toRingHom (RingHom.ker f.toRingHom)).map eP.toRingHom = _
    rw [Ideal.map_comap_of_surjective eP.toRingHom eP.surjective, hfker]
  exact hEq ▸ hK.map eP.toRingHom
