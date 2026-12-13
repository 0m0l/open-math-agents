import OMAStatements.S_mo_125469

open IsLocalRing Module Ideal

/-- Killing an element of the maximal ideal with nonzero cotangent class
preserves regularity and lowers the embedding dimension by one.

Adapted from avatarneil's principal quotient lemma in the Open Math Agents
reduction `SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H4.R1`. -/
private theorem isRegularLocalRing_quotient_span_singleton
    {R : Type*} [CommRing R] [IsRegularLocalRing R]
    {n : ℕ} (hdim : (maximalIdeal R).spanFinrank = n + 1)
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    let I := Ideal.span ({x} : Set R)
    let _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
      (fun h => (maximalIdeal.isMaximal R).ne_top
        (top_unique (h ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))))
    let _ : IsLocalRing (R ⧸ I) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    IsRegularLocalRing (R ⧸ I) ∧ (maximalIdeal (R ⧸ I)).spanFinrank = n := by
  classical
  intro I _ _
  have hI_le : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have hm_map : (maximalIdeal R).map (Ideal.Quotient.mk I) = maximalIdeal (R ⧸ I) :=
    IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hkrull_R : ringKrullDim R = (n + 1 : ℕ) := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hdim]
  have hspan_le_n : (maximalIdeal (R ⧸ I)).spanFinrank ≤ n := by
    let k := ResidueField R
    have hfinrank : Module.finrank k (CotangentSpace R) = n + 1 := by
      have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
      rw [hkrull_R] at h1
      exact_mod_cast h1
    let v : CotangentSpace R := (maximalIdeal R).toCotangent ⟨x, hx⟩
    have hv : v ≠ 0 := by
      intro h0
      rw [Ideal.toCotangent_eq_zero] at h0
      exact hx2 (by simpa [pow_two] using h0)
    let L : Submodule k (CotangentSpace R) := Submodule.span k {v}
    have hL_rank : Module.finrank k L = 1 := finrank_span_singleton hv
    let Q := CotangentSpace R ⧸ L
    have hQ_rank : Module.finrank k Q = n := by
      have hadd := Submodule.finrank_quotient_add_finrank L
      dsimp only [Q]
      omega
    let b := Module.finBasisOfFinrankEq k Q hQ_rank
    have hlift (i : Fin n) : ∃ y : maximalIdeal R,
        L.mkQ ((maximalIdeal R).toCotangent y) = b i := by
      obtain ⟨w, hw⟩ := Submodule.mkQ_surjective L (b i)
      obtain ⟨y, hy⟩ := Ideal.toCotangent_surjective (maximalIdeal R) w
      exact ⟨y, by rw [hy, hw]⟩
    choose y hy using hlift
    let yf : Fin n → R := fun i => (y i : R)
    let s : Set (maximalIdeal R) := insert ⟨x, hx⟩ (Set.range y)
    have hspan_cot : Submodule.span k ((maximalIdeal R).toCotangent '' s) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have hbw : L.mkQ w ∈ Submodule.span k (Set.range b) := by
        rw [b.span_eq]; exact Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hbw
      obtain ⟨c, hc⟩ := hbw
      have hdiff : w - ∑ i : Fin n, c i • (maximalIdeal R).toCotangent (y i) ∈ L := by
        rw [← Submodule.ker_mkQ L, LinearMap.mem_ker, map_sub, map_sum]
        simp_rw [map_smul, hy]
        rw [hc, sub_self]
      rw [Submodule.mem_span_singleton] at hdiff
      obtain ⟨a, ha⟩ := hdiff
      have hw_eq : w = a • v + ∑ i : Fin n, c i • (maximalIdeal R).toCotangent (y i) := by
        rw [ha]; abel
      rw [hw_eq]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.smul_mem _ a (Submodule.subset_span ⟨⟨x, hx⟩, Set.mem_insert _ _, rfl⟩)
      · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (c i)
          (Submodule.subset_span ⟨y i, Set.mem_insert_of_mem _ ⟨i, rfl⟩, rfl⟩)
    have hspan_top : Submodule.span R s = ⊤ :=
      (CotangentSpace.span_image_eq_top_iff).mp hspan_cot
    have hm_eq : maximalIdeal R = Ideal.span (insert x (Set.range yf)) := by
      have hmap := congrArg (Submodule.map (maximalIdeal R).subtype) hspan_top
      rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span] at hmap
      convert hmap.symm using 2
      ext z
      simp [s, yf, eq_comm]
    have hmq_eq : maximalIdeal (R ⧸ I) =
        Ideal.span (Set.range (fun i : Fin n => Ideal.Quotient.mk I (yf i))) := by
      rw [← hm_map, hm_eq, Ideal.map_span]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨z, hz, rfl⟩
        rcases hz with rfl | ⟨i, rfl⟩
        · have hx0 : Ideal.Quotient.mk I z = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          rw [hx0]
          exact Submodule.zero_mem _
        · exact Ideal.subset_span ⟨i, rfl⟩
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact Ideal.subset_span ⟨yf i, Or.inr ⟨i, rfl⟩, rfl⟩
    rw [hmq_eq]
    calc (Ideal.span (Set.range (fun i : Fin n => Ideal.Quotient.mk I (yf i)))).spanFinrank
        ≤ (Set.range (fun i : Fin n => Ideal.Quotient.mk I (yf i))).ncard :=
          Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)
      _ ≤ n := by
          have h1 : (Set.range (fun i : Fin n => Ideal.Quotient.mk I (yf i))) =
              ((Finset.univ.image (fun i : Fin n => Ideal.Quotient.mk I (yf i))) : Set (R ⧸ I)) := by
            ext z; simp
          rw [h1, Set.ncard_coe_finset]
          exact Finset.card_image_le.trans (by simp)
  have hI_sf : I.spanFinrank ≤ 1 := by
    simpa [I] using Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton x)
  have hI_jac : I ≤ Ring.jacobson R := by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    exact le_sInf fun m hm => (IsLocalRing.eq_maximalIdeal hm).symm ▸ hI_le
  have hkd := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank I hI_jac
  have hkd_ge : (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) := by
    rw [hkrull_R] at hkd
    have h1 : (I.spanFinrank : WithBot ℕ∞) ≤ 1 := by exact_mod_cast hI_sf
    have h2 : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) + 1 :=
      hkd.trans (add_le_add le_rfl h1)
    cases hd : ringKrullDim (R ⧸ I) with
    | bot =>
      rw [hd] at h2
      simp at h2
    | coe a =>
      rw [hd] at h2
      have h2' : ((n + 1 : ℕ) : ℕ∞) ≤ a + 1 := WithBot.coe_le_coe.mp h2
      have ha : (n : ℕ∞) ≤ a := by
        cases a with
        | top => exact le_top
        | coe m =>
          norm_cast at h2' ⊢
          omega
      exact WithBot.coe_le_coe.mpr ha
  have hreg : IsRegularLocalRing (R ⧸ I) :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le (R ⧸ I)
      ((Nat.cast_le.mpr hspan_le_n).trans hkd_ge)
  have hkd_le : ringKrullDim (R ⧸ I) ≤ (n : WithBot ℕ∞) := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ I)]
    exact_mod_cast hspan_le_n
  have heq : ((maximalIdeal (R ⧸ I)).spanFinrank : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
    rw [IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ I)]
    exact le_antisymm hkd_le hkd_ge
  exact ⟨hreg, by exact_mod_cast heq⟩

/-- A derivation takes the square of every ideal into the ideal. -/
private theorem derivation_mem_of_mem_sq {K R : Type*} [CommRing K] [CommRing R]
    [Algebra K R] (D : Derivation K R R) (p : Ideal R) {z : R}
    (hz : z ∈ p ^ 2) : D z ∈ p := by
  rw [pow_two] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro x hx y hy
    rw [D.leibniz]
    change x * D y + y * D x ∈ p
    exact p.add_mem (p.mul_mem_right _ hx) (p.mul_mem_right _ hy)
  · intro x y hx hy
    rw [map_add]
    exact p.add_mem hx hy

private theorem regular_quotient_of_derivation {K R : Type*} [CommRing K] [CommRing R]
    [Algebra K R] [IsRegularRing R] (D : Derivation K R R) (f a b : R)
    (certificate : a * f + b * D f = 1) :
    IsRegularRing (R ⧸ Ideal.span ({f} : Set R)) := by
  classical
  let I := Ideal.span ({f} : Set R)
  change IsRegularRing (R ⧸ I)
  apply isRegularRing_iff.mpr
  intro q hq
  let p := q.comap (Ideal.Quotient.mk I)
  let hp : p.IsPrime := Ideal.IsPrime.comap _
  let A := Localization.AtPrime p
  let x : A := algebraMap R A f
  have hf : f ∈ p := by
    change Ideal.Quotient.mk I f ∈ q
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))]
    exact q.zero_mem
  have hDf : D f ∉ p := by
    intro hd
    have hone := p.add_mem (p.mul_mem_left a hf) (p.mul_mem_left b hd)
    rw [certificate] at hone
    exact hp.ne_top ((Ideal.eq_top_iff_one p).mpr hone)
  have hm : p.map (algebraMap R A) = maximalIdeal A :=
    Localization.AtPrime.map_eq_maximalIdeal
  have hx : x ∈ maximalIdeal A := hm ▸ Ideal.mem_map_of_mem (algebraMap R A) hf
  have hx2 : x ∉ maximalIdeal A ^ 2 := by
    intro hx2
    rw [← hm, ← Ideal.map_pow] at hx2
    obtain ⟨s, hs, hsf⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl A (p ^ 2) f).mp hx2
    have hder := derivation_mem_of_mem_sq D p hsf
    rw [D.leibniz] at hder
    change s * D f + f * D s ∈ p at hder
    have hsDf : s * D f ∈ p := by
      simpa using p.sub_mem hder (p.mul_mem_right (D s) hf)
    exact (hp.mem_or_mem hsDf).elim hs hDf
  have hpos : 0 < (maximalIdeal A).spanFinrank := by
    by_contra! hn
    have hz : (maximalIdeal A).spanFinrank = 0 := by omega
    have hfg : (maximalIdeal A).FG := IsNoetherian.noetherian _
    have hbot := (Submodule.spanFinrank_eq_zero_iff_eq_bot hfg).mp hz
    have hx0 : x = 0 := by simpa only [hbot, Submodule.mem_bot] using hx
    exact hx2 (hx0.symm ▸ (maximalIdeal A ^ 2).zero_mem)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (maximalIdeal A).spanFinrank = n + 1 :=
    ⟨(maximalIdeal A).spanFinrank - 1, by omega⟩
  let J := I.map (algebraMap R A)
  have hJ : J = Ideal.span ({x} : Set A) := by
    simp [J, I, x, Ideal.map_span]
  have : IsRegularLocalRing (A ⧸ J) := by
    rw [hJ]
    exact (isRegularLocalRing_quotient_span_singleton hn hx hx2).1
  have : q.LiesOver p := ⟨rfl⟩
  have hcompl : Algebra.algebraMapSubmonoid (R ⧸ I) p.primeCompl = q.primeCompl :=
    Ideal.algebraMapSubmonoid_primeCompl_of_liesOver_surjective q p Ideal.Quotient.mk_surjective
  have : IsLocalization q.primeCompl (A ⧸ J) := by
    rw [← hcompl]
    infer_instance
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.primeCompl (A ⧸ J) (Localization.AtPrime q)).toRingEquiv

theorem OMA.solution : type_of% @OMA.S_mo_125469.main := by
  intro K R _ _ _ _
  constructor
  · exact regular_quotient_of_derivation
  · intro S _ D D₀ hcompat f a b h
    refine ⟨regular_quotient_of_derivation D₀ f a b h, ?_⟩
    apply regular_quotient_of_derivation D (f : R) (a : R) (b : R)
    have hR := congrArg (fun x : S => (x : R)) h
    change (a : R) * (f : R) + (b : R) * (D₀ f : R) = 1 at hR
    simpa only [hcompat] using hR
