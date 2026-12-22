import OMAStatements.S_mo_119472

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

open OMA.S_mo_119472

namespace OMA.P_mo_119472

private lemma fair_singleton (b : Bool) : fair {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [fair, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  simp [PMF.uniformOfFintype]

private lemma fair_preimage_xor (b : Bool) (u : Set Bool) : fair ((xor b) ⁻¹' u) = fair u := by
  rw [fair, PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype]
  let e : Bool ≃ Bool :=
    { toFun := xor b
      invFun := xor b
      left_inv := fun a ↦ by cases b <;> cases a <;> rfl
      right_inv := fun a ↦ by cases b <;> cases a <;> rfl }
  refine Fintype.sum_equiv e _ _ fun a ↦ ?_
  by_cases ha : xor b a ∈ u <;> simp [e, ha, PMF.uniformOfFintype]

private lemma measurable_assemble : Measurable assemble := by
  refine measurable_pi_lambda _ fun i ↦ ?_
  cases i with
  | ofNat k =>
    exact (measurable_pi_apply k).comp measurable_snd
  | negSucc k =>
    have h1 : Measurable (fun yz : Bits ℕ × Bits ℕ ↦ yz.2 k) :=
      (measurable_pi_apply k).comp measurable_snd
    have h2 : Measurable (fun yz : Bits ℕ × Bits ℕ ↦ yz.1 k) :=
      (measurable_pi_apply k).comp measurable_fst
    exact (Measurable.of_discrete (f := fun p : Bool × Bool ↦ xor p.1 p.2)).comp (h1.prodMk h2)

private lemma measurable_split : Measurable split := by
  refine Measurable.prodMk ?_ ?_
  · refine measurable_pi_lambda _ fun k ↦ ?_
    have h1 : Measurable (fun x : Bits ℤ ↦ x (Int.ofNat k)) := measurable_pi_apply (Int.ofNat k)
    have h2 : Measurable (fun x : Bits ℤ ↦ x (Int.negSucc k)) := measurable_pi_apply (Int.negSucc k)
    exact (Measurable.of_discrete (f := fun p : Bool × Bool ↦ xor p.1 p.2)).comp (h1.prodMk h2)
  · exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply (Int.ofNat k)

private lemma leftInverse_split_assemble : Function.LeftInverse split assemble := by
  rintro ⟨y, z⟩
  ext k
  · simp [split, assemble]
  · simp [split, assemble]

private lemma rightInverse_split_assemble : Function.RightInverse split assemble := by
  intro x
  ext i
  cases i with
  | ofNat k => simp [split, assemble]
  | negSucc k => simp [split, assemble]

private lemma map_assemble_eq_coins : ((coins ℕ).prod (coins ℕ)).map assemble = coins ℤ := by
  refine Measure.eq_infinitePi (fun _ : ℤ ↦ fair) fun s t ht ↦ ?_
  have hpi : MeasurableSet ((s : Set ℤ).pi t) :=
    MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
  rw [Measure.map_apply measurable_assemble hpi]
  rw [Measure.prod_apply_symm (measurable_assemble hpi)]
  let s_pos : Finset ℕ := s.preimage Int.ofNat fun _ _ _ _ h ↦ Int.ofNat.inj h
  let s_neg : Finset ℕ := s.preimage Int.negSucc fun _ _ _ _ h ↦ Int.negSucc.inj h
  have hinner : ∀ z : Bits ℕ,
      coins ℕ ((fun y ↦ (y, z)) ⁻¹' (assemble ⁻¹' (s : Set ℤ).pi t)) =
        ((s_pos : Set ℕ).pi (fun k ↦ t (Int.ofNat k))).indicator
          (fun _ ↦ ∏ k ∈ s_neg, fair (t (Int.negSucc k))) z := by
    intro z
    by_cases hz : z ∈ (s_pos : Set ℕ).pi (fun k ↦ t (Int.ofNat k))
    · rw [Set.indicator_of_mem hz]
      have hset : ((fun y ↦ (y, z)) ⁻¹' (assemble ⁻¹' (s : Set ℤ).pi t)) =
          (s_neg : Set ℕ).pi (fun k ↦ (xor (z k)) ⁻¹' (t (Int.negSucc k))) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
        constructor
        · intro hy k hk
          exact hy (Int.negSucc k) (Finset.mem_preimage.mp hk)
        · intro hy i hi
          cases i with
          | ofNat k =>
            exact hz k (Finset.mem_preimage.mpr hi)
          | negSucc k =>
            exact hy k (Finset.mem_preimage.mpr hi)
      rw [hset, coins, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
      refine Finset.prod_congr rfl fun k _ ↦ fair_preimage_xor (z k) (t (Int.negSucc k))
    · rw [Set.indicator_of_notMem hz]
      have hset : ((fun y ↦ (y, z)) ⁻¹' (assemble ⁻¹' (s : Set ℤ).pi t)) = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_empty_iff_false,
          iff_false]
        intro hy
        apply hz
        intro k hk
        exact hy (Int.ofNat k) (Finset.mem_preimage.mp hk)
      rw [hset, measure_empty]
  simp_rw [hinner]
  have hpos_meas : MeasurableSet ((s_pos : Set ℕ).pi (fun k ↦ t (Int.ofNat k))) :=
    MeasurableSet.pi s_pos.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete
  rw [lintegral_indicator_const hpos_meas]
  rw [coins, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hs_eq : s = s_pos.image Int.ofNat ∪ s_neg.image Int.negSucc := by
    ext i
    simp only [Finset.mem_union, Finset.mem_image, s_pos, s_neg, Finset.mem_preimage]
    cases i with
    | ofNat k =>
      constructor
      · intro hi; exact Or.inl ⟨k, Finset.mem_preimage.mpr hi, rfl⟩
      · rintro (⟨k', hk', h⟩ | ⟨k', _, h⟩)
        · cases Int.ofNat.inj h; exact Finset.mem_preimage.mp hk'
        · cases h
    | negSucc k =>
      constructor
      · intro hi; exact Or.inr ⟨k, Finset.mem_preimage.mpr hi, rfl⟩
      · rintro (⟨k', _, h⟩ | ⟨k', hk', h⟩)
        · cases h
        · cases Int.negSucc.inj h; exact Finset.mem_preimage.mp hk'
  have hdisj : Disjoint (s_pos.image Int.ofNat) (s_neg.image Int.negSucc) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, h⟩
    cases h
  conv_rhs => rw [hs_eq, Finset.prod_union hdisj]
  rw [Finset.prod_image (fun _ _ _ _ h ↦ Int.ofNat.inj h),
    Finset.prod_image (fun _ _ _ _ h ↦ Int.negSucc.inj h), mul_comm]

private lemma measurable_parity : Measurable parity :=
  measurable_fst.comp measurable_split

private lemma map_parity_eq_coins : (coins ℤ).map parity = coins ℕ := by
  rw [← map_assemble_eq_coins, Measure.map_map measurable_parity measurable_assemble]
  have hcomp : parity ∘ assemble = Prod.fst := by
    ext ⟨y, z⟩ k
    exact congrFun (congrArg Prod.fst (leftInverse_split_assemble (y, z))) k
  rw [hcomp, Measure.map_fst_prod]
  simp

private lemma bijective_shift : Function.Bijective shift := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun x i ↦ x (i - 1), ?_, ?_⟩
  · intro x; ext i; simp [shift]
  · intro x; ext i; simp [shift]

private lemma measurable_shift : Measurable shift :=
  measurable_pi_lambda _ fun i ↦ measurable_pi_apply (i + 1)

private lemma measurePreserving_shift : MeasurePreserving shift (coins ℤ) (coins ℤ) := by
  refine ⟨measurable_shift, ?_⟩
  refine Measure.eq_infinitePi (fun _ : ℤ ↦ fair) fun s t ht ↦ ?_
  have hpi : MeasurableSet ((s : Set ℤ).pi t) :=
    MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
  rw [Measure.map_apply measurable_shift hpi]
  let e : ℤ ≃ ℤ := Equiv.addRight (1 : ℤ)
  have hpre : shift ⁻¹' ((s : Set ℤ).pi t) = ((s.map e.toEmbedding : Finset ℤ) : Set ℤ).pi (fun j ↦ t (j - 1)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map,
      Equiv.toEmbedding_apply, e, Equiv.coe_addRight, shift]
    constructor
    · rintro hx j ⟨i, hi, rfl⟩
      simpa using hx i hi
    · intro hx i hi
      simpa using hx (i + 1) ⟨i, hi, rfl⟩
  rw [hpre, coins, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete), Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [e]

private lemma shift_iterate (n : ℕ) (x : Bits ℤ) (i : ℤ) : (shift^[n]) x i = x (i + n) := by
  induction n generalizing x i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, shift]
    congr 1
    omega

private lemma exists_cylinder_symmDiff_lt {ι : Type} {μ : Measure (Bits ι)} [IsFiniteMeasure μ]
    {A : Set (Bits ι)} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C ∈ measurableCylinders (fun _ : ι ↦ Bool), μ (symmDiff A C) < ε := by
  let P : Set (Bits ι) → Prop := fun S ↦
    MeasurableSet S ∧ ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ C ∈ measurableCylinders (fun _ : ι ↦ Bool), μ (symmDiff S C) < δ
  let 𝒮 : MeasurableSpace (Bits ι) :=
    { MeasurableSet' := P
      measurableSet_empty := by
        refine ⟨MeasurableSet.empty, fun δ hδ ↦ ⟨∅, empty_mem_measurableCylinders _, ?_⟩⟩
        simpa using hδ
      measurableSet_compl := by
        rintro S ⟨hSm, hS⟩
        refine ⟨hSm.compl, fun δ hδ ↦ ?_⟩
        obtain ⟨C, hC, hlt⟩ := hS δ hδ
        refine ⟨Cᶜ, compl_mem_measurableCylinders hC, ?_⟩
        have hsd : symmDiff Sᶜ Cᶜ = symmDiff S C := by
          ext x; simp [symmDiff]; tauto
        rwa [hsd]
      measurableSet_iUnion := by
        intro f hf
        refine ⟨MeasurableSet.iUnion fun n ↦ (hf n).1, fun δ hδ ↦ ?_⟩
        let δ' : ℝ≥0∞ := min δ 1
        have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
        have hδ'_le : δ' ≤ δ := min_le_left _ _
        have hδ'_ne_top : δ' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
        let U : ℕ → Set (Bits ι) := fun n ↦ ⋃ k < n, f k
        have hU_mono : Monotone U := fun m n hmn ↦
          Set.biUnion_subset_biUnion_left fun k hk ↦ lt_of_lt_of_le hk hmn
        have hU_union : (⋃ n, U n) = ⋃ n, f n := by
          ext x
          simp only [Set.mem_iUnion, U]
          exact ⟨fun ⟨_, k, _, hx⟩ ↦ ⟨k, hx⟩, fun ⟨k, hx⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, hx⟩⟩
        have hU_meas : ∀ n, MeasurableSet (U n) := fun n ↦
          MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ (hf k).1
        have htend : Tendsto (fun n ↦ μ (U n)) atTop (𝓝 (μ (⋃ n, f n))) := by
          rw [← hU_union]
          exact tendsto_measure_iUnion_atTop hU_mono
        have hdiff_tend : Tendsto (fun n ↦ μ ((⋃ k, f k) \ U n)) atTop (𝓝 0) := by
          have hsub : ∀ n, μ ((⋃ k, f k) \ U n) = μ (⋃ k, f k) - μ (U n) := fun n ↦ by
            rw [measure_diff (Set.iUnion_subset fun k ↦ Set.iUnion_subset fun _ ↦
              Set.subset_iUnion f k) (hU_meas n).nullMeasurableSet (measure_ne_top μ _)]
          simp_rw [hsub]
          have h0 : μ (⋃ k, f k) - μ (⋃ k, f k) = 0 := tsub_self _
          rw [← h0]
          exact ENNReal.Tendsto.sub tendsto_const_nhds htend (Or.inl (measure_ne_top μ _))
        have hhalf_pos : 0 < δ' / 2 := ENNReal.half_pos hδ'_pos.ne'
        have hhalf_ne_top : δ' / 2 ≠ ⊤ := ENNReal.div_ne_top hδ'_ne_top (by norm_num)
        have hq_pos : 0 < (δ' / 2) / 2 := ENNReal.half_pos hhalf_pos.ne'
        obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hdiff_tend) ((δ' / 2) / 2) hq_pos
        have htail : μ ((⋃ k, f k) \ U N) < δ' / 2 :=
          lt_of_le_of_lt (hN N le_rfl) (ENNReal.half_lt_self hhalf_pos.ne' hhalf_ne_top)
        by_cases hN0 : N = 0
        · refine ⟨∅, empty_mem_measurableCylinders _, ?_⟩
          have hU0 : U N = ∅ := by simp [U, hN0]
          rw [hU0, Set.diff_empty] at htail
          have : symmDiff (⋃ k, f k) ∅ = ⋃ k, f k := by simp
          rw [this]
          exact lt_of_lt_of_le (lt_trans htail (ENNReal.half_lt_self hδ'_pos.ne' hδ'_ne_top)) hδ'_le
        · have hN_pos : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN0
          have hN_ne_top : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
          have hpiece_pos : 0 < (δ' / 2) / N := ENNReal.div_pos hhalf_pos.ne' hN_ne_top
          have hchoice : ∀ k : Fin N, ∃ C ∈ measurableCylinders (fun _ : ι ↦ Bool),
              μ (symmDiff (f k) C) < (δ' / 2) / N :=
            fun k ↦ (hf k).2 _ hpiece_pos
          choose C hCm hClt using hchoice
          have hC_mem : (⋃ k : Fin N, C k) ∈ measurableCylinders (fun _ : ι ↦ Bool) := by
            have : ∀ s : Finset (Fin N), (⋃ k ∈ s, C k) ∈ measurableCylinders (fun _ : ι ↦ Bool) := by
              intro s
              induction s using Finset.induction_on with
              | empty =>
                simpa using empty_mem_measurableCylinders (fun _ : ι ↦ Bool)
              | insert a s _ ih =>
                rw [Finset.set_biUnion_insert]
                exact union_mem_measurableCylinders (hCm a) ih
            simpa using this Finset.univ
          refine ⟨⋃ k : Fin N, C k, hC_mem, ?_⟩
          have hsub_sd : symmDiff (⋃ k, f k) (⋃ k : Fin N, C k) ⊆
              ((⋃ k, f k) \ U N) ∪ (⋃ k : Fin N, symmDiff (f k) (C k)) := by
            intro x hx
            rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
            · by_cases hxU : x ∈ U N
              · right
                simp only [Set.mem_iUnion, U] at hxU
                rcases hxU with ⟨k, hk, hxk⟩
                refine Set.mem_iUnion.mpr ⟨⟨k, hk⟩, Or.inl ⟨hxk, ?_⟩⟩
                intro hxc
                exact hx2 (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hxc⟩)
              · exact Or.inl ⟨hx1, hxU⟩
            · right
              rcases Set.mem_iUnion.mp hx1 with ⟨k, hxk⟩
              refine Set.mem_iUnion.mpr ⟨k, Or.inr ⟨hxk, ?_⟩⟩
              intro hxf
              exact hx2 (Set.mem_iUnion.mpr ⟨k.1, hxf⟩)
          have hsum_lt : (∑ k : Fin N, μ (symmDiff (f k) (C k))) < δ' / 2 := by
            have hpiece_ne_top : (δ' / 2) / N ≠ ⊤ :=
              ENNReal.div_ne_top hhalf_ne_top hN_pos
            have hsum_ne_top : (∑ k : Fin N, μ (symmDiff (f k) (C k))) ≠ ⊤ := by
              refine ne_top_of_le_ne_top hhalf_ne_top ?_
              calc (∑ k : Fin N, μ (symmDiff (f k) (C k)))
                  ≤ ∑ _k : Fin N, (δ' / 2) / N := Finset.sum_le_sum fun k _ ↦ (hClt k).le
                _ = δ' / 2 := by simp [ENNReal.mul_div_cancel hN_pos hN_ne_top]
            rw [← ENNReal.toReal_lt_toReal hsum_ne_top hhalf_ne_top,
              ENNReal.toReal_sum (fun k _ ↦ ne_top_of_lt (lt_of_lt_of_le (hClt k)
                (le_of_lt (lt_top_iff_ne_top.mpr hpiece_ne_top))))]
            have hrhs : (δ' / 2).toReal = ∑ _k : Fin N, ((δ' / 2) / N).toReal := by
              rw [← ENNReal.toReal_sum (fun _ _ ↦ hpiece_ne_top)]
              simp [ENNReal.mul_div_cancel hN_pos hN_ne_top]
            rw [hrhs]
            exact Finset.sum_lt_sum_of_nonempty
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hN0⟩⟩)
              fun k _ ↦ ENNReal.toReal_strict_mono hpiece_ne_top (hClt k)
          have hle := (measure_mono (μ := μ) hsub_sd).trans (measure_union_le _ _)
          have hle2 := hle.trans (add_le_add le_rfl (measure_iUnion_fintype_le μ _))
          refine lt_of_le_of_lt hle2 ?_
          have hadd := ENNReal.add_lt_add htail hsum_lt
          rw [ENNReal.add_halves] at hadd
          exact lt_of_lt_of_le hadd hδ'_le }
  have hle : (MeasurableSpace.pi : MeasurableSpace (Bits ι)) ≤ 𝒮 := by
    rw [← generateFrom_measurableCylinders]
    refine MeasurableSpace.generateFrom_le fun C hC ↦ ?_
    refine ⟨MeasurableSet.of_mem_measurableCylinders hC, fun δ hδ ↦ ⟨C, hC, ?_⟩⟩
    simpa using hδ
  exact (hle A hA).2 ε hε

private lemma abs_measureReal_inter_sub_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (A C E : Set α) :
    |μ.real (A ∩ E) - μ.real (C ∩ E)| ≤ μ.real (symmDiff A C) := by
  have h1 : A ∩ E ⊆ (C ∩ E) ∪ symmDiff A C := by
    intro x ⟨hxA, hxE⟩
    by_cases hxC : x ∈ C
    · exact Or.inl ⟨hxC, hxE⟩
    · exact Or.inr (Or.inl ⟨hxA, hxC⟩)
  have h2 : C ∩ E ⊆ (A ∩ E) ∪ symmDiff A C := by
    intro x ⟨hxC, hxE⟩
    by_cases hxA : x ∈ A
    · exact Or.inl ⟨hxA, hxE⟩
    · exact Or.inr (Or.inr ⟨hxC, hxA⟩)
  have hm1 : μ.real (A ∩ E) ≤ μ.real (C ∩ E) + μ.real (symmDiff A C) :=
    (measureReal_mono h1).trans (measureReal_union_le _ _)
  have hm2 : μ.real (C ∩ E) ≤ μ.real (A ∩ E) + μ.real (symmDiff A C) :=
    (measureReal_mono h2).trans (measureReal_union_le _ _)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma abs_measureReal_sub_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (A C : Set α) :
    |μ.real A - μ.real C| ≤ μ.real (symmDiff A C) := by
  simpa using abs_measureReal_inter_sub_le μ A C Set.univ

private lemma coins_inter_cylinder_of_disjoint {ι : Type} {s t : Finset ι}
    (hdisj : Disjoint s t) (S : Set (∀ i : s, Bool)) (T : Set (∀ i : t, Bool)) :
    coins ι (cylinder s S ∩ cylinder t T) = coins ι (cylinder s S) * coins ι (cylinder t T) := by
  have hindep : iIndepFun (fun i (ω : Bits ι) ↦ ω i) (coins ι) :=
    iIndepFun_infinitePi (X := fun (_ : ι) (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  have hfin : IndepFun (fun ω (i : s) ↦ ω i) (fun ω (i : t) ↦ ω i) (coins ι) :=
    hindep.indepFun_finset s t hdisj (fun i ↦ measurable_pi_apply i)
  exact hfin.measure_inter_preimage_eq_mul S T MeasurableSet.of_discrete MeasurableSet.of_discrete

private lemma mixing_shift_cylinders {A B : Set (Bits ℤ)}
    (hA : A ∈ measurableCylinders (fun _ : ℤ ↦ Bool))
    (hB : B ∈ measurableCylinders (fun _ : ℤ ↦ Bool)) :
    ∃ N : ℕ, ∀ n ≥ N,
      (coins ℤ).real (A ∩ (shift^[n]) ⁻¹' B) = (coins ℤ).real A * (coins ℤ).real B := by
  rcases (mem_measurableCylinders A).mp hA with ⟨s, S, _, rfl⟩
  rcases (mem_measurableCylinders B).mp hB with ⟨t, T, _, rfl⟩
  refine ⟨s.sup Int.natAbs + t.sup Int.natAbs + 1, fun n hn ↦ ?_⟩
  let e : ℤ ≃ ℤ := Equiv.addRight (n : ℤ)
  let tn : Finset ℤ := t.map e.toEmbedding
  let Tn : Set (∀ i : tn, Bool) :=
    {g | (fun j : t ↦ g ⟨j.1 + n, Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩⟩) ∈ T}
  have hpre : (shift^[n]) ⁻¹' cylinder t T = cylinder tn Tn := by
    ext x
    simp only [Set.mem_preimage, mem_cylinder, Tn, Set.mem_setOf_eq]
    have hfun : t.restrict ((shift^[n]) x) =
        fun j : t ↦ tn.restrict x ⟨j.1 + n, Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩⟩ := by
      ext j
      simp [Finset.restrict_def, shift_iterate]
    rw [hfun]
  have hdisj : Disjoint s tn := by
    rw [Finset.disjoint_left]
    intro i hi hitn
    rcases Finset.mem_map.mp hitn with ⟨j, hj, hji⟩
    have hi_le : i.natAbs ≤ s.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hi
    have hj_le : j.natAbs ≤ t.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hj
    have hji' : j + (n : ℤ) = i := hji
    omega
  rw [hpre, Measure.real, coins_inter_cylinder_of_disjoint hdisj S Tn, ENNReal.toReal_mul]
  congr 1
  rw [← hpre, ← Measure.real]
  have hmp : MeasurePreserving (shift^[n]) (coins ℤ) (coins ℤ) :=
    measurePreserving_shift.iterate n
  rw [Measure.real, Measure.real,
    hmp.measure_preimage (MeasurableSet.cylinder t MeasurableSet.of_discrete).nullMeasurableSet]

private lemma mixing_shift {A B : Set (Bits ℤ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n : ℕ ↦ (coins ℤ).real (A ∩ (shift^[n]) ⁻¹' B)) atTop
      (𝓝 ((coins ℤ).real A * (coins ℤ).real B)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε4 : 0 < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨A', hA', hAA'⟩ := exists_cylinder_symmDiff_lt (μ := coins ℤ) hA hε4
  obtain ⟨B', hB', hBB'⟩ := exists_cylinder_symmDiff_lt (μ := coins ℤ) hB hε4
  obtain ⟨N, hN⟩ := mixing_shift_cylinders hA' hB'
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hAA'_real : (coins ℤ).real (symmDiff A A') < ε / 4 := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ ε / 4)]
    exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hAA'
  have hBB'_real : (coins ℤ).real (symmDiff B B') < ε / 4 := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ ε / 4)]
    exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hBB'
  have hmp : MeasurePreserving (shift^[n]) (coins ℤ) (coins ℤ) :=
    measurePreserving_shift.iterate n
  have hsd_pre : (coins ℤ).real (symmDiff ((shift^[n]) ⁻¹' B) ((shift^[n]) ⁻¹' B')) =
      (coins ℤ).real (symmDiff B B') := by
    have hpre_sd : symmDiff ((shift^[n]) ⁻¹' B) ((shift^[n]) ⁻¹' B') =
        (shift^[n]) ⁻¹' (symmDiff B B') := by
      ext x; simp [symmDiff]
    rw [hpre_sd, Measure.real,
      hmp.measure_preimage (hB.symmDiff (MeasurableSet.of_mem_measurableCylinders hB')).nullMeasurableSet]
    rfl
  have h1 : |(coins ℤ).real (A ∩ (shift^[n]) ⁻¹' B) - (coins ℤ).real (A' ∩ (shift^[n]) ⁻¹' B)| ≤
      (coins ℤ).real (symmDiff A A') :=
    abs_measureReal_inter_sub_le (coins ℤ) A A' ((shift^[n]) ⁻¹' B)
  have h2 : |(coins ℤ).real (A' ∩ (shift^[n]) ⁻¹' B) - (coins ℤ).real (A' ∩ (shift^[n]) ⁻¹' B')| ≤
      (coins ℤ).real (symmDiff B B') := by
    rw [Set.inter_comm A', Set.inter_comm A', ← hsd_pre]
    exact abs_measureReal_inter_sub_le (coins ℤ) ((shift^[n]) ⁻¹' B) ((shift^[n]) ⁻¹' B') A'
  have h3 : |(coins ℤ).real A' * (coins ℤ).real B' - (coins ℤ).real A * (coins ℤ).real B'| ≤
      (coins ℤ).real (symmDiff A A') := by
    rw [← sub_mul, abs_mul]
    have hle1 : |(coins ℤ).real B'| ≤ 1 := by
      rw [abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])
    calc |(coins ℤ).real A' - (coins ℤ).real A| * |(coins ℤ).real B'|
        ≤ |(coins ℤ).real A' - (coins ℤ).real A| * 1 := by gcongr
      _ = |(coins ℤ).real A - (coins ℤ).real A'| := by rw [mul_one, abs_sub_comm]
      _ ≤ (coins ℤ).real (symmDiff A A') := abs_measureReal_sub_le (coins ℤ) A A'
  have h4 : |(coins ℤ).real A * (coins ℤ).real B' - (coins ℤ).real A * (coins ℤ).real B| ≤
      (coins ℤ).real (symmDiff B B') := by
    rw [← mul_sub, abs_mul]
    have hle1 : |(coins ℤ).real A| ≤ 1 := by
      rw [abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])
    calc |(coins ℤ).real A| * |(coins ℤ).real B' - (coins ℤ).real B|
        ≤ 1 * |(coins ℤ).real B' - (coins ℤ).real B| := by gcongr
      _ = |(coins ℤ).real B - (coins ℤ).real B'| := by rw [one_mul, abs_sub_comm]
      _ ≤ (coins ℤ).real (symmDiff B B') := abs_measureReal_sub_le (coins ℤ) B B'
  have htri : |(coins ℤ).real (A ∩ (shift^[n]) ⁻¹' B) - (coins ℤ).real A * (coins ℤ).real B| ≤
      |(coins ℤ).real (A ∩ (shift^[n]) ⁻¹' B) - (coins ℤ).real (A' ∩ (shift^[n]) ⁻¹' B)| +
      |(coins ℤ).real (A' ∩ (shift^[n]) ⁻¹' B) - (coins ℤ).real (A' ∩ (shift^[n]) ⁻¹' B')| +
      |(coins ℤ).real A' * (coins ℤ).real B' - (coins ℤ).real A * (coins ℤ).real B'| +
      |(coins ℤ).real A * (coins ℤ).real B' - (coins ℤ).real A * (coins ℤ).real B| := by
    rw [← hN n hn]
    have t1 := abs_sub_le
      ((coins ℤ).real (A ∩ (shift^[n]) ⁻¹' B))
      ((coins ℤ).real (A' ∩ (shift^[n]) ⁻¹' B))
      ((coins ℤ).real A * (coins ℤ).real B)
    have t2 := abs_sub_le
      ((coins ℤ).real (A' ∩ (shift^[n]) ⁻¹' B))
      ((coins ℤ).real (A' ∩ (shift^[n]) ⁻¹' B'))
      ((coins ℤ).real A * (coins ℤ).real B)
    have t3 := abs_sub_le
      ((coins ℤ).real (A' ∩ (shift^[n]) ⁻¹' B'))
      ((coins ℤ).real A * (coins ℤ).real B')
      ((coins ℤ).real A * (coins ℤ).real B)
    linarith
  linarith

private lemma coins_nat_singleton (y : Bits ℕ) : coins ℕ {y} = 0 := by
  have hle : ∀ n : ℕ, coins ℕ {y} ≤ ((2 : ℝ≥0∞)⁻¹) ^ n := by
    intro n
    have hsub : ({y} : Set (Bits ℕ)) ⊆ (Finset.range n : Set ℕ).pi (fun k ↦ {y k}) := by
      intro w hw
      rw [Set.mem_singleton_iff.mp hw]
      intro k _
      exact Set.mem_singleton _
    calc coins ℕ {y}
        ≤ coins ℕ ((Finset.range n : Set ℕ).pi (fun k ↦ {y k})) := measure_mono hsub
      _ = ∏ k ∈ Finset.range n, fair {y k} :=
          Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)
      _ = ∏ _k ∈ Finset.range n, (2 : ℝ≥0∞)⁻¹ := by
          refine Finset.prod_congr rfl fun k _ ↦ fair_singleton (y k)
      _ = ((2 : ℝ≥0∞)⁻¹) ^ n := by simp
  have htend : Tendsto (fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ n) atTop (𝓝 0) := by
    refine ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_
    rw [ENNReal.inv_lt_one]
    norm_num
  have hle0 : coins ℕ {y} ≤ 0 := ge_of_tendsto' htend hle
  exact le_antisymm hle0 bot_le

private lemma measurable_assemble_snd (y : Bits ℕ) : Measurable (fun z : Bits ℕ ↦ assemble (y, z)) :=
  measurable_assemble.comp (measurable_const.prodMk measurable_id)

private lemma cond_props (y : Bits ℕ) :
    IsProbabilityMeasure (cond y) ∧ MeasurableSet (fibre y) ∧
    coins ℤ (fibre y) = 0 ∧ cond y (fibre y) = 1 ∧ (∀ x, cond y {x} = 0) := by
  have hprob : IsProbabilityMeasure (cond y) :=
    Measure.isProbabilityMeasure_map (measurable_assemble_snd y).aemeasurable
  have hfib_meas : MeasurableSet (fibre y) :=
    measurable_parity (measurableSet_singleton y)
  have hfib_zero : coins ℤ (fibre y) = 0 := by
    rw [fibre, ← Measure.map_apply measurable_parity (measurableSet_singleton y),
      map_parity_eq_coins, coins_nat_singleton]
  have hfib_one : S_mo_119472.cond y (fibre y) = 1 := by
    rw [S_mo_119472.cond, Measure.map_apply (measurable_assemble_snd y) hfib_meas]
    have hpre : (fun z ↦ assemble (y, z)) ⁻¹' fibre y = Set.univ := by
      ext z
      simp only [Set.mem_preimage, fibre, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact congrArg Prod.fst (leftInverse_split_assemble (y, z))
    rw [hpre, measure_univ]
  have hatom : ∀ x, S_mo_119472.cond y {x} = 0 := by
    intro x
    rw [S_mo_119472.cond, Measure.map_apply (measurable_assemble_snd y) (measurableSet_singleton x)]
    by_cases hx : ∃ z, assemble (y, z) = x
    · rcases hx with ⟨z, rfl⟩
      have hpre : (fun w ↦ assemble (y, w)) ⁻¹' {assemble (y, z)} = {z} := by
        ext w
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro h
          have h' := congrArg (fun p ↦ (split p).2) h
          have h1 : split (assemble (y, w)) = (y, w) := leftInverse_split_assemble (y, w)
          have h2 : split (assemble (y, z)) = (y, z) := leftInverse_split_assemble (y, z)
          rw [h1, h2] at h'
          exact h'
        · rintro rfl; rfl
      rw [hpre, coins_nat_singleton]
    · have hpre : (fun w ↦ assemble (y, w)) ⁻¹' {x} = ∅ := by
        ext w
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hx ⟨w, h⟩
      rw [hpre, measure_empty]
  exact ⟨hprob, hfib_meas, hfib_zero, hfib_one, hatom⟩

private lemma measurable_cond {A : Set (Bits ℤ)} (hA : MeasurableSet A) :
    Measurable (fun y ↦ S_mo_119472.cond y A) := by
  have hfun : (fun y ↦ S_mo_119472.cond y A) =
      fun y ↦ coins ℕ (Prod.mk y ⁻¹' (assemble ⁻¹' A)) := by
    ext y
    rw [S_mo_119472.cond, Measure.map_apply (measurable_assemble_snd y) hA]
    rfl
  rw [hfun]
  exact measurable_measure_prodMk_left (measurable_assemble hA)

private lemma disintegration {A : Set (Bits ℤ)} {C : Set (Bits ℕ)}
    (hA : MeasurableSet A) (hC : MeasurableSet C) :
    coins ℤ (A ∩ parity ⁻¹' C) = ∫⁻ y in C, S_mo_119472.cond y A ∂(coins ℕ) := by
  have hAC : MeasurableSet (A ∩ parity ⁻¹' C) := hA.inter (measurable_parity hC)
  rw [← map_assemble_eq_coins, Measure.map_apply measurable_assemble hAC,
    Measure.prod_apply (measurable_assemble hAC)]
  have hfun : ∀ y : Bits ℕ,
      coins ℕ (Prod.mk y ⁻¹' (assemble ⁻¹' (A ∩ parity ⁻¹' C))) =
        C.indicator (fun y ↦ S_mo_119472.cond y A) y := by
    intro y
    by_cases hy : y ∈ C
    · rw [Set.indicator_of_mem hy, S_mo_119472.cond, Measure.map_apply (measurable_assemble_snd y) hA]
      congr 1
      ext z
      simp only [Set.mem_preimage, Set.mem_inter_iff]
      have hpar : parity (assemble (y, z)) = y :=
        congrArg Prod.fst (leftInverse_split_assemble (y, z))
      simp [hpar, hy]
    · rw [Set.indicator_of_notMem hy]
      have hemp : Prod.mk y ⁻¹' (assemble ⁻¹' (A ∩ parity ⁻¹' C)) = ∅ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        intro ⟨_, hpar⟩
        have hpy : parity (assemble (y, z)) = y :=
          congrArg Prod.fst (leftInverse_split_assemble (y, z))
        rw [hpy] at hpar
        exact hy hpar
      rw [hemp, measure_empty]
  simp_rw [hfun]
  rw [lintegral_indicator hC]

private lemma fibre_mixing_cylinder (y : Bits ℕ) {C : Set (Bits ℕ)} {B : Set (Bits ℤ)}
    (hC : C ∈ measurableCylinders (fun _ : ℕ ↦ Bool))
    (hB : B ∈ measurableCylinders (fun _ : ℤ ↦ Bool)) :
    ∃ N : ℕ, ∀ n ≥ N,
      (coins ℕ).real (C ∩ (fun z ↦ assemble (y, z)) ⁻¹' ((shift^[n]) ⁻¹' B)) =
        (coins ℕ).real C * (coins ℤ).real B := by
  rcases (mem_measurableCylinders C).mp hC with ⟨s, S, _, rfl⟩
  rcases (mem_measurableCylinders B).mp hB with ⟨t, T, _, rfl⟩
  refine ⟨s.sup id + t.sup Int.natAbs + 1, fun n hn ↦ ?_⟩
  let tn : Finset ℕ := t.image (fun i ↦ (i + (n : ℤ)).toNat)
  have hnonneg : ∀ i ∈ t, (0 : ℤ) ≤ i + (n : ℤ) := by
    intro i hi
    have hi_le : i.natAbs ≤ t.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hi
    omega
  have hinj : Set.InjOn (fun i : ℤ ↦ (i + (n : ℤ)).toNat) (t : Set ℤ) := by
    intro i₁ hi₁ i₂ hi₂ heq
    dsimp only at heq
    have h1 := Int.toNat_of_nonneg (hnonneg i₁ hi₁)
    have h2 := Int.toNat_of_nonneg (hnonneg i₂ hi₂)
    omega
  let Tn : Set (∀ k : tn, Bool) :=
    {g | (fun i : t ↦ g ⟨(i.1 + (n : ℤ)).toNat, Finset.mem_image_of_mem _ i.2⟩) ∈ T}
  have hpre : (fun z ↦ assemble (y, z)) ⁻¹' ((shift^[n]) ⁻¹' cylinder t T) = cylinder tn Tn := by
    ext z
    simp only [Set.mem_preimage, mem_cylinder, Tn, Set.mem_setOf_eq]
    have hfun : t.restrict ((shift^[n]) (assemble (y, z))) =
        fun i : t ↦ tn.restrict z ⟨(i.1 + (n : ℤ)).toNat, Finset.mem_image_of_mem _ i.2⟩ := by
      ext i
      simp only [Finset.restrict_def, shift_iterate]
      have hi0 : (0 : ℤ) ≤ i.1 + (n : ℤ) := hnonneg i.1 i.2
      have hcast : i.1 + (n : ℤ) = Int.ofNat (i.1 + (n : ℤ)).toNat := by
        rw [Int.ofNat_eq_natCast, Int.toNat_of_nonneg hi0]
      rw [hcast]
      rfl
    rw [hfun]
  have hdisj : Disjoint s tn := by
    rw [Finset.disjoint_left]
    intro k hk hktn
    rcases Finset.mem_image.mp hktn with ⟨i, hi, hik⟩
    have hk_le : k ≤ s.sup id := Finset.le_sup (f := id) hk
    have hi_le : i.natAbs ≤ t.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hi
    omega
  have hmeas_eq : coins ℕ (cylinder tn Tn) = coins ℤ (cylinder t T) := by
    rw [coins, Measure.infinitePi_cylinder _ MeasurableSet.of_discrete,
      coins, Measure.infinitePi_cylinder _ MeasurableSet.of_discrete]
    let e : t ≃ tn :=
      Equiv.ofBijective
        (fun i : t ↦ ⟨(i.1 + (n : ℤ)).toNat, Finset.mem_image_of_mem _ i.2⟩)
        ⟨fun i₁ i₂ h ↦ Subtype.ext (hinj i₁.2 i₂.2 (congrArg Subtype.val h)),
         fun k ↦ by
           rcases Finset.mem_image.mp k.2 with ⟨i, hi, hik⟩
           exact ⟨⟨i, hi⟩, Subtype.ext hik⟩⟩
    have hmp_symm := MeasureTheory.measurePreserving_piCongrLeft (fun _ : t ↦ fair) e.symm
    have hpre_T : (MeasurableEquiv.piCongrLeft (fun _ : t ↦ Bool) e.symm) ⁻¹' T = Tn := by
      ext g
      simp only [Set.mem_preimage, Tn, Set.mem_setOf_eq]
      have : (MeasurableEquiv.piCongrLeft (fun _ : t ↦ Bool) e.symm g) =
          fun i : t ↦ g (e i) := by
        ext i
        simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      rw [this]
      rfl
    rw [← hpre_T, hmp_symm.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  rw [hpre, Measure.real, coins_inter_cylinder_of_disjoint hdisj S Tn, hmeas_eq,
    ENNReal.toReal_mul]
  rfl

private lemma fibre_mixing (y : Bits ℕ) {A B : Set (Bits ℤ)}
    (hA : NullMeasurableSet A (cond y))
    (hB : B ∈ measurableCylinders (fun _ : ℤ ↦ Bool)) :
    Tendsto (fun n : ℕ ↦ (cond y).real (A ∩ (shift^[n]) ⁻¹' B)) atTop
      (𝓝 ((cond y).real A * (coins ℤ).real B)) := by
  haveI : IsProbabilityMeasure (cond y) := (cond_props y).1
  obtain ⟨A', hA'm, hAA'⟩ := hA
  have hreal_A : (cond y).real A = (cond y).real A' := by
    rw [Measure.real, Measure.real, measure_congr hAA']
  have hreal_inter : ∀ n : ℕ,
      (cond y).real (A ∩ (shift^[n]) ⁻¹' B) = (cond y).real (A' ∩ (shift^[n]) ⁻¹' B) := by
    intro n
    rw [Measure.real, Measure.real]
    exact congrArg ENNReal.toReal (measure_congr (hAA'.inter EventuallyEq.rfl))
  simp_rw [hreal_inter, hreal_A]
  let f : Bits ℕ → Bits ℤ := fun z ↦ assemble (y, z)
  have hf : Measurable f := measurable_assemble_snd y
  have hB_meas : MeasurableSet B := MeasurableSet.of_mem_measurableCylinders hB
  have hA0_meas : MeasurableSet (f ⁻¹' A') := hf hA'm
  have hcond_A' : (S_mo_119472.cond y).real A' = (coins ℕ).real (f ⁻¹' A') := by
    rw [Measure.real, Measure.real, S_mo_119472.cond, Measure.map_apply hf hA'm]
  have hcond_inter : ∀ n : ℕ,
      (S_mo_119472.cond y).real (A' ∩ (shift^[n]) ⁻¹' B) =
        (coins ℕ).real (f ⁻¹' A' ∩ f ⁻¹' ((shift^[n]) ⁻¹' B)) := by
    intro n
    have hEn : MeasurableSet ((shift^[n]) ⁻¹' B) := (measurable_shift.iterate n) hB_meas
    rw [Measure.real, Measure.real, S_mo_119472.cond, Measure.map_apply hf (hA'm.inter hEn),
      Set.preimage_inter]
  simp_rw [hcond_inter, hcond_A']
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨C, hC, hA0C⟩ := exists_cylinder_symmDiff_lt (μ := coins ℕ) hA0_meas hε2
  obtain ⟨N, hN⟩ := fibre_mixing_cylinder y hC hB
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hA0C_real : (coins ℕ).real (symmDiff (f ⁻¹' A') C) < ε / 2 := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ ε / 2)]
    exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hA0C
  have h1 : |(coins ℕ).real (f ⁻¹' A' ∩ f ⁻¹' ((shift^[n]) ⁻¹' B)) -
      (coins ℕ).real (C ∩ f ⁻¹' ((shift^[n]) ⁻¹' B))| ≤
      (coins ℕ).real (symmDiff (f ⁻¹' A') C) :=
    abs_measureReal_inter_sub_le (coins ℕ) (f ⁻¹' A') C (f ⁻¹' ((shift^[n]) ⁻¹' B))
  have h2 : |(coins ℕ).real C * (coins ℤ).real B - (coins ℕ).real (f ⁻¹' A') * (coins ℤ).real B| ≤
      (coins ℕ).real (symmDiff (f ⁻¹' A') C) := by
    rw [← sub_mul, abs_mul]
    have hle1 : |(coins ℤ).real B| ≤ 1 := by
      rw [abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])
    calc |(coins ℕ).real C - (coins ℕ).real (f ⁻¹' A')| * |(coins ℤ).real B|
        ≤ |(coins ℕ).real C - (coins ℕ).real (f ⁻¹' A')| * 1 := by gcongr
      _ = |(coins ℕ).real (f ⁻¹' A') - (coins ℕ).real C| := by rw [mul_one, abs_sub_comm]
      _ ≤ (coins ℕ).real (symmDiff (f ⁻¹' A') C) := abs_measureReal_sub_le (coins ℕ) (f ⁻¹' A') C
  have htri := abs_sub_le
    ((coins ℕ).real (f ⁻¹' A' ∩ f ⁻¹' ((shift^[n]) ⁻¹' B)))
    ((coins ℕ).real (C ∩ f ⁻¹' ((shift^[n]) ⁻¹' B)))
    ((coins ℕ).real (f ⁻¹' A') * (coins ℤ).real B)
  have hNn : (coins ℕ).real (C ∩ f ⁻¹' ((shift^[n]) ⁻¹' B)) =
      (coins ℕ).real C * (coins ℤ).real B := hN n hn
  rw [hNn] at h1 htri
  linarith

end OMA.P_mo_119472

theorem OMA.solution : type_of% @OMA.S_mo_119472.main := by
  exact ⟨OMA.P_mo_119472.measurable_assemble,
    OMA.P_mo_119472.measurable_split,
    OMA.P_mo_119472.leftInverse_split_assemble,
    OMA.P_mo_119472.rightInverse_split_assemble,
    OMA.P_mo_119472.map_assemble_eq_coins,
    OMA.P_mo_119472.measurable_parity,
    OMA.P_mo_119472.map_parity_eq_coins,
    OMA.P_mo_119472.bijective_shift,
    OMA.P_mo_119472.measurePreserving_shift,
    fun _ _ hA hB ↦ OMA.P_mo_119472.mixing_shift hA hB,
    OMA.P_mo_119472.cond_props,
    fun _ hA ↦ OMA.P_mo_119472.measurable_cond hA,
    fun _ _ hA hC ↦ OMA.P_mo_119472.disintegration hA hC,
    fun y _ _ hA hB ↦ OMA.P_mo_119472.fibre_mixing y hA hB⟩
