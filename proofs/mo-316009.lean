import OMAStatements.S_mo_316009

open MeasureTheory Measure Filter Function Set TopologicalSpace
open scoped Topology ENNReal Pointwise
open OMA.S_mo_316009

namespace OMA.X_mo_316009

abbrev Digit (i : ℕ) := ZMod (2 ^ (i + 1))
abbrev Bit := ZMod 2
abbrev D := (i : ℕ) → Digit i
abbrev G := Π₀ i : ℕ, Digit i
abbrev X := Bit × D

instance (i : ℕ) : NeZero (2 ^ (i + 1)) := ⟨by positivity⟩

instance (i : ℕ) : Fact (1 < 2 ^ (i + 1)) := ⟨by
  rw [pow_succ]
  have h : 0 < (2 : ℕ) ^ i := by positivity
  omega⟩

def shift (g : G) (d : D) : D := fun i => g i + d i

theorem shift_zero (d : D) : shift 0 d = d := by
  funext i
  simp [shift]

theorem shift_add (g h : G) (d : D) : shift (g + h) d = shift g (shift h d) := by
  funext i
  simp [shift, add_assoc]

theorem shift_cont (g : G) : Continuous (shift g) :=
  continuous_pi fun i => continuous_const.add (continuous_apply i)

def hit (d : D) (i : ℕ) : Bit := if d i = 0 then 1 else 0

theorem hit_cont (i : ℕ) : Continuous (fun d : D => hit d i) :=
  (continuous_of_discreteTopology (f := fun a : Digit i => if a = 0 then (1 : Bit) else 0)).comp
    (continuous_apply i)

noncomputable def carry (g : G) (d : D) : Bit :=
  ∑ i ∈ g.support, (hit (shift g d) i - hit d i)

theorem carry_support (g : G) (d : D) {S : Finset ℕ} (hS : g.support ⊆ S) :
    carry g d = ∑ i ∈ S, (hit (shift g d) i - hit d i) := by
  unfold carry
  apply Finset.sum_subset hS
  intro i _ hi
  simp [shift, hit, DFinsupp.notMem_support_iff.mp hi]

theorem carry_zero (d : D) : carry 0 d = 0 := by simp [carry]

theorem carry_add (g h : G) (d : D) :
    carry (g + h) d = carry g (shift h d) + carry h d := by
  classical
  let S := g.support ∪ h.support
  rw [carry_support _ _ (S := S) DFinsupp.support_add,
    carry_support g _ (S := S) Finset.subset_union_left,
    carry_support h d (S := S) Finset.subset_union_right, ← Finset.sum_add_distrib,
    shift_add]
  apply Finset.sum_congr rfl
  intro i _
  abel

theorem carry_cont (g : G) : Continuous (carry g) := by
  unfold carry
  exact continuous_finsetSum _ fun i _ =>
    ((hit_cont i).comp (shift_cont g)).sub (hit_cont i)

noncomputable def act (g : G) (x : X) : X := (x.1 + carry g x.2, shift g x.2)

noncomputable instance : AddAction G X where
  vadd := act
  zero_vadd x := by
    change act 0 x = x
    simp [act, carry_zero, shift_zero]
  add_vadd g h x := by
    change act (g + h) x = act g (act h x)
    simp [act, carry_add, shift_add, add_assoc, add_comm]

theorem act_cont (g : G) : Continuous (g +ᵥ · : X → X) :=
  (continuous_fst.add ((carry_cont g).comp continuous_snd)).prodMk
    ((shift_cont g).comp continuous_snd)

instance : ContinuousConstVAdd G X := ⟨act_cont⟩

def prefixShift (n : ℕ) (x y : D) : G :=
  DFinsupp.mk (Finset.range n) fun i => y i - x i

theorem prefix_lt {n i : ℕ} (hi : i < n) (x y : D) :
    shift (prefixShift n x y) x i = y i := by
  have hm : i ∈ Finset.range n := Finset.mem_range.mpr hi
  simp [shift, prefixShift, DFinsupp.mk_of_mem hm]

theorem prefix_tendsto (x y : D) : Tendsto (fun n => shift (prefixShift n x y) x) atTop (𝓝 y) := by
  rw [tendsto_pi_nhds]
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  exact (prefix_lt hn x y).symm

theorem dense_shift (x : D) : Dense (range fun g : G => shift g x) := by
  intro y
  exact mem_closure_of_tendsto (prefix_tendsto x y) (Eventually.of_forall fun n => mem_range_self _)

def fixDigit (i : ℕ) (d : D) : Digit i := if d i = 0 then 1 else -d i

theorem carry_fix (i : ℕ) (d : D) :
    carry (DFinsupp.single i (fixDigit i d)) d = 1 := by
  classical
  rw [carry_support _ _ (S := {i}) (DFinsupp.support_single_subset), Finset.sum_singleton]
  by_cases h : d i = 0
  · have hne : (1 : Digit i) ≠ 0 := one_ne_zero
    have hbit : -(1 : Bit) = 1 := by decide
    simp [hit, shift, fixDigit, h, hne, hbit]
  · simp [hit, shift, fixDigit, h]

noncomputable def adjust (i : ℕ) (x : X) (b : Bit) : G :=
  if x.1 = b then 0 else DFinsupp.single i (fixDigit i x.2)

theorem adjust_bit (i : ℕ) (x : X) (b : Bit) : (adjust i x b +ᵥ x).1 = b := by
  classical
  by_cases h : x.1 = b
  · rw [adjust, if_pos h, zero_vadd, h]
  · change x.1 + carry (adjust i x b) x.2 = b
    rw [adjust, if_neg h, carry_fix]
    have hb : ∀ p q : Bit, p ≠ q → p + 1 = q := by decide
    exact hb _ _ h

theorem adjust_other {i j : ℕ} (h : j ≠ i) (x : X) (b : Bit) :
    (adjust i x b +ᵥ x).2 j = x.2 j := by
  classical
  change shift (adjust i x b) x.2 j = x.2 j
  by_cases hb : x.1 = b
  · rw [adjust, if_pos hb, shift_zero]
  · rw [adjust, if_neg hb]
    change DFinsupp.single i (fixDigit i x.2) j + x.2 j = x.2 j
    rw [DFinsupp.single_eq_of_ne h, zero_add]

theorem dense_orbit (x : X) : Dense (range fun g : G => g +ᵥ x) := by
  intro y
  let q (n : ℕ) : G := prefixShift n x.2 y.2
  let g (n : ℕ) : G := adjust n (q n +ᵥ x) y.1 + q n
  have ht : Tendsto (fun n => g n +ᵥ x) atTop (𝓝 y) := by
    refine Tendsto.prodMk_nhds (mx := fun n => (g n +ᵥ x).1) (my := fun n => (g n +ᵥ x).2) ?_ ?_
    · apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun n => by simp [g, add_vadd, adjust_bit]
    · rw [tendsto_pi_nhds]
      intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop i] with n hi
      change y.2 i = ((adjust n (q n +ᵥ x) y.1 + q n) +ᵥ x).2 i
      rw [add_vadd, adjust_other hi.ne]
      exact (prefix_lt hi x.2 y.2).symm
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => mem_range_self _)

theorem amenable : Amenable G := by
  classical
  intro K hK ε hε
  let S := hK.toFinset.biUnion DFinsupp.support
  let A : AddSubgroup G :=
    { carrier := {g | g.support ⊆ S}
      zero_mem' := by simp
      add_mem' := fun hg hh => DFinsupp.support_add.trans (Finset.union_subset hg hh)
      neg_mem' := fun hg => by simpa only [mem_ofPred_eq, DFinsupp.support_neg] using hg }
  have mkA : Finite A := by
    apply Finite.of_injective (fun g : A => fun i : (↑S : Set ℕ) => g.val i)
    intro g h heq
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ S
    · exact congrFun heq ⟨i, hi⟩
    · have hg := DFinsupp.notMem_support_iff.mp (fun hm => hi (g.property hm))
      have hh := DFinsupp.notMem_support_iff.mp (fun hm => hi (h.property hm))
      rw [hg, hh]
  refine ⟨A, Set.toFinite _, ⟨0, A.zero_mem⟩, ?_⟩
  intro g hg
  have hgA : g ∈ A := by
    change g.support ⊆ S
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨g, hK.mem_toFinset.mpr hg, hi⟩
  have heq : (fun a => g + a) '' (A : Set G) = A := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact A.add_mem hgA ha
    · intro hz
      exact ⟨-g + z, A.add_mem (A.neg_mem hgA) hz, by simp⟩
  rw [heq, symmDiff_self]
  change ((∅ : Set G).ncard : ℝ) ≤ ε * (A : Set G).ncard
  simp only [Set.ncard_empty, Nat.cast_zero]
  exact mul_nonneg hε.le (by positivity)

instance : Infinite X := Infinite.of_injective
  (fun n : ℕ => ((0 : Bit), fun i => if i = n then 1 else 0)) (by
    intro m n h
    by_contra hne
    have h' := congrFun (congrArg Prod.snd h) m
    exact one_ne_zero (by simpa [hne] using h' : (1 : Digit m) = 0))


noncomputable def base : Measure D := addHaarMeasure (⊤ : PositiveCompacts D)

instance : IsProbabilityMeasure base := ⟨by
  simpa [base] using (addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts D)))⟩

instance : IsAddHaarMeasure base := inferInstanceAs (IsAddHaarMeasure (addHaarMeasure _))

instance : base.Regular := inferInstanceAs ((addHaarMeasure (_ : PositiveCompacts D)).Regular)

theorem shift_preserves (g : G) : MeasurePreserving (shift g) base base :=
  measurePreserving_add_left base (fun i => g i)

def cylinder (i : ℕ) (a : Digit i) : Set D := {d | d i = a}

theorem cylinder_measurable (i : ℕ) (a : Digit i) : MeasurableSet (cylinder i a) :=
  (measurableSet_singleton a).preimage (measurable_pi_apply i)

theorem cylinder_eq (i : ℕ) (a : Digit i) : base (cylinder i a) = base (cylinder i 0) := by
  have heq : shift (DFinsupp.single i a) ⁻¹' cylinder i a = cylinder i 0 := by
    ext d
    simp [cylinder, shift]
  rw [← heq]
  exact ((shift_preserves (DFinsupp.single i a)).measure_preimage (cylinder_measurable i a).nullMeasurableSet).symm

theorem cylinder_mass (i : ℕ) (a : Digit i) : base (cylinder i a) = (2⁻¹ : ℝ≥0∞) ^ (i + 1) := by
  have hu : (⋃ a : Digit i, cylinder i a) = univ := by
    ext d
    simp [cylinder]
  have hdisj : Pairwise (Disjoint on cylinder i) := by
    intro b c hne
    refine Set.disjoint_left.mpr fun d hb hc => hne ?_
    exact hb.symm.trans hc
  have h := measure_iUnion (μ := base) hdisj (cylinder_measurable i)
  rw [hu, measure_univ, tsum_fintype] at h
  have hu' : (2 : ℝ≥0∞) ^ (i + 1) * base (cylinder i 0) = 1 := by
    simpa [cylinder_eq i, Finset.sum_const, nsmul_eq_mul, ZMod.card, Nat.cast_pow] using h.symm
  have hn : (2 : ℝ≥0∞) ^ (i + 1) ≠ 0 := by positivity
  have ht : (2 : ℝ≥0∞) ^ (i + 1) ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [cylinder_eq i, ← ENNReal.inv_pow]
  calc
    _ = ((2 : ℝ≥0∞) ^ (i + 1))⁻¹ * ((2 : ℝ≥0∞) ^ (i + 1) * base (cylinder i 0)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hn ht, one_mul]
    _ = _ := by rw [hu', mul_one]

instance : NullSingletonClass base := ⟨fun d => by
  apply le_antisymm _ bot_le
  have hlt : (2⁻¹ : ℝ≥0∞) < 1 := by norm_num
  have hlim := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt).comp
    (tendsto_add_atTop_nat 1)
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n => ?_
  have hs : ({d} : Set D) ⊆ cylinder n (d n) := singleton_subset_iff.mpr rfl
  exact (measure_mono hs).trans_eq (cylinder_mass n (d n))⟩

noncomputable def parity (d : D) : Bit := ∑' i : ℕ, hit d i

theorem parity_measurable : Measurable parity :=
  Measurable.tsum fun i => (hit_cont i).measurable

theorem hit_summable : ∀ᵐ d ∂base, Summable (hit d) := by
  have ht : (∑' n : ℕ, base (cylinder n 0)) ≠ ∞ := by
    simp_rw [cylinder_mass]
    rw [ENNReal.tsum_geometric_add_one]
    norm_num
  filter_upwards [ae_eventually_notMem ht] with d hd
  obtain ⟨N, hN⟩ := eventually_atTop.mp hd
  have hS : (Function.support (hit d)).Finite := (finite_lt_nat N).subset fun n hn => by
    change n < N
    apply lt_of_not_ge
    intro hge
    have h := hN n hge
    change d n ≠ 0 at h
    exact hn (by simp [hit, h])
  exact summable_of_hasFiniteSupport hS

theorem parity_shift (g : G) (d : D) (hd : Summable (hit d)) :
    parity (shift g d) = parity d + carry g d := by
  have hc : HasSum (fun i => hit (shift g d) i - hit d i) (carry g d) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    simp [hit, shift, DFinsupp.notMem_support_iff.mp hi]
  have hh := hc.add hd.hasSum
  have heq : (fun i => hit (shift g d) i - hit d i + hit d i) = hit (shift g d) := by
    funext i
    exact sub_add_cancel _ _
  rw [heq] at hh
  exact hh.tsum_eq.trans (add_comm _ _)

noncomputable def graph (b : Bit) (d : D) : X := (b + parity d, d)

theorem graph_measurable (b : Bit) : Measurable (graph b) :=
  (measurable_const.add parity_measurable).prodMk measurable_id

noncomputable def law (b : Bit) : ProbabilityMeasure X :=
  ⟨base.map (graph b), base.isProbabilityMeasure_map (graph_measurable b).aemeasurable⟩

theorem graph_equivariant (b : Bit) (g : G) :
    (fun d => g +ᵥ graph b d) =ᵐ[base] fun d => graph b (shift g d) := by
  filter_upwards [hit_summable] with d hd
  change (b + parity d + carry g d, shift g d) = (b + parity (shift g d), shift g d)
  rw [parity_shift g d hd, add_assoc]

theorem law_preserving (b : Bit) (g : G) :
    MeasurePreserving (g +ᵥ · : X → X) (law b : Measure X) (law b : Measure X) := by
  refine ⟨(act_cont g).measurable, ?_⟩
  change (base.map (graph b)).map (g +ᵥ · : X → X) = base.map (graph b)
  rw [Measure.map_map (act_cont g).measurable (graph_measurable b)]
  change base.map (fun d => g +ᵥ graph b d) = base.map (graph b)
  rw [Measure.map_congr (graph_equivariant b g)]
  change base.map (graph b ∘ shift g) = base.map (graph b)
  rw [← Measure.map_map (graph_measurable b) (shift_cont g).measurable, (shift_preserves g).map_eq]

instance (b : Bit) : VAddInvariantMeasure G X (law b : Measure X) :=
  ⟨fun g _ hs => (law_preserving b g).measure_preimage hs.nullMeasurableSet⟩

theorem law_atomless (b : Bit) : NullSingletonClass (law b : Measure X) := ⟨fun x => by
  change (base.map (graph b)) {x} = 0
  rw [Measure.map_apply (graph_measurable b) (measurableSet_singleton _)]
  apply le_antisymm _ bot_le
  have hs : graph b ⁻¹' {x} ⊆ {x.2} := fun d hd => by
    change graph b d = x at hd
    exact congrArg Prod.snd hd
  exact (measure_mono hs).trans_eq (measure_singleton (μ := base) x.2)⟩

theorem law_ergodic (b : Bit) : ErgodicVAdd G X (law b : Measure X) := by
  refine ⟨fun {s} hs hsInv => ?_⟩
  let A := graph b ⁻¹' s
  have hA : MeasurableSet A := hs.preimage (graph_measurable b)
  have hAE (g : G) : ∀ᵐ d ∂base, shift g d ∈ A ↔ d ∈ A := by
    have h := ae_of_ae_map (graph_measurable b).aemeasurable (hsInv g).mem_iff
    filter_upwards [h, graph_equivariant b g] with d hd hgd
    change graph b (shift g d) ∈ s ↔ graph b d ∈ s
    change (g +ᵥ graph b d) ∈ s ↔ graph b d ∈ s at hd
    rwa [hgd] at hd
  have hDense : Dense {u : D | (u +ᵥ ·) ⁻¹' A =ᵐ[base] A} := by
    apply (dense_shift (0 : D)).mono
    rintro u ⟨g, rfl⟩
    change ∀ᵐ d ∂base, ((shift g 0) + d ∈ A) = (d ∈ A)
    have heq (d : D) : shift g 0 + d = shift g d := by
      funext i
      simp [shift]
    filter_upwards [hAE g] with d hd
    rw [heq]
    exact propext hd
  have hconst : EventuallyConst A (ae base) :=
    aeconst_of_dense_setOfPred_preimage_vadd_ae hA.nullMeasurableSet hDense
  rw [eventuallyConst_set] at hconst ⊢
  change (∀ᵐ x ∂base.map (graph b), x ∈ s) ∨ (∀ᵐ x ∂base.map (graph b), x ∉ s)
  rcases hconst with ha | ha
  · exact Or.inl ((ae_map_iff (graph_measurable b).aemeasurable hs).2 ha)
  · exact Or.inr ((ae_map_iff (graph_measurable b).aemeasurable hs.compl).2 ha)

theorem law_distinct : law 0 ≠ law 1 := by
  intro h
  let S : Set X := {x | x.1 = parity x.2}
  have hs : MeasurableSet S := measurableSet_eq_fun measurable_fst (parity_measurable.comp measurable_snd)
  have h0 : graph 0 ⁻¹' S = univ := by
    ext d
    simp [graph, S]
  have h1 : graph 1 ⁻¹' S = ∅ := by
    ext d
    have hne : (1 : Bit) ≠ 0 := by decide
    simp [graph, S, hne]
  have heq := congrArg (fun P : ProbabilityMeasure X => (P : Measure X) S) h
  change (base.map (graph 0)) S = (base.map (graph 1)) S at heq
  rw [Measure.map_apply (graph_measurable 0) hs, Measure.map_apply (graph_measurable 1) hs,
    h0, h1, measure_univ, measure_empty] at heq
  exact one_ne_zero heq

end OMA.X_mo_316009

open OMA.X_mo_316009

theorem OMA.solution : type_of% @OMA.S_mo_316009.main := by
  refine ⟨G, X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  exact ⟨amenable, fun x => Or.inr (dense_orbit x), law 0, law 1, law_distinct,
    law_atomless 0, law_atomless 1, law_ergodic 0, law_ergodic 1⟩
