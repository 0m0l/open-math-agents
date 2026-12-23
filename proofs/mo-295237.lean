import OMAStatements.S_mo_295237

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ENNReal

namespace OMA.S_mo_295237

/-! ## Section A: measurable atom extraction -/

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

noncomputable def qtl (F : ℝ → ℝ≥0∞) (u : ℚ) : EReal :=
  ⨅ t : ℚ, if ENNReal.ofReal u ≤ F t then (((t : ℝ)) : EReal) else ⊤

lemma qtl_eq (F : ℝ → ℝ≥0∞) (hF : Monotone F) (y : ℝ) (u : ℚ)
    (h1 : ∀ t < y, F t < ENNReal.ofReal u) (h2 : ENNReal.ofReal u ≤ F y) :
    qtl F u = (y : EReal) := by
  apply le_antisymm
  · by_contra h
    push_neg at h
    obtain ⟨t, ht1, ht2⟩ := EReal.exists_rat_btwn_of_lt h
    have hyt : y < (t : ℝ) := by exact_mod_cast ht1
    have : qtl F u ≤ (((t : ℝ)) : EReal) := by
      unfold qtl
      refine (iInf_le _ t).trans ?_
      rw [if_pos (h2.trans (hF hyt.le))]
    exact absurd (this.trans_lt ht2) (lt_irrefl _)
  · unfold qtl
    refine le_iInf fun t => ?_
    split_ifs with h
    · have : y ≤ (t : ℝ) := by
        by_contra h'
        rw [not_le] at h'
        exact absurd h (not_le.mpr (h1 _ h'))
      exact_mod_cast this
    · exact le_top

lemma measurable_qtl {F : ℝ → Ω → ℝ≥0∞} (hF : ∀ t, Measurable (F t)) (u : ℚ) :
    Measurable fun ω => qtl (fun t => F t ω) u := by
  unfold qtl
  refine Measurable.iInf fun t => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le measurable_const (hF _)


section Extract
variable [StandardBorelSpace E]

variable (E) in
noncomputable def emb : E → ℝ :=
  (exists_measurableEmbedding_real (α := E)).choose

lemma emb_spec : MeasurableEmbedding (emb E) :=
  (exists_measurableEmbedding_real (α := E)).choose_spec

variable [Nonempty E]

variable (E) in
noncomputable def embInv : ℝ → E :=
  ((emb_spec (E := E)).exists_measurable_extend measurable_id (fun _ => inferInstance)).choose

lemma embInv_meas : Measurable (embInv E) :=
  ((emb_spec (E := E)).exists_measurable_extend measurable_id (fun _ => inferInstance)).choose_spec.1

lemma embInv_emb (x : E) : embInv E (emb E x) = x :=
  congr_fun ((emb_spec (E := E)).exists_measurable_extend measurable_id
    (fun _ => inferInstance)).choose_spec.2 x

noncomputable def atomLoc (M : Ω → Measure E) (k : ℕ) (ω : Ω) : E :=
  embInv E (qtl (fun t => M ω (emb E ⁻¹' Iic t)) (Denumerable.ofNat ℚ k)).toReal

noncomputable def atomW (M : Ω → Measure E) (k : ℕ) (ω : Ω) : ℝ≥0∞ := by
  classical
  exact if (∀ j < k, atomLoc M j ω ≠ atomLoc M k ω) then M ω {atomLoc M k ω} else 0

lemma measurable_atomLoc {M : Ω → Measure E} (hM : Measurable M) (k : ℕ) :
    Measurable (atomLoc M k) := by
  unfold atomLoc
  refine embInv_meas.comp (Measurable.ereal_toReal ?_)
  exact measurable_qtl (F := fun t ω => M ω (emb E ⁻¹' Iic t))
    (fun t => (Measure.measurable_coe (emb_spec.measurable measurableSet_Iic)).comp hM) _

lemma atom_found (M : Ω → Measure E) (ω : Ω) [IsFiniteMeasure (M ω)] (x : E)
    (hx : M ω {x} ≠ 0) : ∃ k, atomLoc M k ω = x := by
  set y := emb E x
  have hinj := (emb_spec (E := E)).injective
  have hu : emb E ⁻¹' Iic y = emb E ⁻¹' Iio y ∪ {x} := by
    ext z
    simp only [mem_preimage, mem_Iic, mem_union, mem_Iio, mem_singleton_iff]
    constructor
    · intro h
      rcases h.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr (hinj h)
    · rintro (h | h)
      · exact h.le
      · rw [h]
  have hB : M ω (emb E ⁻¹' Iic y) = M ω (emb E ⁻¹' Iio y) + M ω {x} := by
    rw [hu]
    refine measure_union ?_ (measurableSet_singleton x)
    rw [Set.disjoint_singleton_right]
    simp [y]
  have hAB : M ω (emb E ⁻¹' Iio y) < M ω (emb E ⁻¹' Iic y) := by
    rw [hB]
    exact ENNReal.lt_add_right (measure_ne_top _ _) hx
  obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hAB
  obtain ⟨k, hk⟩ : ∃ k, Denumerable.ofNat ℚ k = q := ⟨_, Denumerable.ofNat_encode q⟩
  refine ⟨k, ?_⟩
  unfold atomLoc
  rw [hk]
  rw [qtl_eq _ ?_ y q ?_ ?_]
  · rw [EReal.toReal_coe]
    exact embInv_emb x
  · intro a b hab
    exact measure_mono (preimage_mono (Iic_subset_Iic.mpr hab))
  · intro t ht
    refine lt_of_le_of_lt ?_ hq1
    exact measure_mono (preimage_mono (Iic_subset_Iio.mpr ht))
  · exact hq2.le


lemma measurable_atomW {M : Ω → Measure E} (hM : Measurable M)
    (hfin : ∀ ω, IsFiniteMeasure (M ω)) (k : ℕ) : Measurable (atomW M k) := by
  classical
  unfold atomW
  refine Measurable.ite ?_ ?_ measurable_const
  · simp only [ofPred_forall]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    exact (measurableSet_eq_fun (measurable_atomLoc hM j) (measurable_atomLoc hM k)).compl
  · let κ : Kernel (Ω × E) E := ⟨fun p => M p.1, hM.comp measurable_fst⟩
    have ht : MeasurableSet {p : (Ω × E) × E | p.2 = p.1.2} :=
      measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst)
    have h1 := Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) ht (fun a => hfin a.1)
    have h2 : (fun a : Ω × E => κ a (Prod.mk a ⁻¹' {p : (Ω × E) × E | p.2 = p.1.2}))
        = fun a => M a.1 {a.2} := by
      funext a
      rfl
    rw [h2] at h1
    exact h1.comp (measurable_id.prodMk (measurable_atomLoc hM k))

lemma atomW_ne_zero {M : Ω → Measure E} {k : ℕ} {ω : Ω} (h : atomW M k ω ≠ 0) :
    atomW M k ω = M ω {atomLoc M k ω} ∧ ∀ j < k, atomLoc M j ω ≠ atomLoc M k ω := by
  classical
  unfold atomW at *
  split_ifs at * with hc
  · exact ⟨rfl, hc⟩
  · exact absurd rfl h

lemma atomLoc_inj {M : Ω → Measure E} {j k : ℕ} {ω : Ω} (hj : atomW M j ω ≠ 0)
    (hk : atomW M k ω ≠ 0) (h : atomLoc M j ω = atomLoc M k ω) : j = k := by
  rcases lt_trichotomy j k with hjk | hjk | hjk
  · exact absurd h ((atomW_ne_zero hk).2 j hjk)
  · exact hjk
  · exact absurd h.symm ((atomW_ne_zero hj).2 k hjk)

lemma atom_found' (M : Ω → Measure E) (ω : Ω) [IsFiniteMeasure (M ω)] (x : E)
    (hx : M ω {x} ≠ 0) : ∃ k, atomLoc M k ω = x ∧ atomW M k ω = M ω {x} := by
  classical
  have hex := atom_found M ω x hx
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  unfold atomW
  rw [if_pos, Nat.find_spec hex]
  intro j hj
  rw [Nat.find_spec hex]
  exact Nat.find_min hex hj

def atomPiece (M : Ω → Measure E) (ω : Ω) (k : ℕ) : Set E :=
  {x | atomW M k ω ≠ 0 ∧ x = atomLoc M k ω}

def atomSet (M : Ω → Measure E) (ω : Ω) : Set E := ⋃ k, atomPiece M ω k

lemma measurableSet_atomPiece (M : Ω → Measure E) (ω : Ω) (k : ℕ) :
    MeasurableSet (atomPiece M ω k) := by
  by_cases h : atomW M k ω ≠ 0
  · have : atomPiece M ω k = {atomLoc M k ω} := by
      ext x; simp [atomPiece, h]
    rw [this]; exact measurableSet_singleton _
  · have : atomPiece M ω k = ∅ := by
      ext x; simp [atomPiece, not_not.mp h]
    rw [this]; exact MeasurableSet.empty

lemma measurableSet_atomSet (M : Ω → Measure E) (ω : Ω) : MeasurableSet (atomSet M ω) :=
  MeasurableSet.iUnion (measurableSet_atomPiece M ω)

lemma atomSet_countable (M : Ω → Measure E) (ω : Ω) : (atomSet M ω).Countable := by
  refine countable_iUnion fun k => ?_
  refine (countable_singleton (atomLoc M k ω)).mono ?_
  intro x hx
  exact hx.2

lemma fromWeights_atom (M : Ω → Measure E) (ω : Ω) :
    fromWeights (fun k => atomW M k ω) (fun k => atomLoc M k ω) =
      (M ω).restrict (atomSet M ω) := by
  ext B hB
  rw [fromWeights, Measure.sum_apply _ hB, Measure.restrict_apply hB, atomSet, inter_iUnion,
    measure_iUnion]
  · refine tsum_congr fun k => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    by_cases h : atomW M k ω = 0
    · have : B ∩ atomPiece M ω k = ∅ := by
        ext x; simp [atomPiece, h]
      rw [h, this, zero_mul, measure_empty]
    · rw [(atomW_ne_zero h).1, Measure.dirac_apply' _ hB]
      by_cases hm : atomLoc M k ω ∈ B
      · have : B ∩ atomPiece M ω k = {atomLoc M k ω} := by
          ext x; simp only [atomPiece, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
          constructor
          · rintro ⟨-, -, rfl⟩; rfl
          · rintro rfl; exact ⟨hm, h, rfl⟩
        rw [this, indicator_of_mem hm]; simp
      · have : B ∩ atomPiece M ω k = ∅ := by
          ext x; simp only [atomPiece, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false,
            iff_false, not_and]
          rintro hx - rfl; exact hm hx
        rw [this, indicator_of_notMem hm]; simp
  · intro i j hij
    refine Disjoint.inter_left' _ (Disjoint.inter_right' _ ?_)
    rw [Set.disjoint_left]
    rintro x ⟨hi, rfl⟩ ⟨hj, hx⟩
    exact hij (atomLoc_inj hi hj hx)
  · exact fun k => hB.inter (measurableSet_atomPiece M ω k)

lemma pa_iff (M : Ω → Measure E) (ω : Ω) [IsFiniteMeasure (M ω)] :
    PurelyAtomic (M ω) ↔ M ω (atomSet M ω)ᶜ = 0 := by
  constructor
  · rintro ⟨s, hs, hsc⟩
    refine measure_mono_null (t := (s ∩ (atomSet M ω)ᶜ) ∪ sᶜ) ?_ (measure_union_null ?_ hsc)
    · intro x hx
      by_cases h : x ∈ s
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr h
    · have : s ∩ (atomSet M ω)ᶜ = ⋃ x ∈ s ∩ (atomSet M ω)ᶜ, {x} :=
        (biUnion_of_singleton _).symm
      rw [this, measure_biUnion_null_iff (hs.mono inter_subset_left)]
      intro x hx
      by_contra hne
      obtain ⟨k, hk1, hk2⟩ := atom_found' M ω x hne
      apply hx.2
      refine mem_iUnion.mpr ⟨k, ?_, hk1.symm⟩
      rw [hk2]; exact hne
  · intro h
    exact ⟨atomSet M ω, atomSet_countable M ω, h⟩

lemma pa_eq (M : Ω → Measure E) (ω : Ω) [IsFiniteMeasure (M ω)] (h : PurelyAtomic (M ω)) :
    M ω = fromWeights (fun k => atomW M k ω) (fun k => atomLoc M k ω) := by
  rw [fromWeights_atom, Measure.restrict_eq_self_of_ae_mem]
  rw [ae_iff]
  exact (pa_iff M ω).mp h

lemma tsum_atomW (M : Ω → Measure E) (ω : Ω) :
    ∑' k, atomW M k ω = M ω (atomSet M ω) := by
  have := congrArg (fun μ : Measure E => μ univ) (fromWeights_atom M ω)
  simp only [fromWeights, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one,
    Measure.restrict_apply MeasurableSet.univ, univ_inter] at this
  exact this

lemma pa_iff_tsum (M : Ω → Measure E) (ω : Ω) [IsProbabilityMeasure (M ω)] :
    PurelyAtomic (M ω) ↔ ∑' k, atomW M k ω = 1 := by
  rw [pa_iff, tsum_atomW, prob_compl_eq_zero_iff (measurableSet_atomSet M ω)]

end Extract

/-! ## Section B: breaks from weights -/

noncomputable def brk (w : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  w n / (1 - ∑ j ∈ Finset.range n, w j)

lemma brk_props (w : ℕ → ℝ≥0∞) (hw : ∑' j, w j = 1) :
    (∀ n, brk w n ≤ 1) ∧ (∀ n, remaining (brk w) n = 1 - ∑ j ∈ Finset.range n, w j) ∧
    (∀ n, brk w n * remaining (brk w) n = w n) := by
  have hS : ∀ n, ∑ j ∈ Finset.range n, w j ≤ 1 := fun n => hw ▸ ENNReal.sum_le_tsum _
  have hwn : ∀ n, w n ≤ 1 - ∑ j ∈ Finset.range n, w j := by
    intro n
    have h := hS (n + 1)
    rw [Finset.sum_range_succ] at h
    exact ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.one_ne_top (hS n)) h
  have hmul : ∀ n, brk w n * (1 - ∑ j ∈ Finset.range n, w j) = w n := by
    intro n
    unfold brk
    refine ENNReal.div_mul_cancel' (fun h0 => ?_) (fun ht => ?_)
    · exact le_antisymm (h0 ▸ hwn n) bot_le
    · exact absurd ht (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
  have hrem : ∀ n, remaining (brk w) n = 1 - ∑ j ∈ Finset.range n, w j := by
    intro n
    induction n with
    | zero => simp [remaining]
    | succ n ih =>
      rw [remaining, Finset.prod_range_succ, ← remaining, ih, Finset.sum_range_succ,
        ← tsub_tsub, mul_comm,
        ENNReal.sub_mul (fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self),
        one_mul, hmul]
  refine ⟨fun n => ?_, hrem, fun n => by rw [hrem]; exact hmul n⟩
  unfold brk
  exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hwn n)

lemma brk_tendsto (w : ℕ → ℝ≥0∞) (hw : ∑' j, w j = 1) :
    Tendsto (remaining (brk w)) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.sub tendsto_const_nhds (ENNReal.tendsto_nat_tsum w)
    (Or.inl ENNReal.one_ne_top) (a := (1 : ℝ≥0∞))
  rw [hw, tsub_self] at h
  refine h.congr fun n => ?_
  rw [(brk_props w hw).2.1 n]

lemma fromBreaks_brk {E : Type*} [MeasurableSpace E] (w : ℕ → ℝ≥0∞) (hw : ∑' j, w j = 1)
    (a : ℕ → E) : fromBreaks (brk w) a = fromWeights w a := by
  unfold fromBreaks fromWeights
  congr 1
  funext n
  rw [(brk_props w hw).2.2 n]

lemma fromBreaks_pa {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (b : ℕ → ℝ≥0∞) (a : ℕ → E) : PurelyAtomic (fromBreaks b a) := by
  refine ⟨range a, countable_range a, ?_⟩
  have hm : MeasurableSet (range a)ᶜ := (countable_range a).measurableSet.compl
  rw [fromBreaks, Measure.sum_apply _ hm]
  refine ENNReal.tsum_eq_zero.mpr fun n => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hm, indicator_of_notMem (by simp)]
  simp

theorem part1 (Ω E : Type*) [MeasurableSpace Ω] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E]
    (P : Measure Ω) (M : Ω → Measure E) (hM : Measurable M) (hprob : ∀ ω, M ω Set.univ = 1) :
    (∀ᵐ ω ∂P, PurelyAtomic (M ω)) ↔
      ∃ (breaks : ℕ → Ω → ℝ≥0∞) (atom : ℕ → Ω → E),
        (∀ n, Measurable (breaks n) ∧ Measurable (atom n)) ∧
        ∀ᵐ ω ∂P,
          (∀ n, breaks n ω ≤ 1) ∧
          Tendsto (remaining (fun n => breaks n ω)) atTop (𝓝 0) ∧
          M ω = fromBreaks (fun n => breaks n ω) (fun n => atom n ω) := by
  have hP : ∀ ω, IsProbabilityMeasure (M ω) := fun ω => ⟨hprob ω⟩
  constructor
  · intro h
    refine ⟨fun n ω => brk (fun k => atomW M k ω) n, fun n ω => atomLoc M n ω,
      fun n => ⟨?_, measurable_atomLoc hM n⟩, ?_⟩
    · unfold brk
      refine Measurable.div (measurable_atomW hM (fun ω => inferInstance) n) ?_
      exact measurable_const.sub (Finset.measurable_sum _ fun j _ =>
        measurable_atomW hM (fun ω => inferInstance) j)
    · filter_upwards [h] with ω hω
      have hw := (pa_iff_tsum M ω).mp hω
      refine ⟨(brk_props _ hw).1, brk_tendsto _ hw, ?_⟩
      rw [fromBreaks_brk _ hw]
      exact pa_eq M ω hω
  · rintro ⟨b, a, -, h⟩
    filter_upwards [h] with ω hω
    rw [hω.2.2]
    exact fromBreaks_pa _ _

/-! ## Section C: combinatorics of `firstIndex` -/

lemma firstIndex_eq_iff {α : Type*} {n : ℕ} (x : Fin n → α) (i k : Fin n) :
    firstIndex x i = k ↔ x k = x i ∧ ∀ j < k, x j ≠ x i := by
  classical
  unfold firstIndex
  constructor
  · rintro rfl
    refine ⟨?_, fun j hj hji => ?_⟩
    · have := Finset.min'_mem (Finset.univ.filter fun j => x j = x i) ⟨i, by simp⟩
      simpa using this
    · have := Finset.min'_le (Finset.univ.filter fun j => x j = x i) j (by simpa using hji)
      exact absurd hj (not_lt.mpr this)
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · exact Finset.min'_le _ _ (by simpa using h1)
    · refine Finset.le_min' _ _ _ fun j hj => ?_
      by_contra hlt
      rw [not_le] at hlt
      exact h2 j hlt (by simpa using hj)

lemma firstIndex_spec {α : Type*} {n : ℕ} (x : Fin n → α) (i : Fin n) :
    x (firstIndex x i) = x i := ((firstIndex_eq_iff x i _).mp rfl).1

lemma firstIndex_congr {α β : Type*} {n : ℕ} (x : Fin n → α) (y : Fin n → β)
    (h : ∀ i j, x i = x j ↔ y i = y j) : firstIndex x = firstIndex y := by
  funext i
  have := (firstIndex_eq_iff x i (firstIndex x i)).mp rfl
  symm
  rw [firstIndex_eq_iff]
  exact ⟨(h _ _).mp this.1, fun j hj hji => this.2 j hj ((h _ _).mpr hji)⟩

lemma firstIndex_eq_firstIndex_iff {α : Type*} {n : ℕ} (x : Fin n → α) (i j : Fin n) :
    firstIndex x i = firstIndex x j ↔ x i = x j := by
  constructor
  · intro h
    calc x i = x (firstIndex x i) := (firstIndex_spec x i).symm
      _ = x (firstIndex x j) := by rw [h]
      _ = x j := firstIndex_spec x j
  · intro h
    rw [firstIndex_eq_iff]
    refine ⟨(firstIndex_spec x j).trans h.symm, fun k hk hk' => ?_⟩
    exact ((firstIndex_eq_iff x j _).mp rfl).2 k hk (hk'.trans h)

lemma firstIndex_firstIndex {α : Type*} {n : ℕ} (x : Fin n → α) :
    firstIndex (firstIndex x) = firstIndex x :=
  firstIndex_congr _ _ (fun i j => firstIndex_eq_firstIndex_iff x i j)

lemma firstIndex_comp_inj {α β : Type*} {n : ℕ} (x : Fin n → α) (g : α → β)
    (hg : Function.Injective g) : firstIndex (fun i => g (x i)) = firstIndex x :=
  firstIndex_congr _ _ (fun _ _ => hg.eq_iff)

lemma measurableSet_firstIndex_eq {E : Type*} [MeasurableSpace E] [MeasurableEq E] {n : ℕ}
    (r : Fin n → Fin n) : MeasurableSet {x : Fin n → E | firstIndex x = r} := by
  have : {x : Fin n → E | firstIndex x = r} =
      ⋂ i, ({x : Fin n → E | x (r i) = x i} ∩ ⋂ j, ⋂ (_ : j < r i), {x | x j = x i}ᶜ) := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_compl_iff, funext_iff]
    exact forall_congr' fun i => firstIndex_eq_iff x i (r i)
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.inter ?_ ?_
  · exact measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
  · refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.compl ?_
    exact measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)

/-! ## Section D: product of `fromWeights` -/

lemma tsum_pi_prod (n : ℕ) (f : Fin n → ℕ → ℝ≥0∞) :
    ∑' J : Fin n → ℕ, ∏ i, f i (J i) = ∏ i, ∑' j, f i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ => ℕ)).tsum_eq, Fin.prod_univ_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ]
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [ih (fun i => f i.succ)]

lemma pi_fromWeights {E : Type*} [MeasurableSpace E] (n : ℕ) (w : ℕ → ℝ≥0∞) (x : ℕ → E)
    [IsFiniteMeasure (fromWeights w x)] :
    iidSamples (fromWeights w x) n =
      Measure.sum (fun J : Fin n → ℕ => (∏ i, w (J i)) • Measure.dirac (fun i => x (J i))) := by
  unfold iidSamples
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.sum_apply _ (MeasurableSet.univ_pi hs)]
  simp only [fromWeights, Measure.sum_apply _ (hs _), Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Measure.dirac_apply' _ (hs _)]
  rw [← tsum_pi_prod]
  refine tsum_congr fun J => ?_
  by_cases h : ∀ i, x (J i) ∈ s i
  · rw [indicator_of_mem (by simpa using h)]
    simp only [Pi.one_apply, mul_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [indicator_of_mem (h i)]; simp
  · push Not at h
    obtain ⟨i0, hi0⟩ := h
    rw [indicator_of_notMem (by simp only [Set.mem_pi, mem_univ, true_implies, not_forall]; exact ⟨i0, hi0⟩)]
    rw [mul_zero, eq_comm]
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by rw [indicator_of_notMem hi0]; simp)

lemma pi_fromWeights_apply {E : Type*} [MeasurableSpace E] (n : ℕ) (w : ℕ → ℝ≥0∞) (x : ℕ → E)
    [IsFiniteMeasure (fromWeights w x)] (S : Set (Fin n → E)) (hS : MeasurableSet S) :
    iidSamples (fromWeights w x) n S =
      ∑' J : Fin n → ℕ, (∏ i, w (J i)) * S.indicator 1 (fun i => x (J i)) := by
  rw [pi_fromWeights, Measure.sum_apply _ hS]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]

/-! ## Section E: laws under i.i.d. sampling -/

section Law
variable {E : Type*} [MeasurableSpace E]

lemma inj_law (H : Measure E) [IsProbabilityMeasure H] {n : ℕ} (φ : Fin n → ℕ)
    (hφ : Function.Injective φ) :
    (Measure.infinitePi (fun _ : ℕ => H)).map (fun x i => x (φ i)) = iidSamples H n := by
  classical
  unfold iidSamples
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hmeas : Measurable (fun (x : ℕ → E) (i : Fin n) => x (φ i)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply _
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set E := fun j => {e | ∀ i, φ i = j → e ∈ s i}
  have ht : ∀ j, MeasurableSet (t j) := by
    intro j
    have : t j = ⋂ i, {e | φ i = j → e ∈ s i} := by ext; simp [t]
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    by_cases h : φ i = j
    · simpa [h] using hs i
    · simp [h]
  have htφ : ∀ i, t (φ i) = s i := by
    intro i
    ext e
    simp only [t, mem_ofPred_eq]
    constructor
    · intro h; exact h i rfl
    · intro h k hk; exact (hφ hk) ▸ h
  have hpre : (fun (x : ℕ → E) (i : Fin n) => x (φ i)) ⁻¹' univ.pi s =
      Set.pi ((Finset.univ.image φ : Finset ℕ) : Set ℕ) t := by
    ext x
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, Finset.coe_image,
      Finset.coe_univ, image_univ, mem_range, forall_exists_index, forall_apply_eq_imp_iff]
    simp only [htφ]
  rw [hpre, Measure.infinitePi_pi _ (fun j _ => ht j), Finset.prod_image (fun a _ b _ h => hφ h)]
  exact Finset.prod_congr rfl fun i _ => by rw [htφ]

lemma firstIndex_idem {α : Type*} {n : ℕ} (x : Fin n → α) (i : Fin n) :
    firstIndex x (firstIndex x i) = firstIndex x i :=
  (firstIndex_eq_firstIndex_iff x _ _).mpr (firstIndex_spec x i)

lemma law_comp (H : Measure E) [IsProbabilityMeasure H] {n : ℕ} (J : Fin n → ℕ) :
    (Measure.infinitePi (fun _ : ℕ => H)).map (fun x i => x (J i)) =
      (iidSamples H n).map (fun y i => y (firstIndex J i)) := by
  classical
  let N := Finset.univ.sup J + 1
  let φ : Fin n → ℕ := fun i => if firstIndex J i = i then J i else N + i
  have hJle : ∀ i, J i < N := fun i => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  have hφ : Function.Injective φ := by
    intro i j h
    simp only [φ] at h
    split_ifs at h with hi hj hj
    · rw [← hi, ← hj]; exact (firstIndex_eq_firstIndex_iff J i j).mpr h
    · exact absurd h (by have := hJle i; omega)
    · exact absurd h (by have := hJle j; omega)
    · exact Fin.ext (by omega)
  have hcomp : (fun (x : ℕ → E) (i : Fin n) => x (J i)) =
      (fun (y : Fin n → E) i => y (firstIndex J i)) ∘ (fun x i => x (φ i)) := by
    funext x i
    simp only [Function.comp, φ]
    rw [if_pos (firstIndex_idem J i), firstIndex_spec J i]
  have hg : Measurable (fun (y : Fin n → E) i => y (firstIndex J i)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hf : Measurable (fun (x : ℕ → E) (i : Fin n) => x (φ i)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply _
  rw [hcomp, ← Measure.map_map hg hf, inj_law H φ hφ]

instance iidSamples_isProb (H : Measure E) [IsProbabilityMeasure H] (n : ℕ) :
    IsProbabilityMeasure (iidSamples H n) := by
  unfold iidSamples; infer_instance

lemma pi_noninj_null [MeasurableEq E] (H : Measure E) [IsProbabilityMeasure H]
    (hH : ∀ x, H {x} = 0) (n : ℕ) :
    iidSamples H n {y | ¬ Function.Injective y} = 0 := by
  have hsub : {y : Fin n → E | ¬ Function.Injective y} ⊆
      ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), {y | y i = y j} := by
    intro y hy
    simp only [Function.Injective, not_forall, mem_ofPred_eq] at hy
    obtain ⟨i, j, h, hne⟩ := hy
    simp only [mem_iUnion]; exact ⟨i, j, hne, h⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun hij => ?_)
  unfold iidSamples
  rw [← Measure.infinitePi_eq_pi]
  have hm : Measurable (fun y : Fin n → E => (y i, y j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have : {y : Fin n → E | y i = y j} = (fun y => (y i, y j)) ⁻¹' (diagonal E) := rfl
  rw [this, ← Measure.map_apply hm measurableSet_diagonal, Measure.infinitePi_map_eval_prod hij,
    Measure.prod_apply measurableSet_diagonal]
  have h2 : ∀ x : E, Prod.mk x ⁻¹' diagonal E = {x} := by
    intro x; ext y; simp [diagonal, eq_comm]
  simp [h2, hH]

lemma pattern_prob [MeasurableEq E] (H : Measure E) [IsProbabilityMeasure H]
    (hH : ∀ x, H {x} = 0) {n : ℕ} (s r : Fin n → Fin n) :
    iidSamples H n {y | firstIndex (fun i => y (s i)) = r} = if firstIndex s = r then 1 else 0 := by
  have key : ∀ y : Fin n → E, Function.Injective y →
      firstIndex (fun i => y (s i)) = firstIndex s :=
    fun y hy => firstIndex_comp_inj s y hy
  split_ifs with h
  · rw [← measure_univ (μ := iidSamples H n)]
    refine measure_congr (ae_eq_univ.mpr ?_)
    refine measure_mono_null ?_ (pi_noninj_null H hH n)
    intro y hy hinj
    exact hy (by rw [mem_ofPred_eq, key y hinj, h])
  · refine measure_mono_null ?_ (pi_noninj_null H hH n)
    intro y hy hinj
    exact h (by rw [← key y hinj]; exact hy)

end Law

/-! ## Section F: moment determinacy -/

section MD
open unitInterval

lemma cont_integrable {ι : Type*} [Fintype ι] (μ : Measure (ι → I)) [IsFiniteMeasure μ]
    (g : C(ι → I, ℝ)) : Integrable (fun v => g v) μ :=
  (BoundedContinuousFunction.mkOfCompact g).integrable μ

lemma moment_det {ι : Type*} [Fintype ι] (μ ν : Measure (ι → I))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ N (c : Fin N → ι), ∫ v, ∏ i, (v (c i) : ℝ) ∂μ = ∫ v, ∏ i, (v (c i) : ℝ) ∂ν) :
    μ = ν := by
  let coord : ι → C(ι → I, ℝ) := fun p => ⟨fun v => (v p : ℝ), by fun_prop⟩
  let A := Algebra.adjoin ℝ (range coord)
  have hsep : A.SeparatesPoints := by
    intro v w hvw
    obtain ⟨p, hp⟩ : ∃ p, v p ≠ w p := by
      by_contra hc
      push Not at hc
      exact hvw (funext hc)
    refine ⟨_, ⟨coord p, Algebra.subset_adjoin ⟨p, rfl⟩, rfl⟩, ?_⟩
    simp only [coord, ContinuousMap.coe_mk]
    exact fun h' => hp (Subtype.ext h')
  have hmono : ∀ g ∈ Submonoid.closure (range coord),
      ∃ N, ∃ c : Fin N → ι, ∀ v, g v = ∏ i, (v (c i) : ℝ) := by
    intro g hg
    induction hg using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      exact ⟨1, fun _ => p, fun v => by simp [coord]⟩
    | one => exact ⟨0, Fin.elim0, fun v => by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨N1, c1, h1⟩ := hx
      obtain ⟨N2, c2, h2⟩ := hy
      refine ⟨N1 + N2, Fin.append c1 c2, fun v => ?_⟩
      rw [Fin.prod_univ_add, ContinuousMap.mul_apply, h1, h2]
      simp [Fin.append_left, Fin.append_right]
  have hint : ∀ g ∈ A, ∫ v, g v ∂μ = ∫ v, g v ∂ν := by
    intro g hg
    have hg' : g ∈ Subalgebra.toSubmodule A := hg
    rw [Algebra.adjoin_eq_span] at hg'
    clear hg
    induction hg' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨N, c, hc⟩ := hmono x hx
      simp only [hc]
      exact h N c
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [ContinuousMap.add_apply]
      rw [integral_add (cont_integrable μ x) (cont_integrable μ y),
        integral_add (cont_integrable ν x) (cont_integrable ν y), hx, hy]
    | smul a x _ hx =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, hx]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep
    f f.continuous (ε / 2) (by linarith)
  have happ : ∀ (ρ : Measure (ι → I)) [IsProbabilityMeasure ρ],
      dist (∫ v, f v ∂ρ) (∫ v, (g : C(ι → I, ℝ)) v ∂ρ) ≤ ε / 2 := by
    intro ρ _
    rw [dist_eq_norm, ← integral_sub (f.integrable ρ) (cont_integrable ρ _)]
    have := norm_integral_le_of_norm_le_const (μ := ρ)
      (f := fun v => f v - (g : C(ι → I, ℝ)) v) (C := ε / 2)
      (Eventually.of_forall fun v => by rw [norm_sub_rev]; exact (hg v).le)
    simpa using this
  have h1 := happ μ
  have h2 := happ ν
  rw [hint g g.2] at h1
  calc dist (∫ v, f v ∂μ) (∫ v, f v ∂ν)
      ≤ dist (∫ v, f v ∂μ) (∫ v, (g : C(ι → I, ℝ)) v ∂ν) +
        dist (∫ v, (g : C(ι → I, ℝ)) v ∂ν) (∫ v, f v ∂ν) := dist_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 := by rw [dist_comm] at h2; exact add_le_add h1 h2
    _ = ε := by ring

end MD

/-! ## Section G: laws of random measures from moments -/

section LawEq
open unitInterval
variable {E : Type*} [MeasurableSpace E]

def cylSets (E : Type*) [MeasurableSpace E] : Set (Set (Measure E)) :=
  {T | ∃ IF : Finset (Set E × Set ℝ≥0∞), (∀ p ∈ IF, MeasurableSet p.1 ∧ MeasurableSet p.2) ∧
    T = {μ | ∀ p ∈ IF, μ p.1 ∈ p.2}}

lemma cylSets_isPiSystem : IsPiSystem (cylSets E) := by
  classical
  rintro _ ⟨I1, h1, rfl⟩ _ ⟨I2, h2, rfl⟩ _
  refine ⟨I1 ∪ I2, fun p hp => ?_, ?_⟩
  · rcases Finset.mem_union.mp hp with hp | hp
    · exact h1 p hp
    · exact h2 p hp
  · ext μ
    simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_union]
    constructor
    · rintro ⟨ha, hb⟩ p (hp | hp)
      · exact ha p hp
      · exact hb p hp
    · intro h
      exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩

lemma cylSets_generate :
    (inferInstance : MeasurableSpace (Measure E)) = MeasurableSpace.generateFrom (cylSets E) := by
  classical
  apply le_antisymm
  · have : @Measurable (Measure E) (Measure E) (MeasurableSpace.generateFrom (cylSets E)) _ id := by
      refine @Measure.measurable_of_measurable_coe _ _ _ (MeasurableSpace.generateFrom (cylSets E))
        id fun s hs => ?_
      intro B hB
      refine MeasurableSpace.measurableSet_generateFrom ⟨{(s, B)}, ?_, ?_⟩
      · intro p hp
        rw [Finset.mem_singleton] at hp
        subst hp
        exact ⟨hs, hB⟩
      · ext μ; simp
    simpa [MeasurableSpace.comap_id] using measurable_iff_comap_le.mp this
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨IF, hI, rfl⟩
    have : {μ : Measure E | ∀ p ∈ IF, μ p.1 ∈ p.2} = ⋂ p ∈ IF, {μ | μ p.1 ∈ p.2} := by
      ext; simp
    rw [this]
    refine Finset.measurableSet_biInter _ fun p hp => ?_
    exact (Measure.measurable_coe (hI p hp).1) (hI p hp).2

lemma le_one_of_prob {Ω' : Type*} (M : Ω' → Measure E) (hp : ∀ ω, M ω univ = 1) (ω : Ω')
    (s : Set E) : M ω s ≤ 1 := (hp ω) ▸ measure_mono (subset_univ s)

noncomputable def cylV {Ω' : Type*} (F : Finset (Set E × Set ℝ≥0∞)) (M : Ω' → Measure E)
    (hp : ∀ ω, M ω univ = 1) : Ω' → ({p // p ∈ F} → I) :=
  fun ω p => ⟨(M ω p.1.1).toReal, ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact le_one_of_prob M hp ω _)⟩

lemma measurable_cylV {Ω' : Type*} [MeasurableSpace Ω'] (F : Finset (Set E × Set ℝ≥0∞))
    (hF : ∀ p ∈ F, MeasurableSet p.1 ∧ MeasurableSet p.2)
    (M : Ω' → Measure E) (hM : Measurable M) (hp : ∀ ω, M ω univ = 1) :
    Measurable (cylV F M hp) := by
  refine measurable_pi_lambda _ fun p => ?_
  exact Measurable.subtype_mk (((Measure.measurable_coe (hF p.1 p.2).1).comp hM).ennreal_toReal)

lemma cylV_pre {Ω' : Type*} (F : Finset (Set E × Set ℝ≥0∞)) (M : Ω' → Measure E)
    (hp : ∀ ω, M ω univ = 1) :
    M ⁻¹' {μ | ∀ p ∈ F, μ p.1 ∈ p.2} =
      (cylV F M hp) ⁻¹' {v | ∀ p : {p // p ∈ F}, ENNReal.ofReal (v p) ∈ p.1.2} := by
  ext ω
  simp only [mem_preimage, mem_ofPred_eq, cylV]
  constructor
  · intro hω p
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (le_one_of_prob M hp ω _))]
    exact hω p.1 p.2
  · intro hω p hpI
    have := hω ⟨p, hpI⟩
    rwa [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
      (le_one_of_prob M hp ω _))] at this

lemma cylV_moment {Ω' : Type*} [MeasurableSpace Ω'] (F : Finset (Set E × Set ℝ≥0∞))
    (hF : ∀ p ∈ F, MeasurableSet p.1 ∧ MeasurableSet p.2) (P : Measure Ω')
    (M : Ω' → Measure E) (hM : Measurable M) (hp : ∀ ω, M ω univ = 1)
    {N : ℕ} (c : Fin N → {p // p ∈ F}) :
    ∫ v, ∏ i, (v (c i) : ℝ) ∂(P.map (cylV F M hp)) =
      (∫⁻ ω, ∏ i, M ω (c i).1.1 ∂P).toReal := by
  have hmeas : Measurable (fun v : {p // p ∈ F} → I => ∏ i, (v (c i) : ℝ)) :=
    Finset.measurable_prod _ fun i _ => measurable_subtype_coe.comp (measurable_pi_apply _)
  rw [integral_map (measurable_cylV F hF M hM hp).aemeasurable hmeas.aestronglyMeasurable]
  simp only [cylV]
  rw [← integral_toReal]
  · congr 1
    funext ω
    rw [ENNReal.toReal_prod]
  · exact (Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_coe (hF (c i).1 (c i).2).1).comp hM).aemeasurable
  · exact Eventually.of_forall fun ω => ENNReal.prod_lt_top fun i _ =>
      lt_of_le_of_lt (le_one_of_prob M hp ω _) ENNReal.one_lt_top

lemma law_eq_of_moments {Ω1 Ω2 : Type*} [MeasurableSpace Ω1] [MeasurableSpace Ω2]
    (P1 : Measure Ω1) (P2 : Measure Ω2) [IsProbabilityMeasure P1] [IsProbabilityMeasure P2]
    (M1 : Ω1 → Measure E) (M2 : Ω2 → Measure E) (hM1 : Measurable M1) (hM2 : Measurable M2)
    (hp1 : ∀ ω, M1 ω univ = 1) (hp2 : ∀ ω, M2 ω univ = 1)
    (h : ∀ N (A : Fin N → Set E), (∀ i, MeasurableSet (A i)) →
      ∫⁻ ω, ∏ i, M1 ω (A i) ∂P1 = ∫⁻ ω, ∏ i, M2 ω (A i) ∂P2) :
    P1.map M1 = P2.map M2 := by
  classical
  have : IsProbabilityMeasure (P1.map M1) := Measure.isProbabilityMeasure_map hM1.aemeasurable
  refine ext_of_generate_finite (cylSets E) cylSets_generate cylSets_isPiSystem ?_ ?_
  · rintro _ ⟨F, hF, rfl⟩
    let D : Set ({p // p ∈ F} → I) := {v | ∀ p : {p // p ∈ F}, ENNReal.ofReal (v p) ∈ p.1.2}
    have hD : MeasurableSet D := by
      have : D = ⋂ p : {p // p ∈ F}, (fun v : {p // p ∈ F} → I => ENNReal.ofReal (v p)) ⁻¹' p.1.2 := by
        ext; simp [D]
      rw [this]
      refine MeasurableSet.iInter fun p => ?_
      exact (ENNReal.measurable_ofReal.comp (measurable_subtype_coe.comp (measurable_pi_apply p)))
        (hF p.1 p.2).2
    have hmeasT : MeasurableSet {μ : Measure E | ∀ p ∈ F, μ p.1 ∈ p.2} := by
      have : {μ : Measure E | ∀ p ∈ F, μ p.1 ∈ p.2} = ⋂ p ∈ F, {μ | μ p.1 ∈ p.2} := by
        ext; simp
      rw [this]
      refine Finset.measurableSet_biInter _ fun p hp => ?_
      exact (Measure.measurable_coe (hF p hp).1) (hF p hp).2
    rw [Measure.map_apply hM1 hmeasT, Measure.map_apply hM2 hmeasT, cylV_pre F M1 hp1,
      cylV_pre F M2 hp2, ← Measure.map_apply (measurable_cylV F hF M1 hM1 hp1) hD,
      ← Measure.map_apply (measurable_cylV F hF M2 hM2 hp2) hD]
    congr 1
    have := Measure.isProbabilityMeasure_map (μ := P1)
      (measurable_cylV F hF M1 hM1 hp1).aemeasurable
    have := Measure.isProbabilityMeasure_map (μ := P2)
      (measurable_cylV F hF M2 hM2 hp2).aemeasurable
    refine moment_det _ _ fun N c => ?_
    rw [cylV_moment F hF P1 M1 hM1 hp1 c, cylV_moment F hF P2 M2 hM2 hp2 c,
      h N (fun i => (c i).1.1) (fun i => (hF (c i).1 (c i).2).1)]
  · rw [Measure.map_apply hM1 MeasurableSet.univ, Measure.map_apply hM2 MeasurableSet.univ]
    simp

end LawEq

/-! ## Section H: moment computations -/

section Moments
variable {E : Type*} [MeasurableSpace E]

lemma alg_identity {X : Type*} [MeasurableSpace X] (Q : Measure X) (wv : X → ℕ → ℝ≥0∞)
    (hw : ∀ k, Measurable fun x => wv x k) {n : ℕ} (c : (Fin n → Fin n) → ℝ≥0∞) :
    ∫⁻ x, ∑' J : Fin n → ℕ, (∏ i, wv x (J i)) * c (firstIndex J) ∂Q =
      ∑ r : Fin n → Fin n, (∫⁻ x, ∑' J : Fin n → ℕ, (∏ i, wv x (J i)) *
        (if firstIndex J = r then 1 else 0) ∂Q) * c r := by
  have hm : ∀ J : Fin n → ℕ, Measurable fun x => ∏ i, wv x (J i) :=
    fun J => Finset.measurable_prod _ fun i _ => hw (J i)
  simp_rw [← lintegral_mul_const _ (Measurable.tsum fun J => (hm J).mul_const _)]
  rw [← lintegral_finset_sum _ fun r _ =>
    (Measurable.tsum fun J => (hm J).mul_const _).mul_const _]
  refine lintegral_congr fun x => ?_
  simp_rw [← ENNReal.tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine tsum_congr fun J => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp [ite_mul]

lemma moment_prod_formula (H : Measure E) [IsProbabilityMeasure H] {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [SFinite Q] (wv : X → ℕ → ℝ≥0∞)
    (hw : ∀ k, Measurable fun x => wv x k) {n : ℕ} (S : Set (Fin n → E)) (hS : MeasurableSet S) :
    ∫⁻ p, ∑' J : Fin n → ℕ, (∏ i, wv p.1 (J i)) * S.indicator 1 (fun i => p.2 (J i))
        ∂(Q.prod (Measure.infinitePi fun _ : ℕ => H)) =
      ∫⁻ x, ∑' J : Fin n → ℕ, (∏ i, wv x (J i)) *
        (iidSamples H n).map (fun y i => y (firstIndex J i)) S ∂Q := by
  have hJ : ∀ J : Fin n → ℕ, Measurable fun (y : ℕ → E) (i : Fin n) => y (J i) :=
    fun J => measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hm : ∀ J : Fin n → ℕ, Measurable fun x => ∏ i, wv x (J i) :=
    fun J => Finset.measurable_prod _ fun i _ => hw (J i)
  rw [lintegral_prod]
  · refine lintegral_congr fun x => ?_
    dsimp only
    rw [lintegral_tsum]
    · refine tsum_congr fun J => ?_
      have hind : Measurable (fun a : ℕ → E => S.indicator (1 : (Fin n → E) → ℝ≥0∞) (fun i => a (J i))) :=
        (measurable_one.indicator hS).comp (hJ J)
      rw [lintegral_const_mul _ hind, ← law_comp H J, Measure.map_apply (hJ J) hS]
      congr 1
      rw [← lintegral_indicator_one ((hJ J) hS)]
      rfl
    · intro J
      exact (((measurable_one.indicator hS).comp (hJ J)).const_mul _).aemeasurable
  · refine (Measurable.tsum fun J => ?_).aemeasurable
    exact ((hm J).comp measurable_fst).mul
      ((measurable_one.indicator hS).comp ((hJ J).comp measurable_snd))

lemma pattern_law [MeasurableEq E] (H : Measure E) [IsProbabilityMeasure H]
    (hH : ∀ x, H {x} = 0) {n : ℕ} (J : Fin n → ℕ) (r : Fin n → Fin n) :
    (iidSamples H n).map (fun y i => y (firstIndex J i)) {x | firstIndex x = r} =
      if firstIndex J = r then 1 else 0 := by
  have hg : Measurable (fun (y : Fin n → E) i => y (firstIndex J i)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply _
  rw [Measure.map_apply hg (measurableSet_firstIndex_eq r)]
  have := pattern_prob H hH (firstIndex J) r
  rw [firstIndex_firstIndex] at this
  exact this

end Moments

/-! ## Section I: assembly of part 2 -/

section Assembly
variable {E : Type*} [MeasurableSpace E]

noncomputable def clamp (e0 : E) (μ : Measure E) : Measure E := by
  classical exact if μ univ = 1 then μ else Measure.dirac e0

lemma measurable_clamp (e0 : E) : Measurable (clamp e0) := by
  classical
  unfold clamp
  exact Measurable.ite (measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ)
    measurable_const) measurable_id measurable_const

lemma clamp_univ (e0 : E) (μ : Measure E) : clamp e0 μ univ = 1 := by
  classical
  unfold clamp
  split_ifs with h
  · exact h
  · simp

lemma clamp_of (e0 : E) {μ : Measure E} (h : μ univ = 1) : clamp e0 μ = μ := by
  classical
  unfold clamp
  rw [if_pos h]

lemma measurable_FW :
    Measurable (fun p : (ℕ → ℝ≥0∞) × (ℕ → E) => fromWeights p.1 p.2) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [fromWeights, Measure.sum_apply _ hs, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs]
  exact Measurable.tsum fun j => ((measurable_pi_apply j).comp measurable_fst).mul
    ((measurable_one.indicator hs).comp ((measurable_pi_apply j).comp measurable_snd))

lemma fromWeights_univ (w : ℕ → ℝ≥0∞) (x : ℕ → E) : fromWeights w x univ = ∑' j, w j := by
  simp [fromWeights, Measure.sum_apply _ MeasurableSet.univ]

lemma fromWeights_pa [MeasurableSingletonClass E] (w : ℕ → ℝ≥0∞) (x : ℕ → E) :
    PurelyAtomic (fromWeights w x) := by
  refine ⟨range x, countable_range x, ?_⟩
  have hm : MeasurableSet (range x)ᶜ := (countable_range x).measurableSet.compl
  rw [fromWeights, Measure.sum_apply _ hm]
  refine ENNReal.tsum_eq_zero.mpr fun n => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hm, indicator_of_notMem (by simp)]
  simp

lemma measurableSet_tsum_one :
    MeasurableSet {w : ℕ → ℝ≥0∞ | ∑' j, w j = 1} :=
  measurableSet_eq_fun (Measurable.tsum fun j => measurable_pi_apply j) measurable_const

lemma ae_fst_tsum (W : Measure (ℕ → ℝ≥0∞)) (hW1 : W univ = 1)
    (hW2 : W {w | ∑' j, w j = 1} = 1) (ν : Measure (ℕ → E)) [IsProbabilityMeasure ν] :
    ∀ᵐ p ∂(W.prod ν), ∑' j, p.1 j = 1 := by
  have : IsProbabilityMeasure W := ⟨hW1⟩
  rw [ae_iff]
  have hset : {p : (ℕ → ℝ≥0∞) × (ℕ → E) | ¬ ∑' j, p.1 j = 1} =
      {w : ℕ → ℝ≥0∞ | ∑' j, w j = 1}ᶜ ×ˢ univ := by
    ext p; simp
  rw [hset, Measure.prod_prod, (prob_compl_eq_zero_iff measurableSet_tsum_one).mpr hW2, zero_mul]

lemma epm_of [MeasurableEq E] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure E) (H : Measure E) [IsProbabilityMeasure H] (hH : ∀ x, H {x} = 0)
    {X : Type*} [MeasurableSpace X] (Q : Measure X) (wv : X → ℕ → ℝ≥0∞)
    (hw : ∀ k, Measurable fun x => wv x k)
    (h : ∀ n (S : Set (Fin n → E)), MeasurableSet S →
      ∫⁻ ω, iidSamples (M ω) n S ∂P = ∫⁻ x, ∑' J : Fin n → ℕ, (∏ i, wv x (J i)) *
        (iidSamples H n).map (fun y i => y (firstIndex J i)) S ∂Q) :
    EqualityPatternMoments P M H := by
  intro n S hS
  rw [h n S hS, alg_identity Q wv hw (fun r => (iidSamples H n).map (fun x i => x (r i)) S)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [h n _ (measurableSet_firstIndex_eq r)]
  simp_rw [pattern_law H hH]

end Assembly

theorem part2_fwd (Ω E : Type*) [MeasurableSpace Ω] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : Ω → Measure E)
    (hM : Measurable M) (hprob : ∀ ω, M ω Set.univ = 1)
    (H : Measure E) [IsProbabilityMeasure H] (hH : ∀ x, H {x} = 0) :
    HasIndependentLocations P M H →
      (∀ᵐ ω ∂P, PurelyAtomic (M ω)) ∧ EqualityPatternMoments P M H := by
  rintro ⟨W, hW1, hW2, hlaw⟩
  have : IsProbabilityMeasure W := ⟨hW1⟩
  set HI := Measure.infinitePi fun _ : ℕ => H
  obtain ⟨e0⟩ := ‹Nonempty E›
  set C := clamp e0
  have hCfin : ∀ μ, IsFiniteMeasure (C μ) := fun μ => ⟨by rw [clamp_univ]; simp⟩
  have hCprob : ∀ μ, IsProbabilityMeasure (C μ) := fun μ => ⟨clamp_univ e0 μ⟩
  set A := {μ : Measure E | ∑' k, atomW C k μ = 1}
  have hA : MeasurableSet A := measurableSet_eq_fun
    (Measurable.tsum fun k => measurable_atomW (measurable_clamp e0) hCfin k)
    measurable_const
  have hPAiff : ∀ μ : Measure E, μ univ = 1 → (PurelyAtomic μ ↔ μ ∈ A) := by
    intro μ hμ
    have := pa_iff_tsum C μ
    rw [show C μ = μ from clamp_of e0 hμ] at this
    exact this
  have hFWA : ∀ p : (ℕ → ℝ≥0∞) × (ℕ → E), ∑' j, p.1 j = 1 → fromWeights p.1 p.2 ∈ A :=
    fun p hp => (hPAiff _ (by rw [fromWeights_univ]; exact hp)).mp (fromWeights_pa _ _)
  have haeW := ae_fst_tsum W hW1 hW2 HI
  have hPA : ∀ᵐ ω ∂P, PurelyAtomic (M ω) := by
    have h1 : (P.map M) Aᶜ = 0 := by
      rw [hlaw, Measure.map_apply measurable_FW hA.compl]
      refine measure_mono_null (fun p hp => ?_) (ae_iff.mp haeW)
      intro hsum
      exact hp (hFWA p hsum)
    rw [Measure.map_apply hM hA.compl] at h1
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h1
    intro hA'
    exact hω ((hPAiff _ (hprob ω)).mpr hA')
  refine ⟨hPA, epm_of P M H hH W (fun w => w) (fun k => measurable_pi_apply k) ?_⟩
  intro n S hS
  let G : Measure E → ℝ≥0∞ := fun μ => ∑' J : Fin n → ℕ, (∏ i, atomW C (J i) μ) *
    S.indicator 1 (fun i => atomLoc C (J i) μ)
  have hGm : Measurable G := by
    refine Measurable.tsum fun J => ?_
    refine (Finset.measurable_prod _ fun i _ =>
      measurable_atomW (measurable_clamp e0) hCfin (J i)).mul ?_
    exact (measurable_one.indicator hS).comp
      (measurable_pi_lambda _ fun i => measurable_atomLoc (measurable_clamp e0) (J i))
  have hG : ∀ μ : Measure E, μ univ = 1 → μ ∈ A → iidSamples μ n S = G μ := by
    intro μ hμ hμA
    have hpa : PurelyAtomic (C μ) := (pa_iff_tsum C μ).mpr hμA
    have e := pa_eq C μ hpa
    rw [show C μ = μ from clamp_of e0 hμ] at e
    have : IsFiniteMeasure (fromWeights (fun k => atomW C k μ) (fun k => atomLoc C k μ)) := by
      rw [← e]; exact ⟨by rw [hμ]; simp⟩
    exact (congrArg (fun ν => iidSamples ν n S) e).trans (pi_fromWeights_apply n _ _ S hS)
  calc ∫⁻ ω, iidSamples (M ω) n S ∂P = ∫⁻ ω, G (M ω) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hPA] with ω hω
        exact hG _ (hprob ω) ((hPAiff _ (hprob ω)).mp hω)
    _ = ∫⁻ μ, G μ ∂(P.map M) := (lintegral_map hGm hM).symm
    _ = ∫⁻ μ, G μ ∂((W.prod HI).map (fun p => fromWeights p.1 p.2)) := by rw [hlaw]
    _ = ∫⁻ p, G (fromWeights p.1 p.2) ∂(W.prod HI) := lintegral_map hGm measurable_FW
    _ = ∫⁻ p, ∑' J : Fin n → ℕ, (∏ i, p.1 (J i)) * S.indicator 1 (fun i => p.2 (J i))
          ∂(W.prod HI) := by
        refine lintegral_congr_ae ?_
        filter_upwards [haeW] with p hp
        have hu : fromWeights p.1 p.2 univ = 1 := by rw [fromWeights_univ]; exact hp
        have : IsFiniteMeasure (fromWeights p.1 p.2) := ⟨by rw [hu]; simp⟩
        exact (hG _ hu (hFWA p hp)).symm.trans (pi_fromWeights_apply n _ _ S hS)
    _ = _ := moment_prod_formula H W (fun w => w) (fun k => measurable_pi_apply k) S hS

lemma mom_atoms {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E]
    (P : Measure Ω) (M : Ω → Measure E) (hprob : ∀ ω, M ω Set.univ = 1)
    (hPA : ∀ᵐ ω ∂P, PurelyAtomic (M ω)) {n : ℕ} (S : Set (Fin n → E)) (hS : MeasurableSet S) :
    ∫⁻ ω, iidSamples (M ω) n S ∂P = ∫⁻ ω, ∑' J : Fin n → ℕ, (∏ i, atomW M (J i) ω) *
      S.indicator 1 (fun i => atomLoc M (J i) ω) ∂P := by
  refine lintegral_congr_ae ?_
  filter_upwards [hPA] with ω hω
  have : IsProbabilityMeasure (M ω) := ⟨hprob ω⟩
  have e := pa_eq M ω hω
  have : IsFiniteMeasure (fromWeights (fun k => atomW M k ω) (fun k => atomLoc M k ω)) := by
    rw [← e]; infer_instance
  exact (congrArg (fun ν => iidSamples ν n S) e).trans (pi_fromWeights_apply n _ _ S hS)

lemma pattern_atoms {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (M : Ω → Measure E) (ω : Ω) {n : ℕ}
    (J : Fin n → ℕ) (r : Fin n → Fin n) :
    (∏ i, atomW M (J i) ω) * {x : Fin n → E | firstIndex x = r}.indicator 1
      (fun i => atomLoc M (J i) ω) = (∏ i, atomW M (J i) ω) * (if firstIndex J = r then 1 else 0) := by
  by_cases h0 : ∏ i, atomW M (J i) ω = 0
  · rw [h0, zero_mul, zero_mul]
  · have hne : ∀ i, atomW M (J i) ω ≠ 0 := fun i hi =>
      h0 (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hf : firstIndex (fun i => atomLoc M (J i) ω) = firstIndex J := by
      refine firstIndex_congr _ _ fun i j => ⟨fun h => ?_, fun h => by rw [h]⟩
      exact atomLoc_inj (hne i) (hne j) h
    congr 1
    simp only [indicator, mem_ofPred_eq, hf, Pi.one_apply]

theorem part2_bwd (Ω E : Type*) [MeasurableSpace Ω] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : Ω → Measure E)
    (hM : Measurable M) (hprob : ∀ ω, M ω Set.univ = 1)
    (H : Measure E) [IsProbabilityMeasure H] (hH : ∀ x, H {x} = 0) :
    (∀ᵐ ω ∂P, PurelyAtomic (M ω)) ∧ EqualityPatternMoments P M H →
      HasIndependentLocations P M H := by
  rintro ⟨hPA, hEPM⟩
  have hP : ∀ ω, IsProbabilityMeasure (M ω) := fun ω => ⟨hprob ω⟩
  have hfin : ∀ ω, IsFiniteMeasure (M ω) := fun ω => inferInstance
  set HI := Measure.infinitePi fun _ : ℕ => H
  obtain ⟨e0⟩ := ‹Nonempty E›
  let wv : Ω → ℕ → ℝ≥0∞ := fun ω k => atomW M k ω
  have hwk : ∀ k, Measurable fun ω => wv ω k := fun k => measurable_atomW hM hfin k
  have hwv : Measurable wv := measurable_pi_lambda _ hwk
  set W := P.map wv
  have : IsProbabilityMeasure W := Measure.isProbabilityMeasure_map hwv.aemeasurable
  have hW1 : W univ = 1 := measure_univ
  have hW2 : W {w | ∑' j, w j = 1} = 1 := by
    rw [Measure.map_apply hwv measurableSet_tsum_one]
    have h' : ∀ᵐ ω ∂P, wv ω ∈ {w : ℕ → ℝ≥0∞ | ∑' j, w j = 1} :=
      hPA.mono fun ω h => (pa_iff_tsum M ω).mp h
    exact (prob_compl_eq_zero_iff (hwv measurableSet_tsum_one)).mp (ae_iff.mp h')
  refine ⟨W, hW1, hW2, ?_⟩
  have haeW := ae_fst_tsum W hW1 hW2 HI
  have hlaw2 : (W.prod HI).map (fun p => fromWeights p.1 p.2) =
      (W.prod HI).map (fun p => clamp e0 (fromWeights p.1 p.2)) := by
    refine Measure.map_congr (haeW.mono fun p hp => ?_)
    exact (clamp_of e0 (by rw [fromWeights_univ]; exact hp)).symm
  rw [hlaw2]
  refine law_eq_of_moments P (W.prod HI) M _ hM ((measurable_clamp e0).comp measurable_FW)
    hprob (fun p => clamp_univ e0 _) fun N A hA => ?_
  set S : Set (Fin N → E) := univ.pi A
  have hS : MeasurableSet S := MeasurableSet.univ_pi hA
  have hmw : ∀ J : Fin N → ℕ, Measurable fun w : ℕ → ℝ≥0∞ => ∏ i, w (J i) :=
    fun J => Finset.measurable_prod _ fun i _ => measurable_pi_apply _
  -- left side
  have hL : ∫⁻ ω, ∏ i, M ω (A i) ∂P = ∫⁻ ω, ∑' J : Fin N → ℕ, (∏ i, wv ω (J i)) *
      (iidSamples H N).map (fun y i => y (firstIndex J i)) S ∂P := by
    have e1 : ∀ ω, ∏ i, M ω (A i) = iidSamples (M ω) N S := fun ω =>
      (Measure.pi_pi (fun _ => M ω) A).symm
    simp_rw [e1]
    rw [hEPM N S hS,
      alg_identity P wv hwk (fun r => (iidSamples H N).map (fun x i => x (r i)) S)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mom_atoms P M hprob hPA _ (measurableSet_firstIndex_eq r)]
    simp_rw [pattern_atoms M]
    rfl
  -- right side
  have hR : ∫⁻ p, ∏ i, clamp e0 (fromWeights p.1 p.2) (A i) ∂(W.prod HI) =
      ∫⁻ ω, ∑' J : Fin N → ℕ, (∏ i, wv ω (J i)) *
        (iidSamples H N).map (fun y i => y (firstIndex J i)) S ∂P := by
    have hCp : ∀ μ, IsProbabilityMeasure (clamp e0 μ) := fun μ => ⟨clamp_univ e0 μ⟩
    have e1 : ∀ p : (ℕ → ℝ≥0∞) × (ℕ → E), ∏ i, clamp e0 (fromWeights p.1 p.2) (A i) =
        iidSamples (clamp e0 (fromWeights p.1 p.2)) N S := fun p =>
      (Measure.pi_pi (fun _ => clamp e0 (fromWeights p.1 p.2)) A).symm
    simp_rw [e1]
    calc ∫⁻ p, iidSamples (clamp e0 (fromWeights p.1 p.2)) N S ∂(W.prod HI)
        = ∫⁻ p, ∑' J : Fin N → ℕ, (∏ i, p.1 (J i)) * S.indicator 1 (fun i => p.2 (J i))
            ∂(W.prod HI) := by
          refine lintegral_congr_ae ?_
          filter_upwards [haeW] with p hp
          have hu : fromWeights p.1 p.2 univ = 1 := by rw [fromWeights_univ]; exact hp
          have : IsFiniteMeasure (fromWeights p.1 p.2) := ⟨by rw [hu]; simp⟩
          rw [clamp_of e0 hu]
          exact pi_fromWeights_apply N _ _ S hS
      _ = ∫⁻ w, ∑' J : Fin N → ℕ, (∏ i, w (J i)) *
            (iidSamples H N).map (fun y i => y (firstIndex J i)) S ∂W :=
          moment_prod_formula H W (fun w => w) (fun k => measurable_pi_apply k) S hS
      _ = _ := by
          rw [lintegral_map _ hwv]
          exact Measurable.tsum fun J => (hmw J).mul_const _
  rw [hL, hR]

end OMA.S_mo_295237

theorem OMA.solution : type_of% @OMA.S_mo_295237.main := by
  intro Ω E _ _ _ _ P _ M hM hprob
  exact ⟨OMA.S_mo_295237.part1 Ω E P M hM hprob, fun H _ hH =>
    ⟨OMA.S_mo_295237.part2_fwd Ω E P M hM hprob H hH,
      OMA.S_mo_295237.part2_bwd Ω E P M hM hprob H hH⟩⟩
