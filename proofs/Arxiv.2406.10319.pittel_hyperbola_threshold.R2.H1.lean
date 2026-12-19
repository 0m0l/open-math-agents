import OMAReductions.R_Arxiv_2406_10319_pittel_hyperbola_threshold_R2
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #187111 by xor2k.

/-! Concentration of the rank product of stable matchings in a random market. -/

open Filter Function MeasureTheory ProbabilityTheory Set StableMarriage Arxiv.«2406.10319»
open scoped BigOperators ENNReal Topology

namespace OMA.PittelProduct

open scoped Classical

-- The continuous representation of uniform rankings and the simplex volume
-- calculation are from LennonPittel.lennon_pittel_conjecture.R3.H1.
section

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]

theorem ae_injective_iid (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ), Function.Injective (x : Fin n → ℝ) := by
  let law : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have hind : iIndepFun (fun i (x : Fin n → ℝ) ↦ x i) law :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ _ ↦ hij
  have hi := (measurable_pi_apply i : Measurable (fun x : Fin n → ℝ ↦ x i))
  have hj := (measurable_pi_apply j : Measurable (fun x : Fin n → ℝ ↦ x j))

  have hpair : law.map (fun x ↦ (x i, x j)) = μ.prod μ :=
    ((indepFun_iff_map_prod_eq_prod_map_map hi.aemeasurable hj.aemeasurable).1
      (hind.indepFun hij)).trans
        (congrArg₂ Measure.prod (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
          (measurePreserving_eval (fun _ : Fin n ↦ μ) j).map_eq)
  let diagonal : Set (ℝ × ℝ) := {z | z.1 = z.2}
  have hd : MeasurableSet diagonal := measurableSet_eq_fun measurable_fst measurable_snd
  have hnull : (μ.prod μ) diagonal = 0 := by
    rw [Measure.prod_apply hd]
    have hsection (u : ℝ) : Prod.mk u ⁻¹' diagonal = {u} :=
      Set.ext fun _ ↦ eq_comm
    simp [hsection]
  have hpull : law {x | x i = x j} = 0 := by
    rw [← hpair, Measure.map_apply (hi.prodMk hj) hd] at hnull
    exact hnull
  exact ae_iff.2 (by simpa [hij] using hpull)

private theorem perm_eq_of_lt_iff {n : ℕ} {p q : Equiv.Perm (Fin n)}
    (h : ∀ i j, p i < p j ↔ q i < q j) : p = q := by
  let f := fun i ↦ q (p.symm i)
  have hf : StrictMono f := fun i j hij ↦ (h (p.symm i) (p.symm j)).1
    (by simpa using hij)
  exact Equiv.ext fun i ↦ by
    simpa [f] using (hf.id_le (p i)).antisymm (hf.le_id (p i))

theorem measurePreserving_rank_of_iid {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {r : (Fin n → ℝ) → Equiv.Perm (Fin n)} (hr : Measurable r)
    (hcmp : ∀ x, Function.Injective x → ∀ i j, r x i < r x j ↔ x i < x j) :
    MeasurePreserving r (Measure.pi fun _ : Fin n ↦ μ)
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure := by
  let law : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  let ν : Measure (Equiv.Perm (Fin n)) := law.map r
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hr.aemeasurable

  have hequal (p q : Equiv.Perm (Fin n)) : ν {p} = ν {q} := by
    let e : Equiv.Perm (Fin n) := q.trans p.symm
    let reindex := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e.symm
    have hm : MeasurePreserving reindex law law :=
      measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) e.symm
    have he (x : Fin n → ℝ) (i : Fin n) : reindex x i = x (e i) := by
      simp [reindex, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    have hcongr : r ⁻¹' ({p} : Set (Equiv.Perm (Fin n))) =ᶠ[ae law] reindex ⁻¹' (r ⁻¹' {q}) :=
      (ae_injective_iid μ n).mono fun x hx ↦ by
        have hre : r (reindex x) = e.trans (r x) := perm_eq_of_lt_iff fun i j ↦
          (hcmp (reindex x) (by
            simpa only [Function.Injective, Function.comp_apply, he] using hx.comp e.injective) i j).trans
            (by simpa only [he, Equiv.trans_apply] using (hcmp x hx (e i) (e j)).symm)
        apply propext
        change (r x = p) ↔ r (reindex x) = q
        rw [hre]
        constructor
        · rintro rfl
          simp [e, Equiv.trans_assoc]
        · intro h
          apply Equiv.ext
          intro i
          have hi := DFunLike.congr_fun h (e.symm i)
          simpa [e] using hi
    change law.map r {p} = law.map r {q}
    rw [Measure.map_apply hr (measurableSet_singleton p),
      Measure.map_apply hr (measurableSet_singleton q)]
    exact (measure_congr hcongr).trans
      (hm.measure_preimage (hr (measurableSet_singleton q)).nullMeasurableSet)
  refine ⟨hr, Measure.ext_of_singleton fun p ↦ ?_⟩

  have hsum : ν {p} * (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) = 1 := by
    calc
      _ = ∑' q : Equiv.Perm (Fin n), ν {q} := by
        rw [tsum_fintype, Finset.sum_congr rfl (fun q _ ↦ hequal q p), Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ = 1 := by simpa only [Measure.toPMF_apply] using ν.toPMF.tsum_coe
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p), PMF.uniformOfFintype_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left hsum

end

private noncomputable def scoreImage {n : ℕ} (x : Fin n → ℝ) : Finset ℝ :=
  Finset.univ.image x

private theorem card_scoreImage {n : ℕ} {x : Fin n → ℝ} (hx : Injective x) :
    (scoreImage x).card = n := by
  rw [scoreImage, Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]

private noncomputable def scoreEquiv {n : ℕ} (x : Fin n → ℝ) (hx : Injective x) :
    Fin n ≃ (scoreImage x : Set ℝ) :=
  Equiv.ofBijective (fun i ↦ ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩)
    ⟨fun _ _ h ↦ hx (congrArg Subtype.val h), fun y ↦
      let ⟨i, _, hi⟩ := Finset.mem_image.mp (show y.val ∈ Finset.univ.image x from y.property)
      ⟨i, Subtype.ext hi⟩⟩

noncomputable def rankPermutation {n : ℕ} (x : Fin n → ℝ) : Equiv.Perm (Fin n) := by
  classical
  exact if h : Injective x then
    (scoreEquiv x h).trans ((scoreImage x).orderIsoOfFin (card_scoreImage h)).symm.toEquiv
  else Equiv.refl _

theorem rankPermutation_lt_iff {n : ℕ} {x : Fin n → ℝ} (hx : Injective x) (i j : Fin n) :
    rankPermutation x i < rankPermutation x j ↔ x i < x j := by
  classical
  unfold rankPermutation
  rw [dif_pos hx]
  exact ((scoreImage x).orderIsoOfFin (card_scoreImage hx)).symm.lt_iff_lt
    (x := scoreEquiv x hx i) (y := scoreEquiv x hx j)

private def rankChamber {n : ℕ} (p : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {x | ∀ i j, p i < p j → x i < x j}

private theorem measurableSet_rankChamber {n : ℕ} (p : Equiv.Perm (Fin n)) :
    MeasurableSet (rankChamber p) := by
  unfold rankChamber
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j ↦ ?_
  by_cases h : p i < p j
  · simpa only [h, true_implies] using
      (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j) :
        MeasurableSet {x : Fin n → ℝ | x i < x j})
  · simp [h]

private theorem measurableSet_injective_row (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | Injective x} := by
  unfold Injective
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j ↦ ?_
  by_cases h : i = j
  · simp [h]
  · exact ((measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j) :
      MeasurableSet {x : Fin n → ℝ | x i = x j}).compl).congr (by ext x; simp [h])

private theorem rankPermutation_eq_iff {n : ℕ} {x : Fin n → ℝ} (hx : Injective x)
    (p : Equiv.Perm (Fin n)) : rankPermutation x = p ↔ x ∈ rankChamber p := by
  constructor
  · rintro rfl i j hij
    exact (rankPermutation_lt_iff hx i j).mp hij
  · intro hp
    have hmono : StrictMono (rankPermutation x ∘ p.symm) := fun i j hij ↦
      (rankPermutation_lt_iff hx (p.symm i) (p.symm j)).mpr <|
        hp (p.symm i) (p.symm j) (by simpa using hij)
    apply Equiv.ext
    intro i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, id_eq] using
      le_antisymm (hmono.le_id (p i)) (hmono.id_le (p i))

theorem measurable_rankPermutation (n : ℕ) :
    @Measurable (Fin n → ℝ) (Equiv.Perm (Fin n)) inferInstance ⊤ rankPermutation := by
  classical
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  apply measurable_to_countable'
  intro p
  have hpre : rankPermutation ⁻¹' {p} =
      ({x : Fin n → ℝ | Injective x} ∩ rankChamber p) ∪
        ({x : Fin n → ℝ | Injective x}ᶜ ∩ {x : Fin n → ℝ | Equiv.refl (Fin n) = p}) := by
    ext x
    by_cases hx : Injective x
    · simpa only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
        mem_compl_iff, hx, not_true_eq_false, true_and, false_and, or_false] using
          rankPermutation_eq_iff hx p
    · simp [rankPermutation, hx]
  rw [hpre]
  exact ((measurableSet_injective_row n).inter (measurableSet_rankChamber p)).union
    ((measurableSet_injective_row n).compl.inter (MeasurableSet.const _))

abbrev ScoreProfile (n : ℕ) := (Fin n ⊕ Fin n) → Fin n → ℝ

noncomputable def profileOfScores {n : ℕ} (x : ScoreProfile n) : StableMarriage.Profile n :=
  ⟨fun m ↦ rankPermutation (x (.inl m)), fun w ↦ rankPermutation (x (.inr w))⟩


noncomputable def unitScoreLaw : Measure ℝ :=
  volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unitScoreLaw :=
  ⟨by simp [unitScoreLaw, Real.volume_Icc]⟩

instance : NullSingletonClass unitScoreLaw :=
  Measure.restrict.instNullSingletonClass _

private noncomputable def rankRowsEquiv (n : ℕ) :
    ((Fin n ⊕ Fin n) → Equiv.Perm (Fin n)) ≃ StableMarriage.Profile n where
  toFun p := ⟨p ∘ Sum.inl, p ∘ Sum.inr⟩
  invFun p := Sum.elim p.manRank p.womanRank
  left_inv _ := funext fun i ↦ Sum.rec (fun _ ↦ rfl) (fun _ ↦ rfl) i
  right_inv := fun ⟨_, _⟩ ↦ rfl

local instance {n : ℕ} : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

local instance {n : ℕ} : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩

private theorem measurePreserving_rankRowsEquiv (n : ℕ) :
    MeasurePreserving (rankRowsEquiv n)
      (Measure.pi fun _ : Fin n ⊕ Fin n ↦
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure)
      (StableMarriage.uniformProfile n).toMeasure := by
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun p ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton p)]
  rw [show (rankRowsEquiv n) ⁻¹' {p} = {(rankRowsEquiv n).symm p} by
    ext x
    simp [← Equiv.eq_symm_apply]]
  rw [StableMarriage.uniformProfile, PMF.toMeasure_apply_singleton _ p (measurableSet_singleton _)]
  simp [← Fintype.card_congr (rankRowsEquiv n), ENNReal.inv_pow]

noncomputable def continuousScoreLaw (n : ℕ) : Measure (ScoreProfile n) :=
  Measure.pi fun _ : Fin n ⊕ Fin n ↦ Measure.pi fun _ : Fin n ↦ unitScoreLaw

instance (n : ℕ) : IsProbabilityMeasure (continuousScoreLaw n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n ⊕ Fin n ↦
    Measure.pi fun _ : Fin n ↦ unitScoreLaw))

theorem ae_injective_rows (n : ℕ) :
    ∀ᵐ x ∂continuousScoreLaw n, ∀ r, Function.Injective (x r) :=
  ae_all_iff.2 fun _ ↦ Measure.tendsto_eval_ae_ae.eventually (ae_injective_iid unitScoreLaw n)

theorem measurePreserving_profileOfScores (n : ℕ) :
    MeasurePreserving (@profileOfScores n) (continuousScoreLaw n)
      (StableMarriage.uniformProfile n).toMeasure :=
  (measurePreserving_rankRowsEquiv n).comp
    (measurePreserving_pi _ _ fun _ ↦
      measurePreserving_rank_of_iid unitScoreLaw (measurable_rankPermutation n)
        (fun _ hx ↦ rankPermutation_lt_iff hx))


def scoreSimplex (n : ℕ) (s : ℝ) : Set (Fin n → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ s}

theorem measurableSet_scoreSimplex (n : ℕ) (s : ℝ) :
    MeasurableSet (scoreSimplex n s) := by
  unfold scoreSimplex
  rw [ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)).inter
    (measurableSet_le (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const)

theorem volume_scoreSimplex (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    volume (scoreSimplex n s) = ENNReal.ofReal (s ^ n / (n.factorial : ℝ)) := by
  induction n generalizing s with
  | zero =>
    simp [scoreSimplex, hs, volume_pi]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    let S : Set (ℝ × (Fin n → ℝ)) :=
      {a | 0 ≤ a.1 ∧ a.2 ∈ scoreSimplex n (s - a.1)}
    have heq : e ⁻¹' S = scoreSimplex (n + 1) s := by
      ext y
      simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
        Fin.removeNth, Fin.succAbove_zero, Set.mem_preimage, S, scoreSimplex, mem_ofPred_eq,
        Fin.forall_fin_succ, Fin.sum_univ_succ]
      exact ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, by linarith [h.2.2]⟩,
        fun h ↦ ⟨h.1.1, h.1.2, by linarith [h.2]⟩⟩
    have hS : MeasurableSet S :=
      e.measurableSet_preimage.mp (heq.symm ▸ measurableSet_scoreSimplex _ _)
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove _ _
    rw [← heq, he.measure_preimage_emb e.measurableEmbedding]
    change ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) S = _
    rw [Measure.prod_apply hS]
    let f (t : ℝ) : ℝ := (s - t) ^ n / (n.factorial : ℝ)
    have hslice (t : ℝ) :
        volume (Prod.mk t ⁻¹' S) = (Icc 0 s).indicator (fun t ↦ ENNReal.ofReal (f t)) t := by
      by_cases ht : t ∈ Icc 0 s
      · rw [indicator_of_mem ht, ← ih (sub_nonneg.mpr ht.2)]
        congr 1
        ext y
        change (0 ≤ t ∧ y ∈ scoreSimplex n (s - t)) ↔ y ∈ scoreSimplex n (s - t)
        exact and_iff_right ht.1
      · rw [indicator_of_notMem ht]
        have hempty : Prod.mk t ⁻¹' S = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro y hy
          change 0 ≤ t ∧ (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ s - t at hy
          have hsum : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ ↦ hy.2.1 i
          exact ht ⟨hy.1, by linarith [hy.2.2]⟩
        rw [hempty, measure_empty]
    rw [lintegral_congr hslice, lintegral_indicator measurableSet_Icc]
    have hfi : IntegrableOn f (Icc 0 s) := (by fun_prop : Continuous f).integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hfi
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
        dsimp only [f]
        exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (Nat.cast_nonneg _))]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs]
    congr 1
    dsimp only [f]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ n) s, sub_self,
      sub_zero, integral_pow, zero_pow (by omega : n + 1 ≠ 0), sub_zero, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ]
    simp [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm]

theorem unitScoreLaw_Iio_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    unitScoreLaw (Set.Iio x) = ENNReal.ofReal x := by
  rw [unitScoreLaw, Measure.restrict_apply measurableSet_Iio]
  rw [show Set.Iio x ∩ Set.Icc 0 1 = Set.Ico 0 x by
    ext t
    exact ⟨fun ⟨hlt, hlo, _⟩ ↦ ⟨hlo, hlt⟩,
      fun ⟨hlo, hlt⟩ ↦ ⟨hlt, hlo, hlt.le.trans hx.2⟩⟩]
  rw [Real.volume_Ico, sub_zero]


private theorem lintegral_pi_mul {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (f : ι → E → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : ι → E, ∏ i, f i (x i) ∂(Measure.pi fun _ : ι ↦ μ)) =
      ∏ i, ∫⁻ t, f i t ∂μ := by
  let ν := Measure.pi fun _ : ι ↦ μ
  have hind : iIndepFun (fun i (x : ι → E) ↦ f i (x i)) ν :=
    iIndepFun_pi (fun i ↦ (hf i).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind
    (fun i ↦ (hf i).comp (measurable_pi_apply i))]
  congr 1
  funext i
  exact ((measurePreserving_eval (fun _ : ι ↦ μ) i).lintegral_comp (hf i))

abbrev Vec (n : ℕ) := Fin n → ℝ

private def total {n : ℕ} (x : Vec n) : ℝ := ∑ i, x i

private noncomputable def vecLaw (n : ℕ) : Measure (Vec n) :=
  Measure.pi fun _ ↦ unitScoreLaw

private instance (n : ℕ) : IsProbabilityMeasure (vecLaw n) := by
  unfold vecLaw
  infer_instance

private def cube {n : ℕ} (x : Vec n) : Prop := ∀ i, x i ∈ Icc (0 : ℝ) 1

private theorem ae_cube (n : ℕ) : ∀ᵐ x ∂vecLaw n, cube x :=
  ae_all_iff.2 fun _ ↦ Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Icc)

private theorem total_nonneg {n : ℕ} {x : Vec n} (hx : cube x) : 0 ≤ total x :=
  Finset.sum_nonneg fun i _ ↦ (hx i).1

private theorem total_le {n : ℕ} {x : Vec n} (hx : cube x) : total x ≤ n := by
  simpa [total] using (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hx i).2)

private theorem vecLaw_le_volume (n : ℕ) : vecLaw n ≤ volume := by
  rw [vecLaw, unitScoreLaw, volume_pi, ← Measure.restrict_pi_pi]
  exact Measure.restrict_le_self

private theorem vecLaw_total_le (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    vecLaw n {x | total x ≤ b} ≤ ENNReal.ofReal (b ^ n / (n.factorial : ℝ)) := by
  rw [← volume_scoreSimplex n hb]
  calc
    _ = vecLaw n (scoreSimplex n b) := measure_congr ((ae_cube n).mono fun x hx ↦
      propext (iff_and_self.mpr fun _ i ↦ (hx i).1))
    _ ≤ _ := vecLaw_le_volume n _

private theorem integral_exp_neg_mul {r a b : ℝ} (hr : 0 < r) :
    (∫ x in a..b, Real.exp (-r * x)) = (Real.exp (-r * a) - Real.exp (-r * b)) / r := by
  have h := intervalIntegral.mul_integral_comp_mul_left (a := a) (b := b) (f := Real.exp) (-r)
  rw [integral_exp] at h
  apply (eq_div_iff hr.ne').2
  linarith only [h]

private theorem lintegral_exp_total {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-r * total x)) ∂vecLaw n) =
      ENNReal.ofReal (((1 - Real.exp (-r)) / r) ^ n) := by
  have h (x : Vec n) : ENNReal.ofReal (Real.exp (-r * total x)) =
      ∏ i, ENNReal.ofReal (Real.exp (-r * x i)) := by
    rw [total, Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
    exact fun i _ ↦ Real.exp_nonneg _
  simp_rw [h]
  rw [vecLaw, lintegral_pi_mul unitScoreLaw
    (fun (_ : Fin n) (x : ℝ) ↦ ENNReal.ofReal (Real.exp (-r * x))) (by fun_prop),
    Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  unfold unitScoreLaw
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((by fun_prop : Continuous (fun x : ℝ ↦ Real.exp (-r * x))).integrableOn_Icc)
    (Eventually.of_forall fun _ ↦ Real.exp_nonneg _), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_exp_neg_mul hr]
  simp [ENNReal.ofReal_pow, div_nonneg, hr.le,
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr.le))]

private noncomputable def kernel {n : ℕ} (l : ℝ) (B : Set (Vec n)) : ℝ≥0∞ :=
  ∫⁻ x in B, ∫⁻ y, ENNReal.ofReal (Real.exp (-(l * total x) * total y)) ∂vecLaw n ∂vecLaw n

-- Integrating one vector gives an inverse power of the other vector's score sum.
-- On a mesh of width 1 / (2 * n), the simplex volume cancels the inverse power
-- up to a constant on each interval.
private theorem kernel_bound {n : ℕ} (hn : 0 < n) {l a : ℝ}
    (hl : 0 < l) (ha : 0 ≤ a) (B : Set (Vec n)) (hB : MeasurableSet B)
    (hcut : ∀ x ∈ B, 1 - Real.exp (-(l * total x)) ≤ a) :
    ENNReal.ofReal (l ^ n * n.factorial) * kernel l B ≤
      ENNReal.ofReal ((l / 2) ^ n + (2 * (n : ℝ)^2 + 1) * Real.exp 1 * a ^ n) := by
  classical
  let μ := vecLaw n
  let b (k : ℕ) : ℝ := (k : ℝ) / (2 * n)
  let C (k : ℕ) : Set (Vec n) := {x | total x ≤ b (k + 1)}
  let Q : Finset ℕ := Finset.Icc n (2 * n * n)
  let D : Set (Vec n) := {x | total x ≤ 1 / 2}
  let c (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((a / (l * b k)) ^ n)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hC (k : ℕ) : MeasurableSet (C k) := measurableSet_le (by unfold total; fun_prop) measurable_const
  have hD : MeasurableSet D := measurableSet_le (by unfold total; fun_prop) measurable_const
  have hBnd (x : Vec n) (hx : cube x) :
      B.indicator (fun x ↦ ∫⁻ y, ENNReal.ofReal
        (Real.exp (-(l * total x) * total y)) ∂μ) x ≤
      D.indicator (fun _ ↦ (1 : ℝ≥0∞)) x + ∑ k ∈ Q, (C k).indicator (fun _ ↦ c k) x := by
    by_cases hxb : x ∈ B
    · rw [indicator_of_mem hxb]
      by_cases hxd : x ∈ D
      · rw [indicator_of_mem hxd]
        refine (show (∫⁻ y, ENNReal.ofReal (Real.exp (-(l * total x) * total y)) ∂μ) ≤ 1 from ?_).trans
          (le_self_add)
        calc
          _ ≤ ∫⁻ _ : Vec n, (1 : ℝ≥0∞) ∂μ := lintegral_mono_ae ((ae_cube n).mono fun y hy ↦ by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hl.le (total_nonneg hx)))
                (total_nonneg hy))))
          _ = 1 := by simp [μ]
      · rw [indicator_of_notMem hxd, zero_add]
        have hxd' : (1 / 2 : ℝ) < total x := lt_of_not_ge hxd
        let k := ⌊(2 * (n : ℝ)) * total x⌋₊
        have hkn : n ≤ k := Nat.le_floor (by nlinarith)
        have hkN : k ≤ 2 * n * n := Nat.floor_le_of_le (by
          push_cast
          gcongr
          exact total_le hx)
        have hk : k ∈ Q := Finset.mem_Icc.mpr ⟨hkn, hkN⟩
        have hb0 : 0 < b k := div_pos (by exact_mod_cast hn.trans_le hkn) (by positivity)
        have hkb : b k ≤ total x := (div_le_iff₀ (by positivity : 0 < 2 * (n : ℝ))).mpr
          (by
            have hh := Nat.floor_le (show 0 ≤ (2 * (n : ℝ)) * total x by positivity)
            change (k : ℝ) ≤ _ at hh
            nlinarith only [hh])
        have hxC : x ∈ C k := by
          exact ((le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))).mpr
            (by
              have hh := (Nat.lt_floor_add_one ((2 * (n : ℝ)) * total x)).le
              change _ ≤ (k : ℝ) + 1 at hh
              push_cast
              nlinarith only [hh]))
        refine le_trans ?_ (Finset.single_le_sum (fun j _ ↦ zero_le) hk)
        rw [indicator_of_mem hxC, lintegral_exp_total (mul_pos hl (hb0.trans_le hkb))]
        apply ENNReal.ofReal_le_ofReal
        gcongr
        · exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hl.le (total_nonneg hx)))))
            (mul_nonneg hl.le (total_nonneg hx))
        · exact hcut x hxb
    · rw [indicator_of_notMem hxb]
      exact zero_le
  have hnorm (k : ℕ) (hk : k ∈ Q) :
      ENNReal.ofReal (l ^ n * n.factorial) * (c k * μ (C k)) ≤
        ENNReal.ofReal (Real.exp 1 * a ^ n) := by
    have hkn := (Finset.mem_Icc.mp hk).1
    have hkR : (0 : ℝ) < k := by exact_mod_cast hn.trans_le hkn
    have hb0 : 0 < b k := by dsimp [b]; positivity
    have hb1 : 0 ≤ b (k+1) := by dsimp [b]; positivity
    refine le_trans (mul_le_mul_right (mul_le_mul_right (vecLaw_total_le n hb1) _) _) ?_
    dsimp only [c]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (a / (l * b k)) ^ n),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ l ^ n * (n.factorial : ℝ))]
    apply ENNReal.ofReal_le_ofReal
    have hid : l ^ n * (n.factorial : ℝ) *
        ((a / (l * b k)) ^ n * (b (k + 1) ^ n / (n.factorial : ℝ))) =
          (1 + (k : ℝ)⁻¹) ^ n * a ^ n := by
      have hh : b (k + 1) / b k = 1 + (k : ℝ)⁻¹ := by
        dsimp [b]
        push_cast
        field_simp
      rw [← hh]
      simp only [div_pow, mul_pow]
      field_simp
    rw [hid]
    gcongr
    have hle : (1 + (k : ℝ)⁻¹) ^ n ≤ Real.exp ((k : ℝ)⁻¹) ^ n :=
      pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp ((k : ℝ)⁻¹)) _
    refine hle.trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by
      rw [← div_eq_mul_inv, div_le_one hkR]
      exact_mod_cast hkn)
  unfold kernel
  rw [← lintegral_indicator hB]
  refine le_trans (mul_le_mul_right (lintegral_mono_ae ((ae_cube n).mono hBnd)) _) ?_
  rw [lintegral_add_left (measurable_const.indicator hD),
    lintegral_indicator_const hD, lintegral_finsetSum _ (fun k _ ↦ measurable_const.indicator (hC k)),
    mul_add, Finset.mul_sum]
  simp_rw [lintegral_indicator_const (hC _)]
  rw [one_mul]
  have hsmall : ENNReal.ofReal (l ^ n * n.factorial) * μ D ≤ ENNReal.ofReal ((l / 2) ^ n) := by
    refine (mul_le_mul_right (vecLaw_total_le n (b := 1 / 2) (by positivity)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_pow]
    field_simp
    rw [one_pow, ← mul_pow]
    exact le_of_eq (by field_simp)
  have hcard : Q.card ≤ 2 * n * n + 1 := by
    rw [Nat.card_Icc]
    omega
  refine (add_le_add hsmall (Finset.sum_le_sum hnorm)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc ((2 * (n : ℝ)^2 + 1)) (Real.exp 1) (a^n)]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast (show Q.card ≤ 2 * n ^ 2 + 1 by simpa [pow_two, mul_assoc] using hcard)

abbrev Cell := (ℝ × ℝ) × Bool
abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Table (n : ℕ) := Edge n → Cell

private noncomputable def flagLaw (p : unitInterval) : Measure Bool :=
  bernoulliMeasure true false p

private instance (p : unitInterval) : IsProbabilityMeasure (flagLaw p) := by
  unfold flagLaw
  infer_instance

private noncomputable def cellLaw (p : unitInterval) : Measure Cell :=
  (unitScoreLaw.prod unitScoreLaw).prod (flagLaw p)

private instance (p : unitInterval) : IsProbabilityMeasure (cellLaw p) := by
  unfold cellLaw
  infer_instance

private noncomputable def tableLaw (n : ℕ) (p : unitInterval) : Measure (Table n) :=
  Measure.pi fun _ ↦ cellLaw p

private instance (n : ℕ) (p : unitInterval) : IsProbabilityMeasure (tableLaw n p) := by
  unfold tableLaw
  infer_instance

private theorem flagLaw_true (p : unitInterval) :
    flagLaw p {true} = ENNReal.ofReal (p : ℝ) := by
  rw [flagLaw, bernoulliMeasure_apply p (measurableSet_singleton _)]
  simpa using (ENNReal.ofReal_coe_nnreal (p := unitInterval.toNNReal p)).symm

private theorem flagLaw_false (p : unitInterval) :
    flagLaw p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [flagLaw, bernoulliMeasure_apply p (measurableSet_singleton _)]
  simpa using (ENNReal.ofReal_coe_nnreal (p := unitInterval.toNNReal (unitInterval.symm p))).symm

private def wifeHit (x : ℝ) : Set Cell := (Iio x ×ˢ univ) ×ˢ {true}
private def husbandHit (y : ℝ) : Set Cell := (univ ×ˢ Iio y) ×ˢ {true}
private def wifeOnly (x y : ℝ) : Set Cell := (Iio x ×ˢ Ici y) ×ˢ {true}
private def goodCell (x y : ℝ) : Set Cell := (wifeHit x ∩ husbandHit y)ᶜ

private theorem measurableSet_wifeHit (x : ℝ) : MeasurableSet (wifeHit x) :=
  (measurableSet_Iio.prod MeasurableSet.univ).prod (measurableSet_singleton _)

private theorem measurableSet_wifeOnly (x y : ℝ) : MeasurableSet (wifeOnly x y) :=
  (measurableSet_Iio.prod measurableSet_Ici).prod (measurableSet_singleton _)

private theorem wifeOnly_iff {x y : ℝ} {a : Cell} :
    a ∈ wifeOnly x y ↔ a ∈ wifeHit x ∧ a ∈ goodCell x y := by
  change ((a.1.1 < x ∧ y ≤ a.1.2) ∧ a.2 = true) ↔
    ((a.1.1 < x ∧ True) ∧ a.2 = true) ∧
      ¬ (((a.1.1 < x ∧ True) ∧ a.2 = true) ∧ ((True ∧ a.1.2 < y) ∧ a.2 = true)) at *
  simp only [true_and, and_true, ← not_lt (a := a.1.2)]
  tauto

private theorem cellLaw_wifeHit (p : unitInterval) {x : ℝ} (hx : x ∈ Icc 0 1) :
    cellLaw p (wifeHit x) = ENNReal.ofReal ((p : ℝ) * x) := by
  rw [cellLaw, wifeHit, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
    unitScoreLaw_Iio_of_mem_Icc hx, flagLaw_true p, mul_comm, ENNReal.ofReal_mul p.2.1]

private theorem cellLaw_wifeOnly (p : unitInterval) {x y : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    cellLaw p (wifeOnly x y) = ENNReal.ofReal ((p : ℝ) * x * (1 - y)) := by
  have hc : unitScoreLaw (Ici y) = ENNReal.ofReal (1 - y) := by
    rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _),
      measure_univ, unitScoreLaw_Iio_of_mem_Icc hy, ENNReal.ofReal_sub 1 hy.1, ENNReal.ofReal_one]
  rw [cellLaw, wifeOnly, Measure.prod_prod, Measure.prod_prod, hc,
    unitScoreLaw_Iio_of_mem_Icc hx, flagLaw_true p, ENNReal.ofReal_mul (mul_nonneg p.2.1 hx.1),
    ENNReal.ofReal_mul p.2.1]
  ac_rfl

private noncomputable def cellWeight (x y t : ℝ) (a : Cell) : ℝ≥0∞ :=
  (wifeHit x)ᶜ.indicator (fun _ ↦ 1) a +
    (wifeOnly x y).indicator (fun _ ↦ ENNReal.ofReal (Real.exp t)) a

private theorem measurable_cellWeight (x y t : ℝ) : Measurable (cellWeight x y t) :=
  (measurable_const.indicator (measurableSet_wifeHit x).compl).add
    (measurable_const.indicator (measurableSet_wifeOnly x y))

private theorem cellWeight_good {x y t : ℝ} {a : Cell} (ha : a ∈ goodCell x y) :
    cellWeight x y t a = ENNReal.ofReal (Real.exp (t * (if a ∈ wifeHit x then 1 else 0))) := by
  classical
  by_cases h : a ∈ wifeHit x
  · rw [cellWeight, indicator_of_notMem (show a ∉ (wifeHit x)ᶜ from not_not_intro h),
      indicator_of_mem (wifeOnly_iff.mpr ⟨h, ha⟩), zero_add, if_pos h, mul_one]
  · rw [cellWeight, indicator_of_mem h,
      indicator_of_notMem (fun hh ↦ h (wifeOnly_iff.mp hh).1), add_zero,
      if_neg h, mul_zero, Real.exp_zero, ENNReal.ofReal_one]

private theorem cellWeight_bound (p : unitInterval) {x y t : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    (∫⁻ a, cellWeight x y t a ∂cellLaw p) ≤
      ENNReal.ofReal (Real.exp (-(p : ℝ) * x * y +
        (Real.exp t - 1) * ((p : ℝ) * x * (1 - y)))) := by
  have hpx : 0 ≤ (p : ℝ) * x := mul_nonneg p.2.1 hx.1
  have hpx' : (p : ℝ) * x ≤ 1 := mul_le_one₀ p.2.2 hx.1 hx.2
  unfold cellWeight
  rw [lintegral_add_left (measurable_const.indicator (measurableSet_wifeHit x).compl),
    lintegral_indicator_const (measurableSet_wifeHit x).compl, one_mul,
    lintegral_indicator_const (measurableSet_wifeOnly x y),
    measure_compl (measurableSet_wifeHit x) (measure_ne_top _ _), measure_univ,
    cellLaw_wifeHit p hx, cellLaw_wifeOnly p hx hy,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hpx,
    ← ENNReal.ofReal_mul (Real.exp_nonneg t),
    ← ENNReal.ofReal_add (sub_nonneg.mpr hpx')
      (mul_nonneg (Real.exp_nonneg t) (mul_nonneg hpx (sub_nonneg.mpr hy.2)))]
  exact ENNReal.ofReal_le_ofReal (by
    convert Real.add_one_le_exp (-(p : ℝ) * x * y +
      (Real.exp t - 1) * ((p : ℝ) * x * (1 - y))) using 1; ring)

abbrev Off (n : ℕ) := {e : Edge n // e.1 ≠ e.2}
abbrev OffTable (n : ℕ) := Off n → Cell

private noncomputable def offLaw (n : ℕ) (p : unitInterval) : Measure (OffTable n) :=
  Measure.pi fun _ ↦ cellLaw p

private instance (n : ℕ) (p : unitInterval) : IsProbabilityMeasure (offLaw n p) := by
  unfold offLaw
  infer_instance

private def offStable {n : ℕ} (x y : Vec n) (a : OffTable n) : Prop :=
  ∀ e : Off n, a e ∈ goodCell (x e.1.1) (y e.1.2)

private noncomputable def wifeCount {n : ℕ} (x : Vec n) (a : OffTable n) : ℝ :=
  ∑ e : Off n, if a e ∈ wifeHit (x e.1.1) then 1 else 0

private noncomputable def husbandCount {n : ℕ} (y : Vec n) (a : OffTable n) : ℝ :=
  ∑ e : Off n, if a e ∈ husbandHit (y e.1.2) then 1 else 0

private def cross {n : ℕ} (p : ℝ) (x y : Vec n) : ℝ := p * total x * total y

private def diag {n : ℕ} (p : ℝ) (x y : Vec n) : ℝ := ∑ i, p * x i * y i

private def meanWife {n : ℕ} (p : ℝ) (x y : Vec n) : ℝ :=
  ∑ e : Off n, p * x e.1.1 * (1 - y e.1.2)

private theorem off_sum {n : ℕ} (f : Edge n → ℝ) :
    (∑ e : Off n, f e.1) + (∑ i : Fin n, f (i,i)) = ∑ i : Fin n, ∑ j : Fin n, f (i,j) := by
  classical
  rw [← Fintype.sum_prod_type, ← Finset.sum_filter_add_sum_filter_not
    (s := Finset.univ) (p := fun e : Edge n ↦ e.1 ≠ e.2) (f := f)]
  congr 1
  · exact (Finset.sum_subtype _ (by simp) _).symm
  · refine Finset.sum_bij (fun i _ ↦ (i,i)) (by simp) (by aesop) ?_ (by simp)
    rintro ⟨i,j⟩ hij
    have : i = j := by simpa using hij
    subst j
    exact ⟨i, Finset.mem_univ _, rfl⟩

private theorem cross_off {n : ℕ} (p : ℝ) (x y : Vec n) :
    (∑ e : Off n, p * x e.1.1 * y e.1.2) = cross p x y - diag p x y := by
  have h := off_sum fun e ↦ p * x e.1 * y e.2
  simp only [← Finset.mul_sum, ← Finset.sum_mul] at h
  linarith [show cross p x y = p * (∑ i, x i) * (∑ j, y j) from rfl,
    show diag p x y = ∑ i, p * x i * y i from rfl]

private theorem meanWife_bounds {n : ℕ} {p : ℝ} (hp : 0 ≤ p) {x y : Vec n}
    (hx : cube x) (hy : cube y) :
    0 ≤ meanWife p x y ∧
    meanWife p x y ≤ n * (p * total x) ∧
    n * (p * total x) - meanWife p x y ≤ p * total x + cross p x y := by
  have hdiag : 0 ≤ diag p x y := Finset.sum_nonneg fun i _ ↦ by
    exact mul_nonneg (mul_nonneg hp (hx i).1) (hy i).1
  have hcross : 0 ≤ cross p x y - diag p x y := by
    rw [← cross_off]
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (mul_nonneg hp (hx e.1.1).1) (hy e.1.2).1
  have hline : ∑ e : Off n, p * x e.1.1 = (n : ℝ) * (p * total x) - p * total x := by
    have h := off_sum (fun e ↦ p * x e.1)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h ⊢
    unfold total
    linarith only [h]
  refine ⟨Finset.sum_nonneg (fun e _ ↦ mul_nonneg (mul_nonneg hp (hx e.1.1).1)
    (sub_nonneg.mpr (hy e.1.2).2)), ?_, ?_⟩
  all_goals
    simp only [meanWife, mul_sub, mul_one, Finset.sum_sub_distrib, hline, cross_off]
    linarith [mul_nonneg hp (total_nonneg hx)]

private theorem diagonal_bound {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {x y : Vec n} (hx : cube x) (hy : cube y) {d : ℝ} (hd : 0 < d) :
    diag p x y ≤ d * cross p x y + 1 / (4 * d) := by
  set u := diag p x y with hu
  have hu0 : 0 ≤ u := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg hp (hx i).1) (hy i).1
  have huX : u ≤ p * total x := by
    rw [hu, diag, total, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right
      (mul_nonneg hp (hx i).1) (hy i).2
  have huY : u ≤ p * total y := by
    rw [hu, diag, total, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      calc
        _ = (p * y i) * x i := by ring
        _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hp (hy i).1) (hx i).2
  have hs : u * u ≤ cross p x y := calc
    _ ≤ (p * total x) * (p * total y) :=
      mul_le_mul huX huY hu0 (mul_nonneg hp (total_nonneg hx))
    _ = p * cross p x y := by unfold cross; ring
    _ ≤ _ := mul_le_of_le_one_left (by exact mul_nonneg (mul_nonneg hp (total_nonneg hx)) (total_nonneg hy)) hp1
  have hsq : 0 ≤ (2 * d * u - 1) ^ 2 := sq_nonneg _
  have h4 : 0 < 4 * d := by positivity
  have hi : (1 / (4 * d)) * (4 * d) = 1 := div_mul_cancel₀ _ h4.ne'
  apply (mul_le_mul_iff_left₀ h4).mp
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (2 * d))]

private theorem off_mgf {n : ℕ} (p : unitInterval) {x y : Vec n}
    (hx : cube x) (hy : cube y) (t b : ℝ) :
    offLaw n p {a | offStable x y a ∧ b ≤ t * wifeCount x a} ≤
      ENNReal.ofReal (Real.exp (-cross p x y + diag p x y +
        (Real.exp t - 1) * meanWife p x y - b)) := by
  classical
  let E : Set (OffTable n) := {a | offStable x y a ∧ b ≤ t * wifeCount x a}
  have hm : MeasurableSet E := by
    change MeasurableSet ({a | offStable x y a} ∩ {a | b ≤ t * wifeCount x a})
    apply MeasurableSet.inter
    · unfold offStable
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun e : Off n ↦
        (((measurableSet_wifeHit (x e.1.1)).inter
        ((MeasurableSet.univ.prod (measurableSet_Iio : MeasurableSet (Iio (y e.1.2)))).prod
          (measurableSet_singleton true))).compl).preimage (measurable_pi_apply e)
    · apply measurableSet_le measurable_const
      apply Measurable.const_mul
      exact Finset.measurable_sum _ fun e _ ↦
        measurable_const.indicator ((measurableSet_wifeHit _).preimage (measurable_pi_apply e))
  have hpoint (a : OffTable n) :
      E.indicator (fun _ ↦ (1 : ℝ≥0∞)) a ≤
        ENNReal.ofReal (Real.exp (-b)) *
          ∏ e : Off n, cellWeight (x e.1.1) (y e.1.2) t (a e) := by
    by_cases ha : a ∈ E
    · simp_rw [fun e : Off n ↦ cellWeight_good (t := t) (ha.1 e)]
      rw [indicator_of_mem ha, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_sum, ← Real.exp_add, ← ENNReal.ofReal_one]
      · apply ENNReal.ofReal_le_ofReal
        rw [← Real.exp_zero, Real.exp_le_exp, ← Finset.mul_sum]
        simpa [sub_eq_add_neg, add_comm, wifeCount] using sub_nonneg.mpr ha.2
    · rw [indicator_of_notMem ha]
      exact zero_le
  rw [show offLaw n p E = ∫⁻ a, E.indicator (fun _ ↦ 1) a ∂offLaw n p by
    rw [lintegral_indicator_const hm, one_mul]]
  refine (lintegral_mono hpoint).trans ?_
  have hg : Measurable (fun a : OffTable n ↦ ∏ e : Off n,
      cellWeight (x e.1.1) (y e.1.2) t (a e)) :=
    Finset.measurable_prod _ fun e _ ↦
      (measurable_cellWeight _ _ _).comp (measurable_pi_apply e)
  rw [lintegral_const_mul _ hg, offLaw,
    lintegral_pi_mul (cellLaw p) (fun e : Off n ↦ cellWeight (x e.1.1) (y e.1.2) t)
      (fun _ ↦ measurable_cellWeight _ _ _)]
  refine (mul_le_mul_right (Finset.prod_le_prod' fun e _ ↦ cellWeight_bound p (hx e.1.1)
    (hy e.1.2)) _).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_sum, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, cross_off, meanWife]
  unfold cross diag
  simp_rw [neg_mul, Finset.sum_neg_distrib]
  ring_nf
  exact le_of_eq rfl

private def scoresOfTable {n : ℕ} (a : Table n) : ScoreProfile n :=
  Sum.elim (fun i j ↦ (a (i,j)).1.1) (fun j i ↦ (a (i,j)).1.2)

private noncomputable def profileAndMask {n : ℕ} (a : Table n) : Profile n × Admissibility n :=
  (profileOfScores (scoresOfTable a), fun e ↦ (a e).2)

private theorem scoreUncurry_mp (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm
      (Measure.pi fun _ : Fin n ↦ vecLaw n)
      (Measure.pi fun _ : Edge n ↦ unitScoreLaw) := by
  refine ⟨(MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [MeasurableEquiv.map_apply]
  rw [show (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i ↦ Set.univ.pi fun j ↦ s (i,j)) by
    ext x
    simp [Set.mem_pi, Prod.forall]]
  unfold vecLaw
  simp_rw [Measure.pi_pi]
  rw [← Finset.prod_product']
  simp

private theorem scorePair_mp (n : ℕ) :
    MeasurePreserving (fun a : Edge n → ℝ × ℝ ↦
      Sum.elim (fun i j ↦ (a (i,j)).1) (fun j i ↦ (a (i,j)).2))
      (Measure.pi fun _ ↦ unitScoreLaw.prod unitScoreLaw) (continuousScoreLaw n) := by
  let e := MeasurableEquiv.curry (Fin n) (Fin n) ℝ
  have hc : MeasurePreserving e
      (Measure.pi fun _ : Edge n ↦ unitScoreLaw) (Measure.pi fun _ : Fin n ↦ vecLaw n) :=
    (scoreUncurry_mp n).symm
  let f := MeasurableEquiv.piCongrLeft (fun _ : Edge n ↦ ℝ) (Equiv.prodComm (Fin n) (Fin n))
  have hf : MeasurePreserving f (Measure.pi fun _ ↦ unitScoreLaw)
      (Measure.pi fun _ ↦ unitScoreLaw) :=
    measurePreserving_piCongrLeft (fun _ : Edge n ↦ unitScoreLaw) (Equiv.prodComm _ _)
  have h :=
    ((measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ vecLaw n)).symm.comp
      (hc.prod (hc.comp hf))).comp
        (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Edge n) (fun _ ↦ unitScoreLaw)
          (fun _ ↦ unitScoreLaw))
  convert h using 1
  · funext a r j
    cases r <;> rfl
  · rfl

private theorem scores_flags_mp (n : ℕ) (p : unitInterval) :
    MeasurePreserving (fun a : Table n ↦ (scoresOfTable a, fun e ↦ (a e).2))
      (tableLaw n p) ((continuousScoreLaw n).prod (Admissibility.law n p)) :=
  ((scorePair_mp n).prod (MeasurePreserving.id (Admissibility.law n p))).comp
    (measurePreserving_arrowProdEquivProdArrow (ℝ × ℝ) Bool (Edge n)
      (fun _ ↦ unitScoreLaw.prod unitScoreLaw) (fun _ ↦ flagLaw p))

private theorem profileAndMask_mp (n : ℕ) (p : unitInterval) :
    MeasurePreserving (@profileAndMask n) (tableLaw n p) (marketLaw n p) :=
  ((measurePreserving_profileOfScores n).prod (MeasurePreserving.id (Admissibility.law n p))).comp
    (scores_flags_mp n p)

private theorem ae_table_injective (n : ℕ) (p : unitInterval) :
    ∀ᵐ a ∂tableLaw n p, ∀ r, Injective (scoresOfTable a r) := by
  exact ((measurePreserving_fst (ν := Admissibility.law n p)).comp
    (scores_flags_mp n p)).quasiMeasurePreserving.ae (ae_injective_rows n)

private theorem pi_proj_mp {ι κ E : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (f : κ ↪ ι) :
    MeasurePreserving (fun a : ι → E ↦ a ∘ f) (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) := by
  classical
  let : Fintype {i // i ∈ Set.range f} := Subtype.fintype _
  let g : κ ≃ {i // i ∈ Set.range f} := Equiv.ofInjective f f.injective
  have h := (measurePreserving_piCongrLeft (fun _ : κ ↦ μ) g.symm).comp
    ((measurePreserving_fst (ν := Measure.pi fun _ : {i // i ∉ Set.range f} ↦ μ)).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ μ) (fun i ↦ i ∈ Set.range f)))
  convert h using 1
  funext a i
  simp [g, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    MeasurableEquiv.piEquivPiSubtypeProd_apply]

private def subtable {n m : ℕ} (f g : Fin m ↪ Fin n) (a : Table n) : Table m :=
  fun e ↦ a (f e.1, g e.2)

private theorem subtable_mp {n m : ℕ} (p : unitInterval) (f g : Fin m ↪ Fin n) :
    MeasurePreserving (subtable f g) (tableLaw n p) (tableLaw m p) :=
  pi_proj_mp (cellLaw p) (f.prodMap g)

private def transposeCell (a : Cell) : Cell := ((a.1.2, a.1.1), a.2)

private theorem transposeCell_mp (p : unitInterval) :
    MeasurePreserving transposeCell (cellLaw p) (cellLaw p) :=
  (Measure.measurePreserving_swap (μ := unitScoreLaw) (ν := unitScoreLaw)).prod
    (MeasurePreserving.id (flagLaw p))

private def swapOff {n : ℕ} : Off n ≃ Off n where
  toFun e := ⟨e.1.swap, e.2.symm⟩
  invFun e := ⟨e.1.swap, e.2.symm⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

private def flipOff {n : ℕ} (a : OffTable n) : OffTable n :=
  fun e ↦ transposeCell (a (swapOff e))

private theorem flipOff_mp (n : ℕ) (p : unitInterval) :
    MeasurePreserving (@flipOff n) (offLaw n p) (offLaw n p) := by
  exact (measurePreserving_pi _ _ (fun _ : Off n ↦ transposeCell_mp p)).comp
    (measurePreserving_piCongrLeft (fun _ : Off n ↦ cellLaw p) swapOff)

private theorem wifeCount_flipOff {n : ℕ} (y : Vec n) (a : OffTable n) :
    wifeCount y (flipOff a) = husbandCount y a := by
  classical
  unfold wifeCount husbandCount
  rw [← swapOff.sum_comp]
  apply Finset.sum_congr rfl
  intro e _
  simp [flipOff, transposeCell, swapOff, wifeHit, husbandHit]

private theorem offStable_flipOff {n : ℕ} (x y : Vec n) (a : OffTable n) :
    offStable y x (flipOff a) ↔ offStable x y a := by
  constructor <;> intro h e <;> specialize h (swapOff e) <;>
    simpa [flipOff, transposeCell, swapOff, goodCell, wifeHit, husbandHit, and_comm,
      and_left_comm] using h

abbrev Diag (n : ℕ) := {e : Edge n // e.1 = e.2}

private def diagEquiv (n : ℕ) : Fin n ≃ Diag n where
  toFun i := ⟨(i,i), rfl⟩
  invFun e := e.1.1
  left_inv _ := rfl
  right_inv := fun ⟨⟨i,j⟩, h⟩ ↦ by change i = j at h; subst j; rfl

private def diagonalData {n : ℕ} (a : Diag n → Cell) : (Vec n × Vec n) × (Fin n → Bool) :=
  ((fun i ↦ (a (diagEquiv n i)).1.1, fun i ↦ (a (diagEquiv n i)).1.2),
    fun i ↦ (a (diagEquiv n i)).2)

private theorem diagonalData_mp (n : ℕ) (p : unitInterval) :
    MeasurePreserving (@diagonalData n) (Measure.pi fun _ ↦ cellLaw p)
      (((vecLaw n).prod (vecLaw n)).prod (Measure.pi fun _ ↦ flagLaw p)) := by
  exact (((measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ ↦ unitScoreLaw)
    (fun _ ↦ unitScoreLaw)).prod (MeasurePreserving.id _)).comp
      (measurePreserving_arrowProdEquivProdArrow (ℝ × ℝ) Bool (Fin n)
        (fun _ ↦ unitScoreLaw.prod unitScoreLaw) (fun _ ↦ flagLaw p))).comp
      (measurePreserving_piCongrLeft (fun _ : Fin n ↦ cellLaw p) (diagEquiv n).symm)

private noncomputable def splitData {n : ℕ} (a : Table n) :
    (OffTable n × (Vec n × Vec n)) × (Fin n → Bool) :=
  ((fun e ↦ a e.1, (fun i ↦ (a (i,i)).1.1, fun i ↦ (a (i,i)).1.2)),
    fun i ↦ (a (i,i)).2)

private noncomputable def dataLaw (n : ℕ) (p : unitInterval) :
    Measure (OffTable n × (Vec n × Vec n)) :=
  (offLaw n p).prod ((vecLaw n).prod (vecLaw n))

private theorem splitData_mp (n : ℕ) (p : unitInterval) :
    MeasurePreserving (@splitData n) (tableLaw n p)
      ((dataLaw n p).prod (Measure.pi fun _ ↦ flagLaw p)) := by
  classical
  let μ : Measure (Diag n → Cell) := Measure.pi fun _ ↦ cellLaw p
  let ν := (vecLaw n).prod (vecLaw n)
  let κ : Measure (Fin n → Bool) := Measure.pi fun _ ↦ flagLaw p
  have hs := measurePreserving_piEquivPiSubtypeProd (fun _ : Edge n ↦ cellLaw p)
    (fun e ↦ e.1 = e.2)
  have h := ((measurePreserving_prodAssoc (μa := offLaw n p) (μb := ν) (μc := κ)).symm.comp
      ((MeasurePreserving.id (offLaw n p)).prod (diagonalData_mp n p))).comp
      ((Measure.measurePreserving_swap (μ := μ) (ν := offLaw n p)).comp hs)
  convert h using 1 <;> rfl

abbrev Data (n : ℕ) := OffTable n × (Vec n × Vec n)

private def stableData (n : ℕ) : Set (Data n) :=
  {z | offStable z.2.1 z.2.2 z.1}

private theorem continuous_cross (n : ℕ) (p : ℝ) :
    Continuous (fun z : Vec n × Vec n ↦ cross p z.1 z.2) := by
  unfold cross total
  fun_prop

private theorem measurable_wifeIndicator {n : ℕ} (e : Off n) :
    Measurable (fun z : Data n ↦ if z.1 e ∈ wifeHit (z.2.1 e.1.1) then (1 : ℝ) else 0) := by
  apply Measurable.ite _ measurable_const measurable_const
  have hm := (measurableSet_lt
    (by fun_prop : Measurable (fun z : Data n ↦ (z.1 e).1.1))
    (by fun_prop : Measurable (fun z : Data n ↦ z.2.1 e.1.1))).inter
    (measurableSet_eq_fun
      (by fun_prop : Measurable (fun z : Data n ↦ (z.1 e).2)) (measurable_const (a := true)))
  exact hm.congr (by ext z; simp [wifeHit])

private theorem measurable_wifeCount (n : ℕ) :
    Measurable (fun z : Data n ↦ wifeCount z.2.1 z.1) :=
  Finset.measurable_sum _ fun e _ ↦ measurable_wifeIndicator e

private theorem measurableSet_stableData (n : ℕ) : MeasurableSet (stableData n) := by
  unfold stableData offStable
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun e : Off n ↦ ?_
  have hm := (((measurableSet_lt
    (by fun_prop : Measurable (fun z : Data n ↦ (z.1 e).1.1))
    (by fun_prop : Measurable (fun z : Data n ↦ z.2.1 e.1.1))).inter
    (measurableSet_lt (by fun_prop : Measurable (fun z : Data n ↦ (z.1 e).1.2))
      (by fun_prop : Measurable (fun z : Data n ↦ z.2.2 e.1.2)))).inter
    (measurableSet_eq_fun (by fun_prop : Measurable (fun z : Data n ↦ (z.1 e).2))
      (measurable_const (a := true)))).compl
  apply hm.congr
  ext z
  simp only [mem_compl_iff, mem_inter_iff, mem_ofPred_eq, goodCell, wifeHit, husbandHit,
    mem_prod, mem_Iio, mem_univ, and_true, true_and, mem_singleton_iff]
  tauto

private def flipData {n : ℕ} (z : Data n) : Data n :=
  (flipOff z.1, z.2.swap)

private theorem flipData_mp (n : ℕ) (p : unitInterval) :
    MeasurePreserving (@flipData n) (dataLaw n p) (dataLaw n p) :=
  (flipOff_mp n p).prod Measure.measurePreserving_swap

private def ExpBound (E : (n : ℕ) → unitInterval → Set (Data n)) : Prop :=
  ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ n : ℕ, 0 < n → ∀ p : unitInterval, 0 < (p : ℝ) →
    ENNReal.ofReal ((p : ℝ) ^ n * n.factorial) * dataLaw n p (E n p) ≤
      ENNReal.ofReal (C * ((n : ℝ) + 1)^2 * Real.exp (-η * n))

private theorem ExpBound.mono {E F : (n : ℕ) → unitInterval → Set (Data n)}
    (hF : ExpBound F) (hEF : ∀ n p, E n p ⊆ F n p) : ExpBound E := by
  obtain ⟨C, η, hC, hη, h⟩ := hF
  exact ⟨C, η, hC, hη, fun n hn p hp ↦
    (mul_le_mul_right (measure_mono (hEF n p)) _).trans (h n hn p hp)⟩

private theorem ExpBound.flip {E : (n : ℕ) → unitInterval → Set (Data n)}
    (hE : ExpBound E) (hm : ∀ n p, MeasurableSet (E n p)) :
    ExpBound (fun n p ↦ flipData ⁻¹' E n p) := by
  obtain ⟨C, η, hC, hη, h⟩ := hE
  exact ⟨C, η, hC, hη, fun n hn p hp ↦ by
    rw [(flipData_mp n p).measure_preimage (hm n p).nullMeasurableSet]
    exact h n hn p hp⟩

private theorem ExpBound.union {E F : (n : ℕ) → unitInterval → Set (Data n)}
    (hE : ExpBound E) (hF : ExpBound F) : ExpBound (fun n p ↦ E n p ∪ F n p) := by
  obtain ⟨C, η, hC, hη, h⟩ := hE
  obtain ⟨D, ζ, hD, hζ, h'⟩ := hF
  refine ⟨C + D, min η ζ, by positivity, lt_min hη hζ, fun n hn p hp ↦ ?_⟩
  refine (mul_le_mul_right (measure_union_le (E n p) (F n p)) _).trans ?_
  rw [mul_add]
  refine (add_le_add (h n hn p hp) (h' n hn p hp)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h₁ : Real.exp (-η * n) ≤ Real.exp (-(min η ζ) * n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity))
  have h₂ : Real.exp (-ζ * n) ≤ Real.exp (-(min η ζ) * n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (by positivity))
  rw [add_mul, add_mul]
  gcongr

-- A bound on the conditional probability is integrated over the two
-- vectors of partner scores and then multiplied by the number of bijections.
private theorem expBound_of_slice {E : (n : ℕ) → unitInterval → Set (Data n)}
    {B : (n : ℕ) → unitInterval → Set (Vec n)}
    (hE : ∀ n p, MeasurableSet (E n p)) (hB : ∀ n p, MeasurableSet (B n p))
    {r a c C : ℝ} (hr : 0 < r) (ha : 0 < a) (hra : r / 2 ≤ a)
    (hc : 0 < c + Real.log r - Real.log a)
    (hcut : ∀ n p x, x ∈ B n p → 1 - Real.exp (-(r * (p : ℝ) * total x)) ≤ a)
    (hs : ∀ n p x y, cube x → cube y →
      offLaw n p ((fun w ↦ (w, x, y)) ⁻¹' E n p) ≤
        (B n p).indicator (fun x ↦ ENNReal.ofReal
          (Real.exp (C - c * n - (r * (p : ℝ) * total x) * total y))) x) :
    ExpBound E := by
  refine ⟨3 * Real.exp (1 + C), c + Real.log r - Real.log a, by positivity, hc,
    fun n hn p hp ↦ ?_⟩
  let l := r * (p : ℝ)
  let s := Real.exp (C - c * n)
  have hl : 0 < l := mul_pos hr hp
  have hla : l / 2 ≤ a := by
    dsimp [l]
    nlinarith [mul_le_of_le_one_right hr.le p.2.2]
  have hmass : dataLaw n p (E n p) ≤ ENNReal.ofReal s * kernel l (B n p) := by
    rw [dataLaw, Measure.prod_apply_symm (hE n p)]
    refine le_trans (lintegral_mono_ae (g := fun z : Vec n × Vec n ↦
      (B n p).indicator (fun x ↦ ENNReal.ofReal
        (Real.exp (C - c * n - (r * (p : ℝ) * total x) * total z.2))) z.1) ?_) ?_
    · have hx := (measurePreserving_fst (μ := vecLaw n) (ν := vecLaw n)).quasiMeasurePreserving.ae
        (ae_cube n)
      have hy := (measurePreserving_snd (μ := vecLaw n) (ν := vecLaw n)).quasiMeasurePreserving.ae
        (ae_cube n)
      filter_upwards [hx, hy] with z hz₁ hz₂
      exact hs n p z.1 z.2 hz₁ hz₂
    · simp only [s, l]
      have hfactor (x y : Vec n) :
          (B n p).indicator (fun x ↦ ENNReal.ofReal
            (Real.exp (C - c * n - (r * (p : ℝ) * total x) * total y))) x =
          ENNReal.ofReal (Real.exp (C - c * n)) *
            (B n p).indicator (fun x ↦ ENNReal.ofReal
              (Real.exp (-(r * (p : ℝ) * total x) * total y))) x := by
        by_cases hx : x ∈ B n p
        · rw [indicator_of_mem hx, indicator_of_mem hx, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
            ← Real.exp_add]
          congr 2
          ring
        · simp [indicator_of_notMem hx]
      let g (z : Vec n × Vec n) := (Prod.fst ⁻¹' B n p).indicator
        (fun z : Vec n × Vec n ↦ ENNReal.ofReal
          (Real.exp (-(r * (p : ℝ) * total z.1) * total z.2))) z
      have hg : Measurable g := Measurable.indicator (by unfold total; fun_prop)
        ((hB n p).preimage measurable_fst)
      have hg' (x y : Vec n) : g (x,y) = (B n p).indicator
          (fun x ↦ ENNReal.ofReal (Real.exp (-(r * (p : ℝ) * total x) * total y))) x := by
        by_cases hx : x ∈ B n p <;> simp [g, hx]
      have hgf (z : Vec n × Vec n) :
          (B n p).indicator (fun x ↦ ENNReal.ofReal
            (Real.exp (C - c * n - (r * (p : ℝ) * total x) * total z.2))) z.1 =
          ENNReal.ofReal (Real.exp (C - c * n)) * g z := by
        rw [hg']
        exact hfactor z.1 z.2
      simp_rw [hgf]
      rw [lintegral_const_mul _ hg, lintegral_prod _ hg.aemeasurable, kernel,
        ← lintegral_indicator (hB n p)]
      apply le_of_eq
      congr 1
      apply lintegral_congr
      intro x
      simp_rw [hg']
      by_cases hx : x ∈ B n p <;> simp [hx]
  refine (mul_le_mul_right hmass _).trans ?_
  have hnorm : ENNReal.ofReal ((p : ℝ)^n * n.factorial) =
      ENNReal.ofReal (r⁻¹ ^ n) * ENNReal.ofReal (l ^ n * n.factorial) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [l]
    have hh : r⁻¹ * (r * (p : ℝ)) = p := by
      rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    rw [← mul_assoc (r⁻¹ ^ n), ← mul_pow, hh]
  rw [hnorm]
  calc
    _ = ENNReal.ofReal (r⁻¹ ^ n) * ENNReal.ofReal s *
        (ENNReal.ofReal (l ^ n * n.factorial) * kernel l (B n p)) := by ac_rfl
    _ ≤ ENNReal.ofReal (r⁻¹ ^ n) * ENNReal.ofReal s *
        ENNReal.ofReal ((l / 2)^n + (2 * (n : ℝ)^2 + 1) * Real.exp 1 * a^n) :=
      mul_le_mul_right (kernel_bound hn hl ha.le _ (hB n p) (hcut n p)) _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hh : (l / 2)^n ≤ a^n := pow_le_pow_left₀ (by positivity) hla _
      have hP : (l / 2)^n + (2 * (n : ℝ)^2 + 1) * Real.exp 1 * a^n ≤
          3 * Real.exp 1 * ((n : ℝ) + 1)^2 * a^n := by
        calc
          _ ≤ (1 + (2 * (n : ℝ)^2 + 1) * Real.exp 1) * a^n := by nlinarith only [hh]
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
            have he' : 0 ≤ Real.exp 1 * n := by positivity
            have he'' : 0 ≤ Real.exp 1 * (n : ℝ)^2 := by positivity
            nlinarith only [he, he', he'']
      refine (mul_le_mul_of_nonneg_left hP (by positivity)).trans ?_
      apply le_of_eq
      have hrr : r⁻¹ ^ n = Real.exp (n * (-Real.log r)) := by
        rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log hr]
      have haa : a^n = Real.exp (n * Real.log a) := by
        rw [Real.exp_nat_mul, Real.exp_log ha]
      have hprod : r⁻¹ ^ n * s * a^n =
          Real.exp C * Real.exp (-(c + Real.log r - Real.log a) * n) := by
        dsimp only [s]
        rw [hrr, haa, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc
        _ = (3 * Real.exp 1 * ((n : ℝ) + 1)^2) * (r⁻¹ ^ n * s * a^n) := by ring
        _ = _ := by rw [hprod, Real.exp_add]; ring

private theorem offStable_mass {n : ℕ} (p : unitInterval) {x y : Vec n}
    (hx : cube x) (hy : cube y) :
    offLaw n p {w | offStable x y w} ≤
      ENNReal.ofReal (Real.exp (-cross p x y + diag p x y)) := by
  simpa using off_mgf p hx hy 0 0

private def crossTail (u : ℝ) (n : ℕ) (p : unitInterval) : Set (Data n) :=
  stableData n ∩ {z | if 1 < u then u * n ≤ cross p z.2.1 z.2.2
    else cross p z.2.1 z.2.2 ≤ u * n}

private theorem expBound_crossTail {u : ℝ} (hu : 1 / 2 ≤ u) (hu' : u ≤ 2) (hu1 : u ≠ 1) :
    ExpBound (crossTail u) := by
  classical
  have hu0 : 0 < u := by linarith
  let r := u⁻¹
  let q := u - 1 - Real.log u
  let d := min (q / 4) (|1 - r| / 2)
  have hr : 0 < r := inv_pos.mpr hu0
  have hq : 0 < q := sub_pos.mpr (Real.log_lt_sub_one_of_pos hu0 hu1)
  have herr : 1 - r ≠ 0 := by
    intro he
    have he' : r = 1 := by linarith
    exact hu1 (inv_eq_one.mp he')
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hdu : d * u ≤ q / 2 := by
    calc
      _ ≤ d * 2 := mul_le_mul_of_nonneg_left hu' hd.le
      _ ≤ _ := by linarith [min_le_left (q / 4) (|1 - r| / 2)]
  have hid : (1 - d - r) * u + Real.log r = q - d * u := by
    have he : r * u = 1 := inv_mul_cancel₀ hu0.ne'
    change _ + Real.log u⁻¹ = _
    rw [Real.log_inv]
    dsimp only [q]
    linarith only [he, show (1 - d - r) * u = u - d * u - r * u by ring]
  apply expBound_of_slice (B := fun _ _ ↦ univ) (r := r) (a := 1)
    (c := (1 - d - r) * u) (C := 1 / (4 * d))
  · intro n p
    unfold crossTail
    apply (measurableSet_stableData n).inter
    by_cases h : 1 < u
    · simp only [h, if_true]
      exact measurableSet_le measurable_const ((continuous_cross n p).measurable.comp measurable_snd)
    · simp only [h, if_false]
      exact measurableSet_le ((continuous_cross n p).measurable.comp measurable_snd) measurable_const
  · exact fun _ _ ↦ MeasurableSet.univ
  · exact hr
  · exact zero_lt_one
  · dsimp [r]
    rw [inv_eq_one_div, div_div, div_le_one (by positivity)]
    linarith
  · rw [Real.log_one, sub_zero, hid]
    linarith
  · exact fun _ _ _ _ ↦ sub_le_self _ (Real.exp_nonneg _)
  · intro n p x y hx hy
    let z := cross p x y
    rw [indicator_of_mem (mem_univ x)]
    by_cases hz : if 1 < u then u * n ≤ z else z ≤ u * n
    · have htail : (1 - d - r) * (u * n) ≤ (1 - d - r) * z := by
        by_cases huo : 1 < u
        · rw [if_pos huo] at hz
          have hr1 : r < 1 := inv_lt_one_of_one_lt₀ huo
          have hdp : d ≤ (1 - r) / 2 := by
            have h := min_le_right (q / 4) (|1 - r| / 2)
            change d ≤ _ at h
            rwa [abs_of_pos (sub_pos.mpr hr1)] at h
          exact mul_le_mul_of_nonneg_left hz (by linarith)
        · rw [if_neg huo] at hz
          have hr1 : 1 < r := one_lt_inv_iff₀.mpr ⟨hu0, lt_of_le_of_ne (le_of_not_gt huo) hu1⟩
          exact mul_le_mul_of_nonpos_left hz (by linarith)
      refine (measure_mono (fun w hw ↦ hw.1)).trans ?_
      refine (offStable_mass p hx hy).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      have hd' := diagonal_bound p.2.1 p.2.2 hx hy hd
      change diag p x y ≤ d * z + 1 / (4 * d) at hd'
      change -z + diag p x y ≤ _
      have he : (r * (p : ℝ) * total x) * total y = r * z := by dsimp [z, cross]; ring
      rw [he]
      nlinarith only [hd', htail]
    · have he : (fun w : OffTable n ↦ (w, x, y)) ⁻¹' crossTail u n p = ∅ := by
        ext w
        simp [crossTail, z, hz]
      rw [he, measure_empty]
      exact zero_le

private def smallTotal (K : ℝ) (n : ℕ) (p : unitInterval) : Set (Data n) :=
  stableData n ∩ {z | (p : ℝ) * total z.2.1 ≤ K}

private theorem measurableSet_smallTotal (K : ℝ) (n : ℕ) (p : unitInterval) :
    MeasurableSet (smallTotal K n p) :=
  (measurableSet_stableData n).inter (measurableSet_le (by unfold total; fun_prop) measurable_const)

private theorem expBound_smallTotal {K : ℝ} (hK : 1 ≤ K) : ExpBound (smallTotal K) := by
  let a := 1 - Real.exp (-K)
  let r := (1 + a) / 2
  let d := 1 - r
  have hhalf : (1 / 2 : ℝ) ≤ a := by
    dsimp [a]
    rw [Real.exp_neg, inv_eq_one_div]
    have he : 2 ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
    have h := (div_le_iff₀ (Real.exp_pos K)).mpr (show (1 : ℝ) ≤ 1 / 2 * Real.exp K by linarith)
    linarith
  have ha : 0 < a := by linarith
  have ha1 : a < 1 := sub_lt_self _ (Real.exp_pos _)
  have hr : a < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hd : 0 < d := sub_pos.mpr hr1
  apply expBound_of_slice (B := fun n p ↦ {x : Vec n | (p : ℝ) * total x ≤ K})
    (r := r) (a := a) (c := 0) (C := 1 / (4 * d))
  · exact measurableSet_smallTotal K
  · exact fun _ _ ↦ measurableSet_le (by unfold total; fun_prop) measurable_const
  · exact ha.trans hr
  · exact ha
  · linarith
  · rw [zero_add, sub_pos]
    exact Real.log_lt_log ha hr
  · intro n p x hx
    change (p : ℝ) * total x ≤ K at hx
    have h := mul_le_mul_of_nonneg_left hx (ha.trans hr).le
    have h' := mul_le_of_le_one_left (show 0 ≤ K by linarith) hr1.le
    have h'' : r * (p : ℝ) * total x ≤ K := by linarith only [h, h', mul_assoc r (p : ℝ) (total x)]
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h'')) _
  · intro n p x y hx hy
    by_cases h : (p : ℝ) * total x ≤ K
    · rw [indicator_of_mem (show x ∈ {x : Vec n | (p : ℝ) * total x ≤ K} from h)]
      refine (measure_mono (fun w hw ↦ hw.1)).trans ?_
      refine (offStable_mass p hx hy).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      have hh := diagonal_bound p.2.1 p.2.2 hx hy hd
      change -cross p x y + diag p x y ≤ _
      have he : (r * (p : ℝ) * total x) * total y = r * cross p x y := by unfold cross; ring
      rw [he]
      dsimp only [d] at hh
      nlinarith only [hh]
    · rw [indicator_of_notMem (show x ∉ {x : Vec n | (p : ℝ) * total x ≤ K} from h)]
      have he : (fun w : OffTable n ↦ (w, x, y)) ⁻¹' smallTotal K n p = ∅ := by
        ext w
        simp [smallTotal, h]
      rw [he, measure_empty]

private def wifeTail (α : ℝ) (n : ℕ) (p : unitInterval) : Set (Data n) :=
  stableData n ∩ {z | 8 / α ≤ (p : ℝ) * total z.2.1} ∩
    {z | cross p z.2.1 z.2.2 ≤ 2 * n} ∩
    {z | α * (n * ((p : ℝ) * total z.2.1)) <
      |(n + wifeCount z.2.1 z.1) - n * ((p : ℝ) * total z.2.1)|}

private theorem measurableSet_wifeTail (α : ℝ) (n : ℕ) (p : unitInterval) :
    MeasurableSet (wifeTail α n p) := by
  have hm := measurable_wifeCount n
  exact (((measurableSet_stableData n).inter (measurableSet_le measurable_const (by unfold total; fun_prop))).inter
    (measurableSet_le ((continuous_cross n p).measurable.comp measurable_snd) measurable_const)).inter
    (measurableSet_lt (by unfold total; fun_prop) (by unfold total; fun_prop))

private theorem wifeTail_slice {n : ℕ} (p : unitInterval) {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) {x y : Vec n} (hx : cube x) (hy : cube y)
    (hxK : 8 / α ≤ (p : ℝ) * total x) (hz : cross p x y ≤ 2 * n) :
    offLaw n p ((fun w ↦ (w, x, y)) ⁻¹' wifeTail α n p) ≤
      ENNReal.ofReal (2 * Real.exp (-cross p x y + diag p x y - (α^2 / 16) * n)) := by
  let U := (n : ℝ) * ((p : ℝ) * total x)
  let m := meanWife p x y
  let t := α / 4
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hu : (n : ℝ) ≤ U := by
    have hh : 1 ≤ (p : ℝ) * total x := (by
      apply (le_div_iff₀ hα).mpr
      linarith : 1 ≤ 8 / α).trans hxK
    simpa [U] using mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have he : |(n + m) - U| ≤ (α / 2) * U := by
    have hh : (p : ℝ) * total x ≤ n :=
      (mul_le_of_le_one_left (total_nonneg hx) p.2.2).trans (total_le hx)
    have hb := meanWife_bounds p.2.1 hx hy
    change 0 ≤ m ∧ m ≤ U ∧ U - m ≤ (p : ℝ) * total x + cross p x y at hb
    have hK : 8 ≤ (p : ℝ) * total x * α := (div_le_iff₀ hα).mp hxK
    have hK' := mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hK'' : 4 * (n : ℝ) ≤ (α / 2) * U := by dsimp [U]; nlinarith only [hK']
    exact abs_le.mpr ⟨by linarith [hb.2.2, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)], by
      linarith [hb.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
  let E (s : ℝ) : Set (OffTable n) :=
    {w | offStable x y w ∧ s * m + t * (α / 2) * U ≤ s * wifeCount x w}
  have hsub : ((fun w ↦ (w, x, y)) ⁻¹' wifeTail α n p) ⊆ E t ∪ E (-t) := by
    intro w hw
    have hs := hw.1.1.1
    have hw' : α * U < |(n + wifeCount x w) - U| := hw.2
    have hh : (α / 2) * U < |wifeCount x w - m| := by
      have hh := abs_add_le (wifeCount x w - m) ((n + m) - U)
      have hir : wifeCount x w - m + ((n + m) - U) = (n + wifeCount x w) - U := by ring
      rw [hir] at hh
      nlinarith only [hw', hh, he]
    rcases lt_abs.mp hh with h | h
    · left
      refine ⟨hs, ?_⟩
      have h' := mul_le_mul_of_nonneg_left h.le ht.le
      nlinarith only [h']
    · right
      refine ⟨hs, ?_⟩
      have h' := mul_le_mul_of_nonneg_left h.le ht.le
      nlinarith only [h']
  have hb (s : ℝ) (hs : s = t ∨ s = -t) :
      offLaw n p (E s) ≤
        ENNReal.ofReal (Real.exp (-cross p x y + diag p x y - (α^2 / 16) * n)) := by
    have hs1 : |s| ≤ 1 := by rcases hs with rfl | rfl <;> simpa [abs_of_pos ht] using ht1
    have hs2 : s^2 = t^2 := by rcases hs with rfl | rfl <;> ring
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hs1)).2
    rw [hs2] at h
    have hm := meanWife_bounds p.2.1 hx hy
    change 0 ≤ m ∧ m ≤ U ∧ _ at hm
    have h₁ := mul_le_mul_of_nonneg_right h hm.1
    have h₂ := mul_le_mul_of_nonneg_left hm.2.1 (sq_nonneg t)
    have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ α^2 / 16 by positivity)
    refine (off_mgf p hx hy s (s * m + t * (α / 2) * U)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    change -cross p x y + diag p x y + (Real.exp s - 1) * m -
      (s * m + t * (α / 2) * U) ≤ _
    dsimp only [t] at h₁ h₂ ⊢
    nlinarith only [h₁, h₂, h₃]
  calc
    _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add (hb t (Or.inl rfl)) (hb (-t) (Or.inr rfl))
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private theorem expBound_wifeTail {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ExpBound (wifeTail α) := by
  let c := α^2 / 16
  let r := (1 + Real.exp (-c / 2)) / 2
  let d := 1 - r
  have hc : 0 < c := by positivity
  have hr0 : 0 < r := by positivity
  have hexp : Real.exp (-c / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hd : 0 < d := sub_pos.mpr hr1
  apply expBound_of_slice (B := fun _ _ ↦ univ) (r := r) (a := 1) (c := c)
    (C := 1 / (4 * d) + Real.log 2)
  · exact measurableSet_wifeTail α
  · exact fun _ _ ↦ MeasurableSet.univ
  · exact hr0
  · exact zero_lt_one
  · linarith
  · have hh : Real.exp (-c / 2) < r := by dsimp [r]; linarith
    have hl := Real.log_lt_log (Real.exp_pos _) hh
    rw [Real.log_one]
    rw [Real.log_exp] at hl
    linarith
  · exact fun _ _ _ _ ↦ sub_le_self _ (Real.exp_nonneg _)
  · intro n p x y hx hy
    rw [indicator_of_mem (mem_univ x)]
    by_cases h : 8 / α ≤ (p : ℝ) * total x ∧ cross p x y ≤ 2 * n
    · refine (wifeTail_slice p hα hα1 hx hy h.1 h.2).trans ?_
      apply ENNReal.ofReal_le_ofReal
      nth_rw 1 [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh := diagonal_bound p.2.1 p.2.2 hx hy hd
      have hir : (r * (p : ℝ) * total x) * total y = r * cross p x y := by unfold cross; ring
      rw [hir]
      dsimp only [d] at hh
      change _ ≤ 1 / (4 * d) + Real.log 2 - c * n - r * cross p x y
      nlinarith only [hh, show d = 1 - r from rfl, show c = α^2 / 16 from rfl]
    · have he : (fun w : OffTable n ↦ (w, x, y)) ⁻¹' wifeTail α n p = ∅ := by
        ext w
        exact ⟨fun hw ↦ (h ⟨hw.1.1.2, hw.1.2⟩).elim, False.elim⟩
      rw [he, measure_empty]
      exact zero_le

private theorem measurable_husbandCount (n : ℕ) :
    Measurable (fun z : Data n ↦ husbandCount z.2.2 z.1) := by
  simpa only [Function.comp_def, flipData, Prod.fst_swap, wifeCount_flipOff] using
    (measurable_wifeCount n).comp (flipData_mp n (1 : unitInterval)).measurable

private def badData (ρ : ℝ) (n : ℕ) (p : unitInterval) : Set (Data n) :=
  stableData n ∩ {z | ρ < |((n + wifeCount z.2.1 z.1) * (n + husbandCount z.2.2 z.1)) /
    ((p : ℝ) * (n : ℝ)^3) - 1|}

private theorem measurableSet_badData (ρ : ℝ) (n : ℕ) (p : unitInterval) :
    MeasurableSet (badData ρ n p) := by
  have hw := measurable_wifeCount n
  have hh := measurable_husbandCount n
  exact (measurableSet_stableData n).inter (measurableSet_lt measurable_const (by fun_prop))

private theorem near_product {n : ℕ} (hn : 0 < n) {p S T W H α : ℝ} (hp : 0 < p)
    (hS : 0 < S) (hT : 0 < T) (hα : 0 < α) (hα1 : α ≤ 1)
    (hW : |W - n * (p * S)| ≤ α * (n * (p * S)))
    (hH : |H - n * (p * T)| ≤ α * (n * (p * T)))
    (hZ₁ : (1 - α) * n ≤ p * S * T) (hZ₂ : p * S * T ≤ (1 + α) * n) :
    |(W * H) / (p * (n : ℝ)^3) - 1| ≤ 8 * α := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let u := W / (n * (p * S))
  let v := H / (n * (p * T))
  let z := p * S * T / n
  have ratio {a b : ℝ} (hb : 0 < b) (h : |a - b| ≤ α * b) :
      1 - α ≤ a / b ∧ a / b ≤ 1 + α := by
    refine ⟨(le_div_iff₀ hb).mpr ?_, (div_le_iff₀ hb).mpr ?_⟩
    · linarith only [(abs_le.mp h).1, show (1 - α) * b = b - α * b by ring]
    · linarith only [(abs_le.mp h).2, show (1 + α) * b = b + α * b by ring]
  have hu := ratio (by positivity) hW
  have hv := ratio (by positivity) hH
  have hz : 1 - α ≤ z ∧ z ≤ 1 + α :=
    ⟨(le_div_iff₀ hnR).mpr hZ₁, (div_le_iff₀ hnR).mpr hZ₂⟩
  have he : (W * H) / (p * (n : ℝ)^3) = u * v * z := by
    dsimp [u, v, z]
    field_simp
  have hu0 : 0 ≤ u := (sub_nonneg.mpr hα1).trans hu.1
  have hv0 : 0 ≤ v := (sub_nonneg.mpr hα1).trans hv.1
  have hz0 : 0 ≤ z := (sub_nonneg.mpr hα1).trans hz.1
  have hlo : (1 - α)^3 ≤ u * v * z := by
    rw [pow_succ, pow_two]
    gcongr <;> first | exact hu.1 | exact hv.1 | exact hz.1
  have hhi : u * v * z ≤ (1 + α)^3 := by
    rw [pow_succ, pow_two]
    gcongr <;> first | exact hu.2 | exact hv.2 | exact hz.2
  rw [he, abs_le]
  have ha2 : α^2 ≤ α := by nlinarith [mul_nonneg hα.le (sub_nonneg.mpr hα1)]
  have ha3 : α^3 ≤ α := by nlinarith [mul_nonneg (sq_nonneg α) (sub_nonneg.mpr hα1)]
  constructor <;> nlinarith only [hlo, hhi, ha2, ha3, hα, sq_nonneg α,
    show 0 ≤ α^3 by positivity]

private theorem expBound_badData {ρ : ℝ} (hρ : 0 < ρ) : ExpBound (badData ρ) := by
  let α := min (ρ / 8) (1 / 4)
  have hα : 0 < α := lt_min (by positivity) (by norm_num)
  have hα1 : α ≤ 1 / 4 := min_le_right _ _
  have hαρ : 8 * α ≤ ρ := by linarith [min_le_left (ρ / 8) (1 / 4)]
  have hK : 1 ≤ 8 / α := (le_div_iff₀ hα).mpr (by linarith)
  have hL : ExpBound (crossTail (1 - α)) :=
    expBound_crossTail (by linarith) (by linarith) (by linarith)
  have hU : ExpBound (crossTail (1 + α)) :=
    expBound_crossTail (by linarith) (by linarith) (by linarith)
  have hX := expBound_smallTotal hK
  have hY := hX.flip (measurableSet_smallTotal (8 / α))
  have hW := expBound_wifeTail hα (by linarith)
  have hH := hW.flip (measurableSet_wifeTail α)
  apply (hL.union (hU.union (hX.union (hY.union (hW.union hH))))).mono
  intro n p z hz
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hc : cross p z.2.1 z.2.2 = 0 := by simp [cross, total]
    exact Or.inl ⟨hz.1, by simp [hc, show ¬1 < 1 - α by linarith]⟩
  by_contra hb
  change ¬ (z ∈ crossTail (1 - α) n p ∨ z ∈ crossTail (1 + α) n p ∨
    z ∈ smallTotal (8 / α) n p ∨ z ∈ flipData ⁻¹' smallTotal (8 / α) n p ∨
    z ∈ wifeTail α n p ∨ z ∈ flipData ⁻¹' wifeTail α n p) at hb
  push Not at hb
  rcases hb with ⟨hL', hU', hX', hY', hW', hH'⟩
  have hstable : flipData z ∈ stableData n :=
    (offStable_flipOff _ _ _).mpr hz.1
  have hZ₁ : (1 - α) * n ≤ cross p z.2.1 z.2.2 := le_of_lt (lt_of_not_ge (fun h ↦
    hL' ⟨hz.1, by simpa [show ¬1 < 1 - α by linarith] using h⟩))
  have hZ₂ : cross p z.2.1 z.2.2 ≤ (1 + α) * n := le_of_lt (lt_of_not_ge (fun h ↦
    hU' ⟨hz.1, by simpa [show 1 < 1 + α by linarith] using h⟩))
  have hX : 8 / α < (p : ℝ) * total z.2.1 := lt_of_not_ge fun h ↦ hX' ⟨hz.1, h⟩
  have hY : 8 / α < (p : ℝ) * total z.2.2 := lt_of_not_ge fun h ↦ hY' ⟨hstable, h⟩
  have hp : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (fun h ↦ by rw [← h, zero_mul] at hX; linarith)
  have hx : 0 < total z.2.1 := pos_of_mul_pos_right (by linarith : 0 < (p : ℝ) * total z.2.1) hp.le
  have hy : 0 < total z.2.2 := pos_of_mul_pos_right (by linarith : 0 < (p : ℝ) * total z.2.2) hp.le
  have hz2 : cross p z.2.1 z.2.2 ≤ 2 * n := by
    refine hZ₂.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hzflip : cross p (flipData z).2.1 (flipData z).2.2 = cross p z.2.1 z.2.2 := by
    dsimp [flipData, cross]
    ring
  have hw : |(n + wifeCount z.2.1 z.1) - n * ((p : ℝ) * total z.2.1)| ≤
      α * (n * ((p : ℝ) * total z.2.1)) :=
    le_of_not_gt fun h ↦ hW' ⟨⟨⟨hz.1, hX.le⟩, hz2⟩, h⟩
  have hh : |(n + husbandCount z.2.2 z.1) - n * ((p : ℝ) * total z.2.2)| ≤
      α * (n * ((p : ℝ) * total z.2.2)) := by
    apply le_of_not_gt
    intro h
    apply hH'
    refine ⟨⟨⟨hstable, hY.le⟩, ?_⟩, ?_⟩
    · change cross p (flipData z).2.1 (flipData z).2.2 ≤ _
      rwa [hzflip]
    · simpa [flipData, wifeCount_flipOff] using h
  exact (not_lt_of_ge ((near_product hn hp hx hy hα (by linarith) hw hh hZ₁ hZ₂).trans hαρ)) hz.2

private def badTable (ρ : ℝ) (n : ℕ) (p : unitInterval) : Set (Table n) :=
  splitData ⁻¹' (badData ρ n p ×ˢ ({fun _ : Fin n ↦ true} : Set (Fin n → Bool)))

private theorem measurableSet_badTable (ρ : ℝ) (n : ℕ) (p : unitInterval) :
    MeasurableSet (badTable ρ n p) :=
  ((measurableSet_badData ρ n p).prod (measurableSet_singleton _)).preimage
    (splitData_mp n p).measurable

private theorem badTable_bound {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ n : ℕ, 0 < n → ∀ p : unitInterval, 0 < (p : ℝ) →
      (n.factorial : ℝ≥0∞) * tableLaw n p (badTable ρ n p) ≤
        ENNReal.ofReal (C * ((n : ℝ) + 1)^2 * Real.exp (-η * n)) := by
  obtain ⟨C, η, hC, hη, hb⟩ := expBound_badData hρ
  refine ⟨C, η, hC, hη, fun n hn p hp ↦ ?_⟩
  rw [badTable, (splitData_mp n p).measure_preimage
    (((measurableSet_badData ρ n p).prod (measurableSet_singleton _)).nullMeasurableSet),
    Measure.prod_prod]
  have hf : (Measure.pi fun _ : Fin n ↦ flagLaw p) {fun _ ↦ true} =
      ENNReal.ofReal ((p : ℝ)^n) := by
    rw [show ({fun _ : Fin n ↦ true} : Set (Fin n → Bool)) = univ.pi (fun _ ↦ {true}) by
      ext f
      simp only [mem_singleton_iff, Set.mem_pi, mem_univ, true_implies, funext_iff],
      Measure.pi_pi]
    simp [flagLaw_true, ← ENNReal.ofReal_pow p.2.1]
  rw [hf]
  convert hb n hn p hp using 1
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  ac_rfl

private def MatchedSet (n m : ℕ) := {s : Finset (Fin n) // s.card = m}

private noncomputable instance (n m : ℕ) : Fintype (MatchedSet n m) :=
  Fintype.ofEquiv (↥((Finset.univ : Finset (Fin n)).powersetCard m))
    (Equiv.subtypeEquivProp (by simp [Finset.mem_powersetCard]))

private theorem card_matchedSet (n m : ℕ) : Fintype.card (MatchedSet n m) = n.choose m := by
  classical
  let e : ↥((Finset.univ : Finset (Fin n)).powersetCard m) ≃ MatchedSet n m :=
    Equiv.subtypeEquivProp (by simp [Finset.mem_powersetCard])
  rw [Fintype.card_congr e.symm]
  simp

private noncomputable def enum {n m : ℕ} (s : MatchedSet n m) : Fin m ↪ Fin n :=
  ((finCongr s.2.symm).trans s.1.equivFin.symm).toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩

private theorem mem_enum {n m : ℕ} (s : MatchedSet n m) (i : Fin m) : enum s i ∈ s.1 :=
  (((finCongr s.2.symm).trans s.1.equivFin.symm) i).2

private theorem exists_enum {n m : ℕ} (s : MatchedSet n m) {x : Fin n} (hx : x ∈ s.1) :
    ∃ i, enum s i = x := by
  obtain ⟨i, hi⟩ := ((finCongr s.2.symm).trans s.1.equivFin.symm).surjective ⟨x, hx⟩
  exact ⟨i, congrArg Subtype.val hi⟩

private theorem enumerate_matching {n : ℕ} (M : PartialMatching n) :
    let m := M.pairs.card
    m ≤ n ∧ ∃ (s t : MatchedSet n m) (π : Equiv.Perm (Fin m)),
      ∀ a : Edge n, a ∈ M.pairs ↔ ∃ i, a = (enum s i, enum t (π i)) := by
  classical
  let m := M.pairs.card
  let s : MatchedSet n m := ⟨M.pairs.image Prod.fst, Finset.card_image_of_injOn M.left_inj⟩
  let t : MatchedSet n m := ⟨M.pairs.image Prod.snd, Finset.card_image_of_injOn M.right_inj⟩
  refine ⟨?_, ?_⟩
  · have h := Finset.card_le_card (Finset.subset_univ s.1)
    simpa [s.2] using h
  have hw (i : Fin m) : ∃ w, (enum s i, w) ∈ M.pairs := by
    obtain ⟨e, he, hl⟩ := Finset.mem_image.mp (mem_enum s i)
    exact ⟨e.2, by simpa [← hl] using he⟩
  choose w hw using hw
  have hr (i : Fin m) : w i ∈ t.1 := Finset.mem_image.mpr ⟨(enum s i, w i), hw i, rfl⟩
  choose v hv using fun i ↦ exists_enum t (hr i)
  have hinj : Injective v := by
    intro i j hij
    apply (enum s).injective
    apply congrArg Prod.fst (M.right_inj (hw i) (hw j) ?_)
    exact (hv i).symm.trans ((congrArg (enum t) hij).trans (hv j))
  refine ⟨s, t, Equiv.ofBijective v hinj.bijective_of_finite, ?_⟩
  intro a
  constructor
  · intro ha
    obtain ⟨i, hi⟩ := exists_enum s (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    exact ⟨i, (M.left_inj ha (hw i) hi.symm).trans (Prod.ext rfl (hv i).symm)⟩
  · rintro ⟨i, rfl⟩
    change (enum s i, enum t (v i)) ∈ M.pairs
    rw [hv i]
    exact hw i

private theorem sum_embedding_eq {m n : ℕ} (f : Fin m ↪ Fin n) (v : Fin n → ℝ)
    (hv : ∀ i, (¬ ∃ j, f j = i) → v i = 0) : ∑ j : Fin m, v (f j) = ∑ i : Fin n, v i := by
  rw [← Finset.sum_map]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  exact hv i (fun ⟨j, hj⟩ ↦ hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩))

private theorem sum_matching_eq {n m : ℕ} {M : PartialMatching n} (f g : Fin m ↪ Fin n)
    (he : ∀ a : Edge n, a ∈ M.pairs ↔ ∃ i, a = (f i, g i)) (v : Edge n → ℝ) :
    ∑ a ∈ M.pairs, v a = ∑ i, v (f i, g i) := by
  let h : Fin m ↪ Edge n := ⟨fun i ↦ (f i, g i), fun _ _ hab ↦ f.injective (congrArg Prod.fst hab)⟩
  have hm : M.pairs = Finset.univ.map h := by
    ext a
    rw [Finset.mem_map, he]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ _, hi.symm⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, hi.symm⟩⟩
  rw [hm, Finset.sum_map]
  rfl

-- A preferred admissible edge to an unmatched participant would block the matching.
-- Thus both rank totals can be computed inside the submarket of matched participants.
private theorem matched_rank_data {n m : ℕ} {a : Table n}
    (ha : ∀ r, Injective (scoresOfTable a r)) {M : PartialMatching n}
    (hM : IsPartialStable (profileAndMask a).1 (profileAndMask a).2 M)
    (f g : Fin m ↪ Fin n) (he : ∀ e : Edge n, e ∈ M.pairs ↔ ∃ i, e = (f i, g i)) :
    let d := splitData (subtable f g a)
    d.1 ∈ stableData m ∧ d.2 = (fun _ ↦ true) ∧
      (totalWifeRank (profileAndMask a).1 (profileAndMask a).2 M : ℝ) =
        m + wifeCount d.1.2.1 d.1.1 ∧
      (totalHusbandRank (profileAndMask a).1 (profileAndMask a).2 M : ℝ) =
        m + husbandCount d.1.2.2 d.1.1 := by
  classical
  have hmatch (i : Fin m) : (f i, g i) ∈ M.pairs := (he _).mpr ⟨i, rfl⟩
  let P := (profileAndMask a).1
  let A := (profileAndMask a).2
  have hleft (i : Fin m) (j : Fin n) (hj : (f i,j) ∈ M.pairs) : j = g i :=
    congrArg Prod.snd (M.left_inj hj (hmatch i) rfl)
  have hright (j : Fin m) (i : Fin n) (hi : (i,g j) ∈ M.pairs) : i = f j :=
    congrArg Prod.fst (M.right_inj hi (hmatch j) rfl)
  refine ⟨?_, funext (fun i ↦ hM.1 _ (hmatch i)), ?_, ?_⟩
  · intro e hb
    have hh := hM.2 (f e.1.1) (g e.1.2)
    apply hh
    have h' : (a (f e.1.1,g e.1.2)).2 = true ∧
        (a (f e.1.1,g e.1.2)).1.1 < (a (f e.1.1,g e.1.1)).1.1 ∧
        (a (f e.1.1,g e.1.2)).1.2 < (a (f e.1.2,g e.1.2)).1.2 := by
      apply not_not.mp
      intro h
      have hb' : (a (f e.1.1,g e.1.2)).1.1 < (a (f e.1.1,g e.1.1)).1.1 ∧
          (a (f e.1.1,g e.1.2)).1.2 < (a (f e.1.2,g e.1.2)).1.2 ∧
          (a (f e.1.1,g e.1.2)).2 = true := by
        simp only [mem_inter_iff, wifeHit, husbandHit, mem_prod, mem_Iio,
          mem_univ, true_and, and_true, mem_singleton_iff, splitData, subtable] at hb
        tauto
      exact h ⟨hb'.2.2, hb'.1, hb'.2.1⟩
    refine ⟨h'.1, ?_, ?_⟩
    · intro w hw
      have heq := hleft e.1.1 w hw
      subst w
      exact (rankPermutation_lt_iff (ha (.inl (f e.1.1))) _ _).mpr h'.2.1
    · intro i hi
      have hh := hright e.1.2 i hi
      subst i
      exact (rankPermutation_lt_iff (ha (.inr (g e.1.2))) _ _).mpr h'.2.2
  · let v (i : Fin m) (w : Fin n) : ℝ :=
      if A (f i,w) ∧ P.manRank (f i) w < P.manRank (f i) (g i) then 1 else 0
    have hv (i : Fin m) (w : Fin n) (hw : ¬ ∃ j, g j = w) : v i w = 0 := by
      apply if_neg
      intro hh
      apply hM.2 (f i) w
      exact ⟨hh.1, fun w' hw' ↦ (hleft i w' hw').symm ▸ hh.2, fun i' hi' ↦
        (hw (by obtain ⟨j, hj⟩ := (he _).mp hi'; exact ⟨j, (congrArg Prod.snd hj).symm⟩)).elim⟩
    have hv' (i j : Fin m) : v i (g j) =
        (if a (f i,g j) ∈ wifeHit ((a (f i,g i)).1.1) then 1 else 0) := by
      unfold v
      congr 1
      apply propext
      change ((a (f i,g j)).2 = true ∧
        rankPermutation (scoresOfTable a (.inl (f i))) (g j) <
          rankPermutation (scoresOfTable a (.inl (f i))) (g i)) ↔ _
      rw [rankPermutation_lt_iff (ha _)]; simp [wifeHit, scoresOfTable, and_comm]
    have hsum (i : Fin m) : (wifeRank P A (f i) (g i) : ℝ) = 1 + ∑ j : Fin m, v i (g j) := by
      rw [sum_embedding_eq g _ (hv i), wifeRank, Nat.cast_add, Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_one, Nat.cast_ite, Nat.cast_zero, v]
    change (totalWifeRank P A M : ℝ) = _
    rw [totalWifeRank, Nat.cast_sum, sum_matching_eq f g he]
    simp_rw [hsum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin, mul_one]
    congr 1
    have hoff := off_sum (fun e ↦ v e.1 (g e.2))
    have hd : (∑ i, v i (g i)) = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [v]
    rw [hd, add_zero] at hoff
    rw [← hoff]
    exact Finset.sum_congr rfl fun e _ ↦ hv' e.1.1 e.1.2
  · let v (i : Fin n) (j : Fin m) : ℝ :=
      if A (i,g j) ∧ P.womanRank (g j) i < P.womanRank (g j) (f j) then 1 else 0
    have hv (i : Fin n) (j : Fin m) (hi : ¬ ∃ k, f k = i) : v i j = 0 := by
      apply if_neg
      intro hh
      apply hM.2 i (g j)
      exact ⟨hh.1, fun j' hj' ↦
        (hi (by obtain ⟨k, hk⟩ := (he _).mp hj'; exact ⟨k, (congrArg Prod.fst hk).symm⟩)).elim,
        fun i' hi' ↦ (hright j i' hi').symm ▸ hh.2⟩
    have hv' (i j : Fin m) : v (f i) j =
        (if a (f i,g j) ∈ husbandHit ((a (f j,g j)).1.2) then 1 else 0) := by
      unfold v
      congr 1
      apply propext
      change ((a (f i,g j)).2 = true ∧
        rankPermutation (scoresOfTable a (.inr (g j))) (f i) <
          rankPermutation (scoresOfTable a (.inr (g j))) (f j)) ↔ _
      rw [rankPermutation_lt_iff (ha _)]; simp [husbandHit, scoresOfTable, and_comm]
    have hsum (j : Fin m) : (husbandRank P A (f j) (g j) : ℝ) = 1 + ∑ i : Fin m, v (f i) j := by
      rw [sum_embedding_eq f _ (fun i hi ↦ hv i j hi), husbandRank, Nat.cast_add, Finset.card_filter,
        Nat.cast_sum]
      simp only [Nat.cast_one, Nat.cast_ite, Nat.cast_zero, v]
    change (totalHusbandRank P A M : ℝ) = _
    rw [totalHusbandRank, Nat.cast_sum, sum_matching_eq f g he]
    simp_rw [hsum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin, mul_one]
    congr 1
    rw [Finset.sum_comm]
    have hoff := off_sum (fun e ↦ v (f e.1) e.2)
    have hd : (∑ i, v (f i) i) = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [v]
    rw [hd, add_zero] at hoff
    rw [← hoff]
    exact Finset.sum_congr rfl fun e _ ↦ hv' e.1.1 e.1.2

private def noEdges {n m : ℕ} (s t : MatchedSet n m) : Set (Table n) :=
  univ.pi fun e ↦ if e.1 ∉ s.1 ∧ e.2 ∉ t.1 then (univ : Set (ℝ × ℝ)) ×ˢ {false} else univ

private theorem noEdges_mass {n m : ℕ} (p : unitInterval) (s t : MatchedSet n m) :
    tableLaw n p (noEdges s t) ≤ ENNReal.ofReal (Real.exp (-(p : ℝ) * (n - m : ℕ)^2)) := by
  classical
  rw [tableLaw, noEdges, Measure.pi_pi]
  have h (e : Edge n) : cellLaw p (if e.1 ∉ s.1 ∧ e.2 ∉ t.1 then
      (univ : Set (ℝ × ℝ)) ×ˢ {false} else univ) =
      if e.1 ∉ s.1 ∧ e.2 ∉ t.1 then ENNReal.ofReal (1 - (p : ℝ)) else 1 := by
    split_ifs <;> simp [cellLaw, Measure.prod_prod, flagLaw_false]
  simp_rw [h]
  rw [← Finset.prod_filter, Finset.prod_const]
  have hcard : (Finset.univ.filter (fun e : Edge n ↦ e.1 ∉ s.1 ∧ e.2 ∉ t.1)).card =
      (n - m)^2 := by
    have hh : (Finset.univ.filter (fun e : Edge n ↦ e.1 ∉ s.1 ∧ e.2 ∉ t.1)) =
        s.1ᶜ ×ˢ t.1ᶜ := by
      ext e
      simp
    rw [hh, Finset.card_product, Finset.card_compl, Finset.card_compl,
      Fintype.card_fin, s.2, t.2, pow_two]
  rw [hcard, ← ENNReal.ofReal_pow (sub_nonneg.mpr p.2.2)]
  apply ENNReal.ofReal_le_ofReal
  rw [show -(p : ℝ) * ((n - m : ℕ) : ℝ)^2 = (((n - m)^2 : ℕ) : ℝ) * (-(p : ℝ)) by push_cast; ring]
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr p.2.2) (by linarith [Real.add_one_le_exp (-(p : ℝ))]) _

private theorem measure_exists_le {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) (E : I → Set X) (b : ℝ≥0∞) (hb : ∀ i, μ (E i) ≤ b) :
    μ {x | ∃ i, x ∈ E i} ≤ (Fintype.card I : ℝ≥0∞) * b := by
  classical
  rw [Set.ofPred_exists]
  refine (measure_iUnion_le E).trans ?_
  rw [tsum_fintype]
  exact (Finset.sum_le_sum (fun i _ ↦ hb i)).trans_eq (by simp [nsmul_eq_mul])

private theorem stable_noEdges {n m : ℕ} {a : Table n} {M : PartialMatching n}
    (hM : IsPartialStable (profileAndMask a).1 (profileAndMask a).2 M)
    (s t : MatchedSet n m) (π : Equiv.Perm (Fin m))
    (he : ∀ e : Edge n, e ∈ M.pairs ↔ ∃ i, e = (enum s i, enum t (π i))) :
    a ∈ noEdges s t := by
  classical
  intro e _
  dsimp only
  split_ifs with h
  · have hf : ¬ (a e).2 = true := by
      intro hf
      apply hM.2 e.1 e.2
      refine ⟨hf, ?_, ?_⟩
      · intro w hw
        obtain ⟨i, hi⟩ := (he _).mp hw
        exact (h.1 ((congrArg Prod.fst hi).symm ▸ mem_enum s i)).elim
      · intro i hi
        obtain ⟨j, hj⟩ := (he _).mp hi
        exact (h.2 ((congrArg Prod.snd hj).symm ▸ mem_enum t (π j))).elim
    exact ⟨mem_univ _, by simpa using hf⟩
  · exact mem_univ _

private def badMarket (ρ : ℝ) (n : ℕ) (p : unitInterval) : Set (Profile n × Admissibility n) :=
  {ω | ∃ M, IsPartialStable ω.1 ω.2 M ∧
    ρ < |((totalWifeRank ω.1 ω.2 M : ℝ) * (totalHusbandRank ω.1 ω.2 M : ℝ)) /
      ((p : ℝ) * (n : ℝ)^3) - 1|}

private theorem marketLaw_eq_pullback (ρ : ℝ) (n : ℕ) (p : unitInterval) :
    marketLaw n p (badMarket ρ n p) = tableLaw n p (profileAndMask ⁻¹' badMarket ρ n p) :=
  ((profileAndMask_mp n p).measure_preimage (MeasurableSet.of_discrete.nullMeasurableSet)).symm

private theorem scale_rank_product {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) {p L ρ τ δ : ℝ}
    (hp : 0 < p) (hτ : 0 ≤ τ)
    (hsize : ((n - m : ℕ) : ℝ) ≤ δ * n) (hρ : τ + 3 * δ ≤ ρ)
    (hL : |L / (p * (m : ℝ)^3) - 1| ≤ τ) :
    |L / (p * (n : ℝ)^3) - 1| ≤ ρ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hm.trans_le hmn
  let r := (m : ℝ) / n
  let q := L / (p * (m : ℝ)^3)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := (div_le_one hnR).mpr (by exact_mod_cast hmn)
  have hrδ : 1 - r ≤ δ := by
    have hh : (1 - r) * (n : ℝ) = n - m := by
      dsimp [r]
      field_simp
    apply (mul_le_mul_iff_left₀ hnR).mp
    rw [hh]
    rwa [Nat.cast_sub hmn] at hsize
  have he : L / (p * (n : ℝ)^3) = q * r^3 := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    dsimp [q, r]
    field_simp
  have hr3 : 0 ≤ r^3 := by positivity
  have hr31 : r^3 ≤ 1 := pow_le_one₀ hr0 hr1
  have hdiff : 1 - r^3 ≤ 3 * δ := by
    have hr2 : r^2 ≤ 1 := pow_le_one₀ hr0 hr1
    have hh := mul_le_mul_of_nonneg_left (show 1 + r + r^2 ≤ 3 by linarith)
      (sub_nonneg.mpr hr1)
    nlinarith only [hh, hrδ]
  rw [he, show q * r^3 - 1 = (q - 1) * r^3 + (r^3 - 1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hr3, abs_of_nonpos (sub_nonpos.mpr hr31)]
  have hh : |q - 1| * r^3 ≤ τ := (mul_le_mul_of_nonneg_right hL hr3).trans
    (mul_le_of_le_one_right hτ hr31)
  linarith

private theorem choose_small {n k : ℕ} (hk : k ≤ n) {u : ℝ} (hu : 0 < u) :
    (n.choose k : ℝ) ≤ Real.exp (u * n + (-Real.log u) * k) := by
  have h := Finset.single_le_sum (s := Finset.range (n+1))
    (f := fun m ↦ u^m * (1 : ℝ)^(n-m) * (n.choose m : ℝ))
    (fun m _ ↦ by positivity) (Finset.mem_range.mpr (by omega : k < n+1))
  rw [← add_pow] at h
  simp only [one_pow, mul_one] at h
  have h' : (n.choose k : ℝ) ≤ (u^k)⁻¹ * (u + 1)^n := by
    apply (mul_le_mul_iff_right₀ (pow_pos hu k)).mp
    rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hu k).ne', one_mul]
    simpa [mul_comm] using h
  refine h'.trans ?_
  have hi : (u^k)⁻¹ = Real.exp ((-Real.log u) * k) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hu, inv_pow]
  rw [hi, Real.exp_add, mul_comm (Real.exp ((-Real.log u) * k))]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  rw [mul_comm u, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp u) _

-- An empty rectangle bounds the probability of a large unmatched set.
-- For small unmatched sets the binomial theorem controls the choices of submarket.
private theorem stable_market_bound {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      ∀ p : unitInterval, (9 / 4 : ℝ) * (Real.log n)^2 / n < (p : ℝ) →
        marketLaw n p (badMarket ρ n p) ≤
          ENNReal.ofReal ((n + 1) * (C * ((n : ℝ) + 1)^2 * Real.exp (-η / 4 * n) +
            Real.exp (-(n : ℝ)))) := by
  classical
  let τ := ρ / 2
  have hτ : 0 < τ := by positivity
  obtain ⟨C, η, hC, hη, hb⟩ := badTable_bound hτ
  let u := min (η / 16) (1 / 2)
  have hu : 0 < u := lt_min (by positivity) (by norm_num)
  have hu1 : u < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have huη : u ≤ η / 16 := min_le_left _ _
  let v := -Real.log u
  have hv : 0 < v := neg_pos.mpr (Real.log_neg hu hu1)
  let δ := min (min (1 / 2) (ρ / 6)) (η / (16 * v))
  have hδ : 0 < δ := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδρ : δ ≤ ρ / 6 := (min_le_left _ _).trans (min_le_right _ _)
  have hδv : v * δ ≤ η / 16 := by
    have h := (le_div_iff₀ (show 0 < 16 * v by positivity)).mp
      (min_le_right (min (1 / 2) (ρ / 6)) (η / (16 * v)))
    nlinarith only [h]
  refine ⟨C, η, hC, hη, ?_⟩
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hlog.eventually_ge_atTop (2 / δ)] with n hn hnδ
  intro p hp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : 0 < (p : ℝ) := lt_of_le_of_lt (by positivity) hp
  let E (m : Fin (n+1)) : Set (Table n) :=
    if δ * n ≤ ((n - (m : ℕ) : ℕ) : ℝ) then
      {a | ∃ s t : MatchedSet n m, a ∈ noEdges s t}
    else
      {a | ∃ (s t : MatchedSet n m) (π : Equiv.Perm (Fin m)),
        subtable (enum s) (π.toEmbedding.trans (enum t)) a ∈ badTable τ m p}
  have hsub : profileAndMask ⁻¹' badMarket ρ n p ≤ᵐ[tableLaw n p] {a | ∃ m, a ∈ E m} := by
    filter_upwards [ae_table_injective n p] with a ha
    intro haz
    obtain ⟨M, hM, hbad⟩ := haz
    obtain ⟨hmn, s, t, π, he⟩ := enumerate_matching M
    let m : Fin (n + 1) := ⟨M.pairs.card, by omega⟩
    refine ⟨m, ?_⟩
    by_cases hm : δ * n ≤ ((n - (m : ℕ) : ℕ) : ℝ)
    · rw [show E m = _ from if_pos hm]
      exact ⟨s, t, stable_noEdges hM s t π he⟩
    · rw [show E m = _ from if_neg hm]
      have hsize := (lt_of_not_ge hm).le
      have hmR : (0 : ℝ) < (m : ℕ) := by
        rw [Nat.cast_sub hmn] at hsize
        nlinarith [mul_le_mul_of_nonneg_right hδ1 hnR.le]
      have hmass := matched_rank_data ha hM (enum s) (π.toEmbedding.trans (enum t)) he
      refine ⟨s, t, π, ⟨⟨hmass.1, ?_⟩, hmass.2.1⟩⟩
      change τ < _
      apply lt_of_not_ge
      intro hp'
      rw [← hmass.2.2.1, ← hmass.2.2.2] at hp'
      have hs : τ + 3 * δ ≤ ρ := by dsimp [τ]; linarith
      exact (not_lt_of_ge (scale_rank_product (by exact_mod_cast hmR) hmn hp0 hτ.le
        hsize hs hp')) hbad
  rw [marketLaw_eq_pullback]
  refine (measure_mono_ae hsub).trans ?_
  have hE (m : Fin (n+1)) :
      tableLaw n p (E m) ≤ ENNReal.ofReal
        (C * ((n : ℝ) + 1)^2 * Real.exp (-η / 4 * n) + Real.exp (-(n : ℝ))) := by
    have hmn : (m : ℕ) ≤ n := by omega
    let k := n - (m : ℕ)
    have hchoose : n.choose (m : ℕ) = n.choose k := (Nat.choose_symm hmn).symm
    by_cases hm : δ * n ≤ (k : ℝ)
    · rw [show E m = _ from if_pos hm]
      have hmass : tableLaw n p {a | ∃ s t : MatchedSet n m, a ∈ noEdges s t} ≤
          (n.choose (m : ℕ) : ℝ≥0∞)^2 *
            ENNReal.ofReal (Real.exp (-(p : ℝ) * (k : ℝ)^2)) := by
        have h := measure_exists_le (tableLaw n p)
          (fun q : MatchedSet n m × MatchedSet n m ↦ noEdges q.1 q.2)
          _ (fun q ↦ noEdges_mass p q.1 q.2)
        simpa [Fintype.card_prod, card_matchedSet, pow_two, Prod.exists] using h
      refine hmass.trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hchoose' : (n.choose (m : ℕ) : ℝ) ≤ Real.exp n := by
        have hh : (n.choose (m : ℕ) : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast Nat.choose_le_two_pow n m
        rw [show Real.exp (n : ℝ) = Real.exp 1 ^ n by rw [← Real.exp_nat_mul, mul_one]]
        exact hh.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
      have hlogp : (9 / 4 : ℝ) * (Real.log n)^2 ≤ (p : ℝ) * n :=
        ((div_lt_iff₀ hnR).mp hp).le
      have hδlog : 2 ≤ δ * Real.log (n : ℝ) := by
        have := (div_le_iff₀ hδ).mp hnδ
        linarith only [this, mul_comm δ (Real.log n)]
      have hpkn : 3 * (n : ℝ) ≤ (p : ℝ) * (k : ℝ)^2 := by
        have h1 : (δ * n)^2 ≤ (k : ℝ)^2 := pow_le_pow_left₀ (by positivity) hm 2
        have h2 := mul_le_mul_of_nonneg_left h1 hp0.le
        have h3 := mul_le_mul_of_nonneg_left hlogp (show 0 ≤ δ^2 * (n : ℝ) by positivity)
        have h4 : 4 ≤ (δ * Real.log (n : ℝ))^2 := by
          calc
            (4 : ℝ) = 2^2 := by norm_num
            _ ≤ _ := pow_le_pow_left₀ (by norm_num) hδlog 2
        have h5 := mul_le_mul_of_nonneg_right h4 hnR.le
        nlinarith only [h2, h3, h5, hnR]
      calc
        _ ≤ Real.exp (n : ℝ)^2 * Real.exp (-(p : ℝ) * (k : ℝ)^2) := by gcongr
        _ ≤ Real.exp (-(n : ℝ)) := by
          rw [pow_two, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · rw [show E m = _ from if_neg hm]
      have hsize := (lt_of_not_ge hm).le
      have hmR : (n : ℝ) / 2 ≤ (m : ℕ) := by
        have hkR : (k : ℝ) = (n : ℝ) - (m : ℕ) := Nat.cast_sub hmn
        nlinarith [mul_le_mul_of_nonneg_right hδ1 hnR.le]
      have hm0 : 0 < (m : ℕ) := by exact_mod_cast (show (0 : ℝ) < (m : ℕ) by linarith)
      have hperm (s t : MatchedSet n m) (π : Equiv.Perm (Fin m)) :
          tableLaw n p (subtable (enum s) (π.toEmbedding.trans (enum t)) ⁻¹' badTable τ m p) =
            tableLaw m p (badTable τ m p) :=
        (subtable_mp p _ _).measure_preimage (measurableSet_badTable τ m p).nullMeasurableSet
      have hsum : tableLaw n p {a | ∃ (s t : MatchedSet n m) (π : Equiv.Perm (Fin m)),
          subtable (enum s) (π.toEmbedding.trans (enum t)) a ∈ badTable τ m p} ≤
          (n.choose (m : ℕ) : ℝ≥0∞)^2 * ENNReal.ofReal
            (C * (((m : ℕ) : ℝ) + 1)^2 * Real.exp (-η * (m : ℕ))) := by
        have h := measure_exists_le (tableLaw n p) (fun q : MatchedSet n m × MatchedSet n m ↦
          {a | ∃ π : Equiv.Perm (Fin m),
            subtable (enum q.1) (π.toEmbedding.trans (enum q.2)) a ∈ badTable τ m p})
          (ENNReal.ofReal (C * (((m : ℕ) : ℝ) + 1)^2 * Real.exp (-η * (m : ℕ))))
          (fun q ↦ (measure_exists_le (tableLaw n p)
            (fun π : Equiv.Perm (Fin m) ↦
              subtable (enum q.1) (π.toEmbedding.trans (enum q.2)) ⁻¹' badTable τ m p)
            _ (fun π ↦ (hperm q.1 q.2 π).le)).trans (by
              rw [Fintype.card_perm, Fintype.card_fin]
              exact hb m hm0 p hp0))
        simpa [Fintype.card_prod, card_matchedSet, pow_two, Prod.exists] using h
      refine hsum.trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hchoose' : (n.choose (m : ℕ) : ℝ) ≤ Real.exp (η / 8 * n) := by
        rw [hchoose]
        refine (choose_small (Nat.sub_le _ _) hu).trans (Real.exp_le_exp.mpr ?_)
        have h1 := mul_le_mul_of_nonneg_right huη hnR.le
        have h2 := mul_le_mul_of_nonneg_left hsize hv.le
        have h3 := mul_le_mul_of_nonneg_right hδv hnR.le
        change u * (n : ℝ) + v * (k : ℝ) ≤ _
        nlinarith only [h1, h2, h3]
      have hmnR : ((m : ℕ) : ℝ) ≤ n := by exact_mod_cast hmn
      calc
        _ ≤ Real.exp (η / 8 * n)^2 *
            (C * ((n : ℝ) + 1)^2 * Real.exp (-η * ((n : ℝ) / 2))) := by
          have hexp := Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left hmR (neg_nonpos.mpr hη.le))
          have hpoly : (((m : ℕ) : ℝ) + 1)^2 ≤ ((n : ℝ) + 1)^2 :=
            pow_le_pow_left₀ (by positivity) (add_le_add_left hmnR 1) 2
          have hterm := mul_le_mul (mul_le_mul_of_nonneg_left hpoly hC.le) hexp
            (Real.exp_nonneg _) (by positivity)
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) hchoose' _) hterm
            (by positivity) (by positivity)
        _ = C * ((n : ℝ) + 1)^2 * Real.exp (-η / 4 * n) := by
          rw [pow_two]
          calc
            _ = C * ((n : ℝ) + 1)^2 *
                (Real.exp (η / 8 * n) * Real.exp (η / 8 * n) *
                  Real.exp (-η * ((n : ℝ) / 2))) := by ring
            _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
  refine (measure_exists_le _ E _ hE).trans ?_
  rw [Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  push_cast
  exact le_rfl

private theorem polynomial_exp_limit {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)^k * Real.exp (-c * n)) atTop (𝓝 0) := by
  have htop : Tendsto (fun n : ℕ ↦ c * ((n : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by linarith) (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp htop
  have h' := h.const_mul (Real.exp c / c^k)
  convert h' using 1
  · funext n
    simp only [Function.comp_apply]
    rw [mul_pow, show -(c * ((n : ℝ) + 1)) = -c * n - c by ring, Real.exp_sub]
    field_simp
  · simp

theorem solution : OMA.R_Arxiv_2406_10319_pittel_hyperbola_threshold_R2.H1 := by
  intro ρ hρ
  obtain ⟨C, η, hC, hη, hf⟩ := stable_market_bound hρ
  have h₁ := (polynomial_exp_limit (by linarith : 0 < η / 4) 3).const_mul C
  have h₂ : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
    simpa using polynomial_exp_limit (show (0 : ℝ) < 1 by norm_num) 1
  have hh : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((n + 1) * (C * ((n : ℝ) + 1)^2 * Real.exp (-η / 4 * n) +
        Real.exp (-(n : ℝ))))) atTop (𝓝 0) := by
    have h' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h₁.add h₂)
    simpa only [zero_add, mul_zero, ENNReal.ofReal_zero, Function.comp_def,
      show ∀ n : ℕ, (n + 1 : ℝ) * (C * ((n : ℝ) + 1)^2 * Real.exp (-η / 4 * n) +
        Real.exp (-(n : ℝ))) =
          C * (((n : ℝ) + 1)^3 * Real.exp (-(η / 4) * n)) +
            ((n : ℝ) + 1) * Real.exp (-(n : ℝ)) from fun n ↦ by ring_nf] using h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hf] with n hn
  refine iSup_le fun p ↦ ?_
  refine le_trans (measure_mono (fun ω hω ↦ ?_)) (hn p.1 p.2)
  obtain ⟨M, hM, h⟩ := hω
  refine ⟨M, hM, ?_⟩
  change ρ < |(_ / Real.sqrt ((p.1 : ℝ) * (n : ℝ)^3)) *
    (_ / Real.sqrt ((p.1 : ℝ) * (n : ℝ)^3)) - 1| at h
  rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt (mul_nonneg p.1.2.1 (by positivity))] at h
  exact h

end OMA.PittelProduct

theorem OMA.solution : OMA.R_Arxiv_2406_10319_pittel_hyperbola_threshold_R2.H1 :=
  OMA.PittelProduct.solution
