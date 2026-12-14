-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_35695
import Mathlib

open OMA.S_mo_35695
open MeasureTheory Filter Topology Set

namespace Mo35695Proof

/-! ### Section 1: Basic properties of `lam` and `kyFan` -/

private lemma lam_univ : lam Set.univ = 1 := by
  simp [lam, Real.volume_Ioo]

private instance lam_isProbabilityMeasure : IsProbabilityMeasure lam :=
  ⟨lam_univ⟩

private lemma lam_le_one (s : Set ℝ) : lam s ≤ 1 := by
  calc lam s ≤ lam Set.univ := measure_mono (Set.subset_univ s)
    _ = 1 := lam_univ

private lemma lam_ne_top (s : Set ℝ) : lam s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (lam_le_one s)

private lemma lam_eq_volume_of_subset {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Set.Ioo (0 : ℝ) 1) : lam s = volume s := by
  rw [lam, Measure.restrict_apply hs, Set.inter_eq_left.mpr hsub]

private lemma kyFan_set_nonempty (W Z : ℝ → ℝ) :
    {ε : ℝ | 0 < ε ∧ lam {ω | ε ≤ |W ω - Z ω|} ≤ ENNReal.ofReal ε}.Nonempty := by
  refine ⟨1, zero_lt_one, ?_⟩
  rw [ENNReal.ofReal_one]
  exact lam_le_one _

private lemma kyFan_set_bddBelow (W Z : ℝ → ℝ) :
    BddBelow {ε : ℝ | 0 < ε ∧ lam {ω | ε ≤ |W ω - Z ω|} ≤ ENNReal.ofReal ε} :=
  ⟨0, fun _ hε => le_of_lt hε.1⟩

private lemma kyFan_nonneg (W Z : ℝ → ℝ) : 0 ≤ kyFan W Z :=
  Real.sInf_nonneg fun _ hε => le_of_lt hε.1

private lemma kyFan_le_one (W Z : ℝ → ℝ) : kyFan W Z ≤ 1 := by
  refine csInf_le (kyFan_set_bddBelow W Z) ⟨zero_lt_one, ?_⟩
  rw [ENNReal.ofReal_one]
  exact lam_le_one _

private lemma kyFan_le_iff {W Z : ℝ → ℝ} {α : ℝ} (hα : 0 ≤ α) :
    kyFan W Z ≤ α ↔ lam {ω | α < |W ω - Z ω|} ≤ ENNReal.ofReal α := by
  constructor
  · intro hle
    have hstep : ∀ n : ℕ, lam {ω | α + 1 / ((n : ℝ) + 1) ≤ |W ω - Z ω|} ≤
        ENNReal.ofReal (α + 1 / ((n : ℝ) + 1)) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hlt : kyFan W Z < α + 1 / ((n : ℝ) + 1) := by linarith
      obtain ⟨ε, ⟨_, hε_le⟩, hε_lt⟩ :=
        exists_lt_of_csInf_lt (kyFan_set_nonempty W Z) hlt
      calc lam {ω | α + 1 / ((n : ℝ) + 1) ≤ |W ω - Z ω|}
          ≤ lam {ω | ε ≤ |W ω - Z ω|} :=
            measure_mono fun ω hω => le_trans (le_of_lt hε_lt) (Set.mem_ofPred_eq.mp hω)
        _ ≤ ENNReal.ofReal ε := hε_le
        _ ≤ ENNReal.ofReal (α + 1 / ((n : ℝ) + 1)) :=
            ENNReal.ofReal_le_ofReal (le_of_lt hε_lt)
    have hfixed : ∀ m : ℕ, lam {ω | α + 1 / ((m : ℝ) + 1) ≤ |W ω - Z ω|} ≤
        ENNReal.ofReal α := by
      intro m
      have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (α + 1 / ((n : ℝ) + 1)))
          atTop (𝓝 (ENNReal.ofReal α)) := by
        have h1 : Tendsto (fun n : ℕ => α + 1 / ((n : ℝ) + 1)) atTop (𝓝 (α + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h1
        exact ENNReal.tendsto_ofReal h1
      refine ge_of_tendsto hlim ?_
      filter_upwards [Filter.eventually_ge_atTop m] with n hmn
      have hle_inv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
      calc lam {ω | α + 1 / ((m : ℝ) + 1) ≤ |W ω - Z ω|}
          ≤ lam {ω | α + 1 / ((n : ℝ) + 1) ≤ |W ω - Z ω|} :=
            measure_mono fun ω hω => by
              have hω' := Set.mem_ofPred_eq.mp hω
              exact Set.mem_ofPred_eq.mpr (by linarith)
        _ ≤ ENNReal.ofReal (α + 1 / ((n : ℝ) + 1)) := hstep n
    have hunion : {ω | α < |W ω - Z ω|} =
        ⋃ m : ℕ, {ω | α + 1 / ((m : ℝ) + 1) ≤ |W ω - Z ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hlt
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        exact ⟨m, by linarith⟩
      · rintro ⟨m, hm⟩
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith
    have hmono : Monotone (fun m : ℕ => {ω | α + 1 / ((m : ℝ) + 1) ≤ |W ω - Z ω|}) := by
      intro m n hmn ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hle_inv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
      linarith
    rw [hunion, hmono.measure_iUnion]
    exact iSup_le hfixed
  · intro hmeas
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    refine csInf_le (kyFan_set_bddBelow W Z) ⟨by linarith, ?_⟩
    calc lam {ω | α + δ ≤ |W ω - Z ω|}
        ≤ lam {ω | α < |W ω - Z ω|} :=
          measure_mono fun ω hω => by
            have hω' := Set.mem_ofPred_eq.mp hω
            exact Set.mem_ofPred_eq.mpr (by linarith)
      _ ≤ ENNReal.ofReal α := hmeas
      _ ≤ ENNReal.ofReal (α + δ) := ENNReal.ofReal_le_ofReal (by linarith)

private lemma kyFan_id_self : kyFan id id = 0 := by
  refine le_antisymm ?_ (kyFan_nonneg id id)
  rw [kyFan_le_iff le_rfl]
  simp

/-! ### Section 2: General quantile pushforward from any measurable `S ⊆ (0, 1)` -/

private noncomputable def setCDF (S : Set ℝ) (x : ℝ) : ℝ :=
  (lam (S ∩ Set.Iic x)).toReal

private lemma setCDF_nonneg (S : Set ℝ) (x : ℝ) : 0 ≤ setCDF S x :=
  ENNReal.toReal_nonneg

private lemma setCDF_ofReal (S : Set ℝ) (x : ℝ) :
    ENNReal.ofReal (setCDF S x) = lam (S ∩ Set.Iic x) :=
  ENNReal.ofReal_toReal (lam_ne_top _)

private lemma setCDF_sub_eq {S : Set ℝ} (hSm : MeasurableSet S) {x y : ℝ} (hxy : x ≤ y) :
    setCDF S y - setCDF S x = (lam (S ∩ Set.Ioc x y)).toReal := by
  have hsplit : S ∩ Set.Iic y = (S ∩ Set.Iic x) ∪ (S ∩ Set.Ioc x y) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    constructor
    · rintro ⟨htS, hty⟩
      by_cases htx : t ≤ x
      · exact Or.inl ⟨htS, htx⟩
      · exact Or.inr ⟨htS, lt_of_not_ge htx, hty⟩
    · rintro (⟨htS, htx⟩ | ⟨htS, _, hty⟩)
      · exact ⟨htS, le_trans htx hxy⟩
      · exact ⟨htS, hty⟩
  have hdisj : Disjoint (S ∩ Set.Iic x) (S ∩ Set.Ioc x y) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact not_lt_of_ge (Set.mem_Iic.mp ht1.2) (Set.mem_Ioc.mp ht2.2).1
  have hadd : lam (S ∩ Set.Iic y) = lam (S ∩ Set.Iic x) + lam (S ∩ Set.Ioc x y) := by
    rw [hsplit, measure_union hdisj (hSm.inter measurableSet_Ioc)]
  have hreal : setCDF S y = setCDF S x + (lam (S ∩ Set.Ioc x y)).toReal := by
    unfold setCDF
    rw [hadd, ENNReal.toReal_add (lam_ne_top _) (lam_ne_top _)]
  linarith

private lemma setCDF_mono {S : Set ℝ} (hSm : MeasurableSet S) : Monotone (setCDF S) := by
  intro x y hxy
  have h := setCDF_sub_eq hSm hxy
  have hnn : 0 ≤ (lam (S ∩ Set.Ioc x y)).toReal := ENNReal.toReal_nonneg
  linarith

private lemma setCDF_lip {S : Set ℝ} (hSm : MeasurableSet S) {x y : ℝ} (hxy : x ≤ y) :
    setCDF S y - setCDF S x ≤ y - x := by
  rw [setCDF_sub_eq hSm hxy]
  have hle : lam (S ∩ Set.Ioc x y) ≤ volume (Set.Ioc x y) := by
    calc lam (S ∩ Set.Ioc x y) ≤ lam (Set.Ioc x y) := measure_mono Set.inter_subset_right
      _ ≤ volume (Set.Ioc x y) := Measure.restrict_apply_le _ _
  have hfin : volume (Set.Ioc x y) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  calc (lam (S ∩ Set.Ioc x y)).toReal ≤ (volume (Set.Ioc x y)).toReal :=
        ENNReal.toReal_mono hfin hle
    _ = y - x := by
        rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)]

private lemma setCDF_continuous {S : Set ℝ} (hSm : MeasurableSet S) : Continuous (setCDF S) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  rcases le_total x y with hxy | hyx
  · have h1 := setCDF_mono hSm hxy
    have h2 := setCDF_lip hSm hxy
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hy
    linarith
  · have h1 := setCDF_mono hSm hyx
    have h2 := setCDF_lip hSm hyx
    rw [abs_of_nonpos (sub_nonpos.mpr h1)]
    rw [abs_of_nonpos (sub_nonpos.mpr hyx)] at hy
    linarith

private lemma setCDF_eq_zero_of_le_zero {S : Set ℝ} (hSsub : S ⊆ Set.Ioo (0 : ℝ) 1)
    {x : ℝ} (hx : x ≤ 0) : setCDF S x = 0 := by
  have hempty : S ∩ Set.Iic x = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_and]
    intro htS htx
    have ht0 : 0 < t := (hSsub htS).1
    linarith
  simp [setCDF, hempty]

private lemma setCDF_eq_total_of_one_le {S : Set ℝ} (hSsub : S ⊆ Set.Ioo (0 : ℝ) 1)
    {x : ℝ} (hx : 1 ≤ x) : setCDF S x = (lam S).toReal := by
  have heq : S ∩ Set.Iic x = S := Set.inter_eq_left.mpr fun t ht =>
    le_trans (le_of_lt (hSsub ht).2) hx
  simp [setCDF, heq]

private lemma setCDF_le_total (S : Set ℝ) (x : ℝ) : setCDF S x ≤ (lam S).toReal :=
  ENNReal.toReal_mono (lam_ne_top S) (measure_mono Set.inter_subset_left)

private lemma lam_inter_setCDF_le {S : Set ℝ} (hSm : MeasurableSet S)
    (hSsub : S ⊆ Set.Ioo (0 : ℝ) 1) {u : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ (lam S).toReal) :
    lam (S ∩ {ω | setCDF S ω ≤ u}) = ENNReal.ofReal u := by
  let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | setCDF S t ≤ u}
  have hTne : T.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by
    rw [setCDF_eq_zero_of_le_zero hSsub le_rfl]; exact hu0⟩
  have hTbdd : BddAbove T := ⟨1, fun t ht => ht.1.2⟩
  let x : ℝ := sSup T
  have hx0 : 0 ≤ x := le_csSup hTbdd ⟨⟨le_rfl, zero_le_one⟩, by
    rw [setCDF_eq_zero_of_le_zero hSsub le_rfl]; exact hu0⟩
  have hx1 : x ≤ 1 := csSup_le hTne fun t ht => ht.1.2
  have hTclosed : IsClosed T :=
    isClosed_Icc.inter (isClosed_le (setCDF_continuous hSm) continuous_const)
  have hxT : x ∈ T := hTclosed.csSup_mem hTne hTbdd
  have hGx : setCDF S x = u := by
    refine le_antisymm hxT.2 ?_
    by_contra hlt
    push Not at hlt
    by_cases hx_eq : x = 1
    · rw [hx_eq, setCDF_eq_total_of_one_le hSsub le_rfl] at hlt
      linarith
    · have hx_lt : x < 1 := lt_of_le_of_ne hx1 hx_eq
      have hcont := (setCDF_continuous hSm).continuousAt (x := x)
      rw [Metric.continuousAt_iff] at hcont
      obtain ⟨δ, hδ, hδ_prop⟩ := hcont (u - setCDF S x) (sub_pos.mpr hlt)
      let y := min 1 (x + δ / 2)
      have hxy : x < y := lt_min hx_lt (by linarith)
      have hy1 : y ≤ 1 := min_le_left _ _
      have hy0 : 0 ≤ y := le_trans hx0 (le_of_lt hxy)
      have hdist : dist y x < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]
        have : y ≤ x + δ / 2 := min_le_right _ _
        linarith
      have hGy_dist := hδ_prop hdist
      rw [Real.dist_eq] at hGy_dist
      have hGy : setCDF S y ≤ u := by
        have := (abs_lt.mp hGy_dist).2
        linarith
      have hyT : y ∈ T := ⟨⟨hy0, hy1⟩, hGy⟩
      exact not_lt_of_ge (le_csSup hTbdd hyT) hxy
  have hset : S ∩ {ω | setCDF S ω ≤ u} = S ∩ Set.Iic x := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iic]
    constructor
    · rintro ⟨hωS, hωu⟩
      refine ⟨hωS, le_csSup hTbdd ⟨⟨le_of_lt (hSsub hωS).1, le_of_lt (hSsub hωS).2⟩, hωu⟩⟩
    · rintro ⟨hωS, hωx⟩
      exact ⟨hωS, le_trans (setCDF_mono hSm hωx) (le_of_eq hGx)⟩
  rw [hset, ← setCDF_ofReal, hGx]

private lemma lam_inter_setCDF_eq_zero {S : Set ℝ} (hSm : MeasurableSet S)
    (hSsub : S ⊆ Set.Ioo (0 : ℝ) 1) : lam (S ∩ {ω | setCDF S ω = 0}) = 0 := by
  have hsub : S ∩ {ω | setCDF S ω = 0} ⊆ S ∩ {ω | setCDF S ω ≤ 0} :=
    fun _ h => ⟨h.1, le_of_eq (Set.mem_ofPred_eq.mp h.2)⟩
  refine le_antisymm ?_ zero_le
  calc lam (S ∩ {ω | setCDF S ω = 0})
      ≤ lam (S ∩ {ω | setCDF S ω ≤ 0}) := measure_mono hsub
    _ = ENNReal.ofReal 0 := lam_inter_setCDF_le hSm hSsub le_rfl ENNReal.toReal_nonneg
    _ = 0 := ENNReal.ofReal_zero

private lemma lam_inter_setCDF_eq_total {S : Set ℝ} (hSm : MeasurableSet S)
    (hSsub : S ⊆ Set.Ioo (0 : ℝ) 1) : lam (S ∩ {ω | setCDF S ω = (lam S).toReal}) = 0 := by
  set SM := S ∩ {ω | setCDF S ω = (lam S).toReal}
  by_cases hne : SM.Nonempty
  · have hbdd : BddBelow SM := ⟨0, fun ω hω => le_of_lt (hSsub hω.1).1⟩
    let b := sInf SM
    have hGb : setCDF S b = (lam S).toReal := by
      have hcl : b ∈ closure SM := csInf_mem_closure hne hbdd
      have hclosed : IsClosed {ω : ℝ | setCDF S ω = (lam S).toReal} :=
        isClosed_eq (setCDF_continuous hSm) continuous_const
      exact Set.mem_ofPred_eq.mp (hclosed.closure_subset_iff.mpr (fun _ h => h.2) hcl)
    have hsub : SM ⊆ {b} ∪ (S ∩ Set.Ioi b) := by
      intro ω hω
      have hle : b ≤ ω := csInf_le hbdd hω
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hω.1, hlt⟩
    have hsplit : S = (S ∩ Set.Iic b) ∪ (S ∩ Set.Ioi b) := by
      ext ω
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
      exact ⟨fun h => (le_or_gt ω b).imp (And.intro h) (And.intro h),
        fun h => h.elim And.left And.left⟩
    have hdisj : Disjoint (S ∩ Set.Iic b) (S ∩ Set.Ioi b) := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact not_lt_of_ge (Set.mem_Iic.mp h1.2) (Set.mem_Ioi.mp h2.2)
    have hadd : lam S = lam (S ∩ Set.Iic b) + lam (S ∩ Set.Ioi b) := by
      conv_lhs => rw [hsplit]
      exact measure_union hdisj (hSm.inter measurableSet_Ioi)
    have hIic : lam (S ∩ Set.Iic b) = lam S := by
      rw [← setCDF_ofReal, hGb, ENNReal.ofReal_toReal (lam_ne_top S)]
    have hIoi : lam (S ∩ Set.Ioi b) = 0 := by
      rw [hIic] at hadd
      have h0 : lam S + 0 = lam S + lam (S ∩ Set.Ioi b) := by
        rw [add_zero]
        exact hadd
      exact (ENNReal.add_right_inj (lam_ne_top S)).mp h0.symm
    have hsing : lam {b} = 0 := by
      refine le_antisymm ?_ zero_le
      calc lam {b} ≤ volume {b} := Measure.restrict_apply_le _ _
        _ = 0 := Real.volume_singleton
    refine le_antisymm ?_ zero_le
    calc lam SM ≤ lam ({b} ∪ (S ∩ Set.Ioi b)) := measure_mono hsub
      _ ≤ lam {b} + lam (S ∩ Set.Ioi b) := measure_union_le _ _
      _ = 0 := by rw [hsing, hIoi, add_zero]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

private noncomputable def quantileOf (f : StieltjesFunction ℝ) (M : ℝ) (u : ℝ) : ℝ :=
  if u ∈ Set.Ioo (0 : ℝ) M then sInf {y : ℝ | u ≤ f y} else 0

private lemma quantileOf_le_iff {f : StieltjesFunction ℝ} {M : ℝ}
    (hf0 : Tendsto f atBot (𝓝 0)) (hfM : Tendsto f atTop (𝓝 M))
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) M) (y : ℝ) :
    quantileOf f M u ≤ y ↔ u ≤ f y := by
  simp only [quantileOf, if_pos hu]
  have hne : {z : ℝ | u ≤ f z}.Nonempty := by
    have hev : ∀ᶠ z in atTop, u < f z := hfM.eventually (Ioi_mem_nhds hu.2)
    obtain ⟨z, hz⟩ := hev.exists
    exact ⟨z, le_of_lt hz⟩
  have hbdd : BddBelow {z : ℝ | u ≤ f z} := by
    have hev : ∀ᶠ z in atBot, f z < u := hf0.eventually (Iio_mem_nhds hu.1)
    obtain ⟨z0, hz0⟩ := eventually_atBot.mp hev
    exact ⟨z0, fun z hz => le_of_not_ge fun hle => not_lt_of_ge (Set.mem_ofPred_eq.mp hz) (hz0 z hle)⟩
  constructor
  · intro hle
    have hstep : ∀ n : ℕ, u ≤ f (y + 1 / ((n : ℝ) + 1)) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨z, hz, hz_lt⟩ :=
        exists_lt_of_csInf_lt hne (by linarith : sInf {z | u ≤ f z} < y + 1 / ((n : ℝ) + 1))
      exact le_trans (Set.mem_ofPred_eq.mp hz) (f.mono (le_of_lt hz_lt))
    have htend : Tendsto (fun n : ℕ => y + 1 / ((n : ℝ) + 1)) atTop (𝓝[≥] y) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => by
        simp only [Set.mem_Ici]
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith⟩
      have h1 : Tendsto (fun n : ℕ => y + 1 / ((n : ℝ) + 1)) atTop (𝓝 (y + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h1
    exact ge_of_tendsto ((f.right_continuous y).tendsto.comp htend) (Eventually.of_forall hstep)
  · intro hy
    exact csInf_le hbdd hy

private lemma measurable_quantileOf {f : StieltjesFunction ℝ} {M : ℝ}
    (hf0 : Tendsto f atBot (𝓝 0)) (hfM : Tendsto f atTop (𝓝 M)) :
    Measurable (quantileOf f M) := by
  refine measurable_of_Iic fun y => ?_
  have hpre : quantileOf f M ⁻¹' Set.Iic y =
      (Set.Ioo (0 : ℝ) M ∩ Set.Iic (f y)) ∪ ((Set.Ioo (0 : ℝ) M)ᶜ ∩ {u : ℝ | (0 : ℝ) ≤ y}) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_ofPred_eq]
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) M
    · simp only [hu, true_and, not_true_eq_false, false_and, or_false]
      exact quantileOf_le_iff hf0 hfM hu y
    · simp only [hu, false_and, not_false_eq_true, true_and, false_or, quantileOf, ↓reduceIte]
  rw [hpre]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    (measurableSet_Ioo.compl.inter (MeasurableSet.const _))

private lemma measure_eq_of_diff_null {μ : Measure ℝ} {U V E : Set ℝ}
    (hE : μ E = 0) (hdiff : U \ E = V \ E) : μ U = μ V := by
  have hle : ∀ {A B : Set ℝ}, A \ E = B \ E → μ A ≤ μ B := by
    intro A B h
    calc μ A ≤ μ ((A \ E) ∪ E) := measure_mono fun x hx =>
          by by_cases hxE : x ∈ E; exact Or.inr hxE; exact Or.inl ⟨hx, hxE⟩
      _ ≤ μ (A \ E) + μ E := measure_union_le _ _
      _ = μ (B \ E) := by rw [h, hE, add_zero]
      _ ≤ μ B := measure_mono Set.sdiff_subset
  exact le_antisymm (hle hdiff) (hle hdiff.symm)

private lemma quantile_pushforward {S : Set ℝ} (hSm : MeasurableSet S)
    (hSsub : S ⊆ Set.Ioo (0 : ℝ) 1) {f : StieltjesFunction ℝ}
    (hf0 : Tendsto f atBot (𝓝 0)) (hfM : Tendsto f atTop (𝓝 (lam S).toReal)) :
    let Y := fun ω => quantileOf f (lam S).toReal (setCDF S ω)
    Measurable Y ∧ (lam.restrict S).map Y = f.measure := by
  intro Y
  set M := (lam S).toReal
  have hYmeas : Measurable Y :=
    (measurable_quantileOf hf0 hfM).comp (setCDF_continuous hSm).measurable
  refine ⟨hYmeas, ?_⟩
  have hfin : IsFiniteMeasure ((lam.restrict S).map Y) := by
    constructor
    rw [Measure.map_apply hYmeas MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact lt_of_le_of_lt (lam_le_one S) ENNReal.one_lt_top
  refine Measure.ext_of_Iic _ _ fun y => ?_
  rw [Measure.map_apply hYmeas measurableSet_Iic, Measure.restrict_apply (hYmeas measurableSet_Iic),
    f.measure_Iic hf0, sub_zero]
  have hfy0 : 0 ≤ f y := f.mono.le_of_tendsto hf0 y
  have hfyM : f y ≤ M := f.mono.ge_of_tendsto hfM y
  set E := (S ∩ {ω | setCDF S ω = 0}) ∪ (S ∩ {ω | setCDF S ω = M})
  have hE0 : lam E = 0 := by
    refine le_antisymm ?_ zero_le
    calc lam E ≤ lam (S ∩ {ω | setCDF S ω = 0}) + lam (S ∩ {ω | setCDF S ω = M}) :=
          measure_union_le _ _
      _ = 0 := by rw [lam_inter_setCDF_eq_zero hSm hSsub, lam_inter_setCDF_eq_total hSm hSsub,
          add_zero]
  have hdiff : (Y ⁻¹' Set.Iic y ∩ S) \ E = (S ∩ {ω | setCDF S ω ≤ f y}) \ E := by
    ext ω
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq,
      E, Set.mem_union, not_or, not_and]
    constructor
    · rintro ⟨⟨hY, hωS⟩, hne0, hneM⟩
      have hpos : 0 < setCDF S ω := lt_of_le_of_ne (setCDF_nonneg S ω) (Ne.symm (hne0 hωS))
      have hlt : setCDF S ω < M := lt_of_le_of_ne (setCDF_le_total S ω) (hneM hωS)
      exact ⟨⟨hωS, (quantileOf_le_iff hf0 hfM ⟨hpos, hlt⟩ y).mp hY⟩, hne0, hneM⟩
    · rintro ⟨⟨hωS, hG⟩, hne0, hneM⟩
      have hpos : 0 < setCDF S ω := lt_of_le_of_ne (setCDF_nonneg S ω) (Ne.symm (hne0 hωS))
      have hlt : setCDF S ω < M := lt_of_le_of_ne (setCDF_le_total S ω) (hneM hωS)
      exact ⟨⟨(quantileOf_le_iff hf0 hfM ⟨hpos, hlt⟩ y).mpr hG, hωS⟩, hne0, hneM⟩
  rw [measure_eq_of_diff_null hE0 hdiff, lam_inter_setCDF_le hSm hSsub hfy0 hfyM]

private lemma quantile_dist_ae {S : Set ℝ} (hSm : MeasurableSet S)
    (hSsub : S ⊆ Set.Ioo (0 : ℝ) 1) {f : StieltjesFunction ℝ} {α : ℝ}
    (hf0 : Tendsto f atBot (𝓝 0)) (hfM : Tendsto f atTop (𝓝 (lam S).toReal))
    (hlow : ∀ t : ℝ, f (t - α) ≤ setCDF S t)
    (hhigh : ∀ t : ℝ, setCDF S t ≤ f (t + α)) :
    lam (S ∩ {ω | α < |ω - quantileOf f (lam S).toReal (setCDF S ω)|}) = 0 := by
  set M := (lam S).toReal
  set Y := fun ω => quantileOf f M (setCDF S ω)
  set E0 := (S ∩ {ω | setCDF S ω = 0}) ∪ (S ∩ {ω | setCDF S ω = M})
  have hE0 : lam E0 = 0 := by
    refine le_antisymm ?_ zero_le
    calc lam E0 ≤ lam (S ∩ {ω | setCDF S ω = 0}) + lam (S ∩ {ω | setCDF S ω = M}) :=
          measure_union_le _ _
      _ = 0 := by rw [lam_inter_setCDF_eq_zero hSm hSsub, lam_inter_setCDF_eq_total hSm hSsub,
          add_zero]
  let B : ℚ → Set ℝ := fun q => S ∩ {ω | (q : ℝ) + α < ω ∧ setCDF S ω = setCDF S ((q : ℝ) + α)}
  have hBq_zero : ∀ q : ℚ, lam (B q) = 0 := by
    intro q
    by_cases hne : (B q).Nonempty
    · have hbdd : BddAbove (B q) := ⟨1, fun ω hω => le_of_lt (hSsub hω.1).2⟩
      let r := sSup (B q)
      have hGr : setCDF S r = setCDF S ((q : ℝ) + α) := by
        have hcl : r ∈ closure (B q) := csSup_mem_closure hne hbdd
        have hclosed : IsClosed {ω : ℝ | setCDF S ω = setCDF S ((q : ℝ) + α)} :=
          isClosed_eq (setCDF_continuous hSm) continuous_const
        exact Set.mem_ofPred_eq.mp
          (hclosed.closure_subset_iff.mpr (fun _ h => (Set.mem_ofPred_eq.mp h.2).2) hcl)
      have hqr : (q : ℝ) + α ≤ r := by
        obtain ⟨ω, hω⟩ := hne
        exact le_trans (le_of_lt (Set.mem_ofPred_eq.mp hω.2).1) (le_csSup hbdd hω)
      have hsub : B q ⊆ S ∩ Set.Ioc ((q : ℝ) + α) r :=
        fun ω hω => ⟨hω.1, (Set.mem_ofPred_eq.mp hω.2).1, le_csSup hbdd hω⟩
      have hIoc : lam (S ∩ Set.Ioc ((q : ℝ) + α) r) = 0 := by
        have hsub_eq := setCDF_sub_eq hSm hqr
        rw [hGr, sub_self] at hsub_eq
        rw [← ENNReal.ofReal_toReal (lam_ne_top _), ← hsub_eq, ENNReal.ofReal_zero]
      exact le_antisymm ((measure_mono hsub).trans_eq hIoc) zero_le
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
  have hsub : S ∩ {ω | α < |ω - Y ω|} ⊆ E0 ∪ ⋃ q : ℚ, B q := by
    intro ω ⟨hωS, hdist⟩
    have hdist' : α < |ω - Y ω| := Set.mem_ofPred_eq.mp hdist
    by_cases hωE : ω ∈ E0
    · exact Or.inl hωE
    · right
      have hne0 : setCDF S ω ≠ 0 := fun h => hωE (Or.inl ⟨hωS, Set.mem_ofPred_eq.mpr h⟩)
      have hneM : setCDF S ω ≠ M := fun h => hωE (Or.inr ⟨hωS, Set.mem_ofPred_eq.mpr h⟩)
      have hu : setCDF S ω ∈ Set.Ioo (0 : ℝ) M :=
        ⟨lt_of_le_of_ne (setCDF_nonneg S ω) (Ne.symm hne0),
         lt_of_le_of_ne (setCDF_le_total S ω) hneM⟩
      have hY_upper : Y ω ≤ ω + α :=
        (quantileOf_le_iff hf0 hfM hu (ω + α)).mpr (hhigh ω)
      have hY_lt : Y ω < ω - α := by
        rcases lt_abs.mp hdist' with h1 | h2
        · linarith
        · linarith
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hY_lt
      refine Set.mem_iUnion.mpr ⟨q, hωS, Set.mem_ofPred_eq.mpr ⟨by linarith, ?_⟩⟩
      have h1 : setCDF S ω ≤ f q :=
        (quantileOf_le_iff hf0 hfM hu q).mp (le_of_lt hq1)
      have h2 : f q ≤ setCDF S ((q : ℝ) + α) := by
        have := hlow ((q : ℝ) + α)
        simpa only [add_sub_cancel_right] using this
      have h3 : setCDF S ((q : ℝ) + α) ≤ setCDF S ω :=
        setCDF_mono hSm (by linarith)
      exact le_antisymm (le_trans h1 h2) h3
  refine le_antisymm ?_ zero_le
  calc lam (S ∩ {ω | α < |ω - Y ω|})
      ≤ lam (E0 ∪ ⋃ q : ℚ, B q) := measure_mono hsub
    _ ≤ lam E0 + lam (⋃ q : ℚ, B q) := measure_union_le _ _
    _ = 0 := by rw [hE0, measure_iUnion_null hBq_zero, add_zero]

/-! ### Section 3: Diagonal subsequence & Stieltjes decomposition -/

private lemma rat_sInf_bddBelow {r : ℚ → ℝ} (h0 : ∀ q, 0 ≤ r q) (t : ℝ) :
    BddBelow (r '' {q : ℚ | t < (q : ℝ)}) :=
  ⟨0, by rintro _ ⟨q, -, rfl⟩; exact h0 q⟩

private lemma rat_sInf_nonempty {r : ℚ → ℝ} (t : ℝ) :
    (r '' {q : ℚ | t < (q : ℝ)}).Nonempty := by
  obtain ⟨q, hq⟩ := exists_rat_gt t
  exact ⟨r q, q, Set.mem_ofPred_eq.mpr hq, rfl⟩

private lemma rat_ext_mono {r : ℚ → ℝ} (h0 : ∀ q, 0 ≤ r q) :
    Monotone (fun t : ℝ => sInf (r '' {q : ℚ | t < (q : ℝ)})) := by
  intro s t hst
  refine csInf_le_csInf (rat_sInf_bddBelow h0 s) (rat_sInf_nonempty t) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q, Set.mem_ofPred_eq.mpr (lt_of_le_of_lt hst (Set.mem_ofPred_eq.mp hq)), rfl⟩

private lemma rat_ext_right_continuous {r : ℚ → ℝ} (h0 : ∀ q, 0 ≤ r q)
    (t : ℝ) : ContinuousWithinAt (fun x : ℝ => sInf (r '' {q : ℚ | x < (q : ℝ)})) (Set.Ici t) t := by
  set F := fun x : ℝ => sInf (r '' {q : ℚ | x < (q : ℝ)})
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨y, ⟨q, hq, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (rat_sInf_nonempty (r := r) t) (by linarith : F t < F t + ε)
  have hq' : t < (q : ℝ) := Set.mem_ofPred_eq.mp hq
  refine ⟨(q : ℝ) - t, sub_pos.mpr hq', fun x hx hdist => ?_⟩
  have htx : t ≤ x := hx
  have hxq : x < (q : ℝ) := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htx)] at hdist
    linarith
  have hFx_le : F x ≤ r q := csInf_le (rat_sInf_bddBelow h0 x) ⟨q, Set.mem_ofPred_eq.mpr hxq, rfl⟩
  have hFt_le : F t ≤ F x := rat_ext_mono h0 htx
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hFt_le)]
  linarith

private lemma helly_limit {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hα0 : 0 < α)
    (Z : ℕ → ℝ → ℝ) (hZm : ∀ n, Measurable (Z n)) (hZlaw : ∀ n, lam.map (Z n) = μ)
    (ε : ℕ → ℝ) (hε_gt : ∀ n, α < ε n) (hε_le : ∀ n, ε n ≤ 2)
    (hε_tendsto : Tendsto ε atTop (𝓝 α))
    (hZ_kf : ∀ n, lam {ω | ε n < |ω - Z n ω|} ≤ ENNReal.ofReal (ε n)) :
    ∃ (M : ℝ) (F1 : ℝ → ℝ) (sf2 sf2' : StieltjesFunction ℝ),
      1 - α ≤ M ∧ M ≤ 1 ∧
      Monotone F1 ∧ (∀ s t, s ≤ t → F1 t - F1 s ≤ t - s) ∧ F1 0 = 0 ∧ F1 1 = M ∧
      (∀ x, 0 ≤ sf2 x) ∧ (∀ x, sf2 x ≤ M) ∧
      Tendsto sf2 atBot (𝓝 0) ∧ Tendsto sf2 atTop (𝓝 M) ∧
      Tendsto sf2' atBot (𝓝 0) ∧ Tendsto sf2' atTop (𝓝 (1 - M)) ∧
      sf2.measure + sf2'.measure = μ ∧
      (∀ t : ℝ, F1 t ≤ sf2 (t + α)) ∧
      (∀ t : ℝ, sf2 t ≤ F1 (t + α)) := by
  let B : ℕ → Set ℝ := fun n => Set.Ioo (0 : ℝ) 1 ∩ {ω | |ω - Z n ω| ≤ ε n}
  have hBm : ∀ n, MeasurableSet (B n) := fun n =>
    measurableSet_Ioo.inter (measurableSet_le ((measurable_id.sub (hZm n)).abs) measurable_const)
  have hBsub : ∀ n, B n ⊆ Set.Ioo (0 : ℝ) 1 := fun n => Set.inter_subset_left
  let Mseq : ℕ → ℝ := fun n => (lam (B n)).toReal
  let F1seq : ℕ → ℝ → ℝ := fun n t => setCDF (B n) t
  let F2seq : ℕ → ℝ → ℝ := fun n t => (lam (B n ∩ Z n ⁻¹' Set.Iic t)).toReal
  have hMseq_ge : ∀ n, 1 - ε n ≤ Mseq n := by
    intro n
    have hsplit : Set.Ioo (0 : ℝ) 1 = B n ∪ (Set.Ioo (0 : ℝ) 1 ∩ {ω | ε n < |ω - Z n ω|}) := by
      ext ω
      simp only [B, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => (le_or_gt |ω - Z n ω| (ε n)).imp (And.intro h) (And.intro h),
        fun h => h.elim And.left And.left⟩
    have h1 : lam (Set.Ioo (0 : ℝ) 1) = 1 := by
      rw [lam_eq_volume_of_subset measurableSet_Ioo Subset.rfl, Real.volume_Ioo]
      simp
    have hle : 1 ≤ lam (B n) + lam {ω | ε n < |ω - Z n ω|} := by
      calc (1 : ENNReal) = lam (Set.Ioo (0 : ℝ) 1) := h1.symm
        _ ≤ lam (B n) + lam (Set.Ioo (0 : ℝ) 1 ∩ {ω | ε n < |ω - Z n ω|}) := by
          conv_lhs => rw [hsplit]
          exact measure_union_le _ _
        _ ≤ lam (B n) + lam {ω | ε n < |ω - Z n ω|} := by
          gcongr
          exact Set.inter_subset_right
    have hle2 : (1 : ENNReal) ≤ lam (B n) + ENNReal.ofReal (ε n) := by
      calc (1 : ENNReal) ≤ lam (B n) + lam {ω | ε n < |ω - Z n ω|} := hle
        _ ≤ lam (B n) + ENNReal.ofReal (ε n) := by gcongr; exact hZ_kf n
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨lam_ne_top _, ENNReal.ofReal_ne_top⟩) hle2
    rw [ENNReal.toReal_one, ENNReal.toReal_add (lam_ne_top _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (le_of_lt (lt_trans hα0 (hε_gt n)))] at hreal
    linarith
  have hMseq_Icc : ∀ n, Mseq n ∈ Set.Icc (0 : ℝ) 1 := fun n =>
    ⟨ENNReal.toReal_nonneg, by
      dsimp only [Mseq]
      have := ENNReal.toReal_mono ENNReal.one_ne_top (lam_le_one (B n))
      simpa using this⟩
  have hF1_Icc : ∀ n t, F1seq n t ∈ Set.Icc (0 : ℝ) 1 := fun n t =>
    ⟨ENNReal.toReal_nonneg, by
      dsimp only [F1seq, setCDF]
      have := ENNReal.toReal_mono ENNReal.one_ne_top (lam_le_one (B n ∩ Set.Iic t))
      simpa using this⟩
  have hF2_Icc : ∀ n t, F2seq n t ∈ Set.Icc (0 : ℝ) 1 := fun n t =>
    ⟨ENNReal.toReal_nonneg, by
      dsimp only [F2seq]
      have := ENNReal.toReal_mono ENNReal.one_ne_top (lam_le_one (B n ∩ Z n ⁻¹' Set.Iic t))
      simpa using this⟩
  let X : ℕ → Option (ℚ ⊕ ℚ) → Set.Icc (0 : ℝ) 1 := fun n idx =>
    match idx with
    | none => ⟨Mseq n, hMseq_Icc n⟩
    | some (Sum.inl q) => ⟨F1seq n q, hF1_Icc n q⟩
    | some (Sum.inr q) => ⟨F2seq n q, hF2_Icc n q⟩
  obtain ⟨x_lim, -, φ, hφ_mono, hφ_tendsto⟩ :=
    isSeqCompact_univ (x := X) (fun _ => Set.mem_univ _)
  have hcoord : ∀ idx, Tendsto (fun k => ((X (φ k)) idx : ℝ)) atTop (𝓝 ((x_lim idx : ℝ))) :=
    fun idx => continuous_subtype_val.continuousAt.tendsto.comp
      ((tendsto_pi_nhds.mp hφ_tendsto) idx)
  let M : ℝ := (x_lim none : ℝ)
  let r1 : ℚ → ℝ := fun q => (x_lim (some (Sum.inl q)) : ℝ)
  let r2 : ℚ → ℝ := fun q => (x_lim (some (Sum.inr q)) : ℝ)
  have hM_tend : Tendsto (fun k => Mseq (φ k)) atTop (𝓝 M) := hcoord none
  have hr1_tend : ∀ q : ℚ, Tendsto (fun k => F1seq (φ k) q) atTop (𝓝 (r1 q)) :=
    fun q => hcoord (some (Sum.inl q))
  have hr2_tend : ∀ q : ℚ, Tendsto (fun k => F2seq (φ k) q) atTop (𝓝 (r2 q)) :=
    fun q => hcoord (some (Sum.inr q))
  have hε_sub : Tendsto (fun k => ε (φ k)) atTop (𝓝 α) :=
    hε_tendsto.comp hφ_mono.tendsto_atTop
  have hM_ge : 1 - α ≤ M := by
    have h1 : Tendsto (fun k => 1 - ε (φ k)) atTop (𝓝 (1 - α)) :=
      tendsto_const_nhds.sub hε_sub
    exact le_of_tendsto_of_tendsto h1 hM_tend (Eventually.of_forall fun k => hMseq_ge (φ k))
  have hM_le : M ≤ 1 := (x_lim none).2.2
  have hr1_0 : ∀ q, 0 ≤ r1 q := fun q => (x_lim (some (Sum.inl q))).2.1
  have hr2_0 : ∀ q, 0 ≤ r2 q := fun q => (x_lim (some (Sum.inr q))).2.1
  have hr2_le_M : ∀ q, r2 q ≤ M := fun q =>
    le_of_tendsto_of_tendsto (hr2_tend q) hM_tend (Eventually.of_forall fun k =>
      ENNReal.toReal_mono (lam_ne_top _) (measure_mono Set.inter_subset_left))
  have hr2_mono : Monotone r2 := fun q1 q2 hq =>
    le_of_tendsto_of_tendsto (hr2_tend q1) (hr2_tend q2) (Eventually.of_forall fun k =>
      ENNReal.toReal_mono (lam_ne_top _) (measure_mono (Set.inter_subset_inter_right _
        (Set.preimage_mono (Set.Iic_subset_Iic.mpr (Rat.cast_le.mpr hq))))))
  have hr1_lip : ∀ q1 q2 : ℚ, q1 ≤ q2 → r1 q2 - r1 q1 ≤ (q2 : ℝ) - (q1 : ℝ) := fun q1 q2 hq =>
    le_of_tendsto ((hr1_tend q2).sub (hr1_tend q1)) (Eventually.of_forall fun k =>
      setCDF_lip (hBm (φ k)) (Rat.cast_le.mpr hq))
  have hr2_sub_cdf : ∀ q1 q2 : ℚ, q1 ≤ q2 →
      r2 q2 - r2 q1 ≤ ProbabilityTheory.cdf μ q2 - ProbabilityTheory.cdf μ q1 := by
    intro q1 q2 hq
    refine le_of_tendsto ((hr2_tend q2).sub (hr2_tend q1)) (Eventually.of_forall fun k => ?_)
    set n := φ k
    have hq' : (q1 : ℝ) ≤ (q2 : ℝ) := Rat.cast_le.mpr hq
    have hsplit : B n ∩ Z n ⁻¹' Set.Iic (q2 : ℝ) =
        (B n ∩ Z n ⁻¹' Set.Iic (q1 : ℝ)) ∪ (B n ∩ Z n ⁻¹' Set.Ioc (q1 : ℝ) (q2 : ℝ)) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · rintro ⟨hB, hle⟩
        by_cases h1 : Z n ω ≤ q1
        · exact Or.inl ⟨hB, h1⟩
        · exact Or.inr ⟨hB, lt_of_not_ge h1, hle⟩
      · rintro (⟨hB, h1⟩ | ⟨hB, _, h2⟩)
        · exact ⟨hB, le_trans h1 hq'⟩
        · exact ⟨hB, h2⟩
    have hdisj : Disjoint (B n ∩ Z n ⁻¹' Set.Iic (q1 : ℝ))
        (B n ∩ Z n ⁻¹' Set.Ioc (q1 : ℝ) (q2 : ℝ)) := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact not_lt_of_ge (Set.mem_Iic.mp h1.2) (Set.mem_Ioc.mp h2.2).1
    have hadd : lam (B n ∩ Z n ⁻¹' Set.Iic (q2 : ℝ)) =
        lam (B n ∩ Z n ⁻¹' Set.Iic (q1 : ℝ)) + lam (B n ∩ Z n ⁻¹' Set.Ioc (q1 : ℝ) (q2 : ℝ)) := by
      rw [hsplit, measure_union hdisj ((hBm n).inter (hZm n measurableSet_Ioc))]
    have hsub_eq : F2seq n q2 - F2seq n q1 =
        (lam (B n ∩ Z n ⁻¹' Set.Ioc (q1 : ℝ) (q2 : ℝ))).toReal := by
      dsimp only [F2seq]
      rw [hadd, ENNReal.toReal_add (lam_ne_top _) (lam_ne_top _)]
      ring
    rw [hsub_eq]
    have hle_mu : lam (B n ∩ Z n ⁻¹' Set.Ioc (q1 : ℝ) (q2 : ℝ)) ≤ μ (Set.Ioc (q1 : ℝ) (q2 : ℝ)) := by
      calc lam (B n ∩ Z n ⁻¹' Set.Ioc (q1 : ℝ) (q2 : ℝ))
          ≤ lam (Z n ⁻¹' Set.Ioc (q1 : ℝ) (q2 : ℝ)) := measure_mono Set.inter_subset_right
        _ = (lam.map (Z n)) (Set.Ioc (q1 : ℝ) (q2 : ℝ)) :=
            (Measure.map_apply (hZm n) measurableSet_Ioc).symm
        _ = μ (Set.Ioc (q1 : ℝ) (q2 : ℝ)) := by rw [hZlaw n]
    have hmu_Ioc : (μ (Set.Ioc (q1 : ℝ) (q2 : ℝ))).toReal =
        ProbabilityTheory.cdf μ q2 - ProbabilityTheory.cdf μ q1 := by
      conv_lhs => rw [← ProbabilityTheory.measure_cdf μ]
      rw [StieltjesFunction.measure_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (ProbabilityTheory.monotone_cdf μ hq'))]
    rw [← hmu_Ioc]
    exact ENNReal.toReal_mono (measure_ne_top μ _) hle_mu
  let F1 : ℝ → ℝ := fun t => sInf (r1 '' {q : ℚ | t < (q : ℝ)})
  let F2 : ℝ → ℝ := fun t => sInf (r2 '' {q : ℚ | t < (q : ℝ)})
  have hF1_mono : Monotone F1 := rat_ext_mono hr1_0
  have hF2_mono : Monotone F2 := rat_ext_mono hr2_0
  have hF2_rc : ∀ x, ContinuousWithinAt F2 (Set.Ici x) x :=
    rat_ext_right_continuous hr2_0
  have hF2_0 : ∀ x, 0 ≤ F2 x := fun x =>
    le_csInf (rat_sInf_nonempty x) (by rintro _ ⟨q, -, rfl⟩; exact hr2_0 q)
  have hF2_le_M : ∀ x, F2 x ≤ M := fun x => by
    obtain ⟨q, hq⟩ := exists_rat_gt x
    exact le_trans (csInf_le (rat_sInf_bddBelow hr2_0 x) ⟨q, Set.mem_ofPred_eq.mpr hq, rfl⟩)
      (hr2_le_M q)
  have hF1_lip : ∀ s t : ℝ, s ≤ t → F1 t - F1 s ≤ t - s := by
    intro s t hst
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨_, ⟨q1, hq1, rfl⟩, hq1_lt⟩ :=
      exists_lt_of_csInf_lt (rat_sInf_nonempty (r := r1) s) (by linarith : F1 s < F1 s + δ / 2)
    have hq1' : s < (q1 : ℝ) := Set.mem_ofPred_eq.mp hq1
    obtain ⟨q2, hq2_gt, hq2_lt⟩ := exists_rat_btwn (by linarith : t < t + δ / 2)
    by_cases h12 : q1 ≤ q2
    · have hFt_le : F1 t ≤ r1 q2 :=
        csInf_le (rat_sInf_bddBelow hr1_0 t) ⟨q2, Set.mem_ofPred_eq.mpr hq2_gt, rfl⟩
      have hlip := hr1_lip q1 q2 h12
      linarith
    · have h21 : q2 ≤ q1 := le_of_not_ge h12
      have hFt_le : F1 t ≤ r1 q1 := csInf_le (rat_sInf_bddBelow hr1_0 t)
        ⟨q1, Set.mem_ofPred_eq.mpr (lt_of_lt_of_le hq2_gt (Rat.cast_le.mpr h21)), rfl⟩
      linarith
  have hF1_0 : F1 0 = 0 := by
    refine le_antisymm ?_ (le_csInf (rat_sInf_nonempty 0) (by rintro _ ⟨q, -, rfl⟩; exact hr1_0 q))
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨q, hq0, hqδ⟩ := exists_rat_btwn hδ
    have hr1_q : r1 q ≤ (q : ℝ) := by
      refine le_of_tendsto (hr1_tend q) (Eventually.of_forall fun k => ?_)
      have h1 := setCDF_lip (hBm (φ k)) (le_of_lt hq0)
      rw [setCDF_eq_zero_of_le_zero (hBsub (φ k)) le_rfl, sub_zero, sub_zero] at h1
      exact h1
    have hF1_le : F1 0 ≤ r1 q :=
      csInf_le (rat_sInf_bddBelow hr1_0 0) ⟨q, Set.mem_ofPred_eq.mpr hq0, rfl⟩
    linarith
  have hF1_1 : F1 1 = M := by
    have hr1_eq_M : ∀ q : ℚ, (1 : ℝ) < (q : ℝ) → r1 q = M := fun q hq => by
      have heq : (fun k => F1seq (φ k) q) = (fun k => Mseq (φ k)) := by
        ext k
        exact setCDF_eq_total_of_one_le (hBsub (φ k)) (le_of_lt hq)
      exact tendsto_nhds_unique (hr1_tend q) (heq ▸ hM_tend)
    have hset : r1 '' {q : ℚ | (1 : ℝ) < (q : ℝ)} = {M} := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨q, hq, rfl⟩; exact hr1_eq_M q hq
      · rintro rfl
        obtain ⟨q, hq⟩ := exists_rat_gt (1 : ℝ)
        exact ⟨q, hq, hr1_eq_M q hq⟩
    simp only [F1, hset, csInf_singleton]
  have hF2_bot : ∀ x < (-2 : ℝ), F2 x = 0 := by
    intro x hx
    obtain ⟨q, hxq, hq2⟩ := exists_rat_btwn hx
    have hF2seq_0 : ∀ k, F2seq (φ k) q = 0 := fun k => by
      have hempty : B (φ k) ∩ Z (φ k) ⁻¹' Set.Iic (q : ℝ) = ∅ := by
        ext ω
        simp only [B, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq, Set.mem_preimage,
          Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_and]
        intro ⟨⟨h0, _⟩, hdist⟩ hZle
        have hε2 := hε_le (φ k)
        have h1 := (abs_le.mp hdist).2
        linarith
      simp [F2seq, hempty]
    have hr2_q : r2 q = 0 :=
      tendsto_nhds_unique (hr2_tend q) (by simp only [hF2seq_0]; exact tendsto_const_nhds)
    exact le_antisymm
      (le_trans (csInf_le (rat_sInf_bddBelow hr2_0 x) ⟨q, Set.mem_ofPred_eq.mpr hxq, rfl⟩)
        (le_of_eq hr2_q))
      (hF2_0 x)
  have hF2_top : ∀ x : ℝ, 3 ≤ x → F2 x = M := by
    intro x hx
    have hr2_eq_M : ∀ q : ℚ, x < (q : ℝ) → r2 q = M := fun q hxq => by
      have heq : (fun k => F2seq (φ k) q) = (fun k => Mseq (φ k)) := by
        ext k
        have hsub : B (φ k) ∩ Z (φ k) ⁻¹' Set.Iic (q : ℝ) = B (φ k) := by
          refine Set.inter_eq_left.mpr fun ω hω => ?_
          simp only [Set.mem_preimage, Set.mem_Iic]
          have h1 := (abs_le.mp (Set.mem_ofPred_eq.mp hω.2)).1
          have hω1 : ω < 1 := hω.1.2
          have hε2 := hε_le (φ k)
          linarith
        simp [F2seq, Mseq, hsub]
      exact tendsto_nhds_unique (hr2_tend q) (heq ▸ hM_tend)
    have hset : r2 '' {q : ℚ | x < (q : ℝ)} = {M} := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨q, hq, rfl⟩; exact hr2_eq_M q hq
      · rintro rfl
        obtain ⟨q, hq⟩ := exists_rat_gt x
        exact ⟨q, hq, hr2_eq_M q hq⟩
    simp only [F2, hset, csInf_singleton]
  have hF2_tend_bot : Tendsto F2 atBot (𝓝 0) :=
    tendsto_const_nhds.congr'
      (eventually_atBot.mpr ⟨-3, fun x hx => (hF2_bot x (by linarith)).symm⟩)
  have hF2_tend_top : Tendsto F2 atTop (𝓝 M) :=
    tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨3, fun x hx => (hF2_top x hx).symm⟩)
  have hF2_sub_cdf : ∀ s t : ℝ, s ≤ t →
      F2 t - F2 s ≤ ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf μ s := by
    intro s t hst
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hrc_s := ((ProbabilityTheory.cdf μ).right_continuous s)
    rw [Metric.continuousWithinAt_iff] at hrc_s
    obtain ⟨ηs, hηs, hηs_prop⟩ := hrc_s (δ / 3) (by positivity)
    obtain ⟨_, ⟨q1', hq1'_gt, rfl⟩, hq1'_lt⟩ :=
      exists_lt_of_csInf_lt (rat_sInf_nonempty (r := r2) s) (by linarith : F2 s < F2 s + δ / 3)
    have hq1'_gt' : s < (q1' : ℝ) := Set.mem_ofPred_eq.mp hq1'_gt
    obtain ⟨q1, hq1_gt, hq1_lt⟩ := exists_rat_btwn (lt_min hq1'_gt' (by linarith : s < s + ηs))
    have hq1_le' : q1 ≤ q1' := Rat.cast_le.mp (le_of_lt (lt_of_lt_of_le hq1_lt (min_le_left _ _)))
    have hr2_q1 : r2 q1 < F2 s + δ / 3 := lt_of_le_of_lt (hr2_mono hq1_le') hq1'_lt
    have hrc_t := ((ProbabilityTheory.cdf μ).right_continuous t)
    rw [Metric.continuousWithinAt_iff] at hrc_t
    obtain ⟨ηt, hηt, hηt_prop⟩ := hrc_t (δ / 3) (by positivity)
    obtain ⟨q2, hq2_gt, hq2_lt⟩ := exists_rat_btwn (by linarith : t < t + ηt)
    have hcdf_q2 : ProbabilityTheory.cdf μ q2 - ProbabilityTheory.cdf μ t < δ / 3 := by
      have hdist : dist (q2 : ℝ) t < ηt := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq2_gt)]
        linarith
      have hc := hηt_prop (le_of_lt hq2_gt) hdist
      rw [Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (ProbabilityTheory.monotone_cdf μ (le_of_lt hq2_gt)))] at hc
      exact hc
    by_cases h12 : q1 ≤ q2
    · have hFt_le : F2 t ≤ r2 q2 :=
        csInf_le (rat_sInf_bddBelow hr2_0 t) ⟨q2, Set.mem_ofPred_eq.mpr hq2_gt, rfl⟩
      have hinc := hr2_sub_cdf q1 q2 h12
      have hcdf_s_le : ProbabilityTheory.cdf μ s ≤ ProbabilityTheory.cdf μ q1 :=
        ProbabilityTheory.monotone_cdf μ (le_of_lt hq1_gt)
      linarith
    · have h21 : q2 ≤ q1 := le_of_not_ge h12
      have hFt_le : F2 t ≤ r2 q1 := csInf_le (rat_sInf_bddBelow hr2_0 t)
        ⟨q1, Set.mem_ofPred_eq.mpr (lt_of_lt_of_le hq2_gt (Rat.cast_le.mpr h21)), rfl⟩
      have hcdf_st : ProbabilityTheory.cdf μ s ≤ ProbabilityTheory.cdf μ t :=
        ProbabilityTheory.monotone_cdf μ hst
      linarith
  let sf2 : StieltjesFunction ℝ := ⟨F2, hF2_mono, hF2_rc⟩
  let sf2' : StieltjesFunction ℝ :=
    ⟨fun x => ProbabilityTheory.cdf μ x - F2 x,
     fun s t hst => by have := hF2_sub_cdf s t hst; linarith,
     fun x => ((ProbabilityTheory.cdf μ).right_continuous x).sub (hF2_rc x)⟩
  have hsf2'_bot : Tendsto sf2' atBot (𝓝 0) := by
    simpa only [sub_zero] using (ProbabilityTheory.tendsto_cdf_atBot μ).sub hF2_tend_bot
  have hsf2'_top : Tendsto sf2' atTop (𝓝 (1 - M)) :=
    (ProbabilityTheory.tendsto_cdf_atTop μ).sub hF2_tend_top
  have hsum_sf : sf2 + sf2' = ProbabilityTheory.cdf μ := by
    ext x
    change F2 x + (ProbabilityTheory.cdf μ x - F2 x) = ProbabilityTheory.cdf μ x
    ring
  have hsum_meas : sf2.measure + sf2'.measure = μ := by
    rw [← StieltjesFunction.measure_add, hsum_sf, ProbabilityTheory.measure_cdf]
  have hF1_le_F2 : ∀ t : ℝ, F1 t ≤ sf2 (t + α) := by
    intro t
    change F1 t ≤ F2 (t + α)
    refine le_csInf (rat_sInf_nonempty (t + α)) ?_
    rintro _ ⟨q2, hq2, rfl⟩
    have hq2' : t + α < (q2 : ℝ) := Set.mem_ofPred_eq.mp hq2
    obtain ⟨q1, hq1_gt, hq1_lt⟩ := exists_rat_btwn (by linarith : t < (q2 : ℝ) - α)
    have hev : ∀ᶠ k in atTop, (q1 : ℝ) + ε (φ k) ≤ (q2 : ℝ) := by
      have ht : Tendsto (fun k => (q1 : ℝ) + ε (φ k)) atTop (𝓝 ((q1 : ℝ) + α)) :=
        tendsto_const_nhds.add hε_sub
      exact (ht.eventually (Iio_mem_nhds (by linarith : (q1 : ℝ) + α < (q2 : ℝ)))).mono
        fun _ h => le_of_lt h
    have hr_le : r1 q1 ≤ r2 q2 := by
      refine le_of_tendsto_of_tendsto (hr1_tend q1) (hr2_tend q2) (hev.mono fun k hk => ?_)
      refine ENNReal.toReal_mono (lam_ne_top _) (measure_mono fun ω hω => ?_)
      refine ⟨hω.1, ?_⟩
      simp only [Set.mem_preimage, Set.mem_Iic]
      have h1 := (abs_le.mp (Set.mem_ofPred_eq.mp hω.1.2)).1
      have h2 : ω ≤ (q1 : ℝ) := Set.mem_Iic.mp hω.2
      linarith
    exact le_trans (csInf_le (rat_sInf_bddBelow hr1_0 t) ⟨q1, Set.mem_ofPred_eq.mpr hq1_gt, rfl⟩)
      hr_le
  have hF2_le_F1 : ∀ t : ℝ, sf2 t ≤ F1 (t + α) := by
    intro t
    change F2 t ≤ F1 (t + α)
    refine le_csInf (rat_sInf_nonempty (t + α)) ?_
    rintro _ ⟨q2, hq2, rfl⟩
    have hq2' : t + α < (q2 : ℝ) := Set.mem_ofPred_eq.mp hq2
    obtain ⟨q1, hq1_gt, hq1_lt⟩ := exists_rat_btwn (by linarith : t < (q2 : ℝ) - α)
    have hev : ∀ᶠ k in atTop, (q1 : ℝ) + ε (φ k) ≤ (q2 : ℝ) := by
      have ht : Tendsto (fun k => (q1 : ℝ) + ε (φ k)) atTop (𝓝 ((q1 : ℝ) + α)) :=
        tendsto_const_nhds.add hε_sub
      exact (ht.eventually (Iio_mem_nhds (by linarith : (q1 : ℝ) + α < (q2 : ℝ)))).mono
        fun _ h => le_of_lt h
    have hr_le : r2 q1 ≤ r1 q2 := by
      refine le_of_tendsto_of_tendsto (hr2_tend q1) (hr1_tend q2) (hev.mono fun k hk => ?_)
      refine ENNReal.toReal_mono (lam_ne_top _) (measure_mono fun ω hω => ?_)
      refine ⟨hω.1, ?_⟩
      simp only [Set.mem_Iic]
      have h1 := (abs_le.mp (Set.mem_ofPred_eq.mp hω.1.2)).2
      have h2 : Z (φ k) ω ≤ (q1 : ℝ) := Set.mem_Iic.mp hω.2
      linarith
    exact le_trans (csInf_le (rat_sInf_bddBelow hr2_0 t) ⟨q1, Set.mem_ofPred_eq.mpr hq1_gt, rfl⟩)
      hr_le
  exact ⟨M, F1, sf2, sf2', hM_ge, hM_le, hF1_mono, hF1_lip, hF1_0, hF1_1,
    hF2_0, hF2_le_M, hF2_tend_bot, hF2_tend_top, hsf2'_bot, hsf2'_top,
    hsum_meas, hF1_le_F2, hF2_le_F1⟩

/-! ### Section 4: Envelopes, dyadic shell zig-zag, and indicator set construction -/

private lemma countable_of_left_isolated {S : Set ℝ}
    (h : ∀ x ∈ S, ∃ δ > 0, Set.Ioo (x - δ) x ∩ S = ∅) : S.Countable := by
  have hq : ∀ x : S, ∃ q : ℚ, x.1 - (h x.1 x.2).choose < (q : ℝ) ∧ (q : ℝ) < x.1 := fun x =>
    exists_rat_btwn (sub_lt_self x.1 (h x.1 x.2).choose_spec.1)
  let f : S → ℚ := fun x => (hq x).choose
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hx := (hq x).choose_spec
    have hy := (hq y).choose_spec
    have heq : (f x : ℝ) = (f y : ℝ) := congrArg Rat.cast hxy
    rcases lt_trichotomy x.1 y.1 with hlt | heqxy | hgt
    · exfalso
      have hmem : x.1 ∈ Set.Ioo (y.1 - (h y.1 y.2).choose) y.1 ∩ S :=
        ⟨⟨lt_trans (heq ▸ hy.1) hx.2, hlt⟩, x.2⟩
      rw [(h y.1 y.2).choose_spec.2] at hmem
      exact hmem
    · exact Subtype.ext heqxy
    · exfalso
      have hmem : y.1 ∈ Set.Ioo (x.1 - (h x.1 x.2).choose) x.1 ∩ S :=
        ⟨⟨lt_trans (heq.symm ▸ hx.1) hy.2, hgt⟩, y.2⟩
      rw [(h x.1 x.2).choose_spec.2] at hmem
      exact hmem
  have : Countable S := hf_inj.countable
  exact Set.countable_coe_iff.mp this

private lemma countable_of_right_isolated {S : Set ℝ}
    (h : ∀ x ∈ S, ∃ δ > 0, Set.Ioo x (x + δ) ∩ S = ∅) : S.Countable := by
  have hq : ∀ x : S, ∃ q : ℚ, x.1 < (q : ℝ) ∧ (q : ℝ) < x.1 + (h x.1 x.2).choose := fun x =>
    exists_rat_btwn (lt_add_of_pos_right x.1 (h x.1 x.2).choose_spec.1)
  let f : S → ℚ := fun x => (hq x).choose
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hx := (hq x).choose_spec
    have hy := (hq y).choose_spec
    have heq : (f x : ℝ) = (f y : ℝ) := congrArg Rat.cast hxy
    rcases lt_trichotomy x.1 y.1 with hlt | heqxy | hgt
    · exfalso
      have hmem : y.1 ∈ Set.Ioo x.1 (x.1 + (h x.1 x.2).choose) ∩ S :=
        ⟨⟨hlt, lt_trans hy.1 (heq ▸ hx.2)⟩, y.2⟩
      rw [(h x.1 x.2).choose_spec.2] at hmem
      exact hmem
    · exact Subtype.ext heqxy
    · exfalso
      have hmem : x.1 ∈ Set.Ioo y.1 (y.1 + (h y.1 y.2).choose) ∩ S :=
        ⟨⟨hgt, lt_trans hx.1 (heq.symm ▸ hy.2)⟩, x.2⟩
      rw [(h y.1 y.2).choose_spec.2] at hmem
      exact hmem
  have : Countable S := hf_inj.countable
  exact Set.countable_coe_iff.mp this

private lemma eq_const_of_locally_const_outside_countable {H : ℝ → ℝ}
    (hcont : ContinuousOn H (Set.Icc (0 : ℝ) 1))
    {W : Set ℝ} (hWsub : W ⊆ Set.Ioo (0 : ℝ) 1)
    (hloc : ∀ t ∈ W, ∃ ε > 0, ∀ x ∈ Set.Ioo (t - ε) (t + ε) ∩ Set.Icc (0 : ℝ) 1, H x = H t)
    (hK : (Set.Icc (0 : ℝ) 1 \ W).Countable) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, H t = H 0 := by
  have hHW : H '' W ⊆ H '' Set.range ((↑) : ℚ → ℝ) := by
    rintro _ ⟨t, htW, rfl⟩
    obtain ⟨ε, hε, hconst⟩ := hloc t htW
    have ht0 : 0 < t := (hWsub htW).1
    have ht1 : t < 1 := (hWsub htW).2
    have hlt : max 0 (t - ε) < min 1 (t + ε) :=
      lt_min (max_lt zero_lt_one (by linarith)) (max_lt (by linarith) (by linarith))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq_mem : (q : ℝ) ∈ Set.Ioo (t - ε) (t + ε) ∩ Set.Icc (0 : ℝ) 1 :=
      ⟨⟨lt_of_le_of_lt (le_max_right _ _) hq1, lt_of_lt_of_le hq2 (min_le_right _ _)⟩,
       ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq1),
        le_of_lt (lt_of_lt_of_le hq2 (min_le_left _ _))⟩⟩
    exact ⟨q, ⟨q, rfl⟩, hconst q hq_mem⟩
  have hcount : (H '' Set.Icc (0 : ℝ) 1).Countable := by
    have hsub : H '' Set.Icc (0 : ℝ) 1 ⊆
        H '' (Set.Icc (0 : ℝ) 1 \ W) ∪ H '' Set.range ((↑) : ℚ → ℝ) := by
      rintro _ ⟨t, ht, rfl⟩
      by_cases htW : t ∈ W
      · exact Or.inr (hHW ⟨t, htW, rfl⟩)
      · exact Or.inl ⟨t, ⟨ht, htW⟩, rfl⟩
    exact ((hK.image H).union ((Set.countable_range _).image H)).mono hsub
  intro t ht
  by_contra hne
  have hIoo_sub : ∃ u v : ℝ, u < v ∧ Set.Ioo u v ⊆ H '' Set.Icc (0 : ℝ) 1 := by
    have hconn : IsPreconnected (H '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image H hcont
    have hord : (H '' Set.Icc (0 : ℝ) 1).OrdConnected := hconn.ordConnected
    have h0mem : H 0 ∈ H '' Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have htmem : H t ∈ H '' Set.Icc (0 : ℝ) 1 := ⟨t, ht, rfl⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨H t, H 0, hlt, Set.Ioo_subset_Icc_self.trans (hord.out htmem h0mem)⟩
    · exact ⟨H 0, H t, hgt, Set.Ioo_subset_Icc_self.trans (hord.out h0mem htmem)⟩
  obtain ⟨u, v, huv, hsub⟩ := hIoo_sub
  have hc : (Set.Ioo u v).Countable := hcount.mono hsub
  have hvol0 : volume (Set.Ioo u v) = 0 := hc.measure_zero volume
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
  linarith

private lemma zigzag_on_Ico {u v : ℝ} (huv : u < v) {F : ℝ → ℝ}
    (hF_mono : MonotoneOn F (Set.Icc u v))
    (hF_lip : ∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, x ≤ y → F y - F x ≤ y - x)
    {d : ℝ} (hd : 0 < d) :
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Set.Ico u v ∧
      volume S = ENNReal.ofReal (F v - F u) ∧
      ∀ t ∈ Set.Ico u v,
        F t - F u ≤ (volume (S ∩ Set.Iic t)).toReal ∧
        (volume (S ∩ Set.Iic t)).toReal ≤ F t - F u + d := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((v - u) / d)
  let N : ℕ := N0 + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let h : ℝ := (v - u) / (N : ℝ)
  have hhpos : 0 < h := div_pos (sub_pos.mpr huv) hNpos
  have hhd : h ≤ d := by
    rw [div_le_iff₀ hNpos]
    have h1 : (v - u) / d < (N : ℝ) := by
      have : (N0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self N0
      linarith
    have h2 := (div_lt_iff₀ hd).mp h1
    linarith
  let x : ℕ → ℝ := fun j => u + (j : ℝ) * h
  have hx0 : x 0 = u := by simp [x]
  have hxN : x N = v := by
    simp only [x, h]
    field_simp [ne_of_gt hNpos]
    ring
  have hx_mem : ∀ j ≤ N, x j ∈ Set.Icc u v := by
    intro j hj
    have hj' : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
    constructor
    · simp only [x]; nlinarith
    · rw [← hxN]; simp only [x]; nlinarith
  let Δ : Fin N → ℝ := fun j => F (x (j.1 + 1)) - F (x j.1)
  have hΔ_nn : ∀ j : Fin N, 0 ≤ Δ j := fun j => by
    have hle : x j.1 ≤ x (j.1 + 1) := by
      simp only [x, Nat.cast_add, Nat.cast_one]
      nlinarith
    exact sub_nonneg.mpr (hF_mono (hx_mem j.1 (le_of_lt j.2)) (hx_mem (j.1 + 1) j.2) hle)
  have hΔ_le : ∀ j : Fin N, Δ j ≤ h := fun j => by
    have hle : x j.1 ≤ x (j.1 + 1) := by
      simp only [x, Nat.cast_add, Nat.cast_one]
      nlinarith
    have hlip := hF_lip (x j.1) (hx_mem j.1 (le_of_lt j.2)) (x (j.1 + 1)) (hx_mem (j.1 + 1) j.2) hle
    have hdiff : x (j.1 + 1) - x j.1 = h := by
      simp only [x, Nat.cast_add, Nat.cast_one]; ring
    linarith
  let I : Fin N → Set ℝ := fun j => Set.Ico (x j.1) (x j.1 + Δ j)
  have hI_sub : ∀ j : Fin N, I j ⊆ Set.Ico (x j.1) (x (j.1 + 1)) := fun j y hy => by
    have h1 : x j.1 + Δ j ≤ x (j.1 + 1) := by
      have := hΔ_le j
      simp only [x, Nat.cast_add, Nat.cast_one] at this ⊢
      linarith
    exact ⟨hy.1, lt_of_lt_of_le hy.2 h1⟩
  have hI_disj : Pairwise (Function.onFun Disjoint I) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro y hyi hyj
    have hi := hI_sub i hyi
    have hj := hI_sub j hyj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hle : x (i.1 + 1) ≤ x j.1 := by
        simp only [x]
        have : ((i.1 + 1 : ℕ) : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hlt
        nlinarith
      linarith [hi.2, hj.1]
    · have hle : x (j.1 + 1) ≤ x i.1 := by
        simp only [x]
        have : ((j.1 + 1 : ℕ) : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hgt
        nlinarith
      linarith [hj.2, hi.1]
  let S : Set ℝ := ⋃ j : Fin N, I j
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun _ => measurableSet_Ico
  have hSsub : S ⊆ Set.Ico u v := by
    intro y hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    have h1 := hI_sub j hj
    have hlow : u ≤ x j.1 := (hx_mem j.1 (le_of_lt j.2)).1
    have hhigh : x (j.1 + 1) ≤ v := (hx_mem (j.1 + 1) j.2).2
    exact ⟨le_trans hlow h1.1, lt_of_lt_of_le h1.2 hhigh⟩
  have hI_vol : ∀ j : Fin N, volume (I j) = ENNReal.ofReal (Δ j) := fun j => by
    simp only [I, Real.volume_Ico, add_sub_cancel_left]
  have hsum_Δ : ∀ m ≤ N, ∑ j ∈ Finset.range m, (F (x (j + 1)) - F (x j)) = F (x m) - F u := by
    intro m _
    rw [Finset.sum_range_sub (fun j => F (x j)) m, hx0]
  have hSvol : volume S = ENNReal.ofReal (F v - F u) := by
    rw [measure_iUnion hI_disj (fun _ => measurableSet_Ico), tsum_fintype]
    simp_rw [hI_vol]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hΔ_nn j)]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j => F (x (j + 1)) - F (x j)) N, hsum_Δ N le_rfl, hxN]
  refine ⟨S, hSm, hSsub, hSvol, ?_⟩
  intro t ht
  have ht_pos : 0 ≤ (t - u) / h := div_nonneg (sub_nonneg.mpr ht.1) (le_of_lt hhpos)
  let k : ℕ := Nat.floor ((t - u) / h)
  have hk_lt : k < N := by
    rw [Nat.floor_lt ht_pos]
    have hlt1 : (t - u) / h < (v - u) / h := div_lt_div_of_pos_right (sub_lt_sub_right ht.2 u) hhpos
    have heq : (v - u) / h = (N : ℝ) := by
      simp only [h]
      field_simp [ne_of_gt hNpos, ne_of_gt (sub_pos.mpr huv)]
    linarith
  have hxk_le : x k ≤ t := by
    have h1 : (k : ℝ) ≤ (t - u) / h := Nat.floor_le ht_pos
    have h2 : (k : ℝ) * h ≤ t - u := (le_div_iff₀ hhpos).mp h1
    simp only [x]; linarith
  have ht_lt_xk1 : t < x (k + 1) := by
    have h1 : (t - u) / h < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : t - u < ((k : ℝ) + 1) * h := (div_lt_iff₀ hhpos).mp h1
    simp only [x, Nat.cast_add, Nat.cast_one]; linarith
  have hSinter : S ∩ Set.Iic t = ⋃ j : Fin N, (I j ∩ Set.Iic t) := by
    ext y
    simp only [S, Set.mem_inter_iff, Set.mem_iUnion]
    exact ⟨fun ⟨⟨j, hj⟩, hyt⟩ => ⟨j, hj, hyt⟩, fun ⟨j, hj, hyt⟩ => ⟨⟨j, hj⟩, hyt⟩⟩
  have hdisj' : Pairwise (Function.onFun Disjoint fun j : Fin N => I j ∩ Set.Iic t) :=
    fun i j hij => (hI_disj hij).mono Set.inter_subset_left Set.inter_subset_left
  have hvol_term : ∀ j : Fin N, volume (I j ∩ Set.Iic t) =
      if j.1 < k then ENNReal.ofReal (Δ j)
      else if j.1 = k then ENNReal.ofReal (min (t - x k) (Δ j))
      else 0 := by
    intro j
    split_ifs with hlt heq
    · have hsub_I : I j ⊆ Set.Iic t := fun y hy => by
        have hy' := hI_sub j hy
        have hle : x (j.1 + 1) ≤ x k := by
          simp only [x]
          have : ((j.1 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlt
          nlinarith
        exact le_trans (le_of_lt hy'.2) (le_trans hle hxk_le)
      rw [Set.inter_eq_left.mpr hsub_I, hI_vol j]
    · rw [← heq]
      by_cases hcmp : t < x j.1 + Δ j
      · have heqI : I j ∩ Set.Iic t = Set.Icc (x j.1) t := by
          ext y
          simp only [I, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Iic, Set.mem_Icc]
          exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, lt_of_le_of_lt h2 hcmp⟩, h2⟩⟩
        rw [heqI, Real.volume_Icc, min_eq_left (by linarith)]
      · push Not at hcmp
        have heqI : I j ∩ Set.Iic t = I j := Set.inter_eq_left.mpr fun y hy =>
          le_trans (le_of_lt hy.2) hcmp
        rw [heqI, hI_vol j, min_eq_right (by linarith)]
    · have hgt : k < j.1 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      have hempty : I j ∩ Set.Iic t = ∅ := by
        ext y
        simp only [I, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Iic, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hy hyt
        have hle : x (k + 1) ≤ x j.1 := by
          simp only [x]
          have : ((k + 1 : ℕ) : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hgt
          nlinarith
        linarith [hy.1]
      rw [hempty, measure_empty]
  have hvol_eq : volume (S ∩ Set.Iic t) =
      ENNReal.ofReal ((F (x k) - F u) + min (t - x k) (F (x (k + 1)) - F (x k))) := by
    rw [hSinter, measure_iUnion hdisj' (fun _ => measurableSet_Ico.inter measurableSet_Iic),
      tsum_fintype]
    simp_rw [hvol_term]
    let kFin : Fin N := ⟨k, hk_lt⟩
    have hnn_term : ∀ j : Fin N, 0 ≤
        if j.1 < k then Δ j else if j.1 = k then min (t - x k) (Δ j) else 0 := by
      intro j
      split_ifs
      · exact hΔ_nn j
      · exact le_min (sub_nonneg.mpr hxk_le) (hΔ_nn j)
      · exact le_rfl
    have hofReal : ∀ j : Fin N,
        (if j.1 < k then ENNReal.ofReal (Δ j)
         else if j.1 = k then ENNReal.ofReal (min (t - x k) (Δ j))
         else 0) =
        ENNReal.ofReal (if j.1 < k then Δ j else if j.1 = k then min (t - x k) (Δ j) else 0) := by
      intro j
      split_ifs <;> simp
    simp_rw [hofReal]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hnn_term j)]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      if j < k then F (x (j + 1)) - F (x j)
      else if j = k then min (t - x k) (F (x (j + 1)) - F (x j))
      else 0) N]
    have hsplit_sum : ∑ j ∈ Finset.range N,
        (if j < k then F (x (j + 1)) - F (x j)
         else if j = k then min (t - x k) (F (x (j + 1)) - F (x j))
         else 0) =
        (∑ j ∈ Finset.range k, (F (x (j + 1)) - F (x j))) +
          min (t - x k) (F (x (k + 1)) - F (x k)) := by
      have hk1_le : k + 1 ≤ N := hk_lt
      have hdecomp : Finset.range N =
          Finset.range (k + 1) ∪ (Finset.range N \ Finset.range (k + 1)) :=
        (Finset.union_sdiff_of_subset (Finset.range_mono hk1_le)).symm
      rw [hdecomp, Finset.sum_union Finset.disjoint_sdiff]
      have hrest : ∑ j ∈ Finset.range N \ Finset.range (k + 1),
          (if j < k then F (x (j + 1)) - F (x j)
           else if j = k then min (t - x k) (F (x (j + 1)) - F (x j))
           else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
        have h1 : ¬ (j < k) := by omega
        have h2 : ¬ (j = k) := by omega
        simp [h1, h2]
      rw [hrest, add_zero, Finset.sum_range_succ]
      simp only [lt_self_iff_false, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      simp [hj]
    rw [hsplit_sum, hsum_Δ k (le_of_lt hk_lt)]
  have hval_nn : 0 ≤ (F (x k) - F u) + min (t - x k) (F (x (k + 1)) - F (x k)) := by
    have h1 : 0 ≤ F (x k) - F u := by
      rw [← hx0]
      exact sub_nonneg.mpr (hF_mono (hx_mem 0 (Nat.zero_le N)) (hx_mem k (le_of_lt hk_lt))
        (by rw [hx0]; exact (hx_mem k (le_of_lt hk_lt)).1))
    have h2 : 0 ≤ min (t - x k) (F (x (k + 1)) - F (x k)) :=
      le_min (sub_nonneg.mpr hxk_le) (hΔ_nn ⟨k, hk_lt⟩)
    linarith
  rw [hvol_eq, ENNReal.toReal_ofReal hval_nn]
  have ht_Icc : t ∈ Set.Icc u v := ⟨ht.1, le_of_lt ht.2⟩
  have hFt_lip : F t - F (x k) ≤ t - x k :=
    hF_lip (x k) (hx_mem k (le_of_lt hk_lt)) t ht_Icc hxk_le
  have hFt_mono1 : F (x k) ≤ F t := hF_mono (hx_mem k (le_of_lt hk_lt)) ht_Icc hxk_le
  have hFt_mono2 : F t ≤ F (x (k + 1)) := hF_mono ht_Icc (hx_mem (k + 1) hk_lt) (le_of_lt ht_lt_xk1)
  have hmin_ge : F t - F (x k) ≤ min (t - x k) (F (x (k + 1)) - F (x k)) :=
    le_min hFt_lip (by linarith)
  have hmin_le : min (t - x k) (F (x (k + 1)) - F (x k)) ≤ d :=
    le_trans (min_le_right _ _) (le_trans (hΔ_le ⟨k, hk_lt⟩) hhd)
  exact ⟨by linarith, by linarith⟩

private lemma exists_zigzag_on_Ioo {a b : ℝ} (hab : a < b)
    {Lt Ut : ℝ → ℝ}
    (hLt_cont : ContinuousOn Lt (Set.Icc a b))
    (hUt_cont : ContinuousOn Ut (Set.Icc a b))
    (hLt_mono : MonotoneOn Lt (Set.Icc a b))
    (hUt_mono : MonotoneOn Ut (Set.Icc a b))
    (hLt_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → Lt y - Lt x ≤ y - x)
    (hUt_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → Ut y - Ut x ≤ y - x)
    (hstrict : ∀ t ∈ Set.Ioo a b, Lt t < Ut t)
    (ha_eq : Lt a = Ut a) (hb_eq : Lt b = Ut b) :
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Set.Ioo a b ∧
      volume S = ENNReal.ofReal (Lt b - Lt a) ∧
      ∀ t ∈ Set.Ioo a b,
        Lt t ≤ Lt a + (volume (S ∩ Set.Iic t)).toReal ∧
        Lt a + (volume (S ∩ Set.Iic t)).toReal ≤ Ut t := by
  let F : ℝ → ℝ := fun t => (Lt t + Ut t) / 2
  let δ : ℝ → ℝ := fun t => (Ut t - Lt t) / 2
  have hF_cont : ContinuousOn F (Set.Icc a b) :=
    (hLt_cont.add hUt_cont).div_const 2
  have hδ_cont : ContinuousOn δ (Set.Icc a b) :=
    (hUt_cont.sub hLt_cont).div_const 2
  have hF_mono : MonotoneOn F (Set.Icc a b) := fun x hx y hy hxy => by
    dsimp only [F]; linarith [hLt_mono hx hy hxy, hUt_mono hx hy hxy]
  have hF_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → F y - F x ≤ y - x :=
    fun x hx y hy hxy => by
      dsimp only [F]; linarith [hLt_lip x hx y hy hxy, hUt_lip x hx y hy hxy]
  have hFa : F a = Lt a := by dsimp only [F]; linarith
  have hFb : F b = Lt b := by dsimp only [F]; linarith
  let m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp only [m]; linarith
  have hmb : m < b := by dsimp only [m]; linarith
  let p : ℕ → ℝ := fun n => b - (b - m) / (2 : ℝ) ^ n
  let q : ℕ → ℝ := fun n => a + (m - a) / (2 : ℝ) ^ n
  have hp0 : p 0 = m := by simp [p]
  have hq0 : q 0 = m := by simp [q]
  have hp_lt : ∀ n, p n < p (n + 1) := fun n => by
    dsimp only [p]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hbm : 0 < b - m := sub_pos.mpr hmb
    have h1 : (b - m) / (2 : ℝ) ^ (n + 1) < (b - m) / (2 : ℝ) ^ n := by
      rw [pow_succ, div_lt_div_iff₀ (by positivity) hpos]
      nlinarith
    linarith
  have hp_mem : ∀ n, p n ∈ Set.Ioo a b := fun n => by
    dsimp only [p]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hbm : 0 < b - m := sub_pos.mpr hmb
    have h1 : (b - m) / (2 : ℝ) ^ n ≤ b - m := div_le_self (le_of_lt hbm) hge1
    have h2 : 0 < (b - m) / (2 : ℝ) ^ n := div_pos hbm hpos
    exact ⟨by linarith, by linarith⟩
  have hq_lt : ∀ n, q (n + 1) < q n := fun n => by
    dsimp only [q]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hma : 0 < m - a := sub_pos.mpr ham
    have h1 : (m - a) / (2 : ℝ) ^ (n + 1) < (m - a) / (2 : ℝ) ^ n := by
      rw [pow_succ, div_lt_div_iff₀ (by positivity) hpos]
      nlinarith
    linarith
  have hq_mem : ∀ n, q n ∈ Set.Ioo a b := fun n => by
    dsimp only [q]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hma : 0 < m - a := sub_pos.mpr ham
    have h1 : (m - a) / (2 : ℝ) ^ n ≤ m - a := div_le_self (le_of_lt hma) hge1
    have h2 : 0 < (m - a) / (2 : ℝ) ^ n := div_pos hma hpos
    exact ⟨by linarith, by linarith⟩
  have hp_mono : Monotone p := monotone_nat_of_le_succ fun n => le_of_lt (hp_lt n)
  have hq_anti : Antitone q := antitone_nat_of_succ_le fun n => le_of_lt (hq_lt n)
  have hp_tend : Tendsto p atTop (𝓝 b) := by
    have hinv : Tendsto (fun n : ℕ => ((1 / 2 : ℝ)) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Tendsto (fun n : ℕ => b - (b - m) * ((1 / 2 : ℝ)) ^ n) atTop (𝓝 (b - (b - m) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
    simp only [mul_zero, sub_zero] at h2
    refine h2.congr fun n => ?_
    dsimp only [p]
    rw [one_div, inv_pow, div_eq_mul_inv]
  have hq_tend : Tendsto q atTop (𝓝 a) := by
    have hinv : Tendsto (fun n : ℕ => ((1 / 2 : ℝ)) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Tendsto (fun n : ℕ => a + (m - a) * ((1 / 2 : ℝ)) ^ n) atTop (𝓝 (a + (m - a) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    simp only [mul_zero, add_zero] at h2
    refine h2.congr fun n => ?_
    dsimp only [q]
    rw [one_div, inv_pow, div_eq_mul_inv]
  -- Positive lower bounds of δ on each dyadic shell
  have hdr_ex : ∀ n : ℕ, ∃ d > 0, ∀ t ∈ Set.Icc (p n) (p (n + 1)), d ≤ δ t := fun n => by
    have hsub : Set.Icc (p n) (p (n + 1)) ⊆ Set.Icc a b := fun t ht =>
      ⟨le_trans (le_of_lt (hp_mem n).1) ht.1, le_trans ht.2 (le_of_lt (hp_mem (n + 1)).2)⟩
    obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (le_of_lt (hp_lt n))) (hδ_cont.mono hsub)
    have ht0_oo : t0 ∈ Set.Ioo a b :=
      ⟨lt_of_lt_of_le (hp_mem n).1 ht0.1, lt_of_le_of_lt ht0.2 (hp_mem (n + 1)).2⟩
    exact ⟨δ t0, by dsimp only [δ]; linarith [hstrict t0 ht0_oo], fun t ht => hmin ht⟩
  have hdl_ex : ∀ n : ℕ, ∃ d > 0, ∀ t ∈ Set.Icc (q (n + 1)) (q n), d ≤ δ t := fun n => by
    have hsub : Set.Icc (q (n + 1)) (q n) ⊆ Set.Icc a b := fun t ht =>
      ⟨le_trans (le_of_lt (hq_mem (n + 1)).1) ht.1, le_trans ht.2 (le_of_lt (hq_mem n).2)⟩
    obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (le_of_lt (hq_lt n))) (hδ_cont.mono hsub)
    have ht0_oo : t0 ∈ Set.Ioo a b :=
      ⟨lt_of_lt_of_le (hq_mem (n + 1)).1 ht0.1, lt_of_le_of_lt ht0.2 (hq_mem n).2⟩
    exact ⟨δ t0, by dsimp only [δ]; linarith [hstrict t0 ht0_oo], fun t ht => hmin ht⟩
  -- Build zig-zag sets on each right and left shell
  have hSR_ex : ∀ n : ℕ, ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Set.Ico (p n) (p (n + 1)) ∧
      volume S = ENNReal.ofReal (F (p (n + 1)) - F (p n)) ∧
      ∀ t ∈ Set.Ico (p n) (p (n + 1)),
        F t - F (p n) ≤ (volume (S ∩ Set.Iic t)).toReal ∧
        (volume (S ∩ Set.Iic t)).toReal ≤ F t - F (p n) + (hdr_ex n).choose := fun n => by
    have hsub : Set.Icc (p n) (p (n + 1)) ⊆ Set.Icc a b := fun t ht =>
      ⟨le_trans (le_of_lt (hp_mem n).1) ht.1, le_trans ht.2 (le_of_lt (hp_mem (n + 1)).2)⟩
    exact zigzag_on_Ico (hp_lt n) (hF_mono.mono hsub)
      (fun x hx y hy => hF_lip x (hsub hx) y (hsub hy)) (hdr_ex n).choose_spec.1
  have hSL_ex : ∀ n : ℕ, ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Set.Ico (q (n + 1)) (q n) ∧
      volume S = ENNReal.ofReal (F (q n) - F (q (n + 1))) ∧
      ∀ t ∈ Set.Ico (q (n + 1)) (q n),
        F t - F (q (n + 1)) ≤ (volume (S ∩ Set.Iic t)).toReal ∧
        (volume (S ∩ Set.Iic t)).toReal ≤ F t - F (q (n + 1)) + (hdl_ex n).choose := fun n => by
    have hsub : Set.Icc (q (n + 1)) (q n) ⊆ Set.Icc a b := fun t ht =>
      ⟨le_trans (le_of_lt (hq_mem (n + 1)).1) ht.1, le_trans ht.2 (le_of_lt (hq_mem n).2)⟩
    exact zigzag_on_Ico (hq_lt n) (hF_mono.mono hsub)
      (fun x hx y hy => hF_lip x (hsub hx) y (hsub hy)) (hdl_ex n).choose_spec.1
  let SR : ℕ → Set ℝ := fun n => (hSR_ex n).choose
  let SL : ℕ → Set ℝ := fun n => (hSL_ex n).choose
  have hSR_m : ∀ n, MeasurableSet (SR n) := fun n => (hSR_ex n).choose_spec.1
  have hSR_sub : ∀ n, SR n ⊆ Set.Ico (p n) (p (n + 1)) := fun n => (hSR_ex n).choose_spec.2.1
  have hSR_vol : ∀ n, volume (SR n) = ENNReal.ofReal (F (p (n + 1)) - F (p n)) :=
    fun n => (hSR_ex n).choose_spec.2.2.1
  have hSR_est : ∀ n, ∀ t ∈ Set.Ico (p n) (p (n + 1)),
      F t - F (p n) ≤ (volume (SR n ∩ Set.Iic t)).toReal ∧
      (volume (SR n ∩ Set.Iic t)).toReal ≤ F t - F (p n) + (hdr_ex n).choose :=
    fun n => (hSR_ex n).choose_spec.2.2.2
  have hSL_m : ∀ n, MeasurableSet (SL n) := fun n => (hSL_ex n).choose_spec.1
  have hSL_sub : ∀ n, SL n ⊆ Set.Ico (q (n + 1)) (q n) := fun n => (hSL_ex n).choose_spec.2.1
  have hSL_vol : ∀ n, volume (SL n) = ENNReal.ofReal (F (q n) - F (q (n + 1))) :=
    fun n => (hSL_ex n).choose_spec.2.2.1
  have hSL_est : ∀ n, ∀ t ∈ Set.Ico (q (n + 1)) (q n),
      F t - F (q (n + 1)) ≤ (volume (SL n ∩ Set.Iic t)).toReal ∧
      (volume (SL n ∩ Set.Iic t)).toReal ≤ F t - F (q (n + 1)) + (hdl_ex n).choose :=
    fun n => (hSL_ex n).choose_spec.2.2.2
  have hSR_disj : Pairwise (Function.onFun Disjoint SR) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro y hyi hyj
    have hi := hSR_sub i hyi
    have hj := hSR_sub j hyj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : p (i + 1) ≤ p j := hp_mono hlt
      linarith [hi.2, hj.1]
    · have hle : p (j + 1) ≤ p i := hp_mono hgt
      linarith [hj.2, hi.1]
  have hSL_disj : Pairwise (Function.onFun Disjoint SL) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro y hyi hyj
    have hi := hSL_sub i hyi
    have hj := hSL_sub j hyj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : q j ≤ q (i + 1) := hq_anti hlt
      linarith [hj.2, hi.1]
    · have hle : q i ≤ q (j + 1) := hq_anti hgt
      linarith [hi.2, hj.1]
  have hLR_disj : Disjoint (⋃ n, SL n) (⋃ n, SR n) := by
    rw [Set.disjoint_left]
    intro y hyL hyR
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hyL
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyR
    have h1 : y < m := lt_of_lt_of_le (hSL_sub i hi).2 (hq0 ▸ hq_anti (Nat.zero_le i))
    have h2 : m ≤ y := le_trans (hp0 ▸ hp_mono (Nat.zero_le j)) (hSR_sub j hj).1
    linarith
  -- Telescoping ENNReal tsums
  have hF_p_tend : Tendsto (fun n => F (p n)) atTop (𝓝 (F b)) := by
    have h1 : Tendsto p atTop (𝓝[Set.Icc a b] b) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_tend
        (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hp_mem n))
    exact (hF_cont b ⟨le_of_lt hab, le_rfl⟩).tendsto.comp h1
  have hF_q_tend : Tendsto (fun n => F (q n)) atTop (𝓝 (F a)) := by
    have h1 : Tendsto q atTop (𝓝[Set.Icc a b] a) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tend
        (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hq_mem n))
    exact (hF_cont a ⟨le_rfl, le_of_lt hab⟩).tendsto.comp h1
  have hSR_tsum : ∑' n, volume (SR n) = ENNReal.ofReal (F b - F m) := by
    simp_rw [hSR_vol]
    refine HasSum.tsum_eq ?_
    rw [ENNReal.hasSum_iff_tendsto_nat]
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, ENNReal.ofReal (F (p (n + 1)) - F (p n)) =
        ENNReal.ofReal (F (p N) - F m) := fun N => by
      rw [← ENNReal.ofReal_sum_of_nonneg fun n _ =>
        sub_nonneg.mpr (hF_mono (Set.Ioo_subset_Icc_self (hp_mem n))
          (Set.Ioo_subset_Icc_self (hp_mem (n + 1))) (le_of_lt (hp_lt n)))]
      rw [Finset.sum_range_sub (fun n => F (p n)) N, hp0]
    simp_rw [hpart]
    exact ENNReal.tendsto_ofReal (hF_p_tend.sub_const (F m))
  have hSL_tail_tsum : ∀ k : ℕ, ∑' n, volume (SL (k + n)) = ENNReal.ofReal (F (q k) - F a) := by
    intro k
    simp_rw [hSL_vol]
    refine HasSum.tsum_eq ?_
    rw [ENNReal.hasSum_iff_tendsto_nat]
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N,
        ENNReal.ofReal (F (q (k + n)) - F (q (k + n + 1))) =
        ENNReal.ofReal (F (q k) - F (q (k + N))) := fun N => by
      rw [← ENNReal.ofReal_sum_of_nonneg fun n _ =>
        sub_nonneg.mpr (hF_mono (Set.Ioo_subset_Icc_self (hq_mem (k + n + 1)))
          (Set.Ioo_subset_Icc_self (hq_mem (k + n))) (le_of_lt (hq_lt (k + n))))]
      congr 1
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have heq : k + (N + 1) = k + N + 1 := by omega
        rw [heq]
        ring
    simp_rw [hpart]
    have hshift : Tendsto (fun N => F (q (k + N))) atTop (𝓝 (F a)) :=
      (hF_q_tend.comp (tendsto_add_atTop_nat k)).congr fun N => by
        simp only [Function.comp_apply, add_comm]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.sub hshift)
  have hSL_tsum : ∑' n, volume (SL n) = ENNReal.ofReal (F m - F a) := by
    have h0 := hSL_tail_tsum 0
    simp only [zero_add, hq0] at h0
    exact h0
  let S : Set ℝ := (⋃ n, SL n) ∪ (⋃ n, SR n)
  have hSm : MeasurableSet S :=
    (MeasurableSet.iUnion hSL_m).union (MeasurableSet.iUnion hSR_m)
  have hSsub : S ⊆ Set.Ioo a b := by
    intro y hy
    rcases hy with hyL | hyR
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hyL
      have h1 := hSL_sub n hn
      exact ⟨lt_of_lt_of_le (hq_mem (n + 1)).1 h1.1, lt_trans h1.2 (hq_mem n).2⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hyR
      have h1 := hSR_sub n hn
      exact ⟨lt_of_lt_of_le (hp_mem n).1 h1.1, lt_trans h1.2 (hp_mem (n + 1)).2⟩
  have hSvol : volume S = ENNReal.ofReal (Lt b - Lt a) := by
    rw [measure_union hLR_disj (MeasurableSet.iUnion hSR_m),
      measure_iUnion hSL_disj hSL_m, measure_iUnion hSR_disj hSR_m,
      hSL_tsum, hSR_tsum, ← ENNReal.ofReal_add
        (sub_nonneg.mpr (hF_mono ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt ham, le_of_lt hmb⟩ (le_of_lt ham)))
        (sub_nonneg.mpr (hF_mono ⟨le_of_lt ham, le_of_lt hmb⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_lt hmb)))]
    congr 1
    rw [hFa, hFb]
    ring
  refine ⟨S, hSm, hSsub, hSvol, ?_⟩
  intro t ht
  by_cases htm : t < m
  · -- Left half: find k such that t ∈ [q (k + 1), q k)
    have hex : ∃ n : ℕ, q n ≤ t := by
      have hev : ∀ᶠ n in atTop, q n < t := hq_tend.eventually (Iio_mem_nhds ht.1)
      obtain ⟨n, hn⟩ := hev.exists
      exact ⟨n, le_of_lt hn⟩
    let k1 : ℕ := Nat.find hex
    have hk1_le : q k1 ≤ t := Nat.find_spec hex
    have hk1_pos : 0 < k1 := by
      by_contra h0
      have hk0 : k1 = 0 := by omega
      rw [hk0, hq0] at hk1_le
      linarith
    let k : ℕ := k1 - 1
    have hk_succ : k + 1 = k1 := by omega
    have hqk1_le : q (k + 1) ≤ t := hk_succ ▸ hk1_le
    have ht_lt_qk : t < q k := by
      have hlt : k < k1 := by omega
      exact lt_of_not_ge (Nat.find_min hex hlt)
    have hsplit_t : S ∩ Set.Iic t = (⋃ n : ℕ, SL (k + 1 + n)) ∪ (SL k ∩ Set.Iic t) := by
      ext y
      simp only [S, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · rintro ⟨(⟨n, hn⟩ | ⟨n, hn⟩), hyt⟩
        · by_cases hnk : n ≤ k
          · rcases eq_or_lt_of_le hnk with rfl | hlt
            · exact Or.inr ⟨hn, hyt⟩
            · exfalso
              have h1 := (hSL_sub n hn).1
              have h2 : q k ≤ q (n + 1) := hq_anti (Nat.succ_le_of_lt hlt)
              linarith
          · exact Or.inl ⟨n - (k + 1), by
              have : k + 1 + (n - (k + 1)) = n := by omega
              rw [this]; exact hn⟩
        · exfalso
          have h1 := (hSR_sub n hn).1
          have h2 : m ≤ p n := hp0 ▸ hp_mono (Nat.zero_le n)
          linarith
      · rintro (⟨n, hn⟩ | ⟨hn, hyt⟩)
        · refine ⟨Or.inl ⟨k + 1 + n, hn⟩, ?_⟩
          have h1 := (hSL_sub (k + 1 + n) hn).2
          have h2 : q (k + 1 + n) ≤ q (k + 1) := hq_anti (Nat.le_add_right _ _)
          linarith
        · exact ⟨Or.inl ⟨k, hn⟩, hyt⟩
    have hdisj_t : Disjoint (⋃ n : ℕ, SL (k + 1 + n)) (SL k ∩ Set.Iic t) := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy1
      exact Set.disjoint_left.mp (hSL_disj (by omega : k + 1 + n ≠ k)) hn hy2.1
    have hdisj_tail : Pairwise (Function.onFun Disjoint fun n : ℕ => SL (k + 1 + n)) :=
      fun i j hij => hSL_disj (by omega)
    have hvol_t : volume (S ∩ Set.Iic t) =
        ENNReal.ofReal (F (q (k + 1)) - F a) + volume (SL k ∩ Set.Iic t) := by
      rw [hsplit_t, measure_union hdisj_t ((hSL_m k).inter measurableSet_Iic),
        measure_iUnion hdisj_tail (fun n => hSL_m (k + 1 + n)), hSL_tail_tsum (k + 1)]
    have hfin_k : volume (SL k ∩ Set.Iic t) ≠ ⊤ :=
      ne_top_of_le_ne_top (b := volume (SL k))
        (by rw [hSL_vol k]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.inter_subset_left)
    have hreal_t : (volume (S ∩ Set.Iic t)).toReal =
        (F (q (k + 1)) - F a) + (volume (SL k ∩ Set.Iic t)).toReal := by
      rw [hvol_t, ENNReal.toReal_add ENNReal.ofReal_ne_top hfin_k,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (hF_mono ⟨le_rfl, le_of_lt hab⟩
          (Set.Ioo_subset_Icc_self (hq_mem (k + 1))) (le_of_lt (hq_mem (k + 1)).1)))]
    have hest := hSL_est k t ⟨hqk1_le, ht_lt_qk⟩
    have hdl_le : (hdl_ex k).choose ≤ δ t :=
      (hdl_ex k).choose_spec.2 t ⟨hqk1_le, le_of_lt ht_lt_qk⟩
    have hLt_eq : Lt t = F t - δ t := by dsimp only [F, δ]; ring
    have hUt_eq : Ut t = F t + δ t := by dsimp only [F, δ]; ring
    have hδ_pos : 0 < δ t := by dsimp only [δ]; linarith [hstrict t ht]
    rw [hreal_t]
    exact ⟨by linarith, by linarith⟩
  · -- Right half: m ≤ t < b, find k such that t ∈ [p k, p (k + 1))
    push Not at htm
    have hex : ∃ n : ℕ, t < p n := by
      have hev : ∀ᶠ n in atTop, t < p n := hp_tend.eventually (Ioi_mem_nhds ht.2)
      exact hev.exists
    let k1 : ℕ := Nat.find hex
    have hk1_gt : t < p k1 := Nat.find_spec hex
    have hk1_pos : 0 < k1 := by
      by_contra h0
      have hk0 : k1 = 0 := by omega
      rw [hk0, hp0] at hk1_gt
      linarith
    let k : ℕ := k1 - 1
    have hk_succ : k + 1 = k1 := by omega
    have ht_lt_pk1 : t < p (k + 1) := hk_succ ▸ hk1_gt
    have hpk_le : p k ≤ t := by
      have hlt : k < k1 := by omega
      exact le_of_not_gt (Nat.find_min hex hlt)
    have hsplit_t : S ∩ Set.Iic t =
        (⋃ n : ℕ, SL n) ∪ (⋃ n ∈ Finset.range k, SR n) ∪ (SR k ∩ Set.Iic t) := by
      ext y
      simp only [S, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, Set.mem_Iic,
        Finset.mem_range]
      constructor
      · rintro ⟨(⟨n, hn⟩ | ⟨n, hn⟩), hyt⟩
        · exact Or.inl (Or.inl ⟨n, hn⟩)
        · by_cases hnk : n < k
          · exact Or.inl (Or.inr ⟨n, hnk, hn⟩)
          · rcases eq_or_lt_of_le (le_of_not_gt hnk) with rfl | hgt
            · exact Or.inr ⟨hn, hyt⟩
            · exfalso
              have h1 := (hSR_sub n hn).1
              have h2 : p (k + 1) ≤ p n := hp_mono (Nat.succ_le_of_lt hgt)
              linarith
      · rintro ((⟨n, hn⟩ | ⟨n, hnk, hn⟩) | ⟨hn, hyt⟩)
        · refine ⟨Or.inl ⟨n, hn⟩, ?_⟩
          have h1 := (hSL_sub n hn).2
          have h2 : q n ≤ m := hq0 ▸ hq_anti (Nat.zero_le n)
          linarith
        · refine ⟨Or.inr ⟨n, hn⟩, ?_⟩
          have h1 := (hSR_sub n hn).2
          have h2 : p (n + 1) ≤ p k := hp_mono (Nat.succ_le_of_lt hnk)
          linarith
        · exact ⟨Or.inr ⟨k, hn⟩, hyt⟩
    have hdisj1 : Disjoint (⋃ n : ℕ, SL n) (⋃ n ∈ Finset.range k, SR n) :=
      hLR_disj.mono_right (Set.iUnion₂_subset fun n _ => Set.subset_iUnion SR n)
    have hdisj2 : Disjoint ((⋃ n : ℕ, SL n) ∪ (⋃ n ∈ Finset.range k, SR n)) (SR k ∩ Set.Iic t) := by
      rw [Set.disjoint_union_left]
      refine ⟨hLR_disj.mono_right (Set.inter_subset_left.trans (Set.subset_iUnion SR k)), ?_⟩
      rw [Set.disjoint_left]
      intro y hy1 hy2
      simp only [Set.mem_iUnion, Finset.mem_range] at hy1
      obtain ⟨n, hnk, hn⟩ := hy1
      exact Set.disjoint_left.mp (hSR_disj (by omega : n ≠ k)) hn hy2.1
    have hSR_fin : volume (⋃ n ∈ Finset.range k, SR n) = ENNReal.ofReal (F (p k) - F m) := by
      rw [measure_biUnion_finset (fun i _ j _ hij => hSR_disj hij) (fun n _ => hSR_m n)]
      simp_rw [hSR_vol]
      rw [← ENNReal.ofReal_sum_of_nonneg fun n _ =>
        sub_nonneg.mpr (hF_mono (Set.Ioo_subset_Icc_self (hp_mem n))
          (Set.Ioo_subset_Icc_self (hp_mem (n + 1))) (le_of_lt (hp_lt n)))]
      rw [Finset.sum_range_sub (fun n => F (p n)) k, hp0]
    have hvol_t : volume (S ∩ Set.Iic t) =
        ENNReal.ofReal (F m - F a) + ENNReal.ofReal (F (p k) - F m) +
          volume (SR k ∩ Set.Iic t) := by
      rw [hsplit_t, measure_union hdisj2 ((hSR_m k).inter measurableSet_Iic),
        measure_union hdisj1 (Finset.measurableSet_biUnion _ fun n _ => hSR_m n),
        measure_iUnion hSL_disj hSL_m, hSL_tsum, hSR_fin]
    have hfin_k : volume (SR k ∩ Set.Iic t) ≠ ⊤ :=
      ne_top_of_le_ne_top (b := volume (SR k))
        (by rw [hSR_vol k]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.inter_subset_left)
    have hreal_t : (volume (S ∩ Set.Iic t)).toReal =
        (F (p k) - F a) + (volume (SR k ∩ Set.Iic t)).toReal := by
      rw [hvol_t, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hfin_k,
        ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (hF_mono ⟨le_rfl, le_of_lt hab⟩
          ⟨le_of_lt ham, le_of_lt hmb⟩ (le_of_lt ham))),
        ENNReal.toReal_ofReal (sub_nonneg.mpr (hF_mono ⟨le_of_lt ham, le_of_lt hmb⟩
          (Set.Ioo_subset_Icc_self (hp_mem k)) (hp0 ▸ hp_mono (Nat.zero_le k))))]
      ring
    have hest := hSR_est k t ⟨hpk_le, ht_lt_pk1⟩
    have hdr_le : (hdr_ex k).choose ≤ δ t :=
      (hdr_ex k).choose_spec.2 t ⟨hpk_le, le_of_lt ht_lt_pk1⟩
    have hLt_eq : Lt t = F t - δ t := by dsimp only [F, δ]; ring
    have hUt_eq : Ut t = F t + δ t := by dsimp only [F, δ]; ring
    have hδ_pos : 0 < δ t := by dsimp only [δ]; linarith [hstrict t ht]
    rw [hreal_t]
    exact ⟨by linarith, by linarith⟩

/-- Given 1-Lipschitz nondecreasing envelopes `Lt ≤ Ut` on `[0, 1]` whose exception set
outside `Wlt ∪ W0 ∪ W1` is countable, constructs a measurable `A ⊆ (0, 1)` of measure `M`
with `Lt ≤ setCDF A ≤ Ut` on `[0, 1]`. -/
private lemma indicator_set_of_envelopes {M : ℝ} {Lt Ut : ℝ → ℝ}
    (hLt_mono : MonotoneOn Lt (Set.Icc (0 : ℝ) 1))
    (hUt_mono : MonotoneOn Ut (Set.Icc (0 : ℝ) 1))
    (hLt_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x ≤ y → Lt y - Lt x ≤ y - x)
    (hUt_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x ≤ y → Ut y - Ut x ≤ y - x)
    (hLt_cont : ContinuousOn Lt (Set.Icc (0 : ℝ) 1))
    (hUt_cont : ContinuousOn Ut (Set.Icc (0 : ℝ) 1))
    (hLt_le_Ut : ∀ t ∈ Set.Icc (0 : ℝ) 1, Lt t ≤ Ut t)
    (hLt0 : Lt 0 = 0) (hUt0 : Ut 0 = 0) (hLt1 : Lt 1 = M) (hUt1 : Ut 1 = M)
    (hK_count : (Set.Icc (0 : ℝ) 1 \
      ({t ∈ Set.Ioo (0 : ℝ) 1 | Lt t < Ut t} ∪
       {t ∈ Set.Ioo (0 : ℝ) 1 |
         ∃ ε > 0, ∀ x ∈ Set.Ioo (t - ε) (t + ε) ∩ Set.Ioo (0 : ℝ) 1, Lt x = Lt t} ∪
       {t ∈ Set.Ioo (0 : ℝ) 1 |
         ∃ ε > 0, ∀ x ∈ Set.Ioo (t - ε) (t + ε) ∩ Set.Ioo (0 : ℝ) 1,
           Lt x - x = Lt t - t})).Countable) :
    ∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ Set.Ioo (0 : ℝ) 1 ∧ (lam A).toReal = M ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Lt t ≤ setCDF A t ∧ setCDF A t ≤ Ut t := by
  classical
  let E : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | Lt t = Ut t}
  let Wlt : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 | Lt t < Ut t}
  let W0 : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 |
    ∃ ε > 0, ∀ x ∈ Set.Ioo (t - ε) (t + ε) ∩ Set.Ioo (0 : ℝ) 1, Lt x = Lt t}
  let W1 : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 |
    ∃ ε > 0, ∀ x ∈ Set.Ioo (t - ε) (t + ε) ∩ Set.Ioo (0 : ℝ) 1, Lt x - x = Lt t - t}
  let W : Set ℝ := Wlt ∪ W0 ∪ W1
  have h0E : (0 : ℝ) ∈ E := ⟨⟨le_rfl, zero_le_one⟩, by rw [hLt0, hUt0]⟩
  have h1E : (1 : ℝ) ∈ E := ⟨⟨zero_le_one, le_rfl⟩, by rw [hLt1, hUt1]⟩
  have hE_closed : IsClosed E := by
    have hcont_sub : ContinuousOn (fun t => Ut t - Lt t) (Set.Icc (0 : ℝ) 1) :=
      hUt_cont.sub hLt_cont
    have hpre : E = Set.Icc (0 : ℝ) 1 ∩ (fun t => Ut t - Lt t) ⁻¹' {0} := by
      ext t
      simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_singleton_iff, sub_eq_zero]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
    rw [hpre]
    exact hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hW1_open : IsOpen W1 := by
    rw [Metric.isOpen_iff]
    intro t ht
    obtain ⟨ht_oo, ε, hε, hconst⟩ := ht
    let δ := min ε (min t (1 - t))
    have hδ : 0 < δ := lt_min hε (lt_min ht_oo.1 (sub_pos.mpr ht_oo.2))
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hy_oo : y ∈ Set.Ioo (0 : ℝ) 1 := by
      have h1 := abs_lt.mp hy
      have : δ ≤ t := le_trans (min_le_right _ _) (min_le_left _ _)
      have : δ ≤ 1 - t := le_trans (min_le_right _ _) (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hy_in : y ∈ Set.Ioo (t - ε) (t + ε) ∩ Set.Ioo (0 : ℝ) 1 := by
      have h1 := abs_lt.mp hy
      have : δ ≤ ε := min_le_left _ _
      exact ⟨⟨by linarith, by linarith⟩, hy_oo⟩
    have hη : 0 < δ - |y - t| := sub_pos.mpr hy
    refine ⟨hy_oo, δ - |y - t|, hη, fun x hx => ?_⟩
    have hx_in : x ∈ Set.Ioo (t - ε) (t + ε) ∩ Set.Ioo (0 : ℝ) 1 := by
      have hδε : δ ≤ ε := min_le_left _ _
      have habs1 : -|y - t| ≤ y - t := neg_abs_le (y - t)
      have habs2 : y - t ≤ |y - t| := le_abs_self (y - t)
      exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩
    rw [hconst x hx_in, hconst y hy_in]
  have hW0_W1_disj : Disjoint W0 W1 := by
    rw [Set.disjoint_left]
    intro t ht0 ht1
    obtain ⟨ht_oo, ε0, hε0, h0⟩ := ht0
    obtain ⟨_, ε1, hε1, h1⟩ := ht1
    let δ := min (min ε0 ε1) (min t (1 - t)) / 2
    have hδ : 0 < δ := by
      have : 0 < min (min ε0 ε1) (min t (1 - t)) :=
        lt_min (lt_min hε0 hε1) (lt_min ht_oo.1 (sub_pos.mpr ht_oo.2))
      dsimp only [δ]; linarith
    have hx_oo : t + δ ∈ Set.Ioo (0 : ℝ) 1 := by
      have : 2 * δ ≤ 1 - t := by
        have := le_trans (min_le_right (min ε0 ε1) (min t (1 - t))) (min_le_right t (1 - t))
        dsimp only [δ]; linarith
      exact ⟨by linarith [ht_oo.1], by linarith⟩
    have hLt_eq : Lt (t + δ) = Lt t := h0 (t + δ) ⟨⟨by linarith, by
      have := le_trans (min_le_left (min ε0 ε1) (min t (1 - t))) (min_le_left ε0 ε1)
      dsimp only [δ]; linarith⟩, hx_oo⟩
    have hg_eq : Lt (t + δ) - (t + δ) = Lt t - t := h1 (t + δ) ⟨⟨by linarith, by
      have := le_trans (min_le_left (min ε0 ε1) (min t (1 - t))) (min_le_right ε0 ε1)
      dsimp only [δ]; linarith⟩, hx_oo⟩
    linarith
  let compL : ℝ → ℝ := fun t => sSup (E ∩ Set.Iic t)
  let compR : ℝ → ℝ := fun t => sInf (E ∩ Set.Ici t)
  have hcomp_props : ∀ t ∈ Wlt,
      compL t ∈ E ∧ compR t ∈ E ∧ compL t < t ∧ t < compR t ∧
      Set.Ioo (compL t) (compR t) ⊆ Wlt := by
    intro t htW
    have hneL : (E ∩ Set.Iic t).Nonempty := ⟨0, h0E, le_of_lt htW.1.1⟩
    have hbddL : BddAbove (E ∩ Set.Iic t) := ⟨t, fun _ hx => hx.2⟩
    have hneR : (E ∩ Set.Ici t).Nonempty := ⟨1, h1E, le_of_lt htW.1.2⟩
    have hbddR : BddBelow (E ∩ Set.Ici t) := ⟨t, fun _ hx => hx.2⟩
    have ha_mem : compL t ∈ E ∩ Set.Iic t :=
      (hE_closed.inter isClosed_Iic).csSup_mem hneL hbddL
    have hb_mem : compR t ∈ E ∩ Set.Ici t :=
      (hE_closed.inter isClosed_Ici).csInf_mem hneR hbddR
    have ha_lt : compL t < t := lt_of_le_of_ne ha_mem.2 fun heq => by
      have : t ∈ E := heq ▸ ha_mem.1
      exact ne_of_lt htW.2 this.2
    have hb_gt : t < compR t := lt_of_le_of_ne hb_mem.2 fun heq => by
      have : t ∈ E := heq.symm ▸ hb_mem.1
      exact ne_of_lt htW.2 this.2
    have hsub : Set.Ioo (compL t) (compR t) ⊆ Wlt := by
      intro x hx
      have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_lt ha_mem.1.1.1 hx.1, lt_of_lt_of_le hx.2 hb_mem.1.1.2⟩
      refine ⟨hx01, lt_of_le_of_ne (hLt_le_Ut x (Set.Ioo_subset_Icc_self hx01)) ?_⟩
      intro heq_x
      have hxE : x ∈ E := ⟨Set.Ioo_subset_Icc_self hx01, heq_x⟩
      rcases le_total x t with hxt | htx
      · exact not_lt_of_ge (le_csSup hbddL ⟨hxE, hxt⟩) hx.1
      · exact not_lt_of_ge (csInf_le hbddR ⟨hxE, htx⟩) hx.2
    exact ⟨ha_mem.1, hb_mem.1, ha_lt, hb_gt, hsub⟩
  let C : Set (ℝ × ℝ) := (fun t => (compL t, compR t)) '' Wlt
  have hC_props : ∀ p ∈ C, p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 < p.2 ∧ Set.Ioo p.1 p.2 ⊆ Wlt := by
    rintro _ ⟨t, htW, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hcomp_props t htW
    exact ⟨h1, h2, lt_trans h3 h4, h5⟩
  have hC_same : ∀ p ∈ C, ∀ x ∈ Set.Ioo p.1 p.2, compL x = p.1 ∧ compR x = p.2 := by
    intro p hp x hx
    obtain ⟨hp1E, hp2E, _, hsub⟩ := hC_props p hp
    have hbddL : BddAbove (E ∩ Set.Iic x) := ⟨x, fun _ h => h.2⟩
    have hneL : (E ∩ Set.Iic x).Nonempty := ⟨p.1, hp1E, le_of_lt hx.1⟩
    have hbddR : BddBelow (E ∩ Set.Ici x) := ⟨x, fun _ h => h.2⟩
    have hneR : (E ∩ Set.Ici x).Nonempty := ⟨p.2, hp2E, le_of_lt hx.2⟩
    have hL : compL x = p.1 := by
      refine le_antisymm (csSup_le hneL fun e he => ?_) (le_csSup hbddL ⟨hp1E, le_of_lt hx.1⟩)
      by_contra hgt
      push Not at hgt
      have he_oo : e ∈ Set.Ioo p.1 p.2 := ⟨hgt, lt_of_le_of_lt he.2 hx.2⟩
      exact ne_of_lt (hsub he_oo).2 he.1.2
    have hR : compR x = p.2 := by
      refine le_antisymm (csInf_le hbddR ⟨hp2E, le_of_lt hx.2⟩) (le_csInf hneR fun e he => ?_)
      by_contra hlt
      push Not at hlt
      have he_oo : e ∈ Set.Ioo p.1 p.2 := ⟨lt_of_lt_of_le hx.1 he.2, hlt⟩
      exact ne_of_lt (hsub he_oo).2 he.1.2
    exact ⟨hL, hR⟩
  have hC_disj : C.Pairwise fun p1 p2 => Disjoint (Set.Ioo p1.1 p1.2) (Set.Ioo p2.1 p2.2) := by
    intro p1 hp1 p2 hp2 hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 := hC_same p1 hp1 x hx1
    have h2 := hC_same p2 hp2 x hx2
    exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  have hC_count : C.Countable := by
    have hq : ∀ p : C, ∃ q : ℚ, p.1.1 < (q : ℝ) ∧ (q : ℝ) < p.1.2 := fun p =>
      exists_rat_btwn (hC_props p.1 p.2).2.2.1
    let f : C → ℚ := fun p => (hq p).choose
    have hf_inj : Function.Injective f := by
      intro p1 p2 heq
      by_contra hne
      have h1 := (hq p1).choose_spec
      have h2 := (hq p2).choose_spec
      have hqeq : (f p1 : ℝ) = (f p2 : ℝ) := congrArg Rat.cast heq
      exact Set.disjoint_left.mp (hC_disj p1.2 p2.2 (fun h => hne (Subtype.ext h)))
        ⟨h1.1, h1.2⟩ ⟨hqeq ▸ h2.1, hqeq ▸ h2.2⟩
    have : Countable C := hf_inj.countable
    exact Set.countable_coe_iff.mp this
  have hAcomp_ex : ∀ p : C, ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Set.Ioo p.1.1 p.1.2 ∧
      volume S = ENNReal.ofReal (Lt p.1.2 - Lt p.1.1) ∧
      ∀ t ∈ Set.Ioo p.1.1 p.1.2,
        Lt t ≤ Lt p.1.1 + (volume (S ∩ Set.Iic t)).toReal ∧
        Lt p.1.1 + (volume (S ∩ Set.Iic t)).toReal ≤ Ut t := fun p => by
    obtain ⟨hp1E, hp2E, hlt, hsubW⟩ := hC_props p.1 p.2
    have hsubIcc : Set.Icc p.1.1 p.1.2 ⊆ Set.Icc (0 : ℝ) 1 :=
      fun x hx => ⟨le_trans hp1E.1.1 hx.1, le_trans hx.2 hp2E.1.2⟩
    exact exists_zigzag_on_Ioo hlt (hLt_cont.mono hsubIcc) (hUt_cont.mono hsubIcc)
      (hLt_mono.mono hsubIcc) (hUt_mono.mono hsubIcc)
      (fun x hx y hy => hLt_lip x (hsubIcc hx) y (hsubIcc hy))
      (fun x hx y hy => hUt_lip x (hsubIcc hx) y (hsubIcc hy))
      (fun t ht => (hsubW ht).2) hp1E.2 hp2E.2
  let Acomp : C → Set ℝ := fun p => (hAcomp_ex p).choose
  have hAcomp_m : ∀ p : C, MeasurableSet (Acomp p) := fun p => (hAcomp_ex p).choose_spec.1
  have hAcomp_sub : ∀ p : C, Acomp p ⊆ Set.Ioo p.1.1 p.1.2 := fun p => (hAcomp_ex p).choose_spec.2.1
  have hAcomp_vol : ∀ p : C, volume (Acomp p) = ENNReal.ofReal (Lt p.1.2 - Lt p.1.1) :=
    fun p => (hAcomp_ex p).choose_spec.2.2.1
  have hAcomp_est : ∀ p : C, ∀ t ∈ Set.Ioo p.1.1 p.1.2,
      Lt t ≤ Lt p.1.1 + (volume (Acomp p ∩ Set.Iic t)).toReal ∧
      Lt p.1.1 + (volume (Acomp p ∩ Set.Iic t)).toReal ≤ Ut t :=
    fun p => (hAcomp_ex p).choose_spec.2.2.2
  have : Countable C := Set.countable_coe_iff.mpr hC_count
  let A : Set ℝ := (W1 ∩ E) ∪ ⋃ p : C, Acomp p
  have hAm : MeasurableSet A :=
    (hW1_open.measurableSet.inter hE_closed.measurableSet).union (MeasurableSet.iUnion hAcomp_m)
  have hAsub : A ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    rcases hx with ⟨hxW1, _⟩ | hxU
    · exact hxW1.1
    · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hxU
      exact ((hC_props p.1 p.2).2.2.2 (hAcomp_sub p hp)).1
  have hAcomp_disj : Pairwise (Function.onFun Disjoint Acomp) := fun p1 p2 hne =>
    (hC_disj p1.2 p2.2 (fun h => hne (Subtype.ext h))).mono (hAcomp_sub p1) (hAcomp_sub p2)
  let G : ℝ → ℝ := setCDF A
  have hG_sub_vol : ∀ x y : ℝ, x ≤ y →
      G y - G x = (volume (A ∩ Set.Ioo x y)).toReal := by
    intro x y hxy
    rw [setCDF_sub_eq hAm hxy,
      lam_eq_volume_of_subset (hAm.inter measurableSet_Ioc)
        (Set.inter_subset_left.trans hAsub)]
    have hdiff : A ∩ Set.Ioc x y = (A ∩ Set.Ioo x y) ∪ (A ∩ ({y} ∩ Set.Ioc x y)) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
      constructor
      · rintro ⟨htA, hxt, hty⟩
        rcases eq_or_lt_of_le hty with rfl | hlt
        · exact Or.inr ⟨htA, rfl, hxt, le_rfl⟩
        · exact Or.inl ⟨htA, hxt, hlt⟩
      · rintro (⟨htA, hxt, hty⟩ | ⟨htA, rfl, hxt, hty⟩)
        · exact ⟨htA, hxt, le_of_lt hty⟩
        · exact ⟨htA, hxt, hty⟩
    have hnull : volume (A ∩ ({y} ∩ Set.Ioc x y)) = 0 := by
      refine le_antisymm ?_ zero_le
      calc volume (A ∩ ({y} ∩ Set.Ioc x y)) ≤ volume {y} :=
            measure_mono (Set.inter_subset_right.trans Set.inter_subset_left)
        _ = 0 := Real.volume_singleton
    have hvol_eq : volume (A ∩ Set.Ioc x y) = volume (A ∩ Set.Ioo x y) := by
      refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self))
      rw [hdiff]
      calc volume ((A ∩ Set.Ioo x y) ∪ (A ∩ ({y} ∩ Set.Ioc x y)))
          ≤ volume (A ∩ Set.Ioo x y) + volume (A ∩ ({y} ∩ Set.Ioc x y)) := measure_union_le _ _
        _ = volume (A ∩ Set.Ioo x y) := by rw [hnull, add_zero]
    rw [hvol_eq]
  have hG_comp : ∀ p : C, G p.1.2 - G p.1.1 = Lt p.1.2 - Lt p.1.1 := by
    intro p
    obtain ⟨hp1E, hp2E, hlt, hsubW⟩ := hC_props p.1 p.2
    rw [hG_sub_vol p.1.1 p.1.2 (le_of_lt hlt)]
    have heq : A ∩ Set.Ioo p.1.1 p.1.2 = Acomp p := by
      ext x
      simp only [A, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro ⟨⟨_, hxE⟩ | ⟨q, hq⟩, hx_oo⟩
        · exfalso; exact ne_of_lt (hsubW hx_oo).2 hxE.2
        · have hqp : q = p := by
            by_contra hne
            exact Set.disjoint_left.mp (hC_disj q.2 p.2 (fun h => hne (Subtype.ext h)))
              (hAcomp_sub q hq) hx_oo
          exact hqp ▸ hq
      · intro hx
        exact ⟨Or.inr ⟨p, hx⟩, hAcomp_sub p hx⟩
    rw [heq, hAcomp_vol p,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hLt_mono hp1E.1 hp2E.1 (le_of_lt hlt)))]
  let D : ℝ → ℝ := fun t => G t - Lt t
  let H : ℝ → ℝ := fun t => if t ∈ E then D t else D (compL t)
  have hD_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x ≤ y →
      |D y - D x| ≤ y - x := by
    intro x hx y hy hxy
    have hG1 : 0 ≤ G y - G x := sub_nonneg.mpr (setCDF_mono hAm hxy)
    have hG2 : G y - G x ≤ y - x := setCDF_lip hAm hxy
    have hL1 : 0 ≤ Lt y - Lt x := sub_nonneg.mpr (hLt_mono hx hy hxy)
    have hL2 : Lt y - Lt x ≤ y - x := hLt_lip x hx y hy hxy
    dsimp only [D]
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hD_comp : ∀ t ∈ Wlt, D (compL t) = D (compR t) := fun t htW => by
    have hp : (compL t, compR t) ∈ C := ⟨t, htW, rfl⟩
    have hG := hG_comp ⟨(compL t, compR t), hp⟩
    dsimp only [D]
    linarith
  have hH_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x ≤ y →
      |H y - H x| ≤ y - x := by
    intro x hx y hy hxy
    by_cases hexE : (E ∩ Set.Icc x y).Nonempty
    · obtain ⟨e, heE, he_xy⟩ := hexE
      let x' : ℝ := if x ∈ E then x else compR x
      let y' : ℝ := if y ∈ E then y else compL y
      have hx'E : x' ∈ E := by
        dsimp only [x']; split_ifs with hxE
        · exact hxE
        · have hxW : x ∈ Wlt := by
            have hx0 : 0 < x := lt_of_le_of_ne hx.1 (fun h => hxE (h ▸ h0E))
            have hx1 : x < 1 := lt_of_le_of_ne hx.2 (fun h => hxE (h.symm ▸ h1E))
            exact ⟨⟨hx0, hx1⟩, lt_of_le_of_ne (hLt_le_Ut x hx) (fun h => hxE ⟨hx, h⟩)⟩
          exact (hcomp_props x hxW).2.1
      have hy'E : y' ∈ E := by
        dsimp only [y']; split_ifs with hyE
        · exact hyE
        · have hyW : y ∈ Wlt := by
            have hy0 : 0 < y := lt_of_le_of_ne hy.1 (fun h => hyE (h ▸ h0E))
            have hy1 : y < 1 := lt_of_le_of_ne hy.2 (fun h => hyE (h.symm ▸ h1E))
            exact ⟨⟨hy0, hy1⟩, lt_of_le_of_ne (hLt_le_Ut y hy) (fun h => hyE ⟨hy, h⟩)⟩
          exact (hcomp_props y hyW).1
      have hHx : H x = D x' := by
        dsimp only [H, x']; split_ifs with hxE
        · rfl
        · have hxW : x ∈ Wlt := by
            have hx0 : 0 < x := lt_of_le_of_ne hx.1 (fun h => hxE (h ▸ h0E))
            have hx1 : x < 1 := lt_of_le_of_ne hx.2 (fun h => hxE (h.symm ▸ h1E))
            exact ⟨⟨hx0, hx1⟩, lt_of_le_of_ne (hLt_le_Ut x hx) (fun h => hxE ⟨hx, h⟩)⟩
          exact hD_comp x hxW
      have hHy : H y = D y' := by
        dsimp only [H, y']; split_ifs <;> rfl
      have hxx' : x ≤ x' := by
        dsimp only [x']; split_ifs with hxE
        · exact le_rfl
        · have hxW : x ∈ Wlt := by
            have hx0 : 0 < x := lt_of_le_of_ne hx.1 (fun h => hxE (h ▸ h0E))
            have hx1 : x < 1 := lt_of_le_of_ne hx.2 (fun h => hxE (h.symm ▸ h1E))
            exact ⟨⟨hx0, hx1⟩, lt_of_le_of_ne (hLt_le_Ut x hx) (fun h => hxE ⟨hx, h⟩)⟩
          exact le_of_lt (hcomp_props x hxW).2.2.2.1
      have hy'y : y' ≤ y := by
        dsimp only [y']; split_ifs with hyE
        · exact le_rfl
        · have hyW : y ∈ Wlt := by
            have hy0 : 0 < y := lt_of_le_of_ne hy.1 (fun h => hyE (h ▸ h0E))
            have hy1 : y < 1 := lt_of_le_of_ne hy.2 (fun h => hyE (h.symm ▸ h1E))
            exact ⟨⟨hy0, hy1⟩, lt_of_le_of_ne (hLt_le_Ut y hy) (fun h => hyE ⟨hy, h⟩)⟩
          exact le_of_lt (hcomp_props y hyW).2.2.1
      have hx'e : x' ≤ e := by
        dsimp only [x']; split_ifs with hxE
        · exact he_xy.1
        · exact csInf_le ⟨x, fun _ h => h.2⟩ ⟨heE, he_xy.1⟩
      have hey' : e ≤ y' := by
        dsimp only [y']; split_ifs with hyE
        · exact he_xy.2
        · exact le_csSup ⟨y, fun _ h => h.2⟩ ⟨heE, he_xy.2⟩
      rw [hHx, hHy]
      exact le_trans (hD_lip x' hx'E.1 y' hy'E.1 (le_trans hx'e hey')) (by linarith)
    · have hx_notE : x ∉ E := fun h => hexE ⟨x, h, le_rfl, hxy⟩
      have hy_notE : y ∉ E := fun h => hexE ⟨y, h, hxy, le_rfl⟩
      have hsame_set : E ∩ Set.Iic x = E ∩ Set.Iic y := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_Iic]
        constructor
        · rintro ⟨hzE, hzx⟩; exact ⟨hzE, le_trans hzx hxy⟩
        · rintro ⟨hzE, hzy⟩
          refine ⟨hzE, ?_⟩
          by_contra hgt
          push Not at hgt
          exact hexE ⟨z, hzE, le_of_lt hgt, hzy⟩
      have hHeq : H x = H y := by
        simp only [H, if_neg hx_notE, if_neg hy_notE, compL, hsame_set]
      rw [hHeq, sub_self, abs_zero]
      linarith
  have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε, hε, fun y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total x y with hxy | hyx
    · exact lt_of_le_of_lt (hH_lip x hx y hy hxy) (by rwa [abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist)
    · rw [abs_sub_comm]
      exact lt_of_le_of_lt (hH_lip y hy x hx hyx) (by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)] at hdist; exact hdist)
  have hH_loc : ∀ t ∈ W, ∃ ε > 0, ∀ x ∈ Set.Ioo (t - ε) (t + ε) ∩ Set.Icc (0 : ℝ) 1, H x = H t := by
    intro t htW
    have hsplit_E : ∀ x' ∈ E, ∀ y' ∈ E, x' ≤ y' →
        A ∩ Set.Ioo x' y' =
          (W1 ∩ E ∩ Set.Ioo x' y') ∪
          ⋃ p : {p : C // x' ≤ p.1.1 ∧ p.1.2 ≤ y'}, Acomp p.1 := by
      intro x' hx'E y' hy'E _
      ext z
      simp only [A, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro ⟨⟨hzW1, hzE⟩ | ⟨p, hp⟩, hz_oo⟩
        · exact Or.inl ⟨⟨hzW1, hzE⟩, hz_oo⟩
        · right
          have hz_p := hAcomp_sub p hp
          have hsubW := (hC_props p.1 p.2).2.2.2
          have hx'_le : x' ≤ p.1.1 := by
            by_contra hgt; push Not at hgt
            have hx'_oo : x' ∈ Set.Ioo p.1.1 p.1.2 := ⟨hgt, lt_trans hz_oo.1 hz_p.2⟩
            exact ne_of_lt (hsubW hx'_oo).2 hx'E.2
          have hy'_ge : p.1.2 ≤ y' := by
            by_contra hlt; push Not at hlt
            have hy'_oo : y' ∈ Set.Ioo p.1.1 p.1.2 := ⟨lt_trans hz_p.1 hz_oo.2, hlt⟩
            exact ne_of_lt (hsubW hy'_oo).2 hy'E.2
          exact ⟨⟨p, hx'_le, hy'_ge⟩, hp⟩
      · rintro (⟨⟨hzW1, hzE⟩, hz_oo⟩ | ⟨⟨p, hx'_le, hy'_ge⟩, hp⟩)
        · exact ⟨Or.inl ⟨hzW1, hzE⟩, hz_oo⟩
        · have hz_p := hAcomp_sub p hp
          exact ⟨Or.inr ⟨p, hp⟩, lt_of_le_of_lt hx'_le hz_p.1, lt_of_lt_of_le hz_p.2 hy'_ge⟩
    have hIoo_split_E : ∀ x' ∈ E, ∀ y' ∈ E, x' ≤ y' →
        Set.Ioo x' y' =
          (E ∩ Set.Ioo x' y') ∪
          ⋃ p : {p : C // x' ≤ p.1.1 ∧ p.1.2 ≤ y'}, Set.Ioo p.1.1.1 p.1.1.2 := by
      intro x' hx'E y' hy'E _
      ext z
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion]
      constructor
      · intro hz_oo
        by_cases hzE : z ∈ E
        · exact Or.inl ⟨hzE, hz_oo⟩
        · right
          have hz01 : z ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_lt hx'E.1.1 hz_oo.1, lt_of_lt_of_le hz_oo.2 hy'E.1.2⟩
          have hzW : z ∈ Wlt :=
            ⟨hz01, lt_of_le_of_ne (hLt_le_Ut z (Set.Ioo_subset_Icc_self hz01))
              (fun h => hzE ⟨Set.Ioo_subset_Icc_self hz01, h⟩)⟩
          let p : C := ⟨(compL z, compR z), ⟨z, hzW, rfl⟩⟩
          have hcp := hcomp_props z hzW
          have hx'_le : x' ≤ p.1.1 := le_csSup ⟨z, fun _ h => h.2⟩ ⟨hx'E, le_of_lt hz_oo.1⟩
          have hy'_ge : p.1.2 ≤ y' := csInf_le ⟨z, fun _ h => h.2⟩ ⟨hy'E, le_of_lt hz_oo.2⟩
          exact ⟨⟨p, hx'_le, hy'_ge⟩, hcp.2.2.1, hcp.2.2.2.1⟩
      · rintro (⟨_, hz_oo⟩ | ⟨⟨p, hx'_le, hy'_ge⟩, hz_p⟩)
        · exact hz_oo
        · exact ⟨lt_of_le_of_lt hx'_le hz_p.1, lt_of_lt_of_le hz_p.2 hy'_ge⟩
    have hreduce : ∀ I : Set ℝ, (∃ a b, I = Set.Ioo a b) →
        (∀ x' ∈ E ∩ I, ∀ y' ∈ E ∩ I, x' ≤ y' → D x' = D y') →
        ∀ x ∈ I ∩ Set.Icc (0 : ℝ) 1, ∀ y ∈ I ∩ Set.Icc (0 : ℝ) 1, H x = H y := by
      rintro I ⟨a, b, rfl⟩ hDE x hx y hy
      wlog hxy : x ≤ y generalizing x y
      · exact (this y hy x hx (le_of_not_ge hxy)).symm
      by_cases hexE : (E ∩ Set.Icc x y).Nonempty
      · have hcl : IsClosed (E ∩ Set.Icc x y) := hE_closed.inter isClosed_Icc
        let x' := sInf (E ∩ Set.Icc x y)
        let y' := sSup (E ∩ Set.Icc x y)
        have hx'_mem : x' ∈ E ∩ Set.Icc x y := hcl.csInf_mem hexE ⟨x, fun _ h => h.2.1⟩
        have hy'_mem : y' ∈ E ∩ Set.Icc x y := hcl.csSup_mem hexE ⟨y, fun _ h => h.2.2⟩
        have hx'y' : x' ≤ y' := csInf_le ⟨x, fun _ h => h.2.1⟩ hy'_mem
        have hx'_I : x' ∈ Set.Ioo a b :=
          ⟨lt_of_lt_of_le hx.1.1 hx'_mem.2.1, lt_of_le_of_lt hx'_mem.2.2 hy.1.2⟩
        have hy'_I : y' ∈ Set.Ioo a b :=
          ⟨lt_of_lt_of_le hx.1.1 hy'_mem.2.1, lt_of_le_of_lt hy'_mem.2.2 hy.1.2⟩
        have hHx : H x = D x' := by
          by_cases hxE : x ∈ E
          · have : x' = x := le_antisymm (csInf_le ⟨x, fun _ h => h.2.1⟩ ⟨hxE, le_rfl, hxy⟩) hx'_mem.2.1
            rw [this]; simp only [H, if_pos hxE]
          · have hxW : x ∈ Wlt := by
              have hx0 : 0 < x := lt_of_le_of_ne hx.2.1 (fun h => hxE (h ▸ h0E))
              have hx1 : x < 1 := lt_of_le_of_ne hx.2.2 (fun h => hxE (h.symm ▸ h1E))
              exact ⟨⟨hx0, hx1⟩, lt_of_le_of_ne (hLt_le_Ut x hx.2) (fun h => hxE ⟨hx.2, h⟩)⟩
            have hR : compR x = x' := by
              refine le_antisymm (csInf_le ⟨x, fun _ h => h.2⟩ ⟨hx'_mem.1, hx'_mem.2.1⟩)
                (le_csInf ⟨1, h1E, le_of_lt hxW.1.2⟩ fun e he => ?_)
              by_cases hey : e ≤ y
              · exact csInf_le ⟨x, fun _ h => h.2.1⟩ ⟨he.1, he.2, hey⟩
              · exact le_trans hx'_mem.2.2 (le_of_not_ge hey)
            simp only [H, if_neg hxE, hD_comp x hxW, hR]
        have hHy : H y = D y' := by
          by_cases hyE : y ∈ E
          · have : y' = y := le_antisymm hy'_mem.2.2 (le_csSup ⟨y, fun _ h => h.2.2⟩ ⟨hyE, hxy, le_rfl⟩)
            rw [this]; simp only [H, if_pos hyE]
          · have hyW : y ∈ Wlt := by
              have hy0 : 0 < y := lt_of_le_of_ne hy.2.1 (fun h => hyE (h ▸ h0E))
              have hy1 : y < 1 := lt_of_le_of_ne hy.2.2 (fun h => hyE (h.symm ▸ h1E))
              exact ⟨⟨hy0, hy1⟩, lt_of_le_of_ne (hLt_le_Ut y hy.2) (fun h => hyE ⟨hy.2, h⟩)⟩
            have hL : compL y = y' := by
              refine le_antisymm (csSup_le ⟨0, h0E, le_of_lt hyW.1.1⟩ fun e he => ?_)
                (le_csSup ⟨y, fun _ h => h.2⟩ ⟨hy'_mem.1, hy'_mem.2.2⟩)
              by_cases hxe : x ≤ e
              · exact le_csSup ⟨y, fun _ h => h.2.2⟩ ⟨he.1, hxe, he.2⟩
              · exact le_trans (le_of_not_ge hxe) hy'_mem.2.1
            simp only [H, if_neg hyE, hL]
        rw [hHx, hHy]
        exact hDE x' ⟨hx'_mem.1, hx'_I⟩ y' ⟨hy'_mem.1, hy'_I⟩ hx'y'
      · have hx_notE : x ∉ E := fun h => hexE ⟨x, h, le_rfl, hxy⟩
        have hy_notE : y ∉ E := fun h => hexE ⟨y, h, hxy, le_rfl⟩
        have hsame : E ∩ Set.Iic x = E ∩ Set.Iic y := by
          ext z
          simp only [Set.mem_inter_iff, Set.mem_Iic]
          constructor
          · rintro ⟨hzE, hzx⟩; exact ⟨hzE, le_trans hzx hxy⟩
          · rintro ⟨hzE, hzy⟩
            refine ⟨hzE, ?_⟩
            by_contra hgt; push Not at hgt
            exact hexE ⟨z, hzE, le_of_lt hgt, hzy⟩
        simp only [H, if_neg hx_notE, if_neg hy_notE, compL, hsame]
    rcases htW with (htWlt | htW0) | htW1
    · have hcp := hcomp_props t htWlt
      let ε := min (t - compL t) (compR t - t)
      have hε : 0 < ε := lt_min (sub_pos.mpr hcp.2.2.1) (sub_pos.mpr hcp.2.2.2.1)
      refine ⟨ε, hε, fun x hx => ?_⟩
      have hx_oo : x ∈ Set.Ioo (compL t) (compR t) :=
        ⟨by linarith [hx.1.1, min_le_left (t - compL t) (compR t - t)],
         by linarith [hx.1.2, min_le_right (t - compL t) (compR t - t)]⟩
      have hxW : x ∈ Wlt := hcp.2.2.2.2 hx_oo
      have hx_notE : x ∉ E := fun h => ne_of_lt hxW.2 h.2
      have ht_notE : t ∉ E := fun h => ne_of_lt htWlt.2 h.2
      have hL := (hC_same (compL t, compR t) ⟨t, htWlt, rfl⟩ x hx_oo).1
      simp only [H, if_neg hx_notE, if_neg ht_notE, hL]
    · obtain ⟨ht_oo, ε0, hε0, hconst⟩ := htW0
      let ε := min ε0 (min t (1 - t))
      have hε : 0 < ε := lt_min hε0 (lt_min ht_oo.1 (sub_pos.mpr ht_oo.2))
      have hIsub : Set.Ioo (t - ε) (t + ε) ⊆ Set.Ioo (t - ε0) (t + ε0) ∩ Set.Ioo (0 : ℝ) 1 := by
        intro x hx
        have h1 : ε ≤ ε0 := min_le_left _ _
        have h2 : ε ≤ t := le_trans (min_le_right _ _) (min_le_left _ _)
        have h3 : ε ≤ 1 - t := le_trans (min_le_right _ _) (min_le_right _ _)
        exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
      refine ⟨ε, hε, fun x hx => hreduce (Set.Ioo (t - ε) (t + ε)) ⟨t - ε, t + ε, rfl⟩
        (fun x' hx' y' hy' hxy' => ?_) x hx t ⟨⟨by linarith, by linarith⟩, Set.Ioo_subset_Icc_self ht_oo⟩⟩
      have hLt_eq : Lt y' = Lt x' := by
        rw [hconst y' (hIsub hy'.2), hconst x' (hIsub hx'.2)]
      have hvol0 : volume (A ∩ Set.Ioo x' y') = 0 := by
        rw [hsplit_E x' hx'.1 y' hy'.1 hxy']
        have hdisjW1 : W1 ∩ E ∩ Set.Ioo x' y' = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro z ⟨⟨hzW1, _⟩, hz_oo⟩
          have hz_in : z ∈ Set.Ioo (t - ε) (t + ε) :=
            ⟨lt_trans hx'.2.1 hz_oo.1, lt_trans hz_oo.2 hy'.2.2⟩
          have hzW0 : z ∈ W0 := by
            refine ⟨(hIsub hz_in).2, min (z - (t - ε)) ((t + ε) - z),
              lt_min (sub_pos.mpr hz_in.1) (sub_pos.mpr hz_in.2), fun w hw => ?_⟩
            have hw_in : w ∈ Set.Ioo (t - ε) (t + ε) :=
              ⟨by linarith [hw.1.1, min_le_left (z - (t - ε)) ((t + ε) - z)],
               by linarith [hw.1.2, min_le_right (z - (t - ε)) ((t + ε) - z)]⟩
            rw [hconst w (hIsub hw_in), hconst z (hIsub hz_in)]
          exact Set.disjoint_left.mp hW0_W1_disj hzW0 hzW1
        rw [hdisjW1, Set.empty_union]
        refine measure_iUnion_null fun p => ?_
        rw [hAcomp_vol p.1]
        have hp1_in : p.1.1.1 ∈ Set.Ioo (t - ε) (t + ε) :=
          ⟨lt_of_lt_of_le hx'.2.1 p.2.1,
           lt_of_lt_of_le (lt_of_lt_of_le (hC_props p.1.1 p.1.2).2.2.1 p.2.2) (le_of_lt hy'.2.2)⟩
        have hp2_in : p.1.1.2 ∈ Set.Ioo (t - ε) (t + ε) :=
          ⟨lt_of_le_of_lt (le_trans (le_of_lt hx'.2.1) p.2.1) (hC_props p.1.1 p.1.2).2.2.1,
           lt_of_le_of_lt p.2.2 hy'.2.2⟩
        rw [hconst p.1.1.2 (hIsub hp2_in), hconst p.1.1.1 (hIsub hp1_in), sub_self, ENNReal.ofReal_zero]
      have hG_eq : G y' - G x' = 0 := by rw [hG_sub_vol x' y' hxy', hvol0]; simp
      dsimp only [D]; linarith
    · obtain ⟨ht_oo, ε0, hε0, hconst⟩ := htW1
      let ε := min ε0 (min t (1 - t))
      have hε : 0 < ε := lt_min hε0 (lt_min ht_oo.1 (sub_pos.mpr ht_oo.2))
      have hIsub : Set.Ioo (t - ε) (t + ε) ⊆ Set.Ioo (t - ε0) (t + ε0) ∩ Set.Ioo (0 : ℝ) 1 := by
        intro x hx
        have h1 : ε ≤ ε0 := min_le_left _ _
        have h2 : ε ≤ t := le_trans (min_le_right _ _) (min_le_left _ _)
        have h3 : ε ≤ 1 - t := le_trans (min_le_right _ _) (min_le_right _ _)
        exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
      refine ⟨ε, hε, fun x hx => hreduce (Set.Ioo (t - ε) (t + ε)) ⟨t - ε, t + ε, rfl⟩
        (fun x' hx' y' hy' hxy' => ?_) x hx t ⟨⟨by linarith, by linarith⟩, Set.Ioo_subset_Icc_self ht_oo⟩⟩
      have hLt_diff : Lt y' - Lt x' = y' - x' := by
        linarith [hconst y' (hIsub hy'.2), hconst x' (hIsub hx'.2)]
      have hW1_cov : W1 ∩ E ∩ Set.Ioo x' y' = E ∩ Set.Ioo x' y' := by
        ext z
        simp only [Set.mem_inter_iff]
        refine ⟨fun ⟨⟨_, hzE⟩, hz_oo⟩ => ⟨hzE, hz_oo⟩, fun ⟨hzE, hz_oo⟩ => ⟨⟨?_, hzE⟩, hz_oo⟩⟩
        have hz_in : z ∈ Set.Ioo (t - ε) (t + ε) :=
          ⟨lt_trans hx'.2.1 hz_oo.1, lt_trans hz_oo.2 hy'.2.2⟩
        refine ⟨(hIsub hz_in).2, min (z - (t - ε)) ((t + ε) - z),
          lt_min (sub_pos.mpr hz_in.1) (sub_pos.mpr hz_in.2), fun w hw => ?_⟩
        have hw_in : w ∈ Set.Ioo (t - ε) (t + ε) :=
          ⟨by linarith [hw.1.1, min_le_left (z - (t - ε)) ((t + ε) - z)],
           by linarith [hw.1.2, min_le_right (z - (t - ε)) ((t + ε) - z)]⟩
        rw [hconst w (hIsub hw_in), hconst z (hIsub hz_in)]
      have hdisj_A : Disjoint (E ∩ Set.Ioo x' y')
          (⋃ p : {p : C // x' ≤ p.1.1 ∧ p.1.2 ≤ y'}, Acomp p.1) := by
        rw [Set.disjoint_left]
        intro z hzE hzU
        obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hzU
        exact ne_of_lt ((hC_props p.1.1 p.1.2).2.2.2 (hAcomp_sub p.1 hp)).2 hzE.1.2
      have hdisj_Ioo : Disjoint (E ∩ Set.Ioo x' y')
          (⋃ p : {p : C // x' ≤ p.1.1 ∧ p.1.2 ≤ y'}, Set.Ioo p.1.1.1 p.1.1.2) := by
        rw [Set.disjoint_left]
        intro z hzE hzU
        obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hzU
        exact ne_of_lt ((hC_props p.1.1 p.1.2).2.2.2 hp).2 hzE.1.2
      have hpw_A : Pairwise (Function.onFun Disjoint fun p : {p : C // x' ≤ p.1.1 ∧ p.1.2 ≤ y'} => Acomp p.1) :=
        fun p1 p2 hne => hAcomp_disj (fun h => hne (Subtype.ext h))
      have hpw_Ioo : Pairwise (Function.onFun Disjoint fun p : {p : C // x' ≤ p.1.1 ∧ p.1.2 ≤ y'} =>
          Set.Ioo p.1.1.1 p.1.1.2) :=
        fun p1 p2 hne => hC_disj p1.1.2 p2.1.2 (fun h => hne (Subtype.ext (Subtype.ext h)))
      have hvol_each : ∀ p : {p : C // x' ≤ p.1.1 ∧ p.1.2 ≤ y'},
          volume (Acomp p.1) = volume (Set.Ioo p.1.1.1 p.1.1.2) := fun p => by
        rw [hAcomp_vol p.1, Real.volume_Ioo]
        have hp1_in : p.1.1.1 ∈ Set.Ioo (t - ε) (t + ε) :=
          ⟨lt_of_lt_of_le hx'.2.1 p.2.1,
           lt_of_lt_of_le (lt_of_lt_of_le (hC_props p.1.1 p.1.2).2.2.1 p.2.2) (le_of_lt hy'.2.2)⟩
        have hp2_in : p.1.1.2 ∈ Set.Ioo (t - ε) (t + ε) :=
          ⟨lt_of_le_of_lt (le_trans (le_of_lt hx'.2.1) p.2.1) (hC_props p.1.1 p.1.2).2.2.1,
           lt_of_le_of_lt p.2.2 hy'.2.2⟩
        congr 1
        linarith [hconst p.1.1.2 (hIsub hp2_in), hconst p.1.1.1 (hIsub hp1_in)]
      have hvol_eq : volume (A ∩ Set.Ioo x' y') = volume (Set.Ioo x' y') := by
        rw [hsplit_E x' hx'.1 y' hy'.1 hxy', hW1_cov,
          measure_union hdisj_A (MeasurableSet.iUnion fun p => hAcomp_m p.1),
          measure_iUnion hpw_A (fun p => hAcomp_m p.1)]
        simp_rw [hvol_each]
        rw [← measure_iUnion hpw_Ioo (fun _ => measurableSet_Ioo),
          ← measure_union hdisj_Ioo (MeasurableSet.iUnion fun _ => measurableSet_Ioo),
          ← hIoo_split_E x' hx'.1 y' hy'.1 hxy']
      have hG_diff : G y' - G x' = y' - x' := by
        rw [hG_sub_vol x' y' hxy', hvol_eq, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hxy')]
      dsimp only [D]; linarith
  have hW_sub : W ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro t ht
    rcases ht with (h1 | h2) | h3
    · exact h1.1
    · exact h2.1
    · exact h3.1
  have hH_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, H t = 0 := by
    have hH0 : H 0 = 0 := by
      simp only [H, if_pos h0E, D, G, setCDF_eq_zero_of_le_zero hAsub le_rfl, hLt0, sub_self]
    intro t ht
    rw [eq_const_of_locally_const_outside_countable hH_cont hW_sub hH_loc hK_count t ht, hH0]
  have hG_on_E : ∀ t ∈ E, G t = Lt t := fun t htE => by
    have h0 := hH_zero t htE.1
    simp only [H, if_pos htE, D, sub_eq_zero] at h0
    exact h0
  have hA_total : (lam A).toReal = M := by
    have h1 := hG_on_E 1 h1E
    dsimp only [G] at h1
    rw [setCDF_eq_total_of_one_le hAsub le_rfl, hLt1] at h1
    exact h1
  refine ⟨A, hAm, hAsub, hA_total, fun t ht => ?_⟩
  by_cases htE : t ∈ E
  · rw [show setCDF A t = Lt t from hG_on_E t htE, htE.2]
    exact ⟨le_rfl, le_rfl⟩
  · have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun h => htE (h ▸ h0E))
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 (fun h => htE (h.symm ▸ h1E))
    have htW : t ∈ Wlt := ⟨⟨ht0, ht1⟩, lt_of_le_of_ne (hLt_le_Ut t ht) (fun h => htE ⟨ht, h⟩)⟩
    let p : C := ⟨(compL t, compR t), ⟨t, htW, rfl⟩⟩
    have hcp := hcomp_props t htW
    have hGa : G p.1.1 = Lt p.1.1 := hG_on_E p.1.1 hcp.1
    have hsub_t : setCDF A t = Lt p.1.1 + (volume (Acomp p ∩ Set.Iic t)).toReal := by
      have hdiff := setCDF_sub_eq hAm (le_of_lt hcp.2.2.1)
      have hAinter : A ∩ Set.Ioc p.1.1 t = Acomp p ∩ Set.Iic t := by
        ext x
        simp only [A, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, Set.mem_union, Set.mem_iUnion]
        constructor
        · rintro ⟨⟨_, hxE⟩ | ⟨q, hq⟩, hx1, hx2⟩
          · exfalso
            have hx_oo : x ∈ Set.Ioo p.1.1 p.1.2 := ⟨hx1, lt_of_le_of_lt hx2 hcp.2.2.2.1⟩
            exact ne_of_lt (hcp.2.2.2.2 hx_oo).2 hxE.2
          · have hqp : q = p := by
              by_contra hne
              exact Set.disjoint_left.mp (hC_disj q.2 p.2 (fun h => hne (Subtype.ext h)))
                (hAcomp_sub q hq) ⟨hx1, lt_of_le_of_lt hx2 hcp.2.2.2.1⟩
            exact ⟨hqp ▸ hq, hx2⟩
        · rintro ⟨hx, hx2⟩
          exact ⟨Or.inr ⟨p, hx⟩, (hAcomp_sub p hx).1, hx2⟩
      have hvol_eq : lam (A ∩ Set.Ioc p.1.1 t) = volume (Acomp p ∩ Set.Iic t) := by
        rw [lam_eq_volume_of_subset (hAm.inter measurableSet_Ioc)
          (Set.inter_subset_left.trans hAsub), hAinter]
      dsimp only [G] at hGa
      rw [hvol_eq] at hdiff
      linarith
    rw [hsub_t]
    exact hAcomp_est p t ⟨hcp.2.2.1, hcp.2.2.2.1⟩

/-- Core indicator-set theorem: given a 1-Lipschitz CDF `F1` sandwiched between `F2(· - α)`
and `F2(· + α)` with `α > 0`, there exists a measurable subset `A ⊆ (0, 1)` of measure `M`
whose CDF `setCDF A` also lies in `[F2(· - α), F2(· + α)]`. -/
private lemma exists_indicator_set {α M : ℝ} (hα : 0 < α)
    {F2 : ℝ → ℝ} (hF2_mono : Monotone F2)
    (hF2_rc : ∀ x, ContinuousWithinAt F2 (Set.Ici x) x)
    (hF2_0 : ∀ x, 0 ≤ F2 x) (hF2_le : ∀ x, F2 x ≤ M)
    {F1 : ℝ → ℝ} (hF1_mono : Monotone F1)
    (hF1_lip : ∀ s t, s ≤ t → F1 t - F1 s ≤ t - s)
    (hF1_0 : F1 0 = 0) (hF1_1 : F1 1 = M)
    (hF1_low : ∀ t ∈ Set.Icc (0 : ℝ) 1, F2 (t - α) ≤ F1 t)
    (hF1_high : ∀ t ∈ Set.Icc (0 : ℝ) 1, F1 t ≤ F2 (t + α)) :
    ∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ Set.Ioo (0 : ℝ) 1 ∧ (lam A).toReal = M ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, F2 (t - α) ≤ setCDF A t ∧ setCDF A t ≤ F2 (t + α) := by
  let L : ℝ → ℝ := fun t => F2 (t - α)
  let U : ℝ → ℝ := fun t => F2 (t + α)
  have hL_mono : Monotone L := fun _ _ h => hF2_mono (by linarith)
  have hU_mono : Monotone U := fun _ _ h => hF2_mono (by linarith)
  have hL_rc : ∀ x, ContinuousWithinAt L (Set.Ici x) x := fun x => by
    have h1 : ContinuousWithinAt (fun t : ℝ => t - α) (Set.Ici x) x :=
      (continuous_id.sub continuous_const).continuousWithinAt
    have h2 : Set.MapsTo (fun t : ℝ => t - α) (Set.Ici x) (Set.Ici (x - α)) :=
      fun t ht => Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp ht])
    exact ContinuousWithinAt.comp (f := fun t : ℝ => t - α) (hF2_rc (x - α)) h1 h2
  have hL_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, BddAbove ((fun s => L s - s) '' Set.Icc t 1) :=
    fun _ ht => ⟨M, by rintro _ ⟨s, hs, rfl⟩; linarith [hF2_le (s - α), hs.1, ht.1]⟩
  have hL_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((fun s => L s - s) '' Set.Icc t 1).Nonempty :=
    fun t ht => ⟨L 1 - 1, 1, ⟨ht.2, le_rfl⟩, rfl⟩
  have hU_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, BddBelow ((fun s => U s - s) '' Set.Icc 0 t) :=
    fun _ ht => ⟨-1, by rintro _ ⟨s, hs, rfl⟩; linarith [hF2_0 (s + α), hs.2, ht.2]⟩
  have hU_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((fun s => U s - s) '' Set.Icc 0 t).Nonempty :=
    fun t ht => ⟨U 0 - 0, 0, ⟨le_rfl, ht.1⟩, rfl⟩
  let g : ℝ → ℝ := fun t => max (-t) (max (M - 1) (sSup ((fun s => L s - s) '' Set.Icc t 1)))
  let h : ℝ → ℝ := fun t => min (M - t) (min 0 (sInf ((fun s => U s - s) '' Set.Icc 0 t)))
  let Lt : ℝ → ℝ := fun t => t + g t
  let Ut : ℝ → ℝ := fun t => t + h t
  have hg_anti : AntitoneOn g (Set.Icc (0 : ℝ) 1) := by
    intro t1 ht1 t2 ht2 h12
    refine max_le (le_trans (neg_le_neg h12) (le_max_left _ _))
      (max_le (le_trans (le_max_left _ _) (le_max_right _ _)) ?_)
    refine le_trans (csSup_le_csSup (hL_bdd t1 ht1) (hL_ne t2 ht2)
      (Set.image_mono (Set.Icc_subset_Icc_left h12))) ?_
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hh_anti : AntitoneOn h (Set.Icc (0 : ℝ) 1) := by
    intro t1 ht1 t2 ht2 h12
    refine le_min (le_trans (min_le_left _ _) (by linarith))
      (le_min (le_trans (min_le_right _ _) (min_le_left _ _)) ?_)
    refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
    exact csInf_le_csInf (hU_bdd t2 ht2) (hU_ne t1 ht1)
      (Set.image_mono (Set.Icc_subset_Icc_right h12))
  have hLt_ge_L : ∀ t ∈ Set.Icc (0 : ℝ) 1, L t ≤ Lt t := fun t ht => by
    have h1 : L t - t ≤ sSup ((fun s => L s - s) '' Set.Icc t 1) :=
      le_csSup (hL_bdd t ht) ⟨t, ⟨le_rfl, ht.2⟩, rfl⟩
    have h2 : sSup ((fun s => L s - s) '' Set.Icc t 1) ≤ g t :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    dsimp only [Lt]; linarith
  have hUt_le_U : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ut t ≤ U t := fun t ht => by
    have h1 : sInf ((fun s => U s - s) '' Set.Icc 0 t) ≤ U t - t :=
      csInf_le (hU_bdd t ht) ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩
    have h2 : h t ≤ sInf ((fun s => U s - s) '' Set.Icc 0 t) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    dsimp only [Ut]; linarith
  have hLt_mono : MonotoneOn Lt (Set.Icc (0 : ℝ) 1) := by
    intro t1 ht1 t2 ht2 h12
    dsimp only [Lt, g]
    have h1 : t1 + (-t1) ≤ t2 + g t2 := by
      have : -t2 ≤ g t2 := le_max_left _ _
      linarith
    have h2 : t1 + (M - 1) ≤ t2 + g t2 := by
      have : M - 1 ≤ g t2 := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have h3 : t1 + sSup ((fun s => L s - s) '' Set.Icc t1 1) ≤ t2 + g t2 := by
      have hle : sSup ((fun s => L s - s) '' Set.Icc t1 1) ≤ t2 + g t2 - t1 := by
        refine csSup_le (hL_ne t1 ht1) ?_
        rintro _ ⟨s, hs, rfl⟩
        by_cases hs2 : t2 ≤ s
        · have hs_in : s ∈ Set.Icc t2 1 := ⟨hs2, hs.2⟩
          have hgs : L s - s ≤ g t2 :=
            le_trans (le_csSup (hL_bdd t2 ht2) ⟨s, hs_in, rfl⟩)
              (le_trans (le_max_right _ _) (le_max_right _ _))
          linarith
        · push Not at hs2
          have hLs : L s ≤ L t2 := hL_mono (le_of_lt hs2)
          have hLt2 : L t2 ≤ t2 + g t2 := hLt_ge_L t2 ht2
          linarith [hs.1]
      linarith
    rcases max_choice (-t1) (max (M - 1) (sSup ((fun s => L s - s) '' Set.Icc t1 1))) with hm | hm
    · rw [hm]; exact h1
    · rw [hm]
      rcases max_choice (M - 1) (sSup ((fun s => L s - s) '' Set.Icc t1 1)) with hm2 | hm2
      · rw [hm2]; exact h2
      · rw [hm2]; exact h3
  have hUt_mono : MonotoneOn Ut (Set.Icc (0 : ℝ) 1) := by
    intro t1 ht1 t2 ht2 h12
    dsimp only [Ut, h]
    have h1 : t1 + h t1 ≤ t2 + (M - t2) := by
      have : h t1 ≤ M - t1 := min_le_left _ _
      linarith
    have h2 : t1 + h t1 ≤ t2 + 0 := by
      have : h t1 ≤ 0 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    have h3 : t1 + h t1 ≤ t2 + sInf ((fun s => U s - s) '' Set.Icc 0 t2) := by
      have hle : t1 + h t1 - t2 ≤ sInf ((fun s => U s - s) '' Set.Icc 0 t2) := by
        refine le_csInf (hU_ne t2 ht2) ?_
        rintro _ ⟨s, hs, rfl⟩
        by_cases hs1 : s ≤ t1
        · have hs_in : s ∈ Set.Icc 0 t1 := ⟨hs.1, hs1⟩
          have hhs : h t1 ≤ U s - s :=
            le_trans (le_trans (min_le_right _ _) (min_le_right _ _))
              (csInf_le (hU_bdd t1 ht1) ⟨s, hs_in, rfl⟩)
          linarith
        · push Not at hs1
          have hUs : U t1 ≤ U s := hU_mono (le_of_lt hs1)
          have hUt1 : t1 + h t1 ≤ U t1 := hUt_le_U t1 ht1
          linarith [hs.2]
      linarith
    rcases min_choice (M - t2) (min 0 (sInf ((fun s => U s - s) '' Set.Icc 0 t2))) with hm | hm
    · rw [hm]; exact h1
    · rw [hm]
      rcases min_choice 0 (sInf ((fun s => U s - s) '' Set.Icc 0 t2)) with hm2 | hm2
      · rw [hm2]; exact h2
      · rw [hm2]; exact h3
  have hLt_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x ≤ y → Lt y - Lt x ≤ y - x :=
    fun x hx y hy hxy => by dsimp only [Lt]; linarith [hg_anti hx hy hxy]
  have hUt_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x ≤ y → Ut y - Ut x ≤ y - x :=
    fun x hx y hy hxy => by dsimp only [Ut]; linarith [hh_anti hx hy hxy]
  have hLt_cont : ContinuousOn Lt (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε, hε, fun y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr (hLt_mono hx hy hxy))]
      rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist
      linarith [hLt_lip x hx y hy hxy]
    · rw [abs_of_nonpos (sub_nonpos.mpr (hLt_mono hy hx hyx))]
      rw [abs_of_nonpos (sub_nonpos.mpr hyx)] at hdist
      linarith [hLt_lip y hy x hx hyx]
  have hUt_cont : ContinuousOn Ut (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε, hε, fun y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr (hUt_mono hx hy hxy))]
      rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist
      linarith [hUt_lip x hx y hy hxy]
    · rw [abs_of_nonpos (sub_nonpos.mpr (hUt_mono hy hx hyx))]
      rw [abs_of_nonpos (sub_nonpos.mpr hyx)] at hdist
      linarith [hUt_lip y hy x hx hyx]
  have hLt_le_F1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Lt t ≤ F1 t := fun t ht => by
    dsimp only [Lt, g]
    have h1 : t + (-t) ≤ F1 t := by rw [add_neg_cancel, ← hF1_0]; exact hF1_mono ht.1
    have h2 : t + (M - 1) ≤ F1 t := by
      have := hF1_lip t 1 ht.2
      rw [hF1_1] at this; linarith
    have h3 : t + sSup ((fun s => L s - s) '' Set.Icc t 1) ≤ F1 t := by
      have hle : sSup ((fun s => L s - s) '' Set.Icc t 1) ≤ F1 t - t := by
        refine csSup_le (hL_ne t ht) ?_
        rintro _ ⟨s, hs, rfl⟩
        have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht.1 hs.1, hs.2⟩
        have hLs := hF1_low s hs_Icc
        have hlip := hF1_lip t s hs.1
        linarith
      linarith
    rcases max_choice (-t) (max (M - 1) (sSup ((fun s => L s - s) '' Set.Icc t 1))) with hm | hm
    · rw [hm]; exact h1
    · rw [hm]
      rcases max_choice (M - 1) (sSup ((fun s => L s - s) '' Set.Icc t 1)) with hm2 | hm2
      · rw [hm2]; exact h2
      · rw [hm2]; exact h3
  have hF1_le_Ut : ∀ t ∈ Set.Icc (0 : ℝ) 1, F1 t ≤ Ut t := fun t ht => by
    dsimp only [Ut, h]
    have h1 : F1 t ≤ t + (M - t) := by
      have := hF1_mono ht.2; rw [hF1_1] at this; linarith
    have h2 : F1 t ≤ t + 0 := by
      have := hF1_lip 0 t ht.1; rw [hF1_0] at this; linarith
    have h3 : F1 t ≤ t + sInf ((fun s => U s - s) '' Set.Icc 0 t) := by
      have hle : F1 t - t ≤ sInf ((fun s => U s - s) '' Set.Icc 0 t) := by
        refine le_csInf (hU_ne t ht) ?_
        rintro _ ⟨s, hs, rfl⟩
        have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 ht.2⟩
        have hUs := hF1_high s hs_Icc
        have hlip := hF1_lip s t hs.2
        linarith
      linarith
    rcases min_choice (M - t) (min 0 (sInf ((fun s => U s - s) '' Set.Icc 0 t))) with hm | hm
    · rw [hm]; exact h1
    · rw [hm]
      rcases min_choice 0 (sInf ((fun s => U s - s) '' Set.Icc 0 t)) with hm2 | hm2
      · rw [hm2]; exact h2
      · rw [hm2]; exact h3
  have hLt_le_Ut : ∀ t ∈ Set.Icc (0 : ℝ) 1, Lt t ≤ Ut t :=
    fun t ht => le_trans (hLt_le_F1 t ht) (hF1_le_Ut t ht)
  have hLt0 : Lt 0 = 0 := by
    have hle := hLt_le_F1 0 ⟨le_rfl, zero_le_one⟩
    rw [hF1_0] at hle
    refine le_antisymm hle ?_
    dsimp only [Lt, g]
    linarith [le_max_left (-(0 : ℝ)) (max (M - 1) (sSup ((fun s => L s - s) '' Set.Icc 0 1)))]
  have hUt0 : Ut 0 = 0 := by
    have hge := hF1_le_Ut 0 ⟨le_rfl, zero_le_one⟩
    rw [hF1_0] at hge
    refine le_antisymm ?_ hge
    dsimp only [Ut, h]
    have : h 0 ≤ 0 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hLt1 : Lt 1 = M := by
    refine le_antisymm (by rw [← hF1_1]; exact hLt_le_F1 1 ⟨zero_le_one, le_rfl⟩) ?_
    have : M - 1 ≤ g 1 := le_trans (le_max_left _ _) (le_max_right _ _)
    dsimp only [Lt]; linarith
  have hUt1 : Ut 1 = M := by
    refine le_antisymm ?_ (by rw [← hF1_1]; exact hF1_le_Ut 1 ⟨zero_le_one, le_rfl⟩)
    have : h 1 ≤ M - 1 := min_le_left _ _
    dsimp only [Ut]; linarith
  -- Partition (0, 1) via E, Wlt, W0, W1
  let E : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | Lt t = Ut t}
  let Wlt : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 | Lt t < Ut t}
  let W0 : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 |
    ∃ ε > 0, ∀ x ∈ Set.Ioo (t - ε) (t + ε) ∩ Set.Ioo (0 : ℝ) 1, Lt x = Lt t}
  let W1 : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 |
    ∃ ε > 0, ∀ x ∈ Set.Ioo (t - ε) (t + ε) ∩ Set.Ioo (0 : ℝ) 1, g x = g t}
  let W : Set ℝ := Wlt ∪ W0 ∪ W1
  let K : Set ℝ := Set.Icc (0 : ℝ) 1 \ W
  -- Prove K = [0, 1] \ W is countable via the 5-case one-sided isolation argument
  have hK_iso : ∀ t0 ∈ K ∩ Set.Ioo (0 : ℝ) 1,
      (∃ δ > 0, Set.Ioo (t0 - δ) t0 ∩ (K ∩ Set.Ioo (0 : ℝ) 1) = ∅) ∨
      (∃ δ > 0, Set.Ioo t0 (t0 + δ) ∩ (K ∩ Set.Ioo (0 : ℝ) 1) = ∅) := by
    intro t0 ⟨⟨ht0_Icc, ht0_notW⟩, ht0_oo⟩
    have ht0_E : t0 ∈ E := by
      refine ⟨ht0_Icc, le_antisymm (hLt_le_Ut t0 ht0_Icc) ?_⟩
      by_contra hlt
      push Not at hlt
      exact ht0_notW (Or.inl (Or.inl ⟨ht0_oo, hlt⟩))
    have hgh_eq : g t0 = h t0 := by
      have := ht0_E.2; dsimp only [Lt, Ut] at this; linarith
    -- Helper: if g is constant on [a, b] ⊆ [0, 1], then (a, b) ⊆ W1, so disjoint from K
    have hW1_of_g : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → g b = g a →
        Set.Ioo a b ∩ (K ∩ Set.Ioo (0 : ℝ) 1) = ∅ := by
      intro a b ha hab hb hgab
      rw [Set.eq_empty_iff_forall_notMem]
      intro x ⟨hx_oo, ⟨_, hx_notW⟩, _⟩
      apply hx_notW
      right
      have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha hx_oo.1, lt_of_lt_of_le hx_oo.2 hb⟩
      refine ⟨hx01, min (x - a) (b - x), lt_min (sub_pos.mpr hx_oo.1) (sub_pos.mpr hx_oo.2),
        fun y hy => ?_⟩
      have hya : a ≤ y := by linarith [hy.1.1, min_le_left (x - a) (b - x)]
      have hyb : y ≤ b := by linarith [hy.1.2, min_le_right (x - a) (b - x)]
      have hy_Icc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha hya, le_trans hyb hb⟩
      have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha (le_of_lt hx_oo.1), le_trans (le_of_lt hx_oo.2) hb⟩
      have hgy : g y = g a := le_antisymm (hg_anti ⟨ha, le_trans (le_of_lt hab) hb⟩ hy_Icc hya)
        (hgab ▸ hg_anti hy_Icc ⟨le_trans ha (le_of_lt hab), hb⟩ hyb)
      have hgx : g x = g a := le_antisymm (hg_anti ⟨ha, le_trans (le_of_lt hab) hb⟩ hx_Icc (le_of_lt hx_oo.1))
        (hgab ▸ hg_anti hx_Icc ⟨le_trans ha (le_of_lt hab), hb⟩ (le_of_lt hx_oo.2))
      rw [hgy, hgx]
    have hW0_of_Lt : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → Lt b = Lt a →
        Set.Ioo a b ∩ (K ∩ Set.Ioo (0 : ℝ) 1) = ∅ := by
      intro a b ha hab hb hLab
      rw [Set.eq_empty_iff_forall_notMem]
      intro x ⟨hx_oo, ⟨_, hx_notW⟩, _⟩
      apply hx_notW
      left; right
      have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha hx_oo.1, lt_of_lt_of_le hx_oo.2 hb⟩
      refine ⟨hx01, min (x - a) (b - x), lt_min (sub_pos.mpr hx_oo.1) (sub_pos.mpr hx_oo.2),
        fun y hy => ?_⟩
      have hya : a ≤ y := by linarith [hy.1.1, min_le_left (x - a) (b - x)]
      have hyb : y ≤ b := by linarith [hy.1.2, min_le_right (x - a) (b - x)]
      have hy_Icc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha hya, le_trans hyb hb⟩
      have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha (le_of_lt hx_oo.1), le_trans (le_of_lt hx_oo.2) hb⟩
      have hLy : Lt y = Lt a := le_antisymm (hLab ▸ hLt_mono hy_Icc ⟨le_trans ha (le_of_lt hab), hb⟩ hyb)
        (hLt_mono ⟨ha, le_trans (le_of_lt hab) hb⟩ hy_Icc hya)
      have hLx : Lt x = Lt a := le_antisymm (hLab ▸ hLt_mono hx_Icc ⟨le_trans ha (le_of_lt hab), hb⟩ (le_of_lt hx_oo.2))
        (hLt_mono ⟨ha, le_trans (le_of_lt hab) hb⟩ hx_Icc (le_of_lt hx_oo.1))
      rw [hLy, hLx]
    -- Case 1: ∃ δ ∈ (0, 1 - t0], g (t0 + δ) = g t0
    by_cases hC1 : ∃ δ : ℝ, 0 < δ ∧ t0 + δ ≤ 1 ∧ g (t0 + δ) = g t0
    · obtain ⟨δ, hδ, hle1, heq⟩ := hC1
      exact Or.inr ⟨δ, hδ, hW1_of_g t0 (t0 + δ) ht0_Icc.1 (by linarith) hle1 heq⟩
    -- Case 2: Lt t0 = 0
    by_cases hC2 : Lt t0 = 0
    · exact Or.inl ⟨t0, ht0_oo.1, by
        simpa only [sub_self] using hW0_of_Lt 0 t0 le_rfl ht0_oo.1 ht0_Icc.2 (by rw [hC2, hLt0])⟩
    -- Case 3: ∃ δ ∈ (0, t0], h (t0 - δ) = h t0
    by_cases hC3 : ∃ δ : ℝ, 0 < δ ∧ 0 ≤ t0 - δ ∧ h (t0 - δ) = h t0
    · obtain ⟨δ, hδ, hge0, heq⟩ := hC3
      by_cases hexE : (E ∩ Set.Ioo (t0 - δ) t0).Nonempty
      · obtain ⟨s, hsE, hs_oo⟩ := hexE
        have hgs : g s = g t0 := by
          have hs_gh : g s = h s := by have := hsE.2; dsimp only [Lt, Ut] at this; linarith
          have hhs : h s = h t0 := le_antisymm
            (heq ▸ hh_anti ⟨hge0, by linarith [ht0_Icc.2]⟩ hsE.1 (le_of_lt hs_oo.1))
            (hh_anti hsE.1 ht0_Icc (le_of_lt hs_oo.2))
          rw [hs_gh, hhs, ← hgh_eq]
        exact Or.inl ⟨t0 - s, sub_pos.mpr hs_oo.2, by
          simpa only [sub_sub_cancel] using
            hW1_of_g s t0 hsE.1.1 hs_oo.2 ht0_Icc.2 hgs.symm⟩
      · refine Or.inl ⟨δ, hδ, ?_⟩
        rw [Set.eq_empty_iff_forall_notMem]
        intro x ⟨hx_oo, ⟨_, hx_notW⟩, hx01⟩
        apply hx_notW
        left; left
        refine ⟨hx01, lt_of_le_of_ne (hLt_le_Ut x (Set.Ioo_subset_Icc_self hx01)) ?_⟩
        intro heq_x
        exact hexE ⟨x, ⟨Set.Ioo_subset_Icc_self hx01, heq_x⟩, hx_oo⟩
    -- Case 4: Ut t0 = M
    by_cases hC4 : Ut t0 = M
    · by_cases hexE : (E ∩ Set.Ioo t0 1).Nonempty
      · obtain ⟨s, hsE, hs_oo⟩ := hexE
        have hLs : Lt s = Lt t0 := by
          have hUs : Ut s = M := le_antisymm
            (hUt1 ▸ hUt_mono hsE.1 ⟨zero_le_one, le_rfl⟩ hsE.1.2)
            (hC4 ▸ hUt_mono ht0_Icc hsE.1 (le_of_lt hs_oo.1))
          rw [hsE.2, hUs, ← hC4, ← ht0_E.2]
        exact Or.inr ⟨s - t0, sub_pos.mpr hs_oo.1, by
          simpa only [add_sub_cancel] using
            hW0_of_Lt t0 s ht0_Icc.1 hs_oo.1 hsE.1.2 hLs⟩
      · refine Or.inr ⟨1 - t0, sub_pos.mpr ht0_oo.2, ?_⟩
        rw [add_sub_cancel, Set.eq_empty_iff_forall_notMem]
        intro x ⟨hx_oo, ⟨_, hx_notW⟩, hx01⟩
        apply hx_notW
        left; left
        refine ⟨hx01, lt_of_le_of_ne (hLt_le_Ut x (Set.Ioo_subset_Icc_self hx01)) ?_⟩
        intro heq_x
        exact hexE ⟨x, ⟨Set.Ioo_subset_Icc_self hx01, heq_x⟩, hx_oo⟩
    -- Case 5: none of C1..C4 hold!
    push Not at hC1 hC3
    have hg_strict : ∀ δ : ℝ, 0 < δ → t0 + δ ≤ 1 → g (t0 + δ) < g t0 := fun δ hδ hle1 =>
      lt_of_le_of_ne (hg_anti ht0_Icc ⟨by linarith [ht0_oo.1], hle1⟩ (by linarith)) (hC1 δ hδ hle1)
    have hh_strict : ∀ δ : ℝ, 0 < δ → 0 ≤ t0 - δ → h t0 < h (t0 - δ) := fun δ hδ hge0 =>
      lt_of_le_of_ne (hh_anti ⟨hge0, by linarith [ht0_oo.2]⟩ ht0_Icc (by linarith))
        (Ne.symm (hC3 δ hδ hge0))
    -- Show Lt t0 = L t0
    have hgt0_gt_neg : -t0 < g t0 := by
      have h0 : 0 ≤ Lt t0 := hLt0 ▸ hLt_mono ⟨le_rfl, zero_le_one⟩ ht0_Icc ht0_Icc.1
      have hpos : 0 < Lt t0 := lt_of_le_of_ne h0 (Ne.symm hC2)
      dsimp only [Lt] at hpos; linarith
    have hgt0_gt_M1 : M - 1 < g t0 := by
      have h1 := hg_strict (1 - t0) (sub_pos.mpr ht0_oo.2) (by linarith)
      rw [add_sub_cancel] at h1
      have h2 : M - 1 ≤ g 1 := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have hgt0_eq_sup : g t0 = sSup ((fun s => L s - s) '' Set.Icc t0 1) := by
      dsimp only [g]
      rcases max_choice (-t0) (max (M - 1) (sSup ((fun s => L s - s) '' Set.Icc t0 1))) with hm | hm
      · exfalso; dsimp only [g] at hgt0_gt_neg; linarith
      · rw [hm]
        rcases max_choice (M - 1) (sSup ((fun s => L s - s) '' Set.Icc t0 1)) with hm2 | hm2
        · exfalso; dsimp only [g] at hgt0_gt_M1; linarith
        · exact hm2
    have hLt0_eq_L : Lt t0 = L t0 := by
      refine le_antisymm ?_ (hLt_ge_L t0 ht0_Icc)
      have hstep : ∀ δ : ℝ, 0 < δ → t0 + δ ≤ 1 → g t0 ≤ L (t0 + δ) - t0 := by
        intro δ hδ hle1
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hgap : 0 < g t0 - g (t0 + δ) := sub_pos.mpr (hg_strict δ hδ hle1)
        let η := min ε (g t0 - g (t0 + δ))
        have hη : 0 < η := lt_min hε hgap
        obtain ⟨_, ⟨s, hs, rfl⟩, hs_gt⟩ := exists_lt_of_lt_csSup (hL_ne t0 ht0_Icc)
          (by rw [← hgt0_eq_sup]; linarith : g t0 - η < sSup ((fun s => L s - s) '' Set.Icc t0 1))
        have hs_lt : s < t0 + δ := by
          by_contra hge
          push Not at hge
          have h1 : L s - s ≤ g (t0 + δ) :=
            le_trans (le_csSup (hL_bdd (t0 + δ) ⟨by linarith [ht0_oo.1], hle1⟩) ⟨s, ⟨hge, hs.2⟩, rfl⟩)
              (le_trans (le_max_right _ _) (le_max_right _ _))
          have h2 : η ≤ g t0 - g (t0 + δ) := min_le_right _ _
          linarith
        have hLs_le : L s ≤ L (t0 + δ) := hL_mono (le_of_lt hs_lt)
        have hη_le : η ≤ ε := min_le_left _ _
        linarith [hs.1]
      have htend : Tendsto (fun n : ℕ => t0 + (1 - t0) / ((n : ℝ) + 1)) atTop (𝓝[≥] t0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n => by
          simp only [Set.mem_Ici]
          have : (0 : ℝ) < (1 - t0) / ((n : ℝ) + 1) := div_pos (sub_pos.mpr ht0_oo.2) (by positivity)
          linarith⟩
        have h1 : Tendsto (fun n : ℕ => t0 + (1 - t0) * (1 / ((n : ℝ) + 1))) atTop
            (𝓝 (t0 + (1 - t0) * 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
        simp only [mul_zero, add_zero] at h1
        exact h1.congr fun n => by ring
      have hge : g t0 ≤ L t0 - t0 := by
        refine ge_of_tendsto (((hL_rc t0).tendsto.comp htend).sub_const t0)
          (Eventually.of_forall fun n => ?_)
        have hpos : (0 : ℝ) < (1 - t0) / ((n : ℝ) + 1) :=
          div_pos (sub_pos.mpr ht0_oo.2) (by positivity)
        have hle1 : t0 + (1 - t0) / ((n : ℝ) + 1) ≤ 1 := by
          have : (1 - t0) / ((n : ℝ) + 1) ≤ 1 - t0 :=
            div_le_self (le_of_lt (sub_pos.mpr ht0_oo.2)) (by linarith)
          linarith
        exact hstep _ hpos hle1
      dsimp only [Lt]; linarith
    -- Show ∀ δ ∈ (0, t0], U (t0 - δ) ≤ Ut t0
    have hht0_lt_0 : h t0 < 0 := by
      have h1 := hh_strict t0 ht0_oo.1 (by linarith)
      rw [sub_self] at h1
      have h2 : h 0 ≤ 0 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    have hht0_lt_Mt0 : h t0 < M - t0 := by
      have hle : Ut t0 ≤ M := hUt1 ▸ hUt_mono ht0_Icc ⟨zero_le_one, le_rfl⟩ ht0_Icc.2
      have hlt : Ut t0 < M := lt_of_le_of_ne hle hC4
      dsimp only [Ut] at hlt; linarith
    have hht0_eq_inf : h t0 = sInf ((fun s => U s - s) '' Set.Icc 0 t0) := by
      dsimp only [h]
      rcases min_choice (M - t0) (min 0 (sInf ((fun s => U s - s) '' Set.Icc 0 t0))) with hm | hm
      · exfalso; dsimp only [h] at hht0_lt_Mt0; linarith
      · rw [hm]
        rcases min_choice 0 (sInf ((fun s => U s - s) '' Set.Icc 0 t0)) with hm2 | hm2
        · exfalso; dsimp only [h] at hht0_lt_0; linarith
        · exact hm2
    have hU_left_le : ∀ δ : ℝ, 0 < δ → δ ≤ t0 → U (t0 - δ) ≤ Ut t0 := by
      intro δ hδ hle
      have hstep : U (t0 - δ) - t0 ≤ h t0 := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hgap : 0 < h (t0 - δ) - h t0 := sub_pos.mpr (hh_strict δ hδ (by linarith))
        let η := min ε (h (t0 - δ) - h t0)
        have hη : 0 < η := lt_min hε hgap
        obtain ⟨_, ⟨s, hs, rfl⟩, hs_lt⟩ := exists_lt_of_csInf_lt (hU_ne t0 ht0_Icc)
          (by rw [← hht0_eq_inf]; linarith : sInf ((fun s => U s - s) '' Set.Icc 0 t0) < h t0 + η)
        have hs_gt : t0 - δ < s := by
          by_contra hle_s
          push Not at hle_s
          have h1 : h (t0 - δ) ≤ U s - s :=
            le_trans (le_trans (min_le_right _ _) (min_le_right _ _))
              (csInf_le (hU_bdd (t0 - δ) ⟨by linarith, by linarith [ht0_oo.2]⟩) ⟨s, ⟨hs.1, hle_s⟩, rfl⟩)
          have h2 : η ≤ h (t0 - δ) - h t0 := min_le_right _ _
          linarith
        have hUs_ge : U (t0 - δ) ≤ U s := hU_mono (le_of_lt hs_gt)
        have hη_le : η ≤ ε := min_le_left _ _
        linarith [hs.2]
      dsimp only [Ut]; linarith
    -- Deduce F2 is constant = c0 on [t0 - α, t0 + α)
    let c0 : ℝ := F2 (t0 - α)
    have hF2_const : ∀ x : ℝ, t0 - α ≤ x → x < t0 + α → F2 x = c0 := by
      intro x hx1 hx2
      refine le_antisymm ?_ (hF2_mono hx1)
      let δ := min t0 ((t0 + α - x) / 2)
      have hδ_pos : 0 < δ := lt_min ht0_oo.1 (by linarith)
      have hδ_le : δ ≤ t0 := min_le_left _ _
      have hx_le : x ≤ t0 - δ + α := by
        have : δ ≤ (t0 + α - x) / 2 := min_le_right _ _
        linarith
      calc F2 x ≤ F2 (t0 - δ + α) := hF2_mono hx_le
        _ = U (t0 - δ) := rfl
        _ ≤ Ut t0 := hU_left_le δ hδ_pos hδ_le
        _ = Lt t0 := ht0_E.2.symm
        _ = L t0 := hLt0_eq_L
        _ = c0 := rfl
    -- Compute g(t) on [t0, b0) where b0 = min 1 (t0 + 2 * α)
    let b0 : ℝ := min 1 (t0 + 2 * α)
    have hb0_gt : t0 < b0 := lt_min ht0_oo.2 (by linarith)
    have hb0_le1 : b0 ≤ 1 := min_le_left _ _
    let Cplus : ℝ := max (M - 1) (sSup ((fun s => L s - s) '' Set.Icc b0 1))
    have hg_formula : ∀ t : ℝ, t0 ≤ t → t < b0 → g t = max (c0 - t) Cplus := by
      intro t ht1 ht2
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht0_Icc.1 ht1, le_of_lt (lt_of_lt_of_le ht2 hb0_le1)⟩
      have hb0_Icc : b0 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht0_Icc.1 (le_of_lt hb0_gt), hb0_le1⟩
      have hL_on_Ico : ∀ s ∈ Set.Ico t b0, L s = c0 := fun s hs => by
        have h1 : t0 - α ≤ s - α := by linarith [hs.1]
        have h2 : s - α < t0 + α := by
          have : b0 ≤ t0 + 2 * α := min_le_right _ _
          linarith [hs.2]
        exact hF2_const (s - α) h1 h2
      have hsup_split : sSup ((fun s => L s - s) '' Set.Icc t 1) =
          max (c0 - t) (sSup ((fun s => L s - s) '' Set.Icc b0 1)) := by
        refine le_antisymm ?_ ?_
        · refine csSup_le (hL_ne t ht_Icc) ?_
          rintro _ ⟨s, hs, rfl⟩
          by_cases hsb : s < b0
          · dsimp only
            rw [hL_on_Ico s ⟨hs.1, hsb⟩]
            exact le_trans (by linarith [hs.1]) (le_max_left _ _)
          · push Not at hsb
            exact le_trans (le_csSup (hL_bdd b0 hb0_Icc) ⟨s, ⟨hsb, hs.2⟩, rfl⟩) (le_max_right _ _)
        · refine max_le ?_ ?_
          · have hLt_c0 : L t = c0 := hL_on_Ico t ⟨le_rfl, ht2⟩
            rw [← hLt_c0]
            exact le_csSup (hL_bdd t ht_Icc) ⟨t, ⟨le_rfl, ht_Icc.2⟩, rfl⟩
          · exact csSup_le_csSup (hL_bdd t ht_Icc) (hL_ne b0 hb0_Icc)
              (Set.image_mono (Set.Icc_subset_Icc_left (le_of_lt ht2)))
      have hc0_nn : 0 ≤ c0 := hF2_0 (t0 - α)
      dsimp only [g, Cplus]
      rw [hsup_split]
      have h1 : -t ≤ max (M - 1) (max (c0 - t) (sSup ((fun s => L s - s) '' Set.Icc b0 1))) :=
        le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
      rw [max_eq_right h1, max_left_comm]
    have hCplus_lt : Cplus < c0 - t0 := by
      have h0 : g t0 = c0 - t0 := by
        have := hLt0_eq_L; dsimp only [Lt] at this; linarith
      have hle : Cplus ≤ c0 - t0 := by
        have := hg_formula t0 le_rfl hb0_gt
        rw [h0] at this
        exact le_trans (le_max_right _ _) (le_of_eq this.symm)
      refine lt_of_le_of_ne hle ?_
      intro heq
      let mid := (t0 + b0) / 2
      have hmid_gt : t0 < mid := by dsimp only [mid]; linarith
      have hmid_lt : mid < b0 := by dsimp only [mid]; linarith
      have hgm : g mid = g t0 := by
        rw [hg_formula mid (le_of_lt hmid_gt) hmid_lt, heq, h0]
        exact max_eq_right (by linarith)
      have := hg_strict (mid - t0) (sub_pos.mpr hmid_gt) (by linarith)
      rw [add_sub_cancel] at this
      linarith
    let b1 : ℝ := min b0 (c0 - Cplus)
    have hb1_gt : t0 < b1 := lt_min hb0_gt (by linarith)
    let δ : ℝ := (b1 - t0) / 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have ht0δ_lt_b1 : t0 + δ < b1 := by dsimp only [δ]; linarith
    have ht0δ_lt_b0 : t0 + δ < b0 := lt_of_lt_of_le ht0δ_lt_b1 (min_le_left _ _)
    have ht0δ_lt_c : t0 + δ < c0 - Cplus := lt_of_lt_of_le ht0δ_lt_b1 (min_le_right _ _)
    have hLt_const : Lt (t0 + δ) = Lt t0 := by
      have hg_val : g (t0 + δ) = c0 - (t0 + δ) := by
        rw [hg_formula (t0 + δ) (by linarith) ht0δ_lt_b0]
        exact max_eq_left (by linarith)
      rw [hLt0_eq_L]
      dsimp only [Lt]
      rw [hg_val]
      change t0 + δ + (c0 - (t0 + δ)) = c0
      ring
    exact Or.inr ⟨δ, hδ_pos, hW0_of_Lt t0 (t0 + δ) ht0_Icc.1 (by linarith)
      (le_trans (le_of_lt ht0δ_lt_b0) hb0_le1) hLt_const⟩
  have hK_count : K.Countable := by
    let KL := {t ∈ K ∩ Set.Ioo (0 : ℝ) 1 | ∃ δ > 0, Set.Ioo (t - δ) t ∩ (K ∩ Set.Ioo (0 : ℝ) 1) = ∅}
    let KR := {t ∈ K ∩ Set.Ioo (0 : ℝ) 1 | ∃ δ > 0, Set.Ioo t (t + δ) ∩ (K ∩ Set.Ioo (0 : ℝ) 1) = ∅}
    have hKL_c : KL.Countable := countable_of_left_isolated fun x hx => by
      obtain ⟨δ, hδ, hempty⟩ := hx.2
      exact ⟨δ, hδ, Set.subset_empty_iff.mp (hempty ▸ Set.inter_subset_inter_right _ (fun _ h => h.1))⟩
    have hKR_c : KR.Countable := countable_of_right_isolated fun x hx => by
      obtain ⟨δ, hδ, hempty⟩ := hx.2
      exact ⟨δ, hδ, Set.subset_empty_iff.mp (hempty ▸ Set.inter_subset_inter_right _ (fun _ h => h.1))⟩
    have hsub : K ⊆ ({0, 1} : Set ℝ) ∪ (KL ∪ KR) := by
      intro x hx
      rcases eq_or_lt_of_le hx.1.1 with rfl | hx0
      · exact Or.inl (Or.inl rfl)
      rcases eq_or_lt_of_le hx.1.2 with rfl | hx1
      · exact Or.inl (Or.inr rfl)
      have hx_in : x ∈ K ∩ Set.Ioo (0 : ℝ) 1 := ⟨hx, hx0, hx1⟩
      rcases hK_iso x hx_in with hL | hR
      · exact Or.inr (Or.inl ⟨hx_in, hL⟩)
      · exact Or.inr (Or.inr ⟨hx_in, hR⟩)
    exact (((Set.to_countable ({0, 1} : Set ℝ)).union (hKL_c.union hKR_c))).mono hsub
  have hK_count' : (Set.Icc (0 : ℝ) 1 \
      ({t ∈ Set.Ioo (0 : ℝ) 1 | Lt t < Ut t} ∪
       {t ∈ Set.Ioo (0 : ℝ) 1 |
         ∃ ε > 0, ∀ x ∈ Set.Ioo (t - ε) (t + ε) ∩ Set.Ioo (0 : ℝ) 1, Lt x = Lt t} ∪
       {t ∈ Set.Ioo (0 : ℝ) 1 |
         ∃ ε > 0, ∀ x ∈ Set.Ioo (t - ε) (t + ε) ∩ Set.Ioo (0 : ℝ) 1,
           Lt x - x = Lt t - t})).Countable := by
    have hW1_eq : W1 = {t ∈ Set.Ioo (0 : ℝ) 1 |
        ∃ ε > 0, ∀ x ∈ Set.Ioo (t - ε) (t + ε) ∩ Set.Ioo (0 : ℝ) 1, Lt x - x = Lt t - t} := by
      ext t
      simp only [W1, Lt, add_sub_cancel_left]
    simpa only [K, W, ← hW1_eq] using hK_count
  obtain ⟨A, hAm, hAsub, hA_total, hA_sand⟩ :=
    indicator_set_of_envelopes hLt_mono hUt_mono hLt_lip hUt_lip hLt_cont hUt_cont
      hLt_le_Ut hLt0 hUt0 hLt1 hUt1 hK_count'
  exact ⟨A, hAm, hAsub, hA_total, fun t ht =>
    ⟨le_trans (hLt_ge_L t ht) (hA_sand t ht).1, le_trans (hA_sand t ht).2 (hUt_le_U t ht)⟩⟩

end Mo35695Proof

/-! ### Section 5: Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_35695.main := by
  intro μ hμ
  -- First construct one measurable Z0 with law μ using the quantile pushforward on (0, 1)
  have hlam_Ioo : (lam (Set.Ioo (0 : ℝ) 1)).toReal = 1 := by
    rw [Mo35695Proof.lam_eq_volume_of_subset measurableSet_Ioo Subset.rfl, Real.volume_Ioo]
    simp
  obtain ⟨hZ0_meas, hZ0_law⟩ := Mo35695Proof.quantile_pushforward measurableSet_Ioo Subset.rfl
    (ProbabilityTheory.tendsto_cdf_atBot μ)
    (hlam_Ioo.symm ▸ ProbabilityTheory.tendsto_cdf_atTop μ)
  let Z0 : ℝ → ℝ := fun ω =>
    Mo35695Proof.quantileOf (ProbabilityTheory.cdf μ) (lam (Set.Ioo (0 : ℝ) 1)).toReal
      (Mo35695Proof.setCDF (Set.Ioo (0 : ℝ) 1) ω)
  have hZ0_lam : lam.map Z0 = μ := by
    have hrest : lam.restrict (Set.Ioo (0 : ℝ) 1) = lam := by
      simp [lam]
    rw [← hrest, hZ0_law, ProbabilityTheory.measure_cdf]
  -- Define the infimum α of kyFan id Z over all Z with law μ
  let V : Set ℝ := {v | ∃ Z : ℝ → ℝ, Measurable Z ∧ lam.map Z = μ ∧ kyFan id Z = v}
  have hV_ne : V.Nonempty := ⟨kyFan id Z0, Z0, hZ0_meas, hZ0_lam, rfl⟩
  have hV_bdd : BddBelow V := ⟨0, by rintro _ ⟨Z, -, -, rfl⟩; exact Mo35695Proof.kyFan_nonneg id Z⟩
  let α : ℝ := sInf V
  have hα_le : ∀ Z : ℝ → ℝ, Measurable Z → lam.map Z = μ → α ≤ kyFan id Z :=
    fun Z hZm hZlaw => csInf_le hV_bdd ⟨Z, hZm, hZlaw, rfl⟩
  have hα_nn : 0 ≤ α := Real.sInf_nonneg fun _ ⟨Z, _, _, h⟩ => h ▸ Mo35695Proof.kyFan_nonneg id Z
  have hα_le1 : α ≤ 1 := le_trans (hα_le Z0 hZ0_meas hZ0_lam) (Mo35695Proof.kyFan_le_one id Z0)
  -- Case 1: α = 0 → μ = lam and Y = id achieves 0
  by_cases hα0 : α = 0
  · have hμ_eq : μ = lam := by
      refine Measure.ext_of_Iic μ lam fun t => ?_
      have hle_both : ∀ s : ℝ, μ (Set.Iic s) ≤ lam (Set.Iic s) ∧ lam (Set.Iic s) ≤ μ (Set.Iic s) := by
        intro s
        have hstep : ∀ n : ℕ, μ (Set.Iic s) ≤ lam (Set.Iic (s + 1 / ((n : ℝ) + 1))) +
            ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∧
            lam (Set.Iic (s - 1 / ((n : ℝ) + 1))) ≤ μ (Set.Iic s) +
            ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
          intro n
          set δ : ℝ := 1 / ((n : ℝ) + 1)
          have hδ_pos : 0 < δ := by positivity
          obtain ⟨v, ⟨Zn, hZnm, hZnlaw, rfl⟩, hv_lt⟩ :=
            exists_lt_of_csInf_lt hV_ne (by change α < δ; rw [hα0]; exact hδ_pos)
          have hkf : lam {ω | δ < |ω - Zn ω|} ≤ ENNReal.ofReal δ :=
            (Mo35695Proof.kyFan_le_iff (le_of_lt hδ_pos)).mp (le_of_lt hv_lt)
          constructor
          · have hsub : Zn ⁻¹' Set.Iic s ⊆ Set.Iic (s + δ) ∪ {ω | δ < |ω - Zn ω|} := by
              intro ω hω
              by_cases hdist : δ < |ω - Zn ω|
              · exact Or.inr (Set.mem_ofPred_eq.mpr hdist)
              · left
                push Not at hdist
                have h1 := (abs_le.mp hdist).2
                have h2 : Zn ω ≤ s := Set.mem_Iic.mp hω
                exact Set.mem_Iic.mpr (by linarith)
            calc μ (Set.Iic s) = lam (Zn ⁻¹' Set.Iic s) := by
                  rw [← hZnlaw, Measure.map_apply hZnm measurableSet_Iic]
              _ ≤ lam (Set.Iic (s + δ) ∪ {ω | δ < |ω - Zn ω|}) := measure_mono hsub
              _ ≤ lam (Set.Iic (s + δ)) + lam {ω | δ < |ω - Zn ω|} := measure_union_le _ _
              _ ≤ lam (Set.Iic (s + δ)) + ENNReal.ofReal δ := by gcongr
          · have hsub : Set.Iic (s - δ) ⊆ Zn ⁻¹' Set.Iic s ∪ {ω | δ < |ω - Zn ω|} := by
              intro ω hω
              by_cases hdist : δ < |ω - Zn ω|
              · exact Or.inr (Set.mem_ofPred_eq.mpr hdist)
              · left
                push Not at hdist
                have h1 := (abs_le.mp hdist).1
                have h2 : ω ≤ s - δ := Set.mem_Iic.mp hω
                exact Set.mem_preimage.mpr (Set.mem_Iic.mpr (by linarith))
            calc lam (Set.Iic (s - δ))
                ≤ lam (Zn ⁻¹' Set.Iic s ∪ {ω | δ < |ω - Zn ω|}) := measure_mono hsub
              _ ≤ lam (Zn ⁻¹' Set.Iic s) + lam {ω | δ < |ω - Zn ω|} := measure_union_le _ _
              _ ≤ μ (Set.Iic s) + ENNReal.ofReal δ := by
                  rw [← hZnlaw, Measure.map_apply hZnm measurableSet_Iic]
                  gcongr
        have hlam_cont : Continuous (fun x : ℝ => lam (Set.Iic x)) := by
          have heq : (fun x : ℝ => lam (Set.Iic x)) =
              fun x : ℝ => ENNReal.ofReal (Mo35695Proof.setCDF (Set.Ioo (0 : ℝ) 1) x) := by
            ext x
            rw [Mo35695Proof.setCDF_ofReal, lam, Measure.restrict_apply measurableSet_Iic,
              Measure.restrict_apply (measurableSet_Ioo.inter measurableSet_Iic)]
            congr 1
            ext t; simp [and_comm, and_left_comm]
          rw [heq]
          exact ENNReal.continuous_ofReal.comp (Mo35695Proof.setCDF_continuous measurableSet_Ioo)
        constructor
        · have htend : Tendsto (fun n : ℕ => lam (Set.Iic (s + 1 / ((n : ℝ) + 1))) +
              ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 (lam (Set.Iic s) + 0)) := by
            have h1 : Tendsto (fun n : ℕ => s + 1 / ((n : ℝ) + 1)) atTop (𝓝 (s + 0)) :=
              tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
            rw [add_zero] at h1
            have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
              simpa only [ENNReal.ofReal_zero] using
                ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
            exact (hlam_cont.continuousAt.tendsto.comp h1).add h2
          rw [add_zero] at htend
          exact ge_of_tendsto htend (Eventually.of_forall fun n => (hstep n).1)
        · have htendL : Tendsto (fun n : ℕ => lam (Set.Iic (s - 1 / ((n : ℝ) + 1)))) atTop
              (𝓝 (lam (Set.Iic s))) := by
            have h1 : Tendsto (fun n : ℕ => s - 1 / ((n : ℝ) + 1)) atTop (𝓝 (s - 0)) :=
              tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
            rw [sub_zero] at h1
            exact hlam_cont.continuousAt.tendsto.comp h1
          have htendR : Tendsto (fun n : ℕ => μ (Set.Iic s) + ENNReal.ofReal (1 / ((n : ℝ) + 1)))
              atTop (𝓝 (μ (Set.Iic s) + 0)) := by
            have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
              simpa only [ENNReal.ofReal_zero] using
                ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
            exact tendsto_const_nhds.add h2
          rw [add_zero] at htendR
          exact le_of_tendsto_of_tendsto htendL htendR (Eventually.of_forall fun n => (hstep n).2)
      exact le_antisymm (hle_both t).1 (hle_both t).2
    refine ⟨id, measurable_id, by rw [Measure.map_id, hμ_eq], fun Z _ _ => ?_⟩
    rw [Mo35695Proof.kyFan_id_self]
    exact Mo35695Proof.kyFan_nonneg id Z
  -- Case 2: α = 1 → any Z0 with law μ achieves ≤ 1 = α
  by_cases hα1 : α = 1
  · refine ⟨Z0, hZ0_meas, hZ0_lam, fun Z hZm hZlaw => ?_⟩
    calc kyFan id Z0 ≤ 1 := Mo35695Proof.kyFan_le_one id Z0
      _ = α := hα1.symm
      _ ≤ kyFan id Z := hα_le Z hZm hZlaw
  -- Case 3: 0 < α < 1
  have hα_pos : 0 < α := lt_of_le_of_ne hα_nn (Ne.symm hα0)
  have hα_lt1 : α < 1 := lt_of_le_of_ne hα_le1 hα1
  let ε : ℕ → ℝ := fun n => α + 1 / ((n : ℝ) + 2)
  have hε_gt : ∀ n, α < ε n := fun n => lt_add_of_pos_right α (by positivity)
  have hε_le : ∀ n, ε n ≤ 2 := fun n => by
    dsimp only [ε]
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hε_tend : Tendsto ε atTop (𝓝 α) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact this.congr fun n => by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa only [add_zero] using tendsto_const_nhds.add h1
  have hZ_ex : ∀ n : ℕ, ∃ Z : ℝ → ℝ, Measurable Z ∧ lam.map Z = μ ∧ kyFan id Z < ε n := fun n => by
    obtain ⟨v, ⟨Z, hZm, hZlaw, rfl⟩, hv⟩ := exists_lt_of_csInf_lt hV_ne (hε_gt n)
    exact ⟨Z, hZm, hZlaw, hv⟩
  let Zseq : ℕ → ℝ → ℝ := fun n => (hZ_ex n).choose
  have hZseq_m : ∀ n, Measurable (Zseq n) := fun n => (hZ_ex n).choose_spec.1
  have hZseq_law : ∀ n, lam.map (Zseq n) = μ := fun n => (hZ_ex n).choose_spec.2.1
  have hZseq_kf : ∀ n, lam {ω | ε n < |ω - Zseq n ω|} ≤ ENNReal.ofReal (ε n) := fun n =>
    (Mo35695Proof.kyFan_le_iff (le_of_lt (lt_trans hα_pos (hε_gt n)))).mp
      (le_of_lt (hZ_ex n).choose_spec.2.2)
  -- Helly limit and Stieltjes decomposition
  obtain ⟨M, F1, sf2, sf2', hM_ge, _, hF1_mono, hF1_lip, hF1_0, hF1_1,
      hsf2_0, hsf2_le, hsf2_bot, hsf2_top, hsf2'_bot, hsf2'_top,
      hsum_meas, hF1_le_sf2, hsf2_le_F1⟩ :=
    Mo35695Proof.helly_limit hα_pos Zseq hZseq_m hZseq_law ε hε_gt hε_le hε_tend hZseq_kf
  -- Indicator set A ⊆ (0, 1) of measure M
  obtain ⟨A, hAm, hAsub, hA_total, hA_sand⟩ :=
    Mo35695Proof.exists_indicator_set hα_pos sf2.mono sf2.right_continuous
      hsf2_0 hsf2_le hF1_mono hF1_lip hF1_0 hF1_1
      (fun t _ => by
        have := hsf2_le_F1 (t - α)
        simpa only [sub_add_cancel] using this)
      (fun t _ => hF1_le_sf2 t)
  -- Extend sandwich inequalities for setCDF A to all t : ℝ
  have hA_low_all : ∀ t : ℝ, sf2 (t - α) ≤ Mo35695Proof.setCDF A t := by
    intro t
    by_cases ht0 : t < 0
    · have h1 : sf2 (t - α) ≤ sf2 (-α) := sf2.mono (by linarith)
      have h2 : sf2 (-α) ≤ F1 0 := by
        have := hsf2_le_F1 (-α)
        simpa only [neg_add_cancel] using this
      rw [hF1_0] at h2
      exact le_trans (le_trans h1 h2) (Mo35695Proof.setCDF_nonneg A t)
    · by_cases ht1 : t ≤ 1
      · exact (hA_sand t ⟨le_of_not_gt ht0, ht1⟩).1
      · push Not at ht1
        rw [Mo35695Proof.setCDF_eq_total_of_one_le hAsub (le_of_lt ht1), hA_total]
        exact hsf2_le (t - α)
  have hA_high_all : ∀ t : ℝ, Mo35695Proof.setCDF A t ≤ sf2 (t + α) := by
    intro t
    by_cases ht0 : t ≤ 0
    · rw [Mo35695Proof.setCDF_eq_zero_of_le_zero hAsub ht0]
      exact hsf2_0 (t + α)
    · by_cases ht1 : t ≤ 1
      · exact (hA_sand t ⟨le_of_lt (lt_of_not_ge ht0), ht1⟩).2
      · push Not at ht1
        rw [Mo35695Proof.setCDF_eq_total_of_one_le hAsub (le_of_lt ht1), hA_total]
        have h1 : M ≤ sf2 (1 + α) := by rw [← hF1_1]; exact hF1_le_sf2 1
        exact le_trans h1 (sf2.mono (by linarith))
  -- Build Y0 on A pushing lam|_A to sf2.measure with |ω - Y0 ω| ≤ α a.e.
  obtain ⟨hY0_meas, hY0_law⟩ :=
    Mo35695Proof.quantile_pushforward hAm hAsub hsf2_bot (hA_total.symm ▸ hsf2_top)
  let Y0 : ℝ → ℝ := fun ω =>
    Mo35695Proof.quantileOf sf2 (lam A).toReal (Mo35695Proof.setCDF A ω)
  have hY0_dist : lam (A ∩ {ω | α < |ω - Y0 ω|}) = 0 :=
    Mo35695Proof.quantile_dist_ae hAm hAsub hsf2_bot (hA_total.symm ▸ hsf2_top) hA_low_all hA_high_all
  -- Build Y1 on Ac = (0, 1) \ A pushing lam|_Ac to sf2'.measure
  let Ac : Set ℝ := Set.Ioo (0 : ℝ) 1 \ A
  have hAcm : MeasurableSet Ac := measurableSet_Ioo.diff hAm
  have hAcsub : Ac ⊆ Set.Ioo (0 : ℝ) 1 := Set.sdiff_subset
  have hAc_total : (lam Ac).toReal = 1 - M := by
    have hsplit : Set.Ioo (0 : ℝ) 1 = A ∪ Ac := (Set.union_sdiff_cancel hAsub).symm
    have hdisj : Disjoint A Ac := disjoint_sdiff_self_right
    have h1 : lam (Set.Ioo (0 : ℝ) 1) = 1 := by
      rw [Mo35695Proof.lam_eq_volume_of_subset measurableSet_Ioo Subset.rfl, Real.volume_Ioo]
      simp
    have hadd : (1 : ENNReal) = lam A + lam Ac := by
      rw [← h1, hsplit, measure_union hdisj hAcm]
    have hreal := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_one, ENNReal.toReal_add (Mo35695Proof.lam_ne_top _)
      (Mo35695Proof.lam_ne_top _), hA_total] at hreal
    linarith
  obtain ⟨hY1_meas, hY1_law⟩ :=
    Mo35695Proof.quantile_pushforward hAcm hAcsub hsf2'_bot (hAc_total.symm ▸ hsf2'_top)
  let Y1 : ℝ → ℝ := fun ω =>
    Mo35695Proof.quantileOf sf2' (lam Ac).toReal (Mo35695Proof.setCDF Ac ω)
  -- Combine Y := A.piecewise Y0 Y1
  classical
  let Y : ℝ → ℝ := A.piecewise Y0 Y1
  have hY_meas : Measurable Y := hY0_meas.piecewise hAm hY1_meas
  have hY_law : lam.map Y = μ := by
    have hlam_split : lam = lam.restrict A + lam.restrict Ac := by
      have h1 : lam = lam.restrict (Set.Ioo (0 : ℝ) 1) := by simp [lam]
      have h2 : Set.Ioo (0 : ℝ) 1 = A ∪ Ac := (Set.union_sdiff_cancel hAsub).symm
      conv_lhs => rw [h1, h2, Measure.restrict_union disjoint_sdiff_self_right hAcm]
    have hmap_add : (lam.restrict A + lam.restrict Ac).map Y =
        (lam.restrict A).map Y + (lam.restrict Ac).map Y :=
      Measure.map_add _ _ hY_meas
    have hmapA : (lam.restrict A).map Y = (lam.restrict A).map Y0 := by
      refine Measure.map_congr ?_
      filter_upwards [ae_restrict_mem hAm] with ω hω
      exact Set.piecewise_eq_of_mem A Y0 Y1 hω
    have hmapAc : (lam.restrict Ac).map Y = (lam.restrict Ac).map Y1 := by
      refine Measure.map_congr ?_
      filter_upwards [ae_restrict_mem hAcm] with ω hω
      exact Set.piecewise_eq_of_notMem A Y0 Y1 hω.2
    rw [hlam_split, hmap_add, hmapA, hmapAc, hY0_law, hY1_law, hsum_meas]
  have hY_kf : kyFan id Y ≤ α := by
    rw [Mo35695Proof.kyFan_le_iff hα_nn]
    have hsub : Set.Ioo (0 : ℝ) 1 ∩ {ω | α < |ω - Y ω|} ⊆
        Ac ∪ (A ∩ {ω | α < |ω - Y0 ω|}) := by
      intro ω ⟨hω01, hdist⟩
      by_cases hωA : ω ∈ A
      · right
        refine ⟨hωA, ?_⟩
        have hdist' : α < |ω - Y ω| := Set.mem_ofPred_eq.mp hdist
        rw [show Y ω = Y0 ω from Set.piecewise_eq_of_mem A Y0 Y1 hωA] at hdist'
        exact Set.mem_ofPred_eq.mpr hdist'
      · exact Or.inl ⟨hω01, hωA⟩
    have hlam_eq : lam {ω | α < |ω - Y ω|} = lam (Set.Ioo (0 : ℝ) 1 ∩ {ω | α < |ω - Y ω|}) := by
      have hm : MeasurableSet {ω : ℝ | α < |ω - Y ω|} :=
        measurableSet_lt measurable_const ((measurable_id.sub hY_meas).abs)
      rw [lam, Measure.restrict_apply hm, Measure.restrict_apply (measurableSet_Ioo.inter hm)]
      congr 1
      ext t; simp [and_comm]
    calc lam {ω | α < |ω - Y ω|}
        = lam (Set.Ioo (0 : ℝ) 1 ∩ {ω | α < |ω - Y ω|}) := hlam_eq
      _ ≤ lam (Ac ∪ (A ∩ {ω | α < |ω - Y0 ω|})) := measure_mono hsub
      _ ≤ lam Ac + lam (A ∩ {ω | α < |ω - Y0 ω|}) := measure_union_le _ _
      _ = lam Ac := by rw [hY0_dist, add_zero]
      _ = ENNReal.ofReal (1 - M) := by
          rw [← ENNReal.ofReal_toReal (Mo35695Proof.lam_ne_top Ac), hAc_total]
      _ ≤ ENNReal.ofReal α := ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨Y, hY_meas, hY_law, fun Z hZm hZlaw => le_trans hY_kf (hα_le Z hZm hZlaw)⟩
