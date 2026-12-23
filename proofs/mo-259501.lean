import OMAStatements.S_mo_259501
import Mathlib.Topology.Semicontinuity.Basic

namespace OMA.P_mo_259501
open MeasureTheory Set Filter OMA.S_mo_259501
open scoped BigOperators ENNReal Topology

private lemma mbox {n : ℕ} (a : Fin n → ℝ) : MeasurableSet (box a) := by
  rw [show box a = ⋂ i : Fin n, (fun x : Fin n → ℝ => |x i|) ⁻¹' Iic (a i) by ext x; simp [box]]
  exact MeasurableSet.iInter fun i => measurableSet_Iic.preimage (by fun_prop)

private lemma bmono {n : ℕ} {a b : Fin n → ℝ} (h : ∀ i, a i ≤ b i) : box a ⊆ box b := fun _ hx i => (hx i).trans (h i)

private lemma busc {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] : UpperSemicontinuous fun a => μ (box a) := by
  intro a c hc
  let exp (r : ℝ) := box fun i => a i + r
  have hint : (⋂ r > (0 : ℝ), exp r) = box a := by
    ext x; simp only [mem_iInter]
    exact ⟨fun hx i => le_of_forall_pos_le_add fun r hr => hx r hr i, fun hx r hr => bmono (fun _ => le_add_of_nonneg_right hr.le) hx⟩
  have hlim : Tendsto (fun r => μ (exp r)) (𝓝[>] (0 : ℝ)) (𝓝 (μ (box a))) := by
    rw [← hint]; exact tendsto_measure_biInter_gt (fun r _ => (mbox _).nullMeasurableSet)
      (fun _ _ _ hrs => bmono fun _ => add_le_add_right hrs _) ⟨1, zero_lt_one, measure_ne_top μ _⟩
  obtain ⟨r, hr, hmass⟩ := (eventually_mem_nhdsWithin.and (hlim (Iio_mem_nhds hc))).exists
  have near : ∀ᶠ b in 𝓝 a, ∀ i, b i < a i + r := eventually_all.2 fun i => (continuousAt_apply i a) (Iio_mem_nhds (lt_add_of_pos_right _ hr))
  filter_upwards [near] with b hb; exact (measure_mono (bmono fun i => (hb i).le)).trans_lt hmass

private lemma mg {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ]
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hne : K.Nonempty) {B : ℝ} (hB : ∀ a ∈ K, ∀ i, 0 ≤ a i ∧ a i ≤ B) :
    ∃ best ∈ K, IsMaxOn (fun a => μ (box a)) K best := by
  classical
  let d (m : ℕ) : ℝ := (m : ℝ) + 1
  have hd (m : ℕ) : 0 < d m := by dsimp [d]; positivity
  let caps (m : ℕ) : Set (Fin n → ℝ) :=
    {p ∈ (fun q : Fin n → ℕ => fun i => (q i : ℝ) / d m) '' {q | ∀ i, q i ≤ ⌈d m * B⌉₊} |
      ∃ a ∈ K, ∀ i, a i ≤ p i ∧ p i ≤ a i + 1 / d m}
  have hfin (m : ℕ) : (caps m).Finite :=
    ((Set.Finite.pi' fun _ : Fin n => finite_Iic (⌈d m * B⌉₊)).image (fun q : Fin n → ℕ => fun i => (q i : ℝ) / d m)).subset fun _ hp => hp.1
  have cov (m : ℕ) (a : Fin n → ℝ) (ha : a ∈ K) : ∃ p ∈ caps m, ∀ i, a i ≤ p i := by
    let q (i : Fin n) : ℕ := ⌈d m * a i⌉₊
    let p (i : Fin n) : ℝ := (q i : ℝ) / d m
    have lo (i : Fin n) : a i ≤ p i := (le_div_iff₀ (hd m)).2 (by simpa [q, mul_comm] using Nat.le_ceil (d m * a i))
    have hi (i : Fin n) : p i ≤ a i + 1 / d m := by
      apply (div_le_iff₀ (hd m)).2; rw [add_mul, div_mul_cancel₀ _ (hd m).ne']
      simpa [q, mul_comm] using (Nat.ceil_lt_add_one (mul_nonneg (hd m).le (hB a ha i).1)).le
    exact ⟨p, ⟨⟨q, fun i => Nat.ceil_mono (mul_le_mul_of_nonneg_left (hB a ha i).2 (hd m).le), rfl⟩,
      a, ha, fun i => ⟨lo i, hi i⟩⟩, lo⟩
  have hne' (m : ℕ) : (caps m).Nonempty := let ⟨a, ha⟩ := hne; let ⟨p, hp, _⟩ := cov m a ha; ⟨p, hp⟩
  choose cap hcap hmax using fun m => Set.exists_max_image (caps m) (fun p => μ (box p)) (hfin m) (hne' m)
  choose base hbase hclose using fun m => (hcap m).2
  obtain ⟨best, hbest, φ, hφ, hlim⟩ := hK.tendsto_subseq hbase
  have hcl : Tendsto (cap ∘ φ) atTop (𝓝 best) := tendsto_pi_nhds.2 fun i =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_pi_nhds.1 hlim i)
      (by simpa using (tendsto_pi_nhds.1 hlim i).add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop))
      (fun m => (hclose (φ m) i).1) (fun m => (hclose (φ m) i).2)
  refine ⟨best, hbest, fun b hb => ?_⟩
  change μ (box b) ≤ μ (box best); by_contra! hlt
  obtain ⟨m, hm⟩ := (hcl.eventually (busc μ best _ hlt)).exists
  obtain ⟨p, hp, hbp⟩ := cov (φ m) b hb
  exact (not_lt_of_ge ((measure_mono (bmono hbp)).trans (hmax (φ m) p hp))) hm

private lemma sn_s {c : ℝ≥0∞} (hc : 0 < c) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ standardNormal (Icc (-δ) δ) < c := by
  have : NullSingletonClass standardNormal := ⟨fun _ => by rw [standardNormal, Measure.smul_apply, measure_singleton, smul_zero]⟩
  have : IsFiniteMeasure standardNormal :=
    ⟨by rw [standardNormal, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul]
        exact (ENNReal.inv_mul_le_one _).trans_lt ENNReal.one_lt_top⟩
  have hlim : Tendsto (fun r : ℝ => standardNormal (Icc (-r) r)) (𝓝 0) (𝓝 0) := by simpa using tendsto_measure_Icc standardNormal 0
  have hb : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 / 2 := nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  have hs : ∀ᶠ r in 𝓝[>] (0 : ℝ), standardNormal (Icc (-r) r) < c := (hlim.mono_left nhdsWithin_le_nhds) (Iio_mem_nhds hc)
  obtain ⟨δ, hδ, hb', hs'⟩ := (eventually_mem_nhdsWithin.and (hb.and hs)).exists
  exact ⟨δ, hδ, hb'.le, hs'⟩

private lemma wb {n : ℕ} {a : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (ha : UnitVolume a) (h : ∀ i, δ ≤ a i) :
    ∀ i, a i ≤ 1 / (2 * (2 * δ) ^ n) := fun i => by
  let oth := (Finset.univ : Finset (Fin n)).erase i
  have hprod : (∏ j ∈ oth, 2 * a j) * (2 * a i) = 1 := (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).trans ha.2
  have hle : (2 * δ) ^ n ≤ ∏ j ∈ oth, 2 * a j := calc
    (2 * δ) ^ n = ∏ _j : Fin n, (2 * δ) := by simp
    _ ≤ ∏ _j ∈ oth, (2 * δ) := Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ _) (fun _ _ => by positivity) (fun _ _ _ => by linarith)
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => mul_le_mul_of_nonneg_left (h j) (by norm_num)
  apply (le_div_iff₀ (by positivity)).2
  calc a i * (2 * (2 * δ) ^ n) = (2 * δ) ^ n * (2 * a i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (by have := ha.1 i; positivity)
    _ = 1 := hprod

end OMA.P_mo_259501

open OMA.P_mo_259501 OMA.S_mo_259501 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_259501.main := fun n μ _ _ hm => by
  let cube : Fin n → ℝ := fun _ => 1 / 2
  have hcube : UnitVolume cube := ⟨fun _ => by norm_num [cube], by simp [show ∀ i, 2 * cube i = 1 from fun _ => by norm_num [cube]]⟩
  by_cases pos : ∃ a, UnitVolume a ∧ 0 < μ (box a)
  · obtain ⟨a, ha, ha'⟩ := pos; obtain ⟨δ, hδ, hδ', _⟩ := sn_s ha'
    let B := 1 / (2 * (2 * δ) ^ n)
    have lb {b : Fin n → ℝ} (hb : μ (box a) ≤ μ (box b)) (i) : δ ≤ b i := by
      by_contra! hi
      have sub : box b ⊆ (fun x : Fin n → ℝ => x i) ⁻¹' Icc (-δ) δ := fun _ hx => abs_le.mp ((hx i).trans hi.le)
      have m := measure_mono (μ := μ) sub
      rw [← Measure.map_apply (by fun_prop : Measurable fun x : Fin n → ℝ => x i) measurableSet_Icc, hm i] at m
      exact (not_lt_of_ge (hb.trans m)) ‹_›
    let K := Icc (fun _ => δ) (fun _ => B) ∩ {b : Fin n → ℝ | ∏ i, (2 * b i) = 1}
    have feas {b : Fin n → ℝ} (hb : UnitVolume b) (hbm : μ (box a) ≤ μ (box b)) : b ∈ K :=
      ⟨⟨lb hbm, wb hδ hδ' hb (lb hbm)⟩, hb.2⟩
    have hc : IsCompact K := isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
    obtain ⟨best, hbK, hmax⟩ := mg μ hc ⟨a, feas ha le_rfl⟩ fun b hb i => ⟨hδ.le.trans (hb.1.1 i), hb.1.2 i⟩
    refine ⟨best, ⟨fun i => hδ.trans_le (hbK.1.1 i), hbK.2⟩, fun b hb => ?_⟩
    by_cases hbm : μ (box a) ≤ μ (box b)
    · exact hmax (feas hb hbm)
    · exact (le_of_not_ge hbm).trans (hmax (feas ha le_rfl))
  · refine ⟨cube, hcube, fun b hb => ?_⟩
    have hz : μ (box b) = 0 := by by_contra hne; exact pos ⟨b, hb, bot_lt_iff_ne_bot.mpr hne⟩
    simp [hz]
