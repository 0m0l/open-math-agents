import OMAStatements.S_mo_436769
import Mathlib
namespace OMA_H_O
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal
open OMA.S_mo_436769 OMA.S_mo_436769.DD

section path
variable {f : ℝ≥0 → ℝ} (hf : Continuous f)
include hf

lemma bdd (t : ℝ≥0) : BddAbove (f '' Icc 0 t) := (isCompact_Icc.image hf).bddAbove

lemma le_peak {s t : ℝ≥0} (h : s ≤ t) : f s ≤ peak f t :=
  le_csSup (bdd hf t) ⟨s, ⟨zero_le, h⟩, rfl⟩

omit hf in
lemma peak_le {t : ℝ≥0} {b : ℝ} (h : ∀ s ≤ t, f s ≤ b) : peak f t ≤ b := by
  refine csSup_le ⟨_, ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs.2

lemma peak_att (t : ℝ≥0) : ∃ s ≤ t, f s = peak f t := by
  obtain ⟨s, hs, h⟩ := (isCompact_Icc.image hf).sSup_mem (s := f '' Icc 0 t)
    ⟨_, ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩⟩
  exact ⟨s, hs.2, h⟩

lemma peak_cont : Continuous (peak f) := by
  have h : Continuous fun t : ℝ≥0 => sSup ((fun s : ℝ≥0 => f (s * t)) '' Icc (0:ℝ≥0) 1) :=
    IsCompact.continuous_sSup (f := fun t s : ℝ≥0 => f (s * t)) isCompact_Icc
      (by change Continuous fun p : ℝ≥0 × ℝ≥0 => f (p.2 * p.1); fun_prop)
  convert h using 1
  funext t
  unfold peak
  congr 1
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases eq_or_ne t 0 with rfl | ht
    · have : s = 0 := le_antisymm hs.2 zero_le
      subst this
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · refine ⟨s / t, ⟨zero_le, div_le_one_of_le₀ hs.2 zero_le⟩, ?_⟩
      change f (s / t * t) = f s
      rw [div_mul_cancel₀ _ ht]
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s * t, ⟨zero_le, mul_le_of_le_one_left zero_le hs.2⟩, rfl⟩

lemma dd_zero : peak f 0 - f 0 = 0 := by
  have h1 := le_peak hf (le_refl (0:ℝ≥0))
  have h2 : peak f 0 ≤ f 0 := peak_le fun s hs => by
    have : s = 0 := le_antisymm hs zero_le
    rw [this]
  linarith

lemma hit_min {a : ℝ} (ha : 0 < a) (h : (hit f a).Nonempty) : sInf (hit f a) ∈ hit f a := by
  have he : hit f a = {t | peak f t - f t = a} := by
    ext t
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases eq_or_ne t 0 with rfl | ht
    · have h0 := dd_zero hf
      have h' : peak f 0 - f 0 = a := h
      linarith
    · exact pos_iff_ne_zero.2 ht
  have hc : IsClosed (hit f a) := by
    rw [he]
    exact isClosed_eq ((peak_cont hf).sub hf) continuous_const
  exact hc.csInf_mem h (OrderBot.bddBelow _)

lemma path1 {a : ℝ} (ha : 0 < a) {T : ℝ≥0} {x : ℝ} (h : below f a T x) :
    ∃ L, ∀ n, ∃ m, test a T x L n m f := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 := hit_min hf ha h1
  set τ := sInf (hit f a) with hτ
  have hD : peak f τ - f τ = a := h4.2
  let O : Set (ℝ≥0 × ℝ) := {p | τ < p.1 ∧ p.1 < T ∧ peak f p.1 < p.2 ∧ p.2 < x + a}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt ((peak_cont hf).comp continuous_fst) continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)))
  have hne : O.Nonempty := by
    have e1 : ∀ᶠ u in 𝓝 τ, peak f u < x + a :=
      (peak_cont hf).continuousAt.eventually (Iio_mem_nhds (by linarith))
    have e2 : ∀ᶠ u in 𝓝 τ, u < T := Iio_mem_nhds h2
    have e3 := ((e1.and e2).filter_mono (nhdsWithin_le_nhds (s := Ioi τ))).and self_mem_nhdsWithin
    obtain ⟨u, ⟨u1, u2⟩, u3⟩ := e3.exists
    obtain ⟨b, b1, b2⟩ := exists_between u1
    exact ⟨(u, b), u3, u2, b1, b2⟩
  obtain ⟨l, hl⟩ := (denseRange_denseSeq (ℝ≥0 × ℝ)).exists_mem_open hO hne
  obtain ⟨l1, l2, l3, l4⟩ := hl
  refine ⟨l, fun n => ?_⟩
  obtain ⟨s, hs, hs2⟩ := peak_att hf τ
  let u := (box l).1
  have hu : τ < u := l1
  let g : ℝ≥0 × ℝ≥0 → ℝ := fun p => f (min (min p.1 u) (min p.2 u)) - f (min p.2 u)
  have hg : Continuous g := by fun_prop
  have hG : IsOpen {p | a - 1 / ((n:ℝ) + 1) < g p} := isOpen_lt continuous_const hg
  have hGn : {p | a - 1 / ((n:ℝ) + 1) < g p}.Nonempty := by
    refine ⟨(s, τ), ?_⟩
    change a - 1 / ((n:ℝ) + 1) < f (min (min s u) (min τ u)) - f (min τ u)
    rw [min_eq_left hu.le, min_eq_left (hs.trans hu.le), min_eq_left hs, hs2, hD]
    have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    linarith
  obtain ⟨⟨i, j⟩, hij⟩ :=
    ((denseRange_denseSeq ℝ≥0).prodMap (denseRange_denseSeq ℝ≥0)).exists_mem_open hG hGn
  refine ⟨max i j, l, le_rfl, l2, l4, fun k _ => ?_, i, le_max_left _ _, j, le_max_right _ _, hij⟩
  exact (le_peak hf (min_le_right _ _)).trans l3.le

lemma path2 {a : ℝ} (ha : 0 < a) {T : ℝ≥0} {x : ℝ}
    (h : ∃ L, ∀ n, ∃ m, test a T x L n m f) : below f a T x := by
  obtain ⟨L, h⟩ := h
  let Q : ℕ → ℕ → Prop := fun l n => (box l).1 < T ∧ (box l).2 < x + a ∧
    (∀ k ≤ n, f (sample l k) ≤ (box l).2) ∧
    ∃ i j, a - 1 / ((n : ℝ) + 1) < f (min (sample l i) (sample l j)) - f (sample l j)
  have hQ : ∀ l n n', n ≤ n' → Q l n' → Q l n := by
    rintro l n n' hn ⟨q1, q2, q3, i, j, q4⟩
    refine ⟨q1, q2, fun k hk => q3 k (hk.trans hn), i, j, lt_of_le_of_lt ?_ q4⟩
    have : (n:ℝ) ≤ n' := by exact_mod_cast hn
    have := one_div_le_one_div_of_le (by positivity : (0:ℝ) < (n:ℝ) + 1)
      (by linarith : (n:ℝ) + 1 ≤ n' + 1)
    linarith
  have hl : ∃ l, ∀ n, Q l n := by
    by_contra hcon
    push Not at hcon
    choose N hN using hcon
    obtain ⟨m, l, hlL, q1, q2, q3, i, _, j, _, q4⟩ := h ((Finset.range (L+1)).sup N)
    exact hN l (hQ l _ _ (Finset.le_sup (f := N) (Finset.mem_range.2 (by omega)))
      ⟨q1, q2, q3, i, j, q4⟩)
  obtain ⟨l, hl⟩ := hl
  let u := (box l).1
  have huT : u < T := (hl 0).1
  have hbx : (box l).2 < x + a := (hl 0).2.1
  have hb : ∀ t ≤ u, f t ≤ (box l).2 := by
    have := isClosed_property (denseRange_denseSeq ℝ≥0)
      (p := fun p => f (min p u) ≤ (box l).2)
      (isClosed_le (by fun_prop) continuous_const) (fun k => (hl k).2.2.1 k le_rfl)
    intro t ht
    have h1 := this t
    rwa [min_eq_left ht] at h1
  have hDc : Continuous fun t => peak f t - f t := (peak_cont hf).sub hf
  have hex : ∃ t ≤ u, a ≤ peak f t - f t := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t0, ht0, hmax⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := u)).exists_isMaxOn
      ⟨0, le_rfl, zero_le⟩ hDc.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (hcon t0 ht0.2))
    obtain ⟨_, _, _, i, j, q⟩ := hl n
    have h1 := le_peak hf (min_le_right (sample l i) (sample l j))
    have h2 : peak f (sample l j) - f (sample l j) ≤ peak f t0 - f t0 :=
      hmax ⟨zero_le, min_le_right _ _⟩
    linarith
  obtain ⟨t, htu, ht⟩ := hex
  obtain ⟨t', ht', hta⟩ := intermediate_value_Icc (zero_le : (0:ℝ≥0) ≤ t) hDc.continuousOn
    ⟨by rw [dd_zero hf]; exact ha.le, ht⟩
  have hta' : peak f t' - f t' = a := hta
  have hmem : t' ∈ hit f a := by
    refine ⟨?_, hta⟩
    rcases eq_or_ne t' 0 with rfl | h0
    · have := dd_zero hf
      linarith
    · exact pos_iff_ne_zero.2 h0
  have hle : sInf (hit f a) ≤ u := (csInf_le (OrderBot.bddBelow _) hmem).trans (ht'.2.trans htu)
  refine ⟨⟨t', hmem⟩, hle.trans_lt huT, ?_⟩
  have h5 := (hit_min hf ha ⟨t', hmem⟩).2
  have h6 : peak f (sInf (hit f a)) ≤ (box l).2 := peak_le fun s hs => hb s (hs.trans hle)
  linarith
end path

lemma test_congr {f g : ℝ≥0 → ℝ} {a : ℝ} {T : ℝ≥0} {x : ℝ} {L n m : ℕ}
    (h : ∀ t ∈ times L n m, f t = g t) (ht : test a T x L n m f) : test a T x L n m g := by
  obtain ⟨l, hl, h1, h2, h3, i, hi, j, hj, h4⟩ := ht
  have hm : ∀ k ≤ max n m, f (sample l k) = g (sample l k) := fun k hk => h _ (by
    unfold times
    exact Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 (by omega),
      Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩⟩)
  have e1 := hm i (hi.trans (le_max_right _ _))
  have e2 := hm j (hj.trans (le_max_right _ _))
  refine ⟨l, hl, h1, h2, fun k hk => ?_, i, hi, j, hj, ?_⟩
  · rw [← hm k (hk.trans (le_max_left _ _))]; exact h3 k hk
  · rw [← e2]
    rcases le_total (sample l i) (sample l j) with hh | hh
    · rw [min_eq_left hh] at h4 ⊢; rw [← e1]; exact h4
    · rw [min_eq_right hh] at h4 ⊢; rw [← e2]; exact h4

lemma meas (σ a : ℝ) (T : ℝ≥0) (x : ℝ) (L n m : ℕ) :
    MeasurableSet {z : times L n m → ℝ | test a T x L n m (price σ (extend (times L n m) z))} := by
  have h : ∀ t, Measurable fun z : times L n m → ℝ => price σ (extend (times L n m) z) t := by
    intro t
    have : Measurable fun z : times L n m → ℝ => extend (times L n m) z t := by
      unfold DD.extend
      split_ifs
      · exact measurable_pi_apply _
      · exact measurable_const
    unfold price
    fun_prop
  refine measurableSet_setOf.2 ?_
  unfold test
  refine Measurable.exists fun l => Measurable.and measurable_const (Measurable.and measurable_const
    (Measurable.and measurable_const (Measurable.and ?_ ?_)))
  · exact Measurable.forall fun k => Measurable.imp measurable_const
      (measurableSet_setOf.1 (measurableSet_le (h _) measurable_const))
  · exact Measurable.exists fun i => Measurable.and measurable_const
      (Measurable.exists fun j => Measurable.and measurable_const
        (measurableSet_setOf.1 (measurableSet_lt measurable_const ((h _).sub (h _)))))

section prob
variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (σ a : ℝ)
include hW

lemma testP (T : ℝ≥0) (x : ℝ) (L n m : ℕ) :
    NullMeasurableSet {ω | test a T x L n m (price σ (W · ω))} P ∧
    P {ω | test a T x L n m (price σ (W · ω))} = gaussianTest σ a T x L n m := by
  have hl := hW.toIsPreBrownianReal.hasLaw (times L n m)
  have he : {ω | test a T x L n m (price σ (W · ω))} =
      (fun ω => (times L n m).restrict (W · ω)) ⁻¹'
        {z | test a T x L n m (price σ (extend (times L n m) z))} := by
    ext ω
    have : ∀ t ∈ times L n m, price σ (W · ω) t =
        price σ (extend (times L n m) ((times L n m).restrict (W · ω))) t := by
      intro t ht
      simp [price, DD.extend, ht]
    exact ⟨test_congr this, test_congr fun t ht => (this t ht).symm⟩
  rw [he]
  refine ⟨hl.aemeasurable.nullMeasurableSet_preimage (meas σ a T x L n m), ?_⟩
  rw [← Measure.map_apply_of_aemeasurable hl.aemeasurable (meas σ a T x L n m), hl.map_eq]
  rfl

lemma belowP (ha : 0 < a) (T : ℝ≥0) (x : ℝ) :
    NullMeasurableSet {ω | below (price σ (W · ω)) a T x} P ∧
      P {ω | below (price σ (W · ω)) a T x} = DD.cdf σ a T x := by
  let A : ℕ → ℕ → ℕ → Set Ω := fun L n m => {ω | test a T x L n m (price σ (W · ω))}
  have hA : ∀ L n m, NullMeasurableSet (A L n m) P := fun L n m => (testP P W hW σ a T x L n m).1
  have hA1 : ∀ L n, NullMeasurableSet (⋃ m, A L n m) P := fun L n =>
    NullMeasurableSet.iUnion fun m => hA L n m
  have hA2 : ∀ L, NullMeasurableSet (⋂ n, ⋃ m, A L n m) P := fun L =>
    NullMeasurableSet.iInter fun n => hA1 L n
  have hae : {ω | below (price σ (W · ω)) a T x} =ᵐ[P] ⋃ L, ⋂ n, ⋃ m, A L n m := by
    filter_upwards [hW.cont] with ω hω
    have hc : Continuous (price σ (W · ω)) := by
      unfold price
      fun_prop
    apply propext
    change below (price σ (W · ω)) a T x ↔ ω ∈ ⋃ L, ⋂ n, ⋃ m, A L n m
    simp only [mem_iUnion, mem_iInter]
    exact ⟨path1 hc ha, path2 hc ha⟩
  refine ⟨(NullMeasurableSet.iUnion hA2).congr hae.symm, ?_⟩
  rw [measure_congr hae, Monotone.measure_iUnion]
  · unfold DD.cdf
    refine iSup_congr fun L => ?_
    rw [Antitone.measure_iInter _ (hA1 L) ⟨0, measure_ne_top _ _⟩]
    · refine iInf_congr fun n => ?_
      rw [Monotone.measure_iUnion]
      · exact iSup_congr fun m => (testP P W hW σ a T x L n m).2
      · rintro m m' hm ω ⟨l, h1, h2, h3, h4, i, hi, j, hj, h5⟩
        exact ⟨l, h1, h2, h3, h4, i, hi.trans hm, j, hj.trans hm, h5⟩
    · intro n n' hn
      refine iUnion_mono fun m => ?_
      rintro ω ⟨l, h1, h2, h3, h4, i, hi, j, hj, h5⟩
      refine ⟨l, h1, h2, h3, fun k hk => h4 k (hk.trans hn), i, hi, j, hj, lt_of_le_of_lt ?_ h5⟩
      have : (n:ℝ) ≤ n' := by exact_mod_cast hn
      have := one_div_le_one_div_of_le (by positivity : (0:ℝ) < (n:ℝ) + 1)
        (by linarith : (n:ℝ) + 1 ≤ n' + 1)
      linarith
  · intro L L' hL
    refine iInter_mono fun n => iUnion_mono fun m => ?_
    rintro ω ⟨l, h1, h2⟩
    exact ⟨l, h1.trans hL, h2⟩

lemma emptyP (ha : 0 < a) : P {ω | hit (price σ (W · ω)) a = ∅} =
      1 - ⨆ k : ℕ, DD.cdf σ a k k := by
  have he : {ω | hit (price σ (W · ω)) a = ∅} =
      (⋃ k : ℕ, {ω | below (price σ (W · ω)) a (k : ℝ≥0) (k : ℝ)})ᶜ := by
    ext ω
    simp only [mem_compl_iff, mem_iUnion, mem_setOf_eq]
    constructor
    · rintro h ⟨k, hk, _⟩
      rw [h] at hk
      exact Set.not_nonempty_empty hk
    · intro h
      by_contra hne
      apply h
      obtain ⟨k1, h1⟩ := exists_nat_gt (sInf (hit (price σ (W · ω)) a))
      obtain ⟨k2, h2⟩ := exists_nat_gt (price σ (W · ω) (sInf (hit (price σ (W · ω)) a)))
      refine ⟨max k1 k2, Set.nonempty_iff_ne_empty.2 hne, h1.trans_le ?_, h2.trans_le ?_⟩
      · exact_mod_cast le_max_left k1 k2
      · exact_mod_cast le_max_right k1 k2
  rw [he, prob_compl_eq_one_sub₀
    (NullMeasurableSet.iUnion fun k => (belowP P W hW σ a ha _ _).1), Monotone.measure_iUnion]
  · simp_rw [(belowP P W hW σ a ha _ _).2]
  · rintro k k' hk ω ⟨h1, h2, h3⟩
    exact ⟨h1, h2.trans_le (by exact_mod_cast hk), h3.trans_le (by exact_mod_cast hk)⟩
end prob
end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_436769.main := by
  intro Ω _ P _ W hW σ a _ ha
  exact ⟨fun T x => OMA_H_O.belowP P W hW σ a ha T x, OMA_H_O.emptyP P W hW σ a ha⟩
