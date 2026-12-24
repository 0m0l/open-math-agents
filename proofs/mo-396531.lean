import OMAStatements.S_mo_396531
import Mathlib
-- Credit: @pankajarm

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace OMA.X191w4C
open OMA.S_mo_396531

/-! ## Measure-theoretic part -/

theorem vol_pre (A : Set ℝ) (d : ℝ) : volume ((fun t => t + d) ⁻¹' A) = volume A :=
  measure_preimage_add_right volume d A

def low (W E : Set ℝ) (d : ℝ) : Set ℝ :=
  domain W d ∩ Eᶜ ∩ (fun t => t + d) ⁻¹' Eᶜ

theorem meas_pre {A : Set ℝ} (hA : MeasurableSet A) (d : ℝ) :
    MeasurableSet ((fun t => t + d) ⁻¹' A) :=
  (measurable_add_const d) hA

theorem meas_domain {W : Set ℝ} (hW : MeasurableSet W) (d : ℝ) : MeasurableSet (domain W d) := by
  have : domain W d = W ∩ (fun t => t + d) ⁻¹' W := by ext t; simp [domain]
  rw [this]; exact hW.inter (meas_pre hW d)

theorem identity {W E : Set ℝ} (hW : MeasurableSet W) (hE : MeasurableSet E) (d : ℝ) :
    overlap E W d + volume (domain W d) =
      volume (domain W d ∩ E) + volume (domain W d ∩ ((fun t => t + d) ⁻¹' E)) +
        volume (low W E d) := by
  set D := domain W d
  set P := (fun t => t + d) ⁻¹' E
  have hD := meas_domain hW d
  have hP : MeasurableSet P := meas_pre hE d
  have h1 : overlap E W d = volume ((D ∩ E) ∩ (D ∩ P)) := by
    unfold overlap; congr 1; ext t; simp [D, P, domain]; tauto
  have h2 := measure_union_add_inter (μ := volume) (D ∩ E) (hD.inter hP)
  have h3 := measure_inter_add_diff (μ := volume) D (hE.union hP)
  have e1 : D ∩ (E ∪ P) = (D ∩ E) ∪ (D ∩ P) := by rw [inter_union_distrib_left]
  have e2 : D \ (E ∪ P) = low W E d := by
    ext t; simp [low, D, P, domain]; tauto
  rw [e1, e2] at h3
  rw [h1, ← h3, ← h2]
  ring

theorem pre_tube (r y d : ℝ) :
    (fun t => t + d) ⁻¹' tube r y = Ioo (y - r - d) (y + r - d) := by
  ext t; simp only [tube, mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;>
    linarith [h.1, h.2]

theorem vol_tube_inter (r x y d : ℝ) :
    volume (tube r x ∩ (fun t => t + d) ⁻¹' tube r y) = ENNReal.ofReal (2 * r - |(y - x) - d|) := by
  rw [pre_tube, tube, Ioo_inter_Ioo, Real.volume_Ioo]
  congr 1
  rcases le_total x (y - d) with h | h
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
    ring

theorem tubes_pair (S : Finset ℝ) (r d : ℝ) :
    tubes S r ∩ (fun t => t + d) ⁻¹' tubes S r =
      ⋃ x ∈ S, ⋃ y ∈ S, tube r x ∩ (fun t => t + d) ⁻¹' tube r y := by
  ext t; simp only [tubes, mem_inter_iff, mem_iUnion, mem_preimage, exists_prop]
  constructor
  · rintro ⟨⟨x, hx, h1⟩, ⟨y, hy, h2⟩⟩; exact ⟨x, hx, y, hy, h1, h2⟩
  · rintro ⟨x, hx, y, hy, h1, h2⟩; exact ⟨⟨x, hx, h1⟩, ⟨y, hy, h2⟩⟩

theorem tents_ge (S : Finset ℝ) (r d : ℝ) :
    volume (tubes S r ∩ (fun t => t + d) ⁻¹' tubes S r) ≤ tents S r d := by
  rw [tubes_pair]
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (measure_biUnion_finset_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
  exact vol_tube_inter r x y d

theorem tents_eq (S : Finset ℝ) (r d : ℝ) (hS : (↑S : Set ℝ).PairwiseDisjoint (tube r)) :
    tents S r d = volume (tubes S r ∩ (fun t => t + d) ⁻¹' tubes S r) := by
  rw [tubes_pair, measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [measure_biUnion_finset]
    · exact Finset.sum_congr rfl fun y _ => (vol_tube_inter r x y d).symm
    · intro y hy y' hy' hne
      exact Disjoint.mono inter_subset_right inter_subset_right ((hS hy hy' hne).preimage _)
    · intro y _
      exact measurableSet_Ioo.inter (meas_pre measurableSet_Ioo d)
  · intro x hx x' hx' hne
    refine Disjoint.mono ?_ ?_ (hS hx hx' hne)
    · exact iUnion₂_subset fun _ _ => inter_subset_left
    · exact iUnion₂_subset fun _ _ => inter_subset_left
  · intro x _
    exact Finset.measurableSet_biUnion _ fun y _ =>
      measurableSet_Ioo.inter (meas_pre measurableSet_Ioo d)

theorem low_le (W E : Set ℝ) (S : Finset ℝ) (r d : ℝ) :
    volume (low W E d) ≤ tents S r d + 2 * volume ((W \ E) \ tubes S r) := by
  set X := (W \ E) \ tubes S r
  have hsub : low W E d ⊆ (tubes S r ∩ (fun t => t + d) ⁻¹' tubes S r) ∪ X ∪
      (fun t => t + d) ⁻¹' X := by
    intro t ht
    simp only [low, domain, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, mem_preimage] at ht
    by_cases h1 : t ∈ tubes S r
    · by_cases h2 : t + d ∈ tubes S r
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inr ⟨⟨ht.1.1.2, ht.2⟩, h2⟩
    · exact Or.inl (Or.inr ⟨⟨ht.1.1.1, ht.1.2⟩, h1⟩)
  calc volume (low W E d) ≤ volume ((tubes S r ∩ (fun t => t + d) ⁻¹' tubes S r) ∪ X ∪
      (fun t => t + d) ⁻¹' X) := measure_mono hsub
    _ ≤ volume (tubes S r ∩ (fun t => t + d) ⁻¹' tubes S r) + volume X + volume X := by
      refine (measure_union_le _ _).trans ?_
      rw [vol_pre]
      exact add_le_add_left (measure_union_le _ _) _
    _ ≤ tents S r d + volume X + volume X := by
      gcongr; exact tents_ge S r d
    _ = tents S r d + 2 * volume X := by ring

theorem tents_le_low (W E : Set ℝ) (S : Finset ℝ) (r d : ℝ)
    (hS : (↑S : Set ℝ).PairwiseDisjoint (tube r)) :
    tents S r d ≤ volume (low W E d) + 2 * volume (tubes S r \ (W \ E)) := by
  set Y := tubes S r \ (W \ E)
  rw [tents_eq S r d hS]
  have hsub : tubes S r ∩ (fun t => t + d) ⁻¹' tubes S r ⊆ low W E d ∪ Y ∪
      (fun t => t + d) ⁻¹' Y := by
    rintro t ⟨h1, h2⟩
    simp only [mem_preimage] at h2
    by_cases a1 : t ∈ W \ E
    · by_cases a2 : t + d ∈ W \ E
      · exact Or.inl (Or.inl ⟨⟨⟨a1.1, a2.1⟩, a1.2⟩, a2.2⟩)
      · exact Or.inr ⟨h2, a2⟩
    · exact Or.inl (Or.inr ⟨h1, a1⟩)
  calc volume (tubes S r ∩ (fun t => t + d) ⁻¹' tubes S r)
      ≤ volume (low W E d ∪ Y ∪ (fun t => t + d) ⁻¹' Y) := measure_mono hsub
    _ ≤ volume (low W E d) + volume Y + volume Y := by
      refine (measure_union_le _ _).trans ?_
      rw [vol_pre]
      exact add_le_add_left (measure_union_le _ _) _
    _ = volume (low W E d) + 2 * volume Y := by ring

theorem tents_le_low' (W E : Set ℝ) (S : Finset ℝ) (r d : ℝ)
    (hS : (↑S : Set ℝ).PairwiseDisjoint (tube r)) (hin : ∀ x ∈ S, tube r x ⊆ W \ E) :
    tents S r d ≤ volume (low W E d) := by
  rw [tents_eq S r d hS]
  refine measure_mono ?_
  rintro t ⟨h1, h2⟩
  simp only [mem_preimage, tubes, mem_iUnion] at h1 h2
  obtain ⟨x, hx, hx'⟩ := h1
  obtain ⟨y, hy, hy'⟩ := h2
  have a1 := hin x hx hx'
  have a2 := hin y hy hy'
  exact ⟨⟨⟨a1.1, a2.1⟩, a1.2⟩, a2.2⟩

theorem comparison_gen {W : Set ℝ} (hW : MeasurableSet W) (h : ℝ) (hE : MeasurableSet (high h))
    (S : Finset ℝ) : comparison W h S := by
  refine ⟨fun r _ d => ?_, fun r _ hS d => ?_⟩
  · rw [identity hW hE d, margins]
    calc _ ≤ volume (domain W d ∩ high h) + volume (domain W d ∩ ((fun t => t + d) ⁻¹' high h)) +
          (tents S r d + 2 * volume ((W \ high h) \ tubes S r)) := by
          gcongr; exact low_le W (high h) S r d
      _ = _ := by ring
  · rw [identity hW hE d, margins]
    calc _ ≤ volume (domain W d ∩ high h) + volume (domain W d ∩ ((fun t => t + d) ⁻¹' high h)) +
          (volume (low W (high h) d) + 2 * volume (tubes S r \ (W \ high h))) := by
          gcongr; exact tents_le_low W (high h) S r d hS
      _ = _ := by ring

theorem weighted_gen {W : Set ℝ} (hW : MeasurableSet W) (h : ℝ) (hE : MeasurableSet (high h))
    (Z : Finset ℝ) (hpos : ∀ x ∈ Z, 1 ≤ countAt riemannZeta x) : weightedComparison W h Z := by
  have hc := comparison_gen hW h hE Z
  simp only [weightedComparison]
  refine ⟨fun r hr d => ?_, fun r hr hS d => ?_⟩
  · refine (hc.1 r hr d).trans ?_
    gcongr
    unfold tents weightedTents
    refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
    refine le_mul_of_one_le_left (by positivity) ?_
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by have := hpos x hx; omega) (by have := hpos y hy; omega))
  · set M : ℝ≥0∞ := ↑(Z.sup (countAt riemannZeta) ^ 2)
    have hw : weightedTents Z r d ≤ M * tents Z r d := by
      unfold tents weightedTents
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      gcongr
      simp only [M]
      rw [pow_two]
      exact_mod_cast Nat.mul_le_mul (Finset.le_sup (f := countAt riemannZeta) hx)
        (Finset.le_sup (f := countAt riemannZeta) hy)
    calc M * margins W h d + weightedTents Z r d ≤ M * margins W h d + M * tents Z r d := by
          gcongr
      _ = M * (margins W h d + tents Z r d) := by ring
      _ ≤ _ := mul_le_mul_right (hc.2 r hr hS d) M

theorem eventual_gen {W : Set ℝ} (hW : MeasurableSet W) (h : ℝ) (hE : MeasurableSet (high h))
    (C : Finset ℝ) (r d : ℝ) (hS : (↑C : Set ℝ).PairwiseDisjoint (tube r))
    (hin : ∀ x ∈ C, tube r x ⊆ W \ high h) :
    margins W h d + tents C r d ≤ overlap (high h) W d + volume (domain W d) := by
  rw [identity hW hE d, margins]
  gcongr
  exact tents_le_low' W (high h) C r d hS hin

/-! ## Analytic part -/

open ComplexConjugate

theorem line_eq : line = fun t : ℝ => ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
  funext t; apply Complex.ext <;> simp [line]

theorem line_cont : Continuous line := by rw [line_eq]; fun_prop

@[simp] theorem line_re (t : ℝ) : (line t).re = 1 / 2 := rfl
@[simp] theorem line_im (t : ℝ) : (line t).im = t := rfl

theorem line_inj : Function.Injective line := by
  intro a b h; have := congrArg Complex.im h; simpa using this

theorem line_mem (t : ℝ) : line t ∈ strip := by
  simp only [strip, mem_ofPred_eq, line_re]; norm_num

theorem ne_one_of_strip {s : ℂ} (hs : s ∈ strip) : s ≠ 1 := by
  rintro rfl; simp [strip] at hs

theorem one_sub_ne_one_of_strip {s : ℂ} (hs : s ∈ strip) : 1 - s ≠ 1 := by
  intro h; have : s = 0 := by linear_combination -h
  subst this; simp [strip] at hs

theorem zeta_an {z : ℂ} (hz : z ≠ 1) : AnalyticAt ℂ riemannZeta z :=
  analyticOn_riemannZeta z hz

theorem zl_cont : Continuous fun t => riemannZeta (line t) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (zeta_an (ne_one_of_strip (line_mem t))).continuousAt.comp line_cont.continuousAt

theorem high_eq (b : ℝ) : high b = {t | Real.exp b < ‖riemannZeta (line t)‖} := by
  ext t
  simp only [high, mem_ofPred_eq]
  constructor
  · rintro ⟨hne, hlt⟩
    exact (Real.lt_log_iff_exp_lt (norm_pos_iff.mpr hne)).mp hlt
  · intro h
    have hpos : 0 < ‖riemannZeta (line t)‖ := (Real.exp_pos b).trans h
    exact ⟨norm_pos_iff.mp hpos, (Real.lt_log_iff_exp_lt hpos).mpr h⟩

theorem high_open (b : ℝ) : IsOpen (high b) := by
  rw [high_eq]; exact isOpen_lt continuous_const (continuous_norm.comp zl_cont)

theorem finite_strip (a b : ℝ) :
    {z ∈ strip | z.im ∈ Icc a b ∧ riemannZeta z = 0}.Finite := by
  have hK : IsCompact (Complex.equivRealProdCLM ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc a b)) :=
    Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
      (isCompact_Icc.prod isCompact_Icc)
  refine (hK.inter_riemannZetaZeros_finite).subset ?_
  rintro z ⟨hs, hi, hz⟩
  refine ⟨?_, hz⟩
  simp only [mem_preimage, Complex.equivRealProdCLM_apply, mem_prod, mem_Icc]
  exact ⟨⟨hs.1.le, hs.2.le⟩, hi⟩

theorem ord_fin {z : ℂ} (hz : z ≠ 1) : analyticOrderAt riemannZeta z ≠ ⊤ := by
  have h2 : analyticOrderAt riemannZeta 2 ≠ ⊤ := by
    rw [(zeta_an (by norm_num)).analyticOrderAt_eq_zero.mpr]
    · simp
    · exact riemannZeta_ne_zero_of_one_le_re (by norm_num)
  exact analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
    (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num) hz h2

theorem ord_conj {z : ℂ} (hz : z ≠ 1) :
    analyticOrderNatAt riemannZeta (conj z) = analyticOrderNatAt riemannZeta z := by
  have hz' : conj z ≠ 1 := by
    intro h; apply hz; have := congrArg conj h; simpa using this
  set n := analyticOrderNatAt riemannZeta z
  have hn : analyticOrderAt riemannZeta z = n := (Nat.cast_analyticOrderNatAt (ord_fin hz)).symm
  obtain ⟨g, hga, hg0, hgeq⟩ := ((zeta_an hz).analyticOrderAt_eq_natCast).mp hn
  have hconj : Tendsto (fun w : ℂ => conj w) (𝓝 (conj z)) (𝓝 z) := by
    have := (Complex.continuous_conj.tendsto (conj z))
    simpa using this
  have key : analyticOrderAt riemannZeta (conj z) = n := by
    rw [(zeta_an hz').analyticOrderAt_eq_natCast]
    refine ⟨fun w => conj (g (conj w)), ?_, ?_, ?_⟩
    · rw [Complex.analyticAt_iff_eventually_differentiableAt] at hga ⊢
      filter_upwards [hconj.eventually hga] with w hw
      have := hw.conj_conj
      simp only [Complex.conj_conj] at this
      exact this
    · simpa using hg0
    · filter_upwards [hconj.eventually hgeq] with w hw
      have e : riemannZeta w = conj (riemannZeta (conj w)) := by
        rw [← riemannZeta_conj, Complex.conj_conj]
      rw [e, hw]
      simp
  unfold analyticOrderNatAt
  rw [key]; rfl

/-- The canonical fitting field `ζ(s) ζ(1 - s)`. -/
def F0 : ℂ → ℂ := riemannZeta * fun s => riemannZeta (1 - s)

theorem F0_an : AnalyticOnNhd ℂ F0 strip := by
  intro s hs
  exact (zeta_an (ne_one_of_strip hs)).mul
    ((zeta_an (one_sub_ne_one_of_strip hs)).comp (analyticAt_const.sub analyticAt_id))

theorem F0_line (t : ℝ) : F0 (line t) = ((‖riemannZeta (line t)‖ ^ 2 : ℝ) : ℂ) := by
  have e : 1 - line t = conj (line t) := by
    apply Complex.ext <;> simp [line]; norm_num
  simp only [F0, Pi.mul_apply]
  rw [e, riemannZeta_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem F0_set (b : ℝ) : {t | Real.exp (2 * b) < (F0 (line t)).re} = high b := by
  rw [high_eq]
  ext t
  simp only [mem_ofPred_eq, F0_line, Complex.ofReal_re]
  rw [two_mul, Real.exp_add, pow_two]
  exact (mul_self_lt_mul_self_iff (Real.exp_pos b).le (norm_nonneg _)).symm

theorem F0_fits (W : Set ℝ) (h : ℝ) : fits W h F0 := by
  refine ⟨F0_an, fun t => by rw [F0_line, Complex.ofReal_im], fun b _ U _ _ d _ => by rw [F0_set]⟩

theorem overlap_pos (E : Set ℝ) (t ε : ℝ) (hε : 0 < ε) (hJ : Ioo (t - ε) (t + ε) ⊆ E) :
    0 < overlap E (Ioo (t - ε) (t + ε)) ε := by
  have hsub : Ioo (t - ε) t ⊆ {s | s ∈ Ioo (t - ε) (t + ε) ∧ s + ε ∈ Ioo (t - ε) (t + ε) ∧
      s ∈ E ∧ s + ε ∈ E} := by
    intro s hs
    have h1 : s ∈ Ioo (t - ε) (t + ε) := ⟨hs.1, by linarith [hs.2]⟩
    have h2 : s + ε ∈ Ioo (t - ε) (t + ε) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ⟨h1, h2, hJ h1, hJ h2⟩
  unfold overlap
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]; simpa using hε

theorem overlap_zero (E J : Set ℝ) (d : ℝ) (hJ : ∀ s ∈ J, s ∉ E) : overlap E J d = 0 := by
  unfold overlap
  have : {s | s ∈ J ∧ s + d ∈ J ∧ s ∈ E ∧ s + d ∈ E} = ∅ := by
    ext s; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨h1, -, h3, -⟩; exact hJ s h1 h3
  rw [this, measure_empty]

theorem unique_line {W : Set ℝ} (hWo : IsOpen W) {h : ℝ} {F : ℂ → ℂ} (hF : fits W h F) :
    ∀ t ∈ W ∩ high h, F (line t) = F0 (line t) := by
  obtain ⟨hFan, hFim, hFov⟩ := hF
  set g : ℝ → ℝ := fun t => (F (line t)).re
  set f : ℝ → ℝ := fun t => ‖riemannZeta (line t)‖ ^ 2
  have gc : Continuous g := by
    refine Complex.continuous_re.comp ?_
    rw [continuous_iff_continuousAt]
    intro t
    exact (hFan _ (line_mem t)).continuousAt.comp line_cont.continuousAt
  have fc : Continuous f := (continuous_norm.comp zl_cont).pow 2
  have hfset : ∀ b, high b = {t | Real.exp (2 * b) < f t} := by
    intro b; rw [← F0_set]; ext t; simp only [mem_ofPred_eq, f]; rw [F0_line, Complex.ofReal_re]
  -- a separation lemma
  have sep : ∀ c, Real.exp (2 * h) < c → ∀ t ∈ W, ∀ (P Q : ℝ → ℝ), Continuous P → Continuous Q →
      ((P = g ∧ Q = f) ∨ (P = f ∧ Q = g)) → P t < c → c < Q t → False := by
    intro c hc t ht P Q hP hQ hPQ h1 h2
    have cpos : 0 < c := (Real.exp_pos _).trans hc
    set b := Real.log c / 2
    have hb : Real.exp (2 * b) = c := by
      simp only [b]; rw [show 2 * (Real.log c / 2) = Real.log c by ring, Real.exp_log cpos]
    have hhb : h ≤ b := by
      have := (Real.lt_log_iff_exp_lt cpos).mpr hc
      simp only [b]; linarith
    have hop : IsOpen (W ∩ P ⁻¹' Iio c ∩ Q ⁻¹' Ioi c) :=
      (hWo.inter (isOpen_Iio.preimage hP)).inter (isOpen_Ioi.preimage hQ)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hop t ⟨⟨ht, h1⟩, h2⟩
    rw [Real.ball_eq_Ioo] at hball
    have hJW : Ioo (t - ε) (t + ε) ⊆ W := fun s hs => (hball hs).1.1
    have hov := hFov b hhb _ isOpen_Ioo hJW ε hε
    rw [hfset b, hb] at hov
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [overlap_zero _ _ _ (fun s hs => by
          have := (hball hs).1.2; simp only [mem_preimage, mem_Iio] at this
          simp only [mem_ofPred_eq, not_lt]; exact this.le)] at hov
      have := overlap_pos {t | c < f t} t ε hε (fun s hs => (hball hs).2)
      rw [← hov] at this; exact lt_irrefl _ this
    · rw [overlap_zero {t | c < f t} _ _ (fun s hs => by
          have := (hball hs).1.2; simp only [mem_preimage, mem_Iio] at this
          simp only [mem_ofPred_eq, not_lt]; exact this.le)] at hov
      have := overlap_pos {t | c < (F (line t)).re} t ε hε (fun s hs => (hball hs).2)
      rw [hov] at this; exact lt_irrefl _ this
  intro t ⟨htW, htH⟩
  have hft : Real.exp (2 * h) < f t := by
    have := htH; rw [hfset h] at this; exact this
  have hgf : g t = f t := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact sep ((max (g t) (Real.exp (2 * h)) + f t) / 2)
        (by have := le_max_right (g t) (Real.exp (2 * h)); linarith) t htW g f gc fc
        (Or.inl ⟨rfl, rfl⟩) (by have := le_max_left (g t) (Real.exp (2 * h)); linarith)
        (by have := max_lt hlt hft; linarith)
    · exact sep ((f t + g t) / 2) (by linarith) t htW f g fc gc (Or.inr ⟨rfl, rfl⟩)
        (by linarith) (by linarith)
  apply Complex.ext
  · rw [F0_line, Complex.ofReal_re]; exact hgf
  · rw [F0_line, Complex.ofReal_im]; exact hFim t

theorem strip_open : IsOpen strip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem strip_conv : Convex ℝ strip :=
  (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)

theorem unique {W : Set ℝ} (hWo : IsOpen W) {h : ℝ} (hact : (W ∩ high h).Nonempty)
    {F : ℂ → ℂ} (hF : fits W h F) : EqOn F F0 strip := by
  obtain ⟨t0, ht0⟩ := hact
  have hl := unique_line hWo hF
  have hopen : IsOpen (W ∩ high h) := hWo.inter (high_open h)
  have ev : ∀ᶠ t in 𝓝[≠] t0, F (line t) = F0 (line t) :=
    eventually_nhdsWithin_of_eventually_nhds
      (Filter.eventually_of_mem (hopen.mem_nhds ht0) hl)
  have tend : Tendsto line (𝓝[≠] t0) (𝓝[≠] (line t0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((line_cont.tendsto t0).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => line_inj.ne ht)
  exact hF.1.eqOn_of_preconnected_of_frequently_eq F0_an strip_conv.isPreconnected
    (line_mem t0) (tend.frequently ev.frequently)

/-! ## Counting with multiplicity -/

theorem weight_supp_fin (t : ℝ) : (Function.support (weight riemannZeta t)).Finite := by
  have hinj : Function.Injective (fun x : ℝ => (⟨x, t⟩ : ℂ)) := by
    intro a b h; have := congrArg Complex.re h; simpa using this
  refine ((finite_strip t t).preimage hinj.injOn).subset ?_
  intro x hx
  simp only [Function.mem_support, weight] at hx
  split_ifs at hx with h1
  · refine ⟨⟨h1.1, h1.2⟩, ⟨le_refl t, le_refl t⟩, ?_⟩
    exact apply_eq_zero_of_analyticOrderNatAt_ne_zero hx
  · exact absurd rfl hx

theorem ord_reflect {s : ℂ} (hs : s ∈ strip) :
    analyticOrderAt (fun s => riemannZeta (1 - s)) s = analyticOrderAt riemannZeta (1 - s) := by
  have := analyticOrderAt_comp_of_deriv_ne_zero (f := riemannZeta) (g := fun s : ℂ => 1 - s)
    (z₀ := s) (analyticAt_const.sub analyticAt_id) (by simp)
  exact this

theorem weight_F0 (t x : ℝ) :
    weight F0 t x = weight riemannZeta t x + weight riemannZeta t (1 - x) := by
  unfold weight
  by_cases hx : 0 < x ∧ x < 1
  · have hx' : 0 < 1 - x ∧ 1 - x < 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [if_pos hx, if_pos hx, if_pos hx']
    set s : ℂ := ⟨x, t⟩
    have hs : s ∈ strip := ⟨hx.1, hx.2⟩
    have h1s : 1 - s ≠ 1 := one_sub_ne_one_of_strip hs
    have hfin2 : analyticOrderAt (fun s => riemannZeta (1 - s)) s ≠ ⊤ := by
      rw [ord_reflect hs]; exact ord_fin h1s
    unfold F0
    rw [analyticOrderNatAt_mul (zeta_an (ne_one_of_strip hs))
      (show AnalyticAt ℂ (fun s => riemannZeta (1 - s)) s from
        (zeta_an h1s).comp (analyticAt_const.sub analyticAt_id)) (ord_fin (ne_one_of_strip hs))
      hfin2]
    congr 1
    have e : 1 - s = conj (⟨1 - x, t⟩ : ℂ) := by
      apply Complex.ext <;> simp [s]
    have hne : (⟨1 - x, t⟩ : ℂ) ≠ 1 := ne_one_of_strip (show (⟨1 - x, t⟩ : ℂ) ∈ strip from hx')
    unfold analyticOrderNatAt
    rw [ord_reflect hs]
    have := ord_conj hne
    unfold analyticOrderNatAt at this
    rw [e, this]
  · have hx' : ¬ (0 < 1 - x ∧ 1 - x < 1) := by
      rintro ⟨a, b⟩; exact hx ⟨by linarith, by linarith⟩
    rw [if_neg hx, if_neg hx, if_neg hx']

theorem countAt_F0 (t : ℝ) : countAt F0 t = 2 * countAt riemannZeta t := by
  unfold countAt
  have hfin := weight_supp_fin t
  have hfin2 : (Function.support (fun x => weight riemannZeta t (1 - x))).Finite :=
    (hfin.preimage (sub_right_injective (b := (1 : ℝ))).injOn).subset (fun x hx => hx)
  rw [show (fun x => weight F0 t x) = fun x => weight riemannZeta t x +
    weight riemannZeta t (1 - x) from funext (weight_F0 t)]
  rw [finsum_add_distrib hfin hfin2]
  have := finsum_comp_equiv (Equiv.subLeft (1 : ℝ)) (f := weight riemannZeta t)
  simp only [Equiv.subLeft_apply] at this
  rw [this, two_mul]

theorem count_pos {z : ℂ} (hs : z ∈ strip) (hz : riemannZeta z = 0) :
    1 ≤ countAt riemannZeta z.im := by
  unfold countAt
  refine le_trans ?_ (single_le_finsum z.re (weight_supp_fin z.im) (fun _ => Nat.zero_le _))
  unfold weight
  rw [if_pos ⟨hs.1, hs.2⟩]
  have hne1 := ne_one_of_strip hs
  have h0 : analyticOrderAt riemannZeta z ≠ 0 := (zeta_an hne1).analyticOrderAt_ne_zero.mpr hz
  have ht := ord_fin hne1
  have : analyticOrderNatAt riemannZeta (⟨z.re, z.im⟩ : ℂ) ≠ 0 := by
    rw [Complex.eta]
    unfold analyticOrderNatAt
    intro h
    rcases ENat.toNat_eq_zero.mp h with h | h
    · exact h0 h
    · exact ht h
  omega

theorem countAt_congr {F : ℂ → ℂ} (hF : EqOn F F0 strip) (t : ℝ) :
    countAt F t = countAt F0 t := by
  unfold countAt
  congr 1
  funext x
  unfold weight
  split_ifs with hx
  · have hs : (⟨x, t⟩ : ℂ) ∈ strip := ⟨hx.1, hx.2⟩
    unfold analyticOrderNatAt
    rw [analyticOrderAt_congr (Filter.eventually_of_mem (strip_open.mem_nhds hs) hF)]
  · rfl

end OMA.X191w4C

open OMA.S_mo_396531 OMA.X191w4C in
theorem OMA.solution : type_of% @OMA.S_mo_396531.main := by
  intro T θ y hT _ _ W
  have hL : 0 < (Real.log T) ^ θ := Real.rpow_pos_of_pos (Real.log_pos hT) θ
  set L := (Real.log T) ^ θ
  have hWdef : W = Ioo (y - L / 2) (y + L / 2) := rfl
  have hWo : IsOpen W := by rw [hWdef]; exact isOpen_Ioo
  have hWm : MeasurableSet W := hWo.measurableSet
  have hE : ∀ h, MeasurableSet (high h) := fun h => (high_open h).measurableSet
  have hZfin : {t | t ∈ W ∧ ∃ z ∈ strip, z.im = t ∧ riemannZeta z = 0}.Finite := by
    refine ((finite_strip (y - L / 2) (y + L / 2)).image Complex.im).subset ?_
    rintro t ⟨htW, z, hs, him, hz⟩
    rw [hWdef] at htW
    exact ⟨z, ⟨hs, by rw [him]; exact Ioo_subset_Icc_self htW, hz⟩, him⟩
  have hCsub : {t | t ∈ W ∧ riemannZeta (line t) = 0} ⊆
      {t | t ∈ W ∧ ∃ z ∈ strip, z.im = t ∧ riemannZeta z = 0} :=
    fun t ⟨htW, hz⟩ => ⟨htW, line t, line_mem t, line_im t, hz⟩
  have hCfin : {t | t ∈ W ∧ riemannZeta (line t) = 0}.Finite := hZfin.subset hCsub
  have act_iff : ∀ h, active W h ↔ (W ∩ high h).Nonempty := by
    intro h
    constructor
    · rintro ⟨d, _, hpos⟩
      obtain ⟨t, ht1, -, ht3, -⟩ := nonempty_of_measure_ne_zero hpos.ne'
      exact ⟨t, ht1, ht3⟩
    · rintro ⟨t, ht⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hWo.inter (high_open h)) t ht
      rw [Real.ball_eq_Ioo] at hball
      refine ⟨ε, hε, lt_of_lt_of_le (overlap_pos (high h) t ε hε fun s hs => (hball hs).2) ?_⟩
      unfold overlap
      exact measure_mono fun s ⟨a, b, c, d⟩ => ⟨(hball a).1, (hball b).1, c, d⟩
  have exists_act : ∃ h, active W h := by
    have hinf : W.Infinite := by rw [hWdef]; exact Ioo_infinite (by linarith)
    obtain ⟨t, htW, htC⟩ := (hinf.sdiff hCfin).nonempty
    have hne : riemannZeta (line t) ≠ 0 := fun h0 => htC ⟨htW, h0⟩
    refine ⟨Real.log ‖riemannZeta (line t)‖ - 1, (act_iff _).mpr ⟨t, htW, hne, by linarith⟩⟩
  have hEq : ∀ h, active W h → ∀ F, fits W h F → EqOn F F0 strip :=
    fun h hact F hF => unique hWo ((act_iff h).mp hact) hF
  have countF : ∀ h, active W h → ∀ F, fits W h F → ∀ t,
      countAt F t = 2 * countAt riemannZeta t := fun h hact F hF t => by
    rw [countAt_congr (hEq h hact F hF), countAt_F0]
  have recF : ∀ h, active W h → ∀ F, fits W h F → recovered F = countAt riemannZeta :=
    fun h hact F hF => by
      funext t; unfold recovered; rw [countF h hact F hF t]; omega
  refine ⟨?_, act_iff, exists_act, ?_, finite_strip, ?_⟩
  · refine ⟨hZfin.toFinset, hCfin.toFinset, fun t => by simp, fun t => by simp, fun h => ?_⟩
    set Z := hZfin.toFinset
    set C := hCfin.toFinset
    have hCZ : C ⊆ Z := by
      intro t ht; simp only [C, Z, Finite.mem_toFinset] at ht ⊢; exact hCsub ht
    have hpos : ∀ x ∈ Z, 1 ≤ countAt riemannZeta x := by
      intro x hx
      simp only [Z, Finite.mem_toFinset] at hx
      obtain ⟨-, z, hs, rfl, hz⟩ := hx
      exact count_pos hs hz
    refine ⟨comparison_gen hWm h (hE h) Z, weighted_gen hWm h (hE h) Z hpos,
      comparison_gen hWm h (hE h) C, ?_⟩
    have e1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → r < |x - y| / 2 := by
      rw [eventually_all_finset]; intro x _; rw [eventually_all_finset]; intro y _
      by_cases hxy : x = y
      · exact Eventually.of_forall fun _ h => absurd hxy h
      · have : 0 < |x - y| / 2 := by
          have := abs_pos.mpr (sub_ne_zero.mpr hxy); linarith
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds this)] with r hr _ using hr
    have e2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c ∈ C, tube r c ⊆ W \ high h := by
      rw [eventually_all_finset]; intro c hc
      simp only [C, Finite.mem_toFinset, mem_ofPred_eq] at hc
      have hop : IsOpen (W ∩ {t | ‖riemannZeta (line t)‖ < Real.exp h}) :=
        hWo.inter (isOpen_lt (continuous_norm.comp zl_cont) continuous_const)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hop c
        ⟨hc.1, by simp only [mem_ofPred_eq]; rw [hc.2, norm_zero]; exact Real.exp_pos h⟩
      rw [Real.ball_eq_Ioo] at hball
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hε)] with r hr
      intro s hs
      have hs' : s ∈ Ioo (c - ε) (c + ε) := by
        simp only [tube, mem_Ioo, mem_Iio] at hs hr ⊢; constructor <;> linarith [hs.1, hs.2]
      obtain ⟨h1, h2⟩ := hball hs'
      refine ⟨h1, fun hh => ?_⟩
      rw [high_eq] at hh
      simp only [mem_ofPred_eq] at h2 hh
      linarith
    have e3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    filter_upwards [e1, e2, e3] with r h1 h2 _
    have hZd : (↑Z : Set ℝ).PairwiseDisjoint (tube r) := by
      intro x hx y hy hxy
      refine Set.disjoint_left.mpr fun s hsx hsy => ?_
      have := h1 x hx y hy hxy
      simp only [tube, mem_Ioo] at hsx hsy
      have : |x - y| < 2 * r := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      linarith
    refine ⟨hZd, fun d => eventual_gen hWm h (hE h) C r d ?_ h2⟩
    exact hZd.subset (by exact_mod_cast hCZ)
  · constructor
    · intro hm
      obtain ⟨h, hact⟩ := exists_act
      refine ⟨h, F0, hact, F0_fits W h, ?_⟩
      rw [recF h hact F0 (F0_fits W h)]; exact hm
    · rintro ⟨h, F, hact, hF, hm⟩
      rw [recF h hact F hF] at hm; exact hm
  · intro h hact
    refine ⟨⟨F0, F0_fits W h⟩, fun F hF => ⟨fun b => ?_, countF h hact F hF, fun K => ?_⟩, ?_⟩
    · rw [← F0_set]; ext t; simp only [mem_ofPred_eq]
      rw [hEq h hact F hF (line_mem t)]
    · rw [recF h hact F hF]
    · constructor
      · intro hm
        refine ⟨F0, F0_fits W h, ?_⟩
        rw [recF h hact F0 (F0_fits W h)]; exact hm
      · rintro ⟨F, hF, hm⟩
        rw [recF h hact F hF] at hm; exact hm
