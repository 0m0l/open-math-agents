import OMAStatements.S_mo_483648

/-!
The maximal ergodic inequality gives a pointwise lower bound on the ratio of visit counts.
Applied to signed indicators of the two occupancy tails, it also compares their measures.
-/

open MeasureTheory Set Filter Function Topology
open scoped ENNReal
open OMA.S_mo_483648

namespace OMA.OccupancyQuantiles

variable {X : Type} {T : X → X}

private noncomputable def ind (A : Set X) : X → ℝ := A.indicator 1

private lemma ind_nonneg (A : Set X) (x : X) : 0 ≤ ind A x := by
  by_cases hx : x ∈ A <;> simp [ind, hx]

private lemma ind_le_one (A : Set X) (x : X) : ind A x ≤ 1 := by
  by_cases hx : x ∈ A <;> simp [ind, hx]

private lemma ind_mono {A B : Set X} (h : A ⊆ B) (x : X) : ind A x ≤ ind B x := by
  by_cases hx : x ∈ A
  · simp [ind, hx, h hx]
  · simpa [ind, hx] using ind_nonneg B x

variable [MeasurableSpace X] {μ : Measure X}

private lemma measurable_ind {A : Set X} (hA : MeasurableSet A) : Measurable (ind A) :=
  measurable_const.indicator hA

private lemma integrable_ind {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) :
    Integrable (ind A) μ :=
  (integrable_indicator_iff hA).2 (integrableOn_const hμA)

private lemma measurable_sum (hT : Measurable T) {f : X → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (birkhoffSum T f n) := by
  unfold birkhoffSum
  exact Finset.measurable_sum _ fun k _ => hf.comp (hT.iterate k)

private def positiveSet (T : X → X) (f : X → ℝ) : Set X :=
  {x | ∃ n : ℕ, 0 < birkhoffSum T f n x}

private lemma measurable_positiveSet (hT : Measurable T) {f : X → ℝ} (hf : Measurable f) :
    MeasurableSet (positiveSet T f) := by
  classical
  rw [positiveSet, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const (measurable_sum hT hf n)

private noncomputable def runningMax (T : X → X) (f : X → ℝ) : ℕ → X → ℝ
  | 0 => 0
  | n + 1 => fun x => max 0 (f x + runningMax T f n (T x))

omit [MeasurableSpace X] in
private lemma runningMax_mono (f : X → ℝ) (x : X) : Monotone (fun n => runningMax T f n x) := by
  apply monotone_nat_of_le_succ
  suffices ∀ n y, runningMax T f n y ≤ runningMax T f (n + 1) y from fun n => this n x
  intro n
  induction n with
  | zero => intro y; exact le_max_left _ _
  | succ n ih =>
    intro y
    exact max_le_max_left 0 (add_le_add_right (ih (T y)) _)

omit [MeasurableSpace X] in
private lemma sum_le_runningMax (f : X → ℝ) (x : X) {k n : ℕ} (hkn : k ≤ n) :
    birkhoffSum T f k x ≤ runningMax T f n x := by
  induction n generalizing k x with
  | zero => simp [Nat.eq_zero_of_le_zero hkn, runningMax]
  | succ n ih =>
    cases k with
    | zero => simp [runningMax]
    | succ k =>
      rw [birkhoffSum_succ', runningMax]
      exact (add_le_add_right (ih (T x) (Nat.le_of_succ_le_succ hkn)) _).trans (le_max_right _ _)

omit [MeasurableSpace X] in
private lemma runningMax_eq_sum (f : X → ℝ) (n : ℕ) (x : X) :
    ∃ k ≤ n, runningMax T f n x = birkhoffSum T f k x := by
  induction n generalizing x with
  | zero => exact ⟨0, le_rfl, by simp [runningMax]⟩
  | succ n ih =>
    obtain ⟨k, hk, h⟩ := ih (T x)
    by_cases h₀ : 0 ≤ f x + runningMax T f n (T x)
    · exact ⟨k + 1, Nat.succ_le_succ hk, by
        change max 0 (f x + runningMax T f n (T x)) = _
        rw [max_eq_right h₀, h, birkhoffSum_succ']⟩
    · exact ⟨0, Nat.zero_le _, by
        change max 0 (f x + runningMax T f n (T x)) = _
        rw [max_eq_left (le_of_not_ge h₀), birkhoffSum_zero]⟩

/-- The maximal ergodic inequality for an integrable function. -/
private lemma maximal_inequality (hT : MeasurePreserving T μ μ) {f : X → ℝ}
    (hf : Measurable f) (hfi : Integrable f μ) :
    0 ≤ ∫ x in positiveSet T f, f x ∂μ := by
  classical
  let M := runningMax T f
  have hm : ∀ n, Measurable (M n) := by
    intro n
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact measurable_const.max (hf.add (ih.comp hT.measurable))
  have hic {g : X → ℝ} (hg : Integrable g μ) : Integrable (g ∘ T) μ :=
    (hT.map_eq.symm ▸ hg).comp_measurable hT.measurable
  have hi : ∀ n, Integrable (M n) μ := by
    intro n
    induction n with
    | zero => exact integrable_zero _ _ _
    | succ n ih => exact (integrable_zero _ _ _).sup (hfi.add (hic ih))
  let E (n : ℕ) := {x | 0 < M n x}
  have he (n : ℕ) : MeasurableSet (E n) := measurableSet_lt measurable_const (hm n)
  have hnonneg (n : ℕ) : 0 ≤ ∫ x, (E n).indicator f x ∂μ := by
    have hcomp : (∫ x, M n (T x) ∂μ) = ∫ x, M n x ∂μ := by
      have hh : AEStronglyMeasurable (M n) (Measure.map T μ) :=
        (hm n).stronglyMeasurable.aestronglyMeasurable
      simpa only [hT.map_eq] using (integral_map hT.measurable.aemeasurable hh).symm
    have hp : (fun x => M n x - M n (T x)) ≤ (E n).indicator f := by
      intro x
      change M n x - M n (T x) ≤ (E n).indicator f x
      have hn (y : X) : 0 ≤ M n y := runningMax_mono f y (Nat.zero_le n)
      cases n with
      | zero => simp [E, M, runningMax]
      | succ n =>
        by_cases hx : x ∈ E (n + 1)
        · have hx' : 0 < max 0 (f x + M n (T x)) := hx
          have heq : M (n + 1) x = f x + M n (T x) := by
            exact max_eq_right (le_of_lt (by simpa only [lt_sup_iff, lt_irrefl, false_or] using hx'))
          rw [Set.indicator_of_mem hx, heq]
          have hmono : M n (T x) ≤ M (n + 1) (T x) := runningMax_mono f _ (Nat.le_succ n)
          linarith
        · rw [Set.indicator_of_notMem hx]
          have hx' : M (n + 1) x ≤ 0 := le_of_not_gt hx
          linarith [hn (T x)]
    have hb := integral_mono ((hi n).sub (hic (hi n))) (hfi.indicator (he n)) hp
    change (∫ x, M n x - (M n ∘ T) x ∂μ) ≤ _ at hb
    rwa [integral_sub (hi n) (hic (hi n)), Function.comp_def, hcomp, sub_self] at hb
  have hlimit : Tendsto (fun n => ∫ x, (E n).indicator f x ∂μ) atTop
      (𝓝 (∫ x, (positiveSet T f).indicator f x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => |f x|)
    · exact Eventually.of_forall fun n => (hfi.indicator (he n)).aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ fun x => by
        by_cases hx : x ∈ E n <;> simp [hx, Real.norm_eq_abs]
    · exact hfi.abs
    · apply ae_of_all
      intro x
      apply tendsto_nhds_of_eventually_eq
      by_cases hx : x ∈ positiveSet T f
      · obtain ⟨k, hk⟩ := show ∃ k, 0 < birkhoffSum T f k x from hx
        filter_upwards [eventually_ge_atTop k] with n hn
        have : x ∈ E n := hk.trans_le (sum_le_runningMax f x hn)
        simp [hx, this]
      · exact Eventually.of_forall fun n => by
          have hn : x ∉ E n := fun h => by
            obtain ⟨k, _, hk⟩ := runningMax_eq_sum f n x
            exact hx ⟨k, hk ▸ h⟩
          simp [hx, hn]
  rw [← integral_indicator (measurable_positiveSet hT.measurable hf)]
  exact ge_of_tendsto hlimit (Eventually.of_forall hnonneg)

/-- If an integrable function has positive integral, ergodicity and the maximal inequality
for its negative give an almost-everywhere lower bound on its partial sums. -/
private lemma ae_sums_bddBelow (hT : Ergodic T μ) {f : X → ℝ} (hf : Measurable f)
    (hfi : Integrable f μ) (hpos : 0 < ∫ x, f x ∂μ) :
    ∀ᵐ x ∂μ, ∃ a : ℝ, ∀ n, a ≤ birkhoffSum T f n x := by
  classical
  let D : Set X := {x | ∃ j : ℕ, ∀ n : ℕ, -(j : ℝ) ≤ birkhoffSum T f n x}
  have hD (x : X) : x ∈ D ↔ ∃ a : ℝ, ∀ n, a ≤ birkhoffSum T f n x := by
    refine ⟨fun ⟨j, hj⟩ => ⟨-j, hj⟩, fun ⟨a, ha⟩ => ?_⟩
    obtain ⟨j, hj⟩ := exists_nat_gt (-a)
    exact ⟨j, fun n => (by linarith : -(j : ℝ) ≤ a).trans (ha n)⟩
  have hm : MeasurableSet D := by
    change MeasurableSet {x | ∃ j : ℕ, ∀ n : ℕ, -(j : ℝ) ≤ birkhoffSum T f n x}
    rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun j => ?_
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le measurable_const
      (measurable_sum hT.measurable hf n)
  have hinv : T ⁻¹' D = D := by
    ext x
    change T x ∈ D ↔ x ∈ D
    rw [hD, hD]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨min 0 (f x + a), fun n => ?_⟩
      cases n with
      | zero => simp
      | succ n =>
        rw [birkhoffSum_succ']
        exact (min_le_right _ _).trans (add_le_add_right (ha n) _)
    · rintro ⟨a, ha⟩
      refine ⟨a - f x, fun n => ?_⟩
      have hn := ha (n + 1)
      rw [birkhoffSum_succ'] at hn
      linarith
  rcases hT.toPreErgodic.ae_mem_or_ae_notMem hm hinv with h | h
  · exact h.mono fun x hx => (hD x).1 hx
  · exfalso
    have he : ∀ᵐ x ∂μ, x ∈ positiveSet T (-f) := by
      refine h.mono fun x hx => ?_
      have hn : ¬ ∀ n, (0 : ℝ) ≤ birkhoffSum T f n x := fun hh => hx ((hD x).2 ⟨0, hh⟩)
      push Not at hn
      obtain ⟨n, hn⟩ := hn
      exact ⟨n, by rw [birkhoffSum_neg]; linarith⟩
    have hmax := maximal_inequality hT.toMeasurePreserving hf.neg hfi.neg
    rw [← integral_indicator (measurable_positiveSet hT.measurable hf.neg)] at hmax
    have heq : (positiveSet T (-f)).indicator (-f) =ᵐ[μ] -f :=
      he.mono fun _ hx => Set.indicator_of_mem hx _
    rw [integral_congr_ae heq] at hmax
    change 0 ≤ ∫ x, -f x ∂μ at hmax
    rw [integral_neg] at hmax
    exact (not_le_of_gt hpos) (by linarith)

omit [MeasurableSpace X] in
private lemma sum_ind_mono (A : Set X) (x : X) : Monotone (fun n => birkhoffSum T (ind A) n x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [birkhoffSum_succ]
  linarith [ind_nonneg A (T^[n] x)]

omit [MeasurableSpace X] in
private lemma sum_ind_tendsto {A : Set X} {x : X} (hx : ∃ᶠ n in atTop, T^[n] x ∈ A) :
    Tendsto (fun n => birkhoffSum T (ind A) n x) atTop atTop := by
  have h (m : ℕ) : ∃ n, (m : ℝ) ≤ birkhoffSum T (ind A) n x := by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨k, hk, hkA⟩ := frequently_atTop.1 hx n
      refine ⟨k + 1, ?_⟩
      have hkm : (m : ℝ) ≤ birkhoffSum T (ind A) k x := hn.trans (sum_ind_mono A x hk)
      have hki : ind A (T^[k] x) = 1 := Set.indicator_of_mem hkA _
      rw [birkhoffSum_succ, Nat.cast_succ, hki]
      exact add_le_add_left hkm 1
  refine tendsto_atTop.2 fun a => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt a
  obtain ⟨n, hn⟩ := h m
  exact eventually_atTop.2 ⟨n, fun k hk => hm.le.trans (hn.trans (sum_ind_mono A x hk))⟩

private lemma ae_frequent_visits (hT : Ergodic T μ) (hc : Conservative T μ) {A : Set X}
    (hA : MeasurableSet A) (hμA : 0 < μ A) : ∀ᵐ x ∂μ, ∃ᶠ n in atTop, T^[n] x ∈ A := by
  classical
  let R : Set X := {x | ∃ᶠ n in atTop, T^[n] x ∈ A}
  have hm : MeasurableSet R := by
    change MeasurableSet {x | ∃ᶠ n in atTop, T^[n] x ∈ A}
    simp only [frequently_atTop, Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_and]
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n => ?_
    exact (MeasurableSet.const _).inter (hA.preimage (hT.measurable.iterate n))
  have hinv : T ⁻¹' R = R := by
    ext x
    change (∃ᶠ n in atTop, T^[n] (T x) ∈ A) ↔ ∃ᶠ n in atTop, T^[n] x ∈ A
    conv_rhs => rw [← map_add_atTop_eq_nat 1, frequently_map]
    simp only [iterate_succ_apply]
  rcases hT.toPreErgodic.ae_mem_or_ae_notMem hm hinv with h | h
  · exact h
  · have hnot : ∀ᵐ x ∂μ, x ∉ A := by
      filter_upwards [h, hc.ae_mem_imp_frequently_image_mem hA.nullMeasurableSet] with x hx hrec
      exact fun ha => hx (hrec ha)
    exact (hμA.ne' (measure_eq_zero_iff_ae_notMem.2 hnot)).elim

omit [MeasurableSpace X] in
private lemma occ_eq_sum (A : Set X) (n : ℕ) (x : X) :
    occ T A n x = birkhoffSum T (ind A) n (T x) := by
  have heq : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [occ, heq, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [birkhoffSum, Nat.one_add, Nat.succ_eq_add_one, iterate_succ_apply, ind, Pi.one_def]

private lemma measurable_occ (hT : Measurable T) {A : Set X} (hA : MeasurableSet A) (n : ℕ) :
    Measurable (occ T A n) := by
  simp only [funext (occ_eq_sum (T := T) A n)]
  exact (measurable_sum hT (measurable_ind hA) n).comp hT

omit [MeasurableSpace X] in
private lemma occ_nonneg (A : Set X) (n : ℕ) (x : X) : 0 ≤ occ T A n x := by
  rw [occ_eq_sum, birkhoffSum]
  exact Finset.sum_nonneg fun k _ => ind_nonneg A _

omit [MeasurableSpace X] in
private lemma occ_le (A : Set X) (n : ℕ) (x : X) : occ T A n x ≤ n := by
  rw [occ_eq_sum, birkhoffSum]
  calc
    _ ≤ ∑ _ ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun k _ => ind_le_one A _
    _ = _ := by simp

omit [MeasurableSpace X] in
private lemma occ_iterate_lower (A : Set X) (n k : ℕ) (x : X) :
    occ T A n x - k ≤ occ T A n (T^[k] x) := by
  have hstep (y : X) : occ T A n y - 1 ≤ occ T A n (T y) := by
    rw [occ_eq_sum, occ_eq_sum]
    have heq := birkhoffSum_apply_sub_birkhoffSum T (ind A) n (T y)
    linarith [ind_nonneg A (T^[n] (T y)), ind_le_one A (T y)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', Nat.cast_succ]
    linarith [hstep (T^[k] x)]

private noncomputable def signedInd (A B : Set X) (r : ℝ) : X → ℝ :=
  fun x => ind A x - r * ind B x

private lemma measurable_signedInd {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (r : ℝ) : Measurable (signedInd A B r) :=
  (measurable_ind hA).sub (measurable_const.mul (measurable_ind hB))

private lemma integrable_signedInd {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hμA : μ A ≠ ∞) (hμB : μ B ≠ ∞) (r : ℝ) : Integrable (signedInd A B r) μ :=
  (integrable_ind hA hμA).sub ((integrable_ind hB hμB).const_mul r)

private lemma integral_signedInd {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hμA : μ A ≠ ∞) (hμB : μ B ≠ ∞) (r : ℝ) :
    ∫ x, signedInd A B r x ∂μ = μ.real A - r * μ.real B := by
  change (∫ x, ind A x - r * ind B x ∂μ) = _
  rw [integral_sub (integrable_ind hA hμA) ((integrable_ind hB hμB).const_mul r), integral_const_mul]
  simp only [ind, integral_indicator_one hA, integral_indicator_one hB]

omit [MeasurableSpace X] in
private lemma sum_signedInd (A B : Set X) (r : ℝ) (n : ℕ) (x : X) :
    birkhoffSum T (signedInd A B r) n x =
      birkhoffSum T (ind A) n x - r * birkhoffSum T (ind B) n x := by
  simp only [birkhoffSum, signedInd, Finset.sum_sub_distrib, Finset.mul_sum]

private lemma ae_signedSum_tendsto (hT : Ergodic T μ) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hμA : μ A ≠ ∞) (hμB : μ B ≠ ∞)
    (hBpos : 0 < μ B) (hvisits : ∀ᵐ x ∂μ, ∃ᶠ n in atTop, T^[n] x ∈ B)
    {r : ℝ} (hr : r < μ.real A / μ.real B) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffSum T (signedInd A B r) n x) atTop atTop := by
  obtain ⟨s, hrs, hs⟩ := exists_between hr
  have hBreal : 0 < μ.real B := ENNReal.toReal_pos hBpos.ne' hμB
  have hpos : 0 < ∫ x, signedInd A B s x ∂μ := by
    rw [integral_signedInd hA hB hμA hμB]
    exact sub_pos.2 ((lt_div_iff₀ hBreal).1 hs)
  filter_upwards [hvisits, ae_sums_bddBelow hT (measurable_signedInd hA hB s)
    (integrable_signedInd hA hB hμA hμB s) hpos] with x hx hbound
  obtain ⟨a, ha⟩ := hbound
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [tendsto_atTop.1 (sum_ind_tendsto hx) ((b - a) / (s - r))] with n hn
  have hh := (div_le_iff₀ (sub_pos.2 hrs)).1 hn
  have hna := ha n
  rw [sum_signedInd] at hna ⊢
  nlinarith only [hh, hna]

private def occTail (T : X → X) (A : Set X) (n : ℕ) (t : ℝ) : Set X :=
  A ∩ {x | t ≤ occ T A n x}

private lemma measurable_occTail (hT : Measurable T) {A : Set X} (hA : MeasurableSet A)
    (n : ℕ) (t : ℝ) : MeasurableSet (occTail T A n t) :=
  hA.inter (measurableSet_le measurable_const (measurable_occ hT hA n))

private lemma measureReal_tendsto_of_ae_eventually {C L : Set X} {S : ℕ → Set X}
    (hC : MeasurableSet C) (hμC : μ C ≠ ∞) (hL : MeasurableSet L)
    (hS : ∀ n, MeasurableSet (S n)) (hsub : ∀ n, S n ⊆ C)
    (h : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, (x ∈ S n ↔ x ∈ L)) :
    Tendsto (fun n => μ.real (S n)) atTop (𝓝 (μ.real L)) := by
  classical
  have ht : Tendsto (fun n => ∫ x, ind (S n) x ∂μ) atTop (𝓝 (∫ x, ind L x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (ind C)
    · exact Eventually.of_forall fun n =>
        (measurable_ind (hS n)).stronglyMeasurable.aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (ind_nonneg _ _)]
        exact ind_mono (hsub n) x
    · exact integrable_ind hC hμC
    · refine h.mono fun x hx => tendsto_nhds_of_eventually_eq ?_
      refine hx.mono fun n hn => ?_
      by_cases hxL : x ∈ L <;> simp [ind, hxL, hn]
  simpa only [ind, integral_indicator_one (hS _), integral_indicator_one hL] using ht

private lemma mass_le_iff {A : Set X} (hμA : μ A ≠ ∞) {C : Set X} (hCA : C ⊆ A)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ENNReal.ofReal γ * μ A ≤ μ C ↔ γ * μ.real A ≤ μ.real C := by
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμA.lt_top).ne
    (ne_top_of_le_ne_top hμA (measure_mono hCA)), ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ]
  rfl

private def thresholds (μ : Measure X) (T : X → X) (A : Set X) (γ : ℝ) (n : ℕ) : Set ℝ :=
  {t | 0 ≤ t ∧ ENNReal.ofReal γ * μ A ≤ μ (occTail T A n t)}

private lemma thresholds_nonempty {A : Set X} {γ : ℝ} (hγ : γ ≤ 1) (n : ℕ) :
    (thresholds μ T A γ n).Nonempty := by
  refine ⟨0, le_rfl, ?_⟩
  have heq : occTail T A n 0 = A := inter_eq_left.2 fun x _ => occ_nonneg A n x
  rw [heq]
  calc
    _ ≤ 1 * μ A := by gcongr; exact ENNReal.ofReal_le_one.2 hγ
    _ = _ := one_mul _

private lemma thresholds_bddAbove {A : Set X} {γ : ℝ} (hγ : 0 < γ) (hμA : 0 < μ A) (n : ℕ) :
    BddAbove (thresholds μ T A γ n) := by
  refine ⟨n, fun t ht => le_of_not_gt fun hnt => ?_⟩
  have heq : occTail T A n t = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro x hx
    exact (not_le_of_gt ((occ_le (T := T) A n x).trans_lt hnt)) hx.2
  have hpos : 0 < ENNReal.ofReal γ * μ A :=
    pos_iff_ne_zero.2 (mul_ne_zero (ENNReal.ofReal_ne_zero_iff.2 hγ) hμA.ne')
  have ht' := ht.2
  rw [heq, measure_empty] at ht'
  exact (not_le_of_gt hpos) ht'

private lemma theta_tendsto (hT : Measurable T) {A : Set X} (hA : MeasurableSet A)
    (hμApos : 0 < μ A) (hμA : μ A ≠ ∞) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1)
    (hvisits : ∀ᵐ x ∂μ, Tendsto (fun n => occ T A n x) atTop atTop) :
    Tendsto (theta μ T A γ) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  let t := max b 0
  have hlim : Tendsto (fun n => μ.real (occTail T A n t)) atTop (𝓝 (μ.real A)) := by
    refine measureReal_tendsto_of_ae_eventually hA hμA hA
      (fun n => measurable_occTail hT hA n t) (fun _ => inter_subset_left) ?_
    exact hvisits.mono fun x hx => (tendsto_atTop.1 hx t).mono fun n hn => by simp [occTail, hn]
  have hmul : γ * μ.real A < μ.real A := by
    have hpos : 0 < μ.real A := ENNReal.toReal_pos hμApos.ne' hμA
    simpa only [one_mul] using mul_lt_mul_of_pos_right hγ1 hpos
  refine ((tendsto_order.1 hlim).1 _ hmul).mono fun n hn => ?_
  have hmem : t ∈ thresholds μ T A γ n := ⟨le_max_right _ _,
    (mass_le_iff hμA inter_subset_left hγ.le).2 hn.le⟩
  exact (le_max_left b 0).trans (le_csSup (thresholds_bddAbove hγ hμApos n) hmem)

/-- A fixed orbit segment starting in the upper tail for `B` stays above the threshold
for the `A` count once the gap absorbs the change under the time shift. -/
private lemma ae_eventually_goodTail (hT : Ergodic T μ) {A B : Set X}
    {r d v : ℝ} (hr : 0 ≤ r) (hd : d < r * v) {q : ℕ → ℝ}
    (hq : Tendsto q atTop atTop)
    (hs : ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffSum T (signedInd A B r) n x) atTop atTop) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      x ∈ occTail T B n (v * q n) →
        x ∈ positiveSet T (signedInd (occTail T A n (d * q n)) (occTail T B n (v * q n)) r) := by
  have hshift := hT.toMeasurePreserving.quasiMeasurePreserving.ae hs
  filter_upwards [hs, hshift] with x hx hxshift
  obtain ⟨m, hm⟩ := (tendsto_atTop.1 hx 1).exists
  have hlarge := tendsto_atTop.1 hq ((m : ℝ) / (r * v - d))
  filter_upwards [tendsto_atTop.1 hxshift 0, hlarge] with n hn hgap hnB
  rw [sum_signedInd, ← occ_eq_sum, ← occ_eq_sum, sub_nonneg] at hn
  have hgap' := (div_le_iff₀ (sub_pos.2 hd)).1 hgap
  have hBn : v * q n ≤ occ T B n x := hnB.2
  refine ⟨m, (zero_lt_one.trans_le hm).trans_le ?_⟩
  apply Finset.sum_le_sum
  intro k hk
  have hk' : (k : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.1 hk).le
  have hlow : d * q n ≤ occ T A n (T^[k] x) := by
    have hb := mul_le_mul_of_nonneg_left hBn hr
    have hstep := occ_iterate_lower (T := T) A n k x
    nlinarith only [hn, hgap', hk', hstep, hb]
  have heq : ind (occTail T A n (d * q n)) (T^[k] x) = ind A (T^[k] x) := by
    by_cases ha : T^[k] x ∈ A <;> simp [ind, occTail, ha, hlow]
  change ind A (T^[k] x) - r * ind B (T^[k] x) ≤
    ind (occTail T A n (d * q n)) (T^[k] x) - r * ind (occTail T B n (v * q n)) (T^[k] x)
  rw [heq]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (ind_mono inter_subset_left _) hr) _

end OMA.OccupancyQuantiles

open OMA.OccupancyQuantiles

theorem OMA.solution : type_of% @OMA.S_mo_483648.main := by
  intro X _ μ T hT hrec A B hA hB hApos hAfin hBpos hBfin α β hα hαβ hβ c hc
  change c < μ.real A / μ.real B at hc
  have hAr : 0 < μ.real A := ENNReal.toReal_pos hApos.ne' hAfin.ne
  have hBr : 0 < μ.real B := ENNReal.toReal_pos hBpos.ne' hBfin.ne
  have hβpos : 0 < β := hα.trans hαβ
  let d := max c 0
  have hd0 : 0 ≤ d := le_max_right _ _
  have hd : d < μ.real A / μ.real B := max_lt hc (div_pos hAr hBr)
  have hβB : 0 < β * μ.real B := mul_pos hβpos hBr
  have hratio : α * μ.real A / (β * μ.real B) < μ.real A / μ.real B := by
    rw [div_lt_div_iff₀ hβB hBr]
    calc
      α * μ.real A * μ.real B < β * μ.real A * μ.real B :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hαβ hAr) hBr
      _ = _ := by ring
  obtain ⟨r, hr, hrR⟩ := exists_between (max_lt hd hratio)
  have hdr : d < r := (le_max_left _ _).trans_lt hr
  have hr0 : 0 < r := hd0.trans_lt hdr
  have hmargin : α * μ.real A < r * (β * μ.real B) :=
    (div_lt_iff₀ hβB).1 ((le_max_right _ _).trans_lt hr)
  obtain ⟨v, hdv, hv1⟩ := exists_between ((div_lt_iff₀ hr0).2 (by simpa using hdr) : d / r < 1)
  have hdvr : d < r * v := by rw [mul_comm]; exact (div_lt_iff₀ hr0).1 hdv
  have hcon : Conservative T μ := by
    refine ⟨hT.toMeasurePreserving.quasiMeasurePreserving, fun S hS hμS => ?_⟩
    obtain ⟨k, hk, hpos⟩ := hrec S hS (pos_iff_ne_zero.2 hμS)
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hpos.ne'
    exact ⟨x, hx.1, k, by omega, hx.2⟩
  have hvisits := ae_frequent_visits hT hcon hB hBpos
  have hocc : ∀ᵐ x ∂μ, Tendsto (fun n => occ T B n x) atTop atTop := by
    refine (hT.toMeasurePreserving.quasiMeasurePreserving.ae hvisits).mono fun x hx => ?_
    simpa only [occ_eq_sum] using sum_ind_tendsto hx
  let q := theta μ T B β
  have hq : Tendsto q atTop atTop := theta_tendsto hT.measurable hB hBpos hBfin.ne hβpos hβ hocc
  have hqpos : ∀ᶠ n in atTop, 0 < q n :=
    (tendsto_atTop.1 hq 1).mono fun _ hn => zero_lt_one.trans_le hn
  let U n := occTail T A n (d * q n)
  let V n := occTail T B n (v * q n)
  let E n := positiveSet T (signedInd (U n) (V n) r)
  have hU n : MeasurableSet (U n) := measurable_occTail hT.measurable hA _ _
  have hV n : MeasurableSet (V n) := measurable_occTail hT.measurable hB _ _
  have hE n : MeasurableSet (E n) :=
    measurable_positiveSet hT.measurable (measurable_signedInd (hU n) (hV n) r)
  have hUfin n : μ (U n) ≠ ∞ := ne_top_of_le_ne_top hAfin.ne (measure_mono inter_subset_left)
  have hVfin n : μ (V n) ≠ ∞ := ne_top_of_le_ne_top hBfin.ne (measure_mono inter_subset_left)
  have hVmass : ∀ᶠ n in atTop, β * μ.real B ≤ μ.real (V n) := by
    refine hqpos.mono fun n hqn => ?_
    have ht : v * q n < q n := by simpa only [one_mul] using mul_lt_mul_of_pos_right hv1 hqn
    have hsup : v * q n < sSup (thresholds μ T B β n) := ht
    obtain ⟨s, hs, hvs⟩ := (lt_csSup_iff (thresholds_bddAbove hβpos hBpos n)
      (thresholds_nonempty hβ.le n)).1 hsup
    apply (mass_le_iff hBfin.ne inter_subset_left hβpos.le).1
    exact hs.2.trans (measure_mono fun x hx => ⟨hx.1, hvs.le.trans hx.2⟩)
  have hcomparison (n : ℕ) : r * μ.real (V n ∩ E n) ≤ μ.real (U n) := by
    have hf := integrable_signedInd (hU n) (hV n) (hUfin n) (hVfin n) r
    have hmax := maximal_inequality hT.toMeasurePreserving (measurable_signedInd (hU n) (hV n) r) hf
    change 0 ≤ ∫ x in E n, signedInd (U n) (V n) r x ∂μ at hmax
    have hfin {S : Set X} (hS : μ S ≠ ∞) : (μ.restrict (E n)) S ≠ ∞ :=
      ne_top_of_le_ne_top hS (μ.restrict_le_self S)
    rw [integral_signedInd (hU n) (hV n) (hfin (hUfin n)) (hfin (hVfin n)),
      measureReal_restrict_apply (hU n), measureReal_restrict_apply (hV n)] at hmax
    exact (sub_nonneg.1 hmax).trans (measureReal_mono inter_subset_left (hUfin n))
  have hbad : Tendsto (fun n => μ.real (V n \ E n)) atTop (𝓝 0) := by
    have hs := ae_signedSum_tendsto hT hA hB hAfin.ne hBfin.ne hBpos hvisits hrR
    have hgood := ae_eventually_goodTail hT hr0.le hdvr hq hs
    simpa only [measureReal_empty] using
      (measureReal_tendsto_of_ae_eventually hB hBfin.ne MeasurableSet.empty
        (fun n => (hV n).diff (hE n)) (fun _ x hx => hx.1.1)
        (hgood.mono fun x hx => hx.mono fun n hn => by
          simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
          exact fun hv => hv.2 (hn hv.1)))
  have herror := (tendsto_order.1 hbad).2 _ (div_pos (sub_pos.2 hmargin) hr0)
  filter_upwards [hqpos, hVmass, herror] with n hn hv he
  have hsplit := measureReal_inter_add_sdiff (hE n) (hVfin n)
  have hsplit' := congrArg (r * ·) hsplit
  rw [mul_add] at hsplit'
  have he' : r * μ.real (V n \ E n) < r * (β * μ.real B) - α * μ.real A := by
    rw [mul_comm r]
    exact (lt_div_iff₀ hr0).1 he
  have hmul := mul_le_mul_of_nonneg_left hv hr0.le
  have hm : α * μ.real A ≤ μ.real (U n) := by
    linarith only [hcomparison n, hsplit', he', hmul]
  have hmem : d * q n ∈ thresholds μ T A α n :=
    ⟨mul_nonneg hd0 hn.le, (mass_le_iff hAfin.ne inter_subset_left hα.le).2 hm⟩
  have hθ : d * q n ≤ theta μ T A α n := le_csSup (thresholds_bddAbove hα hApos n) hmem
  exact (le_max_left c 0).trans ((le_div_iff₀ hn).2 hθ)
