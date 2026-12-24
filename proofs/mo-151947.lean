import OMAStatements.S_mo_151947
namespace OMAProof_mo_151947
open MeasureTheory Set Filter Topology OMA.S_mo_151947
open scoped ENNReal
noncomputable section

def gate (w : ℝ → ℝ) (p : Plane) := max 0 (1 - |p.1-p.2| / w p.2)
def cutoff (r : ℝ) (z : ℝ) := min 1 (max 0 (z-r))
def piece (w : ℝ → ℝ) (R : ℕ → ℝ) (n : ℕ) (p : Plane) :=
  Z p * gate w p * cutoff (R n) (Z p)
def candidate (w : ℝ → ℝ) (R : ℕ → ℝ) (p : Plane) := ∑' n, piece w R n p

variable {w : ℝ → ℝ} {R : ℕ → ℝ}
lemma zcont : Continuous Z := by unfold Z; fun_prop

lemma regular (hw : Continuous w) (hp : ∀ t, 0 < w t) (R : ℕ → ℝ) (n : ℕ) :
    Continuous (piece w R n) := by
  unfold piece gate cutoff Z
  fun_prop (disch := exact fun p => (hp p.2).ne')

lemma nn (w : ℝ → ℝ) (R : ℕ → ℝ) (n : ℕ) (p : Plane) : 0 ≤ piece w R n p := by
  unfold piece Z gate cutoff
  positivity

lemma vanish (hp : ∀ t, 0 < w t) (p : Plane) (hs : p ∉ strip w) :
    gate w p = 0 := by
  have h : w p.2 ≤ |p.1-p.2| := le_of_not_gt hs
  exact max_eq_left (sub_nonpos.mpr ((one_le_div (hp _)).mpr h))

lemma trunc (r z : ℝ) (hz : z ≤ r) : cutoff r z = 0 := by
  simp [cutoff, max_eq_left (sub_nonpos.mpr hz)]

lemma onlyFinite (w : ℝ → ℝ) (hR : ∀ n : ℕ, (n:ℝ) ≤ R n) (p : Plane) (N : ℕ) (hN : Z p < N) :
    ∀ n ∉ Finset.range N, piece w R n p = 0 := by
  intro n hn
  have h : (N:ℝ) ≤ n := Nat.cast_le.mpr (not_lt.mp (mt Finset.mem_range.mpr hn))
  rw [piece, trunc _ _ (hN.le.trans (h.trans (hR n))),mul_zero]

lemma finite (w : ℝ → ℝ) (hR : ∀ n : ℕ, (n:ℝ) ≤ R n) (p : Plane) :
    Summable (fun n => piece w R n p) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Z p)
  exact summable_of_ne_finset_zero (onlyFinite w hR p N hN)

lemma cont (hw : Continuous w) (hp : ∀ t, 0 < w t) (hR : ∀ n : ℕ, (n:ℝ) ≤ R n) :
    Continuous (candidate w R) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨N,hN⟩ := exists_nat_gt (Z p)
  have H : Continuous (fun q => ∑ n ∈ Finset.range N, piece w R n q) :=
    continuous_finsetSum _ fun n _ => regular hw hp R n
  apply H.continuousAt.congr_of_eventuallyEq
  filter_upwards [zcont.continuousAt.eventually (gt_mem_nhds hN)] with q hq
  exact tsum_eq_sum (onlyFinite w hR q N hq)

lemma grow (w : ℝ → ℝ) (hR : ∀ n : ℕ, (n:ℝ) ≤ R n) (b : ℝ → ℝ)
    (hz : ∀ T : ℝ, ∃ t ≥ T, b t = 0) (M T : ℝ) :
    ∃ t ≥ T, M ≤ candidate w R (b t + t,t) * Real.exp (-b t - t/2) := by
  obtain ⟨N,hN⟩ := exists_nat_gt M
  obtain ⟨C,hC⟩ := ((Finset.range N).image R).exists_le
  obtain ⟨t,ht,he⟩ := hz (max T (2 * C))
  refine ⟨t,(le_max_left _ _).trans ht, ?_⟩
  rw [he,zero_add,neg_zero,zero_sub]
  have hZ : C + 1 ≤ Z (t,t) := by
    change C+1 ≤ Real.exp (t-t/2)
    apply le_trans _ (Real.add_one_le_exp (t-t/2))
    linarith [(le_max_right _ _).trans ht]
  have hcut : ∀ n ∈ Finset.range N, piece w R n (t,t) = Z (t,t) := by
    intro n hn
    have hr := hC (R n) (Finset.mem_image_of_mem _ hn)
    have hc : cutoff (R n) (Z (t,t)) = 1 :=
      min_eq_left (le_max_of_le_right (by linarith))
    simp [piece,hc,gate]
  have lower := (finite w hR (t,t)).sum_le_tsum (Finset.range N)
    (fun n _ => nn w R n _)
  rw [Finset.sum_congr rfl hcut,Finset.sum_const, Finset.card_range,nsmul_eq_mul] at lower
  refine le_trans ?_ (mul_le_mul_of_nonneg_right lower (Real.exp_nonneg _))
  change M ≤ (N:ℝ) * Real.exp (t-t/2) * Real.exp (-(t/2))
  rw [mul_assoc,← Real.exp_add,show t-t/2 + -(t/2) = 0 by ring, Real.exp_zero,mul_one]
  exact hN.le


variable {ι : Type} {μ : ι → Measure Plane}

lemma cost (hw : Continuous w) (hp : ∀ t, 0 < w t) (R : ℕ → ℝ) (n : ℕ) (i : ι) :
    (∫⁻ p, ENNReal.ofReal (piece w R n p) ∂μ i) ≤
    ∫⁻ p in strip w ∩ {p | R n < Z p}, ENNReal.ofReal (Z p) ∂μ i := by
  have hm : MeasurableSet (strip w) :=
    (isOpen_lt (by fun_prop : Continuous (fun p : Plane => |p.1-p.2|))
      (hw.comp continuous_snd)).measurableSet
  rw [← lintegral_indicator (hm.inter (measurableSet_lt measurable_const zcont.measurable))]
  apply lintegral_mono
  intro p
  by_cases h : p ∈ strip w ∩ {p | R n < Z p}
  · rw [indicator_of_mem h]
    apply ENNReal.ofReal_le_ofReal
    unfold piece
    refine (mul_le_of_le_one_right (mul_nonneg (Real.exp_nonneg _) (le_max_left _ _))
      (min_le_left _ _)).trans ?_
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (max_le zero_le_one
      (sub_le_self _ (div_nonneg (abs_nonneg _) (hp _).le)))
  · rw [indicator_of_notMem h]
    have hz : piece w R n p = 0 := by
      by_cases hh : p ∈ strip w
      · have hr : Z p ≤ R n := not_lt.mp fun h' => h ⟨hh,h'⟩
        simp [piece,trunc _ _ hr]
      · simp [piece,vanish hp p hh]
    simp [hz]

lemma build (hw : Continuous w) (hp : ∀ t, 0 < w t) (h : SmallTails μ (strip w)) :
    ∃ f, Test μ f ∧ ∀ p ∉ strip w, f p = 0 := by
  choose r hr using fun n : ℕ => h ((2⁻¹ : ℝ≥0∞)^n)
    (pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by simp))))
  let R := fun n : ℕ => max (n:ℝ) (r n)
  have hl : ∀ n : ℕ, (n:ℝ) ≤ R n := fun n => le_max_left _ _
  refine ⟨candidate w R, ⟨cont hw hp hl, fun p => tsum_nonneg (fun n => nn w R n p),
    grow w hl,?_⟩, ?_⟩
  · intro i
    have eq : ∀ p, ENNReal.ofReal (candidate w R p) =
        ∑' n, ENNReal.ofReal (piece w R n p) := fun p =>
      ENNReal.ofReal_tsum_of_nonneg (fun n => nn w R n p) (finite w hl p)
    simp_rw [eq]
    rw [lintegral_tsum (fun n =>
      (regular hw hp R n).measurable.ennreal_ofReal.aemeasurable)]
    refine le_trans (ENNReal.tsum_le_tsum fun n => ?_) ENNReal.tsum_geometric_two.le
    refine (cost (μ := μ) hw hp R n i).trans ((lintegral_mono_set ?_).trans (hr n i))
    exact fun p h => ⟨h.1,lt_of_le_of_lt (show r n ≤ R n from le_max_right _ _) (show R n < Z p from h.2)⟩
  · intro p hs
    simp [candidate,piece,vanish hp p hs]
end
end OMAProof_mo_151947

open OMA.S_mo_151947 OMAProof_mo_151947 Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_151947.main := by
  intro ι μ w hw hp
  refine ⟨build hw hp, fun hR => ⟨?_,?_⟩⟩
  · intro h ε hε
    obtain ⟨r,hr⟩ := h ε hε
    exact ⟨r,fun i => (lintegral_mono_set
      (inter_subset_inter_left _ (subset_univ (strip w)))).trans (hr i)⟩
  · intro h
    obtain ⟨f,hf,_⟩ := build hw hp h
    exact hR f hf

