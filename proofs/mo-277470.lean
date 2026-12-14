import OMAStatements.S_mo_277470
import Mathlib

namespace OMA.Aux277470
open OMA.S_mo_277470 Filter Topology Finset
noncomputable def fl (n : ℕ) (t : ℝ) : ℝ := (⌊(n:ℝ)/t⌋:ℝ)/n
noncomputable def cut (n : ℕ) (t : ℝ) : ℝ := if t≤n then t⁻¹ else 0
noncomputable def full (n i j : ℕ) := fl n (point i*point j) - fl n (point i)*fl n (point j)

lemma point_lb (i : ℕ) : ((i:ℝ)+1)/2 ≤ point i := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  have hh := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith [Nat.cast_nonneg (α := ℝ) i] : (2:ℝ) ≤ (i:ℝ)+2)
  unfold point; apply (by ring_nf : ((i:ℝ)+1)/2 = ((i:ℝ)+1)*(1/2:ℝ)).le.trans
  exact mul_le_mul_of_nonneg_left (by norm_num at h; linarith) (by positivity)
lemma point_pos (i : ℕ) : 0 < point i := lt_of_lt_of_le (by positivity) (point_lb i)

lemma fl_nonneg (n : ℕ) {t : ℝ} (ht : 0<t) : 0 ≤ fl n t :=
  div_nonneg (by exact_mod_cast Int.floor_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) ht.le)) (Nat.cast_nonneg _)
lemma fl_le (n : ℕ) {t : ℝ} (ht : 0<t) : fl n t ≤ t⁻¹ := by
  by_cases hn : n=0
  · simp [hn,fl,ht.le]
  · unfold fl
    rw [div_le_iff₀ (by positivity)]; simpa [div_eq_mul_inv,mul_comm] using Int.floor_le ((n:ℝ)/t)
lemma fl_off (n : ℕ) {t : ℝ} (ht : (n:ℝ)<t) : fl n t=0 := by
  have hh := Nat.cast_nonneg (α := ℝ) n
  have h : 0<t := by linarith
  rw [fl,Int.floor_eq_zero_iff.mpr ⟨div_nonneg hh h.le,(div_lt_one h).mpr ht⟩]; simp
lemma fl_error (n : ℕ) (hn : 0<n) {t : ℝ} (ht : 0<t) :
    0 ≤ cut n t - fl n t ∧ cut n t - fl n t ≤ (if t≤n then (n:ℝ)⁻¹ else 0) := by
  by_cases h : t≤n
  · simp only [cut,if_pos h]
    refine ⟨sub_nonneg.mpr (fl_le n ht),?_⟩
    have h' := Int.lt_floor_add_one ((n:ℝ)/t)
    unfold fl; field_simp [show (n:ℝ)≠0 by positivity,ht.ne'] at * <;> nlinarith
  · simp [cut,h,fl_off _ (lt_of_not_ge h)]

lemma fl_tends {t : ℝ} (ht : 0<t) : Tendsto (fun n => fl n t) atTop (𝓝 t⁻¹) := by
  have hi : Tendsto (fun n:ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n => t⁻¹ - fl n t) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
    all_goals
      filter_upwards [eventually_ge_atTop (max 1 ⌈t⌉₊)] with n hn
      have h1 : 0<n := by omega
      have h2 : t ≤ (n:ℝ) := (Nat.le_ceil t).trans (by exact_mod_cast (show ⌈t⌉₊≤n by omega))
      have he := fl_error n h1 ht
      simp only [cut,if_pos h2] at he
      first | exact he.1 | exact he.2
  simpa using (tendsto_const_nhds (x := t⁻¹)).sub hh

lemma diag_vanish : Tendsto (fun n => ∑' i, full n i i) atTop (𝓝 0) := by
  have hs : Summable (fun i:ℕ => ((i:ℝ)+1)⁻¹^2) := by
    simpa only [Nat.cast_add,Nat.cast_one,inv_pow,one_div] using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  have ht := tendsto_tsum_of_dominated_convergence (hs.mul_left 8)
    (g := fun _ : ℕ => (0:ℝ)) (f := fun n i : ℕ => full n i i) (𝓕 := atTop)
  simp only [tsum_zero] at ht
  apply ht
  · intro i
    have h1 := fl_tends (point_pos i)
    have h2 := fl_tends (mul_pos (point_pos i) (point_pos i))
    simpa only [full,mul_inv_rev,sub_self] using h2.sub (h1.mul h1)
  · filter_upwards with n i
    have hp := point_pos i
    have hb : (point i)⁻¹ ≤ 2*((i:ℝ)+1)⁻¹ := by
      rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ hp (by positivity)]; linarith [point_lb i]
    have ha := fl_le n (mul_pos hp hp)
    have hc := fl_le n hp
    have hd := mul_le_mul hc hc (fl_nonneg n hp) (inv_nonneg.mpr hp.le)
    have he := mul_le_mul hb hb (inv_nonneg.mpr hp.le) (by positivity)
    rw [Real.norm_eq_abs]
    unfold full; apply (abs_sub _ _).trans
    rw [abs_of_nonneg (fl_nonneg n (mul_pos hp hp)),abs_of_nonneg (mul_nonneg (fl_nonneg n hp) (fl_nonneg n hp))]
    rw [mul_inv_rev] at ha
    nlinarith
end OMA.Aux277470
namespace OMA.Aux277470
open Filter Topology OMA.S_mo_277470 Real
noncomputable def ix (i : ℕ) : ℝ := i+1
noncomputable def lg (i : ℕ) : ℝ := log (ix i+1)
noncomputable def node (i : ℕ) : ℝ := log (4*point i)
noncomputable def width (i : ℕ) := node (i+1)-node i

lemma ix1 (i : ℕ) : 1 ≤ ix i := by dsimp [ix]; linarith [Nat.cast_nonneg (α := ℝ) i]
lemma ix0 (i : ℕ) : 0 < ix i := lt_of_lt_of_le zero_lt_one (ix1 _)
lemma ixs (i : ℕ) : ix (i+1) = ix i+1 := by simp [ix]
lemma pform (i : ℕ) : point i = ix i*lg i := by simp only [point,lg,ix]; congr 2 <;> ring
lemma lg_lb (i : ℕ) : 1/2≤lg i := by
  have he := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  have hl := log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ ix i+1 by linarith [ix1 i])
  norm_num at he; exact he.trans hl
lemma lg0 (i : ℕ) : 0<lg i := by linarith [lg_lb i]

lemma logstep {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    (b-a)/b ≤ log b-log a ∧ log b-log a ≤ (b-a)/a := by
  have hb : 0<b := ha.trans_le hab
  rw [← Real.log_div hb.ne' ha.ne']
  constructor
  · have hh := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [inv_div] at hh
    linarith only [hh,show (b-a)/b=1-a/b by field_simp]
  · have hh := Real.log_le_sub_one_of_pos (div_pos hb ha)
    linarith only [hh,show (b-a)/a=b/a-1 by field_simp]

lemma lstep (i : ℕ) : 0≤lg (i+1)-lg i ∧ lg (i+1)-lg i≤(ix i+1)⁻¹ := by
  unfold lg; rw [ixs]
  have he := logstep (a := ix i+1) (b := ix i+1+1) (by linarith [ix0 i]) (by linarith)
  constructor
  · exact sub_nonneg.mpr (log_le_log (by linarith [ix0 i]) (by linarith))
  · simpa using he.2

lemma node_eq (i : ℕ) : node i=log 4+log (ix i)+log (lg i) := by
  rw [node,pform,Real.log_mul (by norm_num) (mul_ne_zero (ix0 _).ne' (lg0 _).ne'),Real.log_mul (ix0 _).ne' (lg0 _).ne']; ring

lemma widths (i : ℕ) :
    ix i/(ix i+1) ≤ ix i * width i ∧ ix i * width i ≤ 1+(lg i)⁻¹ := by
  have hx := ix0 i
  have hx' : 0 < ix i+1 := by positivity
  have hl := lg0 i
  have h1 := logstep (a := ix i) (b := ix i+1) hx (by linarith)
  have h2 := logstep hl (show lg i≤lg (i+1) by linarith [(lstep i).1])
  have h3 : 0 ≤ log (lg (i+1))-log (lg i) := sub_nonneg.mpr (log_le_log hl (by linarith [(lstep i).1]))
  simp only [add_sub_cancel_left,one_div] at h1
  have h4 : lg (i+1)-lg i ≤ (ix i)⁻¹ := (lstep _).2.trans (inv_anti₀ hx (by linarith))
  have hg := (mul_le_mul_of_nonneg_left ((h2.2).trans (div_le_div_of_nonneg_right h4 hl.le)) hx.le)
  have h5 : ix i*((ix i)⁻¹/lg i) = (lg i)⁻¹ := by field_simp
  rw [h5] at hg
  have ht := mul_le_mul_of_nonneg_left h1.2 hx.le
  rw [mul_inv_cancel₀ hx.ne'] at ht
  unfold width; rw [node_eq,node_eq,ixs]
  constructor
  · rw [div_eq_mul_inv]
    linarith [mul_le_mul_of_nonneg_left h1.1 hx.le,mul_nonneg hx.le h3]
  · linarith

lemma width_pos (i : ℕ) : 0<width i := pos_of_mul_pos_right ((div_pos (ix0 i) (by linarith [ix0 i])).trans_le (widths i).1) (ix0 i).le
lemma width_cap (i : ℕ) : width i≤3 := by
  have h := inv_anti₀ (by norm_num : (0:ℝ)<1/2) (lg_lb i)
  norm_num at h
  nlinarith [mul_nonneg (sub_nonneg.mpr (ix1 i)) (width_pos i).le,(widths i).2]
lemma node_lb (i : ℕ) : 1/2≤node i := by
  have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  have he : 2≤4*point i := by have := point_lb i; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hh' := log_le_log (by norm_num : (0:ℝ)<2) he; norm_num at hh; exact hh.trans hh'
lemma ix_top : Tendsto ix atTop atTop := tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1:ℝ)))
lemma lg_top : Tendsto lg atTop atTop := Real.tendsto_log_atTop.comp (ix_top.atTop_add (tendsto_const_nhds (x := (1:ℝ))))
lemma ixwidth : Tendsto (fun i => ix i*width i) atTop (𝓝 1) := by
  have h1 : Tendsto (fun i => (ix i+1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (ix_top.atTop_add (tendsto_const_nhds (x := (1:ℝ))))
  have h2 : Tendsto (fun i => (lg i)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp lg_top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ _ (fun i => (widths i).1) (fun i => (widths i).2)
  · have := (tendsto_const_nhds (x := (1:ℝ))).sub h1
    simpa only [sub_zero] using this.congr (fun i => by
      have h : ix i+1 ≠ 0 := by linarith [ix0 i]
      field_simp [h]; ring)
  · simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add h2

lemma node_ratio : Tendsto (fun i => node i/lg i) atTop (𝓝 1) := by
  have hd := tendsto_const_nhds.div_atTop lg_top (a := Real.log 4)
  have he : Tendsto (fun i => (log (lg i))/lg i) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp lg_top
  have hh : Tendsto (fun i => (lg i-log (ix i))/lg i) atTop (𝓝 0) := by
    have h01 : Tendsto (fun i => (1:ℝ)/lg i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop lg_top
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h01
    · intro i; apply div_nonneg _ (lg0 _).le; exact sub_nonneg.mpr (log_le_log (ix0 _) (by linarith))
    · intro i; apply div_le_div_of_nonneg_right _ (lg0 _).le
      have ht := (logstep (a := ix i) (b := ix i+1) (ix0 i) (by linarith)).2
      have hh := inv_anti₀ zero_lt_one (ix1 i); simp at hh
      simp only [add_sub_cancel_left,one_div] at ht; exact ht.trans hh
  have H := hd.add (((tendsto_const_nhds (x := (1:ℝ))).sub hh).add he)
  norm_num at H
  apply H.congr (fun i => ?_)
  change _ = node i/lg i
  rw [node_eq]; field_simp [(lg0 i).ne']; ring

lemma density_limits :
    Tendsto (fun i => node i / (point i*width i)) atTop (𝓝 1) ∧
    Tendsto (fun i => node (i+1) / (point i*width i)) atTop (𝓝 1) := by
  have hb := node_ratio.div ixwidth (by norm_num)
  have h1 : Tendsto (fun i => node i/(point i*width i)) atTop (𝓝 1) := by
    simpa only [div_one] using hb.congr (fun i => by change node i/lg i/(ix i*width i) = _; rw [pform]; ring)
  refine ⟨h1,?_⟩
  have hp : Tendsto point atTop atTop := tendsto_atTop_mono (fun i => (point_lb i)) ((ix_top.atTop_mul_const (by norm_num : (0:ℝ)<1/2)).congr (fun i => by dsimp [ix]; ring))
  have he := h1.add (tendsto_inv_atTop_zero.comp hp)
  simpa only [add_zero] using he.congr (fun i => by
    have h := width_pos i; have h' := point_pos i
    have ht : node (i+1) = node i + width i := by unfold width; ring
    change node i/(point i*width i)+(point i)⁻¹ = _
    rw [ht]; field_simp [h.ne',h'.ne'])
end OMA.Aux277470
namespace OMA.Aux277470
open OMA.S_mo_277470 Filter Topology Real Set MeasureTheory Finset
noncomputable def horizon (n : ℕ) := log (n:ℝ)+6
def sizeN (n : ℕ) := 4*n+4
noncomputable def cell (n i : ℕ) := Ioc (node i/horizon n) (node (i+1)/horizon n)
noncomputable def μ : Measure ℝ := volume.restrict (Ioc 0 1)
instance mu_finite : IsFiniteMeasure μ := by unfold μ; infer_instance
noncomputable def block (n i j : ℕ) : ℝ×ℝ → ℝ := ((cell n i) ×ˢ (cell n j)).indicator
  (fun _ => full n i j * horizon n^2 / (width i*width j))
noncomputable def board (n : ℕ) (v : ℝ×ℝ) := ∑ i ∈ range (sizeN n),∑ j ∈ range (sizeN n),block n i j v

lemma hpos (n : ℕ) : 0<horizon n := by
  rcases n with _|n
  · norm_num [horizon]
  · have := Real.log_nonneg (by exact_mod_cast (show 1≤n+1 by omega) : (1:ℝ)≤(n+1:ℕ))
    unfold horizon; linarith
lemma horizon_top : Tendsto horizon atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_add (tendsto_const_nhds (x := (6:ℝ)))

lemma node_mono : StrictMono node := strictMono_nat_of_lt_succ (fun i => sub_pos.mp (width_pos i))
lemma cell_unique {n i j : ℕ} {u : ℝ} (hi : u∈cell n i) (hj : u∈cell n j) : i=j := by
  have h1 := (div_lt_iff₀ (hpos n)).mp hi.1
  have h2 := (le_div_iff₀ (hpos n)).mp hi.2
  have h3 := (div_lt_iff₀ (hpos n)).mp hj.1
  have h4 := (le_div_iff₀ (hpos n)).mp hj.2
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · linarith [node_mono.monotone (show i+1≤j by omega)]
  · linarith [node_mono.monotone (show j+1 ≤ i by omega)]

lemma point_half (i : ℕ) : 1/2≤point i := by linarith [point_lb i,Nat.cast_nonneg (α := ℝ) i]
lemma off_left (n i j : ℕ) (h : 2*(n:ℝ)<point i) : full n i j=0 := by
  have ht : (n:ℝ)<point i*point j := by nlinarith [mul_nonneg (point_pos i).le (sub_nonneg.mpr (point_half j))]
  simp [full,fl_off n ht,fl_off n (lt_of_le_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) n]) h)]
lemma full_swap (n i j : ℕ) : full n i j=full n j i := by simp only [full,mul_comm]
lemma off_index (n i j : ℕ) (h : sizeN n ≤ i) : full n i j=0 := by
  apply off_left
  have hi : 4*n+4 ≤ i := h
  have hh : (4:ℝ)*n+4 ≤ i := by exact_mod_cast hi
  linarith [point_lb i]
lemma cell_sub (n i : ℕ) (hn : 0<n) (hi : point i≤2*n) : cell n i ⊆ Ioc 0 1 := by
  intro u hu
  have hx : 0<(n:ℝ) := by positivity
  have hh := Real.log_le_log (mul_pos (by norm_num) (point_pos i) : 0<4*point i) (by linarith : 4*point i≤8*n)
  rw [Real.log_mul (by norm_num) hx.ne'] at hh
  have h8 : log 8 ≤ 3 := by
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2); norm_num at *; linarith
  obtain ⟨ha,hb⟩ := hu
  refine ⟨(div_pos (by linarith [node_lb i]) (hpos _)).trans ha,hb.trans ?_⟩
  apply (div_le_one (hpos _)).mpr
  change node i ≤ _ at hh
  have := width_cap i
  unfold width at this; unfold horizon; linarith

lemma cell_mass (n i : ℕ) (h : cell n i ⊆ Ioc 0 1) :
    μ.real (cell n i) = width i/horizon n := by
  rw [Measure.real,μ,Measure.restrict_apply (show MeasurableSet (cell n i) from measurableSet_Ioc),Set.inter_eq_self_of_subset_left h]
  change volume.real (Ioc _ _) = _
  rw [Real.volume_real_Ioc_of_le (div_le_div_of_nonneg_right (node_mono.monotone (Nat.le_succ i)) (hpos n).le)]
  simp [width,sub_div]

lemma block_integrable (n i j : ℕ) : Integrable (block n i j) (μ.prod μ) :=
  (integrable_const _).indicator (measurableSet_Ioc.prod measurableSet_Ioc)

lemma board_integral (n : ℕ) (hn : 0<n) :
    (∫ v,board n v ∂μ.prod μ) = ∑ i∈range (sizeN n),∑ j∈range (sizeN n),full n i j := by
  unfold board
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => block_integrable n i j))]
  apply Finset.sum_congr rfl; intro i _
  rw [integral_finsetSum _ (fun j _ => block_integrable n i j)]
  apply Finset.sum_congr rfl; intro j _
  rw [block,integral_indicator_const _ (show MeasurableSet (cell n i ×ˢ cell n j) from measurableSet_Ioc.prod measurableSet_Ioc)]
  by_cases hi : point i≤2*n
  · by_cases hj : point j≤2*n
    · rw [Measure.real,Measure.prod_prod,ENNReal.toReal_mul]
      change (μ.real (cell n i)*μ.real (cell n j)) • _ = _
      rw [cell_mass _ _ (cell_sub _ _ hn hi),cell_mass _ _ (cell_sub _ _ hn hj),smul_eq_mul]
      field_simp [(width_pos i).ne',(width_pos j).ne',(hpos n).ne']
    · rw [full_swap n i j,off_left n j i (lt_of_not_ge hj)]; simp
  · rw [off_left n i j (lt_of_not_ge hi)]; simp

lemma sums (n : ℕ) :
    (∑' ij : ℕ × ℕ,term n ij.1 ij.2) =
    (∑ i∈range (sizeN n),∑ j∈range (sizeN n),full n i j) - ∑' i,full n i i := by
  classical
  let R := range (sizeN n)
  have ht (i j : ℕ) : term n i j = full n i j - (if j=i then full n i i else 0) := by
    by_cases h : j=i
    · subst j; simp [term]
    · simp [term,full,fl,h,Ne.symm h]
  have diag : (∑' i, full n i i) = ∑ i∈R,full n i i := tsum_eq_sum (f := fun i => full n i i) (s := R) (fun i hi => off_index n i i (by simpa [R] using hi))
  have zero' (v : ℕ×ℕ) (hv : v ∉ R ×ˢ R) : term n v.1 v.2 = 0 := by
    obtain ⟨i,j⟩ := v
    simp only [Finset.mem_product,not_and_or,R,Finset.mem_range,not_lt] at hv
    rw [ht]; rcases hv with h|h
    · simp [off_index n i j h,off_index n i i h]
    · rw [full_swap n i j,off_index n j i h]; split_ifs with he
      · change j=i at he; subst j; simp [off_index n i i h]
      · simp

  rw [tsum_eq_sum zero',diag,Finset.sum_product]
  simp_rw [ht,Finset.sum_sub_distrib]
  simp [R,Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i hi; rw [if_pos (mem_range.mp hi)]

lemma board_at {n i j : ℕ} {u v : ℝ} (hi : i<sizeN n) (hj : j<sizeN n)
    (hu : u∈cell n i) (hv : v∈cell n j) :
    board n (u,v) = full n i j * horizon n^2 / (width i * width j) := by
  unfold board
  rw [Finset.sum_eq_single_of_mem i (mem_range.mpr hi),Finset.sum_eq_single_of_mem j (mem_range.mpr hj)]
  · unfold block; apply Set.indicator_of_mem; exact ⟨hu,hv⟩
  · intro k _ hk; apply Set.indicator_of_notMem; exact fun h => hk (cell_unique h.2 hv)
  · intro k _ hk; apply Finset.sum_eq_zero; intro l _; apply Set.indicator_of_notMem
    exact fun h => hk (cell_unique h.1 hu)
end OMA.Aux277470
namespace OMA.Aux277470
open OMA.S_mo_277470 Filter Topology Real Set MeasureTheory Finset
lemma point_top : Tendsto point atTop atTop := tendsto_atTop_mono (fun i => point_lb i)
  ((ix_top.atTop_mul_const (by norm_num : (0:ℝ)<1/2)).congr (fun i => by dsimp [ix]; ring))
lemma node_top : Tendsto node atTop atTop := Real.tendsto_log_atTop.comp (point_top.const_mul_atTop (by norm_num : (0:ℝ)<4))
lemma node_above (t : ℝ) : ∃ i : ℕ,t ≤ node (i+1) := by
  obtain ⟨i,hi⟩ := (node_top.eventually_ge_atTop t).exists
  exact ⟨i,hi.trans (node_mono.monotone (Nat.le_succ i))⟩
noncomputable def sel (n : ℕ) (u : ℝ) := Nat.find (node_above (u*horizon n))

lemma sel_top {u : ℝ} (hu : 0<u) : Tendsto (fun n => sel n u) atTop atTop := by
  apply tendsto_atTop.mpr; intro k
  filter_upwards [(horizon_top.const_mul_atTop hu).eventually_gt_atTop (node (k+1))] with n hn
  have h := Nat.find_spec (node_above (u*horizon n))
  change u*horizon n≤node (sel n u+1) at h
  by_contra! hc
  linarith [node_mono.monotone (show sel n u+1≤k+1 by omega)]

lemma sel_cell {u : ℝ} (hu : 0<u) : ∀ᶠ n in atTop,u∈cell n (sel n u) := by
  filter_upwards [(sel_top hu).eventually_ge_atTop 1] with n hn
  refine ⟨(div_lt_iff₀ (hpos n)).mpr ?_,(le_div_iff₀ (hpos n)).mpr (Nat.find_spec (node_above _))⟩
  have hh := Nat.find_min (node_above (u*horizon n)) (m := sel n u-1) (show sel n u-1 < sel n u by omega)
  simpa only [Nat.sub_add_cancel hn,not_le] using hh

lemma sel_lt {u : ℝ} (hu : 0<u) (hu1 : u<1) : ∀ᶠ n in atTop, sel n u < sizeN n := by
  filter_upwards [sel_cell hu,(horizon_top.const_mul_atTop (sub_pos.mpr hu1)).eventually_ge_atTop 6,eventually_ge_atTop 1] with n hc he hn
  have hL := (div_lt_iff₀ (hpos n)).mp hc.1
  have hh : u*horizon n≤log n := by change 6≤(1-u)*horizon n at he; unfold horizon at *; linarith
  have hle : 4*point (sel n u) < n := (Real.log_lt_log_iff (by have := point_pos (sel n u); positivity) (by positivity)).mp (hL.trans_le hh)
  have := point_lb (sel n u)
  unfold sizeN; by_contra! h
  have h' : (4:ℝ)*n+4 ≤ sel n u := by exact_mod_cast h
  linarith

noncomputable def dens (n i : ℕ) : ℝ := horizon n/(point i*width i)

lemma density_tends {u : ℝ} (hu : 0<u) : Tendsto (fun n => dens n (sel n u)) atTop (𝓝 u⁻¹) := by
  have hl := density_limits.1.comp (sel_top hu)
  have hh := density_limits.2.comp (sel_top hu)
  have h : Tendsto (fun n => u*dens n (sel n u)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh
    all_goals
      filter_upwards [sel_cell hu] with n hn
      have h1 := (div_lt_iff₀ (hpos n)).mp hn.1
      have h2 := (le_div_iff₀ (hpos n)).mp hn.2
      have hpos' := mul_pos (point_pos (sel n u)) (width_pos (sel n u))
      simp only [Function.comp_apply,dens,←mul_div_assoc]
      first | exact div_le_div_of_nonneg_right h1.le hpos'.le | exact div_le_div_of_nonneg_right h2 hpos'.le
  simpa [hu.ne'] using h.const_mul u⁻¹

noncomputable def frac (x : ℝ) : ℝ := ⌊x⌋/x
lemma frac_mem {x : ℝ} (hx : 0<x) : frac x∈Set.Icc 0 1 := by
  exact ⟨div_nonneg (by exact_mod_cast Int.floor_nonneg.mpr hx.le) hx.le,(div_le_one hx).mpr (Int.floor_le x)⟩
lemma frac_top : Tendsto frac atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun x:ℝ => 1-x⁻¹) (h := fun _ => (1:ℝ))
  · simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_inv_atTop_zero
  · exact tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    unfold frac; rw [le_div_iff₀ hx,sub_mul,one_mul,inv_mul_cancel₀ hx.ne']; linarith [Int.lt_floor_add_one x]
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx using (frac_mem hx).2
lemma frac_small {x : ℝ} (hx : 0<x) (h1 : x<1) : frac x=0 := by simp [frac,Int.floor_eq_zero_iff.mpr ⟨hx.le,h1⟩]

noncomputable def kerN (n i j : ℕ) : ℝ := frac (n/(point i*point j))-frac (n/point i)*frac (n/point j)
lemma full_as (n i j : ℕ) : full n i j = kerN n i j/(point i*point j) := by
  unfold full fl kerN frac; by_cases h : n=0
  · simp [h]
  · field_simp [(point_pos i).ne',(point_pos j).ne',show (n:ℝ) ≠ 0 by positivity]

lemma board_at' {n i j : ℕ} {u v : ℝ} (hi : i<sizeN n) (hj : j<sizeN n)
    (hu : u∈cell n i) (hv : v∈cell n j) :
    board n (u,v) = kerN n i j * dens n i * dens n j := by
  rw [board_at hi hj hu hv,full_as,dens,dens]; ring

lemma p_lower_upper {n i : ℕ} {u : ℝ} (hu : u∈cell n i) :
    horizon n*u-(3+log 4)≤log (point i) ∧ log (point i)≤horizon n*u := by
  have h1 := (div_lt_iff₀ (hpos n)).mp hu.1
  have h2 := (le_div_iff₀ (hpos n)).mp hu.2
  have hh := width_cap i
  unfold width at hh
  have he : node i=log 4+log (point i) := Real.log_mul (by norm_num) (point_pos _).ne'
  have hp := Real.log_nonneg (by norm_num : (1:ℝ)≤4)
  constructor <;> linarith

lemma log_point_ratio {u : ℝ} (hu : 0<u) :
    Tendsto (fun n => log (point (sel n u))/horizon n) atTop (𝓝 u) := by
  have hl : Tendsto (fun n => u-(3+log 4)/horizon n) atTop (𝓝 u) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := u)).sub (tendsto_const_nhds.div_atTop horizon_top (a := 3+log 4))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  all_goals
    filter_upwards [sel_cell hu] with n h
    obtain ⟨hl,hh⟩ := p_lower_upper h
    first | rw [le_div_iff₀ (hpos _),sub_mul,div_mul_cancel₀ _ (hpos _).ne']; linarith
          | rw [div_le_iff₀ (hpos _)]; linarith

lemma logN_ratio : Tendsto (fun n:ℕ => log n/horizon n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_nhds.div_atTop horizon_top (a := (6:ℝ)))
  simpa only [sub_zero] using h.congr (fun n => by have hh := (hpos n).ne'; field_simp [hh]; unfold horizon; ring)

lemma arg_top (s : ℕ → ℝ) (a : ℝ) (ha : 0<a) (hs : ∀ n,0<s n)
    (ht : Tendsto (fun n:ℕ => (log n-log (s n))/horizon n) atTop (𝓝 a)) :
    Tendsto (fun n:ℕ => (n:ℝ)/s n) atTop atTop := by
  have hh := ht.pos_mul_atTop ha horizon_top
  have he : Tendsto (fun n:ℕ => log n-log (s n)) atTop atTop :=
    hh.congr (fun n => div_mul_cancel₀ _ (hpos n).ne')
  apply (Real.tendsto_exp_atTop.comp he).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp [Real.exp_sub,Real.exp_log (hs n),Real.exp_log (show (0:ℝ)<n by positivity)]

lemma board_limit {u v : ℝ} (hu : u∈Set.Ioo 0 1) (hv : v∈Set.Ioo 0 1) (hne : u+v≠1) :
    Tendsto (fun n => board n (u,v)) atTop (𝓝 (if u+v<1 then 0 else -(u⁻¹*v⁻¹))) := by
  let x := fun n => point (sel n u)
  let y := fun n => point (sel n v)
  have h1 : Tendsto (fun n : ℕ => frac ((n:ℝ)/x n)) atTop (𝓝 1) := by
    apply frac_top.comp (arg_top x (1-u) (by linarith [hu.2]) (fun _ => point_pos _) ?_)
    simpa only [sub_div] using logN_ratio.sub (log_point_ratio hu.1)
  have h2 : Tendsto (fun n : ℕ => frac ((n:ℝ)/y n)) atTop (𝓝 1) := by
    apply frac_top.comp (arg_top y (1-v) (by linarith [hv.2]) (fun _ => point_pos _) ?_)
    simpa only [sub_div] using logN_ratio.sub (log_point_ratio hv.1)
  have h3 : Tendsto (fun n : ℕ => (log n-log (x n*y n))/horizon n) atTop (𝓝 (1-(u+v))) := by
    have hlog (n : ℕ) : log (x n*y n)=log (x n)+log (y n) := Real.log_mul (point_pos _).ne' (point_pos _).ne'
    simp_rw [hlog,sub_div,add_div]
    exact logN_ratio.sub ((log_point_ratio hu.1).add (log_point_ratio hv.1))
  have h4 : Tendsto (fun n:ℕ => frac ((n:ℝ)/(x n*y n))) atTop (𝓝 (if u+v<1 then 1 else 0)) := by
    split_ifs with h
    · exact frac_top.comp (arg_top _ _ (by linarith) (fun n => mul_pos (point_pos _) (point_pos _)) h3)
    · apply tendsto_const_nhds.congr'
      filter_upwards [h3.eventually_lt_const (sub_neg.mpr (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne)) : 1-(u+v)<0),eventually_ge_atTop (1:ℕ)] with n hn hn'
      have hx := (div_lt_iff₀ (hpos n)).mp hn
      apply Eq.symm; apply frac_small (div_pos (by positivity) (mul_pos (point_pos _) (point_pos _)))
      apply (div_lt_one (mul_pos (point_pos _) (point_pos _))).mpr
      apply (Real.log_lt_log_iff (by positivity) (mul_pos (point_pos _) (point_pos _))).mp
      linarith
  have final := ((h4.sub (h1.mul h2)).mul (density_tends hu.1)).mul (density_tends hv.1)
  apply (show (((if u+v<1 then (1:ℝ) else 0)-1*1)*u⁻¹)*v⁻¹ = (if u+v<1 then 0 else -(u⁻¹*v⁻¹)) by split_ifs <;> ring) ▸ final.congr' ?_
  filter_upwards [sel_lt hu.1 hu.2,sel_lt hv.1 hv.2,sel_cell hu.1,sel_cell hv.1] with n hi hj ha hb
  exact (board_at' hi hj ha hb).symm
end OMA.Aux277470
namespace OMA.Aux277470
open OMA.S_mo_277470 Filter Topology Real Set MeasureTheory Finset

lemma frac_err {a : ℝ} (ha : 0<a) : 1-frac a≤a⁻¹ := by
  unfold frac; rw [← one_div]
  have hh := Int.lt_floor_add_one a
  field_simp [ha.ne'] <;> nlinarith

lemma kernel_cap (n i j : ℕ) (hn : 0<n) :
    |kerN n i j|≤1 ∧ |kerN n i j|≤5*(point i*point j)/(n:ℝ) := by
  let x := point i; let y := point j
  have hx : 0<x := point_pos i; have hy : 0<y := point_pos j
  have hn' : 0<(n:ℝ) := by positivity
  let a := frac (n/(x*y)); let b := frac (n/x); let c := frac (n/y)
  obtain ⟨ha,ha'⟩ := frac_mem (div_pos hn' (mul_pos hx hy))
  obtain ⟨hb,hb'⟩ := frac_mem (div_pos hn' hx)
  obtain ⟨hc,hc'⟩ := frac_mem (div_pos hn' hy)
  change 0≤a at ha; change a≤1 at ha'; change 0≤b at hb; change b≤1 at hb'; change 0≤c at hc; change c≤1 at hc'
  change |a-b*c|≤1 ∧ |a-b*c|≤5*(x*y)/n
  have hbc : b*c≤1 := by simpa using mul_le_mul hb' hc' hc zero_le_one
  have ee := frac_err (div_pos hn' (mul_pos hx hy))
  have ef := frac_err (div_pos hn' hx)
  have eg := frac_err (div_pos hn' hy)
  rw [inv_div] at ee ef eg
  change 1-a ≤ _ at ee; change 1-b ≤ _ at ef; change 1-c ≤ _ at eg
  have hsum : x/n+y/n ≤ 5*(x*y)/n := by
    rw [← add_div,div_le_div_iff_of_pos_right hn']
    have hx' : 1/2≤x := point_half i; have hy' : 1/2≤y := point_half j
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hy'),mul_nonneg hy.le (sub_nonneg.mpr hx'),mul_nonneg hx.le hy.le]
  have hsingle : x*y/n ≤ 5*(x*y)/n := div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hx.le hy.le]) hn'.le
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [mul_nonneg hb hc,mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hc')]

noncomputable def constantA : ℝ := 5*exp 6
lemma constant_pos : 0<constantA := by unfold constantA; positivity

lemma exp_bound {n i j : ℕ} {u v : ℝ} (hn : 0<n) (hu : u∈cell n i) (hv : v∈cell n j) :
    |kerN n i j| * exp (horizon n*(1-u-v)) ≤ constantA := by
  have hn' : 0<(n:ℝ) := by positivity
  have hl := (p_lower_upper hu).2
  have hr := (p_lower_upper hv).2
  have h : exp (horizon n*(1-u-v)+log (point i)+log (point j)) ≤ exp (6+log n) := by
    apply exp_le_exp.mpr; unfold horizon at *; linarith
  simp only [exp_add,exp_log (point_pos i),exp_log (point_pos j),exp_log hn'] at h
  have H := mul_le_mul_of_nonneg_right (kernel_cap n i j hn).2 (exp_pos (horizon n*(1-u-v))).le
  unfold constantA
  apply H.trans; rw [div_mul_eq_mul_div,div_le_iff₀ hn']; linarith

noncomputable def spike (u v : ℝ) := (sqrt u)⁻¹*(sqrt (1-v))⁻¹
noncomputable def envelope (u v : ℝ) := 1+spike u v+spike v u
lemma spike_pos {u v : ℝ} (hu : 0<u) (hv : v<1) : 0<spike u v :=
  mul_pos (inv_pos.mpr (sqrt_pos.mpr hu)) (inv_pos.mpr (sqrt_pos.mpr (sub_pos.mpr hv)))

lemma sector {C w T u v : ℝ} (hC : 0<C) (hw : 0≤w) (hw1 : w≤1) (hT : 0<T)
    (hu : 0<u) (hv : v<1) (huv : u≤v) (ht : 1/2≤T*u) (he : w*exp (T*(1-u-v))≤C) :
    w≤(64*(1+C))*u*v*envelope u v := by
  have hv' := hu.trans_le huv
  have hS := spike_pos hu hv
  have hS' := spike_pos hv' (huv.trans_lt hv)
  have hEnv : 1≤envelope u v := by unfold envelope; linarith
  have hA : 0≤64*(1+C) := by positivity
  have hUV : 0≤(64*(1+C))*u*v := by positivity
  by_cases h : 1/4≤v
  · have hd := Real.add_one_le_exp (T*(1-u-v))
    have hwd := (mul_le_mul_of_nonneg_left hd hw).trans he
    have hwu : w*(1-v) ≤ (1+2*C)*u := by
      apply le_of_not_gt; intro hn
      nlinarith [mul_pos hT (sub_pos.mpr hn),mul_nonneg (sub_nonneg.mpr hw1) (mul_pos hT hu).le,
        mul_nonneg hC.le (sub_nonneg.mpr ht)]
    have hs1 := Real.sq_sqrt hu.le
    have hs2 := Real.sq_sqrt (sub_pos.mpr hv).le
    have s1 := Real.sqrt_pos.mpr hu
    have s2 := Real.sqrt_pos.mpr (sub_pos.mpr hv)
    have hs : w*sqrt (1-v) ≤ (1+2*C)*sqrt u := by
      apply le_of_sq_le_sq ?_ (by positivity)
      calc
        _ = w*(w*(1-v)) := by rw [mul_pow,hs2]; ring
        _ ≤ w*((1+2*C)*u) := mul_le_mul_of_nonneg_left hwu hw
        _ ≤ (1+2*C)*((1+2*C)*u) := by gcongr; linarith
        _ = _ := by rw [mul_pow,hs1]; ring
    have hh : w ≤ (1+2*C)*u*spike u v := by
      unfold spike; rw [← mul_inv,← div_eq_mul_inv,le_div_iff₀ (mul_pos s1 s2)]
      nlinarith [mul_le_mul_of_nonneg_right hs s1.le]
    apply hh.trans
    have ha : (1+2*C)*u ≤ 64*(1+C)*u*v := by
      have ht' := mul_le_mul_of_nonneg_left h (show 0≤64*(1+C) by positivity)
      nlinarith [mul_le_mul_of_nonneg_right ht' hu.le, mul_nonneg hC.le hu.le]
    exact mul_le_mul ha (by unfold envelope; linarith) hS.le hUV
  · have hd : 1/2≤1-u-v := by linarith
    have htd : 0≤T*(1-u-v) := mul_nonneg hT.le (by linarith)
    have hq := Real.quadratic_le_exp_of_nonneg htd
    have he' := (mul_le_mul_of_nonneg_left hq hw).trans he
    have hs : (T/2)^2 ≤ (T*(1-u-v))^2 := by gcongr; linarith [mul_le_mul_of_nonneg_left hd hT.le]
    have hwt : w*T^2 ≤ 8*C := by nlinarith [mul_le_mul_of_nonneg_left hs hw,mul_nonneg hw htd]
    have htv : 1/2≤T*v := ht.trans (mul_le_mul_of_nonneg_left huv hT.le)
    have hprod := mul_le_mul ht htv (by norm_num) (mul_pos hT hu).le
    have huvw : w ≤ 32*C*u*v := by
      by_contra! hg
      nlinarith [mul_pos (sub_pos.mpr hg) (sq_pos_of_pos hT),mul_le_mul_of_nonneg_left hprod hC.le]
    exact huvw.trans ((by nlinarith [mul_nonneg (mul_nonneg hC.le hu.le) hv'.le,mul_nonneg hu.le hv'.le] : 32*C*u*v≤64*(1+C)*u*v).trans (le_mul_of_one_le_right hUV hEnv))
end OMA.Aux277470
namespace OMA.Aux277470
open OMA.S_mo_277470 Filter Topology Real Set MeasureTheory Finset

lemma density_bound : ∃ B : ℝ, 0<B ∧ ∀ n i u, u∈cell n i → u*dens n i≤B := by
  obtain ⟨b,hb⟩ := density_limits.2.bddAbove_range
  refine ⟨max b 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro n i u hu
  have hh := (le_div_iff₀ (hpos n)).mp hu.2
  unfold dens; rw [←mul_div_assoc]
  exact (div_le_div_of_nonneg_right hh (mul_pos (point_pos i) (width_pos i)).le).trans ((hb (Set.mem_range_self i)).trans (le_max_left _ _))

lemma board_bound (B : ℝ) (hB : 0<B) (hb : ∀ n i u,u∈cell n i → u*dens n i≤B)
    (n : ℕ) (hn : 0<n) (u v : ℝ) (hu : u∈Set.Ioo 0 1) (hv : v∈Set.Ioo 0 1) :
    ‖board n (u,v)‖ ≤ (64*(1+constantA)*B^2)*envelope u v := by
  have hen : 0 ≤ envelope u v := by unfold envelope; linarith [spike_pos hu.1 hv.2,spike_pos hv.1 hu.2]
  by_cases both : ∃ i<sizeN n, ∃ j<sizeN n,u∈cell n i ∧ v∈cell n j
  · obtain ⟨i,hi,j,hj,hcu,hcv⟩ := both
    let w := |kerN n i j|
    have hb1 := (kernel_cap n i j hn).1
    have he := exp_bound hn hcu hcv
    have huu : 1/2≤horizon n*u := by linarith [(div_lt_iff₀ (hpos n)).mp hcu.1,node_lb i]
    have hvv : 1/2≤horizon n*v := by linarith [(div_lt_iff₀ (hpos n)).mp hcv.1,node_lb j]
    have hh : w ≤ (64*(1+constantA))*u*v*envelope u v := by
      rcases le_total u v with h|h
      · exact sector constant_pos (abs_nonneg _) hb1 (hpos n) hu.1 hv.2 h huu he
      · have h' := sector constant_pos (abs_nonneg _) hb1 (hpos n) hv.1 hu.2 h hvv
          (show w*exp (horizon n*(1-v-u)) ≤ _ by rw [show 1-v-u=1-u-v by ring]; exact he)
        simpa only [envelope,add_right_comm,mul_right_comm] using h'
    have di : 0<dens n i := div_pos (hpos n) (mul_pos (point_pos i) (width_pos i))
    have dj : 0<dens n j := div_pos (hpos n) (mul_pos (point_pos j) (width_pos j))
    rw [board_at' hi hj hcu hcv,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos di,abs_of_pos dj]
    have hg := mul_le_mul (hb n i u hcu) (hb n j v hcv) (mul_pos hv.1 dj).le hB.le
    have hB' := mul_le_mul_of_nonneg_right hh (mul_pos di dj).le
    have := mul_le_mul_of_nonneg_left hg (mul_nonneg (show 0≤64*(1+constantA) by linarith [constant_pos]) hen)
    change |kerN n i j| ≤ _ at hh
    dsimp only [w] at hB'; linarith
  · have hz : board n (u,v)=0 := by
      apply Finset.sum_eq_zero; intro i hi; apply Finset.sum_eq_zero; intro j hj
      apply Set.indicator_of_notMem; exact fun h => both ⟨i,mem_range.mp hi,j,mem_range.mp hj,h⟩
    rw [hz,norm_zero]; exact mul_nonneg (by have := constant_pos; positivity) hen

lemma env_integrable : Integrable (fun v : ℝ×ℝ => envelope v.1 v.2) (μ.prod μ) := by
  have hpow : IntervalIntegrable (fun x : ℝ => x^(-(1/2:ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hr : IntervalIntegrable (fun x : ℝ => (sqrt x)⁻¹) volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hpow).congr_fun _ measurableSet_Ioc
    intro x hx
    change x^(-(1/2:ℝ)) = (sqrt x)⁻¹
    rw [Real.rpow_neg hx.1.le,Real.sqrt_eq_rpow]
  have hl : Integrable (fun x:ℝ => (sqrt x)⁻¹) μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hr
  have hh : IntervalIntegrable (fun x : ℝ => (sqrt (1-x))⁻¹) volume 0 1 := by simpa using (hr.comp_sub_left 1).symm
  have hright : Integrable (fun x:ℝ => (sqrt (1-x))⁻¹) μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hh
  have h := hl.mul_prod hright
  exact ((integrable_const (1:ℝ)).add h).add h.swap

lemma good_ae : ∀ᵐ v : ℝ×ℝ ∂μ.prod μ,v.1∈Set.Ioo 0 1 ∧ v.2∈Set.Ioo 0 1 ∧ v.1+v.2 ≠ 1 := by
  have hset : MeasurableSet {v : ℝ×ℝ | v.1∈Set.Ioo 0 1 ∧ v.2∈Set.Ioo 0 1 ∧ v.1+v.2≠1} := by measurability
  apply (Measure.ae_prod_iff_ae_ae hset).mpr
  have haa : ∀ᵐ u : ℝ ∂μ,u∈Set.Ioo 0 1 := by
    unfold μ; filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := (0:ℝ)) (b := 1)),
      ae_restrict_of_ae (s := Set.Ioc 0 1) ((volume : Measure ℝ).ae_ne 1)] with u hu hne
    exact ⟨hu.1,lt_of_le_of_ne hu.2 hne⟩
  filter_upwards [haa] with u hu
  have hne : ∀ᵐ v : ℝ ∂μ,v≠1-u := ae_restrict_of_ae ((volume : Measure ℝ).ae_ne _)
  filter_upwards [haa,hne] with v hv hh
  exact ⟨hu,hv,fun h => hh (by linarith)⟩

lemma total_limit : ∃ L : ℝ, Tendsto (fun n : ℕ => ∑' ij : ℕ × ℕ, term n ij.1 ij.2) atTop (𝓝 L) := by
  let target := fun v : ℝ×ℝ => if v.1+v.2<1 then 0 else -(v.1⁻¹*v.2⁻¹)
  obtain ⟨B,hB,hb⟩ := density_bound
  let D := 64*(1+constantA)*B^2
  have ht : Tendsto (fun n => ∫ v, board n v ∂μ.prod μ) atTop (𝓝 (∫ v,target v ∂μ.prod μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun v : ℝ×ℝ => D*envelope v.1 v.2)
    · exact .of_forall fun n => (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => block_integrable n i j).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      filter_upwards [good_ae] with v hv using board_bound B hB hb n hn v.1 v.2 hv.1 hv.2.1
    · exact env_integrable.const_mul D
    · filter_upwards [good_ae] with v hv using board_limit hv.1 hv.2.1 hv.2.2
  refine ⟨(∫ v,target v ∂μ.prod μ)-0,?_⟩
  apply (ht.sub diag_vanish).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  rw [sums n,board_integral n hn]
end OMA.Aux277470

theorem OMA.solution : type_of% @OMA.S_mo_277470.main := OMA.Aux277470.total_limit
