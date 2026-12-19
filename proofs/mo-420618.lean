import OMAStatements.S_mo_420618

namespace OMA.S_mo_420618
open Set Metric Filter
open scoped Topology ENNReal

private lemma coord_cont (i : ℕ) : Continuous (fun x : E => x i) :=
  (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i).continuous
private lemma gauge_zero : gauge 0=0 := by simp [gauge]
private lemma gauge_add (x y : E) : gauge (x+y) ≤ gauge x+gauge y := by
  apply iSup_le; intro j
  have h : (2:ℝ)^j*|x j+y j| ≤ 2^j*|x j|+2^j*|y j| := by
    rw [←mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
  exact (ENNReal.ofReal_le_ofReal h).trans (by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (le_iSup (fun i => ENNReal.ofReal ((2:ℝ)^i*|x i|)) j)
      (le_iSup (fun i => ENNReal.ofReal ((2:ℝ)^i*|y i|)) j))
private lemma gauge_smul (r : ℝ) (x : E) : gauge (r • x)=ENNReal.ofReal |r| * gauge x := by
  unfold gauge
  rw [ENNReal.mul_iSup]
  congr 1; funext j
  change ENNReal.ofReal ((2:ℝ)^j*|r*x j|) = _
  rw [abs_mul,←ENNReal.ofReal_mul (abs_nonneg r)]
  congr 1; ring

private lemma gauge_lsc : LowerSemicontinuous gauge := by
  apply lowerSemicontinuous_iSup
  intro i
  exact (ENNReal.continuous_ofReal.comp (continuous_const.mul (coord_cont i).abs)).lowerSemicontinuous

private lemma weight_pos (j : ℕ) : 0<weight j := by dsimp [weight]; positivity
private lemma weight_mul (j : ℕ) : (2:ℝ)^j*weight j=1 := by
  rw [weight,←mul_pow]; norm_num
private lemma mem_unit (x : E) : x∈unitBall ↔ ∀ j : ℕ, |x j| ≤ weight j := by
  change (⨆ j : ℕ,ENNReal.ofReal ((2:ℝ)^j*|x j|))≤1 ↔ _
  simp only [iSup_le_iff,ENNReal.ofReal_le_one]
  constructor
  · intro h j
    apply (mul_le_mul_iff_right₀ (by positivity : 0<(2:ℝ)^j)).mp
    rw [weight_mul]; exact h j
  · intro h j
    rw [←weight_mul j]; exact mul_le_mul_of_nonneg_left (h j) (by positivity)

private lemma dense_finite : Dense {x : E | gauge x<⊤} := by
  intro x
  apply mem_closure_of_tendsto (lp.hasSum_single (p:=1) (by norm_num) x)
  apply Eventually.of_forall
  intro s
  change gauge (∑ j ∈ s,lp.single 1 j (x j)) < ⊤
  induction s using Finset.induction_on with
  | empty => simp [gauge_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    apply (gauge_add _ _).trans_lt
    apply ENNReal.add_lt_top.mpr
    refine ⟨?_,ih⟩
    apply lt_of_le_of_lt (b:=ENNReal.ofReal ((2:ℝ)^j*|x j|)) _ ENNReal.ofReal_lt_top
    apply iSup_le; intro l
    by_cases hl : l=j
    · subst l; simp
    · simp [Pi.single_eq_of_ne hl]

private lemma unit_compact : IsCompact unitBall := by
  let Box := ℕ → Set.Icc (-1:ℝ) 1
  let g (j : ℕ) (u : Box) : E := lp.single 1 j (weight j*(u j).val)
  let Φ (u : Box) := ∑' j,g j u
  have hc (j : ℕ) : Continuous (g j) := by
    change Continuous (fun u : Box => lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 1 j (weight j*(u j).val))
    fun_prop
  have hs : Summable weight := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hb (j : ℕ) (u : Box) : ‖g j u‖ ≤ weight j := by
    change ‖(lp.single 1 j (weight j*(u j).val) : E)‖ ≤ weight j
    rw [lp.norm_single (by norm_num : 0<(1:ℝ≥0∞)),Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos j)]
    exact mul_le_of_le_one_right (weight_pos j).le (abs_le.mpr (u j).2)
  have ht : Continuous Φ := continuous_tsum hc hs hb
  have hclosed : IsClosed unitBall := gauge_lsc.isClosed_preimage 1
  apply (isCompact_range ht).of_isClosed_subset hclosed
  intro x hx
  have hh := (mem_unit x).mp hx
  let u (j : ℕ) : Set.Icc (-1:ℝ) 1 := ⟨x j/weight j,by
    obtain ⟨h1,h2⟩ := abs_le.mp (hh j)
    constructor
    · apply (le_div_iff₀ (weight_pos j)).mpr; linarith
    · apply (div_le_iff₀ (weight_pos j)).mpr; linarith⟩
  refine ⟨u,?_⟩
  have he (j : ℕ) : g j u=lp.single 1 j (x j) := by
    dsimp [g,u]; congr 1; field_simp [(weight_pos j).ne']
  simpa [Φ,he] using (lp.hasSum_single (p:=1) (by norm_num) x).tsum_eq

private lemma unit_convex : Convex ℝ unitBall := by
  intro x hx y hy a b ha hb he
  apply (mem_unit _).mpr
  intro j
  change |a*x j+b*y j| ≤ _
  calc
    _ ≤ |a*x j|+|b*y j| := abs_add_le _ _
    _ ≤ a*weight j+b*weight j := by
      rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left ((mem_unit _).mp hx _) ha)
        (mul_le_mul_of_nonneg_left ((mem_unit _).mp hy _) hb)
    _ = _ := by rw [←add_mul,he,one_mul]

private lemma unit_balanced : Balanced ℝ unitBall := by
  intro a ha z hz
  obtain ⟨x,hx,rfl⟩ := hz
  apply (mem_unit _).mpr; intro j
  change |a*x j| ≤ _
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans ((mem_unit _).mp hx _)

private lemma axis_val (i j : ℕ) : axis i j = if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j; simp [axis]
  · simp [axis,h]
private lemma axis_norm (i : ℕ) : ‖axis i‖=1 := by simp [axis,lp.norm_single (by norm_num : 0<(1:ℝ≥0∞))]
private lemma tilt_val (n j : ℕ) : tilt n j=(if 0=j then 1 else 0)+(2*weight (n+1))*(if n+1=j then 1 else 0) := by
  change axis 0 j + (2*weight (n+1))*axis (n+1) j = _
  rw [axis_val,axis_val]

private lemma scalar_tilt (r : ℝ) (n : ℕ) :
    r • tilt n ∈ unitBall ↔ r∈Set.Icc (-1/2:ℝ) (1/2) := by
  rw [mem_unit]
  constructor
  · intro h
    have hh := h (n+1)
    change |r*tilt n (n+1)| ≤ weight (n+1) at hh
    rw [tilt_val] at hh
    simp [abs_mul,abs_of_pos (weight_pos _)] at hh
    have hlo : |r| * 2 ≤ 1 := by
      apply (mul_le_mul_iff_left₀ (weight_pos (n+1))).mp
      simpa [mul_assoc] using hh
    constructor <;> linarith [le_abs_self r,neg_le_abs r]
  · intro h j
    have hh : |r| ≤ 1/2 := abs_le.mpr ⟨by linarith [h.1],h.2⟩
    change |r*tilt n j| ≤ _
    rw [tilt_val]
    by_cases h0 : j=0
    · subst j; simp [weight]; linarith
    by_cases hj : j=n+1
    · subst j
      simp [abs_mul,abs_of_pos (weight_pos _)]
      nlinarith [mul_le_mul_of_nonneg_right hh (weight_pos (n+1)).le]
    · simp [Ne.symm h0,Ne.symm hj,(weight_pos _).le]

private lemma line_slice (n : ℕ) : ((line n : Set E) ∩ unitBall) =
    (fun r : ℝ => r • tilt n) '' Icc (-1/2) (1/2) := by
  ext x
  constructor
  · rintro ⟨hm,hb⟩
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨r,(scalar_tilt r n).mp hb,rfl⟩
  · rintro ⟨r,hr,rfl⟩
    exact ⟨Submodule.mem_span_singleton.mpr ⟨r,rfl⟩,(scalar_tilt r n).mpr hr⟩

private lemma lines_closed (n : ℕ) : IsClosed (line n : Set E) ∧
    (Submodule.span ℝ ((line n : Set E) ∩ unitBall)).topologicalClosure=line n := by
  have hc : IsClosed (line n : Set E) := by unfold line; exact Submodule.closed_of_finiteDimensional _
  have he : Submodule.span ℝ ((line n : Set E) ∩ unitBall)=line n := by
    apply le_antisymm (Submodule.span_le.mpr inter_subset_left)
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    have ht : (1/2:ℝ) • tilt n ∈ (line n : Set E) ∩ unitBall := by
      rw [line_slice]; exact ⟨1/2,by constructor <;> norm_num,rfl⟩
    have hh := (Submodule.span ℝ ((line n : Set E) ∩ unitBall)).smul_mem 2 (Submodule.subset_span ht)
    simpa [smul_smul] using hh
  exact ⟨hc,by rw [he]; apply SetLike.coe_injective; exact hc.closure_eq⟩

private lemma limit_compact : IsCompact limitSet := isCompact_Icc.image (by fun_prop)
private lemma limit_sub : limitSet ⊆ unitBall := by
  rintro _ ⟨r,hr,rfl⟩
  apply (mem_unit _).mpr; intro j
  change |r*axis 0 j| ≤ _
  by_cases hj : j=0
  · subst j; simp [axis_val,weight]; rw [abs_le]; constructor <;> linarith [hr.1,hr.2]
  · simp [axis_val,Ne.symm hj,(weight_pos _).le]

private lemma converge : Tendsto (fun n => hausdorffDist ((line n : Set E) ∩ unitBall) limitSet) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => weight (n+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  apply squeeze_zero (fun _ => hausdorffDist_nonneg) (fun n => ?_) ht
  rw [line_slice]
  have hd (r : ℝ) (hr : r∈Icc (-1/2:ℝ) (1/2)) : dist (r • tilt n) (r • axis 0) ≤ weight (n+1) := by
    rw [dist_eq_norm,←smul_sub]
    have he : tilt n-axis 0=(2*weight (n+1)) • axis (n+1) := by unfold tilt; abel
    rw [he,norm_smul,norm_smul,axis_norm,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (mul_pos (by norm_num) (weight_pos _))]
    have hh : |r|≤1/2 := abs_le.mpr ⟨by linarith [hr.1],hr.2⟩
    nlinarith [mul_le_mul_of_nonneg_right hh (weight_pos (n+1)).le]
  apply hausdorffDist_le_of_mem_dist (weight_pos _).le
  · rintro _ ⟨r,hr,rfl⟩
    exact ⟨r • axis 0,⟨r,hr,rfl⟩,hd r hr⟩
  · rintro _ ⟨r,hr,rfl⟩
    exact ⟨r • tilt n,⟨r,hr,rfl⟩,by simpa [dist_comm] using hd r hr⟩

private lemma missing : axis 0 ∈ unitBall ∩ ((Submodule.span ℝ limitSet).topologicalClosure : Set E) ∧
    axis 0 ∉ limitSet := by
  have hb : axis 0∈unitBall := by
    apply (mem_unit _).mpr; intro j
    by_cases h : j=0
    · subst j; simp [weight,axis_val]
    · simp [axis_val,Ne.symm h,(weight_pos _).le]
  have ht : (1/2:ℝ) • axis 0 ∈ limitSet := ⟨1/2,by constructor <;> norm_num,rfl⟩
  have hh := (Submodule.span ℝ limitSet).smul_mem 2 (Submodule.subset_span ht)
  have hm : axis 0 ∈ Submodule.span ℝ limitSet := by simpa [smul_smul] using hh
  refine ⟨⟨hb,Submodule.le_topologicalClosure _ hm⟩,?_⟩
  rintro ⟨r,hr,he⟩
  have h := congrArg (fun v : E => v 0) he
  change r*axis 0 0=axis 0 0 at h
  simp [axis_val] at h
  linarith [hr.2]

end OMA.S_mo_420618

open OMA.S_mo_420618 in
theorem OMA.solution : type_of% @OMA.S_mo_420618.main :=
  ⟨⟨gauge_zero,gauge_add,gauge_smul⟩,gauge_lsc,dense_finite,unit_compact,unit_convex,unit_balanced,
    lines_closed,limit_compact,limit_sub,converge,missing⟩
