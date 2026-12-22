import OMAStatements.S_mo_296712

namespace OMA.S_mo_296712
open MeasureTheory Metric Filter Finset
open scoped Pointwise Topology ENNReal RealInnerProductSpace
noncomputable section

private theorem dir_closed {n : ℕ} (A : M n) (a : Fin n → ℝ) (r : ℝ) : IsClosed (directions A a r) := by
  rw [directions,Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_le <;> fun_prop

private theorem all_dirs {n : ℕ} (A : M n) (a : Fin n → ℝ) (r : ℝ) (hr : 0≤r) (ha : ∀ i, 0≤a i) :
    directions A a r=Set.univ ↔ ∀ i, r*‖row A i‖≤a i := by
  constructor
  · intro hall i
    let y := row A i
    by_cases hy : y=0
    · change r*‖y‖≤a i
      simp [hy,ha i]
    have hn := norm_pos_iff.mpr hy
    let u : sphere (0 : E n) 1 := ⟨‖y‖⁻¹ • y, by simp [norm_smul, hn.ne']⟩
    have hu := Set.eq_univ_iff_forall.mp hall u i
    change r*|inner ℝ y (‖y‖⁻¹ • y)|≤a i at hu
    change r*‖y‖≤a i
    rw [real_inner_smul_right,real_inner_self_eq_norm_mul_norm,←mul_assoc,inv_mul_cancel₀ hn.ne',one_mul,abs_of_nonneg (norm_nonneg _)] at hu
    exact hu
  · intro h
    apply Set.eq_univ_of_forall
    intro u i
    have hu := mem_sphere_zero_iff_norm.mp u.property
    exact (mul_le_mul_of_nonneg_left (by simpa [hu] using abs_real_inner_le_norm (row A i) (u : E n)) hr).trans (h i)

private theorem cone_area {n : ℕ} (hn : 0<n) (A : M n) (a : Fin n → ℝ) (r : ℝ) :
    area A a r = ENNReal.ofReal r^(n-1)*n*volume (relaxed A a r 0) := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [area, Measure.toSphere_apply' _ (dir_closed A a r).measurableSet, ←mul_assoc]
  simp only [finrank_euclideanSpace_fin]
  congr 1
  apply measure_congr
  have hO : ∀ᵐ x : E n ∂volume, x≠0 := volume.ae_ne 0
  have hS : ∀ᵐ x : E n ∂volume, x∉sphere (0 : E n) 1 := by
    exact measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume 0 1)
  filter_upwards [hO,hS] with x hx hs
  apply propext
  constructor
  · rintro ⟨c,hc,_,⟨u,hu,rfl⟩,rfl⟩
    have hu' := mem_sphere_zero_iff_norm.mp u.property
    have hnorm : ‖c • (u : E n)‖=c := by simp [norm_smul,Real.norm_eq_abs,abs_of_pos hc.1,hu']
    refine ⟨by simpa [hnorm] using hc.2.le,fun i => ?_⟩
    have hi := hu i
    change r*|inner ℝ (row A i) (u : E n)| ≤ a i at hi
    rw [real_inner_smul_right,abs_mul,abs_of_pos hc.1,hnorm,mul_zero,add_zero]
    nlinarith [mul_le_mul_of_nonneg_left hi hc.1.le]
  · intro h
    have hp := norm_pos_iff.mpr hx
    have hu : ‖x‖<1 := lt_of_le_of_ne (by simpa using h.1) (fun e => hs (mem_sphere_zero_iff_norm.mpr e))
    let u : sphere (0 : E n) 1 := ⟨‖x‖⁻¹ • x, by simp [norm_smul,hp.ne']⟩
    refine ⟨‖x‖,⟨hp,hu⟩,(u : E n),⟨u,?_,rfl⟩,?_⟩
    · intro i
      have hi := h.2 i
      simp only [mul_zero,add_zero] at hi
      change r * |inner ℝ (row A i) (‖x‖⁻¹ • x)|≤a i
      rw [real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr hp)]
      calc _ = (r*|inner ℝ (row A i) x|)/‖x‖ := by ring
           _ ≤ _ := (div_le_iff₀ hp).mpr hi
    · dsimp [u]
      rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
end
end OMA.S_mo_296712

namespace OMA.S_mo_296712
open MeasureTheory Metric Filter Finset
open scoped Pointwise Topology ENNReal RealInnerProductSpace
noncomputable section

private def box {n m : ℕ} (g : Grid n m) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i => Set.Ico (low (g i)) (low (g i)+step m)
private def cell {n m : ℕ} (g : Grid n m) : Set (E n) := WithLp.ofLp ⁻¹' box g
private theorem cell_mem {n m : ℕ} {g : Grid n m} {x : E n} :
    x∈cell g ↔ ∀ i, low (g i)≤x i ∧ x i<low (g i)+step m := by
  simp [cell,box,Set.mem_pi]
private theorem box_meas {n m : ℕ} (g : Grid n m) : MeasurableSet (box g) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico
private theorem cell_vol {n m : ℕ} (g : Grid n m) : volume (cell g) = ENNReal.ofReal (step m)^n := by
  rw [cell,(PiLp.volume_preserving_ofLp _).measure_preimage (box_meas g).nullMeasurableSet]
  simp [box,Real.volume_pi_Ico]
private theorem step_pos (m : ℕ) : 0<step m := by unfold step; positivity

private theorem cell_disj {n m : ℕ} {g h : Grid n m} (hne : g≠h) : Disjoint (cell g) (cell h) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨hx₁,hx₂⟩ := cell_mem.mp hx i
  obtain ⟨hy₁,hy₂⟩ := cell_mem.mp hy i
  have gap {a b : Fin (4*(m+1))} (hab : a<b) : low a+step m≤low b := by
    have hh : (a.val:ℝ)+1≤b.val := by exact_mod_cast (show a.val+1≤b.val from hab)
    dsimp [low]
    nlinarith [mul_le_mul_of_nonneg_right hh (step_pos m).le]
  rcases lt_or_gt_of_ne hi with hg|hg
  · exact (not_lt_of_ge (gap hg)) (hy₁.trans_lt hx₂)
  · exact (not_lt_of_ge (gap hg)) (hx₁.trans_lt hy₂)

private theorem covered {n : ℕ} {x : E n} (hx : ‖x‖≤1) (m : ℕ) :
    ∃ g : Grid n m, x∈cell g := by
  have hcoord (i : Fin n) : -1≤x i ∧ x i≤1 :=
    abs_le.mp ((PiLp.norm_apply_le x i).trans hx)
  let idx (i : Fin n) := ⌊(x i+2)*((m:ℝ)+1)⌋₊
  have hpos : 0<(m:ℝ)+1 := by positivity
  have bot (i : Fin n) : (idx i:ℝ)≤(x i+2)*((m:ℝ)+1) :=
    Nat.floor_le (mul_nonneg (by linarith [(hcoord i).1]) hpos.le)
  have top (i : Fin n) : (x i+2)*((m:ℝ)+1)<(idx i:ℝ)+1 := Nat.lt_floor_add_one _
  have lim (i : Fin n) : idx i<4*(m+1) := by
    have hh : (idx i:ℝ)<4*((m:ℝ)+1) := (bot i).trans_lt (mul_lt_mul_of_pos_right (by linarith [(hcoord i).2]) hpos)
    exact_mod_cast hh
  refine ⟨fun i => ⟨idx i,lim i⟩,cell_mem.mpr fun i => ?_⟩
  dsimp [low,step]
  constructor
  · have := (div_le_iff₀ hpos).2 (bot i)
    linarith [show (idx i:ℝ)*((m:ℝ)+1)⁻¹=(idx i:ℝ)/((m:ℝ)+1) by ring]
  · have := (lt_div_iff₀ hpos).2 (top i)
    linarith [show ((idx i:ℝ)+1)/((m:ℝ)+1)=(idx i:ℝ)*((m:ℝ)+1)⁻¹+((m:ℝ)+1)⁻¹ by ring]

private theorem cell_close {n m : ℕ} {x : E n} {g : Grid n m} (hx : x∈cell g) :
    ‖x-corner g‖≤err n m := by
  let f (i : Fin n) := x i-low (g i)
  have hn (i : Fin n) : 0≤f i := sub_nonneg.mpr (cell_mem.mp hx i).1
  have hl (i : Fin n) : f i ≤ step m := by dsimp [f]; linarith [(cell_mem.mp hx i).2]
  have hh : ‖x-corner g‖^2 ≤ (∑ i,f i)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact sum_sq_le_sq_sum_of_nonneg (fun i _ => hn i)
  have hsum : 0≤∑ i,f i := sum_nonneg fun i _ => hn i
  have h₁ : ‖x-corner g‖ ≤ ∑ i,f i := by nlinarith
  refine h₁.trans ((sum_le_sum (s := univ) (fun i _ => hl i)).trans_eq ?_)
  simp [err]
end
end OMA.S_mo_296712

namespace OMA.S_mo_296712
open MeasureTheory Metric Filter Finset
open scoped Pointwise Topology ENNReal RealInnerProductSpace
noncomputable section

private theorem relax_closed {n : ℕ} (A : M n) (a : Fin n → ℝ) (r e : ℝ) : IsClosed (relaxed A a r e) := by
  rw [relaxed,Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter ?_ (isClosed_iInter fun i => ?_)
  · apply isClosed_le <;> fun_prop
  · apply isClosed_le <;> fun_prop

private theorem enlarge {n : ℕ} (A : M n) (a : Fin n → ℝ) (r : ℝ) (hr : 0≤r)
    (ha : ∀ i, 0≤a i) {x y : E n} {e h : ℝ} (hx : x∈relaxed A a r e) (hd : ‖x-y‖≤h) :
    y∈relaxed A a r (e+h) := by
  have h₁ : ‖x‖-‖y‖≤h := (norm_sub_norm_le _ _).trans hd
  have h₂ : ‖y‖-‖x‖≤h := (norm_sub_norm_le _ _).trans (by rwa [norm_sub_rev])
  refine ⟨by linarith [hx.1],fun i => ?_⟩
  let v := row A i
  have hz : |inner ℝ v y|-|inner ℝ v x| ≤ ‖v‖*h := calc
    _ ≤ |inner ℝ v y-inner ℝ v x| := abs_sub_abs_le_abs_sub _ _
    _ = |inner ℝ v (y-x)| := by rw [inner_sub_right]
    _ ≤ ‖v‖*‖y-x‖ := abs_real_inner_le_norm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rwa [norm_sub_rev]) (norm_nonneg _)
  have hh := hx.2 i
  change r*|inner ℝ v x|≤a i*‖x‖+(r*‖v‖+a i)*e at hh
  change r*|inner ℝ v y|≤a i*‖y‖+(r*‖v‖+a i)*(e+h)
  nlinarith [mul_le_mul_of_nonneg_left hz hr,mul_le_mul_of_nonneg_left h₁ (ha i)]

private theorem relax_limit {n : ℕ} (A : M n) (a : Fin n → ℝ) (r : ℝ) (hr : 0≤r)
    (ha : ∀ i, 0≤a i) :
    Tendsto (fun m => volume (relaxed A a r (err n m+err n m))) atTop (𝓝 (volume (relaxed A a r 0))) := by
  let f (m : ℕ) := err n m+err n m
  have he : Tendsto step atTop (𝓝 0) := by
    change Tendsto (fun m : ℕ => ((m:ℝ)+1)⁻¹) _ _
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hf : Tendsto f atTop (𝓝 0) := by
    simpa [f,err] using (he.const_mul (n:ℝ)).add (he.const_mul (n:ℝ))
  have hpos (m : ℕ) : 0≤f m := by dsimp [f,err,step]; positivity
  have hm : Antitone f := by
    intro i j hij
    dsimp [f,err,step]
    gcongr
  have mono {u v : ℝ} (h : u≤v) : relaxed A a r u ⊆ relaxed A a r v := by
    intro x hx
    exact ⟨hx.1.trans (by linarith),fun i => (hx.2 i).trans (by gcongr; exact add_nonneg (mul_nonneg hr (norm_nonneg _)) (ha i))⟩
  have hi : (⋂ m, relaxed A a r (f m))=relaxed A a r 0 := by
    ext x
    rw [Set.mem_iInter]
    refine ⟨fun hh => ⟨?_,fun i => ?_⟩,fun hx m => mono (hpos m) hx⟩
    · simpa using (ge_of_tendsto (tendsto_const_nhds.add hf) (Eventually.of_forall fun m => (hh m).1))
    · simpa using (ge_of_tendsto (tendsto_const_nhds.add (hf.const_mul (r*‖row A i‖+a i)))
        (Eventually.of_forall fun m => (hh m).2 i))
  have hfin : volume (relaxed A a r (f 0))≠∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono (t := closedBall (0 : E n) (1+f 0)) ?_) (measure_closedBall_lt_top)
    intro x hx
    simpa using hx.1
  have hh := tendsto_measure_iInter_atTop (μ := (volume : Measure (E n)))
    (s := fun m => relaxed A a r (f m)) (fun m => (relax_closed A a r _).measurableSet.nullMeasurableSet)
    (fun _ _ h => mono (hm h)) ⟨0,hfin⟩
  rwa [hi] at hh
end
end OMA.S_mo_296712

namespace OMA.S_mo_296712
open MeasureTheory Metric Filter Finset
open scoped Pointwise Topology ENNReal RealInnerProductSpace
noncomputable section

private theorem signed_null {n : ℕ} (v : E n) {a r : ℝ} (ha : 0≤a) (hr : 0<r) (h : a<r*‖v‖) :
    volume {x : E n | a*‖x‖=r*inner ℝ v x} = 0 := by
  let C := {x : E n | a*‖x‖ ≤ r*inner ℝ v x}
  have hC : Convex ℝ C := by
    intro x hx y hy p q hp hq _
    change a*‖x‖≤_ at hx
    change a*‖y‖≤_ at hy
    change a*‖p • x+q • y‖ ≤ r*inner ℝ v (p • x+q • y)
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    have ht := norm_add_le (p • x) (q • y)
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg hq] at ht
    nlinarith [mul_le_mul_of_nonneg_left ht ha,mul_le_mul_of_nonneg_left hx hp,mul_le_mul_of_nonneg_left hy hq]
  apply measure_mono_null (t := frontier C) _ (hC.addHaar_frontier volume)
  intro x hx
  change a*‖x‖=r*inner ℝ v x at hx
  apply (mem_frontier_iff_notMem_interior (show x∈C from hx.le)).2
  intro hi
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have hv : 0<‖v‖ := by by_contra! hz; nlinarith [mul_nonpos_of_nonneg_of_nonpos hr.le hz]
  let c := ε/(2*‖v‖)
  have hc : 0<c := by dsimp [c]; positivity
  have heq : c*‖v‖=ε/2 := by dsimp [c]; field_simp
  have hy : x-c • v ∈ ball x ε := by
    simp [mem_ball,norm_smul,Real.norm_eq_abs,abs_of_pos hc,heq]
    linarith
  have hin := he hy
  change a*‖x-c • v‖≤r*inner ℝ v (x-c • v) at hin
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_mul_norm] at hin
  have hn := norm_sub_norm_le x (x-c • v)
  simp only [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos hc] at hn
  nlinarith [mul_le_mul_of_nonneg_left hn ha, mul_lt_mul_of_pos_right h (mul_pos hc hv)]

private theorem padded_nonneg {n : ℕ} (A : M n) (a : Fin n → ℝ) (r : ℝ) (ha : ∀ i, 0≤a i) (i) :
    0≤padded A a r i := by unfold padded; split <;> linarith [ha i]

private theorem relax_padded {n : ℕ} (A : M n) (a : Fin n → ℝ) (r : ℝ) (hr : 0≤r) :
    relaxed A (padded A a r) r 0 = relaxed A a r 0 := by
  ext x
  simp only [relaxed,Set.mem_ofPred_eq,add_zero,mul_zero]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  unfold padded
  split
  · next h =>
      have hi : r*|inner ℝ (row A i) x|≤a i*‖x‖ := calc
        _ ≤ r*(‖row A i‖*‖x‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hr
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg x)]
      exact ⟨fun _ => hi,fun _ => hi.trans (by nlinarith [norm_nonneg x])⟩
  · rfl

private theorem active_null {n : ℕ} (hn : 0<n) (A : M n) (a : Fin n → ℝ) (r : ℝ)
    (hr : 0<r) (ha : ∀ i, 0≤a i) (i : Fin n) :
    ∀ᵐ x : E n ∂volume, r*|inner ℝ (row A i) x|≠padded A a r i*‖x‖ := by
  let : NeZero n := ⟨hn.ne'⟩
  let v := row A i
  by_cases h : r*‖v‖≤a i
  · filter_upwards [volume.ae_ne (0 : E n)] with x hx
    have hi := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v x) hr.le
    have hp := norm_pos_iff.mpr hx
    rw [padded,if_pos h]
    change r*|inner ℝ v x|≠(a i+1)*‖x‖
    exact ne_of_lt (by nlinarith [mul_le_mul_of_nonneg_right h hp.le])
  · have h₁ := measure_eq_zero_iff_ae_notMem.mp (signed_null v (ha i) hr (lt_of_not_ge h))
    have h₂ := measure_eq_zero_iff_ae_notMem.mp (signed_null (-v) (ha i) hr (by simpa using lt_of_not_ge h))
    filter_upwards [h₁,h₂] with x hx hy
    rw [padded,if_neg h]
    change a i*‖x‖≠r*inner ℝ v x at hx
    change a i*‖x‖≠r*inner ℝ (-v) x at hy
    change r*|inner ℝ v x|≠a i*‖x‖
    by_cases hp : 0 ≤ inner ℝ v x
    · rwa [abs_of_nonneg hp,ne_comm]
    · rwa [abs_of_neg (lt_of_not_ge hp),←inner_neg_left,ne_comm]
end
end OMA.S_mo_296712

namespace OMA.S_mo_296712
open MeasureTheory Metric Filter Finset
open scoped Pointwise Topology ENNReal RealInnerProductSpace
noncomputable section

private theorem inside_limit {n : ℕ} (hn : 0<n) (A : M n) (a : Fin n → ℝ) (r : ℝ) (hr : 0<r)
    (ha : ∀ i, 0≤a i) :
    Tendsto (fun m => volume (relaxed A (padded A a r) r (-err n m-err n m))) atTop
      (𝓝 (volume (relaxed A a r 0))) := by
  let : NeZero n := ⟨hn.ne'⟩
  let b := padded A a r
  let f (m : ℕ) := -err n m-err n m
  have hb (i) : 0≤b i := padded_nonneg A a r ha i
  have he : Tendsto step atTop (𝓝 0) := by
    change Tendsto (fun m : ℕ => ((m:ℝ)+1)⁻¹) _ _
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hf : Tendsto f atTop (𝓝 0) := by
    simpa [f,err] using (he.const_mul (n:ℝ)).neg.sub (he.const_mul (n:ℝ))
  have hm : Monotone f := by intro i j hij; dsimp [f,err,step]; gcongr
  have fn (m : ℕ) : f m≤0 := by
    have hh : 0≤err n m := by dsimp [err,step]; positivity
    dsimp only [f]
    linarith
  have mono {u v : ℝ} (h : u≤v) : relaxed A b r u⊆relaxed A b r v := by
    intro x hx
    exact ⟨hx.1.trans (by linarith),fun i => (hx.2 i).trans (by gcongr; exact add_nonneg (mul_nonneg hr.le (norm_nonneg _)) (hb i))⟩
  have hun : volume (⋃ m, relaxed A b r (f m))=volume (relaxed A b r 0) := by
    apply measure_congr
    have hsph : ∀ᵐ x : E n ∂volume, x∉sphere (0 : E n) 1 :=
      measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume 0 1)
    have hall : ∀ᵐ x : E n ∂volume, ∀ i, r*|inner ℝ (row A i) x|≠b i*‖x‖ :=
      ae_all_iff.mpr (active_null hn A a r hr ha)
    filter_upwards [hsph,hall] with x hs hx
    apply propext
    change x∈(⋃ m, relaxed A b r (f m)) ↔ x∈relaxed A b r 0
    rw [Set.mem_iUnion]
    refine ⟨fun ⟨m,h⟩ => mono (fn m) h,fun h => ?_⟩
    have hnorm : ‖x‖<1 := lt_of_le_of_ne (by simpa using h.1) (fun e => hs (mem_sphere_zero_iff_norm.mpr e))
    have ev {L v : ℝ} (h : v<L) {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 L)) : ∀ᶠ m in atTop, v≤g m :=
      (hg.eventually (lt_mem_nhds h)).mono fun _ h => le_of_lt h
    have e₁ : ∀ᶠ m in atTop, ‖x‖≤1+f m := ev hnorm (by simpa using (tendsto_const_nhds (x := (1:ℝ))).add hf)
    have e₂ : ∀ᶠ m in atTop, ∀ i, r*|inner ℝ (row A i) x|≤b i*‖x‖+(r*‖row A i‖+b i)*f m := by
      apply eventually_all.mpr
      intro i
      apply ev (lt_of_le_of_ne (by simpa using h.2 i) (hx i))
      simpa using (tendsto_const_nhds (x := b i*‖x‖)).add (hf.const_mul (r*‖row A i‖+b i))
    exact (e₁.and e₂).exists
  have hh := tendsto_measure_iUnion_atTop (μ := (volume : Measure (E n)))
    (s := fun m => relaxed A b r (f m)) (fun _ _ h => mono (hm h))
  rw [hun,show relaxed A b r 0=relaxed A a r 0 from relax_padded A a r hr.le] at hh
  exact hh
end
end OMA.S_mo_296712

namespace OMA.S_mo_296712
open MeasureTheory Metric Filter Finset
open scoped Pointwise Topology ENNReal RealInnerProductSpace
noncomputable section

private theorem counts_at {n : ℕ} (A : M n) (a : Fin n → ℝ) (r : ℝ) (hr : 0≤r)
    (ha : ∀ i, 0≤a i) (m : ℕ) (e : ℝ) (he : e≤err n m) (s : Finset (Grid n m))
    (hm : ∀ g, g∈s ↔ corner g ∈ relaxed A a r e) :
    volume (relaxed A a r (e-err n m)) ≤ s.card * ENNReal.ofReal (step m)^n ∧
      s.card * ENNReal.ofReal (step m)^n ≤ volume (relaxed A a r (e+err n m)) := by
  classical
  let U := ⋃ g ∈ s, cell g
  have hv : volume U = s.card * ENNReal.ofReal (step m)^n := by
    dsimp only [U]
    rw [measure_biUnion_finset]
    · simp [cell_vol]
    · intro g _ h _ hg
      exact cell_disj hg
    · intro g _
      exact (box_meas g).preimage (PiLp.volume_preserving_ofLp _).measurable
  change volume _ ≤ s.card * _ ∧ s.card * _ ≤ volume _
  rw [←hv]
  constructor
  · apply measure_mono
    intro x hx
    obtain ⟨g,hg⟩ := covered (by linarith [hx.1]) m
    have hkeep : g∈s := by
      apply (hm g).mpr
      simpa using enlarge A a r hr ha hx (cell_close hg)
    exact Set.mem_iUnion.mpr ⟨g,Set.mem_iUnion.mpr ⟨hkeep,hg⟩⟩
  · apply measure_mono
    intro x hx
    obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hg',hc⟩ := Set.mem_iUnion.mp hg
    apply enlarge A a r hr ha ((hm g).mp hg')
    rw [norm_sub_rev]
    exact cell_close hc
end
end OMA.S_mo_296712

open OMA.S_mo_296712 Filter MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_296712.main := by
  intro n hn A a r hr ha
  have out (m : ℕ) := counts_at A a r hr.le ha m (err n m) le_rfl (kept A a r m)
    (by classical intro g; simp [kept])
  simp only [sub_self] at out
  have inn (m : ℕ) := counts_at A (padded A a r) r hr.le (padded_nonneg A a r ha) m (-err n m)
    (neg_le_self (by dsimp [err,step]; positivity)) (innerKept A a r m) (by classical intro g; simp [innerKept])
  simp only [neg_add_cancel,relax_padded A a r hr.le] at inn
  rw [cone_area hn]
  refine ⟨all_dirs A a r hr.le ha,?_,?_,?_⟩
  · intro m
    constructor
    · unfold lower
      gcongr
      exact (inn m).2
    · unfold upper
      gcongr
      exact (out m).1
  · have hh := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (relax_limit A a r hr.le ha)
      (fun m => (out m).1) (fun m => (out m).2)
    exact ((ENNReal.continuous_const_mul (a := ENNReal.ofReal r^(n-1)*n) (by finiteness)).tendsto _).comp hh
  · have hh := tendsto_of_tendsto_of_tendsto_of_le_of_le (inside_limit hn A a r hr ha) tendsto_const_nhds
      (fun m => (inn m).1) (fun m => (inn m).2)
    exact ((ENNReal.continuous_const_mul (a := ENNReal.ofReal r^(n-1)*n) (by finiteness)).tendsto _).comp hh
