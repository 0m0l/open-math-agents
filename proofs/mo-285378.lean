import OMAStatements.S_mo_285378
import Mathlib

open Set Filter MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal
open scoped Topology ENNReal NNReal
open OMA.S_mo_285378

namespace OMA.Aux285378

abbrev T := ℝ≥0
abbrev Stream := T → ℝ
noncomputable abbrev content := projectiveFamilyContent isProjectiveMeasureFamily_projectiveFamily

theorem cluster (J : ℕ → Finset T) (K : ∀ n, Set (J n → ℝ)) (hc : ∀ n, IsCompact (K n))
    (x : ℕ → Stream) (hx : ∀ n j, j ≤ n → (J j).restrict (x n) ∈ K j) :
    ∃ z : Stream, ∀ n, (J n).restrict z ∈ K n := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have ht (t : T) (h : ∃ n, t ∈ J n) : ∃ y, Tendsto (fun m => x m t) U (𝓝 y) := by
    obtain ⟨n,hn⟩ := h
    let ev := fun f : J n → ℝ => f ⟨t,hn⟩
    have hk := (hc n).image (continuous_apply (⟨t,hn⟩ : J n))
    let V := U.map (fun m => x m t)
    have hV : ev '' K n ∈ V := by
      apply hU
      filter_upwards [eventually_ge_atTop n] with m hm
      exact ⟨(J n).restrict (x m),hx m n hm,rfl⟩
    obtain ⟨y,_,hy⟩ := hk.ultrafilter_le_nhds' V hV
    exact ⟨y,hy⟩
  let z := fun t => if h : ∃ n, t ∈ J n then (ht t h).choose else 0
  refine ⟨z,?_⟩
  intro n
  apply (hc n).isClosed.mem_of_tendsto (b := (U : Filter ℕ)) (f := fun m => (J n).restrict (x m))
  · apply tendsto_pi_nhds.mpr
    intro j
    have h : ∃ m, (j:T) ∈ J m := ⟨n,j.2⟩
    simpa [z,h,Finset.restrict] using (ht j h).choose_spec
  · exact hU ((eventually_ge_atTop n).mono fun m hm => hx m n hm)

theorem contEmpty {A : ℕ → Set Stream} (ha : ∀ n, A n ∈ measurableCylinders (fun _ : T => ℝ))
    (hanti : Antitone A) (hz : ⋂ n, A n = ∅) : Tendsto (fun n => content (A n)) atTop (𝓝 0) := by
  classical
  have hc : Antitone (fun n => content (A n)) := fun i j hij =>
    projectiveFamilyContent_mono _ (ha j) (ha i) (hanti hij)
  have ht := tendsto_atTop_iInf hc
  suffices he : (⨅ n, content (A n)) = 0 by simpa [he] using ht
  by_contra hn
  obtain ⟨e,ep,es⟩ := ENNReal.exists_pos_sum_of_countable' hn ℕ
  choose J S Sm hA using fun n => (mem_measurableCylinders (A n)).mp (ha n)
  choose K Ks Kc Ke using fun n => (Sm n).exists_isCompact_sdiff_lt (μ := projectiveFamily (J n))
    (measure_ne_top _ _) (ep n).ne'
  let D := fun n => A n \ cylinder (J n) (K n)
  have Dm n : D n ∈ measurableCylinders (fun _ : T => ℝ) := isSetRing_measurableCylinders.sdiff_mem
    (ha n) (cylinder_mem_measurableCylinders _ _ (Kc n).isClosed.measurableSet)
  have hD n : content (D n) ≤ e n := by
    unfold D
    rw [hA,sdiff_cylinder_same,projectiveFamilyContent_cylinder _ ((Sm n).diff (Kc n).isClosed.measurableSet)]
    exact (Ke n).le
  have ex (n : ℕ) : ∃ x : Stream, ∀ j ≤ n, (J j).restrict x ∈ K j := by
    by_contra! h
    have hsub : A n ⊆ ⋃ j ≤ n, D j := by
      intro x hx
      obtain ⟨j,hj,hbad⟩ := h x
      exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hanti hj hx,hbad⟩⟩
    have hu : (⋃ j ≤ n, D j) ∈ measurableCylinders (fun _ : T => ℝ) := by
      simpa using isSetRing_measurableCylinders.biUnion_mem (Finset.range (n+1)) (fun j _ => Dm j)
    have hh := (iInf_le (fun n => content (A n)) n).trans
      ((projectiveFamilyContent_mono _ (ha n) hu hsub).trans (projectiveFamilyContent_iUnion_le _ Dm n))
    exact es.not_ge (hh.trans ((Finset.sum_le_sum fun j _ => hD j).trans (ENNReal.sum_le_tsum _)))
  choose x hx using ex
  obtain ⟨z,hm⟩ := cluster J K Kc x hx
  have hmem : z ∈ ⋂ n, A n := mem_iInter.mpr fun n => hA n ▸ Ks n (hm n)
  simpa [hz] using hmem

theorem countAdd : content.IsSigmaSubadditive := by
  refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRing_measurableCylinders (fun f hf hU hd => ?_)
  exact addContent_iUnion_eq_sum_of_tendsto_zero isSetRing_measurableCylinders content
    (fun _ _ => projectiveFamilyContent_ne_top _) (fun _ => contEmpty) hf hU hd

noncomputable def raw : Measure Stream := content.measure isSetSemiring_measurableCylinders
  generateFrom_measurableCylinders.ge countAdd

theorem finiteLaw (J : Finset T) : raw.map J.restrict = projectiveFamily J := by
  ext s hs
  rw [Measure.map_apply (Finset.measurable_restrict _) hs]
  change raw (cylinder J s) = _
  rw [raw,AddContent.measure_eq _ _ generateFrom_measurableCylinders.symm _ (cylinder_mem_measurableCylinders _ _ hs),
    projectiveFamilyContent_cylinder _ hs]

theorem pre : IsPreBrownianReal (fun t (x : Stream) => x t) raw :=
  ⟨fun J => ⟨(Finset.measurable_restrict J).aemeasurable,finiteLaw J⟩⟩

noncomputable instance rawProb : IsProbabilityMeasure raw := pre.isGaussianProcess.isProbabilityMeasure


noncomputable def moment := ∫ z : ℝ, z^4 ∂gaussianReal 0 1

theorem moment_nn : 0 ≤ moment := integral_nonneg fun _ => by positivity

theorem tail (s t : T) {a : ℝ} (ha : 0 < a) :
    raw.real {x | a < dist (x s) (x t)} ≤ moment * (dist s t)^2 / a^4 := by
  let v := nndist s.1 t.1
  let c := Real.sqrt v
  have hc : c^2 = v := Real.sq_sqrt v.2
  have hl : HasLaw (fun z : ℝ => c*z) (gaussianReal 0 v) (gaussianReal 0 1) := by
    refine ⟨by fun_prop,?_⟩
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact NNReal.eq hc
  let G := fun x : Stream => x s - x t
  have hg : HasLaw G (gaussianReal 0 v) raw := pre.hasLaw_sub s t
  have hi : Integrable (fun z : ℝ => z^4) (gaussianReal 0 v) := by
    have h := (memLp_id_gaussianReal' (μ := 0) (v := v) 4 (by norm_num)).integrable_norm_pow' (p := 4)
    simpa [Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using h
  have hi' : Integrable (fun x => (G x)^4) raw := by
    rw [← hg.map_eq] at hi
    exact (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun z : ℝ => z^4) (raw.map G)) hg.aemeasurable).mp hi
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := raw) (f := fun x => (G x)^4)
    (ae_of_all _ fun _ => by positivity) hi' (a^4)
  have he : (∫ x, (G x)^4 ∂raw) = moment * (dist s t)^2 := by
    rw [show (∫ x, (G x)^4 ∂raw) = ∫ z : ℝ, z^4 ∂gaussianReal 0 v from
      hg.integral_comp (f := fun z : ℝ => z^4) (by fun_prop)]
    rw [← hl.integral_comp (f := fun z : ℝ => z^4) (by fun_prop)]
    simp only [Function.comp_apply,mul_pow,integral_const_mul]
    change c^4 * moment = moment * (v:ℝ)^2
    rw [← hc]
    ring
  have hs : {x : Stream | a < dist (x s) (x t)} ⊆ {x | a^4 ≤ (G x)^4} := by
    intro x hx
    change a^4 ≤ (x s-x t)^4
    rw [← Even.pow_abs (by decide : Even 4) (x s - x t)]
    exact pow_le_pow_left₀ ha.le (le_of_lt hx) 4
  exact (le_div_iff₀ (pow_pos ha 4)).mpr (by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hs) (by positivity)).trans (hm.trans_eq he))


noncomputable def grid (n j : ℕ) : T := j / (64:T)^n
noncomputable def ix (n : ℕ) (t : T) := ⌊(t:ℝ)*64^n⌋₊
noncomputable def snap (n : ℕ) (t : T) := grid n (ix n t)
noncomputable def small (n : ℕ) : ℝ := (1/2:ℝ)^n
noncomputable def mesh (n : ℕ) : ℝ := (1/64:ℝ)^n

theorem atMesh (n : ℕ) (s t : T) (h : dist s t ≤ mesh n) :
    raw.real {x | small n < dist (x s) (x t)} ≤ moment * (1/256:ℝ)^n := by
  have ht := tail s t (a := small n) (by unfold small; positivity)
  apply ht.trans
  calc
    _ ≤ moment * (mesh n)^2 / (small n)^4 := by gcongr; exact moment_nn
    _ = _ := by
      unfold small mesh
      rw [mul_div_assoc,show ((1/64:ℝ)^n)^2 = ((1/64:ℝ)^2)^n by rw [← pow_mul,← pow_mul,Nat.mul_comm n 2], show ((1/2:ℝ)^n)^4 = ((1/2:ℝ)^4)^n by rw [← pow_mul,← pow_mul,Nat.mul_comm n 4],← div_pow]
      norm_num

theorem grid_mesh (n j : ℕ) : dist (grid n j) (grid n (j+1)) ≤ mesh n := by
  change |(j:ℝ)/64^n - (j+1:ℕ)/64^n| ≤ _
  rw [← sub_div, Nat.cast_add_one]
  simp [mesh,one_div,inv_pow,abs_div]

theorem snap_mesh (n : ℕ) (t : T) : dist (snap n t) t ≤ mesh n := by
  change |(ix n t:ℝ)/64^n - (t:ℝ)| ≤ _
  have hp : 0 < (64:ℝ)^n := by positivity
  have hi : (ix n t : ℝ) ≤ (t:ℝ)*64^n := Nat.floor_le (by positivity)
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hp).mpr hi))]
  have h := Nat.lt_floor_add_one ((t:ℝ)*64^n)
  change _ ≤ (1/64:ℝ)^n
  rw [div_pow,one_pow]
  apply (le_div_iff₀ hp).mpr
  rw [neg_mul,sub_mul,div_mul_cancel₀ _ hp.ne']
  change _ < (ix n t:ℝ)+1 at h
  linarith

def bad (K n : ℕ) : Set Stream := ⋃ j ∈ Finset.range (K*64^n),
  {x | small n < dist (x (grid n j)) (x (grid n (j+1)))}

theorem bad_bound (K n : ℕ) : raw.real (bad K n) ≤ ((K:ℝ)*moment)*(1/4:ℝ)^n := by
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ Finset.range (K*64^n), moment*(1/256:ℝ)^n :=
      Finset.sum_le_sum fun j _ => atMesh n _ _ (grid_mesh n j)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      rw [show (K:ℝ)*64^n*(moment*(1/256)^n) = (K*moment)*(64^n*(1/256)^n) by ring,← mul_pow]
      norm_num

theorem summableBad {E : ℕ → Set Stream} {C r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ n, raw.real (E n) ≤ C*r^n) : ∀ᵐ x ∂raw, ∀ᶠ n in atTop, x ∉ E n := by
  apply ae_eventually_notMem
  apply ne_top_of_le_ne_top (((summable_geometric_of_lt_one hr hr').mul_left C).tsum_ofReal_ne_top)
  apply ENNReal.tsum_le_tsum
  intro n
  rw [← ENNReal.ofReal_toReal (measure_ne_top raw (E n))]
  exact ENNReal.ofReal_le_ofReal (h n)

def Good (x : Stream) : Prop := x 0 = 0 ∧ ∀ K : ℕ, ∀ᶠ n in atTop, x ∉ bad K n

theorem goodAE : ∀ᵐ x ∂raw, Good x := pre.eval_zero_ae_eq_zero.and
  (ae_all_iff.mpr fun K => summableBad (r := 1/4) (by norm_num) (by norm_num) (bad_bound K))

theorem goodMeas : MeasurableSet {x | Good x} := by
  change MeasurableSet ({x : Stream | x 0 = 0} ∩ {x | ∀ K : ℕ, ∀ᶠ n in atTop, x ∉ bad K n})
  apply MeasurableSet.inter (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
  simp only [eventually_atTop,ofPred_forall,ofPred_exists]
  apply MeasurableSet.iInter
  intro K
  apply MeasurableSet.iUnion
  intro N
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro hn
  apply MeasurableSet.compl
  apply MeasurableSet.iUnion
  intro j
  apply MeasurableSet.iUnion
  intro _
  exact measurableSet_lt measurable_const ((measurable_pi_apply _).dist (measurable_pi_apply _))


theorem ixle (n : ℕ) {t : T} {K : ℕ} (h : (t:ℝ) ≤ K) : ix n t ≤ K*64^n := by
  have hi : (ix n t : ℝ) ≤ t.val*64^n := Nat.floor_le (by positivity)
  exact_mod_cast hi.trans (mul_le_mul_of_nonneg_right h (by positivity))

theorem nest (n : ℕ) (t : T) : 64*ix n t ≤ ix (n+1) t ∧ ix (n+1) t < 64*(ix n t+1) := by
  have h : (ix n t:ℝ) ≤ t.val*64^n := Nat.floor_le (by positivity)
  have h' : t.val*64^n < (ix n t:ℝ)+1 := Nat.lt_floor_add_one _
  constructor
  · apply Nat.le_floor
    push_cast
    rw [pow_succ]
    convert mul_le_mul_of_nonneg_left h (show 0 ≤ (64:ℝ) by norm_num) using 1 <;> ring <;> rfl
  · change ⌊t.val*(64:ℝ)^(n+1)⌋₊ < _
    apply (Nat.floor_lt (mul_nonneg t.2 (pow_nonneg (by norm_num) _))).mpr
    push_cast
    rw [pow_succ]
    nlinarith only [h']

theorem parent (n j : ℕ) : grid (n+1) (64*j) = grid n j := by
  apply NNReal.eq
  change ((64*j:ℕ):ℝ)/64^(n+1) = (j:ℝ)/64^n
  push_cast
  rw [pow_succ]
  field_simp

theorem span {x : Stream} {K n i j : ℕ} (h : x ∉ bad K n) (hij : i ≤ j) (hj : j ≤ K*64^n) :
    dist (x (grid n i)) (x (grid n j)) ≤ (j-i:ℕ)*small n := by
  suffices hs : ∀ k < K*64^n, dist (x (grid n k)) (x (grid n (k+1))) ≤ small n by
    simpa using (dist_le_Ico_sum_of_dist_le (f := fun k => x (grid n k)) (d := fun _ => small n)
      hij fun _ hk => hs _ (lt_of_lt_of_le hk hj))
  intro k hk
  by_contra! hn
  exact h (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨Finset.mem_range.mpr hk,hn⟩⟩)

theorem step {x : Stream} {K n : ℕ} {t : T} (h : x ∉ bad K (n+1)) (ht : t.val ≤ K) :
    dist (x (snap n t)) (x (snap (n+1) t)) ≤ 64*small n := by
  have ⟨L,U⟩ := nest n t
  have hlen : ix (n+1) t - 64*ix n t ≤ 64 := by omega
  have hd := span h L (ixle (n+1) ht)
  rw [parent] at hd
  apply hd.trans
  apply mul_le_mul
  · exact_mod_cast hlen
  · unfold small
    rw [pow_succ]
    linarith [show 0 ≤ (1/2:ℝ)^n by positivity]
  · unfold small; positivity
  · norm_num

noncomputable def path (x : Stream) (t : T) := limUnder atTop (fun n => x (snap n t))

theorem closeness {x : Stream} {K N : ℕ} (h : ∀ n ≥ N, x ∉ bad K n) {t : T} (ht : t.val ≤ K)
    (k : ℕ) : dist (x (snap (k+N) t)) (path x t) ≤ 128*small k := by
  let f := fun i => x (snap (i+N) t)
  have hs (i : ℕ) : dist (f i) (f (i+1)) ≤ 64*(1/2:ℝ)^i := by
    have v := step (h (i+N+1) (by omega)) ht
    have he : i+1+N = i+N+1 := by omega
    change dist (x (snap (i+N) t)) (x (snap (i+1+N) t)) ≤ _
    rw [he]
    apply v.trans
    unfold small
    rw [pow_add]
    have hN : (1/2:ℝ)^N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    gcongr
    exact mul_le_of_le_one_right (by positivity) hN
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2:ℝ) 64 (by norm_num) hs)
  have hu' : Tendsto (fun i => x (snap i t)) atTop (𝓝 u) := (tendsto_add_atTop_iff_nat N).mp hu
  rw [path,hu'.limUnder_eq]
  have bd := dist_le_of_le_geometric_of_tendsto (1/2:ℝ) 64 (by norm_num) hs hu k
  change dist (f k) u ≤ 128*(1/2:ℝ)^k
  convert bd using 1 <;> ring

theorem nearIx (n : ℕ) {s t : T} (hst : dist s t < mesh n) : ix n s ≤ ix n t + 1 := by
  have hp : 0 < (64:ℝ)^n := by positivity
  have ha : (ix n s:ℝ) ≤ s.val*64^n := Nat.floor_le (by positivity)
  have hb : t.val*64^n < (ix n t:ℝ)+1 := Nat.lt_floor_add_one _
  change |s.val-t.val| < (1/64:ℝ)^n at hst
  rw [div_pow,one_pow] at hst
  have hst' := (lt_div_iff₀ hp).mp (lt_of_le_of_lt (le_abs_self _) hst)
  have hh : (ix n s:ℝ) < ((ix n t+2:ℕ):ℝ) := by push_cast; linarith [sub_mul s.val t.val ((64:ℝ)^n)]
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem neighboring {x : Stream} {K n : ℕ} (h : x ∉ bad K n) {s t : T} (hs : s.val ≤ K)
    (ht : t.val ≤ K) (hst : dist s t < mesh n) : dist (x (snap n s)) (x (snap n t)) ≤ small n := by
  have core (u v : T) (hv : v.val ≤ K) (huv : ix n u ≤ ix n v) (hd : dist v u < mesh n) :
      dist (x (snap n u)) (x (snap n v)) ≤ small n := by
    have hx := nearIx n hd
    have hlen : ix n v - ix n u ≤ 1 := by omega
    apply (span h huv (ixle n hv)).trans
    exact mul_le_of_le_one_left (by unfold small; positivity) (by exact_mod_cast hlen)
  rcases le_total (ix n s) (ix n t) with hh | hh
  · exact core _ _ ht hh (dist_comm t s ▸ hst)
  · rw [dist_comm]
    exact core _ _ hs hh hst


theorem pathCont {x : Stream} (hx : Good x) : Continuous (path x) := by
  apply Metric.continuous_iff.mpr
  intro t e he
  obtain ⟨K,hK⟩ := exists_nat_gt (t.val+1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx.2 K)
  have hsmall : Tendsto small atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hdec : Tendsto (fun k => 257*small k) atTop (𝓝 (257*0:ℝ)) := hsmall.const_mul 257
  rw [mul_zero] at hdec
  obtain ⟨k,hk⟩ := (hdec.eventually_lt_const he).exists
  refine ⟨min 1 (mesh (k+N)),lt_min (by norm_num) (by unfold mesh; positivity),?_⟩
  intro s hs
  have hst : |s.val-t.val| < 1 := lt_of_lt_of_le hs (min_le_left _ _)
  have hsK : s.val ≤ K := by linarith [(abs_lt.mp hst).2]
  have htK : t.val ≤ K := by linarith
  have d1 := closeness hN hsK k
  have d2 := closeness hN htK k
  have d3 := neighboring (hN (k+N) (by omega)) hsK htK (lt_of_lt_of_le hs (min_le_right ..))
  have ds : small (k+N) ≤ small k := by
    unfold small
    rw [pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have d := dist_triangle4 (path x s) (x (snap (k+N) s)) (x (snap (k+N) t)) (path x t)
  rw [dist_comm (x (snap (k+N) s)) (path x s)] at d1
  linarith

noncomputable def W (t : T) : Stream → ℝ := {x | Good x}.indicator (fun x => path x t)

theorem Wmeas (t : T) : Measurable (W t) :=
  (StronglyMeasurable.limUnder (l := atTop) (f := fun n (x : Stream) => x (snap n t))
    (fun n => (measurable_pi_apply _).stronglyMeasurable)).measurable.indicator goodMeas

theorem Wcont (x : Stream) : Continuous (fun t => W t x) := by
  by_cases h : Good x
  · simpa [W,Set.indicator_of_mem,h] using pathCont h
  · simpa [W,h] using (continuous_const : Continuous (fun _ : T => (0:ℝ)))

theorem Wzero (x : Stream) : W 0 x = 0 := by
  by_cases h : Good x
  · simp [W,h,path,snap,grid,ix,h.1]
    exact tendsto_const_nhds.limUnder_eq
  · simp [W,h]

theorem Wpre : IsPreBrownianReal W raw := by
  apply pre.congr
  intro t
  have hn := summableBad (r := 1/256) (by norm_num) (by norm_num) (fun n => atMesh n _ _ (snap_mesh n t))
  filter_upwards [goodAE,hn] with x hx he
  have hh : Tendsto (fun n => x (snap n t)) atTop (𝓝 (x t)) := by
    apply Metric.tendsto_nhds.mpr
    intro e ep
    have hsmall : Tendsto small atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    filter_upwards [he,hsmall.eventually_lt_const ep] with n h₁ h₂
    exact lt_of_le_of_lt (le_of_not_gt h₁) h₂
  simpa [W,hx,path] using hh.limUnder_eq.symm

noncomputable abbrev startLaw : Measure ℝ := volume.restrict (Icc 2 3)
noncomputable instance startProb : IsProbabilityMeasure startLaw := ⟨by norm_num [startLaw,Real.volume_Icc]⟩
abbrev Space := ℝ × Stream
noncomputable abbrev P := startLaw.prod raw
noncomputable def B (t : T) (x : Space) := W t x.2

theorem Bpre : IsPreBrownianReal B P := ⟨fun I => (Wpre.hasLaw I).comp measurePreserving_snd.hasLaw⟩

theorem piSpace {A I : Type*} (f : I → A → ℝ) :
    MeasurableSpace.comap (fun a i => f i a) inferInstance = ⨆ i, MeasurableSpace.comap (f i) inferInstance := by
  simp [MeasurableSpace.pi,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp,Function.comp_def]

theorem incIndep {s t : T} (h : s ≤ t) :
    Indep (MeasurableSpace.comap (fun w => B t w - B s w) inferInstance)
      (⨆ u ≤ s, MeasurableSpace.comap (B u) inferInstance) P := by
  have hi := (Bpre.indepFun_shift s).comp (measurable_pi_apply (t-s)) measurable_id
  have he : s + (t-s) = t := add_tsub_cancel_of_le h
  change IndepFun (fun w => B (s+(t-s)) w-B s w) (fun w (u : Iic s) => B u w) P at hi
  rw [he] at hi
  change Indep _ (MeasurableSpace.comap (fun w (u : Iic s) => B u w) _) P at hi
  rw [piSpace,iSup_subtype] at hi
  exact hi

theorem startIndep : Indep (MeasurableSpace.comap (Prod.fst : Space → ℝ) inferInstance)
    (⨆ u, MeasurableSpace.comap (B u) inferInstance) P := by
  have hi := indepFun_prod (μ := startLaw) (ν := raw) (measurable_id (α := ℝ))
    (measurable_pi_lambda _ Wmeas)
  change Indep _ (MeasurableSpace.comap (fun w u => B u w) _) P at hi
  rw [piSpace] at hi
  exact hi


noncomputable def m0 : ℝ → ℝ := (Icc 2 3).indicator (fun _ => 1)

theorem law_x : P.map (Prod.fst : Space → ℝ) = volume.withDensity (fun y => ENNReal.ofReal (m0 y)) := by
  rw [measurePreserving_fst.map_eq]
  unfold startLaw
  rw [← withDensity_indicator_one (μ := (volume : Measure ℝ)) (s := Icc 2 3) measurableSet_Icc]
  congr 1
  funext y
  by_cases h : y ∈ Icc (2:ℝ) 3 <;> simp [m0,h]

theorem absTime {w : Space} (hw : 2 ≤ w.1) : exitTime 0 1 B Prod.fst w = 0 := by
  have hb : Tendsto (fun t => B t w) (𝓝[>] (0:T)) (𝓝 0) := by
    rw [← Wzero w.2]
    exact (Wcont w.2).continuousAt.continuousWithinAt (x := (0:T))
  have hc : Tendsto (fun t : T => (t:ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) :=
    ENNReal.continuous_coe.continuousAt.continuousWithinAt
  apply le_antisymm _ bot_le
  apply ge_of_tendsto hc
  filter_upwards [self_mem_nhdsWithin,hb.eventually_const_lt (by norm_num : (-1:ℝ) < 0)] with s hs hs'
  have hX : X 0 1 B Prod.fst s w ∉ Ioo (0:ℝ) 1 := by
    simp only [X,zero_mul,add_zero,one_mul,mem_Ioo,not_and]
    intro _
    linarith
  exact iInf_le _ (⟨s,hs,hX⟩ : {s : T // 0 < s ∧ X 0 1 B Prod.fst s w ∉ Ioo (0:ℝ) 1})

theorem interiorMass (t : ℝ) (A : Set ℝ) (hA : A ⊆ Ioo 0 1) :
    P ((Y 0 1 B Prod.fst t) ⁻¹' A) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  have hf : MeasurePreserving (Prod.fst : Space → ℝ) P startLaw := measurePreserving_fst
  filter_upwards [hf.quasiMeasurePreserving.ae (ae_restrict_mem (μ := volume) (s := Icc 2 3) measurableSet_Icc)] with w hw
  have hy : Y 0 1 B Prod.fst t w = w.1 := by simp [Y,absTime hw.1,X,B,Wzero]
  intro hm
  have hh : w.1 ∈ Ioo (0:ℝ) 1 := hA (hy ▸ hm)
  linarith [hh.2,hw.1]

end OMA.Aux285378

open OMA.Aux285378

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_285378.main) := by
  intro H
  have hc : ContinuousOn m0 (Ioo (0:ℝ) 1) := by
    apply (continuousOn_const (c := (0:ℝ))).congr
    intro y hy
    have h : y ∉ Icc (2:ℝ) 3 := fun h' => by linarith [hy.2,h'.1]
    simp [m0,h]
  have hi (s t : T) (h : s ≤ t) : P.map (fun w => B t w-B s w) = gaussianReal 0 (t-s) := by
    have he : nndist t.val s.val = t-s := by
      apply NNReal.eq
      change |t.val-s.val| = ((t-s:T):ℝ)
      rw [NNReal.coe_sub h,abs_of_nonneg (sub_nonneg.mpr (show s.val ≤ t.val from h))]
      rfl
    rw [← he]
    exact (Bpre.hasLaw_sub t s).map_eq
  have hz := H 0 1 (by norm_num) Space P inferInstance B Prod.fst m0 (fun _ _ => -1)
    (fun t => (Wmeas t).comp measurable_snd) measurable_fst (fun w => Wcont w.2) (fun w => Wzero w.2)
    hi (fun _ _ h => incIndep h) startIndep (measurable_const.indicator measurableSet_Icc) hc law_x
    contDiffOn_const (fun t _ A _ hA => by simp [interiorMass t A hA])
  have h := hz.2.1 (1/2) (by norm_num) (by norm_num)
  norm_num [m0,Set.indicator,Set.mem_Icc] at h

