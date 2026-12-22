import OMAStatements.S_mo_298505

/-! Independent regenerative cycles with arbitrarily long sojourns. -/
noncomputable section
namespace RegenCycles
open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_298505
open scoped Topology ENNReal BoundedContinuousFunction
theorem windows : ∃ N : ℕ → ℕ, ∀ᵐ u ∂levels, ∀ᶠ k in atTop, ∃ i < N k, k ≤ u i := by
  classical
  have pm (k : ℕ) : 0 < lawLevel {k} := by
    change 0<geometricMeasure half {k}
    rw [geometricMeasure_singleton (p:=half) (by intro h; have := congrArg Subtype.val h; norm_num [half] at this)]
    apply ENNReal.ofReal_pos.mpr
    dsimp [half]
    positivity
  have ltone (k : ℕ) : lawLevel (Iio k)<1 := by
    have sub : Iio k ⊆ ({k} : Set ℕ)ᶜ := fun a h => ne_of_lt h
    apply (measure_mono sub).trans_lt
    rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _),measure_univ]
    exact ENNReal.sub_lt_self (by norm_num) (by norm_num) (pm _).ne'
  have existsN (k : ℕ) : ∃ n : ℕ, (lawLevel (Iio k))^n ≤ (2:ℝ≥0∞)⁻¹^k := by
    have lim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ltone k)
    obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds (show (0:ℝ≥0∞)<2⁻¹^k by exact pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))))).exists
    exact ⟨n,hn.le⟩
  choose N hN using existsN
  let E (k : ℕ) : Set Levels := Set.pi (Finset.range (N k) : Set ℕ) (fun _ => Iio k)
  have prob (k : ℕ) : levels (E k) ≤ (2:ℝ≥0∞)⁻¹^k := by
    change Measure.infinitePi _ (Set.pi (Finset.range (N k) : Set ℕ) (fun _ => Iio k)) ≤ _
    rw [Measure.infinitePi_pi (fun _ : ℕ => lawLevel) (fun _ _ => MeasurableSet.of_discrete)]
    simpa using hN k
  have fin : (∑' k, levels (E k)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum prob)
    simp [ENNReal.tsum_geometric,ENNReal.one_sub_inv_two]
  refine ⟨N,?_⟩
  filter_upwards [ae_eventually_notMem fin] with u hu
  filter_upwards [hu] with k hk
  by_contra! h
  exact hk (fun i hi => h i (by simpa using hi))

def scale (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => 8*(N (k+1)+1)*scale N k

def horizon (N : ℕ → ℕ) (k : ℕ) : ℕ := 4*(N (k+1)+1)*scale N k

theorem positive (N : ℕ → ℕ) (k : ℕ) : 0<scale N k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => simp only [scale]; positivity

theorem scaleMono (N : ℕ → ℕ) : StrictMono (scale N) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have hp := positive N k
  simp only [scale]
  nlinarith [Nat.zero_le (N (k+1)*scale N k)]

theorem horizonLimit (N : ℕ → ℕ) : Tendsto (fun k => (horizon N k : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  apply tendsto_atTop_mono' atTop (f₁:=scale N) _ (scaleMono N).tendsto_atTop
  exact Eventually.of_forall (fun k => by dsimp [horizon]; exact Nat.le_mul_of_pos_left _ (by positivity))

theorem startMono {L : ℕ → ℕ} (hL : ∀ i, 0<L i) (u : Levels) : StrictMono (start L u) := by
  apply strictMono_nat_of_lt_succ
  intro j
  simp [start,Finset.sum_range_succ,hL]

theorem slot_eq {L : ℕ → ℕ} (hL : ∀ i, 0<L i) (u : Levels) {j n : ℕ}
    (lo : start L u j ≤ n) (hi : n<start L u (j+1)) : slot L u n=j := by
  rw [slot,Nat.findGreatest_eq_iff]
  have hm := startMono hL u
  exact ⟨(hm.id_le _).trans lo,fun _ => lo,fun b hb _ h => hi.not_ge ((hm.monotone hb).trans h)⟩
end RegenCycles
end

noncomputable section
namespace RegenCycles
open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_298505
open scoped Topology BoundedContinuousFunction
theorem measurableSlot (L : ℕ → ℕ) (n : ℕ) : Measurable (fun u => slot L u n) := by
  apply measurable_findGreatest
  intro j _
  apply measurableSet_le _ measurable_const
  exact Finset.measurable_fun_sum _ (fun i _ => (measurable_of_countable L).comp (measurable_pi_apply i))

theorem measurableSample (L : ℕ → ℕ) (t : ℝ) : Measurable (fun ω => path L ω t) := by
  have eval : Measurable (fun p : Labels × ℕ => p.1 p.2) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply k
  have event := eval.comp (measurable_snd.prodMk ((measurableSlot L ⌊t⌋₊).comp measurable_fst))
  exact (measurable_of_countable (fun b : Bool => if b then (1:ℝ) else 0)).comp event

theorem meanLaw (L : ℕ → ℕ) (f : ℝ →ᵇ ℝ) (t : ℝ) :
    (∫ ω, f (path L ω t) ∂samples)=(f 0+f 1)/2 := by
  have hi : Integrable (fun ω => f (path L ω t)) (levels.prod labels) := by
    apply Integrable.of_bound ((map_continuous f).measurable.comp (measurableSample L t)).aestronglyMeasurable ‖f‖
    exact Eventually.of_forall fun _ => f.norm_coe_le_norm _
  rw [samples,integral_prod _ hi]
  have inner (u : Levels) : (∫ v : Labels, f (path L (u,v) t) ∂labels)=(f 0+f 1)/2 := by
    let eval := Function.eval (slot L u ⌊t⌋₊) (β:=fun _ : ℕ => Bool)
    let obs (b : Bool) := f (if b then 1 else 0)
    have mp : MeasurePreserving eval labels lawLabel := measurePreserving_eval_infinitePi _ _
    change (∫ v, obs (eval v) ∂labels)=_
    have tr : (∫ v, obs (eval v) ∂labels) = ∫ y, obs y ∂lawLabel := by
      conv_rhs => rw [←mp.map_eq]
      exact (integral_map mp.measurable.aemeasurable (measurable_of_countable obs).aestronglyMeasurable).symm
    rw [tr]
    rw [lawLabel,integral_bernoulliMeasure]
    simp [obs,half]
    <;> ring
  simpa only [inner,integral_const,probReal_univ,one_smul]

theorem avgConstant (a : ℝ) : Tendsto (avg (fun _ => a)) atTop (𝓝 a) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp [avg]
  field_simp
end RegenCycles
end

noncomputable section
namespace RegenCycles
open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_298505
open scoped Topology BoundedContinuousFunction
theorem timeMeas (L : ℕ → ℕ) (ω : Sample) : Measurable (path L ω) :=
  (measurable_of_countable (fun n : ℕ => if ω.2 (slot L ω.1 n) then (1:ℝ) else 0)).comp
    Nat.measurable_floor

theorem pathBound (L : ℕ → ℕ) (ω : Sample) (t : ℝ) : 0 ≤ path L ω t ∧ path L ω t ≤ 1 := by
  unfold path
  split <;> norm_num

theorem integ (L : ℕ → ℕ) (ω : Sample) (a b : ℝ) : IntervalIntegrable (path L ω) volume a b := by
  rw [intervalIntegrable_iff]
  apply Integrable.mono' (g:=fun _ => (1:ℝ)) (intervalIntegrable_iff.mp
    (intervalIntegrable_const : IntervalIntegrable (fun _ => (1:ℝ)) volume a b)) (timeMeas L ω).aestronglyMeasurable
  exact Eventually.of_forall fun x => by simpa [abs_of_nonneg (pathBound L ω x).1] using (pathBound L ω x).2

theorem farMean (N : ℕ → ℕ) (u : Levels) (v : Labels) (k : ℕ)
    (event : ∃ i < N (k+1), k+1 ≤ u i) :
    1/4 ≤ |avg (path (scale N) (u,v)) (horizon N k) - 1/2| := by
  obtain ⟨i,hi,hui⟩ := event
  have ex : ∃ j, k+1 ≤ u j := ⟨i,hui⟩
  let j := Nat.find ex
  have hj : k+1 ≤ u j := Nat.find_spec ex
  have hjle : j ≤ i := Nat.find_min' ex hui
  let a := start (scale N) u j
  let t := horizon N k
  let X := path (scale N) (u,v)
  have short : a ≤ j*scale N k := by
    change (∑ l ∈ Finset.range j, scale N (u l)) ≤ _
    calc
      _ ≤ ∑ _l ∈ Finset.range j, scale N k := by
        apply Finset.sum_le_sum
        intro l hl
        have h := Nat.find_min ex (Finset.mem_range.mp hl)
        exact (scaleMono N).monotone (by omega)
      _ = _ := by simp
  have small : 4*a ≤ t := by
    have cap : j ≤ N (k+1) := by omega
    have bound := Nat.mul_le_mul_right (scale N k) cap
    dsimp [t,horizon]
    nlinarith
  have positiveT : 0<t := by dsimp [t,horizon]; have := positive N k; positivity
  have positiveT' : (0:ℝ)<t := by exact_mod_cast positiveT
  have small' : 4*(a:ℝ) ≤ t := by exact_mod_cast small
  have atle : (a:ℝ) ≤ t := by linarith [Nat.cast_nonneg (α:=ℝ) a]
  have long : t < start (scale N) u (j+1) := by
    have grow := (scaleMono N).monotone hj
    have hp := positive N k
    simp only [scale] at grow
    simp only [start,Finset.sum_range_succ]
    dsimp [t,horizon]
    have strict : 4*(N (k+1)+1)*scale N k < 8*(N (k+1)+1)*scale N k := by
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by decide) (Nat.succ_pos _)) hp
    omega
  let b : ℝ := if v j then 1 else 0
  have flat : EqOn X (fun _ => b) (uIcc (a:ℝ) (t:ℝ)) := by
    rw [uIcc_of_le atle]
    intro s hs
    have nonneg : 0 ≤ s := (Nat.cast_nonneg _).trans hs.1
    have lo : a ≤ ⌊s⌋₊ := (Nat.le_floor_iff nonneg).mpr hs.1
    have up : ⌊s⌋₊ < start (scale N) u (j+1) := (Nat.floor_lt nonneg).mpr
      (hs.2.trans_lt (by exact_mod_cast long))
    change (if v (slot (scale N) u ⌊s⌋₊) then 1 else 0) = b
    rw [slot_eq (positive N) u lo up]
  let J := ∫ s in (0:ℝ)..a, X s
  have jBound : 0 ≤ J ∧ J ≤ a := by
    have le0 : (0:ℝ) ≤ a := Nat.cast_nonneg _
    constructor
    · exact intervalIntegral.integral_nonneg_of_forall le0 (fun s => (pathBound _ _ _).1)
    · have e := intervalIntegral.integral_mono_on le0 (integ _ _ _ _) intervalIntegrable_const
          (g:=fun _ => (1:ℝ)) (fun s _ => (pathBound (scale N) (u,v) s).2)
      simpa [J,X] using e
  have split : (∫ s in (0:ℝ)..t, X s)=J+((t:ℝ)-a)*b := by
    rw [←intervalIntegral.integral_add_adjacent_intervals (integ _ _ 0 a) (integ _ _ a t),
      intervalIntegral.integral_congr flat,intervalIntegral.integral_const]
    rfl
  change 1/4 ≤ |(∫ s in (0:ℝ)..t, X s)/(t:ℝ)-1/2|
  rw [split]
  by_cases hb : v j
  · simp [b,hb]
    apply le_trans _ (le_abs_self _)
    have hdiv : (3/4:ℝ) ≤ (J+((t:ℝ)-a))/t := (le_div_iff₀ positiveT').mpr (by linarith [jBound.1])
    linarith
  · simp [b,hb]
    apply le_trans _ (neg_le_abs _)
    have hdiv : J/(t:ℝ) ≤ 1/4 := (div_le_iff₀ positiveT').mpr (by linarith [jBound.2])
    linarith
end RegenCycles
end

noncomputable section
namespace RegenCycles
open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_298505
open scoped Topology BoundedContinuousFunction
def test : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
  ⟨fun x => min 1 (max 0 x), continuous_const.min (continuous_const.max continuous_id)⟩ 1 <| by
    intro x y
    change dist (min 1 (max 0 x)) (min 1 (max 0 y)) ≤ 1
    rw [Real.dist_eq]
    have h (z : ℝ) : 0 ≤ min 1 (max 0 z) ∧ min 1 (max 0 z) ≤ 1 :=
      ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
    exact abs_le.mpr ⟨by linarith [(h x).1,(h y).2],by linarith [(h x).2,(h y).1]⟩

theorem done : type_of% @OMA.S_mo_298505.main := by
  obtain ⟨N,hn⟩ := windows
  refine ⟨scale N,scaleMono N,positive N,fun f => ⟨meanLaw _ f,?_⟩,test,?_,?_,?_⟩
  · simpa only [meanLaw] using avgConstant ((f 0+f 1)/2)
  · change min 1 (max 0 (0:ℝ))=0; norm_num
  · change min 1 (max 0 (1:ℝ))=1; norm_num
  · have a : ∀ᵐ ω ∂samples, ∀ᶠ k in atTop, ∃ i < N k, k ≤ ω.1 i :=
      (measurePreserving_fst (μ:=levels) (ν:=labels)).quasiMeasurePreserving.ae hn
    filter_upwards [a] with ω hw
    have same (t : ℝ) : test (path (scale N) ω t) = path (scale N) ω t := by
      change min 1 (max 0 (path (scale N) ω t))=_
      rw [max_eq_right (pathBound _ _ _).1,min_eq_right (pathBound _ _ _).2]
    have eq : (test 0+test 1)/2=(1/2:ℝ) := by change (min 1 (max 0 (0:ℝ))+min 1 (max 0 (1:ℝ)))/2=_; norm_num
    intro converge
    simp only [same,eq] at converge
    have close := Metric.tendsto_nhds.mp (converge.comp (horizonLimit N)) (1/4) (by norm_num)
    have ev := (tendsto_add_atTop_nat 1).eventually hw
    obtain ⟨k,hk,hb⟩ := (ev.and close).exists
    exact (farMean N ω.1 ω.2 k hk).not_gt (by simpa [Real.dist_eq] using hb)
end RegenCycles
end

theorem OMA.solution : type_of% @OMA.S_mo_298505.main := RegenCycles.done
