import OMAStatements.S_mo_127916
import Mathlib

-- Credit: @seionwon
open MeasureTheory ProbabilityTheory Set Filter Metric OMA.S_mo_127916
open scoped ENNReal Topology
noncomputable section
namespace OMA.P_mo_127916
open BoxIntegral.unitPartition

private def tile {N : ℕ} (K : ℕ) (w : Fin N → ℝ) (s b : Bool) (e : ℝ) (m : ℕ)
    (z : Fin N → ℤ) : Set (Fin N → ℝ) := by
  classical exact if passes K w s b e m z then (box (m+1) z : Set _) else ∅

private theorem approx {N m : ℕ} {z : Fin N → ℤ} {x : Fin N → ℝ}
    (h : x ∈ box (m+1) z) (i : Fin N) : |corner m z i-x i| ≤ mesh m := by
  have ht := mem_box_iff.mp h i
  unfold corner mesh
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2),add_div]
  linarith [ht.1]

private theorem err_score {N m : ℕ} {z : Fin N → ℤ} {x : Fin N → ℝ}
    (h : x ∈ box (m+1) z) (w : Fin N → ℝ) (s : Bool) :
    |score w s (corner m z)-score w s x| ≤ error w s m z := by
  have hd : 0 ≤ mesh m := by unfold mesh; positivity
  unfold score error
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  cases s with
  | false => exact approx h i
  | true =>
    simp only [if_true]
    let y := corner m z i
    have he : |y-x i| ≤ mesh m := approx h i
    have hsum : |y+x i| ≤ 2*|y|+mesh m := by
      have hs : |x i| ≤ |y|+mesh m := by
        have eqn : x i = y-(y-x i) := by ring
        calc |x i| = |y-(y-x i)| := congrArg abs eqn
             _ ≤ _ := (abs_sub y _).trans (by linarith)
      exact (abs_add_le _ _).trans (by linarith)
    change |y^2-(x i)^2| ≤ _
    rw [sq_sub_sq,abs_mul]
    rw [mul_comm |y + x i|]
    exact mul_le_mul he hsum (abs_nonneg _) hd

private theorem mesh_lim : Tendsto mesh atTop (𝓝 0) := by
  change Tendsto (fun m : ℕ => 1/((m+1:ℕ):ℝ)) atTop (𝓝 0)
  simpa [one_div,Function.comp_def] using
    (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)))

private theorem corner_lim {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    Tendsto (fun m => corner m (index (m+1) x) i) atTop (𝓝 (x i)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) mesh_lim
  rw [Real.dist_eq]
  exact approx (mem_box_iff_index.mpr rfl) i

private theorem tile_meas {N K} {w : Fin N → ℝ} {s b e m} (z : Fin N → ℤ) :
    MeasurableSet (tile K w s b e m z) := by
  classical unfold tile; split_ifs <;> simp [BoxIntegral.Box.measurableSet_coe]

private theorem tile_mass {N K} (hK : 2 ≤ K) (w : Fin N → ℝ) (s b : Bool) (e : ℝ) (m : ℕ) :
    (Measure.pi fun _ : Fin N => chi K).real (⋃ z, tile K w s b e m z) = mass K w s b e m := by
  classical
  have hi : 0 < (K:ℝ)/2 := div_pos (by exact_mod_cast (show 0 < K by omega)) (by norm_num)
  let : IsProbabilityMeasure (chi K) := isProbabilityMeasure_gammaMeasure hi (by norm_num)
  let cells := tile K w s b e m
  have sub (z : Fin N → ℤ) : cells z ⊆ box (m+1) z := by dsimp [cells,tile];split_ifs <;> simp
  have dis : Pairwise (fun z v => Disjoint (cells z) (cells v)) :=
    fun z v h => (BoxIntegral.unitPartition.disjoint.mp h).mono (sub z) (sub v)
  unfold Measure.real mass
  rw [measure_iUnion dis (fun z => tile_meas z)]
  congr 1
  apply tsum_congr
  intro z
  dsimp only [cells,tile]
  split_ifs
  · rw [BoxIntegral.Box.coe_eq_pi, Measure.pi_pi]
    rfl
  · simp

private theorem inner_eventually {N K : ℕ} (w : Fin N → ℝ) (s : Bool) {e : ℝ} {x : Fin N → ℝ}
    (hx : |score w s x-K| < e*K) : ∀ᶠ m in atTop, passes K w s true e m (index (m+1) x) := by
  classical
  have fit (i : Fin N) : ∀ᶠ m : ℕ in atTop, |corner m (index (m+1) x) i| ≤ m+1 := by
    have one := ((corner_lim x i).abs).eventually_lt_const (show |x i| < |x i|+1 by linarith)
    have two := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (|x i|+1)
    filter_upwards [one,two] with m h1 h2
    linarith
  have er : Tendsto (fun m => error w s m (index (m+1) x)) atTop (𝓝 0) := by
    unfold error
    convert tendsto_finsetSum Finset.univ (fun i _ => (tendsto_const_nhds (x:=|w i|)).mul
      (show Tendsto (fun m => if s then mesh m*(2*|corner m (index (m+1) x) i|+mesh m) else mesh m)
          atTop (𝓝 0) by
        cases s
        · simpa using mesh_lim
        · simpa using mesh_lim.mul (((tendsto_const_nhds (x:=(2:ℝ))).mul (corner_lim x i).abs).add mesh_lim))) using 1
    simp
  have sc : Tendsto (fun m => score w s (corner m (index (m+1) x))) atTop (𝓝 (score w s x)) := by
    unfold score
    apply tendsto_finsetSum
    intro i _
    cases s
    · exact tendsto_const_nhds.mul (corner_lim x i)
    · exact tendsto_const_nhds.mul ((corner_lim x i).pow 2)
  have hlt := (((sc.sub_const K).abs.add er).eventually_lt_const (show |score w s x-K|+0<e*K by linarith))
  filter_upwards [eventually_all.mpr fit,hlt] with m hm h
  exact ⟨hm,h⟩

private theorem convergence (N K : ℕ) (hK : 2 ≤ K) (w : Fin N → ℝ) (s : Bool) (e : ℝ) :
    (∀ m, mass K w s false e m ≤ tail K w s e ∧ tail K w s e ≤ 1-mass K w s true e m) ∧
    Tendsto (fun m => 1-mass K w s true e m) atTop (𝓝 (tail K w s e)) := by
  classical
  have hi : 0 < (K:ℝ)/2 := div_pos (by exact_mod_cast (show 0 < K by omega)) (by norm_num)
  let : IsProbabilityMeasure (chi K) := isProbabilityMeasure_gammaMeasure hi (by norm_num)
  let μ := Measure.pi fun _ : Fin N => chi K
  let S := {x : Fin N → ℝ | |score w s x-K| < e*K}
  have smeas : MeasurableSet S := by
    apply measurableSet_lt _ measurable_const
    unfold score
    cases s <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have tc : tail K w s e = 1-μ.real S := by
    have he : {x : Fin N → ℝ | e*K ≤ |score w s x-K|} = Sᶜ := by ext; simp [S]
    rw [tail,he,measureReal_compl smeas]; simp [μ]
  let B b m := ⋃ z, tile K w s b e m z
  have cert (b : Bool) (m : ℕ) : B b m ⊆ if b then S else Sᶜ := by
    intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp hx
    unfold tile at hz
    split_ifs at hz with ok
    · have hscore := err_score hz w s
      have dh := abs_sub_abs_le_abs_sub (score w s (corner m z)-K) (score w s x-K)
      have dh' := abs_sub_abs_le_abs_sub (score w s x-K) (score w s (corner m z)-K)
      rw [sub_sub_sub_cancel_right] at dh dh'
      rw [abs_sub_comm (score w s x) (score w s (corner m z))] at dh'
      cases b
      · change ¬ |score w s x-K|<e*K
        have ho := ok.2
        simp only [Bool.false_eq_true,if_false] at ho
        linarith
      · change |score w s x-K|<e*K
        have ho := ok.2
        simp only [if_true] at ho
        linarith
    · exact False.elim hz
  have bm b m : μ.real (B b m)=mass K w s b e m := tile_mass hK w s b e m
  have bic (x : Fin N → ℝ) : ∀ᶠ m in atTop, x∈B true m ↔ x∈S := by
    by_cases h : x∈S
    · filter_upwards [inner_eventually w s h] with m hm
      refine ⟨fun _ => h,fun _ => mem_iUnion.mpr ⟨index (m+1) x,?_⟩⟩
      simpa [tile,hm] using (mem_box_iff_index.mpr rfl : x∈box (m+1) (index (m+1) x))
    · exact Eventually.of_forall fun m => ⟨fun hx => cert true m hx,fun hx => (h hx).elim⟩
  have hm := tendsto_measure_of_tendsto_indicator (μ:=μ) atTop
    (fun m => MeasurableSet.iUnion fun z => tile_meas (K:=K) (w:=w) (s:=s) (b:=true) (e:=e) (m:=m) z)
    MeasurableSet.univ (measure_ne_top μ univ) (Eventually.of_forall fun _ => subset_univ _) bic
  have hl := (ENNReal.continuousAt_toReal (measure_ne_top μ S)).tendsto.comp hm
  have hl' : Tendsto (fun m => mass K w s true e m) atTop (𝓝 (μ.real S)) :=
    hl.congr (fun m => bm true m)
  rw [tc]
  refine ⟨fun m => ⟨?_,?_⟩,tendsto_const_nhds.sub hl'⟩
  · rw [← bm false m, ← show μ.real Sᶜ = 1-μ.real S from by rw [measureReal_compl smeas];simp [μ]]
    exact measureReal_mono (μ:=μ) (show B false m ⊆ Sᶜ from cert false m) (measure_ne_top _ _)
  · rw [← bm true m]; apply sub_le_sub_left; exact measureReal_mono (μ:=μ) (show B true m ⊆ S from cert true m) (measure_ne_top _ _)

private theorem literal :
    (chi 2).real {x : ℝ | 2 ≤ |x-2|} < (chi 2).real {x : ℝ | 2 ≤ |x^2-2|} := by
  let ν := expMeasure (1/2)
  have eqν : chi 2 = ν := by norm_num [ν,chi,expMeasure]
  rw [eqν]
  have hr : 0 < (1/2:ℝ) := by norm_num
  let : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure hr
  let : NullSingletonClass ν := by dsimp [ν,expMeasure,gammaMeasure]; infer_instance
  have cdf' (x : ℝ) (hx : 0 ≤ x) : ν.real (Iic x) = 1 - Real.exp (-(1/2*x)) := by
    rw [← cdf_eq_real]
    simpa [ν,hx] using cdf_expMeasure_eq hr x
  have pos : ∀ᵐ x ∂ν, 0<x := by
    rw [ae_iff]
    simp only [not_lt]
    change ν (Iic 0) = 0
    apply (measureReal_eq_zero_iff (measure_ne_top ν _)).mp
    simpa using cdf' 0 le_rfl
  have surv (x : ℝ) (hx : 0 ≤ x) : ν.real (Ici x) = Real.exp (-(1/2*x)) := by
    rw [← measureReal_congr (Ioi_ae_eq_Ici (μ:=ν)), ← compl_Iic,measureReal_compl measurableSet_Iic,cdf' x hx]
    simp
  have h1 : {x : ℝ | 2 ≤ |x-2|} =ᵐ[ν] Ici 4 := by
    filter_upwards [pos] with x hx
    change (2 ≤ |x-2|) = (4 ≤ x)
    apply propext
    rw [le_abs]
    constructor <;> intro q
    · rcases q with h|h <;> linarith
    · exact Or.inl (by linarith)
  have h2 : {x : ℝ | 2 ≤ |x^2-2|} =ᵐ[ν] Ici 2 := by
    filter_upwards [pos] with x hx
    change (2 ≤ |x^2-2|) = (2 ≤ x)
    apply propext
    rw [le_abs]
    constructor <;> intro q
    · rcases q with h|h
      · by_contra! hsmall
        nlinarith [mul_pos (sub_pos.mpr hsmall) (show 0<2+x by linarith)]
      · nlinarith [sq_pos_of_pos hx]
    · left
      nlinarith [mul_nonneg (sub_nonneg.mpr q) (show 0≤x+2 by linarith)]
  rw [measureReal_congr h1,measureReal_congr h2,surv 4 (by norm_num),surv 2 (by norm_num)]
  exact Real.exp_lt_exp.mpr (by norm_num)

theorem classified : type_of% @OMA.S_mo_127916.main := ⟨convergence,literal⟩

end OMA.P_mo_127916

theorem OMA.solution : type_of% @OMA.S_mo_127916.main := OMA.P_mo_127916.classified
