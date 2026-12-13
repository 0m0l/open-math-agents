import OMAStatements.S_mo_130446

namespace OMA.S_mo_130446
open MeasureTheory Finset Filter
open scoped Topology ENNReal
noncomputable section

private lemma eu_sub_le (x y : P) : eu (x-y) ≤ 3*dist x y := by
  rw [eu,EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc _ ≤ ∑ _i : Fin 3, (dist x y)^2 := Finset.sum_le_sum fun i _ => by
         have h := dist_le_pi_dist x y i
         exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using h) 2
       _ ≤ _ := by simp; nlinarith [sq_nonneg (dist x y)]

lemma eu_lipschitz (x y : P) : |eu x-eu y| ≤ 3*dist x y := by
  exact (abs_norm_sub_norm_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 y)).trans (eu_sub_le x y)

lemma eu_pair_lipschitz (x y x' y' : P) :
    |eu (x-y)-eu (x'-y')| ≤ 3*(dist x x'+dist y y') := by
  apply (eu_lipschitz _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
  have he : x-y-(x'-y')=(x-x')-(y-y') := by abel
  rw [he]
  exact norm_sub_le _ _

private lemma xy_dist (x y : P) : dist (xy x) (xy y) ≤ dist x y := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  by_cases h : i.val < 2
  · simpa [xy,h] using dist_le_pi_dist x y i
  · simp [xy,h]

lemma score_lipschitz (w : Window) (x y : P) :
    |score w x-score w y| ≤ 3*dist x y := by
  have hc (i : Fin 3) (a : ℝ) :
      |(|x i|-a)-(|y i|-a)| ≤ 3*dist x y := by
    rw [sub_sub_sub_cancel_right]
    apply (abs_abs_sub_abs_le_abs_sub _ _).trans
    have h := dist_le_pi_dist x y i
    rw [Real.dist_eq] at h
    linarith [dist_nonneg (x:=x) (y:=y)]
  cases w with
  | ball r => simpa [score] using eu_lipschitz x y
  | box a =>
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hc 0 _) <|
      (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hc 1 _) (hc 2 _)))
  | cylinder r h =>
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ (hc 2 _))
    rw [sub_sub_sub_cancel_right]
    exact (eu_lipschitz _ _).trans (mul_le_mul_of_nonneg_left (xy_dist x y) (by norm_num))

lemma continuous_eu : Continuous eu :=
  (show LipschitzWith 3 eu by
    apply LipschitzWith.of_dist_le_mul
    intro x y; simpa [Real.dist_eq] using eu_lipschitz x y).continuous

lemma continuous_score (w : Window) : Continuous (score w) :=
  (show LipschitzWith 3 (score w) by
    apply LipschitzWith.of_dist_le_mul
    intro x y; simpa [Real.dist_eq] using score_lipschitz w x y).continuous

private def cell {n K m : ℕ} (g : Grid n K m) : Set (X n) :=
  Set.univ.pi fun i => Set.Ico (low (g i)) (low (g i)+mesh m)
private lemma cell_mem {n K m : ℕ} {g : Grid n K m} {x : X n} :
    x∈cell g ↔ ∀ i, low (g i)≤x i ∧ x i<low (g i)+mesh m := by simp [cell,Set.mem_pi]
private lemma cell_meas {n K m : ℕ} (g : Grid n K m) : MeasurableSet (cell g) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico
private lemma cell_vol {n K m : ℕ} (g : Grid n K m) :
    volume (cell g)=ENNReal.ofReal (mesh m)^(3*n) := by simp [cell,Real.volume_pi_Ico,Nat.mul_comm]
private lemma mesh_pos (m : ℕ) : 0< mesh m := by unfold mesh; positivity
private lemma cube_mem {n K : ℕ} {x : X n} : x∈cube n K ↔ ∀ i,-(K:ℝ)≤x i ∧ x i<K := by
  simp [cube,Set.mem_pi]
private lemma cube_meas (n K : ℕ) : MeasurableSet (cube n K) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico
private lemma cube_fin (n K : ℕ) : volume (cube n K)≠∞ := by
  rw [cube,Real.volume_pi_Ico]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
private lemma cell_cube {n K m : ℕ} (g : Grid n K m) : cell g ⊆ cube n K := by
  intro x hx
  refine cube_mem.mpr fun i => ?_
  obtain ⟨hlo,hhi⟩ := cell_mem.mp hx i
  have hidx : ((g i).val : ℝ)+1 ≤ 2*(K:ℝ)*((m:ℝ)+1) := by
    exact_mod_cast (show (g i).val+1≤2*K*(m+1) from (g i).isLt)
  have hpos : 0<(m:ℝ)+1 := by positivity
  have hh := (div_le_iff₀ hpos).mpr hidx
  have he : low (g i)+mesh m= ((g i).val+1:ℝ)/((m:ℝ)+1)-K := by unfold low mesh; ring
  rw [he] at hhi
  refine ⟨?_,by linarith⟩

  apply le_trans _ hlo
  unfold low
  linarith [mul_nonneg (Nat.cast_nonneg (g i).val : (0:ℝ)≤_) (mesh_pos m).le]
private lemma cell_disj {n K m : ℕ} {g h : Grid n K m} (hne : g≠h) : Disjoint (cell g) (cell h) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨hx₁,hx₂⟩ := cell_mem.mp hx i
  obtain ⟨hy₁,hy₂⟩ := cell_mem.mp hy i
  have gap {a b : Fin (2*K*(m+1))} (hab : a<b) : low a+mesh m≤low b := by
    have hh : (a.val:ℝ)+1≤b.val := by exact_mod_cast (show a.val+1≤b.val from hab)
    dsimp [low]
    nlinarith [mul_le_mul_of_nonneg_right hh (mesh_pos m).le]
  rcases lt_or_gt_of_ne hi with hg|hg
  · exact (not_lt_of_ge (gap hg)) (hy₁.trans_lt hx₂)
  · exact (not_lt_of_ge (gap hg)) (hx₁.trans_lt hy₂)
private lemma covered {n K : ℕ} {x : X n} (hx : x∈cube n K) (m : ℕ) :
    ∃ g : Grid n K m, x∈cell g := by
  let idx (i : Fin n × Fin 3) := ⌊(x i+K)*((m:ℝ)+1)⌋₊
  have hpos : 0<(m:ℝ)+1 := by positivity
  have bot (i) : (idx i:ℝ)≤(x i+K)*((m:ℝ)+1) :=
    Nat.floor_le (mul_nonneg (by linarith [(cube_mem.mp hx i).1]) hpos.le)
  have top (i) : (x i+K)*((m:ℝ)+1)<(idx i:ℝ)+1 := Nat.lt_floor_add_one _
  have lim (i) : idx i<2*K*(m+1) := by
    have hh : (idx i:ℝ)<2*(K:ℝ)*((m:ℝ)+1) := (bot i).trans_lt
      (mul_lt_mul_of_pos_right (by linarith [(cube_mem.mp hx i).2]) hpos)
    exact_mod_cast hh
  refine ⟨fun i => ⟨idx i,lim i⟩,cell_mem.mpr fun i => ?_⟩
  dsimp [low,mesh]
  constructor
  · have := (div_le_iff₀ hpos).2 (bot i)
    linarith [show (idx i:ℝ)*((m:ℝ)+1)⁻¹=(idx i:ℝ)/((m:ℝ)+1) by ring]
  · have := (lt_div_iff₀ hpos).2 (top i)
    linarith [show ((idx i:ℝ)+1)/((m:ℝ)+1)=(idx i:ℝ)*((m:ℝ)+1)⁻¹+((m:ℝ)+1)⁻¹ by ring]
private lemma cell_close {n K m : ℕ} {x : X n} {g : Grid n K m} (hx : x∈cell g) :
    dist x (corner g)≤ mesh m := by
  apply (dist_pi_le_iff (mesh_pos m).le).mpr
  intro i
  change |x i-low (g i)|≤ mesh m
  rw [abs_of_nonneg (sub_nonneg.mpr (cell_mem.mp hx i).1)]
  linarith [(cell_mem.mp hx i).2]

private lemma point_dist {n : ℕ} (x y : X n) (i : Fin n) : dist (point x i) (point y i)≤dist x y :=
  (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist x y (i,j)

private lemma point_cont {n : ℕ} (i : Fin n) : Continuous (fun x : X n => point x i) := by
  unfold point
  fun_prop

private lemma edge_cont {n : ℕ} (near : Bool) (d : ℝ) (e : Edge n) :
    Continuous (edgeScore near d e) := by
  have h := continuous_eu.comp ((point_cont e.val.1).sub (point_cont e.val.2))
  cases near
  · exact continuous_const.sub h
  · exact h.sub continuous_const

private lemma edge_diff {n : ℕ} (near : Bool) (d : ℝ) (e : Edge n) (x y : X n) :
    |edgeScore near d e x-edgeScore near d e y|≤6*dist x y := by
  have hh := eu_pair_lipschitz (point x e.val.1) (point x e.val.2) (point y e.val.1) (point y e.val.2)
  have hb : |eu (point x e.val.1-point x e.val.2)-eu (point y e.val.1-point y e.val.2)|≤6*dist x y := by
    linarith [point_dist x y e.val.1,point_dist x y e.val.2]
  cases near <;> simp only [edgeScore,Bool.false_eq_true,if_false,if_true]
  · rwa [show d-_-(d-_) = -(eu (point x e.val.1-point x e.val.2)-eu (point y e.val.1-point y e.val.2)) by ring,abs_neg]
  · rwa [show _-d-(_-d) = eu (point x e.val.1-point x e.val.2)-eu (point y e.val.1-point y e.val.2) by ring]

private def region {n : ℕ} {ι : Type*} (K : ℕ) (w : Window) (near : Bool) (d : ℝ)
    (p : ι → Finset (Edge n)) (s : Finset ι) (a : ℝ) : Set (X n) :=
  cube n K ∩ {x | admissible w near d p s a x}

private lemma enlarge {n : ℕ} {ι : Type*} {w : Window} {near : Bool} {d : ℝ}
    {p : ι → Finset (Edge n)} {s : Finset ι} {a b : ℝ} {x y : X n}
    (hx : admissible w near d p s a x) (hh : dist y x≤b) :
    admissible w near d p s (a+6*b) y := by
  obtain ⟨hs,he⟩ := hx
  constructor
  · intro i
    have h := (abs_le.mp (score_lipschitz w (point y i) (point x i))).2
    linarith [point_dist y x i,hs i,show 0≤dist y x from dist_nonneg]
  · intro i hi e hep
    linarith [(abs_le.mp (edge_diff near d e y x)).2,he i hi e hep]

private lemma region_meas {n : ℕ} {ι : Type*} (K : ℕ) (w : Window) (near : Bool) (d : ℝ)
    (p : ι → Finset (Edge n)) (s : Finset ι) (a : ℝ) : MeasurableSet (region K w near d p s a) := by
  apply (cube_meas n K).inter
  unfold admissible
  rw [Set.ofPred_and]
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le ((continuous_score w).comp (point_cont i)).measurable measurable_const
  · classical
    have h : {x : X n | ∀ i∈s, ∀ e∈p i, edgeScore near d e x≤a} =
        ⋂ i : s, ⋂ e : p i.val, {x | edgeScore near d e.val x≤a} := by ext; simp
    rw [h]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun e => measurableSet_le (edge_cont _ _ _).measurable measurable_const

private lemma moment_bounds {n : ℕ} {ι : Type*} (K : ℕ) (w : Window) (near : Bool) (d : ℝ)
    (p : ι → Finset (Edge n)) (s : Finset ι) (m : ℕ) :
    volume (region K w near d p s 0) ≤
       ENNReal.ofReal (moment K w near d p s m) ∧
    ENNReal.ofReal (moment K w near d p s m) ≤ volume (region K w near d p s (12*mesh m)) := by
  classical
  let T := univ.filter fun g : Grid n K m => admissible w near d p s (6*mesh m) (corner g)
  let U := ⋃ g∈T, cell g
  have hv : volume U=ENNReal.ofReal (moment K w near d p s m) := by
    dsimp only [U]
    rw [measure_biUnion_finset]
    · simp [moment,T,cell_vol,ENNReal.ofReal_mul,ENNReal.ofReal_pow,(mesh_pos m).le]
    · intro g _ h _ hne
      exact cell_disj hne
    · exact fun g _ => cell_meas g
  rw [←hv]
  constructor
  · apply measure_mono
    intro x hx
    obtain ⟨g,hg⟩ := covered hx.1 m
    have hkeep : g∈T := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      simpa using enlarge hx.2 (by simpa [dist_comm] using cell_close hg : dist (corner g) x≤ mesh m)
    exact Set.mem_iUnion.mpr ⟨g,Set.mem_iUnion.mpr ⟨hkeep,hg⟩⟩
  · apply measure_mono
    intro x hx
    obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hx
    obtain ⟨ht,hc⟩ := Set.mem_iUnion.mp hg
    have hs := (mem_filter.mp ht).2
    refine ⟨cell_cube g hc, ?_⟩
    change admissible w near d p s (12*mesh m) x
    simpa only [show 6*mesh m+6*mesh m=12*mesh m by ring] using enlarge hs (cell_close hc)

private lemma inversion_weights {ι : Type*} (s : Finset ι) (k : ℕ) :
    (∑ t ∈ s.powerset, (-1:ℝ)^(t.card-k)*(t.card.choose k:ℝ)) =
      if s.card=k then 1 else 0 := by
  open Polynomial in
  have h : ((∑ t ∈ s.powerset, (Polynomial.X + C (-1:ℝ))^t.card) : ℝ[X]) = Polynomial.X^s.card := by
    have hprod := (Finset.prod_one_add (f:=fun _ : ι => (Polynomial.X+C (-1:ℝ))) s).symm
    have hadd : (1 + (Polynomial.X+C (-1:ℝ)) : ℝ[X]) = Polynomial.X := by simp
    simpa only [Finset.prod_const,hadd] using hprod
  have hc := congrArg (fun F : Polynomial ℝ => F.coeff k) h
  simpa only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_add_C_pow, Polynomial.coeff_X_pow,
    eq_comm] using hc

lemma exact_count_probability {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : ι → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (k : ℕ) :
    μ.real {x | countAt A x=k} =
      ∑ s ∈ (Finset.univ : Finset ι).powerset,
        ((-1:ℝ)^(s.card-k) * (s.card.choose k:ℝ)) * μ.real (⋂ i ∈ s, A i) := by
  classical
  let W (s : Finset ι) := (-1:ℝ)^(s.card-k) * (s.card.choose k:ℝ)
  let E (s : Finset ι) := ⋂ i ∈ s, A i
  have hE (s : Finset ι) : MeasurableSet (E s) :=
    .iInter (fun i => .iInter fun _ => hA i)
  have hm : Measurable (countAt A) := by
    have hi (i : ι) : Measurable (fun x : Ω => if x∈A i then (1:ℕ) else 0) :=
      measurable_const.piecewise (hA i) measurable_const
    change Measurable (fun x => (Finset.univ.filter fun i => x ∈ A i).card)
    simpa only [Finset.sum_boole, Nat.cast_id] using
      (Finset.measurable_fun_sum (Finset.univ : Finset ι) (fun i _ => hi i))
  have hk : MeasurableSet {x | countAt A x=k} := hm (measurableSet_singleton k)
  have hpt (x : Ω) : ({x | countAt A x=k}.indicator (fun _ => (1:ℝ))) x =
      ∑ s ∈ Finset.univ.powerset, W s*(E s).indicator (fun _ => (1:ℝ)) x := by
    let S := Finset.univ.filter (fun i => x∈A i)
    have hf : Finset.univ.powerset.filter (fun s : Finset ι => x∈E s) = S.powerset := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset, implies_true, true_and, E,
        Set.mem_iInter, Finset.subset_iff, S, Finset.mem_univ]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, hf]
    exact (inversion_weights S k).symm
  rw [← integral_indicator_one hk]
  calc
    _ = ∫ x, ∑ s ∈ Finset.univ.powerset, W s*(E s).indicator (fun _ => (1:ℝ)) x ∂μ :=
      integral_congr_ae (.of_forall hpt)
    _ = _ := by
      rw [integral_finsetSum _ (fun s _ => (((integrable_const (1:ℝ)).indicator (hE s)).const_mul (W s)))]
      apply Finset.sum_congr rfl
      intro s _
      rw [integral_const_mul]
      exact congrArg (W s * ·) (integral_indicator_one (hE s))

private lemma mono_region {n : ℕ} {ι : Type*} {K : ℕ} {w : Window} {near : Bool} {d : ℝ}
    {p : ι → Finset (Edge n)} {s : Finset ι} {a b : ℝ} (h : a≤b) :
    region K w near d p s a ⊆ region K w near d p s b :=
  fun _ hx => ⟨hx.1,fun i => (hx.2.1 i).trans h,fun i hi e he => (hx.2.2 i hi e he).trans h⟩

private lemma moment_limit {n : ℕ} {ι : Type*} (K : ℕ) (w : Window) (near : Bool)
    (d : ℝ) (p : ι → Finset (Edge n)) (s : Finset ι) :
    Tendsto (moment K w near d p s) atTop (𝓝 (volume.real (region K w near d p s 0))) := by
  let R := region K w near d p s
  have fin (a : ℝ) : volume (R a)≠∞ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (lt_top_iff_ne_top.mpr (cube_fin n K)))
  have limiting : Tendsto (fun m => 12*mesh m) atTop (𝓝 (0:ℝ)) := by
    have he : Tendsto mesh atTop (𝓝 0) := by
      change Tendsto (fun m : ℕ => ((m:ℝ)+1)⁻¹) atTop (𝓝 0)
      simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    simpa using he.const_mul (12:ℝ)
  have inter : (⋂ m, R (12*mesh m))=R 0 := by
    ext x
    rw [Set.mem_iInter]
    constructor
    · intro h
      refine ⟨(h 0).1,fun i => ge_of_tendsto limiting (.of_forall fun m => (h m).2.1 i),?_⟩
      exact fun i hi e he => ge_of_tendsto limiting (.of_forall fun m => (h m).2.2 i hi e he)
    · intro hx m
      exact mono_region (mul_nonneg (by norm_num) (mesh_pos m).le) hx
  have ht := tendsto_measure_iInter_atTop (μ:=(volume:Measure (X n))) (s:=fun m => R (12*mesh m))
    (fun m => (region_meas _ _ _ _ _ _ _).nullMeasurableSet) (fun i j h => mono_region (by
      dsimp [mesh]; gcongr)) ⟨0,fin _⟩
  rw [inter] at ht
  have hv := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun m => (moment_bounds K w near d p s m).1) (fun m => (moment_bounds K w near d p s m).2)
  have hpos (m : ℕ) : 0≤ moment K w near d p s m := by
    unfold moment
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mesh_pos m).le _)
  have hh := (ENNReal.tendsto_toReal (fin 0)).comp hv
  change Tendsto (fun m => (ENNReal.ofReal (moment K w near d p s m)).toReal) atTop _ at hh
  rw [measureReal_def]
  change Tendsto (fun m => moment K w near d p s m) atTop (𝓝 ((volume (R 0)).toReal))
  simpa only [ENNReal.toReal_ofReal (hpos _)] using hh

private lemma event_meas {n : ℕ} {ι : Type*} (near : Bool) (d : ℝ)
    (p : ι → Finset (Edge n)) (i : ι) : MeasurableSet (events near d p i) := by
  classical
  have h : events near d p i=⋂ e : p i, {x | edgeScore near d e.val x≤0} := by ext; simp [events]
  rw [h]
  exact MeasurableSet.iInter fun e => measurableSet_le (edge_cont _ _ _).measurable measurable_const

private lemma empty_region (n K : ℕ) (w : Window) :
    region K w true 0 (fun e : Edge n => {e}) ∅ 0=domain n K w := by
  ext x
  simp [region,domain,admissible,Set.mem_inter_iff]

private lemma full_limit {n : ℕ} {ι : Type*} [Fintype ι] (K : ℕ) (w : Window) (near : Bool)
    (d : ℝ) (p : ι → Finset (Edge n)) (k : ℕ) (hpos : 0<volume.real (domain n K w)) :
    Tendsto (formula K w near d p k) atTop (𝓝 (law K w (events near d p) k)) := by
  classical
  let ν := (volume : Measure (X n)).restrict (domain n K w)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (ne_of_lt
    (lt_of_le_of_lt (measure_mono fun x hx => hx.1) (lt_top_iff_ne_top.mpr (cube_fin n K))))
  have idset (s : Finset ι) : (⋂ i ∈ s, events near d p i) ∩ domain n K w = region K w near d p s 0 := by
    ext x
    simp [region,domain,admissible,events,and_assoc,and_left_comm,and_comm]
  have hm (s : Finset ι) : Tendsto (moment K w near d p s) atTop (𝓝 (ν.real (⋂ i∈s, events near d p i))) := by
    have hme : MeasurableSet (⋂ i∈s, events near d p i) := s.measurableSet_biInter (fun i _ => event_meas _ _ _ i)
    rw [show ν.real (⋂ i∈s, events near d p i) = volume.real (region K w near d p s 0) by
      rw [show ν = volume.restrict (domain n K w) from rfl,measureReal_restrict_apply hme,idset]]
    exact moment_limit _ _ _ _ _ _
  have hd := moment_limit K w true 0 (fun e : Edge n => {e}) ∅
  rw [empty_region] at hd
  have hn := tendsto_finsetSum (univ : Finset ι).powerset (fun s _ =>
    (hm s).const_mul ((-1:ℝ)^(s.card-k)*(s.card.choose k:ℝ)))
  rw [← exact_count_probability ν (events near d p) (event_meas _ _ _) k] at hn
  exact hn.div hd hpos.ne'

end
end OMA.S_mo_130446

open OMA.S_mo_130446 in
theorem OMA.solution : type_of% @OMA.S_mo_130446.main := by
  intro n K w d k h
  exact ⟨full_limit K w true d _ k h, full_limit K w false d _ k h⟩
