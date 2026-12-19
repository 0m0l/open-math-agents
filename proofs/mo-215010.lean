import OMAStatements.S_mo_215010
noncomputable section
namespace SobolevSpectrum
open OMA.S_mo_215010 Set Filter Metric
open scoped ENNReal Topology

def mulVec (d : Mode → ℂ) (C : ℝ) (hC : 0 ≤ C) (bound : ∀ i, ‖d i‖ ≤ C) (x : H) : H :=
  ⟨fun i => d i*x i, (lp.memℓp ((C:ℂ) • x)).mono' (fun i => by
    change ‖d i*x i‖ ≤ ‖(C:ℂ)*x i‖
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (bound i) (norm_nonneg _))⟩

theorem vecNorm (d : Mode → ℂ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ‖d i‖ ≤ C) (x : H) :
    ‖mulVec d C hC h x‖ ≤ C*‖x‖ := by
  calc ‖mulVec d C hC h x‖ ≤ ‖(C:ℂ) • x‖ := lp.norm_mono (by norm_num) (fun i => by
        change ‖d i*x i‖ ≤ ‖(C:ℂ)*x i‖
        simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))
       _ = _ := by rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC]

def diag (d : Mode → ℂ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ‖d i‖ ≤ C) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    ({toFun := mulVec d C hC h
      map_add' := fun x y => lp.ext (funext fun i => by
        change d i*(x i+y i) = d i*x i+d i*y i; ring)
      map_smul' := fun c x => lp.ext (funext fun i => by
        change d i*(c*x i) = c*(d i*x i); ring)} : H →ₗ[ℂ] H)
    C (vecNorm d C hC h)

def unitary (d : Mode → ℂ) (h : ∀ i, ‖d i‖ = 1) : H ≃ₗᵢ[ℂ] H :=
  let T := diag d 1 zero_le_one fun i => (h i).le
  let I : H →ₗᵢ[ℂ] H := {T.toLinearMap with
    norm_map' := fun x => le_antisymm (lp.norm_mono (by norm_num) (fun i => by
      change ‖d i*x i‖ ≤ ‖x i‖; simp [h])) (lp.norm_mono (by norm_num) (fun i => by
      change ‖x i‖ ≤ ‖d i*x i‖; simp [h]))}
  LinearIsometryEquiv.ofSurjective I (fun x => by
    let y := mulVec (fun i => (d i)⁻¹) 1 zero_le_one (fun i => by simp [h]) x
    refine ⟨y,lp.ext (funext fun i => ?_)⟩
    change d i*((d i)⁻¹*x i) = x i
    have ne : d i ≠ 0 := by intro z; simpa [z] using h i
    simp [← mul_assoc,ne])

theorem spectral {T : H →L[ℂ] H} {d : Mode → ℂ} (ht : ∀ x i, T x i = d i*x i) :
    spectrum ℂ T = closure (range d) := by
  apply Subset.antisymm
  · intro z hz
    by_contra outside
    have almost := mt Metric.mem_closure_iff.mpr outside
    push_neg at almost
    obtain ⟨ε,pos,far⟩ := almost
    have sep (i : Mode) : ε ≤ ‖z-d i‖ := by simpa [dist_eq_norm] using far (d i) (mem_range_self i)
    have nz (i : Mode) : z-d i ≠ 0 := norm_pos_iff.mp (pos.trans_le (sep i))
    have invBound (i : Mode) : ‖(z-d i)⁻¹‖ ≤ ε⁻¹ := by
      rw [norm_inv]; exact inv_anti₀ pos (sep i)
    apply (spectrum.notMem_iff.mpr (ContinuousLinearMap.isUnit_iff_bijective.mpr ?_)) hz
    have eval (x : H) (i : Mode) :
        ((algebraMap ℂ (H →L[ℂ] H) z - T) x) i = (z-d i)*x i := by
      change z*x i - T x i = _
      rw [ht]; ring
    constructor
    · intro x y heq
      apply lp.ext
      funext i
      exact mul_left_cancel₀ (nz i) (by simpa only [eval] using congrArg (fun h : H => h i) heq)
    · intro x
      refine ⟨mulVec (fun i => (z-d i)⁻¹) ε⁻¹ (inv_nonneg.mpr pos.le) invBound x,lp.ext (funext fun i => ?_)⟩
      rw [eval]
      change (z-d i)*((z-d i)⁻¹*x i) = x i
      simp [← mul_assoc,nz]
  · apply closure_minimal _ (spectrum.isClosed _)
    rintro _ ⟨i,rfl⟩
    by_contra hn
    obtain ⟨x,hx⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp (spectrum.notMem_iff.mp hn)).2
      (lp.single (E := fun _ : Mode => ℂ) 2 i 1)
    have eq := congrArg (fun h : H => h i) hx
    change d i*x i-T x i = _ at eq
    simpa [ht,lp.coeFn_single] using eq

end SobolevSpectrum
end

noncomputable section
namespace SobolevSpectrum
open OMA.S_mo_215010 Real Set Filter Metric
open scoped ENNReal Topology

theorem weightBound (l : ℕ) : (l:ℝ) ≤ weight l ∧ weight l ≤ (l:ℝ)+1 ∧ 0 < weight l := by
  have H := Real.sq_sqrt (show (0:ℝ) ≤ 1+(l:ℝ)*(l+1) by positivity)
  have nonneg := Real.sqrt_nonneg (1+(l:ℝ)*(l+1))
  unfold weight
  exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) l],by nlinarith [Nat.cast_nonneg (α := ℝ) l],Real.sqrt_pos.mpr (by positivity)⟩

theorem ratioBound (i : Mode) : |ratio i| ≤ 1 := by
  have h : |(i.order:ℝ)| ≤ (i.degree:ℝ) := by
    exact_mod_cast (show |i.order| ≤ (i.degree:ℤ) from by simpa only [Int.natCast_natAbs] using (show (i.order.natAbs:ℤ) ≤ (i.degree:ℤ) by exact_mod_cast i.valid))
  rw [ratio,abs_div,abs_of_pos (weightBound _).2.2,div_le_one (weightBound _).2.2]
  exact h.trans (weightBound _).1

def phase (i : Mode) : ℂ := if i.order < 0 then Complex.I else -Complex.I
def flip (i : Mode) : ℂ := if i.order = 1 then Complex.I else phase i

theorem phaseUnit (i : Mode) : ‖phase i‖ = 1 := by unfold phase; split <;> simp
theorem flipUnit (i : Mode) : ‖flip i‖ = 1 := by unfold flip; split <;> simp [phaseUnit]

theorem posDiag (i : Mode) : phase i * symbol i = (|ratio i| : ℝ) := by
  by_cases hm : i.order < 0
  · have neg : ratio i < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hm) (weightBound _).2.2
    rw [phase,if_pos hm,symbol,← mul_assoc,Complex.I_mul_I,neg_one_mul,abs_of_neg neg,Complex.ofReal_neg]
  · have nonneg : 0 ≤ ratio i := div_nonneg (by exact_mod_cast le_of_not_gt hm) (weightBound _).2.2.le
    rw [phase,if_neg hm,symbol,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul,abs_of_nonneg nonneg]

theorem phaseEntry (i : Mode) (h : i.order = 1) : flip i * symbol i = ((-(1/weight i.degree):ℝ):ℂ) := by
  simp [flip,h,symbol,ratio,← mul_assoc,Complex.I_mul_I]

theorem harmonicDerivative (A : ℂ) (i : Mode) (x : ℝ) :
    HasDerivAt (harmonic A i) (Complex.I*(i.order:ℂ)*harmonic A i x) x := by
  have d := (((hasDerivAt_id x).ofReal_comp.const_mul (Complex.I*(i.order:ℂ))).cexp).const_mul A
  apply d.congr_deriv
  simp [OMA.S_mo_215010.harmonic]
  ring

theorem coeff (c : ℂ) (i : Mode) : (weight i.degree : ℂ)*(Complex.I*(i.order:ℂ)*c) =
    symbol i*((weight i.degree:ℂ)^2*c) := by
  have nz : (weight i.degree : ℂ) ≠ 0 := by exact_mod_cast (weightBound _).2.2.ne'
  simp only [symbol,ratio,Complex.ofReal_div,Complex.ofReal_intCast]
  field_simp

def sample (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) : Mode :=
  ⟨n+1, -(⌊t*(n+1)⌋₊:ℤ),by
    simp only [Int.natAbs_neg,Int.natAbs_natCast]
    apply Nat.floor_le_of_le
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show (0:ℝ) ≤ n+1 by positivity)]⟩

theorem sampleAbs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    |ratio (sample t ht n)| = (⌊t*(n+1)⌋₊:ℝ)/weight (n+1) := by
  simp [sample,ratio,abs_div,abs_of_pos (weightBound _).2.2]

theorem sampled (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => |ratio (sample t ht n)|) atTop (𝓝 t) := by
  have err (n : ℕ) : abs (|ratio (sample t ht n)|-t) ≤ 2/((n:ℝ)+1) := by
    rw [sampleAbs]
    have w0 := (weightBound (n+1)).2.2
    have low := (weightBound (n+1)).1
    have high := (weightBound (n+1)).2.1
    push_cast at low high
    have f := Nat.floor_le (show 0 ≤ t*((n:ℝ)+1) from mul_nonneg ht.1 (by positivity))
    have f' := Nat.lt_floor_add_one (t*((n:ℝ)+1))
    have qle : (⌊t*((n:ℝ)+1)⌋₊:ℝ)/weight (n+1) ≤ t :=
      (div_le_iff₀ w0).mpr (f.trans (mul_le_mul_of_nonneg_left low ht.1))
    rw [abs_of_nonpos (sub_nonpos.mpr qle)]
    calc -(↑⌊t*(↑n+1)⌋₊/weight (n+1)-t) ≤ 2/weight (n+1) := by
           apply (le_div_iff₀ w0).mpr
           field_simp
           nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr high),ht.2]
         _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) low
  have lim : Tendsto (fun n : ℕ => 2/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  exact Metric.tendsto_nhds.mpr fun ε hε => (lim.eventually_lt_const hε).mono
    (fun n hn => (by simpa only [Real.dist_eq] using (err n).trans_lt hn))

end SobolevSpectrum
end

noncomputable section
namespace SobolevSpectrum
open OMA.S_mo_215010 Set MeasureTheory Filter Metric
open scoped ENNReal Topology


def move (a : Plane) (f : Plane → ℝ) (x : Plane) := f (x+a)

theorem partMove (a v : Plane) (f : Plane → ℝ) :
    partialD v (move a f) = move a (partialD v f) := by
  ext x
  exact congrArg (fun T : Plane →L[ℝ] ℝ => T v) (fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) a)

theorem smoothPart {f : Plane → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) (v : Plane) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (partialD v f) := by
  exact (hf.contDiff_fderiv_apply (m := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).comp
    (contDiff_id.prodMk contDiff_const)

theorem ltwoMove (a : Plane) {f : Plane → ℝ} (hf : Continuous f) : ltwo (move a f) = ltwo f := by
  unfold ltwo
  congr 1
  exact eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (measurePreserving_add_right volume a)

theorem sobMove (a : Plane) {f : Plane → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) :
    sob2 (move a f) = sob2 f := by
  simp only [sob2,sob1,dx,dy,partMove,ltwoMove a hf.continuous,
    ltwoMove a (smoothPart hf _).continuous,
    ltwoMove a (smoothPart (smoothPart hf _) _).continuous]

def cutoff : ContDiffBump (0:Plane) := ⟨2,3,by norm_num,by norm_num⟩
def test (x : Plane) : ℝ := cutoff x * x.2

theorem planeResult : planeAnswer := by
  intro C hC
  have sm : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) test := cutoff.contDiff.mul contDiff_snd
  have cp : HasCompactSupport test := cutoff.hasCompactSupport.mul_right
  let N := max 1 (C*sob2 test+1)
  have hn : 0 ≤ N := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  let a : Plane := (-N,0)
  let g := move a test
  have sg : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) g := sm.comp (contDiff_id.add contDiff_const)
  have cg : HasCompactSupport g := cp.comp_homeomorph (Homeomorph.addRight a)
  have cr : HasCompactSupport (rotation g) :=
    ((cg.fderiv_apply ℝ (1,0)).mul_left (f := fun z : Plane => -z.2)).add
      ((cg.fderiv_apply ℝ (0,1)).mul_left (f := fun z : Plane => z.1))
  have sr : Continuous (rotation g) := (continuous_snd.neg.mul (smoothPart sg (1,0)).continuous).add
    (continuous_fst.mul (smoothPart sg (0,1)).continuous)
  let Q : Set Plane := Ioo N (N+1) ×ˢ Ioo (0:ℝ) 1
  have op : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  have eq (z : Plane) (hz : z ∈ Q) : g z = z.2 := by
    have d : z+a ∈ closedBall (0:Plane) cutoff.rIn := by
      rw [mem_closedBall,dist_zero_right,Prod.norm_def]
      change max |z.1 + -N| |z.2+0| ≤ 2
      have := hz.1; have := hz.2
      exact max_le (abs_le.mpr ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩)
        (abs_le.mpr ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩)
    simp [g,move,test,cutoff.one_of_mem_closedBall d,a]
  have rv (z : Plane) (hz : z ∈ Q) : rotation g z = z.1 := by
    have he : g =ᶠ[𝓝 z] Prod.snd := Filter.mem_of_superset (op.mem_nhds hz) (fun y hy => eq y hy)
    unfold OMA.S_mo_215010.rotation dx dy partialD
    rw [he.fderiv_eq, (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).fderiv]
    simp
  have vol : volume Q = 1 := by
    rw [show (volume : Measure Plane) = volume.prod volume by rfl, Measure.prod_prod,
      Real.volume_Ioo,Real.volume_Ioo]
    norm_num
  have bound : eLpNorm (Q.indicator (fun _ => N)) 2 volume ≤ eLpNorm (rotation g) 2 volume := by
    apply eLpNorm_mono
    intro z
    by_cases hz : z ∈ Q
    · simp only [indicator_of_mem hz,rv z hz,Real.norm_eq_abs,abs_of_nonneg hn,
        abs_of_nonneg (hn.trans hz.1.1.le)]
      exact hz.1.1.le
    · simp [hz]
  rw [eLpNorm_indicator_const op.measurableSet (by norm_num) (by norm_num),vol,ENNReal.one_rpow,mul_one] at bound
  have b := ENNReal.toReal_mono (sr.memLp_of_hasCompactSupport (p := 2) cr).2.ne bound
  have b' : N ≤ ltwo (rotation g) := by simpa [ltwo,Real.norm_eq_abs,abs_of_nonneg hn] using b
  refine ⟨g,sg,cg,?_⟩
  have cs : C*sob2 g < N := by
    rw [show sob2 g = sob2 test from sobMove a sm]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  unfold sob1
  linarith [show 0 ≤ ltwo (dx (rotation g)) from ENNReal.toReal_nonneg,
    show 0 ≤ ltwo (dy (rotation g)) from ENNReal.toReal_nonneg]
end SobolevSpectrum
end

noncomputable section
namespace SobolevSpectrum
open OMA.S_mo_215010 Set Filter
open scoped Topology

theorem segCompact : IsCompact segment01 := isCompact_Icc.image Complex.continuous_ofReal

theorem segZero : (0:ℂ) ∈ segment01 := ⟨0,⟨le_rfl,zero_le_one⟩,by simp⟩

theorem spikeLim : Tendsto spike atTop (𝓝 0) := by
  have large : Tendsto (fun n : ℕ => weight (n+1)) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    exact (by exact_mod_cast Nat.le_succ n : (n:ℝ) ≤ ((n+1:ℕ):ℝ)).trans (weightBound _).1
  have lim : Tendsto (fun n : ℕ => (1:ℝ)/weight (n+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop large
  change Tendsto (fun n : ℕ => ((-(1/weight (n+1)) : ℝ):ℂ)) atTop (𝓝 0)
  simpa only [Function.comp_def,neg_zero,Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp lim.neg

theorem weightMono : StrictMono weight := by
  intro n m h
  have lt : (n:ℝ) < (m:ℝ) := by exact_mod_cast h
  unfold weight
  apply Real.sqrt_lt_sqrt (by positivity)
  nlinarith [mul_self_lt_mul_self (Nat.cast_nonneg (α := ℝ) n) lt]

theorem spikeInj : Function.Injective spike := by
  intro n m h
  have hm : StrictMono (fun k : ℕ => -(1/weight (k+1))) := by
    intro k j hj
    exact neg_lt_neg (one_div_lt_one_div_of_lt (weightBound _).2.2 (weightMono (Nat.succ_lt_succ hj)))
  exact hm.injective (Complex.ofReal_injective h)

theorem spikeNotSeg (n : ℕ) : spike n ∉ segment01 := by
  rintro ⟨t,ht,eq⟩
  have e : t = -(1/weight (n+1)) := Complex.ofReal_injective eq
  have := one_div_pos.mpr (weightBound (n+1)).2.2
  linarith [ht.1]

theorem withSpikesClosed {v : ℕ → ℂ} (lim : Tendsto v atTop (𝓝 0)) :
    IsClosed (segment01 ∪ range v) := by
  have eq : segment01 ∪ range v = segment01 ∪ insert 0 (range v) := by
    ext z
    simp only [mem_union,mem_insert_iff]
    constructor
    · rintro (h|h)
      exacts [Or.inl h,Or.inr (Or.inr h)]
    · rintro (h|rfl|h)
      exacts [Or.inl h,Or.inl segZero,Or.inr h]
  rw [eq]
  exact (segCompact.union lim.isCompact_insert_range).isClosed

def oneMode (n : ℕ) : Mode := ⟨n+1,1,by simp⟩

theorem oneEntry (n : ℕ) : flip (oneMode n)*symbol (oneMode n) = spike n :=
  phaseEntry _ rfl

theorem flipIn (i : Mode) : flip i * symbol i ∈ segment01 ∪ range spike := by
  by_cases h : i.order = 1
  · right
    rw [phaseEntry i h]
    cases he : i.degree with
    | zero => have v := i.valid; simp [he,h] at v
    | succ k => exact ⟨k,rfl⟩
  · left
    rw [flip,if_neg h,posDiag]
    exact ⟨_,⟨abs_nonneg _,ratioBound i⟩,rfl⟩

theorem segDense (p : Mode → ℂ) (h : ∀ t ht n, p (sample t ht n) = ((|ratio (sample t ht n)| : ℝ):ℂ)) :
    segment01 ⊆ closure (range p) := by
  rintro z ⟨t,ht,rfl⟩
  have lim := Complex.continuous_ofReal.continuousAt.tendsto.comp (sampled t ht)
  apply mem_closure_of_tendsto lim
  exact Eventually.of_forall fun n => ⟨sample t ht n, h t ht n⟩

theorem positiveClosure : closure (range fun i => phase i*symbol i) = segment01 := by
  apply Subset.antisymm
  · apply closure_minimal _ segCompact.isClosed
    rintro z ⟨i,rfl⟩
    exact ⟨_,⟨abs_nonneg _,ratioBound i⟩,(posDiag i).symm⟩
  · exact segDense _ (fun t ht n => posDiag _)

theorem flipClosure : closure (range fun i => flip i*symbol i) = segment01 ∪ range spike := by
  apply Subset.antisymm
  · apply closure_minimal _ (withSpikesClosed spikeLim)
    rintro z ⟨i,rfl⟩
    exact flipIn i
  · apply union_subset
    · apply segDense
      intro t ht n
      have ne : (sample t ht n).order ≠ 1 := by
        change -(⌊t*((n:ℝ)+1)⌋₊:ℤ) ≠ 1
        omega
      rw [flip,if_neg ne,posDiag]
    · rintro z ⟨n,rfl⟩
      exact subset_closure ⟨oneMode n,oneEntry n⟩

theorem punctured (n : ℕ) : ∃ K : Set ℂ, IsClosed K ∧ spike n ∉ K ∧
    segment01 ∪ range spike ⊆ {spike n} ∪ K := by
  let v (k : ℕ) : ℂ := if k = n then 0 else spike k
  have lim : Tendsto v atTop (𝓝 0) := spikeLim.congr' ((eventually_gt_atTop n).mono fun k hk => by simp [v,hk.ne'])
  refine ⟨_,withSpikesClosed lim,?_,?_⟩
  · rintro (h|⟨k,eq⟩)
    · exact spikeNotSeg n h
    · by_cases hk : k = n
      · have zero : (0:ℂ) = spike n := by simpa [v,hk] using eq
        exact spikeNotSeg n (zero ▸ segZero)
      · exact hk (spikeInj (by simpa [v,hk] using eq))
  · rintro z (h|⟨k,rfl⟩)
    · exact Or.inr (Or.inl h)
    · by_cases eq : k = n
      · exact Or.inl (by simp [eq])
      · exact Or.inr (Or.inr ⟨k,by simp [v,eq]⟩)

theorem component (n : ℕ) : connectedComponentIn (segment01 ∪ range spike) (spike n) = {spike n} := by
  let F := segment01 ∪ range spike
  have base := mem_connectedComponentIn (show spike n ∈ F from Or.inr (mem_range_self n))
  obtain ⟨K,closed,miss,cover⟩ := punctured n
  apply Subset.antisymm _ (singleton_subset_iff.mpr base)
  intro z hz
  by_contra outside
  have zK := (cover (connectedComponentIn_subset F _ hz)).resolve_left outside
  obtain ⟨w,_,hw,hwK⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_connectedComponentIn (F := F) (x := spike n)) _ _ isClosed_singleton closed
    ((connectedComponentIn_subset F _).trans cover) ⟨spike n,base,mem_singleton _⟩ ⟨z,hz,zK⟩
  exact miss ((mem_singleton_iff.mp hw) ▸ hwK)

theorem sphereResult : sphereAnswer := by
  refine ⟨harmonicDerivative,coeff,?_⟩
  let D := diag symbol 1 zero_le_one fun i => by
    simpa [symbol,Complex.norm_real,Real.norm_eq_abs] using ratioBound i
  let U := unitary phase phaseUnit
  let V := unitary flip flipUnit
  have composed (T : H →L[ℂ] H) (d : Mode → ℂ) (ht : ∀ x i, T x i = d i*x i) :
      spectrum ℂ (T.comp D) = closure (range fun i => d i*symbol i) := by
    apply spectral
    intro x i
    rw [ContinuousLinearMap.comp_apply,ht]
    change d i*(symbol i*x i) = _
    ring
  have pos := (composed U.toContinuousLinearEquiv.toContinuousLinearMap phase (fun _ _ => rfl)).trans positiveClosure
  have neg := (composed V.toContinuousLinearEquiv.toContinuousLinearMap flip (fun _ _ => rfl)).trans flipClosure
  exact ⟨D,U,V,fun _ _ => rfl,pos,neg,fun n => neg ▸ component n,spikeInj,composed⟩

end SobolevSpectrum
end

noncomputable section
namespace SobolevSpectrum
open OMA.S_mo_215010 Set

theorem geometry : angularGeometry := by
  intro θ φ
  dsimp only [spherePoint]
  refine ⟨?_,?_,?_⟩
  · nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq φ,
      congrArg (fun x : ℝ => Real.sin θ ^ 2*x) (Real.sin_sq_add_cos_sq φ)]
  · have a := (hasDerivAt_id (0:ℝ)).const_add φ
    have d := ((a.cos.const_mul (Real.sin θ))).prodMk
      ((a.sin.const_mul (Real.sin θ)).prodMk (hasDerivAt_const (0:ℝ) (Real.cos θ)))
    convert d using 1 <;> simp [spherePoint] <;> ring
  · intro t
    simp [← add_assoc,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem segConnected : IsConnected segment01 :=
  (isConnected_Icc (show (0:ℝ) ≤ 1 by norm_num)).image _ Complex.continuous_ofReal.continuousOn

theorem isolated (n : ℕ) : ∃ U : Set ℂ, IsOpen U ∧ spike n ∈ U ∧
    U ∩ (segment01 ∪ range spike) = {spike n} := by
  obtain ⟨K,hK,miss,cover⟩ := punctured n
  refine ⟨Kᶜ,hK.isOpen_compl,miss,Subset.antisymm ?_ ?_⟩
  · intro z hz
    exact (cover hz.2).resolve_right hz.1
  · exact singleton_subset_iff.mpr ⟨miss,Or.inr (mem_range_self n)⟩

end SobolevSpectrum
end

theorem OMA.solution : type_of% @OMA.S_mo_215010.main :=
  ⟨SobolevSpectrum.planeResult,SobolevSpectrum.sphereResult,SobolevSpectrum.geometry,
    SobolevSpectrum.segConnected,SobolevSpectrum.isolated⟩
