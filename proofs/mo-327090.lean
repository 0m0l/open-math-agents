import OMAStatements.S_mo_327090
noncomputable section
namespace RadialOrbits
open OMA.S_mo_327090 Set Filter Metric Real
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem derivative (x : E) (t : ℝ) : HasDerivAt (fun s => radial s x) (-radial t x) t := by
  have H := ((hasDerivAt_id t).neg.exp).smul_const x
  simpa [radial] using H

theorem unique (u : ℝ → E) (a b : ℝ) (_ab : a ≤ b) (h : ContinuousOn u (Icc a b))
    (du : ∀ t ∈ Ico a b, HasDerivWithinAt u (-u t) (Ici t) t) :
    ∀ t ∈ Icc a b, u t = radial (t-a) (u a) := by
  have d (t : ℝ) : HasDerivAt (fun s => radial (s-a) (u a)) (-radial (t-a) (u a)) t := by
    simpa [Function.comp_def] using (derivative (u a) (t-a)).scomp t ((hasDerivAt_id t).sub_const a)
  exact ODE_solution_unique (v := fun _ y => -y) (fun _ => LipschitzWith.id.neg)
    h du ((continuous_iff_continuousAt.mpr fun t => (d t).continuousAt).continuousOn)
    (fun t _ => (d t).hasDerivWithinAt) (by simp [radial])

theorem time_iff {U : Set E} (hz : 0 ∉ U) (x : E) :
    x ∈ approaching U ↔ ∀ t : ℝ, 0 ≤ t → radial t x ∈ U := by
  constructor
  · intro hx t ht
    have nonzero : x ≠ 0 := fun h => hz (h ▸ hx.1)
    have pos : 0 < exp (-t) * ‖x‖ := mul_pos (exp_pos _) (norm_pos_iff.mpr nonzero)
    obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx.2 _ pos
    obtain ⟨s,rfl,good⟩ := hy
    rw [dist_zero_left,radial,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at hd
    have lt : exp (-s) < exp (-t) := lt_of_mul_lt_mul_right hd (norm_nonneg _)
    have ts : t < s := neg_lt_neg_iff.mp (exp_lt_exp.mp lt)
    exact good t (by rw [uIcc_of_le (ht.trans ts.le)]; exact ⟨ht,ts.le⟩)
  · intro h
    refine ⟨by simpa [radial] using h 0 le_rfl,?_⟩
    have limit : Tendsto (fun t => radial t x) atTop (𝓝 0) := by
      simpa only [radial,zero_smul] using (tendsto_exp_neg_atTop_nhds_zero.smul_const x)
    apply mem_closure_of_tendsto limit
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    refine ⟨t,rfl,fun s hs => h s ?_⟩
    exact (uIcc_of_le ht ▸ hs).1

theorem scale_iff {U : Set E} (hz : 0 ∉ U) (x : E) :
    x ∈ approaching U ↔ ∀ r ∈ Ioc (0:ℝ) 1, r • x ∈ U := by
  rw [time_iff hz]
  constructor
  · intro H r hr
    simpa [radial,exp_log hr.1] using H (-log r) (neg_nonneg.mpr (log_nonpos hr.1.le hr.2))
  · intro H t ht
    exact H (exp (-t)) ⟨exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩

theorem gdelta {U : Set E} (hz : 0 ∉ U) (op : IsOpen U) : IsGδ (approaching U) := by
  let S := fun n : ℕ => {x : E | ∀ t ∈ Icc (0:ℝ) n, radial t x ∈ U}
  have eq : approaching U = ⋂ n,S n := by
    ext x
    rw [time_iff hz,mem_iInter]
    exact ⟨fun h n t ht => h t ht.1,fun h t ht => h ⌈t⌉₊ t ⟨ht,Nat.le_ceil t⟩⟩
  rw [eq]
  apply IsGδ.iInter
  intro n
  apply IsOpen.isGδ
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let A : Set (ℝ × E) := (fun z => radial z.1 z.2) ⁻¹' U
  have C : Continuous (fun z : ℝ × E => radial z.1 z.2) := by unfold radial; fun_prop
  have sub : Icc (0:ℝ) n ×ˢ {x} ⊆ A := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    simp only [mem_singleton_iff] at hy
    exact hy ▸ hx t ht
  obtain ⟨V,W,_,ow,KV,xW,prod⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton (op.preimage C) sub
  exact mem_of_superset (ow.mem_nhds (xW (mem_singleton x))) (fun y hy t ht => prod (show (t,y) ∈ V ×ˢ W from ⟨KV ht,hy⟩))

theorem convexCase {U : Set E} (hz : 0 ∉ U) (op : IsOpen U) (c : Convex ℝ U)
    (cl : 0 ∈ closure U) : approaching U = U := by
  ext x
  refine ⟨fun h => h.1,fun hx => (scale_iff hz x).mpr ?_⟩
  intro r hr
  have inside : x ∈ interior U := op.interior_eq.symm ▸ hx
  have H := c.combo_closure_interior_mem_interior cl inside (sub_nonneg.mpr hr.2) hr.1 (by ring : 1-r+r=1)
  simpa only [smul_zero,zero_add,op.interior_eq] using H

theorem radialResult : radialFacts := by
  intro V _ _
  exact ⟨analyticOnNhd_id.neg,derivative,unique,fun _ hz => ⟨scale_iff hz,gdelta hz,convexCase hz⟩⟩

end RadialOrbits
end

noncomputable section
namespace RadialOrbits
open OMA.S_mo_327090 Set Filter Metric
open scoped Topology

theorem general : generalStructure := by
  intro X _ U p D φ ou od hc
  let V := fun n : ℕ => ⋃ t,D t ∩ φ t ⁻¹' ball p ((1/2:ℝ)^(n+1))
  have o (n : ℕ) : IsOpen (V n) := isOpen_iUnion (fun t => (hc t).isOpen_inter_preimage (od t) isOpen_ball)
  have eq : {x | x ∈ U ∧ p ∈ closure (orbitImage D φ x)} = U ∩ ⋂ n,V n := by
    ext x
    refine and_congr_right (fun _ => ?_)
    rw [Metric.mem_closure_iff,mem_iInter]
    constructor
    · intro H n
      obtain ⟨_,⟨t,ht,rfl⟩,hd⟩ := H ((1/2:ℝ)^(n+1)) (by positivity)
      exact mem_iUnion.mpr ⟨t,ht,by simpa only [mem_preimage,mem_ball,dist_comm] using hd⟩
    · intro H ε he
      obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (by norm_num : (1/2:ℝ) < 1)
      obtain ⟨t,ht,hm⟩ := mem_iUnion.mp (H n)
      refine ⟨φ t x,⟨t,ht,rfl⟩,lt_of_lt_of_le ?_ hn.le⟩
      change dist (φ t x) p < (1/2:ℝ)^(n+1) at hm
      rw [dist_comm]
      exact hm.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n))
  rw [eq]
  exact ou.isGδ.inter (.iInter_of_isOpen o)

end RadialOrbits
end

noncomputable section
namespace RadialOrbits
open OMA.S_mo_327090 Real Set Filter Metric
open scoped Topology

theorem small (q : ℕ → ℝ) (n : ℕ) : 0 < factor q n ∧ factor q n < 1 := by
  have powlt := pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1) (Nat.succ_ne_zero n)
  change (1/2:ℝ)^(n+1) < 1 at powlt
  unfold factor
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (powlt.trans_le (le_add_of_nonneg_right (abs_nonneg _)))⟩

theorem shrink (q : ℕ → ℝ) : Tendsto (obstacle q) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hl : Tendsto (fun n : ℕ => (1/2:ℝ)^n*(1/2)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_const (1/2:ℝ)
  apply squeeze_zero (fun _ => norm_nonneg _) _ hl
  intro n
  rw [obstacle,norm_smul,Real.norm_eq_abs,abs_of_pos (small q n).1]
  have h : ‖line (q n)‖ ≤ 1+|q n| := by
    rw [line,Prod.norm_mk,norm_one,Real.norm_eq_abs]
    exact max_le (by linarith [abs_nonneg (q n)]) (by linarith)
  calc factor q n * ‖line (q n)‖ ≤ factor q n * (1+|q n|) := mul_le_mul_of_nonneg_left h (small q n).1.le
       _ = _ := by unfold factor; rw [div_mul_cancel₀ _ (by positivity),pow_succ]

theorem punctured (q : ℕ → ℝ) : (0:Plane) ∉ domain q := by simp [domain]

theorem sliceDomain (q : ℕ → ℝ) (a : ℝ) : line a ∈ domain q := by
  rintro (z|⟨n,h⟩)
  · have := congrArg Prod.fst z
    norm_num [line] at this
  · have eq := congrArg Prod.fst h
    change factor q n * 1 = 1 at eq
    linarith [(small q n).2]

theorem exactSlice (q : ℕ → ℝ) : line ⁻¹' approaching (domain q) = (range q)ᶜ := by
  ext a
  change line a ∈ approaching (domain q) ↔ a ∉ range q
  rw [scale_iff (punctured q)]
  constructor
  · rintro H ⟨n,rfl⟩
    exact H (factor q n) ⟨(small q n).1,(small q n).2.le⟩ (Or.inr (mem_range_self n))
  · intro hn r hr
    rintro (h|⟨n,h⟩)
    · have eq := congrArg Prod.fst h
      change r*1 = 0 at eq
      linarith [hr.1]
    · have eq := congrArg Prod.fst h
      change factor q n * 1 = r*1 at eq
      have eq' := congrArg Prod.snd h
      change factor q n * q n = r*a at eq'
      have same : factor q n = r := by linarith
      rw [same] at eq'
      exact hn ⟨n,mul_left_cancel₀ hr.1.ne' eq'⟩

theorem construction : realization := by
  intro q
  have C := (Set.countable_range (obstacle q)).insert (0:Plane)
  have openU : IsOpen (domain q) := (shrink q).isCompact_insert_range.isClosed.isOpen_compl
  refine ⟨openU, C.isPathConnected_compl_of_one_lt_rank ?_,?_,shrink q,sliceDomain q,exactSlice q⟩
  · apply Module.one_lt_rank_of_one_lt_finrank
    norm_num [Plane,Module.finrank_prod]
  · have dense : Dense (domain q) := C.dense_compl ℝ
    rw [frontier,openU.interior_eq,dense.closure_eq]
    exact ⟨mem_univ _,punctured q⟩

end RadialOrbits
end

noncomputable section
namespace RadialOrbits
open OMA.S_mo_327090 Real Set Filter Metric
open scoped Topology

theorem bad : irregularity := by
  obtain ⟨e,he⟩ := exists_surjective_nat ℚ
  let q := fun n => (e n : ℝ)
  have eq : line ⁻¹' approaching (domain q) = {x | Irrational x} := by
    rw [exactSlice]
    change (range q)ᶜ = (range ((↑) : ℚ → ℝ))ᶜ
    have H : range q = range ((↑) : ℚ → ℝ) := by
      exact he.range_comp ((↑) : ℚ → ℝ)
    rw [H]
  refine ⟨q,eq,?_⟩
  intro a b ab
  rw [eq]
  rintro ⟨k,S,cv,hS⟩
  have inside (i : Fin k) (x : ℝ) (hx : x ∈ S i) : Irrational x := by
    have h : x ∈ ⋃ i,S i := mem_iUnion.mpr ⟨i,hx⟩
    rw [← hS] at h
    exact h.2
  have smallSet (i : Fin k) : (S i).Subsingleton := by
    have noLt {x y : ℝ} (hx : x ∈ S i) (hy : y ∈ S i) (hxy : x < y) : False := by
      obtain ⟨r,hxr,hry⟩ := exists_rat_btwn hxy
      exact inside i r ((cv i).ordConnected.out hx hy ⟨hxr.le,hry.le⟩) (mem_range_self r)
    intro x hx y hy
    exact le_antisymm (le_of_not_gt (noLt hy hx)) (le_of_not_gt (noLt hx hy))
  have fin : (Ioo a b ∩ {x | Irrational x}).Finite := hS ▸ Set.finite_iUnion (fun i => (smallSet i).finite)
  obtain ⟨r,ar,rb⟩ := exists_rat_btwn ab
  have mem := dense_irrational.open_subset_closure_inter (isOpen_Ioo (a := a) (b := b)) (show (r:ℝ) ∈ Ioo a b from ⟨ar,rb⟩)
  rw [fin.isClosed.closure_eq] at mem
  exact mem.2 (mem_range_self r)

end RadialOrbits
end

noncomputable section
namespace RadialOrbits
open OMA.S_mo_327090 Real Set Filter Metric
open scoped Topology

def level (n : ℕ) : ℝ := (1/2:ℝ)^(n+1)
def gate (O : ℕ → Set ℝ) (n : ℕ) : Set Space :=
  {z | z.1 ≠ level n ∨ z.2.2 ≠ 0 ∨ z.2.1/level n ∈ O n}
def room (O : ℕ → Set ℝ) : Set Space := {z | 0 < z.1 ∧ ∀ n,z ∈ gate O n}

theorem levelPos (n : ℕ) : 0 < level n := by unfold level; positivity
theorem levelSmall (n : ℕ) : level n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
theorem levelLim : Tendsto level atTop (𝓝 0) := by
  have H := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (1/2:ℝ)
  change Tendsto (fun n : ℕ => (1/2:ℝ)^(n+1)) atTop (𝓝 0)
  simpa only [level,pow_succ,zero_mul] using H

theorem roomOpen {O : ℕ → Set ℝ} (hO : ∀ n, IsOpen (O n)) : IsOpen (room O) := by
  have gateOpen (n : ℕ) : IsOpen (gate O n) :=
    (isOpen_ne_fun continuous_fst continuous_const).union
      ((isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const).union
        ((hO n).preimage ((continuous_fst.comp continuous_snd).div_const _)))
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp (levelLim.eventually_lt_const (half_pos hx.1))
  let V : Set Space := {z | x.1/2 < z.1} ∩ ⋂ i : Fin N, gate O i
  have op : IsOpen V := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_iInter_of_finite (fun i : Fin N => gateOpen i))
  have mem : x ∈ V := ⟨half_lt_self hx.1,mem_iInter.mpr fun i => hx.2 i⟩
  apply mem_of_superset (op.mem_nhds mem)
  intro z hz
  refine ⟨(half_pos hx.1).trans hz.1,fun n => ?_⟩
  by_cases hn : n < N
  · exact mem_iInter.mp hz.2 (⟨n,hn⟩ : Fin N)
  · exact Or.inl ((hN n (by omega)).trans hz.1).ne'

theorem free {O : ℕ → Set ℝ} {x : Space} (hx : 0 < x.1) (hz : x.2.2 ≠ 0) : x ∈ room O :=
  ⟨hx,fun _ => Or.inr (Or.inl hz)⟩

theorem front {O : ℕ → Set ℝ} {x : Space} (hx : 1 ≤ x.1) : x ∈ room O :=
  ⟨zero_lt_one.trans_le hx,fun n => Or.inl ((levelSmall n).trans_le hx).ne'⟩

theorem joined {O : ℕ → Set ℝ} {x : Space} (hx : x ∈ room O) {s : ℝ}
    (hs : s ≠ 0) (sign : 0 ≤ x.2.2*s) : JoinedIn (room O) x (2,0,s) := by
  apply JoinedIn.of_segment_subset
  rintro _ ⟨a,b,ha,hb,ab,rfl⟩
  rcases hb.eq_or_lt with h|h
  · subst b
    simp only [add_zero] at ab
    simpa [ab] using hx
  · apply free
    · change 0 < a*x.1 + b*2
      positivity [(hx.1)]
    · change a*x.2.2+b*s ≠ 0
      intro eq
      have pos : 0 < b*(s*s) := mul_pos h (mul_self_pos.mpr hs)
      have nonneg := mul_nonneg ha sign
      nlinarith [congrArg (fun y : ℝ => y*s) eq]

theorem connected (O : ℕ → Set ℝ) : IsPathConnected (room O) := by
  refine ⟨(2,0,1),front (by norm_num),?_⟩
  intro x hx
  by_cases h : 0 ≤ x.2.2
  · exact (joined hx (s := 1) (by norm_num) (by simpa only [mul_one] using h)).symm
  · have j := joined hx (s := -1) (by norm_num) (by simp; linarith)
    have bridge : JoinedIn (room O) ((2,0,1):Space) (2,0,-1) := by
      apply JoinedIn.of_segment_subset
      rintro _ ⟨a,b,ha,hb,ab,rfl⟩
      apply front
      change 1 ≤ a*2+b*2
      linarith
    exact bridge.trans j.symm

theorem sharp : sharpness := by
  intro A hA
  obtain ⟨O,hO,rfl⟩ := hA.eq_iInter_nat
  have op := roomOpen hO
  have out : (0:Space) ∉ room O := fun h => (lt_irrefl 0) h.1
  refine ⟨room O,op,connected O,?_,fun a => front (by rfl),?_⟩
  · rw [frontier,op.interior_eq]
    refine ⟨?_,out⟩
    let x : Space := (1,0,1)
    have lim : Tendsto (fun n => level n • x) atTop (𝓝 0) := by
      simpa only [zero_smul] using levelLim.smul_const x
    apply mem_closure_of_tendsto lim
    exact Eventually.of_forall fun n => free (by change 0 < level n*1; simpa using levelPos n)
      (by change level n*1 ≠ 0; simpa using (levelPos n).ne')
  · ext a
    change sectionLine a ∈ approaching (room O) ↔ _
    rw [scale_iff out,mem_iInter]
    constructor
    · intro H n
      have hn := (H (level n) ⟨levelPos n,(levelSmall n).le⟩).2 n
      change level n*1 ≠ level n ∨ level n*0 ≠ 0 ∨ (level n*a)/level n ∈ O n at hn
      simpa [(levelPos n).ne'] using hn
    · intro h r hr
      refine ⟨by change 0 < r*1; simpa using hr.1,fun n => ?_⟩
      by_cases eq : r = level n
      · right; right
        change r*a/level n ∈ O n
        simpa [eq,(levelPos n).ne'] using h n
      · left; change r*1 ≠ level n; simpa using eq

end RadialOrbits
end

theorem OMA.solution : type_of% @OMA.S_mo_327090.main :=
  ⟨RadialOrbits.general,RadialOrbits.sharp,RadialOrbits.radialResult,RadialOrbits.construction,RadialOrbits.bad⟩
