import OMAStatements.S_mo_471674

namespace OMA.S_mo_471674
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma lin_orth {r v : E} (h : orth r v) (a b : ℝ) : |a| * ‖r‖ ≤ ‖a•r+b•v‖ := by
  by_cases ha : a=0
  · simp [ha]
  have he : a•(r+(b/a)•v)=a•r+b•v := by rw [smul_add,smul_smul,show a*(b/a)=b by field_simp]
  rw [←he,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

private lemma ortho_of_best {x v : E} {V : Submodule ℝ E} (h : best V x v) : orth (x-v) v := by
  intro t
  have hl := h.2 ((1-t)•v) (V.smul_mem _ h.1)
  convert hl using 2; module

private lemma every_of_pairs {C : ℝ} (h : ∀ r v : E, orth r v → ‖v‖≤C*‖r+v‖) : everyBound E C := by
  intro V x v hv
  simpa using h (x-v) v (ortho_of_best hv)

private lemma some_pairs {C : ℝ} (h : someBound E C) {r v : E} (hv : orth r v) : ‖v‖ ≤ C*‖r+v‖ := by
  by_cases hr : r=0
  · subst r
    obtain ⟨y,hy,hh⟩ := h ⊤ v
    have he := hy.2 v (Submodule.mem_top : v∈(⊤ : Submodule ℝ E))
    have hzero : v-y=0 := norm_eq_zero.mp (le_antisymm (by simpa using he) (norm_nonneg _))
    simpa [sub_eq_zero.mp hzero] using hh
  have hstep (s : ℝ) (hs : 0<s) (hs₁ : s<1) : ‖v+s•r‖≤C*‖r+v‖ := by
    let w:=v+s•r
    obtain ⟨y,hy,hh⟩ := h (Submodule.span ℝ {w}) (r+v)
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hy.1
    have hcmp := hy.2 w (Submodule.mem_span_singleton_self w)
    rw [←ht] at hcmp hh
    have he : r+v-t•w=(1-s*t)•r+(1-t)•v := by dsimp [w];module
    have hf : r+v-w=(1-s)•r := by dsimp [w];module
    rw [he,hf,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hs₁)] at hcmp
    have hscalar : |1-s*t| ≤ 1-s := (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hr)).mp ((lin_orth hv _ _).trans hcmp)
    have hlin := (le_abs_self (1-s*t)).trans hscalar
    have ht' : 1≤t := by
      by_contra! hnot
      nlinarith [mul_pos hs (sub_pos.mpr hnot)]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤t)] at hh
    exact (le_mul_of_one_le_left (norm_nonneg w) ht').trans hh
  have hlim : Continuous (fun s : ℝ => ‖v+s•r‖) := by fun_prop
  have hnear : ∀ᶠ s : ℝ in 𝓝[>] 0, ‖v+s•r‖≤C*‖r+v‖ := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with s hs ht using hstep s hs ht
  simpa using le_of_tendsto_of_tendsto (hlim.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hnear

private lemma some_iff_every [FiniteDimensional ℝ E] (C : ℝ) : someBound E C ↔ everyBound E C := by
  refine ⟨fun h => every_of_pairs (fun _ _ => some_pairs h),?_⟩
  intro h V x
  obtain ⟨v,hv,he⟩ := V.closed_of_finiteDimensional.exists_infDist_eq_dist ⟨0,V.zero_mem⟩ x
  have hb : best V x v := ⟨hv,fun w hw => by simpa only [←dist_eq_norm,←he] using (Metric.infDist_le_dist_of_mem hw (x:=x))⟩
  exact ⟨v,hb,h V x v hb⟩


private lemma unit_square {x y : E} (hx : ‖x‖=1) (hy : ‖y‖=1) (hs : ‖x+y‖=2) (hd : ‖x-y‖=2) : hasSquare E := by
  obtain ⟨f,hf,hf'⟩ := exists_dual_vector'' ℝ (x+y)
  obtain ⟨g,hg,hg'⟩ := exists_dual_vector'' ℝ (x-y)
  have bounded (f : StrongDual ℝ E) (hf : ‖f‖≤1) (z : E) : |f z|≤‖z‖ :=
    (f.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg z) hf)
  rw [map_add,hs] at hf'
  rw [map_sub,hd] at hg'
  change f x+f y=(2:ℝ) at hf'
  change g x-g y=(2:ℝ) at hg'
  have hfx : f x=1 := by linarith [(le_abs_self (f y)).trans (bounded f hf y),(le_abs_self (f x)).trans (bounded f hf x)]
  have hfy : f y=1 := by linarith
  have hgx : g x=1 := by linarith [(neg_le_abs (g y)).trans (bounded g hg y),(le_abs_self (g x)).trans (bounded g hg x)]
  have hgy : g y= -1 := by linarith
  refine ⟨x,y,fun a b => le_antisymm ?_ ?_⟩
  · simpa [norm_smul,Real.norm_eq_abs,hx,hy] using norm_add_le (a•x) (b•y)
  · have hfz := bounded f hf (a•x+b•y)
    have hgz := bounded g hg (a•x+b•y)
    simp [hfx,hfy,hgx,hgy] at hfz hgz
    have hfpos := (abs_le.mp hfz).2
    have hfneg := (abs_le.mp hfz).1
    have hgpos := (abs_le.mp hgz).2
    have hgneg := (abs_le.mp hgz).1
    rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
    · rw [abs_of_nonneg ha,abs_of_nonneg hb];linarith
    · rw [abs_of_nonneg ha,abs_of_nonpos hb];linarith
    · rw [abs_of_nonpos ha,abs_of_nonneg hb];linarith
    · rw [abs_of_nonpos ha,abs_of_nonpos hb];linarith


private lemma square_lower (hs : hasSquare E) {C : ℝ} (h : someBound E C) : 2≤C := by
  obtain ⟨x,y,hxy⟩:=hs
  have hx : ‖x‖=1 := by simpa using hxy 1 0
  have hy : ‖y‖=1 := by simpa using hxy 0 1
  have hp : ‖x+y‖=2 := by simpa [one_add_one_eq_two] using hxy 1 1
  have ho : orth (-y) (x+y) := by
    intro t
    rw [norm_neg,hy,show -y+t•(x+y)=t•x+(t-1)•y by module,hxy]
    linarith [le_abs_self t,neg_le_abs (t-1)]
  have hl := some_pairs h ho
  rwa [show -y+(x+y)=x by abel,hp,hx,mul_one] at hl


private lemma scale_orth {r v : E} (h : orth r v) (s : ℝ) : orth (s•r) (s•v) := by
  intro t
  rw [smul_comm t s v,←smul_add,norm_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (h t) (norm_nonneg s)

private lemma endpoint [FiniteDimensional ℝ E] (hbad : ∀ C : ℝ,C<2 → ¬someBound E C) : hasSquare E := by
  let K : Set (E×E) := {z | ‖z.1+z.2‖≤1 ∧ orth z.1 z.2}
  have hnorm (r v : E) (h : orth r v) : ‖r‖≤‖r+v‖ := by simpa using h 1
  have hvnorm (r v : E) : ‖v‖ ≤ ‖r+v‖+‖r‖ := by simpa using norm_sub_le (r+v) r
  have hclosed : IsClosed K := by
    change IsClosed ({z : E×E | ‖z.1+z.2‖≤1} ∩ {z : E×E | ∀ t : ℝ, ‖z.1‖≤‖z.1+t•z.2‖})
    refine (isClosed_le (by fun_prop) continuous_const).inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun t => isClosed_le (by fun_prop) (by fun_prop)
  have hcompact : IsCompact K := by
    apply ((isCompact_closedBall (0:E) 1).prod (isCompact_closedBall (0:E) 2)).of_isClosed_subset hclosed
    rintro ⟨r,v⟩ ⟨hb,ho⟩
    have hr := hnorm r v ho
    have hv := hvnorm r v
    change ‖r+v‖ ≤ 1 at hb
    simpa [Metric.mem_closedBall] using (show ‖r‖≤1 ∧ ‖v‖≤2 by constructor <;> linarith)
  have zeroK : (0,0) ∈ K := by simp [K,orth]
  obtain ⟨z,hz,hm⟩:=hcompact.exists_isMaxOn ⟨_,zeroK⟩ (f:=fun z => ‖z.2‖) (by fun_prop)
  obtain ⟨r,v⟩:=z
  obtain ⟨hz,ho⟩:=hz
  change ‖r+v‖≤1 at hz
  change orth r v at ho
  have hr := hnorm r v ho
  have hv := hvnorm r v
  have hfull : ‖v‖=2 := by
    apply le_antisymm (by linarith)
    by_contra! hc
    apply hbad ‖v‖ hc ((some_iff_every _).mpr (every_of_pairs ?_))
    intro R V hRV
    by_cases hn : ‖R+V‖=0
    · rw [hn,mul_zero]
      linarith [hnorm R V hRV,hvnorm R V]
    have hnpos := lt_of_le_of_ne (norm_nonneg (R+V)) (Ne.symm hn)
    let t := (‖R+V‖)⁻¹
    have ht : 0≤t := inv_nonneg.mpr (norm_nonneg _)
    have hmem : (t•R,t•V)∈K := by
      refine ⟨?_,scale_orth hRV t⟩
      change ‖t•R+t•V‖≤1
      rw [←smul_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
      exact (inv_mul_cancel₀ hn).le
    have hle := hm hmem
    change ‖t•V‖≤‖v‖ at hle
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at hle
    exact (div_le_iff₀ hnpos).mp (by simpa [t,div_eq_inv_mul] using hle)
  have hr1 : ‖r‖=1 := by linarith
  have hx1 : ‖r+v‖=1 := by linarith
  apply unit_square (x:=r+v) (y:=-r) hx1 (by simpa using hr1) (by simpa using hfull)
  apply le_antisymm
  · simpa [hx1,hr1,one_add_one_eq_two] using norm_sub_le (r+v) (-r)
  · have he := lin_orth ho 2 1
    rw [one_smul,abs_of_pos (by norm_num : (0:ℝ)<2),hr1,mul_one] at he
    rwa [show r+v-(-r)=(2:ℝ)•r+v by module]

private lemma norm_one [FiniteDimensional ℝ E] : someBound E 1 ↔ ∀ r v : E, orth r v → orth v r := by
  constructor
  · intro h r v hv t
    have ht : orth (t•r) v := by
      intro s
      simpa only [norm_smul,Real.norm_eq_abs] using lin_orth hv t s
    simpa [add_comm] using some_pairs h ht
  · intro h
    apply (some_iff_every _).mpr (every_of_pairs ?_)
    intro r v hr
    simpa [add_comm] using h r v hr 1

end OMA.S_mo_471674
open OMA.S_mo_471674

theorem OMA.solution : type_of% @OMA.S_mo_471674.main := by
  intro E _ _ _
  refine ⟨some_iff_every,norm_one,(some_iff_every _).mpr (every_of_pairs ?_),⟨endpoint,?_⟩⟩
  · intro r v hr
    have h₁ : ‖r‖≤‖r+v‖ := by simpa using hr 1
    have h₂ : ‖v‖≤‖r+v‖+‖r‖ := by simpa using norm_sub_le (r+v) r
    linarith
  · intro h C hc hb
    exact hc.not_ge (square_lower h hb)
