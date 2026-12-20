import OMAStatements.S_mo_338070
import Mathlib

namespace OMA.S_mo_338070

open unitInterval Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-!
The projection to the original space is continuous on any parametrized
family whose parameter space is locally connected. This includes paths
and squares and is enough both to project contractions and to construct
a deformation one loop at a time.
-/

private theorem sin_small (a b : ℝ) (hb : 0 < b) :
    ∃ t, 0 < t ∧ t < b ∧ Real.sin t⁻¹ = Real.sin a := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b⁻¹ - a) / (2 * Real.pi))
  have h : b⁻¹ < a + n * (2 * Real.pi) := by
    exact sub_lt_iff_lt_add'.mp ((div_lt_iff₀ (by positivity)).mp hn)
  have hpos := lt_trans (inv_pos.mpr hb) h
  refine ⟨_,inv_pos.mpr hpos,(inv_lt_comm₀ hpos hb).mpr h,?_⟩
  rw [inv_inv, Real.sin_add_nat_mul_two_pi]

theorem sin_zero_small (b : ℝ) (hb : 0 < b) :
    ∃ t, 0 < t ∧ t < b ∧ Real.sin t⁻¹ = 0 := by
  simpa only [Real.sin_zero] using sin_small 0 b hb

theorem sin_one_small (b : ℝ) (hb : 0 < b) :
    ∃ t, 0 < t ∧ t < b ∧ Real.sin t⁻¹ = 1 := by
  simpa only [Real.sin_pi_div_two] using sin_small (Real.pi / 2) b hb


/-- Parametrizing the height by exp identifies the upper graph with
the continuous injective image of a vector space of rank at least two.
The remaining foot points lie in the closure after finite deletion. -/
theorem no_cut [Nontrivial E] (X : Set E) (o : E) (A : Set (Thick E)) (hA : A.Finite) :
    IsConnected (Pad X o \ A) := by
  let g : E × ℝ → Thick E := fun p =>
    (p.1, Real.exp p.2, dist p.1 o * Real.sin (Real.exp p.2)⁻¹)
  have hg : Continuous g := by
    unfold g
    fun_prop (disch := intro x; exact Real.exp_ne_zero _)
  have hi : Function.Injective g := by
    intro p q h
    exact Prod.ext (congrArg (fun z : Thick E => z.1) h)
      (Real.exp_injective (congrArg (fun z : Thick E => z.2.1) h))
  have him : g '' Set.univ = Top o := by
    ext p
    constructor
    · rintro ⟨z, _, rfl⟩
      exact ⟨Real.exp_pos _, rfl⟩
    · rintro ⟨ht,hz⟩
      refine ⟨(p.1, Real.log p.2.1), Set.mem_univ _, ?_⟩
      simp [g, Real.exp_log ht, ← hz]
  have hr : 1 < Module.rank ℝ (E × ℝ) := by
    rw [rank_prod', Module.rank_self]
    refine Cardinal.one_lt_two.trans_le ?_
    rw [← one_add_one_eq_two]
    exact add_le_add (Cardinal.one_le_iff_pos.mpr rank_pos) le_rfl
  have hp : IsConnected (Set.univ \ g ⁻¹' A) := by
    rw [← Set.compl_eq_univ_sdiff]
    exact (hA.preimage hi.injOn).countable.isConnected_compl_of_one_lt_rank hr
  have hc := hp.image g hg.continuousOn
  rw [Set.image_sdiff_preimage, him] at hc
  apply hc.subset_closure
  · exact fun _ h => ⟨Or.inr h.1, h.2⟩
  rintro p ⟨hp,hn⟩
  apply closure_sdiff
  refine ⟨?_, by rwa [hA.isClosed.closure_eq]⟩
  rcases hp with ⟨x, _, rfl⟩ | h
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, ht, htε, hz⟩ := sin_zero_small ε hε
    refine ⟨(x,t,0), ⟨ht, by simp [hz]⟩, ?_⟩
    simp [foot, Prod.dist_eq, Real.dist_eq, abs_of_pos ht, hε, htε]
  · exact subset_closure h


-- The connected-component argument is adapted from no_crossing.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/proofs/mo-280806.lean#L244-L289 (via LTS Wiki)
omit [NormedSpace ℝ E] in
theorem open_zero {Y : Type} [TopologicalSpace Y] [LocallyConnectedSpace Y]
    {X : Set E} {o : E} {f : Y → Thick E} (hc : Continuous f) (hf : ∀ y, f y ∈ Pad X o) :
    IsOpen {y | (f y).2.1 = 0 ∧ (f y).1 ≠ o} := by
  rw [isOpen_iff_mem_nhds]
  rintro a ⟨ha, hne⟩
  let U := {b : Y | (f b).2.2 < dist (f b).1 o ∧ (f b).1 ≠ o}
  have hU : IsOpen U := (isOpen_lt hc.snd.snd (hc.fst.dist continuous_const)).inter
    (isOpen_ne_fun hc.fst continuous_const)
  have haU : a ∈ U := by
    refine ⟨?_, hne⟩
    rcases hf a with ⟨x, _, hx⟩ | h
    · have hz : (f a).2.2 = 0 := by rw [← hx]; rfl
      rw [hz]
      exact dist_pos.mpr hne
    · exact (h.1.ne' ha).elim
  apply Filter.mem_of_superset (connectedComponentIn_mem_nhds (hU.mem_nhds haU))
  intro b hb
  refine ⟨?_, (connectedComponentIn_subset U a hb).2⟩
  rcases hf b with ⟨x, _, hx⟩ | h
  · rw [← hx]
    rfl
  obtain ⟨t, ht, htb, hs⟩ := sin_one_small (f b).2.1 h.1
  have hmem : t ∈ Icc (f a).2.1 (f b).2.1 := ⟨ha.symm ▸ ht.le, htb.le⟩
  obtain ⟨c, hcU, hct⟩ := isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn haU) hb hc.snd.fst.continuousOn hmem
  change (f c).2.1 = t at hct
  rcases hf c with ⟨x, _, hx⟩ | htop
  · rw [← hx] at hct
    exact (ht.ne hct).elim
  · have hz := htop.2
    rw [hct, hs, mul_one] at hz
    exact ((connectedComponentIn_subset U a hcU).1.ne hz).elim

omit [NormedSpace ℝ E] in
theorem collapse_cont {Y : Type} [TopologicalSpace Y] [LocallyConnectedSpace Y]
    {X : Set E} {o : E} {f : Y → Thick E} (hc : Continuous f) (hf : ∀ y, f y ∈ Pad X o) :
    Continuous (fun y => collapse o (f y)) := by
  rw [continuous_def]
  intro s hs
  by_cases ho : o ∈ s
  · have heq : (fun y => collapse o (f y)) ⁻¹' s =
        (fun y => (f y).1) ⁻¹' s ∪ {y | (f y).2.1 ≠ 0} := by
      ext y
      by_cases hy : (f y).2.1 = 0 <;> simp [collapse, hy, ho]
    rw [heq]
    exact (hs.preimage hc.fst).union (isOpen_ne_fun hc.snd.fst continuous_const)
  · have heq : (fun y => collapse o (f y)) ⁻¹' s =
        (fun y => (f y).1) ⁻¹' s ∩ {y | (f y).2.1 = 0 ∧ (f y).1 ≠ o} := by
      ext y
      by_cases hy : (f y).2.1 = 0
      · have hn : (f y).1 ∈ s → (f y).1 ≠ o := fun h he => ho (he ▸ h)
        simpa [collapse, hy] using hn
      · simp [collapse, hy, ho]
    rw [heq]
    exact (hs.preimage hc.fst).inter (open_zero hc hf)


theorem lcI : LocallyConnectedSpace I :=
  (isQuotientMap_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).isCoinducing.locallyConnectedSpace

omit [NormedSpace ℝ E] in
/-- Removing the common point from a simple loop leaves all its other
values on the same side. -/
theorem one_side {X : Set E} {o : E} {f : I → Thick E}
    (hf : IsLoop (Pad X o) f) (hs : Simple f) :
    (∀ t, f t ∈ foot '' X) ∨ (∀ t, f t ∈ Wall o) := by
  obtain ⟨hc, hend, him⟩ := hf
  let _ : LocallyConnectedSpace I := lcI
  let A := {t : I | (f t).2.1 = 0 ∧ (f t).1 ≠ o}
  let B := {t : I | (f t).2.1 ≠ 0}
  have ha : IsOpen A := open_zero hc him
  have hb : IsOpen B := isOpen_ne_fun hc.snd.fst continuous_const
  have hd : Disjoint A B := Set.disjoint_left.mpr fun _ hu hv => hv hu.1
  have same {s : Set I} (hconn : IsPreconnected s) (havoid : ∀ t ∈ s, f t ≠ foot o)
      {u v : I} (hu : u ∈ s) (hv : v ∈ s) :
      (f u).2.1 = 0 ↔ (f v).2.1 = 0 := by
    have hsub : s ⊆ A ∪ B := by
      intro t ht
      rcases him t with ⟨x, _, hx⟩ | h
      · left
        change (f t).2.1 = 0 ∧ (f t).1 ≠ o
        rw [← hx]
        exact ⟨rfl, fun hxo => havoid t ht (hx.symm.trans (congrArg foot hxo))⟩
      · exact Or.inr h.1.ne'
    rcases hconn.subset_or_subset ha hb hd hsub with h|h
    · exact iff_of_true (h hu).1 (h hv).1
    · exact iff_of_false (h hu) (h hv)
  have agree {u v : I} (hu : f u ≠ foot o) (hv : f v ≠ foot o) :
      (f u).2.1 = 0 ↔ (f v).2.1 = 0 := by
    by_cases h0 : f 0 = foot o
    · have inside {t : I} (ht : f t ≠ foot o) : t ∈ Ioo (0 : I) 1 := by
        refine ⟨unitInterval.pos_iff_ne_zero.mpr ?_, unitInterval.lt_one_iff_ne_one.mpr ?_⟩
        · rintro rfl
          exact ht h0
        · rintro rfl
          exact ht (hend.symm.trans h0)
      apply same isPreconnected_Ioo _ (inside hu) (inside hv)
      intro t ht he
      exact ht.1.ne (hs ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩ (h0.trans he.symm))
    · have to_zero (t : I) (ht : f t ≠ foot o) :
          (f t).2.1 = 0 ↔ (f 0).2.1 = 0 := by
        by_cases h : ∀ z ∈ Icc (0 : I) t, f z ≠ foot o
        · exact same isPreconnected_Icc h (right_mem_Icc.mpr nonneg') (left_mem_Icc.mpr nonneg')
        push Not at h
        obtain ⟨z, hz, he⟩ := h
        have h1 : f 1 ≠ foot o := fun h => h0 (hend.trans h)
        have h' : ∀ w ∈ Icc t (1 : I), f w ≠ foot o := by
          intro w hw hw'
          have hw1 : w < 1 := unitInterval.lt_one_iff_ne_one.mpr
            (fun h => h1 ((congrArg f h).symm.trans hw'))
          have eq := hs ⟨hz.1, lt_of_le_of_lt (hz.2.trans hw.1) hw1⟩
            ⟨nonneg', hw1⟩ (he.trans hw'.symm)
          exact ht ((congrArg f (le_antisymm (hw.1.trans eq.ge) hz.2)).trans he)
        rw [hend]
        exact same isPreconnected_Icc h' (left_mem_Icc.mpr le_one') (right_mem_Icc.mpr le_one')
      exact (to_zero u hu).trans (to_zero v hv).symm
  by_cases hw : ∀ t, f t ∈ Wall o
  · exact Or.inr hw
  left
  push Not at hw
  obtain ⟨u, hu⟩ := hw
  have hu' : f u ≠ foot o := fun h => hu (Or.inl h)
  have hu0 : (f u).2.1 = 0 := by
    rcases him u with ⟨x, _, hx⟩ | h
    · rw [← hx]
      rfl
    · exact (hu (Or.inr h)).elim
  intro v
  rcases him v with h|h
  · exact h
  have hv : f v ≠ foot o := by
    intro he
    have hh : 0 < (f v).2.1 := h.1
    rw [he] at hh
    exact (lt_irrefl (0 : ℝ)) hh
  exact (h.1.ne' ((agree hu' hv).mp hu0)).elim

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem collapse_foot (o x : E) : collapse o (foot x) = x := by
  simp [collapse, foot]

omit [NormedSpace ℝ E] in
theorem collapse_mem {X : Set E} {o : E} (ho : o ∈ X) {p : Thick E} (hp : p ∈ Pad X o) :
    collapse o p ∈ X := by
  rcases hp with ⟨x,hx,rfl⟩ | hp
  · rwa [collapse_foot]
  · rw [collapse, if_neg (ne_of_gt hp.1)]
    exact ho


omit [NormedSpace ℝ E] in
theorem base_path {X : Set E} {o : E} (ho : o ∈ X) (hp : IsPathConnected (Pad X o)) :
    IsPathConnected X := by
  let _ : LocallyConnectedSpace I := lcI
  refine ⟨o, ho, ?_⟩
  intro x hx
  have hfoot : ∀ z ∈ X, foot z ∈ Pad X o := fun z hz => Or.inl ⟨z,hz,rfl⟩
  obtain ⟨p,hp'⟩ := hp.joinedIn (foot o) (hfoot o ho) (foot x) (hfoot x hx)
  let q : Path o x :=
    { toFun := fun t => collapse o (p t)
      continuous_toFun := collapse_cont p.continuous hp'
      source' := by simp [collapse_foot]
      target' := by simp [collapse_foot] }
  exact ⟨q, fun t => collapse_mem ho (hp' t)⟩


/-- First contract horizontally towards the axis, then move down the axis.
No sine term occurs in the ambient map, so the behavior at height zero is continuous. -/
theorem wall_deform (o : E) :
    ∃ D : I × Thick E → Thick E, Continuous D ∧
      (∀ s p, p ∈ Wall o → D (s,p) ∈ Wall o) ∧
      (∀ s, D (s,foot o) = foot o) ∧ (∀ p, D (0,p) = p) ∧ ∀ p, D (1,p) = foot o := by
  let a (s : I) := max (1 - 2 * (s : ℝ)) 0
  let b (s : I) := min (1 : ℝ) (2 - 2 * (s : ℝ))
  let D (p : I × Thick E) : Thick E :=
    (o + a p.1 • (p.2.1 - o), b p.1 * p.2.2.1, a p.1 * p.2.2.2)
  have df : ∀ s, D (s,foot o) = foot o := by intro s; simp [D, foot]
  refine ⟨D, by unfold D a b; fun_prop, ?_, df, ?_, ?_⟩
  · rintro s p (rfl | hp)
    · exact Or.inl (df s)
    rcases p with ⟨x,t,z⟩
    change 0 < t ∧ z = dist x o * Real.sin t⁻¹ at hp
    obtain ⟨ht,rfl⟩ := hp
    by_cases hs : (s : ℝ) ≤ 1/2
    · have ha : 0 ≤ a s := le_max_right _ _
      have hb : b s = 1 := min_eq_left (by linarith)
      have hd : dist (o + a s • (x - o)) o = a s * dist x o := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ha, dist_eq_norm]
      right
      simp only [Top, mem_ofPred_eq, D, hb, one_mul, hd]
      exact ⟨ht, (mul_assoc _ _ _).symm⟩
    · have ha : a s = 0 := max_eq_right (by linarith)
      have hb : 0 ≤ b s := le_min (by norm_num) (by linarith [s.property.2])
      rcases hb.eq_or_lt with he | he
      · left
        simp [D, foot, ha, ← he]
      · right
        simp [D, Top, ha, mul_pos he ht]
  · intro p
    norm_num [D, a, b, add_sub_cancel]
  · intro p
    norm_num [D, a, b, foot]

theorem wall_null {X : Set E} {o : E} (ho : o ∈ X) {f : I → Thick E}
    (hc : Continuous f) (hf : f 0 = f 1) (hw : ∀ t, f t ∈ Wall o) : Contracts (Pad X o) f := by
  obtain ⟨D,hD,hW,_,h0,h1⟩ := wall_deform o
  refine ⟨fun p => D (p.1,f p.2), by fun_prop, ?_, fun t => h0 (f t), ?_, ?_⟩
  · intro s t
    rcases hW s _ (hw t) with he | he
    · exact Or.inl ⟨o, ho, he.symm⟩
    · exact Or.inr he
  · intro s
    simp only [hf]
  · intro t
    exact (h1 _).trans (h1 _).symm

theorem pad_path {X : Set E} {o : E} (ho : o ∈ X) (hp : IsPathConnected X) :
    IsPathConnected (Pad X o) := by
  have hx : foot o ∈ foot '' X := ⟨o, ho, rfl⟩
  refine ⟨foot o, Or.inl hx, ?_⟩
  rintro y (hy | hy)
  · have hpc := hp.image (show Continuous (foot (E := E)) by unfold foot; fun_prop)
    exact (hpc.joinedIn _ hx _ hy).mono subset_union_left
  · obtain ⟨D,hD,hW,_,h0,h1⟩ := wall_deform o
    apply JoinedIn.symm
    refine ⟨⟨⟨fun s => D (s,y), by fun_prop⟩, h0 _, h1 _⟩, ?_⟩
    intro s
    rcases hW s y (Or.inr hy) with he | he
    · exact Or.inl ⟨o, ho, he.symm⟩
    · exact Or.inr he


/-- First deform to the second loop, then use its contraction. -/
theorem contracts_of_deform {V : Type} [TopologicalSpace V] {X : Set V} {f g : I → V}
    (H : I × I → V) (hc : Continuous H) (hX : ∀ s t, H (s,t) ∈ X)
    (hzero : ∀ t, H (0,t) = f t) (hloop : ∀ s, H (s,0) = H (s,1))
    (hone : ∀ t, H (1,t) = g t) (hg : Contracts X g) : Contracts X f := by
  obtain ⟨K, kc, kX, kzero, kloop, kone⟩ := hg
  let a : I → I := fun s => Set.projIcc 0 1 zero_le_one (2 * (s : ℝ))
  let b : I → I := fun s => Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1)
  have ac : Continuous a := by unfold a; fun_prop
  have bc : Continuous b := by unfold b; fun_prop
  refine ⟨fun p => if (p.1 : ℝ) ≤ 1/2 then H (a p.1,p.2) else K (b p.1,p.2),
    ?_, ?_, ?_, ?_, ?_⟩
  · refine continuous_if_le (by fun_prop) continuous_const
      (hc.comp (by fun_prop)).continuousOn
      (kc.comp (by fun_prop)).continuousOn ?_
    intro p hp
    have ha : a p.1 = 1 := by ext; norm_num [a, hp, Set.projIcc]
    have hb : b p.1 = 0 := by ext; norm_num [b, hp, Set.projIcc]
    simp only [ha, hb, hone, kzero]
  · intro s t
    dsimp only
    split_ifs
    · exact hX _ _
    · exact kX _ _
  · intro t
    have ha : a 0 = 0 := by ext; norm_num [a, Set.projIcc]
    norm_num [ha, hzero]
  · intro s
    dsimp only
    split_ifs
    · exact hloop _
    · exact kloop _
  · intro t
    have hb : b 1 = 1 := by ext; norm_num [b, Set.projIcc]
    norm_num [hb, kone]

omit [NormedSpace ℝ E] in
theorem foot_loop {X : Set E} {o : E} {f : I → E} (hf : IsLoop X f) :
    IsLoop (Pad X o) (foot ∘ f) := by
  have hfoot : Continuous (foot (E := E)) := by unfold foot; fun_prop
  exact ⟨hfoot.comp hf.1, congrArg foot hf.2.1, fun t => Or.inl ⟨f t,hf.2.2 t,rfl⟩⟩

omit [NormedSpace ℝ E] in
theorem foot_contract {X : Set E} {o : E} {f : I → E} (hf : Contracts X f) :
    Contracts (Pad X o) (foot ∘ f) := by
  obtain ⟨H,hc,hX,hz,hl,he⟩ := hf
  have hfoot : Continuous (foot (E := E)) := by unfold foot; fun_prop
  exact ⟨foot ∘ H,hfoot.comp hc,fun s t => Or.inl ⟨_,hX s t,rfl⟩,
    fun t => congrArg foot (hz t), fun s => congrArg foot (hl s),
    fun t => congrArg foot (he t)⟩

/-- Deform a loop on the positive-height part, keeping the feet fixed.
At the interface the only possible shared value is the fixed foot o. -/
theorem loop_iff {X : Set E} {o : E} (ho : o ∈ X) {f : I → Thick E} (hf : IsLoop (Pad X o) f) :
    IsLoop X (collapse o ∘ f) ∧ (Contracts (Pad X o) f ↔ Contracts X (collapse o ∘ f)) := by
  let _ : LocallyConnectedSpace I := lcI
  obtain ⟨hc,he,hX⟩ := hf
  refine ⟨⟨collapse_cont hc hX,congrArg (collapse o) he,fun t => collapse_mem ho (hX t)⟩,?_,?_⟩
  · rintro ⟨H,hH,hS,hz,hl,he'⟩
    exact ⟨collapse o ∘ H,collapse_cont hH (fun p => hS p.1 p.2),
      fun s t => collapse_mem ho (hS s t), fun t => congrArg (collapse o) (hz t),
      fun s => congrArg (collapse o) (hl s), fun t => congrArg (collapse o) (he' t)⟩
  intro h
  obtain ⟨D,hd,hW,hfix,hz,hone⟩ := wall_deform o
  let H : I × I → Thick E := fun p =>
    if (f p.2).2.1 = 0 then f p.2 else D (p.1,f p.2)
  refine contracts_of_deform H ?_ ?_ ?_ ?_ ?_ (foot_contract h)
  · have hfc : Continuous (fun p : I × I => f p.2) := hc.comp continuous_snd
    have hopen := open_zero hfc (fun p => hX p.2)
    have hclosed : IsClosed {p : I × I | (f p.2).2.1 = 0} :=
      isClosed_eq hfc.snd.fst continuous_const
    refine Continuous.if ?_ hfc (hd.comp (continuous_fst.prodMk hfc))
    intro p hp
    have ht : (f p.2).2.1 = 0 := by
      have := hp.1
      rwa [hclosed.closure_eq] at this
    have hx : (f p.2).1 = o := by
      by_contra hn
      exact hp.2 (interior_maximal (fun _ h' => h'.1) hopen ⟨ht,hn⟩)
    have heq : f p.2 = foot o := by
      rcases hX p.2 with ⟨x,_,hxp⟩ | htop
      · rw [← hxp] at hx ⊢
        exact congrArg foot hx
      · exact False.elim (htop.1.ne' ht)
    rw [heq, hfix]
  · intro s t
    change (if (f t).2.1 = 0 then f t else D (s,f t)) ∈ Pad X o
    split
    · exact hX t
    · next hne =>
      have hw : f t ∈ Wall o := by
        rcases hX t with ⟨x,_,hx⟩ | ht
        · exact False.elim (hne (congrArg (fun p : Thick E => p.2.1) hx.symm))
        · exact Or.inr ht
      rcases hW s (f t) hw with hbase | htop
      · exact Or.inl ⟨o,ho,hbase.symm⟩
      · exact Or.inr htop
  · intro t
    simp [H,hz]
  · intro s
    simp only [H,he]
  · intro t
    simp only [H,hone, Function.comp_apply, collapse]
    rcases hX t with ⟨x,_,hx⟩ | ht
    · rw [← hx]
      simp [foot]
    · simp only [if_neg ht.1.ne']

theorem essential_foot {X : Set E} {o : E} (ho : o ∈ X) {f : I → E}
    (hf : IsLoop X f) (hn : ¬ Contracts X f) : ¬ Contracts (Pad X o) (foot ∘ f) := by
  intro h
  have hpr := (loop_iff ho (foot_loop hf)).2.mp h
  have he : collapse o ∘ (foot ∘ f) = f := by
    funext t
    exact collapse_foot o _
  exact hn (he ▸ hpr)

theorem essential_iff {X : Set E} {o : E} (ho : o ∈ X) :
    Essential (Pad X o) ↔ Essential X := by
  constructor
  · rintro ⟨f,hf,hn⟩
    obtain ⟨hl,he⟩ := loop_iff ho hf
    exact ⟨_,hl,fun h => hn (he.mpr h)⟩
  · rintro ⟨f,hf,hn⟩
    exact ⟨_,foot_loop hf,essential_foot ho hf hn⟩

theorem simple_iff {X : Set E} {o : E} (ho : o ∈ X) :
    SimpleEssential (Pad X o) ↔ SimpleEssential X := by
  constructor
  · rintro ⟨f,hf,hs,hn⟩
    obtain ⟨hl,he⟩ := loop_iff ho hf
    rcases one_side hf hs with hbase | hw
    · have hfix (t : I) : foot (collapse o (f t)) = f t := by
        obtain ⟨x,_,hx⟩ := hbase t
        rw [← hx,collapse_foot]
      refine ⟨_,hl,?_,fun h => hn (he.mpr h)⟩
      intro s h₁ t h₂ hst
      exact hs h₁ h₂ ((hfix s).symm.trans ((congrArg foot hst).trans (hfix t)))
    · exact False.elim (hn (wall_null ho hf.1 hf.2.1 hw))
  · rintro ⟨f,hf,hs,hn⟩
    refine ⟨_,foot_loop hf,?_,essential_foot ho hf hn⟩
    intro s h₁ t h₂ hst
    exact hs h₁ h₂ (congrArg Prod.fst hst)

end OMA.S_mo_338070

open OMA.S_mo_338070

theorem OMA.solution : type_of% @OMA.S_mo_338070.main := by
  intro E _ _ _ X o ho
  refine ⟨no_cut X o, ⟨base_path ho, pad_path ho⟩, fun _ h => loop_iff ho h,
    essential_iff ho, simple_iff ho, ?_⟩
  exact and_congr (essential_iff ho) (not_congr (simple_iff ho))

