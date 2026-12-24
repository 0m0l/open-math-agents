import OMAStatements.S_mo_282111
import Mathlib
-- ID: mo-282111
-- UTC: 2026-12-22T14:43:39Z
-- SHA: 5d9a38e3336bfc4fe3fb350b3472c0fe72d38051
-- Model: GPT-6

open Set Topology Filter
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_282111.main := by
  classical
  obtain ⟨a, ha, ha'⟩ := exists_between (show (0 : unitInterval) < 1 from zero_lt_one)
  obtain ⟨b, hb, hb'⟩ := exists_between ha'
  let P : Set unitInterval := {0, 1, a, b}
  have pc : IsClosed P := (show P.Finite by simp [P]).isClosed
  obtain ⟨F, F0, F1, Fbd⟩ := exists_continuous_zero_one_of_isClosed
    (s := ({0, 1} : Set unitInterval)) (t := {a,b}) (by simp) (by simp)
    (by simp [disjoint_left, ha.ne, (ha.trans hb).ne, ha'.ne', hb'.ne'])
  let X : Set C(unitInterval, ℝ) := {h | (∀ x, h x ∈ Icc (0:ℝ) 1) ∧ ∀ x : P, h x = F x}
  have xc : IsClosed X := by
    change IsClosed ({h : C(unitInterval, ℝ) | ∀ x, h x ∈ Icc (0:ℝ) 1} ∩
      {h : C(unitInterval, ℝ) | ∀ x : P, h x = F x})
    simp only [ofPred_forall]
    exact (isClosed_iInter fun x => isClosed_Icc.preimage (continuous_eval_const x)).inter
      (isClosed_iInter fun x => isClosed_eq (continuous_eval_const x.val) continuous_const)
  let : CompleteSpace X := IsClosed.completeSpace_coe
  let : Nonempty X := ⟨⟨F, Fbd, fun _ => rfl⟩⟩
  -- Local convex perturbations preserve both the range and the four fixed values.
  have perturb (h : X) (r : ℝ) (hr : 0 < r) :
      ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ (A B : Set unitInterval), IsClosed A → IsClosed B →
      Disjoint A P → Disjoint A B → ∀ k : C(unitInterval, ℝ), (∀ x, k x ∈ Icc (0:ℝ) 1) →
      ∃ g : X, dist g h < r ∧ (∀ x ∈ A, g.val x = (1-d)*h.val x + d*k x) ∧
        ∀ x ∈ B, g.val x = h.val x := by
    obtain ⟨d, hd, hd'⟩ := exists_between (lt_min hr zero_lt_one)
    obtain ⟨dr, d1⟩ := lt_min_iff.mp hd'
    refine ⟨d,hd,d1,?_⟩
    intro A B Ac Bc AP AB k hk
    obtain ⟨w,w0,w1,wb⟩ := exists_continuous_zero_one_of_isClosed (pc.union Bc) Ac
      (disjoint_union_left.mpr ⟨AP.symm,AB.symm⟩)
    let g : C(unitInterval, ℝ) := ⟨fun x => (1-d*w x)*h.val x + d*w x*k x, by fun_prop⟩
    have dw (x : unitInterval) : 0 ≤ d*w x ∧ d*w x ≤ d :=
      ⟨mul_nonneg hd.le (wb x).1, mul_le_of_le_one_right hd.le (wb x).2⟩
    have gz (x : unitInterval) (hx : x ∈ P ∪ B) : g x = h.val x := by
      have hw : w x = 0 := w0 hx
      simp [g, hw]
    have gm : g ∈ X := by
      refine ⟨fun x => ?_, fun x => (gz _ (.inl x.property)).trans (h.property.2 x)⟩
      have u := sub_nonneg.mpr ((dw x).2.trans d1.le)
      change (1-d*w x)*h.val x + d*w x*k x ∈ Icc (0:ℝ) 1
      exact ⟨add_nonneg (mul_nonneg u (h.property.1 x).1) (mul_nonneg (dw x).1 (hk x).1),
        (add_le_add (mul_le_of_le_one_right u (h.property.1 x).2)
          (mul_le_of_le_one_right (dw x).1 (hk x).2)).trans (by linarith)⟩
    refine ⟨⟨g,gm⟩, ?_, ?_, fun x hx => gz x (.inr hx)⟩
    · change dist g h.val < r
      apply lt_of_le_of_lt _ dr
      refine (ContinuousMap.dist_le hd.le).mpr fun x => ?_
      rw [Real.dist_eq]
      change |(1-d*w x)*h.val x + d*w x*k x - h.val x| ≤ d
      rw [show (1-d*w x)*h.val x + d*w x*k x - h.val x = d*w x*(k x-h.val x) by ring,
        abs_mul, abs_of_nonneg (dw x).1]
      apply le_trans _ (dw x).2
      apply mul_le_of_le_one_right (dw x).1
      exact abs_le.mpr ⟨by linarith [(hk x).1,(h.property.1 x).2],
        by linarith [(hk x).2,(h.property.1 x).1]⟩
    · intro x hx
      have hw : w x = 1 := w1 hx
      simp [g, hw]
  obtain ⟨D, Dc, Dd⟩ := TopologicalSpace.exists_countable_dense unitInterval
  let : Countable D := Dc.to_subtype
  let J := {p : D × D // p.1.val < p.2.val ∧ Disjoint (Icc p.1.val p.2.val) P}
  let K (j : J) := Icc j.val.1.val j.val.2.val
  have kn (j : J) : (K j).Nonempty := nonempty_Icc.mpr j.property.1.le
  have kc (j : J) : IsCompact (K j) := isCompact_Icc
  choose m mm mx using fun (j : J) (h : X) =>
    (kc j).exists_isMaxOn (kn j) h.val.continuous.continuousOn
  let M (j : J) (h : X) := h.val (m j h)
  have mle (j : J) (h g : X) : M j h - M j g ≤ dist h g := by
    have z : g.val (m j h) ≤ M j g := mx j g (mm j h)
    have w := ContinuousMap.dist_apply_le_dist (f := h.val) (g := g.val) (m j h)
    rw [Real.dist_eq] at w
    exact (sub_le_sub_left z _).trans ((le_abs_self _).trans w)
  have mc (j : J) : Continuous (M j) := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro h g
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
    exact ⟨mle j h g, (mle j g h).trans_eq (dist_comm _ _)⟩
  -- Separate the maxima on every pair of disjoint test intervals.
  let L := {p : J × J // Disjoint (K p.1) (K p.2)}
  let S (p : L) : Set X := {h | M p.val.1 h ≠ M p.val.2 h}
  have so (p : L) : IsOpen (S p) := isOpen_ne_fun (mc _) (mc _)
  have sd (p : L) : Dense (S p) := by
    rcases p with ⟨⟨i,j⟩, hij⟩
    apply Metric.dense_iff.mpr
    intro h r hr
    by_cases eq : M i h = M j h
    · obtain ⟨d,hd,d1,pert⟩ := perturb h r hr
      have ex : ∃ c ∈ Icc (0:ℝ) 1, c ≠ M i h := by
        by_cases e : (0:ℝ) = M i h
        · exact ⟨1, right_mem_Icc.mpr zero_le_one, by rw [← e]; exact one_ne_zero⟩
        · exact ⟨0, left_mem_Icc.mpr zero_le_one, e⟩
      obtain ⟨c,hc,cn⟩ := ex
      obtain ⟨g,gr,gi,gj⟩ := pert (K i) (K j) isClosed_Icc isClosed_Icc
        i.property.2 hij (ContinuousMap.const unitInterval c) (fun _ => hc)
      refine ⟨g,gr,?_⟩
      change M i g ≠ M j g
      have je : M j g = M j h := by
        apply le_antisymm
        · exact (gj _ (mm j g)).trans_le (mx j h (mm j g))
        · exact (gj _ (mm j h)).symm.trans_le (mx j g (mm j h))
      have ie : M i g = (1-d)*M i h + d*c := by
        apply le_antisymm
        · exact (gi _ (mm i g)).trans_le (add_le_add (mul_le_mul_of_nonneg_left (mx i h (mm i g)) (sub_nonneg.mpr d1.le)) le_rfl)
        · exact (gi _ (mm i h)).symm.trans_le (mx i g (mm i h))
      rw [je, ← eq, ie]
      intro e
      exact cn (sub_eq_zero.mp ((mul_eq_zero.mp
        (show d * (c - M i h) = 0 by linarith)).resolve_left hd.ne'))
    · exact ⟨h, Metric.mem_ball_self hr, eq⟩
  -- Force a rise followed by a fall inside each test interval.
  let V (j : J) : Set X := {h | ∃ x y z : unitInterval, x ∈ K j ∧ z ∈ K j ∧ x < y ∧ y < z ∧
    h.val x < h.val y ∧ h.val z < h.val y}
  have vo (j : J) : IsOpen (V j) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro h ⟨x,y,z,hx,hz,xy,yz,u,v⟩
    have ev (t : unitInterval) : Continuous (fun g : X => g.val t) :=
      (continuous_eval_const t).comp continuous_subtype_val
    filter_upwards [(isOpen_lt (ev x) (ev y)).mem_nhds u,
      (isOpen_lt (ev z) (ev y)).mem_nhds v] with g gx gz
    exact ⟨x,y,z,hx,hz,xy,yz,gx,gz⟩
  have vd (j : J) : Dense (V j) := by
    apply Metric.dense_iff.mpr
    intro h r hr
    obtain ⟨d,hd,d1,pert⟩ := perturb h r hr
    obtain ⟨y,ly,yr⟩ := exists_between j.property.1
    have n : {x : unitInterval | (1-d)*h.val x < (1-d)*h.val y + d} ∩ K j ∈ 𝓝 y := by
      exact inter_mem ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (lt_add_of_pos_right _ hd)) (Icc_mem_nhds ly yr)
    obtain ⟨l,u,⟨lt,tu⟩,sub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨_,ly⟩ ⟨_,yr⟩).mp n
    obtain ⟨x,lx,xy⟩ := exists_between lt
    obtain ⟨z,yz,zu⟩ := exists_between tu
    obtain ⟨wx,hx⟩ := sub (show x ∈ Ioo l u from ⟨lx,xy.trans tu⟩)
    obtain ⟨wz,hz⟩ := sub (show z ∈ Ioo l u from ⟨lt.trans yz,zu⟩)
    obtain ⟨k,k0,k1,kb⟩ := exists_continuous_zero_one_of_isClosed
      (s := ({x,z} : Set unitInterval)) (t := {y}) (by simp) (by simp)
      (by simp [disjoint_left,xy.ne,yz.ne'])
    obtain ⟨g,gr,gi,_⟩ := pert (K j) ∅ isClosed_Icc isClosed_empty j.property.2
      (by simp) k kb
    have kx : k x = 0 := k0 (by simp)
    have kz : k z = 0 := k0 (by simp)
    have ky : k y = 1 := k1 (by simp)
    refine ⟨g,gr,x,y,z,hx,hz,xy,yz,?_⟩
    rw [gi x hx, gi y ⟨ly.le,yr.le⟩, gi z hz, kx, ky, kz, mul_zero, mul_one, add_zero, add_zero]
    exact ⟨wx,wz⟩
  have dense : Dense (⋂ i : L ⊕ J, Sum.elim S V i) :=
    dense_iInter_of_isOpen (by rintro (p|j); exact so p; exact vo j)
      (by rintro (p|j); exact sd p; exact vd j)
  obtain ⟨h,hh⟩ := dense.nonempty
  have sep (i j : J) (e : Disjoint (K i) (K j)) : M i h ≠ M j h :=
    mem_iInter.mp hh (.inl ⟨(i,j),e⟩)
  have peak (j : J) : h ∈ V j := mem_iInter.mp hh (.inr j)
  -- A maximum strictly above both endpoint values can be recorded on a
  -- closed subinterval whose endpoints belong to the countable dense set.
  have record (q : C(unitInterval,unitInterval)) (inj : Function.Injective q) (r s t : unitInterval)
      (ht : t ∈ uIcc r s) (avoid : Disjoint (q '' uIcc r s) P)
      (low : h.val (q r) < h.val (q t)) (high : h.val (q s) < h.val (q t))
      (best : ∀ w ∈ uIcc r s, h.val (q w) ≤ h.val (q t)) :
      ∃ j : J, K j ⊆ q '' uIcc r s ∧ M j h = h.val (q t) := by
    have rt : r ≠ t := fun e => low.ne (by rw [e])
    have st : s ≠ t := fun e => high.ne (by rw [e])
    have nr : q r ∉ uIcc (q t) (q s) := by
      intro e
      obtain ⟨w,hw,ew⟩ := intermediate_value_uIcc q.continuous.continuousOn e
      obtain rfl := inj ew
      rw [mem_uIcc] at ht hw
      rcases ht with ht|ht <;> rcases hw with hw|hw <;> order
    have ns : q s ∉ uIcc (q r) (q t) := by
      intro e
      obtain ⟨w,hw,ew⟩ := intermediate_value_uIcc q.continuous.continuousOn e
      obtain rfl := inj ew
      rw [mem_uIcc] at ht hw
      rcases ht with ht|ht <;> rcases hw with hw|hw <;> order
    have mid : q r < q t ∧ q t < q s ∨ q s < q t ∧ q t < q r := by
      rw [mem_uIcc] at nr ns
      rcases le_total (q r) (q s) with e|e
      · exact .inl ⟨lt_of_not_ge (fun w => nr (.inl ⟨w,e⟩)),
          lt_of_not_ge (fun w => ns (.inl ⟨e,w⟩))⟩
      · exact .inr ⟨lt_of_not_ge (fun w => ns (.inr ⟨w,e⟩)),
          lt_of_not_ge (fun w => nr (.inr ⟨e,w⟩))⟩
    have ex : ∃ l u, l < q t ∧ q t < u ∧ Icc l u ⊆ q '' uIcc r s := by
      have sub := intermediate_value_uIcc (a := r) (b := s) q.continuous.continuousOn
      rcases mid with ⟨w,v⟩|⟨w,v⟩
      · exact ⟨_,_,w,v,Icc_subset_uIcc.trans sub⟩
      · rw [uIcc_comm] at sub
        exact ⟨_,_,w,v,Icc_subset_uIcc.trans sub⟩
    obtain ⟨l,u,lt,tu,sub⟩ := ex
    obtain ⟨x,xd,lx,xt⟩ := Dd.exists_between lt
    obtain ⟨y,yd,ty,yu⟩ := Dd.exists_between tu
    have xy := (Icc_subset_Icc lx.le yu.le).trans sub
    let j : J := ⟨(⟨x,xd⟩,⟨y,yd⟩),xt.trans ty,avoid.mono_left xy⟩
    refine ⟨j,xy,le_antisymm ?_ (mx j h (show q t ∈ K j from ⟨xt.le,ty.le⟩))⟩
    obtain ⟨w,hw,ew⟩ := xy (mm j h)
    exact (congrArg h.val ew).symm.trans_le (best w hw)
  -- Embed the real-valued path in the diagonal of the plane.
  let curve : C(unitInterval, EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun t => WithLp.toLp 2 (fun _ => h.val t), by fun_prop⟩
  refine ⟨curve, ?_, ?_⟩
  · intro t
    have h0 : h.val 0 = 0 := (h.property.2 ⟨0, by simp [P]⟩).trans (F0 (by simp))
    have h1 : h.val 1 = 0 := (h.property.2 ⟨1, by simp [P]⟩).trans (F0 (by simp))
    have ha1 : h.val a = 1 := (h.property.2 ⟨a, by simp [P]⟩).trans (F1 (by simp))
    have hb1 : h.val b = 1 := (h.property.2 ⟨b, by simp [P]⟩).trans (F1 (by simp))
    obtain ⟨x,hx,ex⟩ := intermediate_value_Icc ha.le h.val.continuous.continuousOn
      (show h.val t ∈ Icc (h.val 0) (h.val a) by rw [h0,ha1]; exact h.property.1 t)
    obtain ⟨y,hy,ey⟩ := intermediate_value_Icc' hb'.le h.val.continuous.continuousOn
      (show h.val t ∈ Icc (h.val 1) (h.val b) by rw [h1,hb1]; exact h.property.1 t)
    by_cases e : x = t
    · exact ⟨y, (e ▸ (hx.2.trans_lt (hb.trans_le hy.1)).ne' : y ≠ t),
        PiLp.ext (fun _ => ey)⟩
    · exact ⟨x,e,PiLp.ext (fun _ => ex)⟩
  -- A disagreement gives disjoint images of a small time interval.
  · intro f g fi gi same
    have eq (t : unitInterval) : h.val (f t) = h.val (g t) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (same t)
    apply ContinuousMap.ext
    intro t
    by_contra ne
    obtain ⟨U,W,uo,wo,fu,gw,uw⟩ := t2_separation ne
    let B := (f ⁻¹' P) ∪ (g ⁻¹' P)
    have pf : P.Finite := by simp [P]
    have bf : B.Finite := (pf.preimage fi.injOn).union (pf.preimage gi.injOn)
    have op := (uo.preimage f.continuous).inter (wo.preimage g.continuous)
    obtain ⟨l,u,lu,sub⟩ := op.exists_Ioo_subset ⟨t,fu,gw⟩
    obtain ⟨v,w,vw,vsub⟩ := (isOpen_Ioo.sdiff bf.isClosed).exists_Ioo_subset
      ((Ioo_infinite lu).sdiff bf).nonempty
    obtain ⟨p,vp,pw⟩ := exists_between vw
    obtain ⟨q,pq,qw⟩ := exists_between pw
    have inside := (Icc_subset_Ioo vp qw).trans vsub
    have fa : Disjoint (f '' Icc p q) P := by
      rw [disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ e
      exact (inside hx).2 (.inl e)
    have ga : Disjoint (g '' Icc p q) P := by
      rw [disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ e
      exact (inside hx).2 (.inr e)
    have fg : Disjoint (f '' Icc p q) (g '' Icc p q) := by
      apply uw.mono
      · rintro _ ⟨x,hx,rfl⟩
        exact (sub (inside hx).1).1
      · rintro _ ⟨x,hx,rfl⟩
        exact (sub (inside hx).1).2
    have ex : ∃ i : J, K i ⊆ f '' Icc p q := by
      have vv := intermediate_value_uIcc (a := p) (b := q) f.continuous.continuousOn
      rw [uIcc_of_le pq.le] at vv
      have e : ∃ c d, c < d ∧ Icc c d ⊆ f '' Icc p q := by
        rcases lt_or_gt_of_ne (fi.ne pq.ne) with e|e
        · exact ⟨_,_,e,Icc_subset_uIcc.trans vv⟩
        · rw [uIcc_comm] at vv
          exact ⟨_,_,e,Icc_subset_uIcc.trans vv⟩
      obtain ⟨c,d,cd,cs⟩ := e
      obtain ⟨x,xd,cx,xd'⟩ := Dd.exists_between cd
      obtain ⟨y,yd,xy,yd'⟩ := Dd.exists_between xd'
      have ss := (Icc_subset_Icc cx.le yd'.le).trans cs
      exact ⟨⟨(⟨x,xd⟩,⟨y,yd⟩),xy,fa.mono_left ss⟩,ss⟩
    obtain ⟨i,ii⟩ := ex
    obtain ⟨x,y,z,hx,hz,xy,yz,exy,ezy⟩ := peak i
    obtain ⟨r,hr,rfl⟩ := ii hx
    obtain ⟨s,hs,rfl⟩ := ii hz
    obtain ⟨k,hk,ek⟩ := intermediate_value_uIcc f.continuous.continuousOn
      (show y ∈ uIcc (f r) (f s) from mem_uIcc.mpr (.inl ⟨xy.le,yz.le⟩))
    obtain ⟨m',hm',best⟩ := isCompact_uIcc.exists_isMaxOn
      (show (uIcc r s).Nonempty from ⟨k,hk⟩)
      (h.val.continuous.comp f.continuous).continuousOn
    have top : h.val y ≤ h.val (f m') := ek ▸ (show h.val (f k) ≤ h.val (f m') from best hk)
    have low := exy.trans_le top
    have high := ezy.trans_le top
    have fs := image_mono (f := ⇑f) (uIcc_subset_Icc hr hs)
    have gs := image_mono (f := ⇑g) (uIcc_subset_Icc hr hs)
    obtain ⟨i',si,ei⟩ := record f fi r s m' hm' (fa.mono_left fs) low high
      (fun _ hw => best hw)
    obtain ⟨j,sj,ej⟩ := record g gi r s m' hm' (ga.mono_left gs)
      (by rw [← eq, ← eq]; exact low) (by rw [← eq, ← eq]; exact high)
      (by intro w hw; rw [← eq, ← eq]; exact best hw)
    exact sep i' j (fg.mono (si.trans fs) (sj.trans gs)) (ei.trans ((eq m').trans ej.symm))
