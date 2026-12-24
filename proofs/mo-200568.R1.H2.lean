import OMAReductions.R_mo_200568_R1

/-!
# Five crossings for two commuting interval maps

Let A and D be the first and last gaps between the five marked points.
We propagate the extrema of the product on A and D through both orders
of composition. These extrema force a common fixed point using just the
signs on A, D and the two exterior intervals. The bound on the number
of fixed points of the product is unnecessary.
-/

open Set
namespace FiveCrossingRanges

private theorem cover {f : ℝ → ℝ} {a b y z : ℝ} (cf : ContinuousOn f (Icc a b))
    (hy : y ∈ f '' Icc a b) (hz : z ∈ f '' Icc a b) : Icc y z ⊆ f '' Icc a b := by
  obtain ⟨i, hi, rfl⟩ := hy
  obtain ⟨j, hj, rfl⟩ := hz
  exact isPreconnected_Icc.intermediate_value hi hj cf

/-- The sign of the product on the two outside landmark gaps confines
the corresponding factor images to the middle two gaps. -/
private theorem barriers {a b c d e : ℝ} {f g : ℝ → ℝ}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc d e))
    (fa : f a = c) (fb : f b = d) (fd : f d = b)
    (gb : g b = d) (gd : g d = b) (ge : g e = c)
    (left : ∀ t ∈ Icc a b, g (f t) ≤ t) (right : ∀ t ∈ Icc d e, t ≤ f (g t)) :
    f '' Icc a b ⊆ Icc b d ∧ g '' Icc d e ⊆ Icc b d := by
  have bd := bc.trans cd
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    constructor
    · by_contra! lt
      obtain ⟨t,ht,eq⟩ := isPreconnected_Icc.intermediate_value hx (left_mem_Icc.mpr ab.le) cf
        (show b ∈ Icc (f x) (f a) by rw [fa]; exact ⟨lt.le,bc.le⟩)
      have h := left t ht
      rw [eq,gb] at h
      exact bd.not_ge (h.trans ht.2)
    · by_contra! lt
      have xb : x < b := lt_of_le_of_ne hx.2 (by rintro rfl; exact lt.ne fb.symm)
      have sub : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
      obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hx.1 (cf.mono sub)
        (show d ∈ Icc (f a) (f x) by rw [fa]; exact ⟨cd.le,lt.le⟩)
      have h := left t (sub ht)
      rw [eq,gd] at h
      exact xb.not_ge (h.trans ht.2)
  · rintro _ ⟨x,hx,rfl⟩
    constructor
    · by_contra! lt
      have dx : d < x := lt_of_le_of_ne hx.1 (by rintro rfl; exact lt.ne gd)
      have sub : Icc x e ⊆ Icc d e := Icc_subset_Icc hx.1 le_rfl
      obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hx.2 (cg.mono sub)
        (show b ∈ Icc (g x) (g e) by rw [ge]; exact ⟨lt.le,bc.le⟩)
      have h := right t (sub ht)
      rw [eq,fb] at h
      exact dx.not_ge (ht.1.trans h)
    · by_contra! lt
      obtain ⟨t,ht,eq⟩ := isPreconnected_Icc.intermediate_value (right_mem_Icc.mpr de.le) hx cg
        (show d ∈ Icc (g e) (g x) by rw [ge]; exact ⟨cd.le,lt.le⟩)
      have h := right t ht
      rw [eq,fd] at h
      exact bd.not_ge (ht.1.trans h)

/-- Extremize the product on the two outer gaps. Transporting the
whole images through the two factorizations forces long exterior ranges. -/
private theorem ranges {l r a b c d e : ℝ} {f g : ℝ → ℝ}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (la : l ≤ a) (er : e ≤ r)
    (cf : ContinuousOn f (Icc l r)) (cg : ContinuousOn g (Icc l r))
    (mf : MapsTo f (Icc l r) (Icc l r)) (mg : MapsTo g (Icc l r) (Icc l r))
    (comm : ∀ t ∈ Icc l r, f (g t) = g (f t))
    (fa : f a = c) (fb : f b = d) (fc : f c = e) (fd : f d = b) (fe : f e = a)
    (ga : g a = e) (gb : g b = d) (gc : g c = a) (gd : g d = b) (ge : g e = c)
    (left : ∀ t ∈ Icc a b, f (g t) ≤ t) (right : ∀ t ∈ Icc d e, t ≤ f (g t)) :
    ∃ u v, l ≤ u ∧ u ≤ a ∧ e ≤ v ∧ v ≤ r ∧
      (fun t => f (g t)) '' Icc a b = Icc u b ∧
      (fun t => f (g t)) '' Icc d e = Icc d v ∧
      f '' Icc d e ⊆ Icc u b ∧ g '' Icc a b ⊆ Icc d v ∧
      Icc u c ⊆ f '' Icc u a ∧ Icc c v ⊆ g '' Icc e v := by
  have bd := bc.trans cd
  have lb := la.trans ab.le
  have lc := lb.trans bc.le
  have ld := lc.trans cd.le
  have dr := de.le.trans er
  have cr := cd.le.trans dr
  have br := bc.le.trans cr
  have A : Icc a b ⊆ Icc l r := Icc_subset_Icc la br
  have B : Icc b c ⊆ Icc l r := Icc_subset_Icc lb cr
  have C : Icc c d ⊆ Icc l r := Icc_subset_Icc lc dr
  have D : Icc d e ⊆ Icc l r := Icc_subset_Icc ld er
  have aA := left_mem_Icc.mpr ab.le
  have bA := right_mem_Icc.mpr ab.le
  have dD := left_mem_Icc.mpr de.le
  have eD := right_mem_Icc.mpr de.le
  obtain ⟨fA,gD⟩ := barriers ab bc cd de (cf.mono A) (cg.mono D) fa fb fd gb gd ge
    (fun t ht => (comm t (A ht)).symm.trans_le (left t ht)) right
  let h := fun t => f (g t)
  have ch : ContinuousOn h (Icc l r) := cf.comp cg mg
  have alt (x : ℝ) (hx : x ∈ Icc l r) : h x = g (f x) := comm x hx
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a,aA⟩ (ch.mono A)
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨e,eD⟩ (ch.mono D)
  let u := h s
  let v := h t
  have lu : l ≤ u := (mf (mg (A hs))).1
  have vr : v ≤ r := (mf (mg (D ht))).2
  have ua : u ≤ a := (hmin aA).trans (left a aA)
  have ev : e ≤ v := (right e eD).trans (hmax eD)
  have hA : h '' Icc a b = Icc u b := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨hmin hx,(left x hx).trans hx.2⟩
    · exact cover (ch.mono A) ⟨s,hs,rfl⟩ ⟨b,bA,by simp only [h,gb,fd]⟩
  have hD : h '' Icc d e = Icc d v := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨hx.1.trans (right x hx),hmax hx⟩
    · exact cover (ch.mono D) ⟨d,dD,by simp only [h,gd,fb]⟩ ⟨t,ht,rfl⟩
  have gC : g '' Icc c d ⊆ Icc u b := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := cover (cf.mono A) ⟨a,aA,fa⟩ ⟨b,bA,fb⟩ hy
    rw [← hA]
    exact ⟨x,hx,alt x (A hx)⟩
  have fB : f '' Icc b c ⊆ Icc d v := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := cover (cg.mono D) ⟨d,dD,gd⟩ ⟨e,eD,ge⟩ hy
    rw [← hD]
    exact ⟨x,hx,rfl⟩
  refine ⟨u,v,lu,ua,ev,vr,hA,hD,?_,?_,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := cover (cg.mono A) ⟨b,bA,gb⟩ ⟨a,aA,ga⟩ hy
    rw [← hA]
    exact ⟨x,hx,rfl⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := cover (cf.mono D) ⟨e,eD,fe⟩ ⟨d,dD,fd⟩ hy
    rw [← hD]
    exact ⟨x,hx,alt x (D hx)⟩
  · have hfs := fA (mem_image_of_mem f hs)
    obtain ⟨z,hz,heq⟩ := cover (cf.mono C) ⟨d,right_mem_Icc.mpr cd.le,fd⟩
      ⟨c,left_mem_Icc.mpr cd.le,fc⟩ (show f s ∈ Icc b e from ⟨hfs.1,hfs.2.trans de.le⟩)
    have hu : f (g z) = u := (comm z (C hz)).trans ((congrArg g heq).trans (alt s (A hs)).symm)
    have gz := gC (mem_image_of_mem g hz)
    have low : g z ≤ a := by
      by_contra! high
      have hle := (fA (mem_image_of_mem f (show g z ∈ Icc a b from ⟨high.le,gz.2⟩))).1
      exact ab.not_ge (hle.trans (hu.trans_le ua))
    exact cover (cf.mono (Icc_subset_Icc lu (ab.le.trans br)))
      ⟨g z,⟨gz.1,low⟩,hu⟩ ⟨a,right_mem_Icc.mpr ua,fa⟩
  · have hgt := gD (mem_image_of_mem g ht)
    obtain ⟨z,hz,heq⟩ := cover (cg.mono B) ⟨c,right_mem_Icc.mpr bc.le,gc⟩
      ⟨b,left_mem_Icc.mpr bc.le,gb⟩ (show g t ∈ Icc a d from ⟨ab.le.trans hgt.1,hgt.2⟩)
    have hv : g (f z) = v := (comm z (B hz)).symm.trans (congrArg f heq)
    have fz := fB (mem_image_of_mem f hz)
    have high : e ≤ f z := by
      by_contra! low
      have hle := (gD (mem_image_of_mem g (show f z ∈ Icc d e from ⟨fz.1,low.le⟩))).2
      exact de.not_ge (ev.trans (hv.symm.trans_le hle))
    exact cover (cg.mono (Icc_subset_Icc (ld.trans de.le) vr))
      ⟨e,left_mem_Icc.mpr ev,ge⟩ ⟨f z,⟨high,fz.2⟩,hv⟩

private theorem finish_ranges {l r a b c d e u v : ℝ} {f g : ℝ → ℝ}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (lu : l ≤ u) (ua : u ≤ a) (ev : e ≤ v) (vr : v ≤ r)
    (cf : ContinuousOn f (Icc l r)) (cg : ContinuousOn g (Icc l r))
    (comm : ∀ t ∈ Icc l r, f (g t) = g (f t))
    (fa : f a = c) (ga : g a = e)
    (fe : f e = a) (ge : g e = c)
    (pos : ∀ t ∈ Icc l a, t ≤ f (g t)) (neg : ∀ t ∈ Icc e r, f (g t) ≤ t)
    (hA : (fun t => f (g t)) '' Icc a b = Icc u b)
    (hD : (fun t => f (g t)) '' Icc d e = Icc d v)
    (fD : f '' Icc d e ⊆ Icc u b) (gA : g '' Icc a b ⊆ Icc d v)
    (fP : Icc u c ⊆ f '' Icc u a) (gQ : Icc c v ⊆ g '' Icc e v) :
    ∃ t ∈ Icc l r, f t = t ∧ g t = t := by
  have ac := ab.trans bc
  have bd := bc.trans cd
  have ce := cd.trans de
  have ad := ac.trans cd
  have be := bd.trans de
  have ae := ad.trans de
  have er := ev.trans vr
  have la := lu.trans ua
  have ar := ae.le.trans er
  have ub := ua.trans_lt ab
  have dv := de.trans_le ev
  have ud := ua.trans_lt ad
  have bv := be.trans_le ev
  have subA : Icc a b ⊆ Icc l r := Icc_subset_Icc la (be.le.trans er)
  have subD : Icc d e ⊆ Icc l r := Icc_subset_Icc (la.trans ad.le) er
  have subP : Icc u a ⊆ Icc l r := Icc_subset_Icc lu ar
  have subQ : Icc e v ⊆ Icc l r := Icc_subset_Icc (la.trans ae.le) vr
  -- If g also reaches the lower extremum on the left, the sign there
  -- forces the whole transition from f = u to f = y to occur at u.
  have left (y : ℝ) (hy : y ∈ Icc u a) (gy : g y = u) :
      ∃ t ∈ Icc l r, f t = t ∧ g t = t := by
    obtain ⟨p,hp,fp⟩ := fP (show u ∈ Icc u c from ⟨le_rfl,ua.trans ac.le⟩)
    have sub : Icc p a ⊆ Icc u a := Icc_subset_Icc hp.1 le_rfl
    obtain ⟨t,ht,ft⟩ := intermediate_value_Icc hp.2 (cf.mono (sub.trans subP))
      (show y ∈ Icc (f p) (f a) by rw [fp,fa]; exact ⟨hy.1,hy.2.trans ac.le⟩)
    have tu := pos t ⟨(subP (sub ht)).1,ht.2⟩
    rw [comm t (subP (sub ht)),ft,gy] at tu
    have pt := le_antisymm ht.1 (tu.trans hp.1)
    have yu : y = u := ft.symm.trans ((congrArg f pt.symm).trans fp)
    have pu := le_antisymm (ht.1.trans tu) hp.1
    exact ⟨u,⟨lu,ua.trans ar⟩,(congrArg f pu.symm).trans fp,(congrArg g yu.symm).trans gy⟩
  have right (y : ℝ) (hy : y ∈ Icc e v) (fy : f y = v) :
      ∃ t ∈ Icc l r, f t = t ∧ g t = t := by
    obtain ⟨q,hq,gq⟩ := gQ (show v ∈ Icc c v from ⟨ce.le.trans ev,le_rfl⟩)
    have sub : Icc e q ⊆ Icc e v := Icc_subset_Icc le_rfl hq.2
    obtain ⟨t,ht,gt⟩ := intermediate_value_Icc hq.1 (cg.mono (sub.trans subQ))
      (show y ∈ Icc (g e) (g q) by rw [ge,gq]; exact ⟨ce.le.trans hy.1,hy.2⟩)
    have vt := neg t ⟨ht.1,(subQ (sub ht)).2⟩
    rw [gt,fy] at vt
    have tq := le_antisymm ht.2 (hq.2.trans vt)
    have yv : y = v := gt.symm.trans ((congrArg g tq).trans gq)
    have qv := le_antisymm hq.2 (vt.trans ht.2)
    exact ⟨v,⟨(la.trans ae.le).trans ev,vr⟩,(congrArg f yv.symm).trans fy,
      (congrArg g qv.symm).trans gq⟩
  obtain ⟨s,hs,hsu⟩ := hA.symm ▸ (show u ∈ Icc u b from ⟨le_rfl,ub.le⟩)
  obtain ⟨t,ht,htv⟩ := hD.symm ▸ (show v ∈ Icc d v from ⟨dv.le,le_rfl⟩)
  change f (g s) = u at hsu
  change f (g t) = v at htv
  rw [comm t (subD ht)] at htv
  have gs := gA (mem_image_of_mem g hs)
  have ft := fD (mem_image_of_mem f ht)
  -- The whole left exterior lies in f(D) in this case. Its image under
  -- g stays in h(D), yet its image under the composite must reach v.
  by_cases h : u ∈ f '' Icc d e
  · obtain ⟨p,hp,fp⟩ := fP (show f t ∈ Icc u c from ⟨ft.1,ft.2.trans bc.le⟩)
    have high : f (g p) = v := by rw [comm p (subP hp),fp,htv]
    have ha : a ∈ f '' Icc d e := ⟨e,⟨de.le,le_rfl⟩,fe⟩
    obtain ⟨w,hw,fw⟩ := cover (cf.mono subD) h ha hp
    have gp : g p ∈ Icc d v := by
      rw [← hD]
      exact ⟨w,hw,(comm w (subD hw)).trans (congrArg g fw)⟩
    have ep : e ≤ g p := by
      by_contra! low
      have wrong := (fD (mem_image_of_mem f (show g p ∈ Icc d e from ⟨gp.1,low.le⟩))).2
      rw [high] at wrong
      exact bv.not_ge wrong
    exact right (g p) ⟨ep,gp.2⟩ high
  by_cases k : v ∈ g '' Icc a b
  · obtain ⟨q,hq,gq⟩ := gQ (show g s ∈ Icc c v from ⟨cd.le.trans gs.1,gs.2⟩)
    have low : g (f q) = u := by rw [← comm q (subQ hq),gq,hsu]
    have he : e ∈ g '' Icc a b := ⟨a,⟨le_rfl,ab.le⟩,ga⟩
    obtain ⟨w,hw,gw⟩ := cover (cg.mono subA) he k hq
    have fq : f q ∈ Icc u b := by
      rw [← hA]
      exact ⟨w,hw,congrArg f gw⟩
    have qa : f q ≤ a := by
      by_contra! high
      have wrong := (gA (mem_image_of_mem g (show f q ∈ Icc a b from ⟨high.le,fq.2⟩))).1
      rw [low] at wrong
      exact ud.not_ge wrong
    exact left (f q) ⟨fq.1,qa⟩ low
  -- Otherwise g traverses g(s) strictly after f(t), taking h to u too late.
  have es : e < g s := by
    by_contra! bad
    exact h ⟨g s,⟨gs.1,bad⟩,hsu⟩
  have sv : g s < v := lt_of_le_of_ne gs.2 (fun eq => k ⟨s,hs,eq⟩)
  have ta : f t < a := by
    by_contra! bad
    exact k ⟨f t,⟨bad,ft.2⟩,htv⟩
  have sub : Icc (f t) a ⊆ Icc u a := Icc_subset_Icc ft.1 le_rfl
  obtain ⟨w,hw,gw⟩ := intermediate_value_Icc' ta.le (cg.mono (sub.trans subP))
    (show g s ∈ Icc (g a) (g (f t)) by rw [ga,htv]; exact ⟨es.le,sv.le⟩)
  have wu := pos w ⟨(subP (sub hw)).1,hw.2⟩
  rw [gw,hsu] at wu
  have wt := le_antisymm (wu.trans ft.1) hw.1
  exact (sv.ne (gw.symm.trans ((congrArg g wt).trans htv))).elim

private theorem forward {a b c d e : ℝ} {f g : ℝ → ℝ}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (la : 0 ≤ a) (er : e ≤ 1)
    (cf : ContinuousOn f (Icc 0 1)) (cg : ContinuousOn g (Icc 0 1))
    (mf : MapsTo f (Icc 0 1) (Icc 0 1)) (mg : MapsTo g (Icc 0 1) (Icc 0 1))
    (comm : ∀ t ∈ Icc (0:ℝ) 1, f (g t) = g (f t))
    (fa : f a = c) (fb : f b = d) (fc : f c = e) (fd : f d = b) (fe : f e = a)
    (ga : g a = e) (gb : g b = d) (gc : g c = a) (gd : g d = b) (ge : g e = c)
    (left : ∀ t ∈ Icc a b, f (g t) ≤ t) (right : ∀ t ∈ Icc d e, t ≤ f (g t))
    (pos : ∀ t ∈ Icc 0 a, t ≤ f (g t)) (neg : ∀ t ∈ Icc e 1, f (g t) ≤ t) :
    ∃ t ∈ Icc (0:ℝ) 1, f t = t ∧ g t = t := by
  obtain ⟨u,v,lu,ua,ev,vr,hA,hD,fD,gA,fP,gQ⟩ :=
    ranges ab bc cd de la er cf cg mf mg comm fa fb fc fd fe ga gb gc gd ge left right
  exact finish_ranges ab bc cd de lu ua ev vr cf cg comm fa ga fe ge pos neg hA hD fD gA fP gQ

end FiveCrossingRanges

open FiveCrossingRanges in
theorem OMA.solution : OMA.R_mo_200568_R1.H2 := by
  intro f g cf cg mf mg comm _ _ word hw x xs marks signs pos neg
  have ab := xs (by decide : 1 < 2)
  have bc := xs (by decide : 2 < 3)
  have cd := xs (by decide : 3 < 4)
  have de := xs (by decide : 4 < 5)
  have left : ∀ t ∈ Icc (x 1) (x 2), f (g t) ≤ t := signs 1 (by decide) (by decide)
  have right : ∀ t ∈ Icc (x 4) (x 5), t ≤ f (g t) := signs 4 (by decide) (by decide)
  obtain ⟨ha,fa,ga⟩ := marks 1 (by decide) (by decide)
  obtain ⟨_,fb,gb⟩ := marks 2 (by decide) (by decide)
  obtain ⟨_,fc,gc⟩ := marks 3 (by decide) (by decide)
  obtain ⟨_,fd,gd⟩ := marks 4 (by decide) (by decide)
  obtain ⟨he,fe,ge⟩ := marks 5 (by decide) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact forward ab bc cd de ha.1 he.2 cf cg mf mg comm
      fa fb fc fd fe ga gb gc gd ge left right pos neg
  · have subA : Icc (x 1) (x 2) ⊆ Icc (0:ℝ) 1 :=
      Icc_subset_Icc ha.1 ((xs.monotone (by decide : 2 ≤ 5)).trans he.2)
    have subD : Icc (x 4) (x 5) ⊆ Icc (0:ℝ) 1 :=
      Icc_subset_Icc (ha.1.trans (xs.monotone (by decide : 1 ≤ 4))) he.2
    obtain ⟨t,ht,hg,hf⟩ := forward ab bc cd de ha.1 he.2 cg cf mg mf
      (fun t ht => (comm t ht).symm) ga gb gc gd ge fa fb fc fd fe
      (fun t ht => (comm t (subA ht)).symm.trans_le (left t ht))
      (fun t ht => (right t ht).trans_eq (comm t (subD ht)))
      (fun t ht => (pos t ht).trans_eq (comm t ⟨ht.1,ht.2.trans ha.2⟩))
      (fun t ht => (comm t ⟨he.1.trans ht.1,ht.2⟩).symm.trans_le (neg t ht))
    exact ⟨t,ht,hf,hg⟩
