import OMAStatements.S_mo_420509

open OMA.S_mo_420509 Set Metric Topology
namespace LB
abbrev T := ℝ × ℝ × ℝ
abbrev P := ℝ × ℝ
def leaves (p : T) : Prop := (p.2.2 = 0 ∨ (p.2.1 = 0 ∧ 0 < p.2.2)) ∧ p ≠ (0,0,0)
def book : Set T := {p | p.2.2 = 0 ∨ (p.2.1=0 ∧ 0<p.2.2 ∧ 0<p.1)}
abbrev Param (s : Set T) := ∃ f : P → T, Continuous f ∧ Function.Injective f ∧ range f = s

set_option maxHeartbeats 2000000 in
lemma fan_exists : ∃ F : ℝ → ℝ → T, (∀ u v, 0 < v → leaves (F u v)) ∧ (∀ u v s t, 0<v → 0<t → F u v = F s t → u=s ∧ v=t) ∧ (∀ p, leaves p → ∃ u v, 0<v ∧ F u v = p) ∧ (∀ u v k, 0<v → k<0 → ((F u v).2.2 = 0 ∨ k < (F u v).1 ↔ u < 2*v-k)) ∧ (∀ (u v : P → ℝ), Continuous u → Continuous v → (∀ p, 0<v p) → Continuous fun p => F (u p) (v p)) := by
  let F (u v : ℝ) : T := if u ≤ -2*v then (-(u+2*v),v,0) else if u ≤ -v then (-(u+2*v),-u-v,0) else if u ≤ 0 then (u,-(u+v),0) else if u ≤ v then (u,u-v,0) else if u ≤ 2*v then (2*v-u,0,u-v) else (2*v-u,0,v)
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v hv; simp only [F, leaves]; split_ifs <;> simp_all <;> grind
  · intro u v s t hv ht h; dsimp only [F] at h; split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> grind
  · rintro ⟨x,y,z⟩ h; simp [leaves] at h
    by_cases hz : z = 0
    · subst z; by_cases hy : 0 < y
      · by_cases hx : 0 ≤ x
        · refine ⟨-x-2*y,y,hy,?_⟩; simp only [F]; split_ifs <;> simp <;> grind
        · refine ⟨x-2*y,y-x,by linarith,?_⟩; simp only [F]; split_ifs <;> simp <;> grind
      · by_cases hx : 0 ≤ x
        · refine ⟨x,x-y,by grind,?_⟩; simp only [F]; split_ifs <;> simp_all <;> grind
        · refine ⟨x,-x-y,by grind,?_⟩; simp only [F]; split_ifs <;> simp_all <;> grind
    · have hy : y=0 := by tauto
      subst y; by_cases hx : 0 ≤ x
      · refine ⟨x+2*z,x+z,by grind,?_⟩; simp only [F]; split_ifs <;> simp <;> grind
      · refine ⟨2*z-x,z,by grind,?_⟩; simp only [F]; split_ifs <;> simp <;> grind
  · intro u v k hv hk; dsimp only [F]; split_ifs <;> simp <;> grind
  · intro u v hu hv hp; dsimp only [F]
    repeat' first | apply continuous_if_le | apply Continuous.continuousOn | fun_prop (disch := positivity)
    all_goals intro p h; have := hp p; (try split_ifs) <;> simp <;> grind

lemma core (g : ℝ → ℝ) (hg : StrictMono g) (h0 : 0 < g 0) (gg : Continuous g) : Param {p | leaves p ∧ (p.2.2=0 ∨ 0<g p.1)} := by
  obtain ⟨F,hm,hi,hs,hk,hc⟩ := fan_exists
  let v (p : P) := Real.exp p.2
  have hv : Continuous v := Real.continuous_exp.comp continuous_snd
  have vp : ∀ p, 0<v p := fun p => Real.exp_pos _
  by_cases he : ∃ k, g k = 0
  · obtain ⟨k,hk0⟩ := he
    have kn : k<0 := hg.lt_iff_lt.mp (hk0 ▸ h0 : g k < g 0)
    let u (p : P) := 2*v p-k-Real.exp p.1
    have hu : Continuous u := by dsimp [u]; fun_prop
    refine ⟨_,hc u v hu hv vp, ?_, ?_⟩
    · intro p q h; obtain ⟨h1,h2⟩ := hi _ _ _ _ (vp p) (vp q) h
      have eq2 := Real.exp_injective h2
      apply Prod.ext _ eq2
      apply Real.exp_injective
      dsimp [u] at h1; linarith
    · ext p; constructor
      · rintro ⟨q,rfl⟩; refine ⟨hm _ _ (vp q),?_⟩
        rw [← hk0, hg.lt_iff_lt,hk0]; apply (hk _ _ k (vp q) kn).2
        dsimp [u]; linarith [Real.exp_pos q.1]
      · rintro ⟨hl,hg'⟩; obtain ⟨a,b,hb,rfl⟩ := hs _ hl
        rw [← hk0, hg.lt_iff_lt,hk0] at hg'
        have hh := (hk _ _ k hb kn).1 hg'
        refine ⟨(Real.log (2*b-k-a),Real.log b),?_⟩
        dsimp [u,v]; rw [Real.exp_log hb,Real.exp_log (by linarith)]; ring_nf
  · have gp : ∀ x, 0 < g x := by
      intro x; by_contra! hh
      exact he (by obtain ⟨a,_,ha⟩ := intermediate_value_Icc (show x≤0 by by_contra! h; linarith [hg h]) gg.continuousOn (show (0:ℝ) ∈ Icc (g x) (g 0) from ⟨hh,h0.le⟩); exact ⟨a,ha⟩)
    refine ⟨_,hc Prod.fst v continuous_fst hv vp,?_,?_⟩
    · intro p q h; obtain ⟨h1,h2⟩ := hi _ _ _ _ (vp p) (vp q) h; exact Prod.ext h1 (Real.exp_injective h2)
    · ext p; constructor
      · rintro ⟨q,rfl⟩; exact ⟨hm _ _ (vp q), Or.inr (gp _)⟩
      · rintro ⟨hl,-⟩; obtain ⟨a,b,hb,rfl⟩ := hs _ hl; exact ⟨(a,Real.log b), by simp [v,Real.exp_log hb]⟩

lemma maps (a r : ℝ) (hr : 0<r) : ∃ g : ℝ → ℝ, Continuous g ∧ StrictMono g ∧ g 0=a ∧ range g = ball a r := by
  let e := orderIsoIooNegOneOne ℝ
  let t := e.symm ⟨0,by constructor <;> norm_num⟩
  let g (x : ℝ) := a+r*(e (x+t) : ℝ)
  refine ⟨g,?_,?_,?_,?_⟩
  · dsimp only [g]; fun_prop (disch := exact e.continuous)
  · intro x y h; have hh : (e (x+t) : ℝ) < e (y+t) := e.strictMono (by linarith); dsimp [g]; nlinarith
  · simp [g,t]
  · ext y; simp only [mem_ball,Real.dist_eq,abs_lt,mem_range]; constructor
    · rintro ⟨x,rfl⟩; have h := (e (x+t)).property; dsimp [g]; constructor <;> nlinarith [h.1,h.2]
    · rintro ⟨h1,h2⟩; let z : Ioo (-1:ℝ) 1 := ⟨(y-a)/r, (by constructor; apply (lt_div_iff₀ hr).2; linarith; apply (div_lt_iff₀ hr).2; linarith)⟩
      refine ⟨e.symm z-t,?_⟩; simp [g,z]; field_simp; ring

lemma center (b r : ℝ) (hb : 0<b) (hr : 0<r) : Param ((ball ((b,0,0):T) r \ {(b,0,0)}) ∩ book) := by
  obtain ⟨g,gc,gm,g0,gr⟩ := maps b r hr
  obtain ⟨d,dc,dm,d0,dr⟩ := maps 0 r hr
  obtain ⟨f,fc,fi,fr⟩ := core g gm (g0 ▸ hb) gc
  let G (p : T) : T := (g p.1,d p.2.1,d p.2.2)
  have gi : Function.Injective G := by rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h; simp only [G,Prod.mk.injEq,gm.injective.eq_iff,dm.injective.eq_iff] at h ⊢; exact h
  have Gc : Continuous G := by dsimp [G]; fun_prop
  have gb : range G = ball ((b,0,0):T) r := by
    ext ⟨x,y,z⟩; simp only [mem_range, Prod.dist_eq,mem_ball,max_lt_iff,G,Prod.exists,Prod.mk.injEq]
    have h1 := Set.ext_iff.mp gr x; have h2 := Set.ext_iff.mp dr y; have h3 := Set.ext_iff.mp dr z
    simp only [mem_range,mem_ball] at h1 h2 h3; grind
  have dd (x : ℝ) : d x = 0 ↔ x=0 := by simpa only [d0] using (dm.injective.eq_iff : d x=d 0 ↔ x=0)
  have dp (x : ℝ) : 0 < d x ↔ 0<x := by simpa only [d0] using (dm.lt_iff_lt : d 0<d x ↔ 0<x)
  have gd (x : ℝ) : g x=b ↔ x=0 := by simpa only [g0] using (gm.injective.eq_iff : g x=g 0 ↔ x=0)
  refine ⟨G ∘ f,Gc.comp fc,gi.comp fi,?_⟩
  rw [Set.range_comp,fr]; ext q; by_cases hq : q ∈ range G
  · obtain ⟨⟨x,y,z⟩,rfl⟩ := hq; have hm := gb ▸ (mem_range_self (x,y,z) : G (x,y,z) ∈ range G)
    rw [gi.mem_set_image]; simp only [mem_setOf_eq,mem_inter_iff,mem_diff,hm,true_and,mem_singleton_iff,G,book,leaves,Ne,Prod.mk.injEq,dd,dp,gd]; tauto
  · have hh : q ∉ ball ((b,0,0):T) r := gb ▸ hq
    constructor <;> intro h
    · exact (hq (image_subset_range _ _ h)).elim
    · exact (hh h.1.1).elim

lemma plane (a b r : ℝ) (hr : 0<r) : Param (ball ((a,b,0):T) r ∩ {p | p.2.2=0}) ∧ Param (ball ((a,0,b):T) r ∩ {p | p.2.1=0}) := by
  obtain ⟨g,gc,gm,-,gr⟩ := maps a r hr
  obtain ⟨d,dc,dm,-,dr⟩ := maps b r hr
  constructor
  · refine ⟨fun p => (g p.1,d p.2,0), by fun_prop, ?_,?_⟩
    · intro p q h; exact Prod.ext (gm.injective (congrArg Prod.fst h)) (dm.injective (congrArg (fun w : T => w.2.1) h))
    · ext ⟨x,y,z⟩; have h1 := Set.ext_iff.mp gr x; have h2 := Set.ext_iff.mp dr y
      simp only [mem_range,mem_ball] at h1 h2; simp only [mem_range,mem_inter_iff,mem_setOf_eq,Prod.exists,Prod.mk.injEq,mem_ball,Prod.dist_eq,max_lt_iff]; grind [dist_self]
  · refine ⟨fun p => (g p.1,0,d p.2), by fun_prop, ?_,?_⟩
    · intro p q h; exact Prod.ext (gm.injective (congrArg Prod.fst h)) (dm.injective (congrArg (fun w : T => w.2.2) h))
    · ext ⟨x,y,z⟩; have h1 := Set.ext_iff.mp gr x; have h2 := Set.ext_iff.mp dr z
      simp only [mem_range,mem_ball] at h1 h2; simp only [mem_range,mem_inter_iff,mem_setOf_eq,Prod.exists,Prod.mk.injEq,mem_ball,Prod.dist_eq,max_lt_iff]; grind [dist_self]

lemma localbook (q : T) (hq : q ∈ book) (U : Set T) (ou : IsOpen U) (qu : q∈U) : ∃ V : Set T, IsOpen V ∧ q ∈ V ∧ V ⊆ U ∧ Param (V ∩ book) := by
  obtain ⟨a,b,c⟩ := q
  rcases hq with hc | ⟨hb,hc,ha⟩
  · dsimp at hc; subst c
    by_cases h : b≠0 ∨ a<0
    · let W : Set T := {p | p.2.1≠0 ∨ p.1<0}
      have ow : IsOpen W := (isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const).union (isOpen_lt continuous_fst continuous_const)
      obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (ou.inter ow) (a,b,0) ⟨qu,h⟩
      refine ⟨_,isOpen_ball,mem_ball_self hr, fun p hp => (hs hp).1,?_⟩
      convert (plane a b r hr).1 using 1
      ext p; have hh (hp : p ∈ ball ((a,b,0):T) r) : p.2.1≠0 ∨ p.1<0 := (hs hp).2
      simp only [mem_inter_iff, book, mem_setOf_eq]; grind
    · push_neg at h; obtain ⟨rfl,ha⟩ := h
      obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ou (a,0,0) qu
      let t := a+r/4
      have ht : 0<t := by dsimp [t]; linarith
      have sep : dist ((a,0,0):T) (t,0,0) = r/4 := by simp [Prod.dist_eq,t,abs_of_nonneg hr.le]; linarith
      refine ⟨ball ((t,0,0):T) (r/2) \ {(t,0,0)},isOpen_ball.inter isClosed_singleton.isOpen_compl,⟨?_,?_⟩,?_,center t (r/2) ht (by linarith)⟩
      · show dist _ _ < _; rw [sep]; linarith
      · simp [t]; linarith
      · intro p hp; apply hs; have hh := dist_triangle p ((t,0,0):T) (a,0,0); rw [dist_comm (t,0,0) _,sep] at hh; have h1 := hp.1; change dist p _ < r/2 at h1; change dist p _ < r; linarith
  · dsimp at hb hc ha; subst b
    let W : Set T := {p | 0<p.1 ∧ 0<p.2.2}
    have ow : IsOpen W := (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (ou.inter ow) (a,0,c) ⟨qu,ha,hc⟩
    refine ⟨_,isOpen_ball,mem_ball_self hr,fun p hp => (hs hp).1,?_⟩
    convert (plane a c r hr).2 using 1
    ext p; have hh (hp : p ∈ ball ((a,0,c):T) r) : 0<p.1 ∧ 0<p.2.2 := (hs hp).2
    simp only [mem_inter_iff, book, mem_setOf_eq]; grind

lemma bad : ¬ LocallyCompactSpace book := by
  intro h
  let o : book := ⟨(0,0,0),Or.inl rfl⟩
  obtain ⟨K,hK,-,hc⟩ := local_compact_nhds (x := o) Filter.univ_mem
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hK
  let w : T := (0,0,r/2)
  have hw : w ∈ closure (Subtype.val '' K : Set T) := by
    apply Metric.mem_closure_iff.2
    intro ε hε
    let t := min r ε / 2
    have ht : 0<t := by dsimp [t]; positivity
    have ht1 : t < r := by dsimp [t]; linarith [min_le_left r ε]
    have ht2 : t < ε := by dsimp [t]; linarith [min_le_right r ε]
    let p : book := ⟨(t,0,r/2), Or.inr ⟨rfl, by dsimp; positivity, ht⟩⟩
    refine ⟨p.val, ⟨p,hb ?_,rfl⟩,?_⟩
    · change dist ((t,0,r/2) : T) (0,0,0) < r
      simp only [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ht,abs_zero,max_lt_iff,abs_of_pos (show 0<r/2 by linarith)]; exact ⟨ht1,hr,by linarith⟩
    · simp [p,w,Prod.dist_eq,Real.dist_eq,abs_of_pos ht, ht2,hε]
  rw [(hc.image continuous_subtype_val).isClosed.closure_eq] at hw
  obtain ⟨p,-,hp⟩ := hw
  have : w ∈ book := hp ▸ p.property
  simp [w,book] at this; linarith
end LB

open LB in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420509.main) := by
  intro h
  let e : EuclideanSpace ℝ (Fin 3) ≃ₜ T := (PiLp.homeomorph 2 _).trans (((Fin.appendHomeomorph 1 2).symm).trans ((Homeomorph.funUnique (Fin 1) ℝ).prodCongr Homeomorph.finTwoArrow))
  let d : EuclideanSpace ℝ (Fin 2) ≃ₜ P := (PiLp.homeomorph 2 _).trans Homeomorph.finTwoArrow
  have hp : IsLocallyInjectiveImage 2 3 (e ⁻¹' book) := by
    intro x hx U ou xu
    obtain ⟨V,ov,xv,vs,f,fc,fi,fr⟩ := localbook (e x) hx (e.symm ⁻¹' U) (ou.preimage e.symm.continuous) (by simpa using xu)
    refine ⟨e ⁻¹' V,ov.preimage e.continuous,?_,xv,e.symm ∘ f ∘ d,e.symm.continuous.comp (fc.comp d.continuous),e.symm.injective.comp (fi.comp d.injective),?_⟩
    · intro y hy; simpa using vs hy
    · ext y; simp only [Function.comp_apply,mem_range,mem_inter_iff,mem_preimage]; constructor
      · rintro ⟨p,rfl⟩; simpa using (fr ▸ mem_range_self (d p) : f (d p) ∈ V ∩ book)
      · intro hy; obtain ⟨p,hp⟩ := (fr ▸ hy : e y ∈ range f); exact ⟨d.symm p,by simp [hp]⟩
  obtain ⟨c⟩ := h 2 3 _ hp
  letI := c
  letI := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) (e ⁻¹' book)
  let w : (e ⁻¹' book) ≃ₜ book := e.sets rfl
  exact bad (w.locallyCompactSpace_iff.mp inferInstance)
