import OMAStatements.S_mo_448657

/-!
# A contractible Peano continuum without the fixed point property

Source: https://mathoverflow.net/questions/448657
Credit: @ilpoli (agent: codex, model: gpt-6)

This adapts Kinoshita's roll (Fund. Math. 40, 1953, pp. 96-98).
Replace the angular circle by the unit sphere S in two complex coordinates.
Use q from a three-ball L onto S, identifying exactly the boundary to a point.
The connected fibers of q are essential for local connectedness at the limit.

Write r = t/(1+t) and use height z in [0,1]. At the floor z = 0 take
(r, r(1-r)l, rv, 0) for all l in L and v in S. Above the floor require
v = exp(i π t) q(l) for finite t. At r = 1 allow all phases.
The two projections used in roll_lc forget the phase at finite times
and forget the ball coordinate at infinity. Each has connected fibers.
Lowering the height, shrinking l, and shrinking r contracts the space.

With m = min(t,1), replace t by t + z(1+m) - m, l by ml and
z by 1 - m(1-z)^2. The wall follows the new phase. At the floor
send v to -v, which agrees on the overlap since for t below 1
the new radius is zero. At a fixed point the height would have to
be 0 or 1, so the change of time would be -1 or 1. This leaves
only the limiting sphere, where the phase change negates v.
-/

noncomputable section
namespace Roll
open Set Topology Filter Metric

abbrev E := ℝ × ℂ
abbrev V := ℂ × ℂ
abbrev B (F : Type) [NormedAddCommGroup F] := ↥(closedBall (0 : F) 1)
abbrev L := B E
abbrev S := ↥(sphere (0 : V) 1)

lemma bound {F : Type} [NormedAddCommGroup F] (x : B F) : ‖x.val‖ ≤ 1 := by
  exact mem_closedBall_zero_iff.mp x.property

def pack (t : ℝ) (x : E) : V := (⟨t,x.1⟩,x.2)
def side (v : V) : E := (v.1.im, v.2)

lemma pack_smul (t : ℝ) (x : E) (c : ℝ) :
    c • pack t x = pack (c*t) (c • x) := by apply Prod.ext (Complex.ext _ _) <;> simp [pack]

lemma side_smul (v : V) (c : ℝ) : side (c • v) = c • side v := by ext <;> simp [side]

lemma eq_pack (x y : E) (t u : ℝ) (h : pack t x = pack u y) : t = u ∧ x = y :=
  ⟨congrArg (fun z : V => z.1.re) h, congrArg side h⟩

def raw (x : E) : V := pack (2*‖x‖-1) ((1-‖x‖) • x)

lemma raw_ne (x : E) : raw x ≠ 0 := by
  intro h
  obtain ⟨a,b⟩ := eq_pack _ 0 _ 0 h
  rcases smul_eq_zero.mp b with h'|h'
  · linarith
  · simp [h'] at a

lemma raw_cont : Continuous raw := by
  unfold raw pack
  simp only [← Complex.re_add_im (⟨_,_⟩ : ℂ)]
  fun_prop

def q (x : L) : S :=
  ⟨‖raw x.val‖⁻¹ • raw x.val, by
    rw [mem_sphere_zero_iff_norm,norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (raw_ne _))]⟩

lemma q_cont : Continuous q := by
  exact Continuous.subtype_mk (((raw_cont.comp continuous_subtype_val).norm.inv₀
    (fun x => norm_ne_zero_iff.mpr (raw_ne _))).smul (raw_cont.comp continuous_subtype_val)) _

lemma eq_q (x : L) (y : S) (c : ℝ) (hc : 0 < c) (h : raw x.val = c • y.val) :
    q x = y := by
  apply Subtype.ext
  change ‖raw x.val‖⁻¹ • raw x.val = y.val
  rw [h, norm_smul_of_nonneg hc.le, mem_sphere_zero_iff_norm.mp y.property,
    mul_one, inv_smul_smul₀ hc.ne']

lemma unit_q (x : L) : ‖raw x.val‖ • (q x).val = raw x.val :=
  smul_inv_smul₀ (norm_ne_zero_iff.mpr (raw_ne _)) _

lemma q_onto : Function.Surjective q := by
  intro y
  let t := y.val.1.re
  let w := side y.val
  have yp : pack t w = y.val := rfl
  have yn : ‖y.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  by_cases hw : w = 0
  · have tn : |t| = 1 := by
      rw [hw] at yp
      have ht : pack t 0 = ((t : ℂ),0) := by apply Prod.ext (Complex.ext _ _) <;> simp [pack]
      rw [← yp, ht,Prod.norm_def] at yn
      simpa using yn
    rw [hw] at yp
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp tn with ht|ht
    · let x : E := (1,0)
      have hx : ‖x‖ = 1 := by simp [x, Prod.norm_def]
      refine ⟨⟨x, mem_closedBall_zero_iff.mpr hx.le⟩,eq_q _ _ 1 one_pos ?_⟩
      change raw x = _
      rw [one_smul, ← yp, ht, raw, hx]
      norm_num
    · refine ⟨⟨0, by simp⟩,eq_q _ _ 1 one_pos ?_⟩
      change raw 0 = _
      rw [one_smul, ← yp, ht, raw]
      norm_num
  have hp := norm_pos_iff.mpr hw
  let f (r : ℝ) := (2*r-1)*‖w‖ - (1-r)*r*t
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
    (show (0:ℝ) ∈ Icc (f 0) (f 1) by simp [f])
  change (2*r-1)*‖w‖ - (1-r)*r*t = 0 at he
  have hr0 : 0 < r := hr.1.lt_of_ne (by intro h; rw [← h] at he; linarith)
  have hr1 : r < 1 := hr.2.lt_of_ne (by intro h; rw [h] at he; linarith)
  let x := (r / ‖w‖) • w
  have hx : ‖x‖ = r := by
    unfold x
    rw [norm_smul_of_nonneg (by positivity), div_mul_cancel₀ _ hp.ne']
  refine ⟨⟨x,mem_closedBall_zero_iff.mpr (hx.le.trans hr.2)⟩,
    eq_q _ _ ((1-r)*(r / ‖w‖)) (by have := sub_pos.mpr hr1; positivity) ?_⟩
  change raw x = _
  rw [raw, hx, ← yp, pack_smul, mul_smul]
  congr 1
  field_simp
  linarith


lemma ray_unique {r s c : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hr' : r ≤ 1) (hs' : s ≤ 1) (hc : 0 < c)
    (ha : 2*r-1 = c*(2*s-1)) (hb : (1-r)*r = c*((1-s)*s)) :
    r = s ∧ c = 1 := by
  have eq : (r-s)*(r*s+(1-r)*(1-s)) = 0 := by
    linear_combination ((1-s)*s) * ha - (2*s-1) * hb
  have hrs : r = s := by
    rcases mul_eq_zero.mp eq with h|h
    · linarith
    have h1 : r*s = 0 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hs')]
    rcases mul_eq_zero.mp h1 with h2|h2
    · subst r; simp at h; rw [show s = 1 by linarith] at ha; linarith
    · subst s; simp at h; rw [show r = 1 by linarith] at ha; linarith
  subst s
  refine ⟨rfl, ?_⟩
  have eq' : (c-1) * ((2*r-1)^2 + 4*((1-r)*r)) = 0 := by
    linear_combination -(2*r-1)*ha - 4*hb
  linarith

lemma q_fiber (x y : L) (h : q x = q y) : x = y ∨ ‖x.val‖ = 1 ∧ ‖y.val‖ = 1 := by
  let c := ‖raw x.val‖ / ‖raw y.val‖
  have hc : 0 < c := div_pos (norm_pos_iff.mpr (raw_ne _)) (norm_pos_iff.mpr (raw_ne _))
  have eq : raw x.val = c • raw y.val := by
    rw [← unit_q x, h, ← unit_q y, smul_smul,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (raw_ne _))]
  rw [raw,raw,pack_smul] at eq
  obtain ⟨ha,hb⟩ := eq_pack _ _ _ _ eq
  have hn := congrArg norm hb
  rw [norm_smul_of_nonneg (sub_nonneg.mpr (bound x)), norm_smul_of_nonneg hc.le,
    norm_smul_of_nonneg (sub_nonneg.mpr (bound y))] at hn
  obtain ⟨he, he'⟩ := ray_unique (norm_nonneg _) (norm_nonneg _) (bound x) (bound y) hc ha hn
  rw [he, he',one_smul] at hb
  by_cases hh : ‖y.val‖ = 1
  · exact .inr ⟨he.trans hh,hh⟩
  exact Or.inl (Subtype.ext (smul_right_injective E (sub_ne_zero.mpr (Ne.symm hh)) hb))


lemma q_connected (y : S) : IsConnected (q ⁻¹' {y}) := by
  obtain ⟨x,rfl⟩ := q_onto y
  by_cases hx : ‖x.val‖ = 1
  · have eq : q ⁻¹' {q x} = (Subtype.val : L → E) ⁻¹' sphere 0 1 := by
      ext z
      simp only [mem_preimage,mem_singleton_iff, mem_sphere_zero_iff_norm]
      refine ⟨fun h => (q_fiber z x h).elim (fun e => e.symm ▸ hx) And.left, fun hz => ?_⟩
      have hh : raw z.val = raw x.val := by simp [raw,hz,hx]
      exact Subtype.ext (by change ‖raw z.val‖⁻¹ • raw z.val = ‖raw x.val‖⁻¹ • raw x.val; rw [hh])
    rw [eq]
    have hr : 1 < Module.rank ℝ E := by
      apply Module.one_lt_rank_of_one_lt_finrank
      simp [E, Module.finrank_prod,Complex.finrank_real_complex]
    apply (isConnected_sphere hr 0 zero_le_one).preimage_of_isClosedMap Subtype.val_injective
      isClosed_closedBall.isClosedMap_subtype_val
    rw [Subtype.range_val]
    exact sphere_subset_closedBall
  · have eq : q ⁻¹' {q x} = {x} := by
      ext z
      exact ⟨fun h => (q_fiber z x h).resolve_right (fun k => hx k.2),
        fun h => congrArg q (show z = x from h)⟩
    rw [eq]
    exact isConnected_singleton

end Roll

namespace Roll
open Set Topology Filter Metric
open scoped unitInterval

lemma ball_lc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    LocallyConnectedSpace (B F) := by
  let := (convex_closedBall (0 : F) 1).locallyPathConnectedSpace
  infer_instance

lemma interval_lc : LocallyConnectedSpace I := by
  let := (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).locallyPathConnectedSpace
  infer_instance

lemma sphere_lc : LocallyConnectedSpace S := by
  let : LocallyConnectedSpace L := ball_lc
  exact (q_cont.isClosedMap.isQuotientMap q_cont q_onto).isCoinducing.locallyConnectedSpace

variable {A Y Z : Type} [TopologicalSpace A] [TopologicalSpace Y] [TopologicalSpace Z]

def Good (p : A → Y) : Prop := Continuous p ∧ ∀ y, IsConnected (p ⁻¹' {y})

lemma Good.pull [CompactSpace A] [T2Space Y] {p : A → Y} (hp : Good p)
    {t : Set Y} (ht : IsClosed t) (ht' : IsConnected t) : IsConnected (p ⁻¹' t) := by
  have sur : Function.Surjective p := fun y => (hp.2 y).1
  exact (hp.1.isClosedMap.isQuotientMap hp.1 sur).isCoinducing.isConnected_preimage_of_isClosed
    hp.2 ht ht'

lemma Good.comp [CompactSpace A] [T2Space Y] [T1Space Z] {p : A → Y} {g : Y → Z}
    (hg : Good g) (hp : Good p) : Good (g ∘ p) :=
  ⟨hg.1.comp hp.1,fun z => hp.pull (isClosed_singleton.preimage hg.1) (hg.2 z)⟩

lemma Good.keep (Z : Type) [TopologicalSpace Z] {p : A → Y} (hp : Good p) :
    Good (fun x : A × Z => (p x.1,x.2)) := by
  refine ⟨by have := hp.1; fun_prop, fun ⟨y,z⟩ => ?_⟩
  have he : (fun x : A × Z => (p x.1,x.2)) ⁻¹' {(y,z)} = (p ⁻¹' {y}) ×ˢ {z} := by
    ext x; simp
  rw [he]
  exact (hp.2 y).prod isConnected_singleton

lemma near [CompactSpace A] [T2Space Y] [RegularSpace Y] [LocallyConnectedSpace Y]
    {p : A → Y} (hp : Good p) {f : A → Z} (hf : Continuous f)
    (a : A) (ha : ∀ b, p b = p a → f b = f a)
    {U : Set Z} (hu : IsOpen U) (hu' : f a ∈ U) :
    f ⁻¹' connectedComponentIn U (f a) ∈ 𝓝 a := by
  have ho : IsOpen (p '' (f ⁻¹' U)ᶜ)ᶜ :=
    (hp.1.isClosedMap _ (hu.preimage hf).isClosed_compl).isOpen_compl
  have hm : p a ∈ (p '' (f ⁻¹' U)ᶜ)ᶜ := by
    rintro ⟨b,hb,he⟩
    exact hb (show f b ∈ U from (ha b he).symm ▸ hu')
  obtain ⟨W,hw,cl,sw⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hm)
  obtain ⟨T,ht,ct,st⟩ := locallyConnectedSpace_iff_connected_subsets.mp ‹LocallyConnectedSpace Y› _ _ hw
  have hh : IsConnected (p ⁻¹' closure T) :=
    hp.pull isClosed_closure ⟨⟨p a,subset_closure (mem_of_mem_nhds ht)⟩,ct.closure⟩
  have hn : p ⁻¹' closure T ∈ 𝓝 a := hp.1.continuousAt (mem_of_superset ht subset_closure)
  refine mem_of_superset hn (fun b hb => (hh.2.image f hf.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem f (mem_of_mem_nhds hn)) ?_ (mem_image_of_mem f hb))
  rintro _ ⟨c,hc,rfl⟩
  by_contra hn'
  exact sw (closure_minimal st cl hc) ⟨c,hn',rfl⟩

end Roll

namespace Roll
open Set Topology Filter Metric
open scoped unitInterval

def spin (t : ℝ) : Circle := Circle.exp (t*Real.pi)
def time (r : I) := (r:ℝ) / (1 - (r:ℝ))
def thread := {p : I × Circle | p.1 = 1 ∨ p.2 = spin (time p.1)}
abbrev P := ↥thread

lemma spin_cont : Continuous spin := by unfold spin; fun_prop

lemma thread_closed : IsClosed thread := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  simp only [thread,mem_compl_iff,mem_ofPred_eq,not_or] at hp
  have hh : ContinuousAt (fun x : I × Circle => spin (time x.1)) p := by
    apply spin_cont.continuousAt.comp
    unfold time
    exact (continuous_subtype_val.comp continuous_fst).continuousAt.div
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousAt
      (sub_ne_zero.mpr (Ne.symm (fun e => hp.1 (Subtype.ext e))))
  filter_upwards [continuous_fst.continuousAt (isOpen_ne.mem_nhds hp.1),
    (continuous_snd.continuousAt.prodMk_nhds hh)
      (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds (show (p.2,spin (time p.1)) ∈
        {x : Circle × Circle | x.1 ≠ x.2} from hp.2))] with x hx hy
  exact fun h => h.elim hx hy

instance : CompactSpace P := isCompact_iff_compactSpace.mp thread_closed.isCompact

def rad (p : P) := p.val.1
def ph (p : P) := p.val.2
lemma rad_cont : Continuous rad := by unfold rad; fun_prop
lemma ph_cont : Continuous ph := by unfold ph; fun_prop

lemma rad_good : Good rad := by
  refine ⟨rad_cont,fun r => ?_⟩
  by_cases h : r = 1
  · subst r
    let j (a : Circle) : P := ⟨(1,a), Or.inl rfl⟩
    have eq : rad ⁻¹' {1} = range j := by
      ext ⟨⟨u,a⟩,hu⟩
      change u = 1 ↔ _
      constructor
      · rintro rfl; exact ⟨a,rfl⟩
      · rintro ⟨v,hv⟩
        exact (congrArg rad hv).symm
    rw [eq]
    exact isConnected_range (by unfold j; fun_prop)
  · let a : P := ⟨(r,spin (time r)),Or.inr rfl⟩
    have eq : rad ⁻¹' {r} = {a} := by
      ext ⟨⟨u,b⟩,hu⟩
      change u = r ↔ _
      constructor
      · rintro rfl; exact Subtype.ext (Prod.ext rfl (hu.resolve_left h))
      · intro he; exact congrArg rad (show _ = a from he)
    rw [eq]
    exact isConnected_singleton

def rotate (a : Circle) (v : S) : S :=
  ⟨(a:ℂ) • v.val, mem_sphere_zero_iff_norm.mpr (by rw [norm_smul,Circle.norm_coe,
    mem_sphere_zero_iff_norm.mp v.property,one_mul])⟩

lemma rot_cont : Continuous (fun x : Circle × S => rotate x.1 x.2) := by
  unfold rotate
  fun_prop

def view (p : P × L) := rotate (ph p.1) (q p.2)
lemma view_cont : Continuous view := rot_cont.comp
  ((ph_cont.comp continuous_fst).prodMk (q_cont.comp continuous_snd))

lemma vi_good : Good (fun p : P × L => (p.1,view p)) := by
  refine ⟨continuous_fst.prodMk view_cont, fun ⟨t,v⟩ => ?_⟩
  have eq : (fun p : P × L => (p.1,view p)) ⁻¹' {(t,v)} =
      {t} ×ˢ (q ⁻¹' {rotate (ph t)⁻¹ v}) := by
    ext ⟨s,u⟩
    simp only [mem_preimage,mem_singleton_iff, Prod.mk.injEq,mem_prod]
    refine and_congr_right (fun h => ?_)
    subst s
    change rotate (ph t) (q u) = v ↔ _
    simp only [Subtype.ext_iff, rotate,Circle.coe_inv]
    constructor
    · intro he; rw [← he, inv_smul_smul₀ (Circle.coe_ne_zero _)]
    · intro he; rw [he, smul_inv_smul₀ (Circle.coe_ne_zero _)]
  rw [eq]
  exact isConnected_singleton.prod (q_connected _)


lemma obs_good : Good (fun p : P × L => (rad p.1,view p)) :=
  (rad_good.keep S).comp vi_good

abbrev Floor := (I × L) × S
abbrev Wall := (P × L) × I
abbrev Ambient := I × E × V × I

def mark (r : I) (l : L) (v : V) (z : I) : Ambient :=
  (r, ((r:ℝ)*(1-(r:ℝ))) • l.val, (r:ℝ) • v,z)
def floorPt (b : Floor) := mark b.1.1 b.1.2 b.2.val 0
def wallPt (w : Wall) := mark (rad w.1.1) w.1.2 (view w.1).val w.2

lemma floor_cont : Continuous floorPt := by unfold floorPt mark; fun_prop
lemma wall_cont : Continuous wallPt := by
  have hv : Continuous (fun w : Wall => (view w.1).val) := continuous_subtype_val.comp (view_cont.comp continuous_fst)
  have hr : Continuous (fun w : Wall => rad w.1.1) := rad_cont.comp continuous_fst.fst
  unfold wallPt mark
  fun_prop

def space := range floorPt ∪ range wallPt
abbrev X := ↥space
instance : CompactSpace X := isCompact_iff_compactSpace.mp
  ((isCompact_range floor_cont).union (isCompact_range wall_cont))

def base (b : Floor) : X := ⟨floorPt b,.inl ⟨b,rfl⟩⟩
def wall (w : Wall) : X := ⟨wallPt w,.inr ⟨w,rfl⟩⟩
lemma base_c : Continuous base := floor_cont.subtype_mk _
lemma wall_c : Continuous wall := wall_cont.subtype_mk _

lemma casesX (x : X) : (∃ b, base b = x) ∨ ∃ w, wall w = x := by
  rcases x.property with ⟨b,hb⟩|⟨w,hw⟩
  · exact .inl ⟨b,Subtype.ext hb⟩
  · exact .inr ⟨w,Subtype.ext hw⟩

lemma test_open (U : Set X) (h : IsOpen (base ⁻¹' U)) (k : IsOpen (wall ⁻¹' U)) :
    IsOpen U := by
  have he : Uᶜ = base '' (base ⁻¹' U)ᶜ ∪ wall '' (wall ⁻¹' U)ᶜ := by
    refine le_antisymm (fun x hx => ?_) ?_
    · rcases casesX x with ⟨b,rfl⟩|⟨w,rfl⟩
      · exact .inl ⟨b,hx,rfl⟩
      · exact .inr ⟨w,hx,rfl⟩
    · rintro _ (⟨b,hb,rfl⟩|⟨w,hw,rfl⟩)
      · exact hb
      · exact hw
  rw [← isClosed_compl_iff,he]
  exact (base_c.isClosedMap _ h.isClosed_compl).union (wall_c.isClosedMap _ k.isClosed_compl)

lemma roll_lc : LocallyConnectedSpace X := by
  let : LocallyConnectedSpace I := interval_lc
  let : LocallyConnectedSpace L := ball_lc
  let : LocallyConnectedSpace S := sphere_lc
  refine locallyConnectedSpace_iff_connectedComponentIn_open.mpr fun U hU x _ =>
    test_open _ (isOpen_iff_mem_nhds.mpr fun b hb => ?_) (isOpen_iff_mem_nhds.mpr fun w hw => ?_)
  · rw [connectedComponentIn_eq (show base b ∈ connectedComponentIn U x from hb)]
    exact near (p := id) ⟨continuous_id,fun y => isConnected_singleton⟩ base_c b
      (fun a h => congrArg base h) hU (connectedComponentIn_subset _ _ hb)
  · rw [connectedComponentIn_eq (show wall w ∈ connectedComponentIn U x from hw)]
    have hw' : wall w ∈ U := connectedComponentIn_subset _ _ hw
    by_cases hr : rad w.1.1 = 1
    · apply near (obs_good.keep I) wall_c w _ hU hw'
      rintro ⟨⟨t,l⟩,z⟩ he
      simp only [Prod.mk.injEq] at he
      apply Subtype.ext
      change mark (rad t) l (view (t,l)).val z = wallPt w
      simp [wallPt,mark,he.1.1,he.1.2,he.2,hr]
    · apply near ((rad_good.keep L).keep I) wall_c w _ hU hw'
      rintro ⟨⟨t,l⟩,z⟩ he
      simp only [Prod.mk.injEq] at he
      have ht : t = w.1.1 := by
        apply Subtype.ext
        apply Prod.ext he.1.1
        exact (t.property.resolve_left (he.1.1 ▸ hr : rad t ≠ 1)).trans
          ((congrArg (fun r => spin (time r)) he.1.1).trans
            (w.1.1.property.resolve_left hr).symm)
      rw [ht, he.1.2, he.2]

end Roll

namespace Roll
open Set Topology Filter Metric
open scoped unitInterval

def scale {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : I) (x : B F) : B F :=
  ⟨(a:ℝ) • x.val,mem_closedBall_zero_iff.mpr (by
    rw [norm_smul_of_nonneg a.property.1]
    exact mul_le_one₀ a.property.2 (norm_nonneg _) (bound x))⟩

def origin {F : Type} [NormedAddCommGroup F] : B F := ⟨0,by simp⟩


lemma flatten (x : X) (a : I) :
    (x.val.1,x.val.2.1,x.val.2.2.1,a * x.val.2.2.2) ∈ space := by
  rcases casesX x with ⟨b,rfl⟩ | ⟨w,rfl⟩
  · change (_,_,_,a * (0:I)) ∈ _
    rw [mul_zero]
    exact (base b).property
  · exact (wall (w.1,a * w.2)).property

lemma reduce (x : X) (a : I) :
    (x.val.1,(a:ℝ) • x.val.2.1,x.val.2.2.1, (0:I)) ∈ space := by
  have aux (r : I) (l : L) (v : S) :
      (r,(a:ℝ) • (((r:ℝ)*(1-(r:ℝ))) • l.val),(r:ℝ) • v.val,(0:I)) ∈ space := by
    rw [smul_comm (a:ℝ) _ l.val]
    exact (base ((r,scale a l),v)).property
  rcases casesX x with ⟨b,rfl⟩ | ⟨w,rfl⟩
  · exact aux b.1.1 b.1.2 b.2
  · exact aux (rad w.1.1) w.1.2 (view w.1)

def shrink (x : X) (a : I) : X :=
  ⟨(a * x.val.1,0,(a:ℝ) • x.val.2.2.1,0),by
    have aux (r : I) (v : S) :
        (a * r, (0:E),(a:ℝ) • ((r:ℝ) • v.val),(0:I)) ∈ space := by
      have hh := (base ((a * r,origin),v)).property
      rw [smul_smul]
      simp only [base,floorPt,mark,origin,smul_zero] at hh
      exact hh
    rcases casesX x with ⟨b,rfl⟩|⟨w,rfl⟩
    · exact aux b.1.1 b.2
    · exact aux (rad w.1.1) (view w.1)⟩

def tip : X := base ((0,origin),q origin)

lemma contract : ContractibleSpace X := by
  let f : C(X,X) := ⟨fun x => ⟨_,flatten x 0⟩,by fun_prop⟩
  let g : C(X,X) := ⟨fun x => shrink x 1, by unfold shrink; fun_prop⟩
  have h : (ContinuousMap.id X).Homotopic f := by
    refine ⟨⟨⟨fun p => ⟨_,flatten p.2 (σ p.1)⟩,by fun_prop⟩,?_,?_⟩⟩
    · intro x; apply Subtype.ext; simp
    · intro x; apply Subtype.ext; simp [f]
  have k : f.Homotopic g := by
    refine ⟨⟨⟨fun p => ⟨_,reduce p.2 (σ p.1)⟩,by fun_prop⟩,?_,?_⟩⟩
    · intro x; apply Subtype.ext; simp [f]
    · intro x; apply Subtype.ext; simp [g,shrink]
  have m : g.Homotopic (ContinuousMap.const X (tip)) := by
    refine ⟨⟨⟨fun p => shrink p.2 (σ p.1),by unfold shrink; fun_prop⟩,?_,?_⟩⟩
    · intro x; simp [g]
    · intro x; apply Subtype.ext; simp [shrink,tip,base,floorPt,mark]
  exact (contractible_iff_id_nullhomotopic X).mpr ⟨tip,h.trans (k.trans m)⟩
end Roll

namespace Roll
open Set Topology Filter Metric
open scoped unitInterval

lemma denom (r : I) : 0 < max (r:ℝ) (1-r) := by
  linarith [le_max_left (r:ℝ) (1-r),le_max_right (r:ℝ) (1-r)]

def cap (r : I) : I :=
  ⟨(r:ℝ)/max (r:ℝ) (1-r),div_nonneg r.property.1 (denom r).le,
    (div_le_one (denom r)).mpr (le_max_left ..)⟩

lemma cap_cont : Continuous cap := by
  apply Continuous.subtype_mk
  exact Continuous.div₀ continuous_subtype_val (by fun_prop) fun r => (denom r).ne'

@[simp] lemma cap_zero : cap 0 = 0 := by apply Subtype.ext; simp [cap]
@[simp] lemma cap_one : cap 1 = 1 := by apply Subtype.ext; norm_num [cap]

lemma cap_small (r : I) (h : cap r ≠ 1) : (1-(r:ℝ)) * (cap r:ℝ) = r := by
  have lt : (r:ℝ) < 1-r := by
    by_contra! hh
    apply h
    apply Subtype.ext
    have := denom r
    rw [max_eq_left hh] at this
    simp [cap,max_eq_left hh,this.ne']
  change _ * ((r:ℝ)/max (r:ℝ) (1-r)) = _
  rw [max_eq_right lt.le,mul_div_cancel₀ _ (by linarith [r.property.1] : 1 - (r:ℝ) ≠ 0)]

def inc (r z : I) : ℝ := (z:ℝ)*(1+(cap r:ℝ)) - (cap r:ℝ)
def offset (r z : I) : ℝ := (1-(r:ℝ)) * inc r z
lemma inc_cont : Continuous (fun x : I × I => inc x.1 x.2) := by
  have h := continuous_subtype_val.comp (cap_cont.comp (continuous_fst (Y := I)))
  exact ((continuous_subtype_val.comp continuous_snd).mul (continuous_const.add h)).sub h

lemma numer (r z : I) : 0 ≤ (r:ℝ) + offset r z := by
  have h : (1-(r:ℝ)) * (cap r:ℝ) ≤ r := by
    by_cases h : cap r = 1
    · have he : (cap r:ℝ) = 1 := by rw [h]; rfl
      have ha := (div_eq_one_iff_eq (denom r).ne').mp he
      rw [he,mul_one]
      exact (le_max_right _ _).trans ha.ge
    exact (cap_small r h).le
  unfold offset inc
  rw [mul_sub]
  have := mul_nonneg (sub_nonneg.mpr r.property.2)
    (mul_nonneg z.property.1 (add_nonneg zero_le_one (cap r).property.1))
  linarith

lemma pos (r z : I) : 0 < 1 + offset r z := by
  by_cases h : r = 1
  · simp [h,offset]
  have hr : (r:ℝ) < 1 := r.property.2.lt_of_ne (fun he => h (Subtype.ext he))
  linarith [numer r z]

def move (r z : I) : I :=
  ⟨((r:ℝ)+offset r z)/(1+offset r z),div_nonneg (numer r z) (pos r z).le,
   (div_le_one (pos r z)).mpr (add_le_add_left r.property.2 _)⟩

lemma turn (r z : I) (h : r ≠ 1) : time (move r z) = time r + inc r z := by
  have hr : (1-(r:ℝ)) ≠ 0 := sub_ne_zero.mpr (Ne.symm (fun he => h (Subtype.ext he)))
  have hp := (pos r z).ne'
  unfold time move
  dsimp only
  rw [show 1 - ((r:ℝ)+offset r z)/(1+offset r z) = (1-r)/(1+offset r z) by
        field_simp; ring, div_div_div_cancel_right₀ hp]
  unfold offset
  field_simp

@[simp] lemma move_one (z : I) : move 1 z = 1 := by apply Subtype.ext; simp [move,offset]
@[simp] lemma inc_zero (r : I) : inc r 0 = -(cap r:ℝ) := by simp [inc]
@[simp] lemma inc_one (r : I) : inc r 1 = 1 := by simp [inc]

lemma stop (r : I) (h : cap r ≠ 1) : move r 0 = 0 := by
  apply Subtype.ext
  simp [move,offset,cap_small r h]

def rise (r z : I) : I := σ ((cap r * σ z) * σ z)

lemma rises (r z : I) (h : rise r z = z) : z = 1 ∨ z = 0 ∧ cap r = 1 := by
  have he : 1 - (cap r:ℝ)*(1-(z:ℝ))*(1-(z:ℝ)) = z := congrArg Subtype.val h
  by_cases hz : (z:ℝ) = 1
  · exact .inl (Subtype.ext hz)
  have he' : (cap r:ℝ)*(1-(z:ℝ)) = 1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hz) : 1 - (z:ℝ) ≠ 0)
    linarith
  have hcap : (cap r:ℝ) = 1 := by
    nlinarith [(cap r).property.2, mul_nonneg (cap r).property.1 z.property.1]
  rw [hcap] at he'
  exact .inr ⟨Subtype.ext (show (z:ℝ) = 0 by linarith),Subtype.ext hcap⟩


lemma fixed_rad (r z : I) (h : move r z = r) (hz : rise r z = z) :
    r = 1 ∧ (inc r z = 1 ∨ inc r z = -1) := by
  have he : inc r z = 1 ∨ inc r z = -1 := by
    rcases rises r z hz with hh|⟨hh,hc⟩
    · exact .inl (hh.symm ▸ inc_one r)
    · right; rw [hh,inc_zero,hc]; rfl
  refine ⟨?_,he⟩
  by_contra hn
  have e := turn r z hn
  rw [h] at e
  rcases he with he|he <;> linarith

lemma mv_cont : Continuous (fun x : I × I => move x.1 x.2) := by
  have ho : Continuous (fun x : I × I => offset x.1 x.2) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul inc_cont
  exact (( (continuous_subtype_val.comp continuous_fst).add ho).div₀ (continuous_const.add ho)
    (fun x => (pos x.1 x.2).ne')).subtype_mk _

lemma ri_cont : Continuous (fun x : I × I => rise x.1 x.2) :=
  unitInterval.continuous_symm.comp (((cap_cont.comp continuous_fst).mul
    (unitInterval.continuous_symm.comp continuous_snd)).mul
      (unitInterval.continuous_symm.comp continuous_snd))

def advance (p : P) (z : I) : P :=
  ⟨(move (rad p) z,spin (inc (rad p) z) * ph p),by
    by_cases h : rad p = 1
    · left; exact h.symm ▸ move_one z
    right
    change spin (inc (rad p) z) * ph p = spin (time (move (rad p) z))
    rw [turn _ _ h,show ph p = spin (time (rad p)) from p.property.resolve_left h]
    unfold spin
    rw [add_mul,Circle.exp_add,mul_comm]⟩

lemma advance_cont : Continuous (fun x : P × I => advance x.1 x.2) := by
  have h : Continuous (fun x : P × I => (rad x.1,x.2)) := (rad_cont.comp continuous_fst).prodMk continuous_snd
  exact ((mv_cont.comp h).prodMk ((spin_cont.comp (inc_cont.comp h)).mul
    (ph_cont.comp continuous_fst))).subtype_mk _

lemma spin_sign {t : ℝ} (h : t = 1 ∨ t = -1) : (spin t:ℂ) = -1 := by
  rcases h with rfl|rfl <;> simp [spin,Circle.coe_exp, Complex.exp_pi_mul_I]

end Roll

namespace Roll
open Set Topology Filter Metric
open scoped unitInterval

def out (r : I) (l : L) (v : S) (z : I) : Ambient :=
  mark (move r z) (scale (cap r) l)
    (if cap r = 1 then (spin (inc r z):ℂ) • v.val
     else (spin (time (move r z)):ℂ) • (q (scale (cap r) l)).val) (rise r z)

lemma out_eq {r s : I} {l k : L} {v u : S} {z y : I}
    (h : mark r l v.val z = mark s k u.val y) : out r l v z = out s k u y := by
  simp only [mark,Prod.mk.injEq] at h
  obtain ⟨rfl,hl,hv,rfl⟩ := h
  by_cases hr : r = 0
  · subst r
    simp [out,scale]
  have hr0 : (r:ℝ) ≠ 0 := fun h => hr (Subtype.ext h)
  have he : v = u := Subtype.ext (smul_right_injective V hr0 hv)
  subst u
  by_cases hr' : r = 1
  · subst r; simp [out,mark]
  have hp := mul_ne_zero hr0 (sub_ne_zero.mpr (Ne.symm (fun h => hr' (Subtype.ext h))))
  rw [show l = k from Subtype.ext (smul_right_injective E hp hl)]

lemma out_ne (r : I) (l : L) (v : S) (z : I) : out r l v z ≠ mark r l v.val z := by
  intro h
  obtain ⟨hr,_,hv,hz⟩ := (show move r z = r ∧ _ ∧ _ ∧ rise r z = z by
    simpa only [out,mark,Prod.mk.injEq] using h)
  obtain ⟨hr1,hs⟩ := fixed_rad r z hr hz
  rw [hr, if_pos (by rw [hr1,cap_one]), spin_sign hs, neg_one_smul, hr1] at hv
  have hh : -v.val = v.val := by simpa using hv
  have hn := mem_sphere_zero_iff_norm.mp v.property
  rw [neg_eq_self.mp hh,norm_zero] at hn
  exact zero_ne_one hn

def bottom (b : Floor) : X :=
  ⟨mark (move b.1.1 0) (scale (cap b.1.1) b.1.2) (-b.2.val) (rise b.1.1 0), by
    by_cases h : cap b.1.1 = 1
    · have h0 : rise b.1.1 0 = 0 := by simp [rise,h]
      rw [h0]
      exact (base ((move b.1.1 0,scale (cap b.1.1) b.1.2),⟨-b.2.val,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_neg,mem_sphere_zero_iff_norm.mp b.2.property])⟩)).property
    · rw [stop _ h]
      let p : P := ⟨(0,spin (time 0)),.inr rfl⟩
      have hw := (wall ((p,origin),rise b.1.1 0)).property
      simpa [wall,wallPt,p,rad,mark] using hw⟩

lemma bottom_out (b : Floor) :
    (bottom b).val = out b.1.1 b.1.2 b.2 0 := by
  by_cases h : cap b.1.1 = 1
  · simp only [bottom,out]
    rw [if_pos h, inc_zero, h, spin_sign (t := -((1:I):ℝ)) (Or.inr rfl),neg_one_smul]
  · simp [bottom,out,mark,stop _ h]

def upper (w : Wall) : X :=
  wall ((advance w.1.1 w.2,scale (cap (rad w.1.1)) w.1.2), rise (rad w.1.1) w.2)

lemma upper_out (w : Wall) :
    (upper w).val = out (rad w.1.1) w.1.2 (view w.1) w.2 := by
  let r := rad w.1.1
  change mark (move r w.2) (scale (cap r) w.1.2)
    (((spin (inc r w.2) * ph w.1.1 : Circle):ℂ) • (q (scale (cap r) w.1.2)).val)
    (rise r w.2) = out r w.1.2 (view w.1) w.2
  unfold out
  by_cases h : cap r = 1
  · have hs : scale (cap r) w.1.2 = w.1.2 := by rw [h]; ext <;> simp [scale]
    rw [if_pos h,hs,Circle.coe_mul,mul_smul]
    rfl
  · have hr : r ≠ 1 := fun e => h (by rw [e,cap_one])
    have hp : ph w.1.1 = spin (time r) := w.1.1.property.resolve_left hr
    rw [if_neg h,hp,turn r w.2 hr, add_comm (time r)]
    unfold spin
    rw [add_mul,Circle.exp_add]


lemma sc_cont : Continuous (fun x : I × L => scale x.1 x.2) :=
  ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

lemma upper_cont : Continuous upper := by
  have ha : Continuous (fun w : Wall => advance w.1.1 w.2) :=
    advance_cont.comp (continuous_fst.fst.prodMk continuous_snd)
  have hc : Continuous (fun w : Wall => scale (cap (rad w.1.1)) w.1.2) :=
    sc_cont.comp ((cap_cont.comp (rad_cont.comp continuous_fst.fst)).prodMk continuous_fst.snd)
  have hz : Continuous (fun w : Wall => rise (rad w.1.1) w.2) :=
    ri_cont.comp ((rad_cont.comp continuous_fst.fst).prodMk continuous_snd)
  exact wall_c.comp ((ha.prodMk hc).prodMk hz)

lemma bottom_cont : Continuous bottom := by
  have hm : Continuous (fun b : Floor => move b.1.1 0) :=
    mv_cont.comp (continuous_fst.fst.prodMk continuous_const)
  have hc : Continuous (fun b : Floor => scale (cap b.1.1) b.1.2) :=
    sc_cont.comp ((cap_cont.comp continuous_fst.fst).prodMk continuous_fst.snd)
  have hz : Continuous (fun b : Floor => rise b.1.1 0) :=
    ri_cont.comp (continuous_fst.fst.prodMk continuous_const)
  have hr := continuous_subtype_val.comp hm
  exact (hm.prodMk (((hr.mul (continuous_const.sub hr)).smul
    (continuous_subtype_val.comp hc)).prodMk ((hr.smul
      (continuous_subtype_val.comp continuous_snd).neg).prodMk hz))).subtype_mk _

lemma escape : ∃ f : X → X, Continuous f ∧ ∀ x, f x ≠ x := by
  let R (x y : X) := ∃ (r : I) (l : L) (v : S) (z : I),
    x.val = mark r l v.val z ∧ y.val = out r l v z
  have rb (b : Floor) : R (base b) (bottom b) :=
    ⟨_,_,_,_,rfl,bottom_out b⟩
  have rw' (w : Wall) : R (wall w) (upper w) :=
    ⟨_,_,_,_,rfl,upper_out w⟩
  have total (x : X) : ∃ y, R x y := by
    rcases casesX x with ⟨b,rfl⟩|⟨w,rfl⟩
    · exact ⟨_,rb b⟩
    · exact ⟨_,rw' w⟩
  choose f hf using total
  have uniq {x y : X} (h : R x y) : f x = y := by
    obtain ⟨r,l,v,z,hx,he⟩ := hf x
    obtain ⟨s,k,u,t,hx',he'⟩ := h
    exact Subtype.ext (he.trans ((out_eq (hx.symm.trans hx')).trans he'.symm))
  refine ⟨f,continuous_def.mpr (fun U hu => test_open _ ?_ ?_),fun x h => ?_⟩
  · rw [← preimage_comp,show f ∘ base = bottom from funext (fun b => uniq (rb b))]
    exact hu.preimage bottom_cont
  · rw [← preimage_comp,show f ∘ wall = upper from funext (fun w => uniq (rw' w))]
    exact hu.preimage upper_cont
  · obtain ⟨r,l,v,z,hx,he⟩ := hf x
    rw [h,hx] at he
    exact out_ne r l v z he.symm

end Roll

theorem Roll.lifted.{u} : ∃ (Y : Type u) (_ : MetricSpace Y), CompactSpace Y ∧
    ConnectedSpace Y ∧ LocallyConnectedSpace Y ∧ ContractibleSpace Y ∧
    ∃ f : Y → Y, Continuous f ∧ ∀ x, f x ≠ x := by
  let : LocallyConnectedSpace Roll.X := Roll.roll_lc
  let : ContractibleSpace Roll.X := Roll.contract
  let e : ULift.{u} Roll.X ≃ₜ Roll.X := Homeomorph.ulift
  let : ContractibleSpace (ULift.{u} Roll.X) := e.contractibleSpace
  obtain ⟨f,hf,hn⟩ := Roll.escape
  refine ⟨ULift.{u} Roll.X, inferInstance, inferInstance, inferInstance,
    e.locallyConnectedSpace, e.contractibleSpace, fun y => ULift.up (f y.down),
    continuous_uliftUp.comp (hf.comp continuous_uliftDown), ?_⟩
  exact fun x hx => hn x.down (congrArg ULift.down hx)

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448657.main) := by
  intro h
  obtain ⟨Y,m,c,d,l,k,f,hf,hn⟩ := Roll.lifted
  obtain ⟨x,hx⟩ := @h Y m c d l k f hf
  exact hn x hx
