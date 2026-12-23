import OMAStatements.S_mo_88645

/-!
We use the Hartman–Mycielski idea of embedding a group as constant functions.
The L¹ cone is contractible by cutting off functions at a moving time.
For the quotient we prove small loop lifting by controlled approximation and
completeness, then compute components of all iterated loop groups. The product
of the resulting spaces realizes the abelian nonnegative Heisenberg part.
-/


noncomputable section
namespace Deloop
open scoped unitInterval Topology
open Filter
variable {E B A : Type} [NormedAddCommGroup E] [NormedAddCommGroup B] [NormedAddCommGroup A]

def loops (E : Type) [NormedAddCommGroup E] : AddSubgroup C(I,E) where
  carrier := {f | f 0 = 0 ∧ f 1 = 0}
  zero_mem' := ⟨rfl,rfl⟩
  add_mem' := by rintro f g ⟨h,i⟩ ⟨j,k⟩; exact ⟨by simp [h,j],by simp [i,k]⟩
  neg_mem' := by rintro f ⟨h,i⟩; exact ⟨by simp [h],by simp [i]⟩

instance [CompleteSpace E] : CompleteSpace ↥(loops E) := by
  refine @IsClosed.completeSpace_coe _ _ _ _ ?_
  change IsClosed ({f : C(I,E) | f 0 = 0} ∩ {f : C(I,E) | f 1 = 0})
  exact (isClosed_eq (continuous_eval_const 0) continuous_const).inter
    (isClosed_eq (continuous_eval_const 1) continuous_const)

def liftMap (q : E →ₜ+ B) : ↥(loops E) →ₜ+ ↥(loops B) where
  toFun f := ⟨⟨fun t => q (f.val t),by fun_prop⟩,by
    obtain ⟨h,i⟩ := f.property
    exact ⟨by change q (f.val 0) = 0; rw [h,map_zero],
      by change q (f.val 1) = 0; rw [i,map_zero]⟩⟩
  map_zero' := by ext; exact map_zero q
  map_add' := by intros; ext; exact map_add q _ _
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ↥(loops E) × I => q (z.1.val z.2))
    fun_prop

def Small (q : E →ₜ+ B) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ b : B, ‖b‖ < δ → ∃ e : E, q e = b ∧ ‖e‖ < ε

def Local (E : Type) [NormedAddCommGroup E] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ b : E, ‖b‖ < δ →
    ∃ f : C(I,E), f 0 = 0 ∧ f 1 = b ∧ ∀ t, ‖f t‖ < ε

theorem exact_of_approx [CompleteSpace E] (q : E →ₜ+ B)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ b : B, ‖b‖ < δ →
      ∀ η : ℝ, 0 < η → ∃ e : E, ‖q e - b‖ < η ∧ ‖e‖ < ε) : Small q := by
  intro ε hε
  let r (n : ℕ) := ε / 4 * (1 / 2 : ℝ) ^ n
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  choose δ hd H using fun n => ha _ (hr n)
  refine ⟨δ 0,hd 0,?_⟩
  intro b hb
  let P (n : ℕ) (x : E) := ‖b - q x‖ < δ n
  have step (n : ℕ) (x : E) (hx : P n x) :
      ∃ y : E, P (n+1) y ∧ dist x y ≤ r n ∧ ‖b - q y‖ < r n := by
    obtain ⟨z,hz,he⟩ := H n _ hx _ (lt_min (hd (n+1)) (hr n))
    have eq : ‖b - q (x+z)‖ = ‖q z - (b - q x)‖ := by
      rw [map_add,← norm_neg (q z - _), show -(q z - (b - q x)) = b - (q x + q z) by abel]
    exact ⟨x+z,by unfold P; rw [eq]; exact (lt_min_iff.mp hz).1,
      by simpa [dist_eq_norm] using he.le,by rw [eq]; exact (lt_min_iff.mp hz).2⟩
  choose! nextE hp hu hv using step
  let f : ℕ → E := Nat.rec 0 nextE
  have hf : ∀ n, P n (f n) := by
    intro n
    induction n with
    | zero => simpa [P,f] using hb
    | succ n ih => exact hp n _ ih
  have hsum : HasSum r (ε/2) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).mul_left (ε/4) using 1
    all_goals first | rfl | (norm_num; ring)
  have bound (n : ℕ) : dist (f n) (f (n+1)) ≤ r n := hu n _ (hf n)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ bound hsum.summable)
  refine ⟨x,?_,?_⟩
  · have hzero : Tendsto (fun n => ‖b - q (f (n+1))‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ => norm_nonneg _) (fun n => (hv n _ (hf n)).le)
        hsum.summable.tendsto_atTop_zero
    have he := tendsto_nhds_unique ((tendsto_const_nhds (x := b) |>.sub
      (q.continuous.continuousAt.tendsto.comp (hx.comp (tendsto_add_atTop_nat 1)))).norm) hzero
    exact (sub_eq_zero.mp (norm_eq_zero.mp he)).symm
  · have h := dist_le_tsum_of_dist_le_of_tendsto _ bound hsum.summable hx 0
    simp only [zero_add] at h
    rw [hsum.tsum_eq] at h
    have h' : ‖x‖ ≤ ε/2 := by simpa [f] using h
    linarith

theorem interpolate {a b : I} (hab : a < b) :
    ∃ f : C(I,I), f a = 0 ∧ f b = 1 := by
  have h : (0:ℝ) < b.val-a.val := sub_pos.mpr hab
  refine ⟨⟨fun t => Set.projIcc 0 1 zero_le_one ((t.val-a.val)/(b.val-a.val)),
    continuous_projIcc.comp (by fun_prop)⟩, ?_, ?_⟩
  · apply Set.projIcc_of_le_left zero_le_one
    simp
  · apply Set.projIcc_of_right_le zero_le_one
    rw [div_self h.ne']

theorem tri (a b c : E) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by simpa [dist_eq_norm] using dist_triangle a b c

theorem approxPath (q : E →ₜ+ B) (f : ↥(loops B)) (y : I → E)
    (y0 : y 0 = 0) (y1 : y 1 = 0)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (step : ∃ d : ℝ, 0 < d ∧ ∀ a b : I, ‖f.val b - f.val a‖ < d →
      ∃ p : C(I,E), p 0 = y a ∧ p 1 = y b ∧ ∀ t, ‖p t‖ < ε ∧ ‖q (p t) - f.val a‖ < η/2) :
    ∃ g : ↥(loops E), ‖liftMap q g - f‖ ≤ η ∧ ‖g‖ ≤ ε := by
  obtain ⟨d,hd,H⟩ := step
  let c (a : I) := {t : I | ‖f.val t - f.val a‖ < min d (η/2) / 2}
  obtain ⟨s,hs,hm,⟨N,hN⟩,hc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := c) (fun i => isOpen_lt (by fun_prop) continuous_const) (by
      intro t _
      exact Set.mem_iUnion.mpr ⟨t,by change ‖f.val t - f.val t‖ < _; rw [sub_self,norm_zero]; positivity⟩)
  have aux (n : ℕ) : ∃ g : C(I,E), g 0 = 0 ∧ g (s n) = y (s n) ∧
      ∀ t ≤ s n, ‖g t‖ ≤ ε ∧ ‖q (g t) - f.val t‖ ≤ η := by
    induction n with
    | zero =>
      refine ⟨0,rfl,by simp [hs,y0],?_⟩
      intro t ht
      rw [hs] at ht
      have ht' : t = 0 := bot_unique ht
      rw [ht']
      simp [show f.val 0 = 0 from f.property.1,hε.le,hη.le]
    | succ n ih =>
      obtain ⟨g,g0,gn,gh⟩ := ih
      rcases (hm (Nat.le_succ n)).eq_or_lt with he | hl
      · rw [← he]; exact ⟨g,g0,gn,gh⟩
      obtain ⟨i,hi⟩ := hc n
      have near (t : I) (ht : t ∈ Set.Icc (s n) (s (n+1))) :
          ‖f.val t - f.val (s n)‖ < min d (η/2) := by
        have h1 : ‖f.val t - f.val i‖ < min d (η/2)/2 := hi ht
        have h2 : ‖f.val (s n) - f.val i‖ < min d (η/2)/2 := hi ⟨le_rfl,hl.le⟩
        rw [norm_sub_rev] at h2
        linarith [tri (f.val t) (f.val i) (f.val (s n))]
      obtain ⟨p,p0,p1,ph⟩ := H (s n) (s (n+1))
        (lt_min_iff.mp (near _ ⟨hl.le,le_rfl⟩)).1
      obtain ⟨r,r0,r1⟩ := interpolate hl
      let G : C(I,E) := ⟨fun t => if t ≤ s n then g t else p (r t),
        Continuous.if_le g.continuous (p.continuous.comp r.continuous)
          continuous_id continuous_const (by intro t ht; change t = s n at ht; simp [ht,r0,p0,gn])⟩
      refine ⟨G,by simp [G,g0,show (0:I) ≤ s n from bot_le],by simp [G,hl.not_ge,r1,p1],?_⟩
      intro t ht
      change ‖if t ≤ s n then g t else p (r t)‖ ≤ ε ∧ _
      by_cases h : t ≤ s n
      · simpa [G,h] using gh t h
      simp only [G,ContinuousMap.coe_mk,if_neg h]
      refine ⟨(ph _).1.le,?_⟩
      linarith [(ph (r t)).2,
        (lt_min_iff.mp (near t ⟨le_of_not_ge h,ht⟩)).2,
        tri (q (p (r t))) (f.val (s n)) (f.val t),
        norm_sub_rev (f.val (s n)) (f.val t)]
  obtain ⟨g,g0,g1,hg⟩ := aux N
  rw [hN N le_rfl,y1] at g1
  rw [hN N le_rfl] at hg
  let l : ↥(loops E) := ⟨g,g0,g1⟩
  exact ⟨l, ((liftMap q l - f).val.norm_le hη.le).mpr (fun t => (hg t le_top).2),
    (g.norm_le hε.le).mpr (fun t => (hg t le_top).1)⟩


def KernelLocal (q : E →ₜ+ B) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ b : E, q b = 0 → ‖b‖ < δ →
    ∃ f : C(I,E), f 0 = 0 ∧ f 1 = b ∧ ∀ t, q (f t) = 0 ∧ ‖f t‖ < ε

theorem lift_small [CompleteSpace E] (q : E →ₜ+ B) (hq : Small q)
    (he : Local E) (hk : KernelLocal q) : Small (liftMap q) := by
  apply exact_of_approx
  intro ε hε
  obtain ⟨k,hk0,K⟩ := hk (ε/8) (by positivity)
  let r := min (ε/8) (k/4)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ ε/8 := min_le_left _ _
  have hr2 : r ≤ k/4 := min_le_right _ _
  obtain ⟨δ,hd,L⟩ := hq _ hr
  refine ⟨δ,hd,?_⟩
  intro f hf η hη
  have sel (b : B) (hb : ‖b‖ < δ) : ∃ e : E, q e = b ∧ ‖e‖ < r ∧ (b = 0 → e = 0) := by
    by_cases h : b = 0
    · exact ⟨0,by simp [h],by simpa using hr,fun _ => rfl⟩
    obtain ⟨e,h1,h2⟩ := L b hb
    exact ⟨e,h1,h2,fun h' => (h h').elim⟩
  choose y hy hs hz using fun t => sel (f.val t) ((f.val.norm_coe_le_norm t).trans_lt hf)
  suffices ∃ g : ↥(loops E), ‖liftMap q g - f‖ ≤ η/2 ∧ ‖g‖ ≤ ε/2 by
    obtain ⟨g,hg,hg'⟩ := this
    exact ⟨g,hg.trans_lt (half_lt_self hη),hg'.trans_lt (half_lt_self hε)⟩
  apply approxPath q f y (hz 0 f.property.1) (hz 1 f.property.2) (by positivity) (by positivity)
  obtain ⟨ρ,hρ,C⟩ := Metric.continuousAt_iff.mp (q.continuous.continuousAt (x := 0))
    (η/2/2) (by positivity)
  obtain ⟨u,hu,U⟩ := he (min r ρ) (lt_min hr hρ)
  obtain ⟨d,hD,D⟩ := hq (min r u) (lt_min hr hu)
  refine ⟨d,hD,?_⟩
  intro a b hab
  obtain ⟨z,qz,nz⟩ := D _ hab
  obtain ⟨p,p0,p1,pb⟩ := U z (lt_min_iff.mp nz).2
  obtain ⟨v,v0,v1,vb⟩ := K (y b - y a - z) (by simp [hy,qz]) (by
    linarith [norm_sub_le (y b) (y a),norm_sub_le (y b - y a) z,hs a,hs b,(lt_min_iff.mp nz).1])
  refine ⟨ContinuousMap.const I (y a) + p + v, by simp [p0,v0],by simp [p1,v1],?_⟩
  intro t
  simp only [ContinuousMap.add_apply,ContinuousMap.const_apply,map_add,hy,(vb t).1,add_zero,
    add_sub_cancel_left]
  constructor
  · linarith [norm_add_le (y a + p t) (v t), norm_add_le (y a) (p t),
      (vb t).2,hs a,(lt_min_iff.mp (pb t)).1]
  · simpa using C (x := p t) (by simpa using (lt_min_iff.mp (pb t)).2)

structure Exact (i : A →ₜ+ E) (q : E →ₜ+ B) : Prop where
  iso : Isometry i
  ker : ∀ e, q e = 0 ↔ ∃ a, i a = e
  small : Small q

structure Shrink (E : Type) [NormedAddCommGroup E] where
  H : C(I × E,E)
  start : ∀ e, H (0,e) = 0
  stop : ∀ e, H (1,e) = e
  bound : ∀ t e, ‖H (t,e)‖ ≤ ‖e‖

theorem Shrink.zero (s : Shrink E) (t : I) : s.H (t,0) = 0 :=
  norm_le_zero_iff.mp ((s.bound t 0).trans (norm_zero.le))

theorem Shrink.localPath (s : Shrink E) : Local E := by
  intro ε hε
  exact ⟨ε,hε,fun e he => ⟨⟨fun t => s.H (t,e),by fun_prop⟩,s.start e,s.stop e,
    fun t => (s.bound t e).trans_lt he⟩⟩

def Shrink.up (s : Shrink E) : Shrink ↥(loops E) where
  H := ⟨fun z => ⟨⟨fun t => s.H (z.1,z.2.val t),by fun_prop⟩,by
    obtain ⟨h,k⟩ := z.2.property
    exact ⟨by change s.H (_,z.2.val 0) = 0; rw [h,s.zero],
      by change s.H (_,z.2.val 1) = 0; rw [k,s.zero]⟩⟩, by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (I × ↥(loops E)) × I => s.H (z.1.1,z.1.2.val z.2))
    fun_prop⟩
  start := by intro f; ext; exact s.start _
  stop := by intro f; ext; exact s.stop _
  bound := by
    intro t f
    apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
    exact fun u => (s.bound t (f.val u)).trans (f.val.norm_coe_le_norm u)

variable {i : A →ₜ+ E} {q : E →ₜ+ B}

theorem Exact.localPath (h : Exact i q) (s : Shrink E) : Local B := by
  intro ε hε
  obtain ⟨r,hr,H⟩ := Metric.continuousAt_iff.mp (q.continuous.continuousAt (x := 0)) ε hε
  obtain ⟨d,hd,D⟩ := h.small r hr
  refine ⟨d,hd,?_⟩
  intro b hb
  obtain ⟨e,rfl,he⟩ := D b hb
  refine ⟨⟨fun t => q (s.H (t,e)),by fun_prop⟩,by simp [s.start],by simp [s.stop],?_⟩
  intro t
  simpa using H (x := s.H (t,e)) (by simpa using (s.bound t e).trans_lt he)

theorem Exact.pull (h : Exact i q) (g : C(I,E)) (hg : ∀ t, q (g t) = 0) :
    ∃ f : C(I,A), ∀ t, i (f t) = g t := by
  choose f hf using fun t => (h.ker _).mp (hg t)
  have hc : Continuous f := h.iso.isEmbedding.continuous_iff.mpr
    (by rw [show i ∘ f = ⇑g from funext hf]; exact g.continuous)
  exact ⟨⟨f,hc⟩,hf⟩

theorem Exact.up [CompleteSpace E] (h : Exact i q) (s : Shrink E) (ha : Local A) :
    Exact (liftMap i) (liftMap q) := by
  have hi (a : A) : ‖i a‖ = ‖a‖ := by simpa using h.iso.dist_eq a 0
  constructor
  · apply Isometry.of_dist_eq
    intro f g
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    generalize f-g = l
    apply le_antisymm
    · apply (ContinuousMap.norm_le _ (norm_nonneg l)).mpr
      intro t
      exact (hi _).le.trans (l.val.norm_coe_le_norm t)
    · apply (l.val.norm_le (norm_nonneg _)).mpr
      intro t
      exact (hi _).ge.trans ((liftMap i l).val.norm_coe_le_norm t)
  · intro g
    constructor
    · intro hg
      obtain ⟨f,hf⟩ := h.pull g.val (fun t => congrArg (fun z : ↥(loops B) => z.val t) hg)
      refine ⟨⟨f,h.iso.injective ?_,h.iso.injective ?_⟩,?_⟩
      · rw [hf,map_zero i]; exact g.property.1
      · rw [hf,map_zero i]; exact g.property.2
      · ext t; exact hf t
    · rintro ⟨f,rfl⟩
      ext t
      exact (h.ker _).mpr ⟨f.val t,rfl⟩
  · apply lift_small q h.small s.localPath
    intro ε hε
    obtain ⟨δ,hd,D⟩ := ha ε hε
    refine ⟨δ,hd,?_⟩
    intro e he hen
    obtain ⟨a,rfl⟩ := (h.ker e).mp he
    obtain ⟨f,f0,f1,hf⟩ := D a (by rwa [hi] at hen)
    exact ⟨⟨fun t => i (f t),by fun_prop⟩,by simp [f0],by simp [f1],
      fun t => ⟨(h.ker _).mpr ⟨_,rfl⟩,(hi _).le.trans_lt (hf t)⟩⟩

def Iterate (P : ∀ (X : Type) [NormedAddCommGroup X], Prop) :
    ℕ → ∀ (X : Type) [NormedAddCommGroup X], Prop
  | 0, X, _ => P X
  | n+1, X, _ => Iterate P n ↥(loops X)

def Good (X : Type) [NormedAddCommGroup X] := ∀ n, Iterate Local n X

open MeasureTheory

def Null (a : A) := ∃ p : C(I,A), p 0 = 0 ∧ p 1 = a

def Classifies (G : Type) [AddCommGroup G] (A : Type) [NormedAddCommGroup A] :=
  ∃ φ : A →+ G, Function.Surjective φ ∧ ∀ a, φ a = 0 ↔ Null a

theorem Small.range {q : E →ₜ+ B} (h : Small q) (b : B) (hb : Null b) :
    ∃ e, q e = b := by
  obtain ⟨p,p0,p1⟩ := hb
  let R := q.toAddMonoidHom.range
  obtain ⟨δ,hδ,L⟩ := h 1 one_pos
  have ho : IsOpen (R : Set B) := by
    apply R.isOpen_of_mem_nhds (g := 0)
    apply Metric.mem_nhds_iff.mpr
    refine ⟨δ,hδ,?_⟩
    intro z hz
    obtain ⟨e,he,_⟩ := L z (by simpa using hz)
    exact ⟨e,he⟩
  have hc : IsClopen (R : Set B) := ⟨R.isClosed_of_isOpen ho,ho⟩
  have hu := (hc.preimage p.continuous).eq_univ ⟨0,show p 0 ∈ R by rw [p0]; exact R.zero_mem⟩
  rw [← p1]
  exact show (1:I) ∈ p ⁻¹' (R : Set B) by rw [hu]; trivial

def tent (t : I) : I := Set.projIcc 0 1 zero_le_one (min (2*t.val) (2-2*t.val))
def half (t : I) : I := ⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

theorem Small.path (h : Small (liftMap q)) (f : ↥(loops B)) :
    ∃ g : C(I,E), g 0 = 0 ∧ ∀ t, q (g t) = f.val t := by
  have ct : Continuous tent := continuous_projIcc.comp (by fun_prop)
  have t0 : tent 0 = 0 := Set.projIcc_of_le_left zero_le_one (by norm_num)
  have t1 : tent 1 = 0 := Set.projIcc_of_le_left zero_le_one (by norm_num)
  have th (t : I) : tent (half t) = t := by
    unfold tent half
    dsimp
    rw [min_eq_left (by linarith [t.property.2]),show 2*(t.val/2) = t.val by ring]
    exact Set.projIcc_of_mem zero_le_one t.property
  let p : C(I,↥(loops B)) := ⟨fun s => ⟨⟨fun t => f.val (s * tent t),by fun_prop⟩,
    by simp [t0,show f.val 0 = 0 from f.property.1],
    by simp [t1,show f.val 0 = 0 from f.property.1]⟩,by
      apply Continuous.subtype_mk
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : I × I => f.val (z.1 * tent z.2))
      fun_prop⟩
  obtain ⟨g,hg⟩ := h.range (p 1) ⟨p,by ext t; simp [p,show f.val 0 = 0 from f.property.1],rfl⟩
  refine ⟨⟨fun t => g.val (half t),g.val.continuous.comp (by unfold half; fun_prop)⟩,
    by change g.val (half 0) = 0; rw [show half 0 = 0 by ext; simp [half]]; exact g.property.1,?_⟩
  intro t
  have e := congrArg (fun z : ↥(loops B) => z.val (half t)) hg
  change q (g.val (half t)) = f.val (1 * tent (half t)) at e
  rwa [one_mul,th] at e

variable {G : Type} [AddCommGroup G]

theorem classifyUp [CompleteSpace E] (h : Exact i q) (s : Shrink E)
    (ha : Local A) (hc : Classifies G A) : Classifies G ↥(loops B) := by
  obtain ⟨φ,sur,ker⟩ := hc
  have l := (h.up s ha).small
  choose g g0 hg using l.path
  choose a ha' using fun f => (h.ker (g f 1)).mp ((hg f 1).trans f.property.2)
  have unique (f : ↥(loops B)) (p : C(I,E)) (p0 : p 0 = 0)
      (hp : ∀ t, q (p t) = f.val t) (b : A) (hb : i b = p 1) : φ (a f) = φ b := by
    obtain ⟨v,hv⟩ := h.pull (g f - p) (by intro t; simp [hg,hp])
    rw [← sub_eq_zero,← map_sub,ker]
    refine ⟨v,h.iso.injective ?_,h.iso.injective ?_⟩
    · rw [hv,map_zero i]; simp [g0,p0]
    · rw [hv,map_sub,ha',hb]; rfl
  let ψ : ↥(loops B) →+ G := {
    toFun := fun f => φ (a f)
    map_zero' := (unique 0 0 rfl (by intro t; exact map_zero q) 0 (map_zero i)).trans (map_zero φ)
    map_add' := by
      intro f k
      rw [← map_add]
      exact unique _ (g f + g k) (by simp [g0]) (by intro t; simp [hg])
        _ (by simp [ha']) }
  refine ⟨ψ,?_,?_⟩
  · intro y
    obtain ⟨b,rfl⟩ := sur y
    let f : ↥(loops B) := ⟨⟨fun t => q (s.H (t,i b)),by fun_prop⟩,
      by simp [s.start],by simpa [s.stop] using (h.ker (i b)).mpr ⟨b,rfl⟩⟩
    exact ⟨f,unique f ⟨fun t => s.H (t,i b),by fun_prop⟩ (s.start _) (fun _ => rfl)
      b (s.stop _).symm⟩
  intro f
  change φ (a f) = 0 ↔ _
  constructor
  · intro e
    obtain ⟨p,p0,p1⟩ := (ker _).mp e
    let k : ↥(loops E) := ⟨⟨fun t => g f t - i (p t),by fun_prop⟩,
      by simp [p0,g0],by simp [p1,ha']⟩
    have ek : liftMap q k = f := by
      ext t
      change q (g f t - i (p t)) = _
      rw [map_sub,hg,(h.ker _).mpr ⟨p t,rfl⟩,sub_zero]
    exact ⟨⟨fun t => liftMap q (s.up.H (t,k)),by fun_prop⟩,by simp [s.up.start],
      by simp [s.up.stop,ek]⟩
  · intro hf
    obtain ⟨k,rfl⟩ := l.range f hf
    exact (unique _ k.val k.property.1 (fun _ => rfl) 0
      ((map_zero i).trans k.property.2.symm)).trans (map_zero φ)


abbrev Cone (A : Type) [NormedAddCommGroup A] := ↥(Lp A 1 (volume : Measure I))

def cut (t : I) (f : Cone A) : Cone A :=
  ((Lp.memLp f).indicator (measurableSet_Iio (a := t))).toLp _

theorem cut_ae (t : I) (f : Cone A) :
    ∀ᵐ x : I, cut t f x = if x < t then f x else 0 := by
  filter_upwards [((Lp.memLp f).indicator (measurableSet_Iio (a := t))).coeFn_toLp] with x hx
  simpa [cut,Set.indicator] using hx

theorem cut_dist (t : I) (f g : Cone A) : dist (cut t f) (cut t g) ≤ dist f g := by
  rw [dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (cut t f) (cut t g),Lp.coeFn_sub f g,cut_ae t f,cut_ae t g]
    with x h k a b
  rw [h,k,Pi.sub_apply,Pi.sub_apply,a,b]
  split <;> simp

theorem cut_time (f : Cone A) : Continuous (fun t => cut t f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  let F (s x : I) := ‖(if x < s then f x else 0) - (if x < t then f x else 0)‖
  have hF (s : I) : AEStronglyMeasurable (F s) volume := by
    exact (((Lp.memLp f).1.indicator (measurableSet_Iio (a := s))).sub
      ((Lp.memLp f).1.indicator (measurableSet_Iio (a := t)))).norm
  have eq (s : I) : dist (cut s f) (cut t f) = ∫ x, F s x := by
    rw [dist_eq_norm,L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (cut s f) (cut t f),cut_ae s f,cut_ae t f] with x hx h1 h2
    rw [hx,Pi.sub_apply,h1,h2]
  simp only [eq]
  have lim := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure I))
    (F := F) (f := fun _ => (0:ℝ)) (l := 𝓝 t) (fun x => ‖f x‖) (Eventually.of_forall hF)
    (by
      apply Eventually.of_forall
      intro s
      apply Eventually.of_forall
      intro x
      unfold F
      split_ifs <;> simp)
    (memLp_one_iff_integrable.mp (Lp.memLp f)).norm (by
      have hn : ∀ᵐ x : I, x ≠ t := by rw [ae_iff]; simp
      filter_upwards [hn] with x hx
      apply tendsto_const_nhds.congr'
      rcases hx.lt_or_gt with h | h
      · filter_upwards [lt_mem_nhds h] with s hs
        simp [F,h,show x < s from hs]
      · filter_upwards [gt_mem_nhds h] with s hs
        simp [F,h.not_gt,(show s < x from hs).not_gt])
  simpa using lim

def coneShrink (A : Type) [NormedAddCommGroup A] : Shrink (Cone A) where
  H := ⟨fun z => cut z.1 z.2,by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply tendsto_iff_dist_tendsto_zero.mpr
    have t := ((cut_time z.2).comp continuous_fst : Continuous (fun w : I × Cone A =>
      cut w.1 z.2)).continuousAt (x := z)
    have d := (continuous_snd : Continuous (fun w : I × Cone A => w.2)).continuousAt (x := z)
    have lim := (tendsto_iff_dist_tendsto_zero.mp d).add (tendsto_iff_dist_tendsto_zero.mp t)
    rw [zero_add] at lim
    exact squeeze_zero (fun _ => dist_nonneg) (fun w =>
      (dist_triangle _ (cut w.1 z.2) _).trans (add_le_add_left (cut_dist w.1 w.2 z.2) _)) lim⟩
  start := by
    intro f
    apply Lp.ext
    filter_upwards [cut_ae 0 f,Lp.coeFn_zero A 1 (volume : Measure I)] with x hx hz
    exact (hx.trans (if_neg (not_lt.mpr (show (0:I) ≤ x from bot_le)))).trans hz.symm
  stop := by
    intro f
    apply Lp.ext
    have hn : ∀ᵐ x : I, x ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [cut_ae 1 f,hn] with x hx h
    exact hx.trans (if_pos (lt_of_le_of_ne le_top h))
  bound := by
    intro t f
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [cut_ae t f] with x hx
    change ‖cut t f x‖ ≤ _
    rw [hx]; split <;> simp

theorem nextSpace (A : Type) [NormedAddCommGroup A] [CompleteSpace A] :
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : CompleteSpace B)
      (i : A →ₜ+ Cone A) (q : Cone A →ₜ+ B), Function.Surjective q ∧ Exact i q := by
  let j := Lp.const (E := A) 1 (volume : Measure I)
  have iso : Isometry j := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    unfold j
    rw [Lp.norm_const _ _ _ one_ne_zero]
    simp
  let N := j.range
  have : IsClosed (N : Set (Cone A)) := iso.isClosedEmbedding.isClosed_range
  let q : Cone A →ₜ+ (Cone A ⧸ N) := ⟨QuotientAddGroup.mk' N,QuotientAddGroup.continuous_mk⟩
  refine ⟨Cone A ⧸ N,inferInstance,inferInstance,⟨j,iso.continuous⟩,q,QuotientAddGroup.mk'_surjective N,iso,
    fun e => QuotientAddGroup.eq_zero_iff (N := N) e,?_⟩
  intro ε hε
  have ho : IsOpenMap q := QuotientAddGroup.isOpenMap_coe
  obtain ⟨δ,hd,H⟩ := Metric.isOpen_iff.mp (ho _ (Metric.isOpen_ball (x := (0:Cone A)) (ε := ε)))
    0 ⟨0,Metric.mem_ball_self hε,map_zero q⟩
  refine ⟨δ,hd,?_⟩
  intro b hb
  obtain ⟨e,he,rfl⟩ := H (show b ∈ Metric.ball 0 δ by simpa using hb)
  exact ⟨e,rfl,by simpa using he⟩

theorem tower [CompleteSpace E] (h : Exact i q) (s : Shrink E)
    (ha : Good A) (n : ℕ) :
    Iterate Local n B ∧ (Iterate (Classifies G) n A → Iterate (Classifies G) (n+1) B) := by
  induction n generalizing A E B with
  | zero => exact ⟨h.localPath s,classifyUp h s (ha 0)⟩
  | succ n ih => exact ih (h.up s (ha 0)) s.up (fun k => ha (k+1))

def Triv (A : Type) [NormedAddCommGroup A] := ∀ a : A, Null a

theorem trivial_class : Classifies Unit A ↔ Triv A := by
  constructor
  · rintro ⟨φ,_,h⟩ a
    exact (h a).mp (Subsingleton.elim _ _)
  · intro h
    exact ⟨0,fun _ => ⟨0,Subsingleton.elim _ _⟩,fun a =>
      ⟨fun _ => h a,fun _ => Subsingleton.elim _ _⟩⟩

theorem sub (A : Type) [NormedAddCommGroup A] [Subsingleton A] (n : ℕ) :
    Iterate Local n A ∧ Iterate (Classifies Unit) n A := by
  induction n generalizing A with
  | zero =>
    refine ⟨?_,trivial_class.mpr (fun a => ⟨0,rfl,Subsingleton.elim _ _⟩)⟩
    intro ε hε
    exact ⟨1,one_pos,fun b _ => ⟨0,rfl,Subsingleton.elim _ _,fun t => by simpa using hε⟩⟩
  | succ n ih =>
    have : Subsingleton ↥(loops A) := ⟨by intros; ext; apply Subsingleton.elim⟩
    exact ih _

structure EM (n : ℕ) (A : Type) [NormedAddCommGroup A] : Prop where
  good : Good A
  main : Iterate (Classifies ℂ) n A
  off : ∀ m, m ≠ n → Iterate (Classifies Unit) m A

theorem successor {n : ℕ} [CompleteSpace A] (h : EM n A) :
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : CompleteSpace B), EM (n+1) B := by
  obtain ⟨B,nb,cb,j,p,sur,hp⟩ := nextSpace A
  let s := coneShrink A
  refine ⟨B,nb,cb,fun m => (tower (G := ℂ) hp s h.good m).1,
    (tower hp s h.good n).2 h.main,?_⟩
  intro m hm
  cases m with
  | zero =>
    apply trivial_class.mpr
    intro b
    obtain ⟨e,rfl⟩ := sur b
    exact ⟨⟨fun t => p (s.H (t,e)),by fun_prop⟩,by simp [s.start],by simp [s.stop]⟩
  | succ m => exact (tower hp s h.good m).2 (h.off m (by omega))

theorem initial (D : Type) [AddCommGroup D] (e : D ≃+ ℂ) :
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : CompleteSpace B), EM 0 B := by
  classical
  let v : AddGroupNorm D := {
    toFun := fun x => if x = 0 then 0 else 1
    map_zero' := by simp
    neg' := by simp
    add_le' := by
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp [hx,hy]
      split <;> norm_num
    eq_zero_of_map_eq_zero' := by intro x; simp }
  let instD := v.toNormedAddCommGroup
  have sm (x : D) : ‖x‖ < 1 → x = 0 := by
    change (if x = 0 then (0:ℝ) else 1) < 1 → _
    split <;> simp_all only [lt_self_iff_false,IsEmpty.forall_iff,implies_true]
  have con (p : C(I,D)) (t : I) : p t = p 0 := by
    have h : IsLocallyConstant p := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro x
      filter_upwards [p.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (p x) one_pos)]
        with y hy
      exact sub_eq_zero.mp (sm _ (by simpa [dist_eq_norm] using hy))
    exact h.apply_eq_of_preconnectedSpace t 0
  have : CompleteSpace D := by
    apply Metric.complete_of_cauchySeq_tendsto
    intro u hu
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu 1 one_pos
    refine ⟨u N,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    exact sub_eq_zero.mp (sm _ (by simpa [dist_eq_norm] using hN N le_rfl n hn))
  have : Subsingleton ↥(loops D) := by
    constructor
    intro f g
    ext t
    exact (con f.val t).trans (f.property.1.trans (g.property.1.symm.trans (con g.val t).symm))
  refine ⟨D,inferInstance,inferInstance,?_,?_,?_⟩
  · intro n
    cases n with
    | zero =>
      intro ε hε
      exact ⟨1,one_pos,fun b hb => ⟨0,rfl,(sm b hb).symm,fun _ => by simpa using hε⟩⟩
    | succ n => exact (sub ↥(loops D) n).1
  · refine ⟨e.toAddMonoidHom,e.surjective,?_⟩
    intro a
    change e a = 0 ↔ _
    rw [map_eq_zero_iff e e.injective]
    constructor
    · rintro rfl; exact ⟨0,rfl,rfl⟩
    · rintro ⟨p,h0,h1⟩
      exact h1.symm.trans ((con p 1).trans h0)
  · rintro (_|m) hm
    · exact (hm rfl).elim
    · exact (sub ↥(loops D) m).2

theorem spaces (n : ℕ) : ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : CompleteSpace B), EM n B := by
  induction n with
  | zero => exact initial ℂ (AddEquiv.refl _)
  | succ n ih =>
    obtain ⟨B,b,c,h⟩ := ih
    exact successor h

variable {n : ℕ}
abbrev D (n : ℕ) := Fin n → I
def maps (n : ℕ) (A : Type) [NormedAddCommGroup A] : AddSubgroup C(D n,A) where
  carrier := {f | ∀ x ∈ Cube.boundary (Fin n), f x = 0}
  zero_mem' := by intros x hx; rfl
  add_mem' := by intro f g h k x hx; simp [h x hx,k x hx]
  neg_mem' := by intro f h x hx; simp [h x hx]

def cons (t : I) (x : D n) : D (n+1) := Fin.cons (α := fun _ => I) t x

theorem cont_cons : Continuous (fun z : D n × I => cons z.2 z.1) := by
  apply continuous_pi
  intro j
  cases j using Fin.cases with
  | zero => exact continuous_snd
  | succ i => simp only [cons,Fin.cons_succ]; fun_prop

def splitCube (f : ↥(maps (n+1) A)) : ↥(maps n ↥(loops A)) :=
  ⟨⟨fun x => ⟨⟨fun t => f.val (cons t x), f.val.continuous.comp
    (cont_cons.comp (continuous_const.prodMk continuous_id))⟩,
    f.property _ ⟨0,Or.inl rfl⟩,f.property _ ⟨0,Or.inr rfl⟩⟩,by
      apply Continuous.subtype_mk
      exact ContinuousMap.continuous_of_continuous_uncurry _ (f.val.continuous.comp cont_cons)⟩,
    by
      rintro x ⟨i,hi⟩
      ext t
      exact f.property (cons t x) ⟨i.succ,by simpa [cons] using hi⟩⟩

def joinCube (f : ↥(maps n ↥(loops A))) : ↥(maps (n+1) A) :=
  ⟨⟨fun x => (f.val (fun j => x j.succ)).val (x 0),by fun_prop⟩,by
    rintro x ⟨i,hi⟩
    change (f.val (fun j => x j.succ)).val (x 0) = 0
    cases i using Fin.cases with
    | zero =>
      rcases hi with h|h
      · rw [h]; exact (f.val _).property.1
      · rw [h]; exact (f.val _).property.2
    | succ i =>
      rw [f.property _ ⟨i,hi⟩]; rfl⟩

theorem via {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (u : X → Y) (v : Y → X) (hu : Continuous u) (hv : Continuous v)
    (l : ∀ x, v (u x) = x) (r : ∀ y, u (v y) = y)
    (z : u 0 = 0) (a : ∀ x y, u (x+y) = u x + u y)
    (h : Classifies G Y) : Classifies G X := by
  obtain ⟨φ,s,k⟩ := h
  refine ⟨φ.comp (show X →+ Y from ⟨⟨u,z⟩,a⟩),?_ ,?_⟩
  · intro b
    obtain ⟨y,rfl⟩ := s b
    exact ⟨v y,congrArg φ (r y)⟩
  intro x
  change φ (u x) = 0 ↔ _
  rw [k]
  constructor
  · rintro ⟨p,p0,p1⟩
    exact ⟨⟨fun t => v (p t),by fun_prop⟩,by change v (p 0) = 0; rw [p0,← z,l],
      by change v (p 1) = x; rw [p1,l]⟩
  · rintro ⟨p,p0,p1⟩
    exact ⟨⟨fun t => u (p t),by fun_prop⟩,by simp [p0,z],by simp [p1]⟩

theorem cubeClass (h : Iterate (Classifies G) n A) : Classifies G ↥(maps n A) := by
  induction n generalizing A with
  | zero =>
    let u (x : ↥(maps 0 A)) := x.val 0
    let v (a : A) : ↥(maps 0 A) := ⟨ContinuousMap.const _ a,by rintro x ⟨i,_⟩; exact Fin.elim0 i⟩
    apply via u v _ _ _ (fun _ => rfl) rfl (fun _ _ => rfl) h
    · unfold u; fun_prop
    · apply Continuous.subtype_mk
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact continuous_fst
    · intro x; ext t; exact congrArg x.val (Subsingleton.elim _ _)
  | succ n ih =>
    apply via splitCube joinCube _ _ _ _ (by ext; rfl) (by intros; ext; rfl) (ih h)
    · apply Continuous.subtype_mk
      apply ContinuousMap.continuous_of_continuous_uncurry
      apply Continuous.subtype_mk
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : (↥(maps (n+1) A) × D n) × I => z.1.1.val (cons z.2 z.1.2))
      exact continuous_eval.comp (((continuous_subtype_val.comp continuous_fst).comp continuous_fst).prodMk
        (cont_cons.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    · apply Continuous.subtype_mk
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : ↥(maps n ↥(loops A)) × D (n+1) =>
        (z.1.val (fun j => z.2 j.succ)).val (z.2 0))
      fun_prop
    · intro f
      ext x
      exact congrArg f.val (Fin.cons_self_tail x)
    · intro f
      ext x t
      change (f.val (fun j : Fin n => cons t x j.succ)).val (cons t x 0) = _
      simp [cons]

theorem classifyCube {m : ℕ} (h : Iterate (Classifies G) m A) :
    ∃ φ : ↥(maps m A) →+ G, Function.Surjective φ ∧ ∀ a b : ↥(maps m A),
      φ a = φ b ↔ GenLoop.Homotopic (X := A) (x := 0) (N := Fin m) a b := by
  obtain ⟨φ,s,k⟩ := cubeClass h
  refine ⟨φ,s,?_⟩
  intro a b
  rw [← sub_eq_zero,← map_sub,k]
  constructor
  · rintro ⟨p,h0,h1⟩
    refine ⟨⟨⟨⟨fun z => a.val z.2 - (p z.1).val z.2,by fun_prop⟩,?_,?_⟩,?_⟩⟩
    · intro x; simp [h0]
    · intro x; simp [h1]
    · intro t x hx
      change a.val x - (p t).val x = a.val x
      rw [(p t).property x hx,sub_zero]
  · rintro ⟨H⟩
    refine ⟨⟨fun t => ⟨⟨fun x => a.val x - H (t,x),by fun_prop⟩,by
      intro x hx
      exact sub_eq_zero.mpr (H.eq_fst t hx).symm⟩,?_⟩,?_,?_⟩
    · apply Continuous.subtype_mk
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : I × D m => a.val z.2 - H (z.1,z.2))
      exact (a.val.continuous.comp continuous_snd).sub H.continuous
    · ext x
      change a.val x - H (0,x) = 0
      exact sub_eq_zero.mpr (H.map_zero_left x).symm
    · ext x
      change a.val x - H (1,x) = _
      exact congrArg (fun z => a.val x - z) (H.map_one_left x)

variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
abbrev Rep (X : Type) [AddCommGroup X] [TopologicalSpace X] (n : ℕ) :=
  ↥(GenLoop (Fin (n+1)) X 0)

def plus (f g : Rep X n) : Rep X n :=
  ⟨f.val + g.val,by intro x hx; simp [f.property x hx,g.property x hx]⟩

def value (f : Rep X n) : Additive (HomotopyGroup.Pi (n+1) X 0) :=
  Additive.ofMul (Quotient.mk (GenLoop.Homotopic.setoid _ _) f)

omit [IsTopologicalAddGroup X] in
theorem eqVal (f g : Rep X n) : value f = value g ↔ GenLoop.Homotopic f g :=
  ⟨fun h => Quotient.exact (congrArg Additive.toMul h),fun h =>
    congrArg Additive.ofMul (Quotient.sound h)⟩

theorem plus_eq {a b c d : Rep X n} (h : value a = value b) (k : value c = value d) :
    value (plus a c) = value (plus b d) := by
  obtain ⟨H⟩ := (eqVal _ _).mp h
  obtain ⟨K⟩ := (eqVal _ _).mp k
  apply (eqVal _ _).mpr
  refine ⟨⟨⟨⟨fun z => H z + K z,by fun_prop⟩,?_,?_⟩,?_⟩⟩
  · intro x; exact congrArg₂ (· + ·) (H.map_zero_left x) (K.map_zero_left x)
  · intro x; exact congrArg₂ (· + ·) (H.map_one_left x) (K.map_one_left x)
  · intro t x hx; exact congrArg₂ (· + ·) (H.eq_fst t hx) (K.eq_fst t hx)

theorem plus_val (a b : Rep X n) : value (plus a b) = value a + value b := by
  let z : Rep X n := GenLoop.const
  have hz : value z = 0 := rfl
  have tr (f g : Rep X n) : value (GenLoop.transAt 0 f g) = value g + value f :=
    congrArg Additive.ofMul (HomotopyGroup.mul_spec (i := (0 : Fin (n+1))) (p := g) (q := f)).symm
  rw [← tr,← plus_eq (show value (GenLoop.transAt 0 z a) = value a by rw [tr,hz,add_zero])
    (show value (GenLoop.transAt 0 b z) = value b by rw [tr,hz,zero_add])]
  congr 1
  ext t
  change (if (t 0).val ≤ 1/2 then (0:X) else a.val _) +
    (if (t 0).val ≤ 1/2 then b.val _ else 0) =
    (if (t 0).val ≤ 1/2 then b.val _ else a.val _)
  split <;> simp

theorem homIso (φ : Rep X n → ℂ) (sur : Function.Surjective φ)
    (eq : ∀ a b, φ a = φ b ↔ GenLoop.Homotopic a b)
    (add : ∀ a b, φ (plus a b) = φ a + φ b) :
    Nonempty (Additive (HomotopyGroup.Pi (n+1) X 0) ≃+ ℂ) := by
  have rep (x : Additive (HomotopyGroup.Pi (n+1) X 0)) : ∃ a : Rep X n, value a = x := by
    obtain ⟨a,ha⟩ := Quotient.mk_surjective (Additive.toMul x)
    exact ⟨a,congrArg Additive.ofMul ha⟩
  choose r hr using rep
  have v (a : Rep X n) : φ (r (value a)) = φ a := (eq _ _).mpr ((eqVal _ _).mp (hr _))
  let F : Additive (HomotopyGroup.Pi (n+1) X 0) →+ ℂ := {
    toFun := fun x => φ (r x)
    map_zero' := by
      have e := add (r 0) (r 0)
      have h : φ (plus (r 0) (r 0)) = φ (r 0) :=
        (eq _ _).mpr ((eqVal _ _).mp (by rw [plus_val,hr,zero_add]))
      exact add_left_cancel (by rw [← e,h,add_zero] : φ (r 0) + φ (r 0) = φ (r 0) + 0)
    map_add' := by
      intro x y
      rw [← add]
      exact (eq _ _).mpr ((eqVal _ _).mp (by rw [plus_val,hr,hr,hr])) }
  refine ⟨AddEquiv.ofBijective F ⟨?_,?_⟩⟩
  · intro x y h
    exact (hr x).symm.trans (((eqVal _ _).mpr ((eq _ _).mp h)).trans (hr y))
  · intro c
    obtain ⟨a,rfl⟩ := sur c
    exact ⟨value a,v a⟩

theorem productIso (T : ℕ → Type) [∀ i, NormedAddCommGroup (T i)]
    (h : ∀ i, EM (i+1) (T i)) (n : ℕ) :
    Nonempty (Additive (HomotopyGroup.Pi (n+1) (∀ i,T i) 0) ≃+ ℂ) := by
  let coord (i : ℕ) (a : Rep (∀ i,T i) n) : ↥(maps (n+1) (T i)) :=
    ⟨⟨fun x => a.val x i,by fun_prop⟩,by
      intro x hx; exact congrFun (a.property x hx) i⟩
  obtain ⟨φ,s,k⟩ := classifyCube (h n).main
  apply homIso (fun a => φ (coord n a)) _ _ (fun a b => map_add φ (coord n a) (coord n b))
  · intro z
    obtain ⟨a,rfl⟩ := s z
    let b : Rep (∀ i,T i) n := ⟨⟨fun x => Pi.single n (a.val x),by
      apply continuous_pi
      intro i
      by_cases hi : i = n
      · subst i; simpa using a.val.continuous
      · simp [Pi.single_eq_of_ne hi]; exact continuous_const⟩,by
      intro x hx
      simp [a.property x hx]⟩
    exact ⟨b,congrArg φ (by ext t; simp [coord,b])⟩
  intro a b
  rw [k]
  constructor
  · intro hn
    have he (i : ℕ) : GenLoop.Homotopic (X := T i) (x := 0) (N := Fin (n+1))
        (coord i a) (coord i b) := by
      by_cases hi : i = n
      · subst i; exact hn
      obtain ⟨ψ,_,hk⟩ := classifyCube ((h i).off (n+1) (by omega))
      exact (hk _ _).mp (Subsingleton.elim _ _)
    let H := fun i => Classical.choice (he i)
    refine ⟨⟨⟨⟨fun z i => H i z,continuous_pi fun i => (H i).continuous⟩,?_,?_⟩,?_⟩⟩
    · intro x; exact funext fun i => (H i).map_zero_left x
    · intro x; exact funext fun i => (H i).map_one_left x
    · intro t x hx; exact funext fun i => (H i).eq_fst t hx
  · rintro ⟨H⟩
    refine ⟨⟨⟨⟨fun z => H z n,by fun_prop⟩,?_,?_⟩,?_⟩⟩
    · intro x; exact congrFun (H.map_zero_left x) n
    · intro x; exact congrFun (H.map_one_left x) n
    · intro t x hx; exact congrFun (H.eq_fst t hx) n

theorem model :
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : TopologicalSpace Y) (_ : IsTopologicalAddGroup Y),
      Nonempty (∀ n : ℕ, Additive (HomotopyGroup.Pi (n+1) Y 0) ≃+ ℂ) := by
  choose T t c h using fun i => spaces (i+1)
  let : ∀ i, NormedAddCommGroup (T i) := t
  exact ⟨∀ i,T i,inferInstance,inferInstance,inferInstance,
    ⟨fun n => Classical.choice (productIso T h n)⟩⟩

end Deloop
end

namespace OMA.WittProof
open OMA.S_mo_88645
open scoped unitInterval
universe u v

variable {n : ℕ} {X : Type u} [TopologicalSpace X] {x : X}

private def depth (y : Box n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => min (y i : ℝ) (1 - (y i : ℝ))

private theorem depth_cont : Continuous (depth (n := n)) := by
  have h := Continuous.finset_inf' (f := fun (i : Fin (n+1)) (y : Box n) =>
    min (y i : ℝ) (1 - (y i : ℝ))) Finset.univ_nonempty (by intros; fun_prop)
  convert h using 1
  funext y
  rw [Finset.inf'_apply]
  rfl

private theorem depth_nonneg (y : Box n) : 0 ≤ depth y := by
  apply Finset.le_inf'
  intro i _
  exact le_min (y i).property.1 (sub_nonneg.mpr (y i).property.2)

private theorem depth_zero (y : Box n) (hy : y ∈ Cube.boundary (Fin (n+1))) :
    depth y = 0 := by
  obtain ⟨i, hi⟩ := hy
  refine le_antisymm (le_trans (Finset.inf'_le
    (fun j => min (y j : ℝ) (1 - (y j : ℝ))) (Finset.mem_univ i)) ?_) (depth_nonneg y)
  rcases hi with h | h <;> simp [h]

private noncomputable def clip : ℝ → I := Set.projIcc 0 1 zero_le_one

private theorem clip_mem (r : I) : clip r.val = r :=
  Set.projIcc_of_mem zero_le_one r.property

private noncomputable def stretch (z : I × Box n) : Box n := fun i =>
  clip ((4 * (z.2 i : ℝ) - (z.1 : ℝ)) / (4 - 2 * (z.1 : ℝ)))

private theorem stretch_cont : Continuous (stretch (n := n)) := by
  apply continuous_pi
  intro i
  apply continuous_projIcc.comp
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro z
  linarith [z.1.property.2]

private theorem stretch_edge (z : I × Box n) (h : (z.1 : ℝ) = 4 * depth z.2) :
    stretch z ∈ Cube.boundary (Fin (n+1)) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j => min (z.2 j : ℝ) (1 - (z.2 j : ℝ)))
  change depth z.2 = _ at hi
  have hd : 0 < 4 - 2 * (z.1 : ℝ) := by linarith [z.1.property.2]
  refine ⟨i, ?_⟩
  rcases le_total (z.2 i : ℝ) (1 - (z.2 i : ℝ)) with hl | hr
  · rw [min_eq_left hl] at hi
    left
    exact Set.projIcc_of_le_left zero_le_one ((div_le_iff₀ hd).mpr (by linarith))
  · rw [min_eq_right hr] at hi
    right
    exact Set.projIcc_of_right_le zero_le_one ((le_div_iff₀ hd).mpr (by linarith))

/-- Shrink the original map into the inner cube. The collar of width t/4
carries the initial segment of the prescribed loop. -/
private theorem transport (p : Based x 0) (b : Based x n) :
    ∃ a : Based x n, Track p b a := by
  let F : I × Box n → X := fun z =>
    if (z.1 : ℝ) ≤ 4 * depth z.2 then b.val (stretch z)
    else p.val (fun _ => clip ((z.1 : ℝ) - 4 * depth z.2))
  have hc : Continuous F := by
    apply Continuous.if_le (b.val.continuous.comp stretch_cont)
    · apply p.val.continuous.comp
      apply continuous_pi
      intro i
      apply continuous_projIcc.comp
      exact (continuous_subtype_val.comp continuous_fst).sub
        (continuous_const.mul (depth_cont.comp continuous_snd))
    · fun_prop
    · exact continuous_const.mul (depth_cont.comp continuous_snd)
    intro z hz
    rw [Function.comp_apply, b.property _ (stretch_edge z hz), p.property]
    refine ⟨0, Or.inl ?_⟩
    rw [hz, sub_self]
    exact clip_mem 0
  have side : ∀ t y, y ∈ Cube.boundary (Fin (n+1)) →
      F (t,y) = p.val (fun _ => t) := by
    intro t y hy
    unfold F
    dsimp only
    rw [depth_zero y hy, mul_zero, sub_zero, clip_mem]
    split
    · next ht =>
        have ht0 : t = 0 := Subtype.ext (le_antisymm ht t.property.1)
        subst t
        rw [b.property _ (stretch_edge _ (by simp [depth_zero y hy])), p.property]
        exact ⟨0, Or.inl rfl⟩
    · rfl
  let a : Based x n := ⟨⟨fun y => F (1,y), hc.comp (continuous_const.prodMk continuous_id)⟩,
    by
      intro y hy
      change F (1,y) = x
      rw [side 1 y hy, p.property]
      exact ⟨0, Or.inr rfl⟩⟩
  refine ⟨a, ⟨F,hc⟩, ?_, fun _ => rfl, side⟩
  intro y
  change F (0,y) = b.val y
  unfold F
  dsimp only
  rw [if_pos (show ((0 : I) : ℝ) ≤ 4 * depth y from
    mul_nonneg (by norm_num) (depth_nonneg y))]
  congr 1
  funext i
  unfold stretch
  dsimp
  rw [show (4 * (y i : ℝ) - 0) / (4 - 2 * 0) = (y i : ℝ) by ring, clip_mem]

private theorem represent (a : PiAt x n) : ∃ b : Based x n, cls b = a := by
  obtain ⟨b,hb⟩ := Quotient.mk_surjective (Additive.toMul a)
  exact ⟨b, congrArg Additive.ofMul hb⟩

private noncomputable def rev (p : Based x 0) : Based x 0 :=
  ⟨⟨fun y => p.val (fun _ => unitInterval.symm (y 0)), by fun_prop⟩, by
    rintro y ⟨i,hi⟩
    have hi0 : i = 0 := by apply Fin.ext; omega
    subst i
    apply p.property
    refine ⟨0, ?_⟩
    rcases hi with h | h <;> simp [h]⟩

private theorem backwards (p : Based x 0) (a : Based x n) :
    ∃ b : Based x n, Track p b a ∧ Track (rev p) a b := by
  obtain ⟨b,h⟩ := transport (rev p) a
  refine ⟨b, ?_, h⟩
  obtain ⟨H,h0,h1,hs⟩ := h
  refine ⟨⟨fun z => H (unitInterval.symm z.1,z.2), by fun_prop⟩, ?_, ?_, ?_⟩
  · intro y
    change H (unitInterval.symm 0,y) = _
    rw [unitInterval.symm_zero, h1]
  · intro y
    change H (unitInterval.symm 1,y) = _
    rw [unitInterval.symm_one, h0]
  · intro t y hy
    change H (unitInterval.symm t,y) = _
    rw [hs _ _ hy]
    change p.val (fun _ => unitInterval.symm (unitInterval.symm t)) = _
    simp only [unitInterval.symm_symm]

private theorem rev_cls (p : Based x 0) : cls (rev p) = -cls p := by
  change Additive.toMul (cls (rev p)) = (Additive.toMul (cls p))⁻¹
  apply HomotopyGroup.pi1MulEquivFundamentalGroup.injective
  rw [map_inv]
  rfl

private theorem necessary (G : ℕ → Type v) [∀ i, AddCommGroup (G i)] (B : BracketData G)
    (X : Type u) [TopologicalSpace X] (x : X) (hr : Realizes G B x)
    (n : ℕ) (hn : 0 < n) (h : G 0) :
    Function.Surjective (fun a : G n => a + leftZero G B n h a) := by
  obtain ⟨e, _, mixed, _⟩ := hr
  intro y
  obtain ⟨p,hp⟩ := represent ((e 0).symm h)
  obtain ⟨b,hb⟩ := represent ((e n).symm y)
  obtain ⟨a,ha⟩ := transport p b
  have eq := (mixed n hn p b a ha).1
  rw [hp, hb, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at eq
  exact ⟨e n (cls a), by dsimp only; rw [eq]; abel⟩

private theorem conditions : WittConditions := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · intros; simp [witt]
  · intros; constructor <;> unfold witt <;> ring
  · intros; unfold witt; ring
  · intros; unfold witt; push_cast; ring
  intro l hl n hn
  have hl1 : l 1 ≠ 0 := by
    intro he
    apply hl
    apply LinearMap.ext
    intro z
    simpa [he] using l.map_smul z (1 : ℂ)
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd : (↑(-n) : ℂ) - n ≠ 0 := by
    rw [Int.cast_neg, sub_eq_add_neg, ← neg_add, ← two_mul]
    exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero hn')
  have form (z : ℂ) : l z = z * l 1 := by simpa using l.map_smul z (1 : ℂ)
  constructor
  · intro a ha
    have he := ha 1
    rw [form] at he
    unfold witt at he
    simpa only [mul_eq_zero, hd, hl1, one_ne_zero, or_false, false_or] using he
  · intro b hb
    have he := hb 1
    rw [form] at he
    unfold witt at he
    simpa only [mul_eq_zero, hd, hl1, one_ne_zero, or_false, false_or] using he

/-- Each positive Witt degree has a zero-degree element for which
identity plus adjoint is identically zero. -/
private theorem collapse (n : ℕ) (hn : 0 < n) :
    ∃ h : ℂ, ∀ a : ℂ, a + witt 0 n h a = 0 := by
  refine ⟨-(n : ℂ)⁻¹, ?_⟩
  intro a
  have h : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [witt, h]


private theorem heis_zero (i j : ℕ) (a b : ℂ) : heisPart i j a b = 0 := by
  unfold heisPart heis
  split
  · have : i = 0 := by omega
    simp [this]
  · rfl

private theorem heis_lie : Conditions heis := by
  have nested (i j k : ℤ) (a b c : ℂ) : heis (i+j) k (heis i j a b) c = 0 := by
    by_cases h : i+j = 0 <;> simp [heis,h]
  refine ⟨inferInstance,by intros; simp [heis],?_,?_,by intros; simp [nested],?_⟩
  · intros; unfold heis; split <;> constructor <;> ring
  · intro i j a b
    by_cases h : i+j = 0
    · have : j = -i := by omega
      simp [this,heis]; ring
    · simp [heis,h,show j+i ≠ 0 by omega]
  intro l hl n hn
  have hl1 : l 1 ≠ 0 := by
    intro he
    apply hl
    apply LinearMap.ext
    intro z
    simpa [he] using l.map_smul z (1 : ℂ)
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have form (z : ℂ) : l z = z * l 1 := by simpa using l.map_smul z (1 : ℂ)
  constructor
  · intro a ha
    have e := ha 1
    rw [form] at e
    simpa [heis,hn',hl1] using e
  · intro b hb
    have e := hb 1
    rw [form] at e
    simpa [heis,hn',hl1] using e

variable {Y : Type} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]

private theorem track_eq (p : Based (0:Y) 0) (b a : Based (0:Y) n) (h : Track p b a) :
    cls b = cls a := by
  obtain ⟨H,h0,h1,hs⟩ := h
  apply (Deloop.eqVal b a).mpr
  refine ⟨⟨⟨⟨fun z => H z - p.val (fun _ => z.1),by fun_prop⟩,?_,?_⟩,?_⟩⟩
  · intro y
    change H (0,y) - p.val (fun _ => 0) = _
    rw [h0,p.property _ ⟨0,Or.inl rfl⟩,sub_zero]
  · intro y
    change H (1,y) - p.val (fun _ => 1) = _
    rw [h1,p.property _ ⟨0,Or.inr rfl⟩,sub_zero]
  · intro t y hy
    change H (t,y) - p.val (fun _ => t) = _
    rw [hs _ _ hy,sub_self,b.property _ hy]

variable {m : ℕ}
private def front (t : I) (y : Box (m+n)) : Box m := fun j =>
  Fin.cases t (fun i => y (Fin.cast (Nat.add_assoc m n 1).symm (i.castAdd (n+1)))) j
private def back (y : Box (m+n)) : Box n := fun j =>
  y (Fin.cast (Nat.add_assoc m n 1).symm (Fin.natAdd m j))

private theorem front_cont : Continuous (fun z : I × Box (m+n) =>
    front (m := m) (n := n) z.1 z.2) := by
  apply continuous_pi
  intro j
  cases j using Fin.cases <;> simp [front] <;> fun_prop

private theorem back_cont : Continuous (back (m := m) (n := n)) := by
  unfold back; fun_prop

private theorem onEdge (t : I) (y : Box (m+n)) (hy : y ∈ Cube.boundary _) :
    front (m := m) (n := n) t y ∈ Cube.boundary _ ∨
    back (m := m) (n := n) y ∈ Cube.boundary _ := by
  obtain ⟨i,hi⟩ := hy
  have aux (j : Fin (m+(n+1))) (hj : Fin.cast (Nat.add_assoc m n 1).symm j = i) :
      front (m := m) (n := n) t y ∈ Cube.boundary _ ∨
      back (m := m) (n := n) y ∈ Cube.boundary _ := by
    cases j using Fin.addCases with
    | left j => exact Or.inl ⟨j.succ,by rw [← hj] at hi; simpa [front] using hi⟩
    | right j => exact Or.inr ⟨j,by rw [← hj] at hi; simpa [back] using hi⟩
  exact aux (Fin.cast (Nat.add_assoc m n 1) i) (by simp)

private noncomputable def width (y : Box n) : I := clip (4 * depth y)
private theorem width_cont : Continuous (width (n := n)) :=
  continuous_projIcc.comp (continuous_const.mul depth_cont)
private theorem width_low (y : Box n) (h : width y ≠ 1) :
    (width y : ℝ) = 4 * depth y := by
  have hl : 4 * depth y ≤ 1 := le_of_not_ge fun k => h (Set.projIcc_of_right_le zero_le_one k)
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
    (show 4 * depth y ∈ Set.Icc (0:ℝ) 1 from ⟨mul_nonneg (by norm_num) (depth_nonneg y),hl⟩))
private theorem wide0 (y : Box n) (h : y ∈ Cube.boundary _) : width y = 0 := by
  unfold width
  rw [depth_zero y h,mul_zero]; exact clip_mem 0
private theorem stretch0 (y : Box n) : stretch (0,y) = y := by
  funext i
  unfold stretch
  dsimp
  rw [show (4 * (y i : ℝ) - 0) / (4 - 2 * 0) = (y i : ℝ) by ring,clip_mem]

private def topFace (y : Box (m+n)) : Shell m n :=
  ⟨(front 1 y,back y),Or.inl ⟨0,Or.inr rfl⟩⟩

private noncomputable def lower (y : Box (m+n)) : Shell m n :=
  ⟨(front (unitInterval.symm (width y)) (stretch (width y,y)),back (stretch (width y,y))),by
    by_cases h : width y = 1
    · left; refine ⟨0,Or.inl ?_⟩; change unitInterval.symm (width y) = 0; rw [h,unitInterval.symm_one]
    · exact onEdge _ _ (stretch_edge _ (width_low y h))⟩

private theorem top_cont : Continuous (topFace (m := m) (n := n)) :=
  (front_cont.comp (continuous_const.prodMk continuous_id) |>.prodMk back_cont).subtype_mk _

private theorem low_cont : Continuous (lower (m := m) (n := n)) := by
  have c : Continuous (fun y : Box (m+n) => stretch (width y,y)) :=
    stretch_cont.comp (width_cont.prodMk continuous_id)
  apply Continuous.subtype_mk
  exact (front_cont.comp ((unitInterval.continuous_symm.comp width_cont).prodMk c)).prodMk
    (back_cont.comp c)

private theorem agree (y : Box (m+n)) (h : width y = 0) :
    lower (m := m) (n := n) y = topFace y := by
  apply Subtype.ext
  simp [lower,topFace,h,stretch0]

private theorem recover (y : Box (m+n)) :
    (fun j => Fin.append (m := m) (n := n+1)
      (fun i : Fin m => (topFace (m := m) (n := n) y).val.1 i.succ)
      (topFace (m := m) (n := n) y).val.2 (Fin.cast (Nat.add_assoc m n 1) j)) = y := by
  funext i
  generalize he : Fin.cast (Nat.add_assoc m n 1) i = j
  have hi : Fin.cast (Nat.add_assoc m n 1).symm j = i := by rw [← he]; simp
  cases j using Fin.addCases with
  | left j => rw [Fin.append_left]; exact congrArg y hi
  | right j => rw [Fin.append_right]; exact congrArg y hi

private theorem attaches_zero (a : Based (0:Y) m) (b : Based (0:Y) n)
    (c : Based (0:Y) (m+n)) (h : Attaches a b c) : cls c = 0 := by
  obtain ⟨H,hA,hB,hC,hD,_⟩ := h
  let F : I × Shell m n → Y := fun z => H z -
    (a.val (fun i => unitInterval.symm z.1 * z.2.val.1 i) +
     b.val (fun i => unitInterval.symm z.1 * z.2.val.2 i))
  have fc : Continuous F := by unfold F; fun_prop
  have f0 (z : Shell m n) : F (0,z) = 0 := by
    simp only [F,unitInterval.symm_zero,one_mul]
    rcases z.property with hz|hz
    · rw [hA z hz,a.property _ hz,zero_add,sub_self]
    · rw [hB z hz,b.property _ hz,add_zero,sub_self]
  have f1 (z : Shell m n) : F (1,z) = H (1,z) := by
    simp only [F,unitInterval.symm_one,zero_mul]
    rw [a.property _ ⟨0,Or.inl rfl⟩,b.property _ ⟨0,Or.inl rfl⟩,add_zero,sub_zero]
  have top (y : Box (m+n)) : H (1,topFace y) = c.val y := by
    rw [hC (topFace y) rfl,recover]
  have bot (y : Box (m+n)) : H (1,lower y) = 0 := by
    by_cases h : width y = 0
    · rw [agree y h,top]
      have he := stretch_edge (0,y) (by
        have hh := width_low y (by rw [h]; exact zero_ne_one)
        rw [h] at hh; exact hh)
      rw [stretch0] at he
      exact c.property _ he
    · apply hD
      exact fun he => h (unitInterval.symm_eq_one.mp he)
  have he : cls (GenLoop.const : Based (0:Y) (m+n)) = cls c := by
    apply (Deloop.eqVal _ _).mpr
    refine ⟨⟨⟨⟨fun z => F (z.1,topFace z.2) - F (z.1,lower z.2),?_⟩,?_,?_⟩,?_⟩⟩
    · exact (fc.comp (continuous_fst.prodMk (top_cont.comp continuous_snd))).sub
        (fc.comp (continuous_fst.prodMk (low_cont.comp continuous_snd)))
    · intro y; change F (0,topFace y) - F (0,lower y) = 0; rw [f0,f0,sub_self]
    · intro y; change F (1,topFace y) - F (1,lower y) = _; rw [f1,f1,top,bot,sub_zero]
    · intro t y hy
      change F (t,topFace y) - F (t,lower y) = 0
      rw [agree y (wide0 y hy),sub_self]
  exact he.symm


/-- Contract the extension over the product of disks. This also supplies
an attaching representative for every pair, independently of uniqueness. -/
private theorem attaches_const (a : Based (0:Y) m) (b : Based (0:Y) n) :
    Attaches a b GenLoop.const := by
  let F : I × Shell m n → Y := fun z =>
    a.val (fun i => unitInterval.symm z.1 * z.2.val.1 i) +
    b.val (fun i => unitInterval.symm z.1 * z.2.val.2 i)
  have endpt (z : Shell m n) : F (1,z) = 0 := by
    simp only [F,unitInterval.symm_one,zero_mul]
    rw [a.property _ ⟨0,Or.inl rfl⟩,b.property _ ⟨0,Or.inl rfl⟩,add_zero]
  refine ⟨⟨F,by unfold F; fun_prop⟩,?_,?_,fun z _ => endpt z,fun z _ => endpt z,?_⟩
  · intro z hz
    change F (0,z) = _
    simp [F]; exact a.property _ hz
  · intro z hz
    change F (0,z) = _
    simp [F]; exact b.property _ hz
  · intro t z h k
    change F (t,z) = _
    simp only [F,h,k,Pi.zero_apply,mul_zero]
    rw [a.property _ ⟨0,Or.inl rfl⟩,b.property _ ⟨0,Or.inl rfl⟩,add_zero]

private theorem vanishing (e : ∀ i, PiAt (0:Y) i ≃+ ℂ) : Vanishing (0:Y) := by
  refine ⟨?_,?_,?_⟩
  · intro a b
    apply (e 0).injective
    rw [map_add,map_add,add_comm]
  · intro n hn p a c
    constructor
    · rintro ⟨b,h,rfl⟩
      rw [track_eq p b a h,sub_self]
    · rintro rfl
      obtain ⟨b,h,_⟩ := backwards p a
      exact ⟨b,h,by rw [track_eq p b a h,sub_self]⟩
  · intro m n hm hn a b z
    constructor
    · rintro ⟨c,h,rfl⟩
      exact attaches_zero a b c h
    · rintro rfl
      exact ⟨GenLoop.const,attaches_const a b,rfl⟩

private theorem realization :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (y : Y),
      Realizes (fun _ => ℂ) heisPart y ∧ Vanishing y := by
  obtain ⟨Y,g,t,add,⟨e⟩⟩ := Deloop.model
  refine ⟨Y,t,0,⟨e,heis_zero 0 0,?_,?_⟩,vanishing e⟩
  · intro n hn p b a tr
    have h : ∀ u v, leftZero (fun _ => ℂ) heisPart n u v = 0 := by
      intro u v
      unfold leftZero
      rw [heis_zero]
      simp
    rw [track_eq p b a tr,h,heis_zero,sub_self]
    exact ⟨rfl,rfl⟩
  · intro m n hm hn a b c h
    rw [heis_zero,attaches_zero a b c h,map_zero,smul_zero]

end OMA.WittProof

open OMA.S_mo_88645 OMA.WittProof in
theorem OMA.solution : type_of% @OMA.S_mo_88645.main := by
  refine ⟨heis_lie, heis_zero, realization, ?_, conditions, collapse, ?_⟩
  · intro G inst B X t x hr
    refine ⟨?_, necessary G B X x hr, ?_⟩
    · obtain ⟨e, _, mixed, _⟩ := hr
      refine ⟨e, ?_⟩
      intro n hn p a c
      constructor
      · rintro ⟨b, hb, rfl⟩
        rw [map_sub]
        exact (mixed n hn p b a hb).1
      · intro hc
        obtain ⟨b,hb,_⟩ := backwards p a
        refine ⟨b,hb,(e n).injective ?_⟩
        rw [map_sub, ← hc]
        exact (mixed n hn p b a hb).1.symm
    · obtain ⟨e, _, mixed, _⟩ := hr
      intro n hn h hneg hadd y
      obtain ⟨p,hp⟩ := represent ((e 0).symm h)
      obtain ⟨a,ha⟩ := represent ((e n).symm y)
      obtain ⟨b,hb,hrev⟩ := backwards p a
      have f := (mixed n hn p b a hb).1
      have g := (mixed n hn (rev p) a b hrev).1
      rw [hp, ha, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at f
      rw [rev_cls, map_neg, hp, ha, AddEquiv.apply_symm_apply,
        AddEquiv.apply_symm_apply, hneg] at g
      have hb' : e n (cls b) = y + leftZero G B n h y := by rw [f]; abel
      rw [hb', hadd] at g
      calc
        _ = -(-(leftZero G B n h y + leftZero G B n h (leftZero G B n h y))) -
            leftZero G B n h y := by abel
        _ = 0 := by rw [g]; abel
  rintro ⟨X, t, x, hr⟩
  obtain ⟨h, hh⟩ := collapse 2 (by decide)
  obtain ⟨a, ha⟩ := necessary _ _ X x hr 2 (by decide) h 1
  exact zero_ne_one ((hh a).symm.trans ha)
