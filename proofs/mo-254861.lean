import OMAStatements.S_mo_254861

/-!
# The half-turn flat three-manifold detects an associativity obstruction

Source: https://mathoverflow.net/questions/254861/do-there-exist-closed-manifolds-m-with-bdiffm-having-nontrivial-first-post
Credit: @Cameron-Lyons

Take the mapping torus of minus the identity on a two-torus. On the
universal cover rotate the plane by a quarter turn and reverse height.
The square downstairs is time one of the smooth vertical flow.

For a path H from id to f², the lift starting at id commutes with deck
transformations. Its endpoint is a deck transformation times the square
of the displayed lift. Commuting with a horizontal translation forces
nonzero vertical displacement. A relative homotopy between fH and Hf,
even just at the origin, would make that displacement equal its negative.

For the obstruction interpretation see R. Brown and O. Mucuk,
Covering groups of non-connected topological groups revisited,
Math. Proc. Cambridge Philos. Soc. 115 (1994), Corollary 5.5 and
the remark following it. In the normalized bar construction for C₂
the multiplication paths amount to choosing H. The only nondegenerate
triple compares fH with Hf. Varying H over paths in Diff realizes every
change by a normalized two-cochain. A zero class would therefore give
a choice with a filling, which the evaluated obstruction rules out.
-/

namespace OMA.S_mo_254861

open Function Filter Set unitInterval
open scoped Classical Topology Manifold ContDiff

noncomputable section

/-! ## The half-turn deck group -/

def sign (n : ℤ) : ℤ := if Even n then 1 else -1

@[simp] lemma sign_zero : sign 0 = 1 := by simp [sign]
@[simp] lemma sign_one : sign 1 = -1 := by simp [sign]
@[simp] lemma sign_neg (n : ℤ) : sign (-n) = sign n := by simp [sign]
@[simp] lemma sign_square (n : ℤ) : sign n * sign n = 1 := by
  unfold sign
  split <;> norm_num

lemma sign_add (n m : ℤ) : sign (n+m) = sign n * sign m := by
  by_cases hn : Even n <;> by_cases hm : Even m <;> simp [sign, Int.even_add, hn, hm]

structure Deck where
  a : ℤ
  b : ℤ
  n : ℤ

lemma Deck.ext {g h : Deck} (ha : g.a = h.a) (hb : g.b = h.b)
    (hn : g.n = h.n) : g = h := by
  cases g; cases h
  simp_all

instance : One Deck where
  one := ⟨0,0,0⟩
instance : Mul Deck where
  mul g h := ⟨g.a + sign g.n * h.a,g.b + sign g.n * h.b,g.n + h.n⟩
instance : Inv Deck where
  inv g := ⟨-(sign g.n * g.a),-(sign g.n * g.b),-g.n⟩
lemma deck_mul (g h : Deck) : g*h =
    ⟨g.a + sign g.n * h.a, g.b + sign g.n * h.b, g.n + h.n⟩ := rfl

lemma deck_inv (g : Deck) : g⁻¹ = ⟨-(sign g.n * g.a),-(sign g.n * g.b),-g.n⟩ := rfl

lemma deck_one : (1 : Deck) = ⟨0,0,0⟩ := rfl

instance : Group Deck where
  one_mul g := by
    apply Deck.ext <;> simp [deck_mul,deck_one]
  mul_one g := by
    apply Deck.ext <;> simp [deck_mul,deck_one]
  mul_assoc g h k := by
    apply Deck.ext <;> simp only [deck_mul,sign_add] <;> ring
  inv_mul_cancel g := by
    apply Deck.ext <;> simp [deck_mul,deck_one,deck_inv]

def move (g : Deck) (x : Three) : Three :=
  (g.a + (sign g.n : ℝ)*x.1,g.b + (sign g.n : ℝ)*x.2.1,g.n + x.2.2)

instance : MulAction Deck Three where
  smul := move
  one_smul x := by change move 1 x = x; simp [move,deck_one]
  mul_smul g h x := by
    change move (g*h) x = move g (move h x)
    simp only [move,deck_mul,sign_add,Int.cast_add,Int.cast_mul,Prod.mk.injEq]
    refine ⟨?_,?_,?_⟩ <;> ring

lemma move_smooth (g : Deck) : ContDiff ℝ ∞ (fun x : Three => g • x) := by
  change ContDiff ℝ ∞ (move g)
  unfold move
  fun_prop

instance : ContinuousConstSMul Deck Three where
  continuous_const_smul g := (move_smooth g).continuous

instance : IsCancelSMul Deck Three := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro g x h
  change move g x = x at h
  have hn : (g.n : ℝ) + x.2.2 = x.2.2 := congrArg (fun t => t.2.2) h
  have hg : g.n = 0 := by exact_mod_cast (show (g.n : ℝ) = 0 by linarith)
  have ha : (move g x).1 = x.1 := congrArg Prod.fst h
  have hb : (move g x).2.1 = x.2.1 := congrArg (fun t => t.2.1) h
  simp [move,hg] at ha hb
  exact Deck.ext ha hb hg

/-! ## Proper discontinuity and compact fundamental domain -/

lemma sign_abs (k : ℤ) (x : ℝ) : |(sign k : ℝ)*x| = |x| := by
  unfold sign
  split <;> simp

lemma bound_int {C : ℝ} {m N : ℤ} (hN : 2*C < (N : ℝ)) {x : ℝ}
    (hx : |x| ≤ C) (hy : |(m : ℝ)+x| ≤ C) : m ∈ Icc (-N) N := by
  rw [abs_le] at hx hy
  have : -(N : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (N : ℝ) := by constructor <;> linarith
  exact_mod_cast this

instance : ProperlyDiscontinuousSMul Deck Three where
  finite_disjoint_inter_image := by
    intro K L hK hL
    obtain ⟨C,hC⟩ := (hK.union hL).isBounded.exists_norm_le
    obtain ⟨N,hN⟩ := exists_int_gt (2*C)
    let d := fun g : Deck => (g.a,g.b,g.n)
    have hd : Injective d := by
      intro g h e
      simp only [d,Prod.mk.injEq] at e
      exact Deck.ext e.1 e.2.1 e.2.2
    have hfin := finite_Icc (-N) N
    apply ((hfin.prod (hfin.prod hfin)).preimage hd.injOn).subset
    rintro g ⟨_,⟨x,hx,rfl⟩,hy⟩
    have h₁ := hC x (Or.inl hx)
    have h₂ := hC (move g x) (Or.inr hy)
    simp only [move,Prod.norm_def,Real.norm_eq_abs,max_le_iff] at h₁ h₂
    exact ⟨bound_int hN (by rw [sign_abs]; exact h₁.1) h₂.1,
      bound_int hN (by rw [sign_abs]; exact h₁.2.1) h₂.2.1,
      bound_int hN h₁.2.2 h₂.2.2⟩

abbrev Half := MulAction.orbitRel.Quotient Deck Three

def proj : Three → Half := Quotient.mk _

lemma cov : IsQuotientCoveringMap proj Deck :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

lemma cover : IsCoveringMap proj := cov.isCoveringMap

lemma onto : Surjective proj := Quotient.mk_surjective

@[simp] lemma proj_move (g : Deck) (x : Three) : proj (g • x) = proj x :=
  cov.map_smul g

lemma same {x y : Three} : proj x = proj y ↔ ∃ g : Deck, g • y = x :=
  cov.apply_eq_iff_mem_orbit

lemma whole : CompactSpace Half := by
  let K := Icc (0 : ℝ) 1
  have hc : IsCompact K := isCompact_Icc
  have h : ∀ x : ℝ, ((-⌊x⌋ : ℤ) : ℝ)+x ∈ K := by
    intro x
    rw [Int.cast_neg]
    exact ⟨by linarith [Int.floor_le x],by linarith [Int.lt_floor_add_one x]⟩
  have he : proj '' (K ×ˢ K ×ˢ K) = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨x,rfl⟩ := onto p
    let n := -⌊x.2.2⌋
    let g : Deck := ⟨-⌊(sign n : ℝ)*x.1⌋,-⌊(sign n : ℝ)*x.2.1⌋,n⟩
    exact ⟨g • x,⟨h _,h _,h _⟩,proj_move _ _⟩
  rw [← isCompact_univ_iff,← he]
  exact (hc.prod (hc.prod hc)).image cover.continuous

lemma manifold_separation : T2Space Half ∧ SecondCountableTopology Half ∧ ConnectedSpace Half :=
  ⟨inferInstance,ContinuousConstSMul.secondCountableTopology,inferInstance⟩

/-! ## Smooth structure in covering charts -/

lemma inverse_chart {e : OpenPartialHomeomorph Half Three}
    (he : e ∈ atlas Three Half) : ⇑e.symm = proj := by
  obtain ⟨q,rfl⟩ := he
  simp only [chartAt_self_eq,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.refl_symm,OpenPartialHomeomorph.refl_trans,
    IsLocalHomeomorph.localInverseAt_symm]
  rfl

lemma smooth_in_chart {e : OpenPartialHomeomorph Half Three}
    (he : e ∈ atlas Three Half) {x : Three} (hx : proj x ∈ e.source) :
    ContDiffAt ℝ ∞ (e ∘ proj) x := by
  have h : proj (e (proj x)) = proj x := by
    have hl := e.left_inv hx
    rwa [inverse_chart he] at hl
  obtain ⟨g,hg⟩ := same.mp h
  apply (move_smooth g).contDiffAt.congr_of_eventuallyEq
  have hv : ∀ᶠ y in 𝓝 x, (g • y : Three) ∈ e.target :=
    (move_smooth g).continuous.continuousAt (e.open_target.mem_nhds (hg.symm ▸ e.map_source hx))
  filter_upwards [hv] with y hy
  change e (proj y) = g • y
  conv_lhs => rw [← proj_move g y, ← inverse_chart he]
  exact e.right_inv hy

lemma smooth_half : IsManifold 𝓘(ℝ, Three) ∞ Half := by
  apply isManifold_of_contDiffOn
  intro e e' he he' x hx
  have hx' : e.symm x ∈ e'.source := hx.1.2
  change ContDiffWithinAt ℝ ∞ (e' ∘ e.symm) _ x
  rw [inverse_chart he] at hx' ⊢
  exact (smooth_in_chart he' hx').contDiffWithinAt

lemma smooth_proj : ContMDiff 𝓘(ℝ, Three) 𝓘(ℝ, Three) ∞ proj := by
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨cover.continuous.continuousAt,?_⟩
  change ContMDiffAt 𝓘(ℝ, Three) 𝓘(ℝ, Three) ∞ (chartAt Three (proj x) ∘ proj) x
  exact (smooth_in_chart (ChartedSpace.chart_mem_atlas _) (mem_chart_source _ _)).contMDiffAt

lemma smooth_lift (f : Half → Half) (r : Three → Three)
    (hr : ContDiff ℝ ∞ r) (h : ∀ x, f (proj x) = proj (r x)) :
    ContMDiff 𝓘(ℝ, Three) 𝓘(ℝ, Three) ∞ f := by
  intro p
  rw [contMDiffAt_iff_source]
  change ContMDiffWithinAt 𝓘(ℝ, Three) 𝓘(ℝ, Three) ∞
    (f ∘ (chartAt Three p).symm) _ _
  rw [inverse_chart (ChartedSpace.chart_mem_atlas _), show f ∘ proj = proj ∘ r from funext h]
  exact ((smooth_proj.comp hr.contMDiff) _).contMDiffWithinAt

lemma smooth_family (a : ℝ → Half → Half) (r : ℝ × Three → Three)
    (hr : ContDiff ℝ ∞ r) (h : ∀ t x, a t (proj x) = proj (r (t,x))) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Three)) 𝓘(ℝ, Three) ∞
      (fun z : ℝ × Half => a z.1 z.2) := by
  intro p
  rw [contMDiffAt_iff_source]
  have he : (fun z : ℝ × Three => a z.1 ((chartAt Three p.2).symm z.2)) = proj ∘ r := by
    rw [inverse_chart (ChartedSpace.chart_mem_atlas _)]
    exact funext fun z => h z.1 z.2
  change ContMDiffWithinAt 𝓘(ℝ, ℝ × Three) 𝓘(ℝ, Three) ∞
    (fun z : ℝ × Three => a z.1 ((chartAt Three p.2).symm z.2)) _ _
  rw [he]
  exact ((smooth_proj.comp hr.contMDiff) _).contMDiffWithinAt

def descend (r : Three → Three) (h : ∀ g : Deck, ∀ x : Three,
    proj (r (g • x)) = proj (r x)) : Half → Half :=
  Quotient.lift (proj ∘ r) (by
    rintro x y ⟨g,rfl⟩
    exact h g y)

/-! ## Quarter turn and vertical flow -/

def turn (x : Three) : Three := (-x.2.1,x.1,-x.2.2)

lemma turn_smooth : ContDiff ℝ ∞ turn := by unfold turn; fun_prop

@[simp] lemma turn_zero : turn 0 = 0 := by simp [turn]

lemma turn_deck (g : Deck) (x : Three) :
    turn (g • x) = (⟨-g.b,g.a,-g.n⟩ : Deck) • turn x := by
  change turn (move g x) = move _ (turn x)
  simp only [turn,move,sign_neg,Int.cast_neg,Prod.mk.injEq]
  refine ⟨?_,trivial,?_⟩ <;> ring

def rotate := descend turn (by
  intro g x
  rw [turn_deck,proj_move])

lemma rotate_proj (x : Three) : rotate (proj x) = proj (turn x) := rfl

lemma rotate_smooth : ContMDiff 𝓘(ℝ, Three) 𝓘(ℝ, Three) ∞ rotate :=
  smooth_lift _ _ turn_smooth rotate_proj

lemma rotate_four (p : Half) : rotate (rotate (rotate (rotate p))) = p := by
  obtain ⟨x,rfl⟩ := onto p
  simp only [rotate_proj]
  simp [turn]

def quarter : Half ≃ₜ Half where
  toFun := rotate
  invFun := rotate ∘ rotate ∘ rotate
  left_inv := rotate_four
  right_inv := rotate_four
  continuous_toFun := rotate_smooth.continuous
  continuous_invFun := (rotate_smooth.comp (rotate_smooth.comp rotate_smooth)).continuous

lemma quarter_proj (x : Three) : quarter (proj x) = proj (turn x) := rfl

lemma fixed_origin : quarter (proj 0) = proj 0 := by rw [quarter_proj,turn_zero]

def shift (t : ℝ) (x : Three) : Three := (x.1,x.2.1,x.2.2+t)

lemma shift_smooth (t : ℝ) : ContDiff ℝ ∞ (shift t) := by unfold shift; fun_prop

lemma shift_deck (t : ℝ) (g : Deck) (x : Three) :
    shift t (g • x) = g • shift t x := by
  change shift t (move g x) = move g (shift t x)
  simp [shift,move,add_assoc]

def flow (t : ℝ) := descend (shift t) (by
  intro g x
  rw [shift_deck,proj_move])

lemma flow_proj (t : ℝ) (x : Three) : flow t (proj x) = proj (shift t x) := rfl

lemma flow_smooth (t : ℝ) : ContMDiff 𝓘(ℝ, Three) 𝓘(ℝ, Three) ∞ (flow t) :=
  smooth_lift _ _ (shift_smooth t) (flow_proj t)

lemma undo_flow (t : ℝ) (p : Half) : flow (-t) (flow t p) = p := by
  obtain ⟨x,rfl⟩ := onto p
  simp [flow_proj,shift]

def travel (t : ℝ) : Half ≃ₜ Half where
  toFun := flow t
  invFun := flow (-t)
  left_inv := undo_flow t
  right_inv p := by simpa only [neg_neg] using undo_flow (-t) p
  continuous_toFun := (flow_smooth _).continuous
  continuous_invFun := (flow_smooth _).continuous

lemma family_smooth :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Three)) 𝓘(ℝ, Three) ∞
      (fun z : ℝ × Half => travel z.1 z.2) :=
  smooth_family flow (fun z => shift z.1 z.2) (by unfold shift; fun_prop) flow_proj

lemma time_zero (p : Half) : travel 0 p = p := by
  obtain ⟨x,rfl⟩ := onto p
  change proj (shift 0 x) = proj x
  simp [shift]

lemma time_one (p : Half) : travel 1 p = quarter (quarter p) := by
  obtain ⟨x,rfl⟩ := onto p
  change proj (shift 1 x) = proj (turn (turn x))
  refine same.mpr ⟨⟨0,0,1⟩,?_⟩
  change move _ (turn (turn x)) = shift 1 x
  simp [move,turn,shift,add_comm]

/-! ## Lifting arbitrary paths of maps -/

lemma lift_family (H : C(I × Half, Half)) (h : ∀ x, H (0,x) = x) :
    ∃ L : C(I × Three, Three), (∀ x, L (0,x) = x) ∧
      ∀ t x, proj (L (t,x)) = H (t,proj x) := by
  let R : C(I × Three, Half) :=
    ⟨fun z => H (z.1,proj z.2), H.continuous.comp
      (continuous_fst.prodMk (cover.continuous.comp continuous_snd))⟩
  have hz : ∀ x, R (0,x) = proj (ContinuousMap.id Three x) := fun x => h (proj x)
  exact ⟨cover.liftHomotopy R _ hz,cover.liftHomotopy_zero R _ hz,
    fun t x => congrFun (cover.liftHomotopy_lifts R _ hz) (t,x)⟩

lemma equivariant (H : C(I × Half, Half)) (L : C(I × Three, Three))
    (hz : ∀ x, L (0,x) = x) (hl : ∀ t x, proj (L (t,x)) = H (t,proj x))
    (g : Deck) (x : Three) (t : I) : L (t,g • x) = g • L (t,x) := by
  have he : (fun u : I => L (u,g • x)) = fun u => g • L (u,x) := by
    refine cover.eq_of_comp_eq (by fun_prop)
      ((move_smooth g).continuous.comp (show Continuous (fun u : I => L (u,x)) by fun_prop))
      ?_ 0 ?_
    · funext u
      simp only [comp_apply,hl,proj_move]
    · simp [hz]
  exact congrFun he t

lemma endpoint (L : C(I × Three, Three)) (r : Three → Three)
    (hr : Continuous r) (h : ∀ x, proj (L (1,x)) = proj (r x)) :
    ∃ d : Deck, ∀ x, L (1,x) = d • r x := by
  obtain ⟨d,hd⟩ := same.mp (h 0)
  have he : (fun x => L (1,x)) = fun x => d • r x := by
    refine cover.eq_of_comp_eq (by fun_prop) ((move_smooth d).continuous.comp hr) ?_ 0 hd.symm
    funext x
    simp only [comp_apply,h,proj_move]
  exact ⟨d,congrFun he⟩

/-! ## The order-two component and vertical displacement -/

lemma nontrivial :
    ¬ ∃ H : C(I × Half, Half), (∀ x, H (0,x) = x) ∧ ∀ x, H (1,x) = quarter x := by
  rintro ⟨H,hz,ho⟩
  obtain ⟨L,h0,hl⟩ := lift_family H hz
  obtain ⟨d,hd⟩ := endpoint L turn turn_smooth.continuous (by
    intro x; rw [hl,ho,quarter_proj])
  let g : Deck := ⟨0,0,1⟩
  have eq := equivariant H L h0 hl g 0 1
  rw [hd,hd] at eq
  have e := congrArg (fun v : Three => v.2.2) eq
  change (move d (turn (move g 0))).2.2 = (move g (move d (turn 0))).2.2 at e
  simp only [move,turn,g,Prod.snd_zero,Int.cast_one,add_zero,neg_zero] at e
  linarith

lemma vertical (H : C(I × Half, Half)) (L : C(I × Three, Three))
    (ho : ∀ x, H (1,x) = quarter (quarter x))
    (hz : ∀ x, L (0,x) = x) (hl : ∀ t x, proj (L (t,x)) = H (t,proj x)) :
    (L (1,0)).2.2 ≠ 0 := by
  obtain ⟨d,hd⟩ := endpoint L (turn ∘ turn)
    (turn_smooth.continuous.comp turn_smooth.continuous) (by
      intro x; rw [hl,ho,quarter_proj,quarter_proj]; rfl)
  intro hn
  rw [hd,comp_apply,turn_zero,turn_zero] at hn
  change (move d 0).2.2 = 0 at hn
  simp [move] at hn
  let g : Deck := ⟨1,0,0⟩
  have eq := equivariant H L hz hl g 0 1
  rw [hd,hd] at eq
  have e := congrArg (fun v : Three => v.1) eq
  change (move d (turn (turn (move g 0)))).1 = (move g (move d (turn (turn 0)))).1 at e
  simp [move,turn,g,hn] at e
  linarith

/-! ## The obstruction already survives evaluation at one point -/

lemma lift_ends (K : C(I × I, Half))
    (u v : C(I,Three)) (hz : u 0 = v 0)
    (hl : ∀ t, K (0,t) = proj (u t)) (hr : ∀ t, K (1,t) = proj (v t))
    (h0 : ∀ t, K (t,0) = K (0,0)) (h1 : ∀ t, K (t,1) = K (0,1)) :
    u 1 = v 1 := by
  let S := cover.liftHomotopy K u hl
  have hs : ∀ a b, proj (S (a,b)) = K (a,b) :=
    fun a b => congrFun (cover.liftHomotopy_lifts K u hl) (a,b)
  have hu : ∀ b, S (0,b) = u b := cover.liftHomotopy_zero K u hl
  have edge (b : I) (hb : ∀ t, K (t,b) = K (0,b)) : S (1,b) = u b := by
    rw [← hu]
    apply cover.const_of_comp (g := fun a => S (a,b)) (by fun_prop)
    intro a a'
    rw [hs,hs]
    exact (hb a).trans (hb a').symm
  have he : (fun b => S (1,b)) = v := by
    apply cover.eq_of_comp_eq (by fun_prop) v.continuous _ 0 ((edge 0 h0).trans hz)
    funext b
    exact (hs 1 b).trans (hr b)
  exact (edge 1 h1).symm.trans (congrFun he 1)

lemma no_filling : ¬ evaluatedFilling quarter (proj 0) := by
  rintro ⟨H,hz,ho,K,hK0,hK1,h0,h1⟩
  obtain ⟨L,hL,hl⟩ := lift_family H hz
  let v : C(I,Three) := ⟨fun t => L (t,0),by fun_prop⟩
  let u : C(I,Three) := ⟨turn ∘ v,turn_smooth.continuous.comp v.continuous⟩
  have hu : ∀ t, proj (u t) = quarter (H (t,proj 0)) := by
    intro t
    rw [← hl,quarter_proj]
    rfl
  have hv : ∀ t, proj (v t) = H (t,proj 0) := fun t => hl t 0
  have he : u 1 = v 1 := by
    apply lift_ends K
    · change turn (L (0,0)) = L (0,0)
      rw [hL,turn_zero]
    · intro t; rw [hK0,hu]
    · intro t; rw [hK1,fixed_origin,hv]
    · exact fun t => (h0 t).trans (h0 0).symm
    · exact fun t => (h1 t).trans (h1 0).symm
  have eq := congrArg (fun x : Three => x.2.2) he
  change -(L (1,0)).2.2 = (L (1,0)).2.2 at eq
  exact vertical H L ho hL hl (by linarith)

end

end OMA.S_mo_254861

open OMA.S_mo_254861

theorem OMA.solution : type_of% @OMA.S_mo_254861.main := by
  obtain ⟨ht,hs,hc⟩ := manifold_separation
  exact ⟨Half,inferInstance,inferInstance,ht,hs,whole,hc,smooth_half,
    quarter,rotate_smooth,rotate_smooth.comp (rotate_smooth.comp rotate_smooth),
    nontrivial,⟨travel,family_smooth,time_zero,time_one⟩,proj 0,fixed_origin,no_filling⟩
