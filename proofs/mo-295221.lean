import OMAStatements.S_mo_295221
open OMA.S_mo_295221
open scoped Manifold ContDiff
open Set Filter
universe u
namespace Example295221
abbrev E := Fin 2 → ℂ
def shift (a b : ℤ) : ℂ := a + b * Complex.I
noncomputable def move (a b : ℤ) (x : E) : E := ![x 0 + shift a b, (-1 : ℂ)^a * x 1]
lemma move_zero (x : E) : move 0 0 x = x := by
  ext i
  fin_cases i <;> simp [move, shift]
lemma move_add (a b c d : ℤ) (x : E) :
    move a b (move c d x) = move (a+c) (b+d) x := by
  ext i
  fin_cases i <;> simp [move, shift, zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num)] <;> ring
def S : Setoid E where
  r x y := ∃ a b, move a b x = y
  iseqv := ⟨fun x => ⟨0, 0, move_zero x⟩,
    by
      rintro x y ⟨a,b,rfl⟩
      exact ⟨-a,-b,by rw [move_add, neg_add_cancel, neg_add_cancel, move_zero]⟩,
    by
      rintro x y z ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
      exact ⟨c+a,d+b,(move_add ..).symm⟩⟩
def M := ULift.{u} (Quotient S)
instance : TopologicalSpace M := inferInstanceAs (TopologicalSpace (ULift (Quotient S)))
def q : E → M := fun x => ULift.up (Quotient.mk S x)
lemma qs : Function.Surjective q := ULift.up_surjective.comp (@Quotient.mk_surjective E S)
lemma qq : Topology.IsQuotientMap q :=
  Homeomorph.ulift.symm.isQuotientMap.comp (@isQuotientMap_quotient_mk' E _ S)
lemma qc : Continuous q := qq.continuous
lemma qe {x y : E} : q x = q y ↔ ∃ a b, move a b x = y :=
  ⟨fun h => @Quotient.exact E S x y (congrArg ULift.down h),
    fun h => congrArg ULift.up (@Quotient.sound E S x y h)⟩
lemma move_diff (a b : ℤ) (x : E) : move a b x 0 - x 0 = shift a b := by
  simp [move]
lemma move_cd (a b : ℤ) : ContDiff ℂ ω (move a b) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (contDiff_apply ℂ ℂ 0).add contDiff_const
  · exact contDiff_const.mul (contDiff_apply ℂ ℂ 1)
lemma qo : IsOpenMap q := by
  intro s hs
  have he : q ⁻¹' (q '' s) = ⋃ a : ℤ, ⋃ b : ℤ, move a b ⁻¹' s := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨a,b,rfl⟩ := qe.mp h.symm
      exact ⟨a,b,hy⟩
    · rintro ⟨a,b,h⟩
      exact ⟨_,h,qe.mpr ⟨a,b,rfl⟩ |>.symm⟩
  apply qq.isOpen_preimage.mp
  rw [he]
  exact isOpen_iUnion fun a => isOpen_iUnion fun b => hs.preimage (move_cd a b).continuous
lemma shift_small {a b : ℤ} (h : ‖shift a b‖ < 1) : a = 0 ∧ b = 0 := by
  have ha := Complex.abs_re_le_norm (shift a b)
  have hb := Complex.abs_im_le_norm (shift a b)
  simp [shift, Complex.mul_re, Complex.mul_im] at ha hb h
  constructor
  · by_contra hn
    have hh : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    linarith
  · by_contra hn
    have hh : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    linarith
lemma shift_sub (a b c d : ℤ) : shift a b - shift c d = shift (a-c) (b-d) := by
  simp [shift]
  ring
def B (x : E) := Metric.ball (x 0) (1/3) |> (fun s => (fun y : E => y 0) ⁻¹' s)
lemma Bo (x : E) : IsOpen (B x) := Metric.isOpen_ball.preimage (continuous_apply 0)
lemma Bm (x : E) : x ∈ B x := Metric.mem_ball_self (by norm_num)
lemma Bi (x : E) : InjOn q (B x) := by
  intro y hy z hz h
  obtain ⟨a,b,rfl⟩ := qe.mp h
  have ht := dist_triangle (move a b y 0) (x 0) (y 0)
  rw [dist_eq_norm, move_diff, dist_comm (x 0)] at ht
  have hh := shift_small (a := a) (b := b) (by
    have hy' := Metric.mem_ball.mp hy
    have hz' := Metric.mem_ball.mp hz
    linarith)
  obtain ⟨rfl,rfl⟩ := hh
  rw [move_zero]
noncomputable def liftAt (x : E) (p : M) : E := by
  classical
  exact if h : p ∈ q '' B x then h.choose else x
lemma lift_mem (x : E) {p : M} (h : p ∈ q '' B x) : liftAt x p ∈ B x := by
  simpa [liftAt, h] using h.choose_spec.1
lemma lift_q (x : E) {p : M} (h : p ∈ q '' B x) : q (liftAt x p) = p := by
  simpa [liftAt, h] using h.choose_spec.2
lemma lift_eq (x : E) {y : E} (h : y ∈ B x) : liftAt x (q y) = y :=
  Bi x (lift_mem x ⟨y,h,rfl⟩) h (lift_q x ⟨y,h,rfl⟩)
noncomputable def sheet (x : E) : OpenPartialHomeomorph E M :=
  OpenPartialHomeomorph.ofContinuousOpen
    ⟨q, liftAt x, B x, q '' B x, fun y h => ⟨y,h,rfl⟩,
      fun _ => lift_mem x, fun _ => lift_eq x, fun _ => lift_q x⟩
    qc.continuousOn qo (Bo x)
noncomputable def rep (p : M) : E := (qs p).choose
lemma rep_q (p : M) : q (rep p) = p := (qs p).choose_spec
noncomputable instance : ChartedSpace E M where
  atlas := range fun x => (sheet x).symm
  chartAt p := (sheet (rep p)).symm
  mem_chart_source p := ⟨rep p,Bm _,rep_q p⟩
  chart_mem_atlas p := ⟨rep p,rfl⟩
lemma transition (x y : E) :
    ContDiffOn ℂ ω ((sheet.{u} x ≫ₕ (sheet y).symm) : E → E)
      (sheet.{u} x ≫ₕ (sheet y).symm).source := by
  intro z hz
  let e := sheet.{u} x ≫ₕ (sheet y).symm
  have hq (w : E) (hw : w ∈ e.source) : q (e w) = q w :=
    lift_q y hw.2
  obtain ⟨a,b,hab⟩ := qe.mp (hq z hz).symm
  let g : E → ℂ := fun w => e w 0 - w 0
  have hg : ContinuousAt g z :=
    ((continuous_apply 0).continuousAt.comp
      (e.continuousOn.continuousAt (e.open_source.mem_nhds hz))).sub
      (continuous_apply 0).continuousAt
  have hgz : g z = shift a b := by
    change e z 0 - z 0 = _
    rw [← hab, move_diff]
  suffices hh : ContDiffAt ℂ ω (e : E → E) z from hh.contDiffWithinAt
  apply ((move_cd a b).contDiffAt).congr_of_eventuallyEq
  · filter_upwards [e.open_source.mem_nhds hz, hg (Metric.ball_mem_nhds (g z) (by norm_num : (0:ℝ)<1))] with w hw hd
    obtain ⟨c,d,hcd⟩ := qe.mp (hq w hw).symm
    have he : g w = shift c d := by
      change e w 0 - w 0 = _
      rw [← hcd, move_diff]
    have hn : ‖shift (c-a) (d-b)‖ < 1 := by
      have hh := Metric.mem_ball.mp hd
      rwa [dist_eq_norm, he, hgz, shift_sub] at hh
    obtain ⟨hc,hd⟩ := shift_small hn
    rw [sub_eq_zero.mp hc, sub_eq_zero.mp hd] at hcd
    exact hcd.symm
instance : IsManifold 𝓘(ℂ,E) ω M := by
  letI : HasGroupoid M (contDiffGroupoid ω 𝓘(ℂ,E)) := ⟨by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    change ContDiffOn ℂ ω _ _ ∧ ContDiffOn ℂ ω _ _
    simpa using And.intro (transition x y) (transition y x)⟩
  exact IsManifold.mk
end Example295221
namespace Example295221
lemma sign_even (a : ℤ) : (-1 : ℂ) ^ (2*a) = 1 := by rw [zpow_mul]; norm_num
lemma sign_odd (a : ℤ) : (-1 : ℂ) ^ (2*a+1) = -1 := by
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), sign_even]
  simp
lemma qe_closed : IsClosed {p : E × E | q p.1 = q p.2} := by
  let r : E × E → ℝ := fun p => (p.2 0 - p.1 0).re
  let i : E × E → ℝ := fun p => (p.2 0 - p.1 0).im
  let f : E × E → ℂ := fun p => p.1 1
  let g : E × E → ℂ := fun p => p.2 1
  let Z := range (Int.cast : ℤ → ℝ)
  have hc : Continuous r := by dsimp [r]; fun_prop
  have hi : Continuous i := by dsimp [i]; fun_prop
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hz : IsClosed Z := Real.isClosed_range_intCast
  have he : {p : E × E | q p.1 = q p.2} =
      (((fun p => r p / 2) ⁻¹' Z ∩ i ⁻¹' Z) ∩ {p | g p = f p}) ∪
      (((fun p => (r p - 1) / 2) ⁻¹' Z ∩ i ⁻¹' Z) ∩ {p | g p = -f p}) := by
    ext ⟨x,y⟩
    change q x = q y ↔
      ((∃ a : ℤ, (a : ℝ) = r (x,y) / 2) ∧ (∃ b : ℤ, (b : ℝ) = i (x,y))) ∧ y 1 = x 1 ∨
      ((∃ a : ℤ, (a : ℝ) = (r (x,y)-1) / 2) ∧ (∃ b : ℤ, (b : ℝ) = i (x,y))) ∧ y 1 = -x 1
    rw [qe]
    constructor
    · rintro ⟨a,b,rfl⟩
      have hh : (∃ k : ℤ, a = 2*k) ∨ (∃ k : ℤ, a = 2*k+1) := by
        refine if h : a % 2 = 0 then Or.inl ⟨a/2, by omega⟩ else Or.inr ⟨a/2, by omega⟩
      obtain ⟨k,rfl⟩ | ⟨k,rfl⟩ := hh
      · left
        refine ⟨⟨⟨k,?_⟩,⟨b,?_⟩⟩,?_⟩
        · dsimp only [r]; rw [move_diff]; simp [shift, Complex.mul_re] <;> ring
        · dsimp only [i]; rw [move_diff]; simp [shift, Complex.mul_im]
        · simp [move, sign_even]
      · right
        refine ⟨⟨⟨k,?_⟩,⟨b,?_⟩⟩,?_⟩
        · dsimp only [r]; rw [move_diff]; simp [shift, Complex.mul_re] <;> ring
        · dsimp only [i]; rw [move_diff]; simp [shift, Complex.mul_im]
        · simp [move, sign_odd]
    · rintro (⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,h⟩ | ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,h⟩)
      · refine ⟨2*a,b,?_⟩
        ext j
        fin_cases j
        · apply Complex.ext <;>
            simp [move, shift, Complex.mul_re, Complex.mul_im] <;>
            simp [r, i] at ha hb <;> linarith
        · simpa [move, sign_even] using h.symm
      · refine ⟨2*a+1,b,?_⟩
        ext j
        fin_cases j
        · apply Complex.ext <;>
            simp [move, shift, Complex.mul_re, Complex.mul_im] <;>
            simp [r, i] at ha hb <;> linarith
        · simpa [move, sign_odd] using h.symm
  rw [he]
  exact ((hz.preimage (hc.div_const _)).inter (hz.preimage hi) |>.inter (isClosed_eq hg hf)).union
    (((hz.preimage ((hc.sub continuous_const).div_const _)).inter (hz.preimage hi)).inter
        (isClosed_eq hg hf.neg))
instance : T2Space M := by
  apply t2_iff_isClosed_diagonal.mpr
  apply ((qo.prodMap qo).isQuotientMap (qc.prodMap qc) (qs.prodMap qs)).isClosed_preimage.mp
  exact qe_closed
lemma qdiff : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ω q := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨qc.continuousAt, ?_⟩
  have hx : x ∈ (sheet x ≫ₕ (sheet (rep (q x))).symm).source :=
    ⟨Bm x, ⟨rep (q x), Bm _, rep_q _⟩⟩
  have h := transition x (rep (q x)) x hx
  have h' : ContDiffAt ℂ ω (liftAt (rep (q x)) ∘ q) x :=
    h.contDiffAt ((sheet x ≫ₕ (sheet (rep (q x))).symm).open_source.mem_nhds hx)
  simp [chartAt, ChartedSpace.chartAt]
  exact h'.contDiffWithinAt
instance : SecondCountableTopology M := by
  let bs := TopologicalSpace.countableBasis E
  let hb := TopologicalSpace.isBasis_countableBasis E
  apply TopologicalSpace.IsTopologicalBasis.secondCountableTopology
    (b := (fun s => q '' s) '' bs) _ ((TopologicalSpace.countable_countableBasis E).image _)
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨s,hs,rfl⟩
    exact qo s (hb.isOpen hs)
  · intro p v hp hv
    obtain ⟨x,rfl⟩ := qs p
    obtain ⟨s,hs,hx,hsv⟩ := hb.exists_subset_of_mem_open (show x ∈ q ⁻¹' v from hp) (hv.preimage qc)
    exact ⟨q '' s, ⟨s,hs,rfl⟩, ⟨x,hx,rfl⟩, image_subset_iff.mpr hsv⟩
def U : TopologicalSpace.Opens M := ⊤
def toU (x : M) : U := ⟨x, trivial⟩
def Q (x : E) : U := toU (q x)
lemma Qs : Function.Surjective Q := fun ⟨x,hx⟩ => (qs x).imp fun _ h => Subtype.ext h
lemma toUd : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ω toU := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(continuous_id.subtype_mk _).continuousAt, ?_⟩
  simp [chartAt, ChartedSpace.chartAt]
  change ContDiffWithinAt ℂ ω (liftAt (rep x) ∘ q) univ (liftAt (rep x) x)
  have hr : liftAt (rep x) x = rep x :=
    (congrArg (liftAt (rep x)) (rep_q x)).symm.trans (lift_eq (rep x) (Bm (rep x)))
  rw [hr]
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_id.congr_of_eventuallyEq
  filter_upwards [(Bo (rep x)).mem_nhds (Bm (rep x))] with y hy
  exact lift_eq (rep x) hy
lemma Qd : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ω Q := toUd.comp qdiff
abbrev A := HolomorphicFunctions 2 U
end Example295221
namespace Example295221
def pair (z w : ℂ) : E := ![z,w]
lemma pair_l (w : ℂ) : ContDiff ℂ ω (fun z => pair z w) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_id
  · exact contDiff_const
lemma pair_r (z : ℂ) : ContDiff ℂ ω (pair z) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_id
noncomputable def W (f : A) (w : ℂ) : ℂ := f (Q (pair 0 w))
lemma Wd (f : A) : Differentiable ℂ (W f) :=
  (contMDiff_iff_contDiff.mp (f.contMDiff.comp (Qd.comp (pair_r 0).contMDiff))).differentiable (by simp)
lemma const_first (f : A) (w z : ℂ) : f (Q (pair z w)) = W f w := by
  let g : ℂ → ℂ := fun z => f (Q (pair z w))
  have gd : Differentiable ℂ g :=
    (contMDiff_iff_contDiff.mp (f.contMDiff.comp (Qd.comp (pair_l w).contMDiff))).differentiable (by simp)
  apply gd.apply_eq_apply_of_bounded _ z 0
  refine ((isCompact_closedBall (0 : ℂ) 3).image gd.continuous).isBounded.subset ?_
  rintro _ ⟨v,rfl⟩
  let a := ⌊v.re / 2⌋
  let b := ⌊v.im⌋
  let u := v + shift (2 * -a) (-b)
  have hr : u.re = 2 * Int.fract (v.re/2) := by
    simp [u, a, shift, Int.fract, Complex.mul_re, -Int.self_sub_floor]
    ring
  have hi : u.im = Int.fract v.im := by simp [u, b, shift, Int.fract, Complex.mul_im, sub_eq_add_neg, -Int.self_sub_floor]
  have hn : ‖u‖ ≤ 3 := by
    calc
      ‖u‖ = ‖(u.re : ℂ) + (u.im : ℂ) * Complex.I‖ := congrArg norm (Complex.re_add_im u).symm
      _ ≤ ‖(u.re : ℂ)‖ + ‖(u.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ ≤ 3 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, hr, hi, abs_of_nonneg (by positivity : 0 ≤ 2 * Int.fract (v.re/2)),
          abs_of_nonneg (Int.fract_nonneg _)]
        linarith [Int.fract_lt_one (v.re/2), Int.fract_lt_one v.im]
  refine ⟨u, by simpa [Metric.mem_closedBall, dist_zero_right] using hn, ?_⟩
  have he : move (2 * -a) (-b) (pair v w) = pair u w := by
    ext j
    fin_cases j <;> simp [move, pair, u, sign_even]
  exact congrArg (fun x => f (toU x)) (qe.mpr ⟨_,_,he⟩).symm
lemma Wqe (f : A) (x : E) : f (Q x) = W f (x 1) := by
  have h : pair (x 0) (x 1) = x := by ext j; fin_cases j <;> rfl
  simpa only [h] using const_first f (x 1) (x 0)
lemma We (f : A) (w : ℂ) : W f (-w) = W f w := by
  have he : move 1 0 (pair 0 w) = pair 1 (-w) := by
    ext j
    fin_cases j <;> simp [move, shift, pair]
  rw [← const_first f (-w) 1]
  exact congrArg (fun x => f (toU x)) (qe.mpr ⟨1,0,he⟩).symm
def down (g : ℂ → ℂ) (he : ∀ w, g (-w) = g w) (p : M) : ℂ :=
  (Quotient.lift (fun x : E => g (x 1)) (by
    rintro x y ⟨a,b,rfl⟩
    change g (x 1) = g (move a b x 1)
    have hh : (∃ k : ℤ, a = 2*k) ∨ (∃ k : ℤ, a = 2*k+1) := by
      refine if h : a % 2 = 0 then Or.inl ⟨a/2, by omega⟩ else Or.inr ⟨a/2, by omega⟩
    obtain ⟨k,rfl⟩ | ⟨k,rfl⟩ := hh
    · simp [move, sign_even]
    · simp [move, sign_odd, he])) p.down
lemma down_q (g : ℂ → ℂ) (he : ∀ w, g (-w) = g w) (x : E) :
    down g he (q x) = g (x 1) := rfl
noncomputable def bundle (g : ℂ → ℂ) (gd : Differentiable ℂ g) (he : ∀ w, g (-w) = g w) : A := by
  have hc : Continuous (down g he) :=
    qq.continuous_iff.mpr (gd.continuous.comp (continuous_apply 1))
  have hd : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ω (down g he) := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨hc.continuousAt, ?_⟩
    have hg : ContDiff ℂ ω g := AnalyticOnNhd.contDiff fun z _ => gd.analyticAt z
    have hr : liftAt (rep x) x = rep x := by
      exact (congrArg (liftAt (rep x)) (rep_q x)).symm.trans (lift_eq (rep x) (Bm (rep x)))
    have ht : ContDiffWithinAt ℂ ω (down g he ∘ q) univ (rep x) :=
      (hg.comp (contDiff_apply ℂ ℂ 1)).contDiffAt.contDiffWithinAt
    simpa [chartAt, ChartedSpace.chartAt, show (⇑(sheet (rep x)) : E → M) = q from rfl,
      show (⇑(sheet (rep x)).symm : M → E) = liftAt (rep x) from rfl, hr] using ht
  exact ⟨down g he ∘ Subtype.val, hd.comp contMDiff_subtype_val⟩
lemma bundle_Q (g : ℂ → ℂ) (gd : Differentiable ℂ g) (he : ∀ w, g (-w) = g w) (x : E) :
    bundle g gd he (Q x) = g (x 1) := rfl
noncomputable def T (g : ℂ → ℂ) (w : ℂ) : ℂ := (2 : ℂ)⁻¹ * dslope (deriv g) 0 w
lemma odd_deriv {g : ℂ → ℂ} (gd : Differentiable ℂ g) (he : ∀ w, g (-w) = g w) (w : ℂ) :
    deriv g (-w) = -deriv g w := by
  have h := (gd (-w)).hasDerivAt.comp w (hasDerivAt_id w).neg
  have hh : g ∘ (Neg.neg : ℂ → ℂ) = g := funext he
  rw [hh] at h
  have h' := h.deriv
  simp at h'
  linear_combination h'
lemma d0 {g : ℂ → ℂ} (gd : Differentiable ℂ g) (he : ∀ w, g (-w) = g w) : deriv g 0 = 0 := by
  have h := odd_deriv gd he 0
  rw [neg_zero] at h
  linear_combination h / 2
lemma T_ne {g : ℂ → ℂ} (gd : Differentiable ℂ g) (he : ∀ w, g (-w) = g w)
    {w : ℂ} (hw : w ≠ 0) : T g w = (2 : ℂ)⁻¹ * (deriv g w / w) := by
  rw [T, dslope_of_ne _ hw, slope_def_field, d0 gd he, sub_zero, sub_zero]
lemma Te {g : ℂ → ℂ} (gd : Differentiable ℂ g) (he : ∀ w, g (-w) = g w) (w : ℂ) :
    T g (-w) = T g w := by
  by_cases hw : w = 0
  · simp [hw]
  rw [T_ne gd he (neg_ne_zero.mpr hw), T_ne gd he hw, odd_deriv gd he, neg_div_neg_eq]
lemma Td {g : ℂ → ℂ} (gd : Differentiable ℂ g) (he : ∀ w, g (-w) = g w) :
    Differentiable ℂ (T g) := by
  have hd (w : ℂ) : DifferentiableAt ℂ (deriv g) w := (gd.analyticAt w).deriv.differentiableAt
  have hc : ContinuousAt (dslope (deriv g) 0) 0 := by
    classical
    exact continuousAt_update_same.mpr ((hd 0).hasDerivAt.tendsto_slope)
  have h := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (f := T g) (univ_mem : (univ : Set ℂ) ∈ nhds 0)).mp
  apply differentiableOn_univ.mp
  apply h
  refine ⟨?_, continuousAt_const.mul hc⟩
  intro w hw
  have hw' : w ≠ 0 := hw.2
  apply DifferentiableAt.differentiableWithinAt
  apply ((differentiableAt_const (c := (2 : ℂ)⁻¹)).mul ((hd w).div differentiableAt_id hw')).congr_of_eventuallyEq
  filter_upwards [isOpen_compl_singleton.mem_nhds hw'] with v hv
  exact T_ne gd he hv
end Example295221
namespace Example295221
noncomputable def DD (f : A) : A := bundle (T (W f)) (Td (Wd f) (We f)) (Te (Wd f) (We f))
lemma WDD (f : A) (w : ℂ) : W (DD f) w = T (W f) w := rfl
lemma A_ext {f g : A} (h : ∀ w : ℂ, w ≠ 0 → W f w = W g w) : f = g := by
  have he : EqOn (W f) (W g) ({0}ᶜ : Set ℂ) := fun w hw => h w hw
  have hc := he.closure (Wd f).continuous (Wd g).continuous
  rw [(dense_compl_singleton (0 : ℂ)).closure_eq] at hc
  apply ContMDiffMap.ext
  intro p
  obtain ⟨x,rfl⟩ := Qs p
  rw [Wqe f, Wqe g]
  exact hc (mem_univ _)
lemma Tder (f : A) {w v : ℂ} (hw : w ≠ 0) (h : HasDerivAt (W f) v w) :
    W (DD f) w = (2 : ℂ)⁻¹ * (v / w) := by
  rw [WDD, T_ne (Wd f) (We f) hw, h.deriv]
noncomputable def D : Derivation ℂ A A where
  toLinearMap :=
    { toFun := DD
      map_add' := by
        intro f g
        apply A_ext
        intro w hw
        change W (DD (f+g)) w = W (DD f) w + W (DD g) w
        rw [Tder (f+g) hw (((Wd f w).hasDerivAt).add ((Wd g w).hasDerivAt)),
          Tder f hw (Wd f w).hasDerivAt, Tder g hw (Wd g w).hasDerivAt]
        ring
      map_smul' := by
        intro c f
        apply A_ext
        intro w hw
        change W (DD (c • f)) w = c * W (DD f) w
        rw [Tder (c • f) hw ((Wd f w).hasDerivAt.const_mul c),
          Tder f hw (Wd f w).hasDerivAt]
        ring }
  map_one_eq_zero' := by
    apply A_ext
    intro w hw
    change W (DD 1) w = 0
    rw [Tder 1 hw (hasDerivAt_const w (1 : ℂ))]
    simp
  leibniz' := by
    intro f g
    apply A_ext
    intro w hw
    change W (DD (f*g)) w = W f w * W (DD g) w + W g w * W (DD f) w
    rw [Tder (f*g) hw ((Wd f w).hasDerivAt.mul (Wd g w).hasDerivAt),
      Tder f hw (Wd f w).hasDerivAt, Tder g hw (Wd g w).hasDerivAt]
    change (2 : ℂ)⁻¹ * ((deriv (W f) w * W g w + W f w * deriv (W g) w) / w) = _
    ring
noncomputable def F : A :=
  bundle (fun w => w*w) (differentiable_id.mul differentiable_id) (fun _ => neg_mul_neg ..)
lemma D_F : D F = 1 := by
  apply A_ext
  intro w hw
  change W (DD F) w = 1
  rw [Tder F hw ((hasDerivAt_id w).mul (hasDerivAt_id w))]
  dsimp
  field_simp
  simp [pair]
  ring
lemma F_crit : mfderiv 𝓘(ℂ,E) 𝓘(ℂ,ℂ) F (Q 0) = 0 := by
  let p := Q 0
  let e := chartAt E (q 0)
  let j : U → E := e ∘ Subtype.val
  have hp : q 0 ∈ e.source := mem_chart_source E (q 0)
  have he : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ω (e : M → E) (q 0) :=
    contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hp)
  have hj : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ω j p :=
    he.comp p (contMDiff_subtype_val p)
  have hl : ∀ᶠ x in nhds p, q (j x) = x.val := by
    filter_upwards [(e.open_source.preimage continuous_subtype_val).mem_nhds hp] with x hx
    exact e.left_inv hx
  have h0 : j p 1 = 0 := by
    obtain ⟨a,b,hab⟩ := qe.mp (hl.self_of_nhds).symm
    rw [← hab]
    simp [move]
  have hloc : (F : U → ℂ) =ᶠ[nhds p] (F ∘ Q) ∘ j := by
    filter_upwards [hl] with x hx
    exact congrArg F (Subtype.ext hx).symm
  have hF : mfderiv 𝓘(ℂ,E) 𝓘(ℂ,ℂ) (F ∘ Q) (j p) = 0 := by
    rw [mfderiv_eq_fderiv]
    let L : E →L[ℂ] ℂ := ContinuousLinearMap.proj 1
    have hh := (L.hasFDerivAt (x := j p)).mul (L.hasFDerivAt (x := j p))
    have hh' : HasFDerivAt (F ∘ Q) (L (j p) • L + L (j p) • L) (j p) := hh
    have hz : L (j p) = 0 := h0
    change fderiv ℂ (F ∘ Q) (j p) = (0 : E →L[ℂ] ℂ)
    refine hh'.fderiv.trans ?_
    apply ContinuousLinearMap.ext
    intro v
    change L (j p) * L v + L (j p) * L v = 0
    rw [hz, zero_mul, zero_add]
  rw [hloc.mfderiv_eq, mfderiv_comp p ((F.contMDiff.comp Qd) (j p) |>.mdifferentiableAt (by simp))
    (hj.mdifferentiableAt (by simp)), hF]
  rfl
end Example295221
open Example295221
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295221.main) := by
  intro h
  obtain ⟨X, _, hX⟩ := h 2 M U (by
    change IsConnected (univ : Set M)
    have hu : q '' (univ : Set E) = (univ : Set M) := by
      rw [image_univ, qs.range_eq]
    rw [← hu]
    exact isConnected_univ.image q qc.continuousOn) D
  have hx := hX F (Q 0)
  rw [D_F, F_crit] at hx
  change (1 : ℂ) = 0 at hx
  exact one_ne_zero hx
