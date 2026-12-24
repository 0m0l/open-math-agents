-- Credit: @longvvy
import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1

/-!
# Uniform velocity bounds for vertically invariant periodic flows

We work on the open time interval when differentiating. Compactness handles the
initial half of the interval, including time zero. On the remaining half we apply
the scalar maximum principle to the vertical velocity and the planar vorticity.

For either horizontal component, integrate across a transverse segment. The flux
across a full period is conserved. A comparison with a quadratic function of
segment length then bounds the component itself, using only the vorticity bound.
The argument for this last step is in `transverse`.
-/

open NavierStokes Set InnerProductSpace ContDiff EuclideanGeometry MeasureTheory Filter Topology
open scoped Laplacian
noncomputable section
namespace Flow
abbrev E := EuclideanSpace ℝ (Fin 3)

abbrev P := E × ℝ
abbrev I := Fin 3
abbrev S := P → ℝ

def e (i : I) : E := EuclideanSpace.single i 1
def X (i : I) : P := (e i, 0)
def Y : P := (0, 1)
def W (T : ℝ) : Set (P) := univ ×ˢ Ioo 0 T
def D {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : P) (f : (P) → F) (z : P) := fderiv ℝ f z b
def Sm (T : ℝ) (f : S) := ∀ z ∈ W T, ContDiffAt ℝ ∞ f z
def Per (T : ℝ) (f : S) := ∀ t ∈ Ioo 0 T, IsOnePeriodic fun x => f (x,t)

variable {T : ℝ} {f g : S} {z : P}

lemma wo (T : ℝ) : IsOpen (W T) := isOpen_univ.prod isOpen_Ioo

lemma Sm.df (h : Sm T f) (hz : z ∈ W T) : DifferentiableAt ℝ f z :=
  (h z hz).differentiableAt (by simp)

lemma Sm.d (h : Sm T f) (a : P) : Sm T (D a f) := by
  intro z hz
  exact ((h z hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma Sm.mul (h : Sm T f) (k : Sm T g) : Sm T (fun z => f z * g z) :=
  fun z hz => (h z hz).mul (k z hz)

lemma Sm.sub (h : Sm T f) (k : Sm T g) : Sm T (fun z => f z - g z) :=
  fun z hz => (h z hz).sub (k z hz)

lemma Dsub (h : Sm T f) (k : Sm T g) (a : P) (hz : z ∈ W T) :
    D a (fun w => f w - g w) z = D a f z - D a g z := by
  unfold D
  rw [fderiv_fun_sub (h.df hz) (k.df hz)]
  rfl

lemma Dcongr (h : EqOn f g (W T)) (a : P) (hz : z ∈ W T) : D a f z = D a g z := by
  have he : f =ᶠ[𝓝 z] g := eventually_of_mem ((wo T).mem_nhds hz) fun _ hx => h hx
  unfold D
  rw [he.fderiv_eq]

lemma DD {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : P → F}
    (h : ContDiffAt ℝ ∞ u z) (a b : P) :
    D a (D b u) z = fderiv ℝ (fderiv ℝ u) z a b := by
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold D
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

lemma swap (h : Sm T f) (a b : P) (hz : z ∈ W T) :
    D a (D b f) z = D b (D a f) z := by
  rw [DD (h z hz), DD (h z hz)]
  exact (h z hz).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top) a b

lemma along (h : Sm T f) (z a : P) (s : ℝ) (hz : z + s • a ∈ W T) :
    HasDerivAt (fun r : ℝ => f (z + r • a)) (D a f (z + s • a)) s := by
  have hd : HasDerivAt (fun r : ℝ => z + r • a) a s := by
    simpa using ((hasDerivAt_id' s).smul_const a).const_add z
  exact (h.df hz).hasFDerivAt.comp_hasDerivAt s hd

lemma wx (hz : z ∈ W T) (i : I) (r : ℝ) : z + r • X i ∈ W T := by
  exact ⟨trivial, by simpa [X] using (show z.2 ∈ Ioo 0 T from hz.2)⟩

lemma shiftD (h : Sm T f) (a b : P) (hb : b.2 = 0)
    (hp : ∀ w ∈ W T, f (w + b) = f w) (hz : z ∈ W T) :
    D a f (z + b) = D a f z := by
  have hz' : z + b ∈ W T := ⟨trivial, by simpa [hb] using hz.2⟩
  have hd := (h.df hz').hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).add_const b)
  have he : (fun w => f (w+b)) =ᶠ[𝓝 z] f :=
    eventually_of_mem ((wo T).mem_nhds hz) hp
  have hh := hd.congr_of_eventuallyEq he.symm
  unfold D
  rw [hh.fderiv]
  rfl

lemma Per.d (p : Per T f) (h : Sm T f) (a : P) : Per T (D a f) := by
  intro t ht x i
  have hs : ∀ w ∈ W T, f (w + X i) = f w := by
    rintro ⟨y,s⟩ hw
    change f (y + e i, s + 0) = _
    rw [add_zero]
    exact p s hw.2 y i
  simpa [X, e, Prod.mk_add_mk] using shiftD h a (X i) rfl hs (z := (x,t)) ⟨trivial,ht⟩

lemma right_sign {u : ℝ → ℝ} {x c : ℝ} (h : HasDerivAt u c x)
    (hm : ∀ᶠ r in 𝓝[>] (0 : ℝ), u (x+r) ≤ u x) : c ≤ 0 := by
  apply le_of_tendsto h.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, hm] with r hr hr'
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hr)) (sub_nonpos.mpr hr')

lemma second {u v : ℝ → ℝ} {x c : ℝ} (hm : IsLocalMax u x)
    (h : ∀ r, HasDerivAt u (v r) r) (k : HasDerivAt v c x) : c ≤ 0 := by
  by_contra! hc
  have hv := hm.hasDerivAt_eq_zero (h x)
  have hp : ∀ᶠ r in 𝓝[>] x, 0 < v r := by
    have ht := k.tendsto_slope_zero_right.eventually (lt_mem_nhds hc)
    have hs : Tendsto (fun y : ℝ => y-x) (𝓝[>] x) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have ht' : Tendsto (fun y : ℝ => y - x) (𝓝[>] x) (𝓝 (x-x)) :=
          ((continuous_id.sub continuous_const).tendsto x).mono_left nhdsWithin_le_nhds
        rwa [sub_self] at ht'
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact (show 0 < y-x from sub_pos.mpr hy)
    filter_upwards [hs.eventually ht, self_mem_nhdsWithin] with y hy hy'
    rw [show x + (y-x) = y by ring, hv, sub_zero, smul_eq_mul] at hy
    exact pos_of_mul_pos_right hy (inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt hy')))
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  obtain ⟨y, ⟨hy, hxy⟩, hmax⟩ := (Eventually.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hb))
    (show ∀ᶠ y in 𝓝[>] x, u y ≤ u x from mem_nhdsWithin_of_mem_nhds hm)).exists
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope u v hy
    (fun a _ => (h a).continuousAt.continuousWithinAt) (fun a _ => h a)
  exact (hb' ⟨hr.1, hr.2.trans hxy⟩).not_ge
    (he.trans_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmax) (sub_nonneg.mpr hy.le)))

def box : Set E := (fun y : I → ℝ => WithLp.toLp 2 y) ''
  Set.pi univ (fun _ => Icc (0 : ℝ) 1)

lemma box_comp : IsCompact box :=
  (isCompact_univ_pi (fun _ : I => isCompact_Icc)).image (by fun_prop)

lemma reduce_box {α : Type} {u : E → α} (h : IsOnePeriodic u) (x : E) :
    ∃ y ∈ box, u y = u x := by
  let y := x - ⌊x 0⌋ • e 0 - ⌊x 1⌋ • e 1 - ⌊x 2⌋ • e 2
  have hp (i : I) : Function.Periodic u (e i) := fun w => h w i
  refine ⟨y, ⟨fun i => Int.fract (x i),
    fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩, ?_⟩
  · ext i
    fin_cases i <;> simp [y, e, ← Int.cast_smul_eq_zsmul ℝ]
  · unfold y
    rw [(hp 2).sub_zsmul_eq, (hp 1).sub_zsmul_eq, (hp 0).sub_zsmul_eq]

lemma max_box {a b : ℝ} (hab : a ≤ b) {u : P → ℝ}
    (hc : ContinuousOn u (univ ×ˢ Icc a b))
    (hp : ∀ t ∈ Icc a b, IsOnePeriodic fun x => u (x,t)) :
    ∃ x t, t ∈ Icc a b ∧ ∀ y s, s ∈ Icc a b → u (y,s) ≤ u (x,t) := by
  obtain ⟨q,hq,_⟩ := reduce_box (hp a (left_mem_Icc.mpr hab)) 0
  obtain ⟨⟨x,t⟩,hx,hm⟩ := (box_comp.prod isCompact_Icc).exists_isMaxOn
    ⟨(q,a), hq, left_mem_Icc.mpr hab⟩ (hc.mono (prod_mono (subset_univ _) Subset.rfl))
  refine ⟨x,t,hx.2,fun y s hs => ?_⟩
  obtain ⟨w,hw,he⟩ := reduce_box (hp s hs) y
  exact he.symm.trans_le (hm (show (w,s) ∈ box ×ˢ Icc a b from ⟨hw,hs⟩))

lemma bound_box {a b : ℝ} (hab : a ≤ b) {u : P → ℝ}
    (hc : ContinuousOn u (univ ×ˢ Icc a b))
    (hp : ∀ t ∈ Icc a b, IsOnePeriodic fun x => u (x,t)) :
    ∃ M, ∀ x t, t ∈ Icc a b → u (x,t) ≤ M := by
  obtain ⟨x,t,_,h⟩ := max_box hab hc hp
  exact ⟨_,h⟩

def Adv (u v f : S) (z : P) : Prop :=
  D Y f z + u z * D (X 0) f z + v z * D (X 1) f z =
    D (X 0) (D (X 0) f) z + D (X 1) (D (X 1) f) z

lemma extreme (h : Sm T f) (hz : z ∈ W T) (i : I) (c : ℝ)
    (hm : ∀ r : ℝ, c * f (z + r • X i) ≤ c * f z) :
    c * D (X i) f z = 0 ∧ c * D (X i) (D (X i) f) z ≤ 0 := by
  have hmax : IsLocalMax (fun r : ℝ => c * f (z + r • X i)) 0 :=
    Eventually.of_forall fun r => by simpa using hm r
  have hd (s : ℝ) := (along h z _ s (wx hz i s)).const_mul c
  have hdd := (along (h.d (X i)) z _ 0 (wx hz i 0)).const_mul c
  simpa using And.intro (hmax.hasDerivAt_eq_zero (hd 0)) (second hmax hd hdd)

/-- The maximum of either sign of the scalar minus time occurs on the initial slice.
The fixed time penalty suffices because the time interval has finite length. -/
lemma scalar {u v : S} (h : Sm T f) (p : Per T f)
    (he : ∀ z ∈ W T, Adv u v f z) {a : ℝ} (ha : a ∈ Ioo 0 T) :
    ∃ M, ∀ x t, t ∈ Ico a T → |f (x,t)| ≤ M := by
  obtain ⟨B,hB⟩ := bound_box (le_refl a) (u := fun w => |f w|)
    (fun w hw => ((h w ⟨trivial, by rwa [show w.2 = a from
      le_antisymm hw.2.2 hw.2.1]⟩).continuousAt.abs.continuousWithinAt))
    (fun t ht x i => congrArg _root_.abs (p t (by rwa [le_antisymm ht.2 ht.1]) x i))
  have upper (c : ℝ) (hc : c = 1 ∨ c = -1) (x : E) (t : ℝ) (ht : t ∈ Ico a T) :
      c * f (x,t) ≤ B + T := by
    have sub (s : ℝ) (hs : s ∈ Icc a t) : s ∈ Ioo 0 T :=
      ⟨ha.1.trans_le hs.1,hs.2.trans_lt ht.2⟩
    let F (w : P) := c * f w - w.2
    obtain ⟨y,s,hs,hm⟩ := max_box ht.1 (u := F)
      (fun w hw => ((continuousAt_const.mul (h w ⟨trivial,sub _ hw.2⟩).continuousAt).sub
        continuousAt_snd).continuousWithinAt)
      (fun r hr q i => by simp only [F,p r (sub _ hr) q i])
    have hs0 : s = a := by
      by_contra hne
      have hs' : a < s := lt_of_le_of_ne hs.1 (Ne.symm hne)
      have hz : (y,s) ∈ W T := ⟨trivial,sub _ hs⟩
      have hj (i : I) := extreme h hz i c (fun r => by
        have hh := hm (y + r • e i) s hs
        simpa [F,X,Prod.mk_add_mk,Prod.smul_mk] using hh)
      have hd := along h (y,s) (-Y) 0 (by simpa using hz)
      have hh := right_sign ((hd.const_mul c).add (hasDerivAt_id' (0:ℝ))) (by
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs')] with r hr
        have hl := hm y (s-r) ⟨by linarith [hr.2], by linarith [hr.1,hs.2]⟩
        simp [F, Y, Prod.mk_add_mk, Prod.smul_mk, sub_eq_add_neg] at hl ⊢
        linarith)
      have eq := he _ hz
      unfold Adv at eq
      simp [D] at hh
      change 1 ≤ c * D Y f (y,s) at hh
      linarith only [hh, (hj 0).2, (hj 1).2, congrArg (c * ·) eq,
        congrArg (u (y,s) * ·) (hj 0).1, congrArg (v (y,s) * ·) (hj 1).1]
    subst s
    have hh := hm x t (right_mem_Icc.mpr ht.1)
    simp only [F] at hh
    have hb := abs_le.mp (hB y a ⟨le_rfl,le_rfl⟩)
    rcases hc with rfl | rfl <;> linarith [ht.2,ha.1]
  refine ⟨B+T, fun x t ht => abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [upper (-1) (Or.inr rfl) x t ht]
  · simpa using upper 1 (Or.inl rfl) x t ht

def flux (f : S) (j : I) (z : P) (a b : ℝ) := ∫ r in a..b, f (z + r • X j)

lemma Sm.line (h : Sm T f) (hz : z ∈ W T) (j : I) :
    Continuous fun r : ℝ => f (z + r • X j) :=
  continuous_iff_continuousAt.mpr fun s => (along h z _ s (wx hz j s)).continuousAt

lemma fluxD (h : Sm T f) (hz : z ∈ W T) (j : I) (a b : ℝ) :
    flux (D (X j) f) j z a b = f (z + b • X j) - f (z + a • X j) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => f (z + s • X j))
    (fun s _ => along h z _ s (wx hz j s)) (((h.d _).line hz j).intervalIntegrable _ _)

lemma flux_diff (h : Sm T f) (z u : P) (j : I) (a b s : ℝ) (hz : z + s • u ∈ W T) :
    HasDerivAt (fun y : ℝ => flux f j (z + y • u) a b)
      (flux (D u f) j (z + s • u) a b) s := by
  let G (y r : ℝ) := z + y • u + r • X j
  have hs : ∀ᶠ y : ℝ in 𝓝 s, z + y • u ∈ W T :=
    (show Continuous (fun y : ℝ => z + y • u) by fun_prop).continuousAt
      ((wo T).mem_nhds hz)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hs
  let K := Metric.closedBall s (δ/2)
  have hK : K ∈ 𝓝 s := Metric.closedBall_mem_nhds s (by positivity)
  have hc : IsCompact K := isCompact_closedBall _ _
  have hk : ∀ {y}, y ∈ K → z + y • u ∈ W T :=
    fun {_} hy => hsub (Metric.closedBall_subset_ball (by linarith : δ/2 < δ) hy)
  have hg : ContinuousOn (fun p : ℝ × ℝ => D u f (G p.1 p.2)) (K ×ˢ uIcc a b) :=
    fun p hp => ((h.d u _ (wx (hk hp.1) j p.2)).continuousAt.comp (f := fun p : ℝ × ℝ => G p.1 p.2)
      (show ContinuousAt (fun p : ℝ × ℝ => G p.1 p.2) p by unfold G; fun_prop)).continuousWithinAt
  obtain ⟨M,hM⟩ := (hc.prod isCompact_uIcc).exists_bound_of_continuousOn hg
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y r => f (G y r)) (F' := fun y r => D u f (G y r))
    (bound := fun _ => M) hK ?_ ((h.line hz j).intervalIntegrable a b)
    ((h.d u).line hz j).aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hs] with y hy
    exact (h.line hy j).aestronglyMeasurable
  · exact Eventually.of_forall fun r hr y hy => hM (y,r) ⟨hy,uIoc_subset_uIcc hr⟩
  · refine Eventually.of_forall fun r _ y hy => ?_
    have he (q : ℝ) : G q r = z + r • X j + q • u := add_right_comm _ _ _
    simp only [he]
    exact along h _ _ _ (by rw [← he]; exact wx (hk hy) _ _)

lemma Per.shift (p : Per T f) (hz : z ∈ W T) (i : I) : f (z + X i) = f z := by
  rcases z with ⟨x,t⟩
  change f (x + e i, t + 0) = _
  rw [add_zero]
  exact p t hz.2 x i

lemma flux_per (p : Per T f) (hz : z ∈ W T) (i j : I) (a b : ℝ) :
    flux f j (z + X i) a b = flux f j z a b := by
  unfold flux
  congr 1
  funext r
  rw [add_right_comm, p.shift (wx hz j r)]

lemma flux_zero (h : Sm T f) (p : Per T f) (hz : z ∈ W T) (j : I) :
    flux (D (X j) f) j z 0 1 = 0 := by
  rw [fluxD h hz, one_smul, zero_smul, add_zero, p.shift hz, sub_self]

lemma flux_sub (h : Sm T f) (k : Sm T g) (hz : z ∈ W T) (j : I) (a b : ℝ) :
    flux (fun y => f y - g y) j z a b = flux f j z a b - flux g j z a b :=
  intervalIntegral.integral_sub ((h.line hz j).intervalIntegrable a b)
    ((k.line hz j).intervalIntegrable a b)

lemma flux_congr (he : EqOn f g (W T)) (hz : z ∈ W T) (j : I) (a b : ℝ) :
    flux f j z a b = flux g j z a b := by
  unfold flux
  congr 1
  exact funext fun r => he (wx hz j r)

variable {i j : I}

def Inc (T : ℝ) (i j : I) (f g : S) :=
  ∀ z ∈ W T, D (X i) f z + D (X j) g z = 0

/-- By incompressibility, the derivative of a moving segment's flux is the
difference of the other component at the two endpoints. -/
lemma flux_horizontal (h : Sm T f) (k : Sm T g) (d : Inc T i j f g)
    (hz : z ∈ W T) (a b s : ℝ) :
    HasDerivAt (fun r : ℝ => flux f j (z + r • X i) a b)
      (g (z + s • X i + a • X j) - g (z + s • X i + b • X j)) s := by
  have he : EqOn (D (X i) f) (fun w => -D (X j) g w) (W T) :=
    fun w hw => eq_neg_of_add_eq_zero_left (d w hw)
  have hh := flux_diff h z (X i) j a b s (wx hz i s)
  rw [flux_congr he (wx hz i s)] at hh
  have hn : flux (fun w => -D (X j) g w) j (z + s • X i) a b =
      -flux (D (X j) g) j (z + s • X i) a b := intervalIntegral.integral_neg
  rwa [hn, fluxD k (wx hz i s), neg_sub] at hh

lemma flux_indep (h : Sm T f) (k : Sm T g) (pg : Per T g) (d : Inc T i j f g)
    (hz : z ∈ W T) (s : ℝ) :
    flux f j (z + s • X i) 0 1 = flux f j z 0 1 := by
  have hd (r : ℝ) : HasDerivAt (fun q : ℝ => flux f j (z + q • X i) 0 1) 0 r := by
    simpa [pg.shift (wx hz i r)] using flux_horizontal h k d hz 0 1 r
  simpa using is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) s 0

/-- The flux across a full period is independent of the longitudinal coordinate.
Its time derivative is therefore the same on all parallel lines. In conservation
form this derivative vanishes on one such line by Rolle's theorem. -/
lemma mean_deriv {A B : S} (h : Sm T f) (k : Sm T g) (pg : Per T g)
    (d : Inc T i j f g) (ha : Sm T A) (hb : Sm T B) (pa : Per T A) (pb : Per T B)
    (he : EqOn (D Y f) (fun w => D (X i) A w - D (X j) B w) (W T))
    (x : E) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r : ℝ => flux f j (x,r) 0 1) 0 t := by
  let z : P := (x,t)
  have hz : z ∈ W T := ⟨trivial,ht⟩
  have hd (s : ℝ) := flux_diff ha z (X i) j 0 1 s (wx hz i s)
  obtain ⟨s,_,hs⟩ := exists_hasDerivAt_eq_zero (f' := fun s => flux (D (X i) A) j
      (z + s • X i) 0 1) zero_lt_one
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (by simp [flux_per pa hz]) (fun s _ => hd s)
  have hw := wx hz i s
  have hd' := flux_diff h ((x,0) + s • X i) Y j 0 1 t
    (by rw [add_right_comm, show ((x,(0:ℝ)) : P) + t • Y = z by
          simp [Y,z,Prod.mk_add_mk,Prod.smul_mk]]; exact hw)
  have eq (r : ℝ) : ((x,0) : P) + s • X i + r • Y = (x,r) + s • X i := by
    rw [add_right_comm]
    simp [Y,Prod.mk_add_mk,Prod.smul_mk]
  simp only [eq] at hd'
  rw [flux_congr he hw,flux_sub (ha.d _) (hb.d _) hw,hs,flux_zero hb pb hw,sub_zero] at hd'
  apply hd'.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact (flux_indep h k pg d (z := (x,r)) ⟨trivial,hr⟩ s).symm

def barrier (B C r : ℝ) := B*r + C*r*(1-r)

lemma barrier_d (B C r : ℝ) :
    HasDerivAt (barrier B C) (B + C - 2*C*r) r := by
  rw [show B + C - 2*C*r = B * 1 + (C * 1 * (1-r) + C*r * (-1)) by ring]
  exact ((hasDerivAt_id' r).const_mul B).add (((hasDerivAt_id' r).const_mul C).mul
    ((hasDerivAt_id' r).const_sub 1))

lemma slide (f : S) (j : I) (z : P) (a b : ℝ) :
    flux f j (z + a • X j) 0 (b-a) = flux f j z a b := by
  have he (r : ℝ) : z + a • X j + r • X j = z + (a+r) • X j := by
    rw [add_smul,add_assoc]
  simp only [flux,he]
  simpa only [add_zero,add_sub_cancel] using
    (intervalIntegral.integral_comp_add_left (a := 0) (b := b-a)
      (fun r => f (z + r • X j)) a)

lemma end_right (h : Sm T f) (hz : z ∈ W T) (j : I) (c B C r : ℝ)
    (hm : IsLocalMax (fun b => c * flux f j z 0 b - barrier B C b) r) :
    c * D (X j) f (z + r • X j) + 2*C ≤ 0 := by
  have hc := h.line hz j
  have hd (s : ℝ) : HasDerivAt (fun b => c * flux f j z 0 b - barrier B C b)
      (c * f (z + s • X j) - (B+C-2*C*s)) s :=
    ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul c).sub
        (barrier_d B C s)
  have hdd := ((along h z _ r (wx hz j r)).const_mul c).sub
    (((hasDerivAt_id' r).const_mul (2*C)).const_sub (B+C))
  simpa using second hm hd hdd

lemma end_left (h : Sm T f) (hz : z ∈ W T) (j : I) (c B C r : ℝ)
    (hm : IsLocalMax (fun a => c * flux f j z a r - barrier B C (r-a)) 0) :
    c * -D (X j) f z + 2*C ≤ 0 := by
  have hc := h.line hz j
  have hd (s : ℝ) : HasDerivAt (fun a => c * flux f j z a r - barrier B C (r-a))
      (c * -f (z + s • X j) - (B+C-2*C*(r-s)) * -1) s :=
    ((intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable s r)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul c).sub
        ((barrier_d B C (r-s)).comp s ((hasDerivAt_id' s).const_sub r))
  have hdd := ((along h z _ 0 (wx hz j 0)).neg.const_mul c).sub
    (((((hasDerivAt_id' (0:ℝ)).const_sub r).const_mul (2*C)).const_sub (B+C)).mul_const (-1))
  simpa using second hm hd hdd

/-- Bound a signed component by its full-period flux bound plus a curl bound.
Subtract `B*r + C*r*(1-r)` from its flux across a segment of length `r`. At an
interior maximum, vary the right endpoint, then the left endpoint, then shift
the segment longitudinally. Adding the three second derivative inequalities
leaves the difference of two signed curls plus `4*C`, which is strictly positive.
The boundary values thus control every segment. Differentiate at length zero. -/
lemma transverse (h : Sm T f) (k : Sm T g) (p : Per T f) (d : Inc T i j f g)
    {t : ℝ} (ht : t ∈ Ioo 0 T) {B C c : ℝ} (hC : 0 < C)
    (hb : ∀ x, c * flux f j (x,t) 0 1 ≤ B)
    (hc : ∀ x, |c * (D (X i) g (x,t) - D (X j) f (x,t))| ≤ C)
    (x : E) : c * f (x,t) ≤ B + C := by
  let U (w : P) := c * flux f j (w.1,t) 0 w.2 - barrier B C w.2
  have hcont : Continuous (fun w : P => flux f j (w.1,t) 0 w.2) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (w : P) (r : ℝ) => f ((w.1,t) + r • X j)) ?_ continuous_snd
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (h _ (wx (z := (y.1.1,t)) ⟨trivial,ht⟩ j y.2)).continuousAt.comp
      (f := fun y : P × ℝ => (y.1.1,t) + y.2 • X j) (by fun_prop)
  have hu : Continuous U := by unfold U barrier; fun_prop
  have hper (r : ℝ) (_ : r ∈ Icc (0:ℝ) 1) : IsOnePeriodic fun y => U (y,r) := by
    intro y l
    have hh := flux_per p (z := (y,t)) ⟨trivial,ht⟩ l j 0 r
    simp only [X, Prod.mk_add_mk,add_zero] at hh
    simp only [U, show EuclideanSpace.single l (1:ℝ) = e l from rfl, hh]
  obtain ⟨y,r,hr,hm⟩ := max_box zero_le_one hu.continuousOn hper
  let w : P := (y,t)
  have hw : w ∈ W T := ⟨trivial,ht⟩
  have hn : U (y,r) ≤ 0 := by
    rcases hr.1.eq_or_lt with hr0|hr0
    · subst r
      simp [U,flux,barrier]
    rcases hr.2.eq_or_lt with hr1|hr1
    · subst r
      simpa [U,barrier] using sub_nonpos.mpr (hb y)
    have hright := end_right h hw j c B C r (by
      filter_upwards [Icc_mem_nhds hr0 hr1] with b hb'
      exact hm y b hb')
    have hleft := end_left h hw j c B C r (by
      have htend : Tendsto (fun a : ℝ => r-a) (𝓝 0) (𝓝 r) := by
        have hlim : Tendsto (fun a : ℝ => r-a) (𝓝 0) (𝓝 (r-0)) :=
          (continuous_const.sub continuous_id).tendsto 0
        rwa [sub_zero] at hlim
      filter_upwards [htend (Icc_mem_nhds hr0 hr1)] with a ha
      have he := hm (y + a • e j) (r-a) ha
      have heq : (y + a • e j,t) = w + a • X j := by
        simp [w,X,Prod.mk_add_mk,Prod.smul_mk]
      change c * flux f j w a r - barrier B C (r-a) ≤
        c * flux f j w 0 r - barrier B C (r-0)
      simp only [U,heq,slide] at he
      simpa only [sub_zero] using he)
    have hmax : IsLocalMax (fun s : ℝ => c * flux f j (w + s • X i) 0 r) 0 :=
      Eventually.of_forall fun s => by
        simpa [U,w,X,Prod.mk_add_mk,Prod.smul_mk] using hm (y + s • e i) r hr
    have hd (s : ℝ) := (flux_horizontal h k d hw 0 r s).const_mul c
    have hdd := ((along k (w + (0 : ℝ) • X j) (X i) 0
      (wx (wx hw j 0) i 0)).sub (along k (w + r • X j) (X i) 0
      (wx (wx hw j r) i 0))).const_mul c
    have hx : c * (D (X i) g w - D (X i) g (w + r • X j)) ≤ 0 := by
      have hd' (s : ℝ) : HasDerivAt (fun s : ℝ => c * flux f j (w + s • X i) 0 r)
          (c * (g (w + (0:ℝ) • X j + s • X i) - g (w + r • X j + s • X i))) s := by
        rw [add_right_comm w _ (s • X i), add_right_comm w (r • X j)]
        exact hd s
      simpa using second hmax hd' hdd
    have heq : (y + r • e j,t) = w + r • X j := by
      simp [w,X,Prod.mk_add_mk,Prod.smul_mk]
    have hv := (abs_le.mp (hc (y + r • e j))).2
    rw [heq] at hv
    have hl : -C ≤ c * (D (X i) g w - D (X j) f w) := (abs_le.mp (hc y)).1
    linarith only [hv,hl,hx,hleft,hright,hC]
  have hz : (x,t) ∈ W T := ⟨trivial,ht⟩
  have hi := h.line hz j
  have hder := ((intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable 0 0)
    hi.stronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt).const_mul c).sub
      (barrier_d B C 0)
  have hh := right_sign hder (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    rw [zero_add]
    have hq := (hm x s ⟨hs.1.le,hs.2.le⟩).trans hn
    simpa [U,flux,barrier] using hq)
  simpa using hh

def compV (v : P → E) (i : I) (z : P) : ℝ := v z i

variable {V : P → E}

lemma component (h : ∀ w ∈ W T, ContDiffAt ℝ ∞ V w) (i : I) :
    Sm T (compV V i) :=
  fun w hw => (EuclideanSpace.proj i (𝕜 := ℝ)).contDiff.contDiffAt.comp w (h w hw)

lemma project (h : ContDiffAt ℝ ∞ V z) (a : P) (i : I) :
    D a (compV V i) z = D a V z i := by
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
  change fderiv ℝ (L ∘ V) z a = _
  rw [fderiv_comp z L.differentiableAt (h.differentiableAt (by simp)), L.fderiv]
  rfl

lemma project2 (h : ∀ w ∈ W T, ContDiffAt ℝ ∞ V w) (hz : z ∈ W T) (a : P) (i : I) :
    D a (D a (compV V i)) z = D a (D a V) z i := by
  rw [Dcongr (g := compV (D a V) i) (fun _ hw => project (h _ hw) a i) a hz]
  exact project (((h z hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const) a i

lemma space {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : P → F}
    (x : E) (t : ℝ) (h : ContDiffAt ℝ ∞ U (x,t)) (b : E) :
    fderiv ℝ (fun y => U (y,t)) x b = D (b,0) U (x,t) := by
  have hl := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x)
  have hh := (h.differentiableAt (by simp)).hasFDerivAt.comp x hl
  rw [show fderiv ℝ (fun y => U (y,t)) x = _ from hh.fderiv]
  rfl

lemma lap (h : ∀ w ∈ W T, ContDiffAt ℝ ∞ V w) (x : E) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    Δ (fun y => V (y,t)) x =
      D (X 0) (D (X 0) V) (x,t) + D (X 1) (D (X 1) V) (x,t) +
        D (X 2) (D (X 2) V) (x,t) := by
  let U := fun y => V (y,t)
  have hu : ContDiffAt ℝ ∞ U x := (h (x,t) ⟨trivial,ht⟩).comp
    (f := fun y => (y,t)) x (contDiffAt_id.prodMk contDiffAt_const)
  have hd := (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hh (i : I) : fderiv ℝ (fderiv ℝ U) x (e i) (e i) =
      D (X i) (D (X i) V) (x,t) := by
    have he : (fun y => fderiv ℝ U y (e i)) = fun y => D (X i) V (y,t) :=
      funext fun y => space y t (h (y,t) ⟨trivial,ht⟩) _
    have h2 : ContDiffAt ℝ ∞ (D (X i) V) (x,t) :=
      ((h _ ⟨trivial,ht⟩).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have h3 : fderiv ℝ (fun y => D (X i) V (y,t)) x (e i) =
        D (X i) (D (X i) V) (x,t) := space x t h2 (e i)
    rw [← h3, ← he,
      fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  change Δ U x = _
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis U (EuclideanSpace.basisFun I ℝ)]
  simp only [Fin.sum_univ_three, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, EuclideanSpace.basisFun_apply]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (hh 0) (hh 1)) (hh 2)

lemma divergence2 (h : ContDiffAt ℝ ∞ V z)
    (he : ∇⬝ (fun y => V (y,z.2)) z.1 = 0) :
    D (X 0) (compV V 0) z + D (X 1) (compV V 1) z + D (X 2) (compV V 2) z = 0 := by
  rw [divergence, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun I ℝ)] at he
  simp only [Fin.sum_univ_three, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left, ContinuousLinearMap.coe_coe, map_one, one_mul] at he
  rw [project h, project h, project h]
  simp only [space z.1 z.2 h] at he
  exact he

def RHS (u v p f : S) (i : I) (z : P) :=
  D (X 0) (D (X 0) f) z + D (X 1) (D (X 1) f) z -
    D (X i) p z - u z * D (X 0) f z - v z * D (X 1) f z

lemma to_rhs {p : S} (h : ∀ w ∈ W T, ContDiffAt ℝ ∞ V w) (hp : Sm T p)
    (hv : ∀ i, EqOn (D (X 2) (compV V i)) (fun _ => 0) (W T))
    (x : E) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (he : derivWithin (fun r => V (x,r)) (Ici 0) t +
      fderiv ℝ (fun y => V (y,t)) x (V (x,t)) =
        Δ (fun y => V (y,t)) x - gradient (fun y => p (y,t)) x) (i : I) :
    D Y (compV V i) (x,t) =
      RHS (compV V 0) (compV V 1) p (compV V i) i (x,t) := by
  have hz : (x,t) ∈ W T := ⟨trivial,ht⟩
  have dt : HasDerivAt (fun r => V (x,r)) (D Y V (x,t)) t :=
    (h _ hz).differentiableAt (by simp) |>.hasFDerivAt.comp_hasDerivAt
      (f := fun r => (x,r)) t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
  have gp : gradient (fun y => p (y,t)) x i = D (X i) p (x,t) := by
    have hh := inner_gradient_left (f := fun y => p (y,t)) (x := x) (y := e i)
    rw [space x t (hp _ hz)] at hh
    unfold e at hh
    rw [EuclideanSpace.inner_single_right] at hh
    simpa [X,e] using hh
  have split (w : E) : w = w 0 • e 0 + w 1 • e 1 + w 2 • e 2 := by
    ext k
    fin_cases k <;> simp [e]
  have adv : fderiv ℝ (fun y => V (y,t)) x (V (x,t)) =
      V (x,t) 0 • D (X 0) V (x,t) + V (x,t) 1 • D (X 1) V (x,t) +
        V (x,t) 2 • D (X 2) V (x,t) := by
    let L := fderiv ℝ (fun y => V (y,t)) x
    have lin (w : E) : L w = w 0 • L (e 0) + w 1 • L (e 1) + w 2 • L (e 2) := by
      exact (congrArg L (split w)).trans (by
        rw [_root_.map_add,_root_.map_add,_root_.map_smul,_root_.map_smul,_root_.map_smul])
    have hl (k : I) : L (e k) = D (X k) V (x,t) := space x t (h _ hz) _
    exact (lin (V (x,t))).trans (by rw [hl,hl,hl])
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht.1),dt.deriv,adv,lap h x ht] at he
  have hh := congrArg (fun w : E => w i) he
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,gp] at hh
  have hz2 := Dcongr (hv i) (X 2) hz
  have h0 : D (X 2) (fun _ => (0:ℝ)) (x,t) = 0 := by simp [D]
  rw [h0,project2 h hz] at hz2
  have hz1 := hv i hz
  rw [project (h _ hz)] at hz1
  unfold RHS
  rw [project2 h hz,project2 h hz,project (h _ hz),project (h _ hz),project (h _ hz)]
  unfold compV
  rw [hz2, hz1] at hh
  linarith

variable {u v p : S}

lemma Dmul (h : Sm T f) (k : Sm T g) (a : P) (hz : z ∈ W T) :
    D a (fun w => f w * g w) z = f z * D a g z + g z * D a f z := by
  unfold D
  rw [fderiv_fun_mul (h.df hz) (k.df hz)]
  rfl

lemma Sm.plus (h : Sm T f) (k : Sm T g) : Sm T (fun w => f w + g w) :=
  fun w hw => (h w hw).add (k w hw)

lemma Dplus (h : Sm T f) (k : Sm T g) (a : P) (hz : z ∈ W T) :
    D a (fun w => f w + g w) z = D a f z + D a g z := by
  unfold D
  rw [fderiv_fun_add (h.df hz) (k.df hz)]
  rfl

lemma commute (h : Sm T f) (a b : P) (hz : z ∈ W T) :
    D a (D b (D b f)) z = D b (D b (D a f)) z := by
  rw [swap (h.d b) a b hz]
  exact Dcongr (fun _ hw => swap h a b hw) b hz

lemma DR (hu : Sm T u) (hv : Sm T v) (hp : Sm T p) (h : Sm T f)
    (i : I) (he : EqOn (D Y f) (RHS u v p f i) (W T)) (a : P) (hz : z ∈ W T) :
    D Y (D a f) z =
      D (X 0) (D (X 0) (D a f)) z + D (X 1) (D (X 1) (D a f)) z -
      D a (D (X i) p) z -
      (u z * D (X 0) (D a f) z + D (X 0) f z * D a u z) -
      (v z * D (X 1) (D a f) z + D (X 1) f z * D a v z) := by
  rw [swap h Y a hz, Dcongr he a hz]
  unfold RHS
  have hl := ((h.d (X 0)).d (X 0)).plus ((h.d (X 1)).d (X 1))
  have ht := hl.sub (hp.d (X i))
  have hm := hu.mul (h.d (X 0))
  rw [Dsub (ht.sub hm) (hv.mul (h.d (X 1))) a hz, Dsub ht hm a hz,
    Dsub hl (hp.d _) a hz, Dplus ((h.d _).d _) ((h.d _).d _) a hz,
    Dmul hu (h.d _) a hz, Dmul hv (h.d _) a hz, commute h a _ hz,
    commute h a _ hz, swap h a (X 0) hz, swap h a (X 1) hz]

lemma Dsub2 (h : Sm T f) (k : Sm T g) (a : P) (hz : z ∈ W T) :
    D a (D a (fun w => f w - g w)) z = D a (D a f) z - D a (D a g) z := by
  rw [Dcongr (g := fun w => D a f w - D a g w)
    (fun _ hw => Dsub h k a hw) a hz, Dsub (h.d _) (k.d _) a hz]

def rot (u v : S) (w : P) := D (X 0) v w - D (X 1) u w

lemma curl_adv (hu : Sm T u) (hv : Sm T v) (hp : Sm T p)
    (equ : EqOn (D Y u) (RHS u v p u 0) (W T))
    (eqv : EqOn (D Y v) (RHS u v p v 1) (W T))
    (hd : D (X 0) u z + D (X 1) v z = 0) (hz : z ∈ W T) :
    Adv u v (rot u v) z := by
  unfold Adv rot
  have h := hv.d (X 0)
  have k := hu.d (X 1)
  rw [Dsub h k Y hz,Dsub h k (X 0) hz,Dsub h k (X 1) hz,
      Dsub2 h k (X 0) hz,Dsub2 h k (X 1) hz,
      DR hu hv hp hv 1 eqv _ hz, DR hu hv hp hu 0 equ _ hz,swap hp (X 0) (X 1) hz]
  linear_combination (D (X 1) u z - D (X 0) v z) * hd

lemma Dzero (h : EqOn f (fun _ => 0) (W T)) (a : P) :
    EqOn (D a f) (fun _ => 0) (W T) := by
  intro z hz
  rw [Dcongr h a hz]
  simp [D]

lemma vert_zero (h : Sm T f)
    (hi : ∀ w ∈ W T, ∀ s : ℝ, f (w + s • X 2) = f w) :
    EqOn (D (X 2) f) (fun _ => 0) (W T) := by
  intro w hw
  have hd := along h w _ 0 (wx hw 2 0)
  rw [show (fun s : ℝ => f (w + s • X 2)) = fun _ => f w from funext (hi w hw),
    zero_smul,add_zero] at hd
  exact hd.unique (hasDerivAt_const _ _)

/-- Differentiating the vertical equation in the invariant direction gives
zero second vertical derivative of pressure. Periodicity kills the first. -/
lemma vertical (hu : Sm T u) (hv : Sm T v) (hp : Sm T p) (pp : Per T p)
    (h : Sm T f) (he : EqOn (D Y f) (RHS u v p f 2) (W T))
    (du : EqOn (D (X 2) u) (fun _ => 0) (W T))
    (dv : EqOn (D (X 2) v) (fun _ => 0) (W T))
    (df : EqOn (D (X 2) f) (fun _ => 0) (W T))
    (z : P) (hz : z ∈ W T) : Adv u v f z := by
  have hpp : EqOn (D (X 2) (D (X 2) p)) (fun _ => 0) (W T) := by
    intro w hw
    have hh := DR hu hv hp h 2 he (X 2) hw
    rw [Dzero df Y hw,Dzero (Dzero df (X 0)) (X 0) hw,
      Dzero (Dzero df (X 1)) (X 1) hw,Dzero df (X 0) hw,Dzero df (X 1) hw,
      du hw,dv hw] at hh
    simpa using hh
  have hc (s : ℝ) : HasDerivAt (fun r : ℝ => D (X 2) p (z + r • X 2)) 0 s := by
    have hd := along (hp.d (X 2)) z _ s (wx hz 2 s)
    rwa [hpp (wx hz 2 s)] at hd
  have hs (r : ℝ) := along hp z _ r (wx hz 2 r)
  obtain ⟨s,_,hs'⟩ := exists_hasDerivAt_eq_zero (f' := fun r => D (X 2) p (z + r • X 2))
    zero_lt_one (fun r _ => (hs r).continuousAt.continuousWithinAt)
    (by simp [pp.shift hz]) (fun r _ => hs r)
  have h0 := is_const_of_deriv_eq_zero (fun r => (hc r).differentiableAt)
    (fun r => (hc r).deriv) (0:ℝ) s
  rw [zero_smul,add_zero,hs'] at h0
  unfold Adv
  rw [he hz]
  unfold RHS
  rw [h0]
  ring

lemma horizontal {i j : I} (h : Sm T f) (k : Sm T g) (hp : Sm T p)
    (pf : Per T f) (pg : Per T g) (pp : Per T p) (hd : Inc T i j f g)
    (he : ∀ w ∈ W T, D Y f w =
      D (X i) (D (X i) f) w + D (X j) (D (X j) f) w -
        D (X i) p w - f w * D (X i) f w - g w * D (X j) f w)
    {a : ℝ} (ha : a ∈ Ioo 0 T) {C : ℝ}
    (hc : ∀ x t, t ∈ Ico a T → |D (X i) g (x,t) - D (X j) f (x,t)| ≤ C) :
    ∃ M, ∀ x t, t ∈ Ico a T → |f (x,t)| ≤ M := by
  let A (w : P) := D (X i) f w - f w * f w - p w
  let B (w : P) := g w * f w - D (X j) f w
  have ha' : Sm T A := ((h.d _).sub (h.mul h)).sub hp
  have hb' : Sm T B := (k.mul h).sub (h.d _)
  have pa : Per T A := by
    intro t ht x l
    simp only [A,(pf.d h (X i)) t ht x l,pf t ht x l,pp t ht x l]
  have pb : Per T B := by
    intro t ht x l
    simp only [B,(pf.d h (X j)) t ht x l,pf t ht x l,pg t ht x l]
  have eq : EqOn (D Y f) (fun w => D (X i) A w - D (X j) B w) (W T) := by
    intro w hw
    dsimp only [A,B]
    rw [he w hw,Dsub ((h.d _).sub (h.mul h)) hp _ hw,Dsub (h.d _) (h.mul h) _ hw,
      Dsub (k.mul h) (h.d _) _ hw,Dmul h h _ hw,Dmul k h _ hw]
    linear_combination f w * hd w hw
  have same (x : E) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      flux f j (x,t) 0 1 = flux f j (x,a) 0 1 := by
    have h0 {r : ℝ} (hr : r ∈ Ioo 0 T) := mean_deriv h k pg hd ha' hb' pa pb eq x hr
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr => (h0 hr).differentiableAt.differentiableWithinAt)
      (fun _ hr => (h0 hr).deriv) ht ha
  have hc0 : Continuous (fun x : E => flux f j (x,a) 0 1) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : E) (s : ℝ) => f ((x,a) + s • X j)) ?_ _ _
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (h _ (wx (z := (y.1,a)) ⟨trivial,ha⟩ j y.2)).continuousAt.comp
      (f := fun y : E × ℝ => (y.1,a) + y.2 • X j) (by fun_prop)
  obtain ⟨L,hL⟩ := box_comp.exists_bound_of_continuousOn hc0.continuousOn
  have hp0 : IsOnePeriodic (fun x => flux f j (x,a) 0 1) := by
    intro x l
    simpa [X,e,Prod.mk_add_mk] using flux_per pf (z := (x,a)) ⟨trivial,ha⟩ l j 0 1
  refine ⟨L+(|C|+1), fun x t ht => ?_⟩
  have ht' : t ∈ Ioo 0 T := ⟨ha.1.trans_le ht.1,ht.2⟩
  have bnd (y : E) : |flux f j (y,t) 0 1| ≤ L := by
    obtain ⟨q,hq,hy⟩ := reduce_box hp0 y
    rw [same y t ht',← hy,← Real.norm_eq_abs]
    exact hL _ hq
  have pos : 0 < |C|+1 := by positivity
  have bnd' (y : E) : |D (X i) g (y,t) - D (X j) f (y,t)| ≤ |C| + 1 :=
    (hc y t ht).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  apply abs_le.mpr
  constructor
  · have hh := transverse h k pf hd ht' (B := L) (c := -1) pos
      (fun y => by simpa using (neg_le_abs _).trans (bnd y))
      (fun y => by simpa only [neg_one_mul,abs_neg] using bnd' y) x
    linarith
  · simpa using transverse h k pf hd ht' (B := L) (c := 1) pos
      (fun y => by simpa using (le_abs_self _).trans (bnd y))
      (fun y => by simpa using bnd' y) x

lemma norm_bound (w : E) : ‖w‖ ≤ |w 0| + |w 1| + |w 2| := by
  have hs : w = w 0 • e 0 + w 1 • e 1 + w 2 • e 2 := by
    ext k
    fin_cases k <;> simp [e]
  calc
    ‖w‖ = ‖w 0 • e 0 + w 1 • e 1 + w 2 • e 2‖ := congrArg norm hs
    _ ≤ ‖w 0 • e 0 + w 1 • e 1‖ + ‖w 2 • e 2‖ := norm_add_le _ _
    _ ≤ ‖w 0 • e 0‖ + ‖w 1 • e 1‖ + ‖w 2 • e 2‖ :=
      add_le_add_left (norm_add_le _ _) _
    _ = _ := by simp [norm_smul,e]

end Flow

open Flow

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1.H1 := by
  intro u₀ _ T hT v p sol _ _ hi
  obtain ⟨ns,div,_,sv,sp,pv,pp⟩ := sol
  let V := Function.uncurry v
  let P₀ := Function.uncurry p
  let U := compV V
  have hs : ∀ w ∈ W T, ContDiffAt ℝ ∞ V w :=
    fun w hw => sv.contDiffAt (mem_of_superset ((wo T).mem_nhds hw)
      (prod_mono Subset.rfl Ioo_subset_Ico_self))
  have hp : Sm T P₀ :=
    fun w hw => sp.contDiffAt (mem_of_superset ((wo T).mem_nhds hw)
      (prod_mono Subset.rfl Ioo_subset_Ico_self))
  have hu (i) : Sm T (U i) := component hs i
  have pu (i) : Per T (U i) :=
    fun t ht x j => congrArg (fun w : ℝ³ => w i) (pv t ⟨ht.1.le,ht.2⟩ x j)
  have p₀ : Per T P₀ := fun t ht => pp t ⟨ht.1.le,ht.2⟩
  have dz (i) : EqOn (D (X 2) (U i)) (fun _ => 0) (W T) := by
    apply vert_zero (hu i)
    rintro ⟨x,t⟩ hw s
    have hh := hi t ⟨hw.2.1.le,hw.2.2⟩ x s
    simpa [X,e,Prod.mk_add_mk,Prod.smul_mk,U,compV,V] using
      congrArg (fun w : ℝ³ => w i) hh
  have inc : Inc T 0 1 (U 0) (U 1) := by
    intro w hw
    have hh := divergence2 (hs w hw) (div w.1 w.2 ⟨hw.2.1.le,hw.2.2⟩)
    rw [dz 2 hw,add_zero] at hh
    exact hh
  have eq (i) : EqOn (D Y (U i)) (RHS (U 0) (U 1) P₀ (U i) i) (W T) := by
    rintro ⟨x,t⟩ hw
    exact to_rhs hs hp dz x hw.2 (ns x t ⟨hw.2.1.le,hw.2.2⟩) i
  let a := T/2
  have ha : a ∈ Ioo 0 T := ⟨half_pos hT,half_lt_self hT⟩
  have pr : Per T (rot (U 0) (U 1)) := by
    intro t ht x i
    exact congrArg₂ (· - ·) ((pu 1).d (hu 1) (X 0) t ht x i)
      ((pu 0).d (hu 0) (X 1) t ht x i)
  obtain ⟨C,hC⟩ := scalar (((hu 1).d (X 0)).sub ((hu 0).d (X 1))) pr
    (fun w hw => curl_adv (hu 0) (hu 1) hp (eq 0) (eq 1) (inc w hw) hw) ha
  obtain ⟨M₂,h₂⟩ := scalar (hu 2) (pu 2)
    (vertical (hu 0) (hu 1) hp p₀ (hu 2) (eq 2) (dz 0) (dz 1) (dz 2)) ha
  obtain ⟨M₀,h₀⟩ := horizontal (hu 0) (hu 1) hp (pu 0) (pu 1) p₀ inc
    (fun _ hw => eq 0 hw) ha hC
  have inc' : Inc T 1 0 (U 1) (U 0) := fun w hw => (add_comm _ _).trans (inc w hw)
  obtain ⟨M₁,h₁⟩ := horizontal (hu 1) (hu 0) hp (pu 1) (pu 0) p₀ inc'
    (fun w hw => by rw [eq 1 hw]; unfold RHS; ring) ha
    (C := C) (fun x t ht => by rw [abs_sub_comm]; exact hC x t ht)
  obtain ⟨L,hL⟩ := bound_box ha.1.le (u := fun w => ‖V w‖)
    (sv.continuousOn.norm.mono (fun _ hw => ⟨trivial,hw.2.1,hw.2.2.trans_lt ha.2⟩))
    (fun t ht x i => congrArg norm (pv t ⟨ht.1,ht.2.trans_lt ha.2⟩ x i))
  refine ⟨max L (M₀+M₁+M₂), fun x t ht => ?_⟩
  rcases le_total t a with ht' | ht'
  · exact le_max_of_le_left (hL x t ⟨ht.1,ht'⟩)
  · have hm : t ∈ Ico a T := ⟨ht',ht.2⟩
    exact le_max_of_le_right ((norm_bound (v x t)).trans
      (add_le_add (add_le_add (h₀ x t hm) (h₁ x t hm)) (h₂ x t hm)))

end
