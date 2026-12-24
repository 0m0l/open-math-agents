import OMAReductions.R_Borsuk_borsuk_conjecture_four_R2
-- Credit: @longvvy
import Mathlib

/-!
# Small enclosing balls in dimension four

We use the simplex rotations of A. R. Pullagurla (doi:10.5281/zenodo.24829824),
as described by C. Xiang, Five-part Borsuk partitions in four dimensions
at small and large circumradius, section 5 (hexagon:2612.02070).
At the threshold here, linear bounds on the four coordinates of each
endpoint and averaging over 46 phases suffice.

Normalize the diameter to squared length 250/77 and the enclosing
radius to at most one. If a cone contains a diameter pair, the two
endpoints have complementary pairs of leading coefficients. This gives
five choices of cone and three pairings within each cone. For one fixed
pairing, bad phases must be separated by at least 12 steps around the
46-cycle, so there are at most three. Haar invariance therefore bounds
the fraction of bad orientations by 15 * 3 / 46.
-/

noncomputable section
namespace SmallFour
open MeasureTheory Metric Set Real
open scoped ENNReal RealInnerProductSpace
abbrev E := EuclideanSpace ℝ (Fin 4)
abbrev G := E ≃ₗᵢ[ℝ] E

/-- Squared norm in the four generating rays of a simplex cone. The Gram
matrix has diagonal 24 and all other entries equal to -6. -/
def q (a b c d : ℝ) := 30 * (a^2 + b^2 + c^2 + d^2) - 6 * (a+b+c+d)^2

lemma qpos (a b c d : ℝ) : 0 ≤ q a b c d := by
  unfold q
  linarith [sq_nonneg (3*(a+b)-2*(c+d)), sq_nonneg (c+d),
    sq_nonneg (a-b), sq_nonneg (c-d)]

/-- A witness that the distance bound is attained in one cone. -/
def Hit (a b c d : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ q a b c d ≤ 1 ∧
    ∃ e f g h : ℝ, 0 ≤ e ∧ 0 ≤ f ∧ 0 ≤ g ∧ 0 ≤ h ∧ q e f g h ≤ 1 ∧
      250/77 ≤ q (a-e) (b-f) (c-g) (d-h)

-- Write X for the given endpoint, Y for its partner and U = (u,v,w,z).
-- The four inequalities say that X + U has nonnegative inner product
-- with each ray, hence with Y. Complete the square in U - (48/77) Y.
set_option maxHeartbeats 1200000 in
lemma dual {a b c d : ℝ} (H : Hit a b c d) (u v w z t : ℝ)
    (ht : a+b+c+d+u+v+w+z = 5*t)
    (ha : t ≤ a+u) (hb : t ≤ b+v) (hc : t ≤ c+w) (hd : t ≤ d+z) :
    (48/77)^2 + 48/77*(1-q a b c d) ≤ q u v w z := by
  obtain ⟨_,_,_,_,_,e,f,g,h,he,hf,hg,hh,hy,hdist⟩ := H
  have hq := qpos (u-48/77*e) (v-48/77*f) (w-48/77*g) (z-48/77*h)
  unfold q at *
  linarith only [hy, hdist, hq, congrArg (fun x => x*(e+f+g+h)) ht,
    mul_nonneg (sub_nonneg.mpr ha) he, mul_nonneg (sub_nonneg.mpr hb) hf,
    mul_nonneg (sub_nonneg.mpr hc) hg, mul_nonneg (sub_nonneg.mpr hd) hh]

lemma hitAB {a b c d : ℝ} (H : Hit a b c d) : Hit b a c d := by
  obtain ⟨ha,hb,hc,hd,hx,e,f,g,h,he,hf,hg,hh,hy,hq⟩ := H
  refine ⟨hb,ha,hc,hd,?_,f,e,g,h,hf,he,hg,hh,?_,?_⟩ <;> unfold q at * <;> linarith

lemma hitCD {a b c d : ℝ} (H : Hit a b c d) : Hit a b d c := by
  obtain ⟨ha,hb,hc,hd,hx,e,f,g,h,he,hf,hg,hh,hy,hq⟩ := H
  refine ⟨ha,hb,hd,hc,?_,e,f,h,g,he,hf,hh,hg,?_,?_⟩ <;> unfold q at * <;> linarith

lemma front {a b c d : ℝ} (H : Hit a b c d) (hbc : c ≤ b) (hbd : d ≤ b) :
    a ≤ 2*b := by
  by_contra! hf
  obtain ⟨_,hb,hc,hd,hx,_⟩ := id H
  have h := dual H 0 (a/2-b) (a/2-c) (a/2-d) (a/2)
    (by ring) (by linarith) (by linarith) (by linarith) (by linarith)
  unfold q at *
  linarith only [h,hx,mul_nonneg hb (show 0 ≤ a/2-b by linarith),
    mul_nonneg hc (show 0 ≤ a/2-c by linarith),mul_nonneg hd (show 0 ≤ a/2-d by linarith),
    mul_nonneg hb hc, mul_nonneg hb hd, mul_nonneg hc hd]

lemma back {a b c d : ℝ} (H : Hit a b c d) (hac : c ≤ a) (hbc : c ≤ b)
    (had : d ≤ a) : 3*c ≤ a+b := by
  by_contra! hf
  obtain ⟨_,_,hc,hd,hx,_⟩ := id H
  have h := dual H 0 0 0 ((a+b+c)/4-d) ((a+b+c)/4)
    (by ring) (by linarith) (by linarith) (by linarith) (by linarith)
  unfold q at *
  linarith only [h,hx,sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c),
    mul_nonneg hd (show 0 ≤ a+b+c-2*d by linarith)]

/-- Bounds in coordinates along a pair bisector, the other bisector's
orthogonal component and the two within-pair differences. -/
def Box (x z p f : ℝ) : Prop :=
  0 ≤ z ∧ z ≤ 0.029 ∧ x ≤ 1 ∧
  0.935 + 1.965*z + 0.71*(1-(x^2+5*z^2+15*(p^2+f^2))) ≤ x ∧
  x^2+5*z^2+15*(p^2+f^2) ≤ 1 ∧
  |p| ≤ 0.0916 - 1.67*z ∧ |f| ≤ z

set_option maxHeartbeats 1200000 in
lemma squeeze (x z p f : ℝ) (hz : 0 ≤ z) (hf : |f| ≤ z)
    (hg : 9*|f| ≤ 2*x-5*z)
    (hx : x^2+5*z^2+15*(p^2+f^2) ≤ 1)
    (hd : (48/77)^2+48/77*(1-(x^2+5*z^2+15*(p^2+f^2))) ≤
      ((2*x-5*z)/3)^2+15*f^2) : Box x z p f := by
  have hx0 : 0 ≤ x := by linarith [abs_nonneg f]
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg (x-1)]
  have h1 : (48/77)^2*(x^2+5*z^2+15*f^2) ≤ ((2*x-5*z)/3)^2+15*f^2 := by
    linarith [sq_nonneg p]
  have hz1 : z ≤ 0.029*x := by
    by_contra! hh
    rcases le_total (x/7) z with h|h
    · have h2 := mul_self_le_mul_self (show 0 ≤ 9*|f| by positivity) hg
      rw [← sq, mul_pow, sq_abs] at h2
      linarith only [h1,h2,mul_nonneg (show 0 ≤ 7*z-x by linarith)
        (show 0 ≤ 2*x-3*z by linarith [abs_nonneg f]), sq_nonneg z,
        mul_pos (show 0 < z by linarith) (show 0 < x by linarith [abs_nonneg f])]
    · have h2 := mul_self_le_mul_self (abs_nonneg f) hf
      rw [← sq, sq_abs] at h2
      linarith only [h1,h2,mul_pos (sub_pos.mpr hh) (show 0 < x-6*z by linarith),
        mul_nonneg (sub_nonneg.mpr hh.le) hz, sq_pos_of_pos (show 0 < x by linarith)]
  have hz2 : z ≤ 0.029 := by linarith
  have hf2 := mul_self_le_mul_self (abs_nonneg f) hf
  rw [← sq, sq_abs] at hf2
  let t := 1-(x^2+5*z^2+15*(p^2+f^2))
  have ht : 0 ≤ t := by unfold t; linarith
  have hlin : 0.935 + 1.965*z + 0.71*t ≤ x := by
    by_contra! he
    have hmul := mul_pos (sub_pos.mpr he) (show 0 < (2*x-5*z)+(1.87-1.07*z) by
      linarith [abs_nonneg f])
    have hmul' := mul_nonneg ht (show 0 ≤ 3.88-(2*x-5*z)-(1.87-1.07*z) by linarith)
    unfold t at hmul hmul'
    linarith only [hmul,hmul',hd,hf2,hx,hz,
      mul_nonneg hz (show 0 ≤ 0.029-z by linarith)]
  have hlin' : 0.935 + 1.965*z ≤ x := by linarith
  refine ⟨hz,hz2,hx1,hlin,hx,?_,hf⟩
  by_contra! he
  have h2 := mul_self_lt_mul_self (show 0 ≤ 0.0916 - 1.67*z by linarith) he
  rw [← sq |p|, sq_abs] at h2
  linarith only [h2,mul_nonneg (sub_nonneg.mpr hlin') hz,hd,hx,hf2,hz,sq_nonneg z]

lemma box_of_hit {a b c d : ℝ} (H : Hit a b c d) (hac : c ≤ a) (hbc : c ≤ b)
    (had : d ≤ a) (hbd : d ≤ b) : Box (3*(a+b)-2*(c+d)) (c+d) (a-b) (c-d) := by
  have h1 := back H hac hbc had
  have h2 := back (hitCD H) had hbd hac
  have h3 := front H hbc hbd
  have h4 := front (hitAB H) hac had
  obtain ⟨_,_,hc,hd,hx,_⟩ := id H
  have h := dual H 0 0 ((a+b)/3-c) ((a+b)/3-d) ((a+b)/3)
    (by ring) (by linarith) (by linarith) (by linarith) (by linarith)
  apply squeeze
  · linarith
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rcases le_total c d with e|e
    · rw [abs_of_nonpos (by linarith : c-d ≤ 0)]
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ c-d)]
      linarith
  · unfold q at hx; linarith only [hx]
  · unfold q at h; linarith only [h]

lemma trig {t : ℝ} (ht : π/23 ≤ t) (hu : t ≤ 11*π/23) :
    0.7618 ≤ (2*cos t+√5*sin t)/3 ∧ (5*cos t-2*√5*sin t)/3 ≤ 1.45 := by
  have hp := Real.pi_gt_d20
  have hc : cos t ≤ 0.99071 := by
    apply (Real.cos_le_cos_of_nonneg_of_le_pi (x := 0.1365) (by norm_num)
      (by linarith) (by linarith : 0.1365 ≤ t)).trans
    have h := (abs_le.mp (Real.cos_bound (x := 0.1365) (by norm_num))).2
    norm_num at h
    linarith
  have hc' : 0.05 ≤ cos t := by
    apply le_trans _ (Real.cos_le_cos_of_nonneg_of_le_pi (y := π/2-0.06)
      (by linarith) (by linarith) (by linarith : t ≤ π/2-0.06))
    rw [Real.cos_pi_div_two_sub]
    have h := (abs_le.mp (Real.sin_bound (x := 0.06) (by norm_num))).1
    norm_num at h
    linarith
  have eq : (√5*sin t)^2 = 5*(1-(cos t)^2) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith [Real.cos_sq_add_sin_sq t]
  have hk : 0.7618 ≤ (2*cos t+√5*sin t)/3 := by
    by_contra! h
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ t) (by linarith)
    have hlt := mul_self_lt_mul_self (show 0 ≤ √5*sin t by positivity)
      (show √5*sin t < 2.2854-2*cos t by linarith)
    linarith only [eq,hlt,hc,hc',mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hc')]
  refine ⟨hk,?_⟩
  by_contra! h
  linarith only [eq, mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 0.7618) hk,
    mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1.45) h]

set_option maxHeartbeats 1000000 in
lemma bilinear {x z y w a b : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.029)
    (hw : 0 ≤ w) (hw' : w ≤ 0.029)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (hx : 0.935+1.965*z+0.71*(1-a) ≤ x) (hy : 0.935+1.965*w+0.71*(1-b) ≤ y) :
    250/77 < a+b+2*(0.7618*(x*y-5*z*w)-1.45*(z+w)-
      15*((0.0916-1.67*z)*w+z*(0.0916-1.67*w))) := by
  have h1 : (0.935+1.965*z)*(0.935+1.965*w)+0.935*0.71*((1-a)+(1-b)) ≤ x*y := by
    have hm := mul_le_mul hx hy (by linarith) (by linarith)
    linarith only [hm, mul_nonneg hz (sub_nonneg.mpr hb),
      mul_nonneg hw (sub_nonneg.mpr ha), mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  linarith only [h1,ha,hb,hz,hw,hz',hw',mul_nonneg hz hw,
    mul_nonneg (sub_nonneg.mpr hz') (sub_nonneg.mpr hw'),
    mul_nonneg hz (sub_nonneg.mpr hw'),mul_nonneg hw (sub_nonneg.mpr hz')]

set_option maxHeartbeats 1000000 in
lemma cross {x z p f y w r g k l : ℝ} (hx : Box x z p f) (hy : Box y w r g)
    (hk : 0.7618 ≤ k) (hl : l ≤ 1.45) :
    250/77 < (x^2+5*z^2+15*(p^2+f^2))+(y^2+5*w^2+15*(r^2+g^2))+
      2*(k*(x*y-5*z*w)-l*(x*w+z*y)-15*(p*g+f*r)) := by
  obtain ⟨hz,hz',hx1,hx2,hx3,hp,hf⟩ := hx
  obtain ⟨hw,hw',hy1,hy2,hy3,hr,hg⟩ := hy
  have hxy : 0 ≤ x*y-5*z*w := by
    have hm := mul_le_mul (show 0.935 ≤ x by linarith) (show 0.935 ≤ y by linarith)
      (by norm_num) (by linarith)
    linarith [mul_le_mul hz' hw' hw (by norm_num)]
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hpg := (le_abs_self (p*g)).trans ((abs_mul p g).le.trans
    (mul_le_mul hp hg (abs_nonneg _) (by linarith [abs_nonneg p])))
  have hfr := (le_abs_self (f*r)).trans ((abs_mul f r).le.trans
    (mul_le_mul hf hr (abs_nonneg _) hz))
  linarith only [bilinear hz hz' hw hw' hx3 hy3 hx2 hy2,hpg,hfr,
    mul_le_mul_of_nonneg_right hk hxy, mul_le_mul_of_nonneg_right hl
      (show 0 ≤ x*w+z*y by positivity),mul_le_mul_of_nonneg_right hx1 hw,
    mul_le_mul_of_nonneg_right hy1 hz]

def op (g : G) : E →L[ℝ] E := g.toLinearIsometry.toContinuousLinearMap

local instance : TopologicalSpace G := TopologicalSpace.induced op inferInstance

lemma embed : Topology.IsEmbedding op :=
  ⟨⟨rfl⟩, fun _ _ h => LinearIsometryEquiv.ext fun x =>
    congrArg (fun f : E →L[ℝ] E => f x) h⟩

local instance : T2Space G := embed.t2Space

def equiv (f : E →ₗ[ℝ] E) (h : ∀ x, ‖f x‖ = ‖x‖) : G :=
  let m : E →ₗᵢ[ℝ] E := ⟨f, h⟩
  LinearIsometryEquiv.ofSurjective m (LinearMap.surjective_of_injective (f := f) m.injective)

local instance : CompactSpace G := by
  constructor
  rw [embed.toIsInducing.isCompact_iff, image_univ]
  have hr : range op = ⋂ x : E, {f : E →L[ℝ] E | ‖f x‖ = ‖x‖} := by
    ext f
    simp only [mem_range, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨g,rfl⟩ x
      exact g.norm_map x
    · exact fun h => ⟨equiv f.toLinearMap h, rfl⟩
  apply isCompact_iff_isClosed_bounded.mpr
  constructor
  · rw [hr]
    exact isClosed_iInter fun x => isClosed_eq
      (continuous_id.clm_apply continuous_const).norm continuous_const
  · apply (isBounded_iff_subset_closedBall 0).mpr
    refine ⟨1, ?_⟩
    rintro _ ⟨g,rfl⟩
    rw [mem_closedBall, dist_zero_right]
    exact g.toLinearIsometry.norm_toContinuousLinearMap.le

local instance : IsTopologicalGroup G where
  continuous_mul := embed.toIsInducing.continuous_iff.mpr
    ((embed.continuous.comp continuous_fst).clm_comp (embed.continuous.comp continuous_snd))
  continuous_inv := by
    apply embed.toIsInducing.continuous_iff.mpr
    have e : op ∘ (Inv.inv : G → G) = ContinuousLinearMap.adjoint ∘ op :=
      funext fun g => g.adjoint_eq_symm.symm
    rw [e]
    exact ContinuousLinearMap.adjoint.continuous.comp embed.continuous

local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩

lemma contAct {X : Type} [TopologicalSpace X] {g : X → G} {x : X → E}
    (hg : Continuous g) (hx : Continuous x) : Continuous fun t => g t (x t) :=
  (embed.continuous.comp hg).clm_apply hx

/-- Count bad phases pointwise and integrate over all orientations.
The 15 changes of coordinates are arbitrary left translations. -/
lemma count_phases (r : Fin 46 → G) (B : Set G) (hB : IsClosed B)
    (avoid : ∀ (g : G) (i j : Fin 46), r i * g ∈ B → r j * g ∈ B →
      i.val < j.val → j.val ≥ i.val + 12 ∧ j.val ≤ i.val + 34) :
    ∀ W : Fin 5 × Fin 3 → G, ∃ g : G, ∀ l, W l * g ∉ B := by
  classical
  let μ : Measure G := Measure.haar
  let A (i : Fin 46) := (fun g => r i * g) ⁻¹' B
  have hA (i : Fin 46) : MeasurableSet (A i) :=
    hB.measurableSet.preimage (continuous_const.mul continuous_id).measurable
  have hcnt (g : G) : (Finset.univ.filter fun i => g ∈ A i).card ≤ 3 := by
    let s := Finset.univ.filter fun i => g ∈ A i
    by_contra! he
    let e := s.orderEmbOfFin (k := s.card) rfl
    have gap (i j : Fin s.card) (hij : i < j) :=
      avoid g (e i) (e j)
        (Finset.mem_filter.mp (s.orderEmbOfFin_mem rfl i)).2
        (Finset.mem_filter.mp (s.orderEmbOfFin_mem rfl j)).2 (e.strictMono hij)
    change 3 < s.card at he
    let a : Fin s.card := ⟨0,by omega⟩
    let b : Fin s.card := ⟨1,by omega⟩
    let c : Fin s.card := ⟨2,by omega⟩
    let d : Fin s.card := ⟨3,by omega⟩
    have h1 := gap a b (by exact Nat.zero_lt_succ _)
    have h2 := gap b c (by exact Nat.lt_succ_self _)
    have h3 := gap c d (by exact Nat.lt_succ_self _)
    have h4 := gap a d (by exact Nat.zero_lt_succ _)
    omega
  have hμ : 46 * μ B ≤ 3 * μ univ := by
    have key : (∫⁻ g, ∑ i, (A i).indicator (fun _ => (1 : ℝ≥0∞)) g ∂μ) ≤
        ∫⁻ _ : G, (3 : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro g
      simp only [indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hcnt g
    rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hA i))] at key
    have eq (i : Fin 46) : μ (A i) = μ B := measure_preimage_mul μ (r i) B
    simpa [lintegral_indicator (hA _), eq, lintegral_const] using key
  intro W
  by_contra! h
  have hcov : univ ⊆ ⋃ l, (fun g => W l * g) ⁻¹' B :=
    fun g _ => mem_iUnion.mpr (h g)
  have hle := (measure_mono (μ := μ) hcov).trans (measure_iUnion_fintype_le μ _)
  have hle' : μ univ ≤ 15 * μ B := by
    simpa [measure_preimage_mul, Fintype.card_prod] using hle
  have h1 := ENNReal.toReal_mono (by finiteness) hμ
  have h2 := ENNReal.toReal_mono (by finiteness) hle'
  have hp := ENNReal.toReal_pos (show μ univ ≠ 0 from
    (isOpen_univ.measure_pos μ univ_nonempty).ne') (measure_ne_top μ univ)
  norm_num [ENNReal.toReal_mul] at h1 h2
  linarith

def vec (a b c d : ℝ) : E := WithLp.toLp 2 ![a,b,c,d]

lemma norm_coord (x : E) : ‖x‖^2 = x 0^2 + x 1^2 + x 2^2 + x 3^2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs, add_assoc]

def frame (a b c d : ℝ) : E :=
  vec (3*(a+b)-2*(c+d)) (√5*(c+d)) (√15*(a-b)) (√15*(c-d))

lemma frame_sq (a b c d : ℝ) : ‖frame a b c d‖^2 = q a b c d := by
  rw [norm_coord]
  change (3*(a+b)-2*(c+d))^2+(√5*(c+d))^2+(√15*(a-b))^2+(√15*(c-d))^2 = _
  simp only [mul_pow, Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),
    Real.sq_sqrt (show (0:ℝ) ≤ 15 by norm_num)]
  unfold q
  ring

lemma frame_sub (a b c d e f g h : ℝ) :
    frame a b c d - frame e f g h = frame (a-e) (b-f) (c-g) (d-h) := by
  ext i
  fin_cases i <;> simp [frame, vec] <;> ring

/-- Five simplex coordinates, shifted to make the last one zero.
Subtracting any other minimum produces the ray coefficients of that cone. -/
def sc (x : E) : Fin 5 → ℝ :=
  let z := √5*x 1/5
  let u := (x 0+2*z)/3
  let p := √15*x 2/15
  let f := √15*x 3/15
  ![(u+p)/2,(u-p)/2,(z+f)/2,(z-f)/2,0]

lemma sc_add (x y : E) (i : Fin 5) : sc (x+y) i = sc x i + sc y i := by
  fin_cases i <;> simp [sc] <;> ring

lemma sc_mul (x : E) (t : ℝ) (i : Fin 5) : sc (t • x) i = t * sc x i := by
  fin_cases i <;> simp [sc] <;> ring

lemma sc_cont (i : Fin 5) : Continuous fun x => sc x i := by
  fin_cases i <;> simp [sc] <;> fun_prop

lemma frame_sc (x : E) : frame (sc x 0) (sc x 1) (sc x 2) (sc x 3) = x := by
  ext i
  fin_cases i <;> simp [sc, frame, vec] <;> ring_nf <;> norm_num <;> ring

lemma sc_frame (a b c d : ℝ) : sc (frame a b c d) = ![a,b,c,d,0] := by
  ext i
  fin_cases i <;> simp [sc,frame,vec] <;> ring_nf <;> norm_num <;> ring

abbrev P := Equiv.Perm (Fin 5)

def gap (σ : P) (x : E) (i : Fin 5) := sc x (σ i) - sc x (σ 4)

def rearrange (σ : P) : E →ₗ[ℝ] E where
  toFun x := frame (gap σ x 0) (gap σ x 1) (gap σ x 2) (gap σ x 3)
  map_add' x y := by
    ext i
    fin_cases i <;> simp [frame, vec, gap, sc_add] <;> ring
  map_smul' t x := by
    ext i
    fin_cases i <;> simp [frame, vec, gap, sc_mul] <;> ring

lemma variance (s : Fin 5 → ℝ) :
    q (s 0-s 4) (s 1-s 4) (s 2-s 4) (s 3-s 4) =
      30*(∑ i, (s i)^2) - 6*(∑ i, s i)^2 := by
  simp [q, Fin.sum_univ_succ]
  ring

lemma gap_sq (σ : P) (x : E) :
    q (gap σ x 0) (gap σ x 1) (gap σ x 2) (gap σ x 3) = ‖x‖^2 := by
  have h := variance (fun i => sc x (σ i))
  rw [Equiv.sum_comp σ (fun i => (sc x i)^2), Equiv.sum_comp σ (sc x), ← variance] at h
  have h4 : sc x 4 = 0 := rfl
  simp only [h4, sub_zero, ← frame_sq, frame_sc] at h
  rw [frame_sq] at h
  exact h

def W (σ : P) : G :=
  equiv (rearrange σ) fun x => by
    have h := (frame_sq (gap σ x 0) (gap σ x 1) (gap σ x 2) (gap σ x 3)).trans (gap_sq σ x)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

lemma W_apply (σ : P) (x : E) :
    W σ x = frame (gap σ x 0) (gap σ x 1) (gap σ x 2) (gap σ x 3) := rfl


def spinLin (t : ℝ) : E →ₗ[ℝ] E where
  toFun x := vec (cos t*x 0-sin t*x 1) (sin t*x 0+cos t*x 1) (x 2) (x 3)
  map_add' x y := by
    ext i
    fin_cases i <;> simp [vec] <;> ring
  map_smul' a x := by
    ext i
    fin_cases i <;> simp [vec] <;> ring

def spin (t : ℝ) : G := equiv (spinLin t) fun x => by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_coord, norm_coord]
  change (cos t*x 0-sin t*x 1)^2+(sin t*x 0+cos t*x 1)^2+x 2^2+x 3^2 = _
  linear_combination (x 0^2+x 1^2) * (Real.cos_sq_add_sin_sq t)

lemma spin_apply (t : ℝ) (x : E) :
    spin t x = vec (cos t*x 0-sin t*x 1) (sin t*x 0+cos t*x 1) (x 2) (x 3) := rfl

lemma spin_add (t u : ℝ) (x : E) : spin t (spin u x) = spin (t+u) x := by
  ext i
  fin_cases i <;> simp [spin_apply,vec,Real.cos_add,Real.sin_add] <;> ring

lemma spin_period (t : ℝ) (x : E) : spin (t+2*π) x = spin t x := by
  simp [spin_apply]

lemma dot_coord (x y : E) :
    ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, mul_comm, add_assoc]

def Left (x : E) := Box (3*(sc x 0+sc x 1)-2*(sc x 2+sc x 3))
  (sc x 2+sc x 3) (sc x 0-sc x 1) (sc x 2-sc x 3)

def Right (x : E) := Box (3*(sc x 2+sc x 3)-2*(sc x 0+sc x 1))
  (sc x 0+sc x 1) (sc x 2-sc x 3) (sc x 0-sc x 1)

set_option maxHeartbeats 1200000 in
lemma dot_frame (a b c d e f g h t : ℝ) :
    ⟪frame a b c d, spin t (frame g h e f)⟫ =
      -((2*cos t+√5*sin t)/3*((3*(a+b)-2*(c+d))*(3*(e+f)-2*(g+h))-5*(c+d)*(g+h))-
      (5*cos t-2*√5*sin t)/3*((3*(a+b)-2*(c+d))*(g+h)+(c+d)*(3*(e+f)-2*(g+h)))-
      15*((a-b)*(g-h)+(c-d)*(e-f))) := by
  rw [dot_coord,spin_apply]
  simp [frame,vec]
  ring_nf
  norm_num
  ring

-- An endpoint in the first box and a rotated endpoint from the second
-- box would violate the diameter bound for these phase differences.
set_option maxHeartbeats 1200000 in
lemma separated {t : ℝ} {x y : E} (ht : π/23 ≤ t) (hu : t ≤ 11*π/23)
    (hx : Left x) (hy : Right y) : 250/77 < dist x (spin t y)^2 := by
  obtain ⟨hk,hl⟩ := trig ht hu
  have hc := cross hx hy hk hl
  rw [dist_eq_norm, norm_sub_sq_real, (spin t).norm_map]
  have H := dot_frame (sc x 0) (sc x 1) (sc x 2) (sc x 3)
    (sc y 2) (sc y 3) (sc y 0) (sc y 1) t
  rw [frame_sc,frame_sc] at H
  have e (v : E) := frame_sq (sc v 0) (sc v 1) (sc v 2) (sc v 3)
  simp only [frame_sc,q] at e
  linarith only [hc,H,e x,e y]

lemma boxClosed {x z p f : E → ℝ} (hx : Continuous x)
    (hz : Continuous z) (hp : Continuous p) (hf : Continuous f) :
    IsClosed {v | Box (x v) (z v) (p v) (f v)} := by
  unfold Box
  simp only [ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_le | fun_prop

lemma leftClosed : IsClosed {x | Left x} := by
  unfold Left
  apply boxClosed <;>
    repeat' first | exact sc_cont _ | exact continuous_const | apply Continuous.sub | apply Continuous.add | apply Continuous.mul

lemma rightClosed : IsClosed {x | Right x} := by
  unfold Right
  apply boxClosed <;>
    repeat' first | exact sc_cont _ | exact continuous_const | apply Continuous.sub | apply Continuous.add | apply Continuous.mul

/-- The two box conditions are relaxed independently, so this event
also contains all orientations with a diameter pair of the given type. -/
def Bad (K : Set E) : Set G :=
  {g | (∃ x ∈ K, Left (g x)) ∧ (∃ y ∈ K, Right (g y))}

lemma badClosed {K : Set E} (hK : IsCompact K) : IsClosed (Bad K) := by
  have aux (P : E → Prop) (h : IsClosed {x | P x}) :
      IsClosed {g : G | ∃ x ∈ K, P (g x)} := by
    have hc : Continuous fun p : G × E => p.1 p.2 := contAct continuous_fst continuous_snd
    have hi := ((isCompact_univ (X := G) |>.prod hK).inter_right
      (h.preimage hc)).image continuous_fst
    have he : {g : G | ∃ x ∈ K, P (g x)} =
        Prod.fst '' ((univ ×ˢ K) ∩ {p : G × E | P (p.1 p.2)}) := by
      ext g
      constructor
      · rintro ⟨x,hx,hg⟩
        exact ⟨(g,x),⟨⟨mem_univ _,hx⟩,hg⟩,rfl⟩
      · rintro ⟨⟨g,x⟩,⟨⟨_,hx⟩,hp⟩,rfl⟩
        exact ⟨x,hx,hp⟩
    rw [he]
    exact hi.isClosed
  exact (aux _ leftClosed).inter (aux _ rightClosed)

def phase (i : Fin 46) := (i.val : ℝ)*π/23
def turn (i : Fin 46) := spin (-phase i)

lemma avoid {K : Set E} (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ^ 2 ≤ 250/77)
    (g : G) (i j : Fin 46) (hi : turn i * g ∈ Bad K) (hj : turn j * g ∈ Bad K)
    (hij : i.val < j.val) : j.val ≥ i.val + 12 ∧ j.val ≤ i.val + 34 := by
  have aux (a b : Fin 46) (ha : turn a * g ∈ Bad K) (hb : turn b * g ∈ Bad K)
      (t : ℝ) (ht : π/23 ≤ t) (hu : t ≤ 11*π/23)
      (he : t = phase b-phase a ∨ t = phase b-phase a + 2*π) : False := by
    obtain ⟨x,hx,hl⟩ := ha.1
    obtain ⟨y,hy,hr⟩ := hb.2
    change Left (spin (-phase a) (g x)) at hl
    change Right (spin (-phase b) (g y)) at hr
    have hc := separated ht hu hl hr
    have e : spin t (spin (-phase b) (g y)) = spin (-phase a) (g y) := by
      rw [spin_add]
      rcases he with h|h
      · rw [show t + -phase b = -phase a by linarith]
      · rw [show t + -phase b = -phase a+2*π by linarith,spin_period]
    rw [e,(spin _).dist_map,g.dist_map] at hc
    exact (hD x hx y hy).not_gt hc
  have hp := Real.pi_pos.le
  constructor
  · by_contra! h
    apply aux i j hi hj (phase j-phase i) _ _ (Or.inl rfl)
    · unfold phase
      linarith [mul_le_mul_of_nonneg_right
        (show (i.val:ℝ)+1 ≤ j.val by exact_mod_cast hij) hp]
    · unfold phase
      linarith [mul_le_mul_of_nonneg_right
        (show (j.val:ℝ) ≤ i.val+11 by exact_mod_cast (show j.val ≤ i.val+11 by omega)) hp]
  · by_contra! h
    apply aux j i hj hi (phase i-phase j + 2*π) _ _ (Or.inr rfl)
    · unfold phase
      linarith [mul_le_mul_of_nonneg_right
        (show (j.val:ℝ) ≤ i.val+45 by exact_mod_cast (show j.val ≤ i.val+45 by omega)) hp]
    · unfold phase
      linarith [mul_le_mul_of_nonneg_right
        (show (i.val:ℝ)+35 ≤ j.val by exact_mod_cast (show i.val+35 ≤ j.val by omega)) hp]

lemma hit_rev {a b c d : ℝ} (H : Hit a b c d) : Hit c d a b := by
  obtain ⟨ha,hb,hc,hd,hx,e,f,g,h,he,hf,hg,hh,hy,hq⟩ := H
  refine ⟨hc,hd,ha,hb,?_,g,h,e,f,hg,hh,he,hf,?_,?_⟩ <;>
    unfold q at * <;> linarith

lemma hit_mid {a b c d : ℝ} (H : Hit a b c d) : Hit a c b d := by
  obtain ⟨ha,hb,hc,hd,hx,e,f,g,h,he,hf,hg,hh,hy,hq⟩ := H
  refine ⟨ha,hc,hb,hd,?_,e,g,f,h,he,hg,hf,hh,?_,?_⟩ <;>
    unfold q at * <;> linarith

lemma hit_out {a b c d : ℝ} (H : Hit a b c d) : Hit a d c b := by
  obtain ⟨ha,hb,hc,hd,hx,e,f,g,h,he,hf,hg,hh,hy,hq⟩ := H
  refine ⟨ha,hd,hc,hb,?_,e,h,g,f,he,hh,hg,hf,?_,?_⟩ <;>
    unfold q at * <;> linarith

def Top (a b c d : ℝ) := c ≤ a ∧ c ≤ b ∧ d ≤ a ∧ d ≤ b

def Large (a b : ℝ) := 0.1 ≤ a ∧ 0.1 ≤ b

def Two (a b c d : ℝ) :=
  Large a b ∨ Large a c ∨ Large a d ∨ Large c d ∨ Large b d ∨ Large c b

lemma lead {a b c d : ℝ} (H : Hit a b c d) (h : Top a b c d) :
    Box (3*(a+b)-2*(c+d)) (c+d) (a-b) (c-d) :=
  box_of_hit H h.1 h.2.1 h.2.2.1 h.2.2.2

lemma size {a b c d : ℝ} (H : Hit a b c d) (h : Top a b c d) :
    a+b+c+d ≤ 0.382 ∧ Large a b := by
  obtain ⟨hz,hz',hx,hx',hx'',hp,_⟩ := lead H h
  obtain ⟨h1,h2⟩ := abs_le.mp hp
  unfold Large
  constructor
  · linarith
  · constructor <;> linarith

lemma tops (a b c d : ℝ) : Top a b c d ∨
    Top a c b d ∨
    Top a d c b ∨
    Top c d a b ∨
    Top b d a c ∨
    Top c b a d := by
  unfold Top
  grind

lemma two {a b c d : ℝ} (H : Hit a b c d) : a+b+c+d ≤ 0.382 ∧ Two a b c d := by
  rcases tops a b c d with h|h|h|h|h|h
  · obtain ⟨hs,hl⟩ := size H h
    exact ⟨by linarith only [hs], Or.inl hl⟩
  · obtain ⟨hs,hl⟩ := size (hit_mid H) h
    exact ⟨by linarith only [hs], Or.inr (Or.inl hl)⟩
  · obtain ⟨hs,hl⟩ := size (hit_out H) h
    exact ⟨by linarith only [hs], Or.inr (Or.inr (Or.inl hl))⟩
  · obtain ⟨hs,hl⟩ := size (hit_rev H) h
    exact ⟨by linarith only [hs], Or.inr (Or.inr (Or.inr (Or.inl hl)))⟩
  · obtain ⟨hs,hl⟩ := size (hit_rev (hit_mid H)) h
    exact ⟨by linarith only [hs], Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl))))⟩
  · obtain ⟨hs,hl⟩ := size (hit_rev (hit_out H)) h
    exact ⟨by linarith only [hs], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hl)))))⟩

def Excl (a e : ℝ) := ¬ (0.1 ≤ a ∧ 0.1 ≤ e)

set_option maxHeartbeats 800000 in
lemma align {a b c d e f g h : ℝ} (X : Two a b c d) (Y : Two e f g h)
    (h1 : Excl a e) (h2 : Excl b f) (h3 : Excl c g) (h4 : Excl d h) :
    (Top a b c d ∧ Top g h e f) ∨
    (Top a c b d ∧ Top f h e g) ∨
    (Top a d c b ∧ Top g f e h) ∨
    (Top c d a b ∧ Top e f g h) ∨
    (Top b d a c ∧ Top e g f h) ∨
    (Top c b a d ∧ Top e h g f) := by
  unfold Two Large at X Y
  unfold Excl at *
  unfold Top
  rcases X with x|x|x|x|x|x
  · left; grind
  · right; left; grind
  · right; right; left; grind
  · right; right; right; left; grind
  · right; right; right; right; left; grind
  · right; right; right; right; right; grind

set_option maxHeartbeats 800000 in
lemma opposite {a b c d e f g h : ℝ} (X : Hit a b c d) (Y : Hit e f g h)
    (D : 250/77 ≤ q (a-e) (b-f) (c-g) (d-h)) :
    (Top a b c d ∧ Top g h e f) ∨
    (Top a c b d ∧ Top f h e g) ∨
    (Top a d c b ∧ Top g f e h) ∨
    (Top c d a b ∧ Top e f g h) ∨
    (Top b d a c ∧ Top e g f h) ∨
    (Top c b a d ∧ Top e h g f) := by
  obtain ⟨sx,tx⟩ := two X
  obtain ⟨sy,ty⟩ := two Y
  obtain ⟨ha,hb,hc,hd,hx,_⟩ := X
  obtain ⟨he,hf,hg,hh,hy,_⟩ := Y
  have dot : a*e+b*f+c*g+d*h < 0.01 := by
    unfold q at D hx hy
    linarith only [D,hx,hy,mul_le_mul sx sy (by linarith) (by norm_num)]
  have ae := mul_nonneg ha he
  have bf := mul_nonneg hb hf
  have cg := mul_nonneg hc hg
  have dh := mul_nonneg hd hh
  apply align tx ty <;> rintro ⟨h1,h2⟩ <;>
    linarith only [ae,bf,cg,dh,dot,mul_le_mul h1 h2 (by norm_num) (by linarith)]

def twist (k : Fin 3) : P := ![Equiv.refl _, Equiv.swap 1 2, Equiv.swap 1 3] k

lemma tw0 (a b c d : ℝ) : W (twist 0) (frame a b c d) = frame a b c d := by
  rw [W_apply]
  simp only [gap,sc_frame]
  change frame (a-0) (b-0) (c-0) (d-0) = _
  simp

lemma tw1 (a b c d : ℝ) : W (twist 1) (frame a b c d) = frame a c b d := by
  rw [W_apply]
  simp only [gap,sc_frame]
  change frame (a-0) (c-0) (b-0) (d-0) = _
  simp

lemma tw2 (a b c d : ℝ) : W (twist 2) (frame a b c d) = frame a d c b := by
  rw [W_apply]
  simp only [gap,sc_frame]
  change frame (a-0) (d-0) (c-0) (b-0) = _
  simp

lemma label {a b c d e f g h : ℝ} (X : Hit a b c d) (Y : Hit e f g h)
    (D : 250/77 ≤ q (a-e) (b-f) (c-g) (d-h)) :
    ∃ k, (Left (W (twist k) (frame a b c d)) ∧ Right (W (twist k) (frame e f g h))) ∨
      (Left (W (twist k) (frame e f g h)) ∧ Right (W (twist k) (frame a b c d))) := by
  rcases opposite X Y D with m|m|m|m|m|m
  · refine ⟨0, Or.inl ?_⟩
    simp only [Left,Right,tw0,sc_frame]
    exact ⟨lead X m.1, lead (hit_rev Y) m.2⟩
  · refine ⟨1, Or.inl ?_⟩
    simp only [Left,Right,tw1,sc_frame]
    exact ⟨lead (hit_mid X) m.1, lead (hit_rev (hit_mid Y)) m.2⟩
  · refine ⟨2, Or.inl ?_⟩
    simp only [Left,Right,tw2,sc_frame]
    exact ⟨lead (hit_out X) m.1, lead (hit_rev (hit_out Y)) m.2⟩
  · refine ⟨0, Or.inr ?_⟩
    simp only [Left,Right,tw0,sc_frame]
    exact ⟨lead Y m.2, lead (hit_rev X) m.1⟩
  · refine ⟨1, Or.inr ?_⟩
    simp only [Left,Right,tw1,sc_frame]
    exact ⟨lead (hit_mid Y) m.2, lead (hit_rev (hit_mid X)) m.1⟩
  · refine ⟨2, Or.inr ?_⟩
    simp only [Left,Right,tw2,sc_frame]
    exact ⟨lead (hit_out Y) m.2, lead (hit_rev (hit_out X)) m.1⟩

/-- Move the cone index to the last position, then put the two
leading pairs in positions (0,1) and (2,3), in either order. -/
def mark (l : Fin 5 × Fin 3) : G := W (twist l.2) * W (Equiv.swap l.1 4)

def Cone (j : Fin 5) (x : E) := ∀ i, sc x j ≤ sc x i

lemma pick (x : E) : ∃ j, Cone j x := by
  obtain ⟨j,_,h⟩ := Finset.exists_min_image Finset.univ (sc x) Finset.univ_nonempty
  exact ⟨j, fun i => h i (Finset.mem_univ _)⟩

lemma coneClosed (j : Fin 5) : IsClosed {x | Cone j x} := by
  simp only [Cone,ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (sc_cont _) (sc_cont _)

lemma cone_small {K : Set E} {g : G} (good : ∀ l, mark l * g ∉ Bad K)
    (hr : ∀ x ∈ K, ‖x‖^2 ≤ 1)
    (j : Fin 5) (x : E) (hx : x ∈ K) (cx : Cone j (g x))
    (y : E) (hy : y ∈ K) (cy : Cone j (g y)) : dist x y ^ 2 < 250/77 := by
  by_contra! h
  let σ : P := Equiv.swap j 4
  let a := gap σ (g x)
  let b := gap σ (g y)
  have ha (i) : 0 ≤ a i := by
    unfold a gap σ
    rw [Equiv.swap_apply_right]
    exact sub_nonneg.mpr (cx _)
  have hb (i) : 0 ≤ b i := by
    unfold b gap σ
    rw [Equiv.swap_apply_right]
    exact sub_nonneg.mpr (cy _)
  have hq : q (a 0) (a 1) (a 2) (a 3) ≤ 1 := by
    unfold a
    rw [gap_sq,g.norm_map]
    exact hr x hx
  have hs : q (b 0) (b 1) (b 2) (b 3) ≤ 1 := by
    unfold b
    rw [gap_sq,g.norm_map]
    exact hr y hy
  have hd : 250/77 ≤ q (a 0-b 0) (a 1-b 1) (a 2-b 2) (a 3-b 3) := by
    rw [← frame_sq, ← frame_sub]
    change 250/77 ≤ ‖W σ (g x) - W σ (g y)‖^2
    rw [← dist_eq_norm,(W σ).dist_map,g.dist_map]
    exact h
  have hd' : 250/77 ≤ q (b 0-a 0) (b 1-a 1) (b 2-a 2) (b 3-a 3) := by
    unfold q at hd ⊢
    linarith only [hd]
  have X : Hit (a 0) (a 1) (a 2) (a 3) :=
    ⟨ha _,ha _,ha _,ha _,hq,b 0,b 1,b 2,b 3,hb _,hb _,hb _,hb _,hs,hd⟩
  have Y : Hit (b 0) (b 1) (b 2) (b 3) :=
    ⟨hb _,hb _,hb _,hb _,hs,a 0,a 1,a 2,a 3,ha _,ha _,ha _,ha _,hq,hd'⟩
  obtain ⟨k,hk⟩ := label X Y hd
  apply good (j,k)
  rcases hk with ⟨hl,hr'⟩|⟨hl,hr'⟩
  · exact ⟨⟨x,hx,hl⟩,y,hy,hr'⟩
  · exact ⟨⟨y,hy,hl⟩,x,hx,hr'⟩

lemma small_compact {s t : Set E} (hs : Bornology.IsBounded s) (hn : s.Nontrivial)
    (ht : IsCompact t) (h : ∀ x ∈ t, ∀ y ∈ t, dist x y < diam s) :
    ediam t < ediam s := by
  apply (ENNReal.toReal_lt_toReal ht.isBounded.ediam_ne_top hs.ediam_ne_top).mp
  change diam t < diam s
  rcases t.eq_empty_or_nonempty with h0|h0
  · rw [h0, diam_empty]
    exact diam_pos hn hs
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hm⟩ :=
    (ht.prod ht).exists_isMaxOn (h0.prod h0) continuous_dist.continuousOn
  apply lt_of_le_of_lt _ (h x hx y hy)
  exact diam_le_of_forall_dist_le dist_nonneg fun u hu v hv => hm (a := (u,v)) ⟨hu,hv⟩

lemma normalized {s : Set E} (hs : Bornology.IsBounded s) (hn : s.Nontrivial)
    (c : E) (r : ℝ) (hr : 0 < r) (he : 250/77*r^2 = diam s^2)
    (hc : ∀ x ∈ s, dist x c^2 ≤ r^2) : Borsuk.HasBorsukCover 5 s := by
  let N : E → E := fun x => r⁻¹ • (x-c)
  have hN : Continuous N := by unfold N; fun_prop
  have hnorm (x : E) : ‖N x‖^2 = dist x c^2 / r^2 := by
    unfold N
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,dist_eq_norm,div_eq_mul_inv,mul_comm]
  have hdist (x y : E) : dist (N x) (N y)^2 = dist x y^2 / r^2 := by
    unfold N
    rw [dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,mul_pow,
      Real.norm_eq_abs,sq_abs,inv_pow,dist_eq_norm,div_eq_mul_inv,mul_comm]
  have hcl : closure s ⊆ {x | dist x c^2 ≤ r^2} :=
    closure_minimal (fun x hx => hc x hx) (isClosed_le (by fun_prop) continuous_const)
  let K := N '' closure s
  have hK : IsCompact K := hs.isCompact_closure.image hN
  have hball : ∀ x ∈ K, ‖x‖^2 ≤ 1 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [hnorm, div_le_iff₀ (by positivity),one_mul]
    exact hcl hx
  have hD : ∀ x ∈ K, ∀ y ∈ K, dist x y^2 ≤ 250/77 := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hdist,div_le_iff₀ (by positivity),he,← diam_closure]
    exact pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem hs.closure hx hy) _
  obtain ⟨g,hg⟩ := count_phases turn (Bad K) (badClosed hK) (avoid hD) mark
  refine ⟨fun j => closure s ∩ (g ∘ N) ⁻¹' {v | Cone j v}, ?_, ?_⟩
  · intro x hx
    obtain ⟨j,hj⟩ := pick (g (N x))
    exact mem_iUnion.mpr ⟨j,subset_closure hx,hj⟩
  · intro j
    apply small_compact hs hn (hs.isCompact_closure.inter_right
      ((coneClosed j).preimage (g.continuous.comp hN)))
    rintro x ⟨hx,cx⟩ y ⟨hy,cy⟩
    have hh := cone_small hg hball j (N x) ⟨x,hx,rfl⟩ cx (N y) ⟨y,hy,rfl⟩ cy
    rw [hdist,div_lt_iff₀ (by positivity),he] at hh
    exact (sq_lt_sq₀ dist_nonneg diam_nonneg).mp hh

end SmallFour

theorem OMA.solution : OMA.R_Borsuk_borsuk_conjecture_four_R2.H1 := by
  rintro s hs hn ⟨c,q,hq,hc⟩
  have hp := Metric.diam_pos hn hs
  let r := Real.sqrt (308/1000*Metric.diam s^2)
  have hr : 0 < r := by unfold r; positivity
  have he : r^2 = 308/1000*Metric.diam s^2 := Real.sq_sqrt (by positivity)
  apply SmallFour.normalized hs hn c r hr
  · rw [he]
    ring
  · intro x hx
    rw [he]
    exact (hc x hx).trans hq.le
