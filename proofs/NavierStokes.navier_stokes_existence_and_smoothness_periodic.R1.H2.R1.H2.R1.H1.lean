import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H2_R1
import Mathlib

-- Step NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H2.R1.H2.R1
-- Credit: @ywb10150011

/-!
# A one-component estimate on the periodic cube

For a smooth, divergence-free solution in three space dimensions, a uniform
bound on a single fixed nonzero projection of the velocity implies a uniform
bound on the velocity. This proves the bounded-component branch H1. The
hypothesis about the pressure in that direction is unnecessary once the
bound on the projection is available.

We differentiate in an orthonormal frame whose last vector points in the
given direction. We always integrate over the original coordinate cube.
The horizontal energy estimate uses a two-by-two trace identity and an
integration by parts to put the bounded velocity component into each term.
A product estimate from one-dimensional integration and Cauchy–Schwarz
then controls the derivative energies up to order three. An integrating
factor carries the dissipation estimate from each order to the next.
Successive one-dimensional estimates give a pointwise bound. Compactness
handles the initial time interval separately.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace NSOne

/- ## Coordinate averages and invariance -/

abbrev Idx := Fin 3
abbrev V := EuclideanSpace ℝ Idx
abbrev CF := C(V, ℝ)

def ax (i : Idx) : V := EuclideanSpace.single i 1

lemma lineCont (f : CF) (x v : V) :
    Continuous (fun s : ℝ => f (x + s • v)) := by fun_prop

lemma lineInt (f : CF) (x v : V) :
    IntervalIntegrable (fun s : ℝ => f (x + s • v)) volume 0 1 :=
  (lineCont f x v).intervalIntegrable _ _

/-- Integration along a coordinate over one period. -/
def P (i : Idx) : CF →ₗ[ℝ] CF where
  toFun f := ⟨fun x => ∫ s : ℝ in 0..1, f (x + s • ax i),
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : V) (s : ℝ) => f (x + s • ax i))
      (by unfold Function.uncurry; fun_prop) _ _⟩
  map_add' f g := by
    ext x
    exact intervalIntegral.integral_add (lineInt f x (ax i)) (lineInt g x (ax i))
  map_smul' r f := by
    ext x
    exact intervalIntegral.integral_const_mul r (fun s => f (x + s • ax i))

lemma P_def (i : Idx) (f : CF) (x : V) :
    P i f x = ∫ s : ℝ in 0..1, f (x + s • ax i) := rfl

lemma P_mono (i : Idx) {f g : CF} (h : ∀ x, f x ≤ g x) (x : V) :
    P i f x ≤ P i g x :=
  intervalIntegral.integral_mono zero_le_one (lineInt f x _) (lineInt g x _) fun _ => h _

lemma P_nonneg (i : Idx) {f : CF} (h : ∀ x, 0 ≤ f x) (x : V) :
    0 ≤ P i f x := by
  simpa using P_mono i (f := 0) (g := f) h x

lemma P_swap (i j : Idx) (f : CF) : P i (P j f) = P j (P i f) := by
  let S := Set.Icc (0 : ℝ) 1
  ext x
  let F := fun (s t : ℝ) => f (x + s • ax i + t • ax j)
  have hi : Integrable (Function.uncurry F)
      (((volume : Measure ℝ).restrict S).prod ((volume : Measure ℝ).restrict S)) := by
    rw [Measure.prod_restrict]
    have hc : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  simp only [P_def, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  change (∫ s in S, ∫ t in S, F s t) = _
  rw [integral_integral_swap hi]
  exact setIntegral_congr_fun measurableSet_Icc fun t _ =>
    setIntegral_congr_fun measurableSet_Icc fun s _ => by
      simp only [F, add_right_comm x (s • ax i) (t • ax j)]

def Fixed (i : Idx) (f : CF) : Prop := ∀ x (s : ℝ), f (x + s • ax i) = f x

lemma P_mul (i : Idx) (f g : CF) (hf : Fixed i f) :
    P i (f * g) = f * P i g := by
  ext x
  change (∫ s : ℝ in 0..1, f (x + s • ax i) * g (x + s • ax i)) =
    f x * ∫ s : ℝ in 0..1, g (x + s • ax i)
  simp_rw [hf x]
  rw [intervalIntegral.integral_const_mul]

lemma P_fixed (i : Idx) (f : CF) (hf : Fixed i f) : P i f = f := by
  ext x
  rw [P_def]
  simp_rw [hf x]
  simp

lemma fixed_P (i : Idx) (f : CF) (hp : ∀ x, f (x + ax i) = f x) : Fixed i (P i f) := by
  intro x s
  let g := fun t : ℝ => f (x + t • ax i)
  have hg : Function.Periodic g 1 := by
    intro t
    simp only [g, add_smul, one_smul, ← add_assoc, hp]
  have h := hg.intervalIntegral_add_eq s 0
  simp only [zero_add] at h
  rw [P_def, P_def]
  have he (t : ℝ) : f (x + s • ax i + t • ax i) = g (s + t) := by
    simp only [g, add_smul, add_assoc]
  simp_rw [he]
  rw [intervalIntegral.integral_comp_add_left, add_zero]
  exact h

lemma Fixed.mapP {i : Idx} {f : CF} (h : Fixed i f) (j : Idx) : Fixed i (P j f) := by
  intro x t
  rw [P_def, P_def]
  exact intervalIntegral.integral_congr fun s _ => by rw [add_right_comm, h]

def mean : CF →ₗ[ℝ] ℝ where
  toFun f := P 2 (P 1 (P 0 f)) 0
  map_add' f g := by simp
  map_smul' r f := by simp

lemma mean_def (f : CF) : mean f = P 2 (P 1 (P 0 f)) 0 := rfl

lemma mean_mono {f g : CF} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  P_mono 2 (P_mono 1 (P_mono 0 h)) 0

lemma mean_nonneg {f : CF} (h : ∀ x, 0 ≤ f x) : 0 ≤ mean f := by
  simpa using mean_mono (f := 0) (g := f) h

/- ## Cauchy–Schwarz for positive averages and a three-factor inequality -/

lemma quadReal {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : z^2 ≤ a*b) (t : ℝ) :
    0 ≤ a * (t*t) + 2*z*t + b := by
  rcases ha.eq_or_lt with rfl | ha
  · have : z = 0 := by nlinarith
    simpa [this]
  · apply nonneg_of_mul_nonneg_left _ ha
    nlinarith only [sq_nonneg (a*t+z), hz]

lemma csLin (L : CF →ₗ[ℝ] ℝ) (pos : ∀ g : CF, (∀ x, 0 ≤ g x) → 0 ≤ L g)
    (a b z : CF) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hz : ∀ x, z x ^ 2 ≤ a x * b x) : (L z)^2 ≤ L a * L b := by
  have h : ∀ t : ℝ, 0 ≤ L a * (t*t) + 2*L z*t + L b := by
    intro t
    have p := pos ((t*t) • a + (2*t) • z + b) (by
      intro x
      change 0 ≤ (t*t)*a x + (2*t)*z x + b x
      linarith only [quadReal (ha x) (hb x) (hz x) t])
    simp only [map_add, map_smul, smul_eq_mul] at p
    linarith only [p]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

lemma csP (i : Idx) (a b z : CF) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hz : ∀ x, z x ^ 2 ≤ a x * b x) (x : V) : (P i z x)^2 ≤ P i a x * P i b x := by
  let L : CF →ₗ[ℝ] ℝ :=
    { toFun := fun f => P i f x
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  exact csLin L (fun _ hg => P_nonneg i hg x) a b z ha hb hz

def outer : CF →ₗ[ℝ] ℝ where
  toFun f := P 2 (P 1 f) 0
  map_add' f g := by simp
  map_smul' r f := by simp

lemma outer_def (f : CF) : outer f = P 2 (P 1 f) 0 := rfl

lemma outer_prod {g h : CF} (hg : Fixed 1 g) (hh : Fixed 2 h) :
    outer (g * h) = outer g * outer h := by
  simp only [outer_def, P_mul _ g h hg, P_fixed _ _ hg, P_fixed _ _ (hh.mapP 1)]
  rw [mul_comm g, P_mul _ _ _ (hh.mapP 1)]
  exact mul_comm _ _

/-- The three-coordinate Cauchy estimate on the periodic cell. -/
lemma boxProduct (f g h z : CF) (hf : Fixed 0 f) (hg : Fixed 1 g) (hh : Fixed 2 h)
    (ha : ∀ x, 0 ≤ f x) (hb : ∀ x, 0 ≤ g x) (hc : ∀ x, 0 ≤ h x)
    (hz : ∀ x, z x ^ 2 ≤ f x * g x * h x) :
    (mean z)^2 ≤ mean f * (mean g * mean h) := by
  have H (x : V) : (P 0 z x)^2 ≤ f x * ((P 0 g * P 0 h) x) := by
    have c := csP 0 (f*g) h z (fun t => mul_nonneg (ha t) (hb t)) hc hz x
    rw [P_mul _ _ _ hf] at c
    simpa only [ContinuousMap.mul_apply, mul_assoc] using c
  have c := csLin outer (fun _ hp => P_nonneg 2 (P_nonneg 1 hp) 0)
    f (P 0 g * P 0 h) (P 0 z) ha
    (fun x => mul_nonneg (P_nonneg 0 hb x) (P_nonneg 0 hc x)) H
  rw [outer_prod (hg.mapP 0) (hh.mapP 0)] at c
  have he : mean f = outer f := by rw [mean_def, P_fixed _ _ hf, outer_def]
  rw [he]
  exact c

/- ## Smooth periodic scalars and commuting derivatives -/

/-- Smooth real scalars on the torus, without choosing a fundamental domain. -/
def scalars : Subalgebra ℝ CF where
  carrier := {f | ContDiff ℝ ∞ (f : V → ℝ) ∧ ∀ (x : V) (i : Idx), f (x + ax i) = f x}
  zero_mem' := ⟨contDiff_const, fun _ _ => rfl⟩
  one_mem' := ⟨contDiff_const, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,hp⟩ ⟨hg,hq⟩
    exact ⟨hf.add hg, fun x i => by simp only [ContinuousMap.add_apply, hp, hq]⟩
  mul_mem' := by
    rintro f g ⟨hf,hp⟩ ⟨hg,hq⟩
    exact ⟨hf.mul hg, fun x i => by simp only [ContinuousMap.mul_apply, hp, hq]⟩
  algebraMap_mem' r := ⟨contDiff_const, fun _ _ => rfl⟩

abbrev S := ↥scalars

def ev (x : V) : S →ₐ[ℝ] ℝ where
  toFun f := f.val x
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma sExt {f g : S} (h : ∀ x, ev x f = ev x g) : f = g := by
  apply Subtype.ext
  exact ContinuousMap.ext h

lemma smooth (f : S) : ContDiff ℝ ∞ (f.val : V → ℝ) := f.property.1

lemma per (f : S) (x : V) (i : Idx) : f.val (x + ax i) = f.val x := f.property.2 x i

lemma diffAt (f : S) (x : V) : DifferentiableAt ℝ (f.val : V → ℝ) x :=
  (smooth f).differentiable (by simp) x

lemma fdSmooth (f : S) : ContDiff ℝ ∞ (fderiv ℝ (f.val : V → ℝ)) :=
  (smooth f).fderiv_right (by simp)

lemma dirSmooth (v : V) (f : S) :
    ContDiff ℝ ∞ (fun x : V => fderiv ℝ f.val x v) :=
  (fdSmooth f).clm_apply contDiff_const

lemma dirPer (v : V) (f : S) (x : V) (i : Idx) :
    fderiv ℝ f.val (x + ax i) v = fderiv ℝ f.val x v := by
  have hp : (fun y => f.val (y + ax i)) = f.val := funext fun y => per f y i
  rw [← fderiv_comp_add_right, hp]

/-- The derivative in any fixed spatial direction. -/
def D (v : V) : S →ₗ[ℝ] S where
  toFun f := ⟨⟨_, (dirSmooth v f).continuous⟩, dirSmooth v f, dirPer v f⟩
  map_add' f g := by
    apply sExt
    intro x
    change fderiv ℝ (⇑f.val + ⇑g.val) x v = fderiv ℝ f.val x v + fderiv ℝ g.val x v
    rw [fderiv_add (diffAt f x) (diffAt g x)]
    rfl
  map_smul' r f := by
    apply sExt
    intro x
    change fderiv ℝ (r • ⇑f.val) x v = r • fderiv ℝ f.val x v
    rw [fderiv_const_smul (diffAt f x)]
    rfl

lemma D_eval (v : V) (f : S) (x : V) : ev x (D v f) = fderiv ℝ f.val x v := rfl

lemma D_mul (v : V) (f g : S) : D v (f*g) = D v f * g + f * D v g := by
  apply sExt
  intro x
  change fderiv ℝ (⇑f.val * ⇑g.val) x v = fderiv ℝ f.val x v * g.val x + f.val x * fderiv ℝ g.val x v
  rw [fderiv_mul (diffAt f x) (diffAt g x)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

lemma D_sq (v : V) (f : S) : D v (f^2) = D v f * f + f * D v f := by
  rw [sq, D_mul]

lemma D_eval2 (v w : V) (f : S) (x : V) :
    ev x (D v (D w f)) = fderiv ℝ (fderiv ℝ f.val) x v w := by
  change fderiv ℝ (fun y => fderiv ℝ f.val y w) x v = _
  rw [fderiv_clm_apply ((fdSmooth f).differentiable (by simp) x)
    (differentiableAt_const w)]
  simp

lemma D_comm (v w : V) (f : S) : D v (D w f) = D w (D v f) := by
  apply sExt
  intro x
  rw [D_eval2, D_eval2]
  exact ((contDiff_infty.1 (smooth f) 2).contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

def avg : S →ₗ[ℝ] ℝ := mean.comp scalars.val.toLinearMap

lemma avg_def (f : S) : avg f = mean f.val := rfl

lemma avg_mono {f g : S} (h : ∀ x, ev x f ≤ ev x g) : avg f ≤ avg g :=
  mean_mono h

lemma avg_nonneg {f : S} (h : ∀ x, 0 ≤ ev x f) : 0 ≤ avg f := mean_nonneg h

def en (f : S) := avg (f^2)

lemma en_nn (f : S) : 0 ≤ en f :=
  avg_nonneg (fun x => by rw [map_pow]; exact sq_nonneg _)

/- ## Integration by parts in arbitrary directions -/

lemma meanP (i : Idx) (f : CF) (hp : ∀ x, f (x + ax i) = f x) :
    mean (P i f) = mean f := by
  have h : P i (P i f) = P i f := P_fixed _ _ (fixed_P _ _ hp)
  rw [mean_def, mean_def]
  fin_cases i
  · exact congrArg (fun y => P 2 (P 1 y) 0) h
  · change P 2 (P 1 (P 0 (P 1 f))) 0 = _
    change P 1 (P 1 f) = P 1 f at h
    rw [P_swap 1 0 (P 1 f), h, P_swap 0 1 f]
  · change P 2 (P 1 (P 0 (P 2 f))) 0 = _
    change P 2 (P 2 f) = P 2 f at h
    rw [P_swap 2 1 (P 0 (P 2 f)), P_swap 2 0 (P 2 f), h, P_swap 0 2 f, P_swap 1 2 (P 0 f)]

lemma P_shift (i j : Idx) (f : CF) (hp : ∀ x, f (x + ax i) = f x) (x : V) :
    P j f (x + ax i) = P j f x := by
  rw [P_def, P_def]
  exact intervalIntegral.integral_congr fun s _ => by rw [add_right_comm, hp]

lemma P_const (f : S) (x : V) :
    P 2 (P 1 (P 0 f.val)) x = avg f := by
  let g := P 2 (P 1 (P 0 f.val))
  have h0 : Fixed 0 g := ((fixed_P 0 f.val (fun y => per f y 0)).mapP 1).mapP 2
  have h1 : Fixed 1 g :=
    (fixed_P 1 _ (P_shift 1 0 _ (fun y => per f y 1))).mapP 2
  have h2 : Fixed 2 g := fixed_P 2 _ (P_shift 2 1 _ (P_shift 2 0 _ (fun y => per f y 2)))
  have ex : x = 0 + x 0 • ax 0 + x 1 • ax 1 + x 2 • ax 2 := by
    ext i
    fin_cases i <;> simp [ax]
  change g x = g 0
  rw [ex, h2, h1, h0]

lemma lineDer (f : S) (v x : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f.val (x + s • v)) ((D v f).val (x + t • v)) t := by
  have h : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
  exact (diffAt f _).hasFDerivAt.comp_hasDerivAt t h

lemma P_D (i : Idx) (f : S) : P i (D (ax i) f).val = 0 := by
  ext x
  rw [P_def, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => lineDer f (ax i) x t) (lineInt _ _ _)]
  simp [per]

lemma avg_D_ax (i : Idx) (f : S) : avg (D (ax i) f) = 0 := by
  rw [avg_def, ← meanP i _ (fun x => per (D (ax i) f) x i), P_D, map_zero]

abbrev Frame := OrthonormalBasis Idx ℝ V

lemma D_expand (e : Frame) (v : V) (f : S) :
    D v f = ∑ i, ⟪e i, v⟫_ℝ • D (e i) f := by
  apply sExt
  intro x
  simp only [map_sum, map_smul, D_eval]
  exact (congrArg (fderiv ℝ f.val x) (e.sum_repr' v)).symm.trans
    (by rw [map_sum]; simp only [map_smul])

lemma avg_D (v : V) (f : S) : avg (D v f) = 0 := by
  let e : Frame := EuclideanSpace.basisFun Idx ℝ
  have he (i : Idx) : e i = ax i := by simp [e, ax]
  rw [D_expand e v f, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [he, map_smul, avg_D_ax, smul_zero]

lemma ibp (v : V) (f g : S) : avg (D v f * g) = -avg (f * D v g) := by
  have h := avg_D v (f*g)
  rw [D_mul, map_add] at h
  exact eq_neg_of_add_eq_zero_left h

/- ## A one-dimensional estimate on a period -/

def absPair (f g : S) : CF :=
  ⟨fun x => |f.val x * g.val x|, by fun_prop⟩

lemma mean_absPair (f g : S) : (mean (absPair f g))^2 ≤ en f * en g := by
  simp only [en, avg_def]
  refine csLin mean (fun u hu => mean_nonneg (f := u) hu) (f^2 : S).val (g^2 : S).val (absPair f g) ?_ ?_ ?_
  · intro x
    change 0 ≤ ev x (f^2)
    rw [map_pow]
    exact sq_nonneg _
  · intro x
    change 0 ≤ ev x (g^2)
    rw [map_pow]
    exact sq_nonneg _
  · intro x
    change |ev x f * ev x g|^2 ≤ ev x (f^2) * ev x (g^2)
    rw [sq_abs, mul_pow, map_pow, map_pow]

def upper (i : Idx) (f : S) : CF :=
  (f^2 : S).val + (2:ℝ) • absPair f (D (ax i) f)

lemma upper_eq (i : Idx) (f : S) (x : V) :
    upper i f x = f.val x ^ 2 + 2 * |f.val x * (D (ax i) f).val x| := rfl

lemma upper_per (i : Idx) (f : S) (x : V) :
    upper i f (x + ax i) = upper i f x := by rw [upper_eq, upper_eq, per, per]

lemma mean_upper (i : Idx) (f : S) :
    (mean (upper i f))^2 ≤ 8 * en f * (en f + en (D (ax i) f)) := by
  have he : mean (upper i f) = en f + 2 * mean (absPair f (D (ax i) f)) := by
    rw [upper, map_add, map_smul, smul_eq_mul]
    rfl
  rw [he]
  nlinarith only [mean_absPair f (D (ax i) f),
    sq_nonneg (en f - 2 * mean (absPair f (D (ax i) f))), sq_nonneg (en f)]

lemma first_calculus {u v : ℝ → ℝ} (h : ∀ s, HasDerivAt u (v s) s)
    (hu : Continuous u) (hv : Continuous v) (hp : u 1 = u 0) :
    u 0 ^ 2 ≤ ∫ s : ℝ in 0..1, u s ^ 2 + 2 * |u s * v s| := by
  let G := fun s : ℝ => 1 * u s ^ 2 + s * (2 * u s * v s)
  have hg : Continuous G := by unfold G; fun_prop
  have hd (s : ℝ) : HasDerivAt (fun t => t * u t ^ 2) (G s) s := by
    simpa [G, mul_assoc] using! (hasDerivAt_id' s).mul ((h s).pow 2)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) (hg.intervalIntegrable (0 : ℝ) 1)
  simp only [hp, one_mul, zero_mul, sub_zero] at H
  rw [← H]
  apply intervalIntegral.integral_mono_on zero_le_one (hg.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro s hs
  have ht := mul_le_mul_of_nonneg_left (le_abs_self (u s * v s)) hs.1
  have ht' := mul_le_of_le_one_left (abs_nonneg (u s * v s)) hs.2
  unfold G
  linarith only [ht, ht']

lemma slice_bound (i : Idx) (f : S) (x : V) :
    f.val x ^ 2 ≤ P i (upper i f) x := by
  have h := first_calculus (lineDer f (ax i) x) (lineCont f.val x (ax i))
    (lineCont (D (ax i) f).val x (ax i)) (by simp [per])
  simpa only [zero_smul, add_zero] using! h

lemma P_upper_nn (i : Idx) (f : S) (x : V) : 0 ≤ P i (upper i f) x :=
  (sq_nonneg _).trans (slice_bound i f x)

lemma P_upper_fixed (i : Idx) (f : S) : Fixed i (P i (upper i f)) :=
  fixed_P _ _ (upper_per i f)

lemma triple_bound (f g h : S) :
    (avg (f*g*h))^2 ≤ mean (upper 0 f) * (mean (upper 1 g) * mean (upper 2 h)) := by
  rw [← meanP 0 _ (upper_per 0 f), ← meanP 1 _ (upper_per 1 g), ← meanP 2 _ (upper_per 2 h)]
  apply boxProduct _ _ _ (f*g*h : S).val (P_upper_fixed 0 f) (P_upper_fixed 1 g)
    (P_upper_fixed 2 h) (P_upper_nn 0 f) (P_upper_nn 1 g) (P_upper_nn 2 h)
  intro x
  change (f.val x * g.val x * h.val x)^2 ≤ _
  rw [mul_pow, mul_pow]
  exact mul_le_mul (mul_le_mul (slice_bound 0 f x) (slice_bound 1 g x)
    (sq_nonneg _) (P_upper_nn 0 f x)) (slice_bound 2 h x) (sq_nonneg _)
    (mul_nonneg (P_upper_nn 0 f x) (P_upper_nn 1 g x))

/- ## Product estimate with an adjustable dissipation coefficient -/

def gradEn (e : Frame) (f : S) : ℝ := ∑ i, en (D (e i) f)

lemma grad_nn (e : Frame) (f : S) : 0 ≤ gradEn e f :=
  Finset.sum_nonneg (fun _ _ => en_nn _)

lemma dir_le (e : Frame) (i : Idx) (f : S) :
    en (D (ax i) f) ≤ gradEn e f := by
  unfold gradEn en
  rw [← map_sum]
  apply avg_mono
  intro x
  rw [D_expand e (ax i) f]
  simp only [map_pow, map_sum, map_smul, smul_eq_mul]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k => ⟪e k, ax i⟫_ℝ) (fun k => ev x (D (e k) f))
  rwa [e.sum_sq_inner_right, show ‖ax i‖ = 1 by simp [ax], one_pow, one_mul] at h

lemma Ubound (e : Frame) (i : Idx) (f : S) {M X : ℝ}
    (hM : en f ≤ M) (hX : gradEn e f ≤ X) :
    (mean (upper i f))^2 ≤ 8*M*(M+X) :=
  (mean_upper i f).trans (mul_le_mul (by gcongr)
    (add_le_add hM ((dir_le e i f).trans hX)) (add_nonneg (en_nn _) (en_nn _))
    (mul_nonneg (by norm_num) ((en_nn _).trans hM)))

def cost (M ε : ℝ) : ℝ := ε + (2/ε)*(1 + 8*M*M + 8*M)

lemma cost_pos {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) : 0 < cost M ε := by
  unfold cost
  positivity

lemma young_piece {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c^2 ≤ 4*a*b) : |c| ≤ a+b := by
  apply le_of_sq_le_sq _ (add_nonneg ha hb)
  rw [sq_abs]
  nlinarith only [hc, sq_nonneg (a-b)]

lemma triReal {r s t q M X Y Z ε : ℝ}
    (hM : 0 ≤ M) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hε : 0 < ε)
    (hr : r^2 ≤ 8*M*(M+X)) (hs : s^2 ≤ 8*Y*(Y+Z)) (ht : t^2 ≤ 8*Y*(Y+Z))
    (hq : q^2 ≤ r*(s*t)) :
    |q| ≤ cost M ε * (1+X)*Y + ε*Z := by
  have hst : |s*t| ≤ 8*Y*(Y+Z) := by
    rw [abs_le]
    constructor
    · nlinarith only [hs, ht, sq_nonneg (s+t)]
    · nlinarith only [hs, ht, sq_nonneg (s-t)]
  have hr' : |r| ≤ (1+8*M*M+8*M)*(1+X) := by
    rw [abs_le]
    have hx := mul_nonneg (sq_nonneg M) hX
    constructor <;> nlinarith only [hr, hx, hM, hX, sq_nonneg (r-1), sq_nonneg (r+1)]
  have h : |q| ≤ ε*(Y+Z) + 2/ε * |r| * Y := by
    refine young_piece (by positivity) (by positivity) ?_
    calc
      _ ≤ |r*(s*t)| := hq.trans (le_abs_self _)
      _ = |r| * |s*t| := abs_mul _ _
      _ ≤ |r| * (8*Y*(Y+Z)) := mul_le_mul_of_nonneg_left hst (abs_nonneg r)
      _ = _ := by field_simp; ring
  refine h.trans ?_
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr' (show 0 ≤ 2/ε by positivity)) hY
  unfold cost
  linarith only [hh, show 0 ≤ ε*X*Y by positivity]

/-- One factor may use its full gradient on the right. The other two
spend an arbitrarily small fraction of their derivative energy. -/
lemma tri (e : Frame) (f g h : S) {M X Y Z ε : ℝ} (hε : 0 < ε)
    (hf : en f ≤ M) (df : gradEn e f ≤ X)
    (hg : en g ≤ Y) (dg : gradEn e g ≤ Z)
    (hh : en h ≤ Y) (dh : gradEn e h ≤ Z) :
    |avg (f*g*h)| ≤ cost M ε * (1+X)*Y + ε*Z :=
  triReal ((en_nn f).trans hf) ((grad_nn e f).trans df)
    ((en_nn g).trans hg) ((grad_nn e g).trans dg) hε
    (Ubound e 0 f hf df) (Ubound e 1 g hg dg) (Ubound e 2 h hh dh)
    (triple_bound f g h)

/- ## Divergence, diffusion, pressure and transport -/

abbrev U := Idx → S

def partialV (e : Frame) (j : Idx) : U →ₗ[ℝ] U where
  toFun u i := D (e j) (u i)
  map_add' u v := by ext1 i; simp
  map_smul' c u := by ext1 i; simp

lemma vec_app (e : Frame) (j : Idx) (u : U) (i : Idx) :
    partialV e j u i = D (e j) (u i) := rfl

lemma vv_swap (e : Frame) (i j : Idx) (u : U) :
    partialV e i (partialV e j u) = partialV e j (partialV e i u) := by
  funext k
  exact D_comm (e i) (e j) (u k)

def ip (u v : U) : ℝ := ∑ i, avg (u i * v i)

lemma ip_add (u v w : U) : ip u (v+w) = ip u v + ip u w := by
  simp only [ip, Pi.add_apply, mul_add, map_add, Finset.sum_add_distrib]

lemma ip_sub (u v w : U) : ip u (v-w) = ip u v - ip u w := by
  simp only [ip, Pi.sub_apply, mul_sub, map_sub, Finset.sum_sub_distrib]

lemma ip_zero (u : U) : ip u 0 = 0 := by simp [ip]

def energy (u : U) : ℝ := ∑ i, en (u i)

def diss (e : Frame) (u : U) : ℝ := ∑ i, energy (partialV e i u)

lemma energy_nn (u : U) : 0 ≤ energy u := Finset.sum_nonneg fun _ _ => en_nn _

lemma diss_nn (e : Frame) (u : U) : 0 ≤ diss e u := Finset.sum_nonneg fun _ _ => energy_nn _

lemma pick3 {f : Idx → ℝ} (hf : ∀ i, 0 ≤ f i) (i : Idx) : f i ≤ ∑ j, f j :=
  Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)

lemma en_le (u : U) (i : Idx) : en (u i) ≤ energy u := pick3 (fun j => en_nn (u j)) i

lemma energy_le (e : Frame) (u : U) (i : Idx) :
    energy (partialV e i u) ≤ diss e u := pick3 (fun j => energy_nn (partialV e j u)) i

lemma grad_le (e : Frame) (u : U) (i : Idx) : gradEn e (u i) ≤ diss e u :=
  Finset.sum_le_sum fun j _ => en_le (partialV e j u) i

def divU (e : Frame) (u : U) : S := ∑ i, D (e i) (u i)
def gradU (e : Frame) (p : S) : U := fun i => D (e i) p
def lapU (e : Frame) (u : U) : U := fun i => ∑ j, D (e j) (D (e j) (u i))
def adv (e : Frame) (u v : U) : U := fun i => ∑ j, u j * D (e j) (v i)

lemma deriv_div (e : Frame) (u : U) (h : divU e u = 0) (j : Idx) :
    divU e (partialV e j u) = 0 := by
  have g := congrArg (D (e j)) h
  rw [divU, map_sum, map_zero] at g
  exact (Finset.sum_congr rfl fun i _ => D_comm (e i) (e j) (u i)).trans g

lemma deriv_grad (e : Frame) (p : S) (k : Idx) :
    partialV e k (gradU e p) = gradU e (D (e k) p) := by
  funext i
  exact D_comm _ _ _

lemma deriv_lap (e : Frame) (u : U) (k : Idx) :
    partialV e k (lapU e u) = lapU e (partialV e k u) := by
  funext i
  simp only [vec_app, lapU, map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    (D_comm (e k) (e j) _).trans (congrArg (D (e j)) (D_comm (e k) (e j) _))

lemma deriv_adv (e : Frame) (u v : U) (k : Idx) :
    partialV e k (adv e u v) = adv e (partialV e k u) v + adv e u (partialV e k v) := by
  funext i
  simp only [vec_app, adv, Pi.add_apply, map_sum, D_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [D_comm (e k) (e j) (v i)]

lemma ip_lap (e : Frame) (u : U) : ip u (lapU e u) = -diss e u := by
  unfold diss energy
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  simp only [ip, lapU, Finset.mul_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := ibp (e j) (u i) (D (e j) (u i))
  rw [vec_app, en, sq]
  linarith only [h]

lemma ip_grad (e : Frame) (u : U) (p : S) (hu : divU e u = 0) :
    ip u (gradU e p) = 0 := by
  have h (i : Idx) : avg (u i * D (e i) p) = -avg (D (e i) (u i) * p) := by
    linarith only [ibp (e i) (u i) p]
  simp only [ip, gradU, h, Finset.sum_neg_distrib, ← map_sum, ← Finset.sum_mul]
  unfold divU at hu
  rw [hu, zero_mul, map_zero, neg_zero]

lemma adv_skew (e : Frame) (u : U) (f : S) (hu : divU e u = 0) :
    ∑ j, avg (f * (u j * D (e j) f)) = 0 := by
  have h (j : Idx) :
      2 * avg (f * (u j * D (e j) f)) = -avg (D (e j) (u j) * f^2) := by
    have w := ibp (e j) (u j) (f^2)
    rw [D_sq, show u j * (D (e j) f * f + f * D (e j) f) =
      f * (u j * D (e j) f) + f * (u j * D (e j) f) by ring, map_add] at w
    linarith
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => h j)
  rw [← Finset.mul_sum, Finset.sum_neg_distrib, ← map_sum, ← map_sum, ← Finset.sum_mul] at ht
  unfold divU at hu
  rw [hu, zero_mul, map_zero, neg_zero, map_sum] at ht
  linarith only [ht]

lemma ip_adv (e : Frame) (u v : U) (hu : divU e u = 0) : ip v (adv e u v) = 0 := by
  simp only [ip, adv, Finset.mul_sum, map_sum]
  exact Finset.sum_eq_zero fun i _ => adv_skew e u (v i) hu

/- ## Horizontal energy and products with a bounded factor -/

/-- Energy of the two derivatives perpendicular to the bounded component. -/
def horiz (e : Frame) (u : U) := energy (partialV e 0 u) + energy (partialV e 1 u)
def hdiss (e : Frame) (u : U) := diss e (partialV e 0 u) + diss e (partialV e 1 u)

lemma h_nn (e : Frame) (u : U) : 0 ≤ horiz e u :=
  add_nonneg (energy_nn _) (energy_nn _)

lemma j_nn (e : Frame) (u : U) : 0 ≤ hdiss e u :=
  add_nonneg (diss_nn _ _) (diss_nn _ _)

lemma pickH {i : Idx} (hi : i ≠ 2) (e : Frame) (u : U) :
    energy (partialV e i u) ≤ horiz e u := by
  unfold horiz
  fin_cases i
  · exact le_add_of_nonneg_right (energy_nn _)
  · exact le_add_of_nonneg_left (energy_nn _)
  · exact False.elim (hi rfl)

lemma pickJ {i : Idx} (hi : i ≠ 2) (e : Frame) (u : U) :
    diss e (partialV e i u) ≤ hdiss e u := by
  unfold hdiss
  fin_cases i
  · exact le_add_of_nonneg_right (diss_nn _ _)
  · exact le_add_of_nonneg_left (diss_nn _ _)
  · exact False.elim (hi rfl)

lemma first_le (e : Frame) (u : U) (i j : Idx) : en (D (e i) (u j)) ≤ diss e u :=
  (en_le (partialV e i u) j).trans (energy_le e u i)

lemma second_le (e : Frame) (u : U) (i j k : Idx) (h : i ≠ 2 ∨ j ≠ 2) :
    en (D (e i) (D (e j) (u k))) ≤ hdiss e u := by
  rcases h with hi|hj
  · rw [D_comm]
    exact (first_le e (partialV e i u) j k).trans (pickJ hi e u)
  · exact (first_le e (partialV e j u) i k).trans (pickJ hj e u)

lemma bounded_factor {w f g : S} {M J Y : ℝ} (hw : ∀ x, |ev x w| ≤ M)
    (hf : en f ≤ J) (hg : en g ≤ Y) :
    |avg (w * (f * g))| ≤ J / 64 + 16*M^2*Y := by
  have h : (avg (w*(f*g)))^2 ≤ en f * (M^2 * en g) := by
    have hm : avg ((M^2) • (g^2 : S)) = M^2 * en g := by
      rw [map_smul, smul_eq_mul]; rfl
    rw [← hm]
    simp only [en, avg_def]
    refine csLin mean (fun u hr => mean_nonneg (f := u) hr) (f^2 : S).val
      ((M^2) • (g^2 : S) : S).val (w*(f*g) : S).val
      ?_ ?_ ?_
    · intro x
      change 0 ≤ ev x (f^2)
      rw [map_pow]
      exact sq_nonneg _
    · intro x
      change 0 ≤ ev x (M^2 • (g^2))
      rw [map_smul, smul_eq_mul, map_pow]
      positivity
    intro x
    change (ev x (w * (f*g)))^2 ≤ ev x (f^2) * ev x (M^2 • (g^2))
    simp only [map_mul, map_smul, smul_eq_mul, map_pow, mul_pow]
    calc
      _ ≤ M^2 * ((ev x f)^2 * (ev x g)^2) :=
        mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hw x) 2) (by positivity)
      _ = _ := by ring
  apply young_piece (div_nonneg ((en_nn _).trans hf) (by norm_num))
    (mul_nonneg (by positivity) ((en_nn _).trans hg))
  refine h.trans ?_
  rw [show 4 * (J / 64) * (16*M^2*Y) = J*(M^2*Y) by ring]
  exact mul_le_mul hf (mul_le_mul_of_nonneg_left hg (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (en_nn _)) ((en_nn _).trans hf)

/- ## Factoring the trace of the horizontal velocity gradient -/

def mx (e : Frame) (u : U) (i j : Idx) : S := D (e i) (u j)

def mix (e : Frame) (u v w : U) := ip w (adv e u v)

lemma mix_sum (e : Frame) (u v w : U) :
    mix e u v w = ∑ i, ∑ j, avg (u j * (D (e j) (v i) * w i)) := by
  simp only [mix, ip, adv, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

def term (m : Idx → Idx → S) (s i j k l : Idx) : S :=
  m s 2 * (m i j * m k l)

lemma term_bound {e : Frame} {u : U} {M : ℝ} (hw : ∀ x, |ev x (u 2)| ≤ M)
    (s i j k l : Idx) (hi : s ≠ 2 ∨ i ≠ 2) (hk : s ≠ 2 ∨ k ≠ 2) :
    |avg (term (mx e u) s i j k l)| ≤ hdiss e u / 32 + 32*M^2*diss e u := by
  unfold term mx
  rw [ibp, abs_neg, D_mul, mul_add, map_add]
  refine (abs_add_le _ _).trans ?_
  have h1 := bounded_factor hw (second_le e u s i j hi) (first_le e u k l)
  have h2 := bounded_factor hw (second_le e u s k l hk) (first_le e u i j)
  rw [mul_comm (D (e i) _) (D (e s) _)]
  exact (add_le_add h1 h2).trans (by linarith)

def block (m : Idx → Idx → S) (d : Idx) : S :=
  ∑ i, ∑ j, m d j * (m j i * m d i)

lemma mix_block (e : Frame) (u : U) (d : Idx) :
    mix e (partialV e d u) u (partialV e d u) = avg (block (mx e u) d) := by
  rw [mix_sum, block, map_sum]
  simp only [map_sum, mx, vec_app]

lemma div22 {e : Frame} {u : U} (hu : divU e u = 0) :
    mx e u 2 2 = -(mx e u 0 0 + mx e u 1 1) := by
  rw [divU, Fin.sum_univ_three] at hu
  exact eq_neg_of_add_eq_zero_right hu

/-- The purely horizontal two-by-two block has a trace factor. In the
remaining terms a derivative of the third component is already present. -/
lemma block_id (m : Idx → Idx → S) (h : m 2 2 = -(m 0 0 + m 1 1)) :
    block m 0 + block m 1 =
      -term m 2 0 0 0 0 - term m 2 0 1 0 1 - term m 2 1 0 1 0
        - term m 2 1 1 1 1 + term m 2 0 0 1 1 - term m 2 0 1 1 0
        + term m 0 2 0 0 0 + term m 0 2 1 0 1 + term m 0 2 2 0 2
        + term m 0 0 0 0 2 + term m 0 0 1 1 2 + term m 1 2 0 1 0
        + term m 1 2 1 1 1 + term m 1 2 2 1 2 + term m 1 1 0 0 2
        + term m 1 1 1 1 2 := by
  simp only [block, Fin.sum_univ_three, term, h]
  ring

def hLoss (e : Frame) (u : U) : ℝ :=
  mix e (partialV e 0 u) u (partialV e 0 u) +
  mix e (partialV e 1 u) u (partialV e 1 u)

lemma h_control {e : Frame} {u : U} {M : ℝ} (hu : divU e u = 0)
    (hw : ∀ x, |ev x (u 2)| ≤ M) :
    -2 * hLoss e u ≤ hdiss e u + 1024*M^2*diss e u := by
  rw [hLoss, mix_block, mix_block, ← map_add, block_id _ (div22 hu)]
  simp only [map_add, map_sub, map_neg]
  linarith only [
    ((abs_le.mp (term_bound (e := e) hw 2 0 0 0 0 (by decide) (by decide))).2),
    ((abs_le.mp (term_bound (e := e) hw 2 0 1 0 1 (by decide) (by decide))).2),
    ((abs_le.mp (term_bound (e := e) hw 2 1 0 1 0 (by decide) (by decide))).2),
    ((abs_le.mp (term_bound (e := e) hw 2 1 1 1 1 (by decide) (by decide))).2),
    ((abs_le.mp (term_bound (e := e) hw 2 0 0 1 1 (by decide) (by decide))).1),
    ((abs_le.mp (term_bound (e := e) hw 2 0 1 1 0 (by decide) (by decide))).2),
    ((abs_le.mp (term_bound (e := e) hw 0 2 0 0 0 (by decide) (by decide))).1),
    ((abs_le.mp (term_bound (e := e) hw 0 2 1 0 1 (by decide) (by decide))).1),
    ((abs_le.mp (term_bound (e := e) hw 0 2 2 0 2 (by decide) (by decide))).1),
    ((abs_le.mp (term_bound (e := e) hw 0 0 0 0 2 (by decide) (by decide))).1),
    ((abs_le.mp (term_bound (e := e) hw 0 0 1 1 2 (by decide) (by decide))).1),
    ((abs_le.mp (term_bound (e := e) hw 1 2 0 1 0 (by decide) (by decide))).1),
    ((abs_le.mp (term_bound (e := e) hw 1 2 1 1 1 (by decide) (by decide))).1),
    ((abs_le.mp (term_bound (e := e) hw 1 2 2 1 2 (by decide) (by decide))).1),
    ((abs_le.mp (term_bound (e := e) hw 1 1 0 0 2 (by decide) (by decide))).1),
    ((abs_le.mp (term_bound (e := e) hw 1 1 1 1 2 (by decide) (by decide))).1)]

/- ## Ordered spatial derivative energies -/

/-- Sum of the squared L² norms of all ordered derivatives. -/
def level (e : Frame) : ℕ → U → ℝ
  | 0, u => energy u
  | k+1, u => ∑ i, level e k (partialV e i u)

lemma level_zero (e : Frame) (u : U) : level e 0 u = energy u := rfl

lemma level_one (e : Frame) (u : U) : level e 1 u = diss e u := rfl

lemma lvl_nn (e : Frame) (k : ℕ) (u : U) : 0 ≤ level e k u := by
  induction k generalizing u with
  | zero => exact energy_nn u
  | succ k h => exact Finset.sum_nonneg fun i _ => h (partialV e i u)

lemma step_le (e : Frame) (n : ℕ) (u : U) (i : Idx) :
    level e n (partialV e i u) ≤ level e (n+1) u :=
  pick3 (fun k => lvl_nn e n (partialV e k u)) i

def pair (e : Frame) (M X : ℝ) (v : U) : Prop := energy v ≤ M ∧ diss e v ≤ X

def nextPair (e : Frame) (M X : ℝ) (v : U) : Prop := ∀ i, pair e M X (partialV e i v)

lemma pair_h {e : Frame} {u : U} {M : ℝ} (h : horiz e u ≤ M)
    (i : Idx) (hi : i ≠ 2) : pair e M (hdiss e u) (partialV e i u) :=
  ⟨(pickH hi e u).trans h, pickJ hi e u⟩

lemma pair₁ (e : Frame) (u : U) (i : Idx) :
    pair e (level e 1 u) (level e 2 u) (partialV e i u) :=
  ⟨step_le e 0 u i, step_le e 1 u i⟩

lemma pair₂ (e : Frame) (u : U) (i j : Idx) :
    pair e (level e 2 u) (level e 3 u) (partialV e j (partialV e i u)) :=
  ⟨(step_le e 0 _ j).trans (step_le e 1 u i), (step_le e 1 _ j).trans (step_le e 2 u i)⟩

lemma pair₃ (e : Frame) (u : U) (i j k : Idx) :
    pair e (level e 3 u) (level e 4 u) (partialV e k (partialV e j (partialV e i u))) :=
  ⟨(step_le e 0 _ k).trans ((step_le e 1 _ j).trans (step_le e 2 u i)),
    (step_le e 1 _ k).trans ((step_le e 2 _ j).trans (step_le e 3 u i))⟩

lemma pair.weaken {e : Frame} {u : U} {M X M' X' : ℝ} (h : pair e M X u)
    (hm : M ≤ M') (hx : X ≤ X') : pair e M' X' u :=
  ⟨h.1.trans hm, h.2.trans hx⟩

def budget (M X Y Z ε : ℝ) := cost M ε * (1+X)*Y + ε*Z

lemma budget_nn {M X Y Z ε : ℝ}
    (hm : 0 ≤ M) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hε : 0 < ε) :
    0 ≤ budget M X Y Z ε := by
  have := cost_pos hm hε
  unfold budget
  positivity

lemma pair.triple {e : Frame} {u v w : U} {M X Y Z ε : ℝ}
    (hu : pair e M X u) (hv : pair e Y Z v) (hw : pair e Y Z w) (hε : 0 < ε)
    (i j k : Idx) :
    |avg (u i * (v j * w k))| ≤ budget M X Y Z ε := by
  rw [← mul_assoc]
  exact tri e _ _ _ hε ((en_le _ _).trans hu.1) ((grad_le _ _ _).trans hu.2)
    ((en_le _ _).trans hv.1) ((grad_le _ _ _).trans hv.2)
    ((en_le _ _).trans hw.1) ((grad_le _ _ _).trans hw.2)

lemma sum3 {f : Idx → ℝ} {B : ℝ} (h : ∀ i, |f i| ≤ B) :
    |∑ i, f i| ≤ 3*B := by
  have a := (Finset.abs_sum_le_sum_abs f Finset.univ).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))
  simpa [Idx] using a

lemma mixed_left {e : Frame} {u v w : U} {M X Y Z ε : ℝ} (hε : 0 < ε)
    (hu : pair e M X u) (hv : nextPair e Y Z v) (hw : pair e Y Z w) :
    |mix e u v w| ≤ 9 * budget M X Y Z ε := by
  rw [mix_sum]
  refine (sum3 (B := 3 * budget M X Y Z ε) (fun i => sum3 fun j => ?_)).trans (le_of_eq (by ring))
  exact hu.triple (hv j) hw hε j i i

lemma mixed_right {e : Frame} {u v w : U} {M X Y Z ε : ℝ} (hε : 0 < ε)
    (hu : pair e Y Z u) (hv : nextPair e M X v) (hw : pair e Y Z w) :
    |mix e u v w| ≤ 9 * budget M X Y Z ε := by
  rw [mix_sum]
  refine (sum3 (B := 3 * budget M X Y Z ε) (fun i => sum3 fun j => ?_)).trans (le_of_eq (by ring))
  rw [mul_left_comm]
  exact (hv j).triple hu hw hε i j i

/- ## Differentiating the equation through order three -/

/-- A stationary expression for the time derivative, with transport
velocity u, unknown w, pressure p and a commutator r. -/
def flow (e : Frame) (u w : U) (p : S) (r : U) : U :=
  lapU e w - gradU e p - adv e u w - r

lemma flow_ip {e : Frame} {u w : U} (hu : divU e u = 0)
    (hw : divU e w = 0) (p : S) (r : U) :
    ip w (flow e u w p r) = -diss e w - ip w r := by
  rw [flow, ip_sub, ip_sub, ip_sub, ip_lap, ip_grad _ _ _ hw, ip_adv _ _ _ hu,
    sub_zero, sub_zero]

lemma flow_der (e : Frame) (u w : U) (p : S) (r : U) (i : Idx) :
    partialV e i (flow e u w p r) =
      flow e u (partialV e i w) (D (e i) p)
        (adv e (partialV e i u) w + partialV e i r) := by
  simp only [flow, map_sub, deriv_lap, deriv_grad, deriv_adv]
  abel

def r₁ (e : Frame) (u : U) (i : Idx) : U := adv e (partialV e i u) u
def r₂ (e : Frame) (u : U) (i j : Idx) : U :=
  adv e (partialV e j u) (partialV e i u) + partialV e j (r₁ e u i)
def r₃ (e : Frame) (u : U) (i j k : Idx) : U :=
  adv e (partialV e k u) (partialV e j (partialV e i u)) + partialV e k (r₂ e u i j)

lemma rate₀ {e : Frame} {u : U} (hu : divU e u = 0) (p : S) :
    ip u (flow e u u p 0) = -diss e u := by
  rw [flow_ip hu hu, ip_zero, sub_zero]

lemma rate₁ {e : Frame} {u : U} (hu : divU e u = 0) (p : S) (i : Idx) :
    ip (partialV e i u) (partialV e i (flow e u u p 0)) =
      -diss e (partialV e i u) - ip (partialV e i u) (r₁ e u i) := by
  rw [flow_der, map_zero, add_zero, flow_ip hu (deriv_div _ _ hu _)]
  rfl

lemma rate₂ {e : Frame} {u : U} (hu : divU e u = 0) (p : S) (i j : Idx) :
    ip (partialV e j (partialV e i u)) (partialV e j (partialV e i (flow e u u p 0))) =
      -diss e (partialV e j (partialV e i u)) -
      ip (partialV e j (partialV e i u)) (r₂ e u i j) := by
  rw [flow_der, map_zero, add_zero, flow_der,
    flow_ip hu (deriv_div _ _ (deriv_div _ _ hu i) j)]
  rfl

lemma rate₃ {e : Frame} {u : U} (hu : divU e u = 0) (p : S) (i j k : Idx) :
    ip (partialV e k (partialV e j (partialV e i u)))
       (partialV e k (partialV e j (partialV e i (flow e u u p 0)))) =
      -diss e (partialV e k (partialV e j (partialV e i u))) -
      ip (partialV e k (partialV e j (partialV e i u))) (r₃ e u i j k) := by
  rw [flow_der, map_zero, add_zero, flow_der, flow_der,
    flow_ip hu (deriv_div _ _ (deriv_div _ _ (deriv_div _ _ hu i) j) k)]
  rfl

def rate (e : Frame) : ℕ → U → U → ℝ
  | 0, u, v => 2 * ip u v
  | n+1, u, v => ∑ i, rate e n (partialV e i u) (partialV e i v)

def hRate (e : Frame) (u v : U) :=
  2 * ip (partialV e 0 u) (partialV e 0 v) + 2 * ip (partialV e 1 u) (partialV e 1 v)

lemma hRate_le {e : Frame} {u : U} {M : ℝ} (hu : divU e u = 0) (p : S)
    (hw : ∀ x, |ev x (u 2)| ≤ M) :
    hRate e u (flow e u u p 0) + hdiss e u ≤ 1024*M^2*diss e u := by
  have h := h_control hu hw
  rw [hLoss, mix, mix] at h
  rw [hRate, rate₁ hu, rate₁ hu, r₁, r₁]
  unfold hdiss at *
  linarith only [h]

/- ## Controlling all first derivatives by the horizontal estimate -/

lemma first_mix {e : Frame} {u : U} {M ε : ℝ}
    (hu : divU e u = 0) (hM : horiz e u ≤ M) (hε : 0 < ε)
    (k i j : Idx) :
    |avg (mx e u k j * (mx e u j i * mx e u k i))| ≤
    2 * budget M (hdiss e u) (level e 1 u) (level e 2 u) ε := by
  have h0 := budget_nn ((h_nn _ _).trans hM) (j_nn e u)
    (lvl_nn e 1 u) (lvl_nn e 2 u) hε
  by_cases hk : k = 2
  · subst k
    by_cases hj : j = 2
    · subst j
      rw [div22 hu, show ∀ a b c : S, -(a+b)*c = -(a*c + b*c) from fun a b c => by ring, map_neg, map_add, abs_neg, two_mul]
      exact (abs_add_le _ _).trans (add_le_add
        ((pair_h hM 0 (by decide)).triple (pair₁ e u 2) (pair₁ e u 2) hε 0 i i)
        ((pair_h hM 1 (by decide)).triple (pair₁ e u 2) (pair₁ e u 2) hε 1 i i))
    · rw [mul_left_comm]
      exact ((pair_h hM j hj).triple (pair₁ e u 2) (pair₁ e u 2) hε i j i).trans
        (by linarith only [h0])
  · exact ((pair_h hM k hk).triple (pair₁ e u j) (pair₁ e u k) hε j i i).trans
      (by linarith only [h0])

lemma loss₁ {e : Frame} {u : U} {M ε : ℝ}
    (hu : divU e u = 0) (hM : horiz e u ≤ M) (hε : 0 < ε) (k : Idx) :
    |ip (partialV e k u) (r₁ e u k)| ≤
    18 * budget M (hdiss e u) (level e 1 u) (level e 2 u) ε := by
  rw [r₁, ← mix, mix_sum]
  exact (sum3 (fun i => sum3 (fun j => first_mix hu hM hε k i j))).trans (le_of_eq (by ring))

lemma rateFirst {e : Frame} {u : U} {M : ℝ}
    (hu : divU e u = 0) (hM : horiz e u ≤ M) (p : S) :
    rate e 1 u (flow e u u p 0) + level e 2 u ≤
    108 * cost M (1/108) * (1+hdiss e u) * level e 1 u := by
  have h := sum3 (fun i => loss₁ hu hM (show (0:ℝ) < 1/108 by norm_num) i)
  have he : rate e 1 u (flow e u u p 0) =
      2 * (-level e 2 u - ∑ i, ip (partialV e i u) (r₁ e u i)) := by
    rw [rate]
    simp only [rate, rate₁ hu, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    rfl
  rw [he]
  unfold budget at h
  linarith only [(abs_le.mp h).1]

/- ## Estimates for the second and third derivatives -/

lemma loss₂ {e : Frame} {u : U} {M ε : ℝ} (hM : level e 1 u ≤ M)
    (hε : 0 < ε) (i j : Idx) :
    |ip (partialV e j (partialV e i u)) (r₂ e u i j)| ≤
    27 * budget M (level e 2 u) (level e 2 u) (level e 3 u) ε := by
  have ha (l : Idx) := (pair₁ e u l).weaken hM le_rfl
  have hb (k : Idx) : nextPair e (level e 2 u) (level e 3 u) (partialV e k u) := pair₂ e u k
  have h0 : nextPair e M (level e 2 u) u := ha
  have hx := pair₂ e u i j
  rw [r₂, r₁, deriv_adv, ip_add, ip_add]
  exact (abs_add_le _ _).trans ((add_le_add
    (mixed_left hε (ha j) (hb i) hx)
    ((abs_add_le _ _).trans (add_le_add (mixed_right hε hx h0 hx)
      (mixed_left hε (ha i) (hb j) hx)))).trans (le_of_eq (by ring)))

lemma rateSecond {e : Frame} {u : U} {M : ℝ}
    (hu : divU e u = 0) (hM : level e 1 u ≤ M) (p : S) :
    rate e 2 u (flow e u u p 0) + level e 3 u ≤
    486 * cost M (1/486) * (1+level e 2 u) * level e 2 u := by
  have h := sum3 (fun i => sum3 fun j => loss₂ hM (show (0:ℝ) < 1/486 by norm_num) i j)
  have he : rate e 2 u (flow e u u p 0) = 2 * (-level e 3 u -
      ∑ i, ∑ j, ip (partialV e j (partialV e i u)) (r₂ e u i j)) := by
    simp only [rate, rate₂ hu, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    rfl
  rw [he]
  unfold budget at h
  linarith only [(abs_le.mp h).1]

lemma loss₃ {e : Frame} {u : U} {M ε : ℝ} (hm1 : level e 1 u ≤ M) (hm2 : level e 2 u ≤ M)
    (hε : 0 < ε) (i j k : Idx) :
    |ip (partialV e k (partialV e j (partialV e i u))) (r₃ e u i j k)| ≤
    63 * budget M (level e 2 u + level e 3 u)
      (M + level e 3 u) (level e 3 u + level e 4 u) ε := by
  have hx := lvl_nn e 2 u
  have hy := lvl_nn e 3 u
  have hz := lvl_nn e 4 u
  have hm := hx.trans hm2
  let X := level e 2 u + level e 3 u
  let Y := M + level e 3 u
  let Z := level e 3 u + level e 4 u
  have a (l : Idx) : pair e M X (partialV e l u) :=
    (pair₁ e u l).weaken hm1 (le_add_of_nonneg_right hy)
  have b (l s : Idx) : pair e M X (partialV e s (partialV e l u)) :=
    (pair₂ e u l s).weaken hm2 (le_add_of_nonneg_left hx)
  have c (l s : Idx) : pair e Y Z (partialV e s (partialV e l u)) :=
    (pair₂ e u l s).weaken (hm2.trans (le_add_of_nonneg_right hy)) (le_add_of_nonneg_right hz)
  have d (l s r : Idx) : pair e Y Z (partialV e r (partialV e s (partialV e l u))) :=
    (pair₃ e u l s r).weaken (le_add_of_nonneg_left hm) (le_add_of_nonneg_left hy)
  have a0 : nextPair e M X u := a
  have c0 (l : Idx) : nextPair e Y Z (partialV e l u) := c l
  have d0 (l s : Idx) : nextPair e Y Z (partialV e s (partialV e l u)) := d l s
  have h := d i j k
  simp only [r₃, r₂, r₁, map_add, deriv_adv, ip_add]
  have h₁ := mixed_left hε (a k) (d0 i j) h
  have h₂ := mixed_left hε (b j k) (c0 i) h
  have h₃ := mixed_left hε (a j) (d0 i k) h
  have h₄ := mixed_right hε (d i j k) a0 h
  have h₅ := mixed_left hε (b i j) (c0 k) h
  have h₆ := mixed_left hε (b i k) (c0 j) h
  have h₇ := mixed_left hε (a i) (d0 j k) h
  exact (abs_add_le _ _).trans ((add_le_add h₁
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add h₂ h₃))
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add h₄ h₅))
        ((abs_add_le _ _).trans (add_le_add h₆ h₇))))))).trans (le_of_eq (by ring)))

lemma rateThird {e : Frame} {u : U} {M : ℝ} (hu : divU e u = 0)
    (hm1 : level e 1 u ≤ M) (hm2 : level e 2 u ≤ M) (p : S) :
    rate e 3 u (flow e u u p 0) + level e 4 u ≤
    3402 * cost M (1/3402) * (1 + level e 2 u + level e 3 u) * (M + level e 3 u)
      + level e 3 u := by
  have h := sum3 (fun i => sum3 fun j => sum3 fun k =>
    loss₃ hm1 hm2 (show (0:ℝ) < 1/3402 by norm_num) i j k)
  have he : rate e 3 u (flow e u u p 0) = 2 * (-level e 4 u -
      ∑ i, ∑ j, ∑ k, ip (partialV e k (partialV e j (partialV e i u))) (r₃ e u i j k)) := by
    simp only [rate, rate₃ hu, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    rfl
  rw [he]
  unfold budget at h
  linarith only [(abs_le.mp h).1]

/- ## Integrating factors for successive energy inequalities -/

/-- Work away from the initial endpoint, where the time derivative in
the original equations is a one-sided derivative. -/
def late (T : ℝ) := Set.Ico (T/2) T
/-- A nonnegative majorant of Y whose derivative is at most -Z. -/
def DissipativeBound (T : ℝ) (Y Z : ℝ → ℝ) : Prop :=
  ∃ W : ℝ → ℝ, ∀ t ∈ late T, 0 ≤ W t ∧ Y t ≤ W t ∧
    ∃ r : ℝ, HasDerivAt W r t ∧ r + Z t ≤ 0

lemma DissipativeBound.bound {T : ℝ} {Y Z : ℝ → ℝ} (h : DissipativeBound T Y Z) (hT : 0 < T)
    (hz : ∀ t, 0 ≤ Z t) : ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ late T, Y t ≤ M := by
  obtain ⟨W, hw⟩ := h
  have hd : ∀ t ∈ late T, DifferentiableAt ℝ W t := by
    intro t ht
    obtain ⟨r, hr, _⟩ := (hw t ht).2.2
    exact hr.differentiableAt
  have hn : AntitoneOn W (late T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableWithinAt) ?_
    intro t ht
    obtain ⟨r, hr, hrz⟩ := (hw t (interior_subset ht)).2.2
    rw [hr.deriv]
    linarith only [hrz, hz t]
  refine ⟨max 1 (W (T/2)), le_max_left _ _, fun t ht => ?_⟩
  have h0 : T/2 ∈ late T := ⟨le_rfl, by linarith⟩
  exact (hw t ht).2.1.trans ((hn h0 ht ht.1).trans (le_max_right _ _))

lemma cascade_real {a y d w q z c : ℝ}
    (hc : 0 ≤ c) (hy : 0 ≤ y) (hd : 0 ≤ d) (hq : 1 ≤ q)
    (hw : w + z ≤ 0) (ha : a + d ≤ c*(1+z)*(1+y)) :
    a*q + (1+y)*(q*(c*(-1+w))) + d ≤ 0 := by
  have h₁ := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ c*(1+y) by positivity) hw
  have h₂ : a + (1+y)*(c*(-1+w)) + d ≤ 0 := by linarith only [ha,h₁]
  have h₃ := mul_nonneg (sub_nonneg.mpr hq) hd
  have h₄ := mul_nonpos_of_nonneg_of_nonpos (le_trans zero_le_one hq) h₂
  linarith only [h₃,h₄]

/-- A preceding dissipative estimate supplies an integrating factor for
the next one, keeping its dissipation with coefficient at least one. -/
lemma DissipativeBound.step {T c : ℝ} {X Z Y W : ℝ → ℝ} (h : DissipativeBound T X Z) (hc : 0 ≤ c)
    (hy : ∀ t, 0 ≤ Y t) (hw : ∀ t, 0 ≤ W t)
    (he : ∀ t ∈ late T, ∃ r, HasDerivAt Y r t ∧ r + W t ≤ c*(1+Z t)*(1+Y t)) :
    DissipativeBound T Y W := by
  obtain ⟨F,hF⟩ := h
  let g := fun t : ℝ => Real.exp (c * (T - t + F t))
  refine ⟨fun t => (1+Y t)*g t, ?_⟩
  intro t ht
  obtain ⟨hf, _, r, hr, hrz⟩ := hF t ht
  obtain ⟨a, ha, haw⟩ := he t ht
  have hg : 1 ≤ g t :=
    Real.one_le_exp_iff.mpr (mul_nonneg hc (add_nonneg (sub_nonneg.mpr ht.2.le) hf))
  have dg : HasDerivAt g (g t * (c * (-1+r))) t := by
    have hb : HasDerivAt (fun s => T - s + F s) (-1+r) t := by
      simpa using! ((hasDerivAt_id' t).const_sub T).add hr
    exact (hb.const_mul c).exp
  have hpos := hy t
  refine ⟨mul_nonneg (by linarith) (zero_le_one.trans hg), ?_, _,
    (ha.const_add 1).mul dg, cascade_real hc hpos (hw t) hg hrz haw⟩
  exact (show Y t ≤ 1 + Y t by linarith).trans
    (le_mul_of_one_le_right (by linarith) hg)

/- ## Combining the energy inequalities on the final half-interval -/

section

/-- Instantaneous identities needed for the time argument. -/
structure Dynamics (e : Frame) (u : ℝ → U) (p : ℝ → S) (T : ℝ) : Prop where
  div : ∀ t ∈ late T, divU e (u t) = 0
  enDer : ∀ t ∈ late T, ∀ n : ℕ, HasDerivAt (fun s => level e n (u s))
    (rate e n (u t) (flow e (u t) (u t) (p t) 0)) t
  hDer : ∀ t ∈ late T, HasDerivAt (fun s => horiz e (u s))
    (hRate e (u t) (flow e (u t) (u t) (p t) 0)) t

variable {e : Frame} {u : ℝ → U} {p : ℝ → S} {T : ℝ}

lemma Dynamics.basic (a : Dynamics e u p T) :
    DissipativeBound T (fun t => energy (u t)) (fun t => level e 1 (u t)) := by
  refine ⟨fun t => energy (u t), fun t ht =>
    ⟨energy_nn _, le_rfl, _, a.enDer t ht 0, ?_⟩⟩
  simp only [rate, rate₀ (a.div t ht), level_one]
  linarith only [diss_nn e (u t)]

lemma Dynamics.plane (a : Dynamics e u p T) {M : ℝ}
    (h : ∀ t ∈ late T, ∀ x, |ev x (u t 2)| ≤ M) :
    DissipativeBound T (fun t => horiz e (u t)) (fun t => hdiss e (u t)) := by
  let c := 1024*M^2
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨fun t => horiz e (u t) + c * energy (u t), fun t ht => ?_⟩
  have hy := mul_nonneg hc (energy_nn (u t))
  refine ⟨add_nonneg (h_nn _ _) hy, le_add_of_nonneg_right hy, _,
    (a.hDer t ht).add ((a.enDer t ht 0).const_mul c), ?_⟩
  rw [rate, rate₀ (a.div t ht)]
  unfold c
  linarith only [hRate_le (a.div t ht) (p t) (h t ht),
    show 0 ≤ 1024*M^2*diss e (u t) by exact mul_nonneg hc (diss_nn _ _)]

lemma Dynamics.first (a : Dynamics e u p T) (hT : 0 < T)
    (b : DissipativeBound T (fun t => horiz e (u t)) (fun t => hdiss e (u t))) :
    DissipativeBound T (fun t => level e 1 (u t)) (fun t => level e 2 (u t)) := by
  obtain ⟨M,hm,h⟩ := b.bound hT (fun _ => j_nn e _)
  have hc := cost_pos (zero_le_one.trans hm) (show (0:ℝ) < 1/108 by norm_num)
  refine b.step (c := 108*cost M (1/108)) (by positivity)
    (fun _ => lvl_nn _ _ _) (fun _ => lvl_nn _ _ _) ?_
  intro t ht
  exact ⟨_, a.enDer t ht 1, (rateFirst (a.div t ht) (h t ht) (p t)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (mul_nonneg (by positivity) (add_nonneg zero_le_one (j_nn _ _))))⟩

lemma Dynamics.second (a : Dynamics e u p T) (hT : 0 < T)
    (b : DissipativeBound T (fun t => level e 1 (u t)) (fun t => level e 2 (u t))) :
    DissipativeBound T (fun t => level e 2 (u t)) (fun t => level e 3 (u t)) := by
  obtain ⟨M,hm,h⟩ := b.bound hT (fun _ => lvl_nn _ _ _)
  have hc := cost_pos (zero_le_one.trans hm) (show (0:ℝ) < 1/486 by norm_num)
  refine b.step (c := 486*cost M (1/486)) (by positivity)
    (fun _ => lvl_nn _ _ _) (fun _ => lvl_nn _ _ _) ?_
  intro t ht
  exact ⟨_, a.enDer t ht 2, (rateSecond (a.div t ht) (h t ht) (p t)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (mul_nonneg (by positivity) (add_nonneg zero_le_one (lvl_nn _ _ _))))⟩

lemma third_real {M X Y c : ℝ} (hm : 1 ≤ M) (hx : X ≤ M)
    (h0 : 0 ≤ Y) (hc : 0 ≤ c) :
    c*(1+X+Y)*(M+Y)+Y ≤ (c*(1+M)*M+1)*(1+Y)*(1+Y) := by
  have hM : 0 ≤ M := zero_le_one.trans hm
  have h1 : 1+X+Y ≤ (1+M)*(1+Y) := by nlinarith only [hx, mul_nonneg hM h0]
  have h2 : M+Y ≤ M*(1+Y) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hm) h0]
  have h3 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hc) h2 (by positivity) (by positivity)
  linarith only [h3, h0, sq_nonneg Y]

lemma Dynamics.third (a : Dynamics e u p T) (hT : 0 < T)
    (b₁ : DissipativeBound T (fun t => level e 1 (u t)) (fun t => level e 2 (u t)))
    (b₂ : DissipativeBound T (fun t => level e 2 (u t)) (fun t => level e 3 (u t))) :
    DissipativeBound T (fun t => level e 3 (u t)) (fun t => level e 4 (u t)) := by
  obtain ⟨A,ha,h₁⟩ := b₁.bound hT (fun _ => lvl_nn _ _ _)
  obtain ⟨B,_,h₂⟩ := b₂.bound hT (fun _ => lvl_nn _ _ _)
  let M := max A B
  have hm : 1 ≤ M := ha.trans (le_max_left _ _)
  have hm0 := zero_le_one.trans hm
  let c := 3402*cost M (1/3402)
  have hc : 0 ≤ c := mul_nonneg (by norm_num)
    (cost_pos hm0 (by norm_num)).le
  refine b₂.step (c := c*(1+M)*M+1) (by positivity)
    (fun _ => lvl_nn _ _ _) (fun _ => lvl_nn _ _ _) ?_
  intro t ht
  have hA : level e 1 (u t) ≤ M := (h₁ t ht).trans (le_max_left _ _)
  have hB : level e 2 (u t) ≤ M := (h₂ t ht).trans (le_max_right _ _)
  exact ⟨_, a.enDer t ht 3, (rateThird (a.div t ht) hA hB (p t)).trans
    (third_real hm hB (lvl_nn _ _ _) hc)⟩

end

/- ## From three derivatives in mean square to a pointwise bound -/

def row (i : Idx) (x : V) : S →ₗ[ℝ] ℝ where
  toFun f := P i f.val x
  map_add' f g := by change P i (f.val + g.val) x = _; rw [map_add]; rfl
  map_smul' r f := by change P i (r • f.val) x = _; rw [map_smul]; rfl

lemma row_def (i : Idx) (x : V) (f : S) : row i x f = P i f.val x := rfl

lemma dir_le_pt (e : Frame) (i : Idx) (x : V) (f : S) :
    (ev x (D (ax i) f))^2 ≤ ∑ j, (ev x (D (e j) f))^2 := by
  rw [D_expand e (ax i) f]
  simp only [map_sum, map_smul, smul_eq_mul]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k => ⟪e k, ax i⟫_ℝ) (fun k => ev x (D (e k) f))
  rwa [e.sum_sq_inner_right, show ‖ax i‖ = 1 by simp [ax], one_pow, one_mul] at h

lemma ptYoung (a b : ℝ) : a^2 + 2*|a*b| ≤ 2*a^2 + b^2 := by
  rcases le_total 0 (a*b) with hp|hn
  · rw [abs_of_nonneg hp]; linarith only [sq_nonneg (a-b)]
  · rw [abs_of_nonpos hn]; linarith only [sq_nonneg (a+b)]

lemma row_sq (e : Frame) (i : Idx) (x : V) (f : S) :
    ev x (f^2) ≤ row i x ((2:ℝ) • f^2 + ∑ j, (D (e j) f)^2) := by
  rw [map_pow, row_def]
  refine (slice_bound i f x).trans (P_mono i ?_ _)
  intro y
  rw [upper_eq]
  change (ev y f)^2 + 2 * |ev y f * ev y (D (ax i) f)| ≤
    ev y ((2:ℝ) • f^2 + ∑ j, (D (e j) f)^2)
  simp only [map_add, map_smul, map_pow, map_sum, smul_eq_mul]
  exact (ptYoung _ _).trans (add_le_add le_rfl (dir_le_pt e i y f))

def major (e : Frame) : ℕ → U → S
  | 0, u => ∑ j, u j ^ 2
  | n+1, u => (2:ℝ) • major e n u + ∑ j, major e n (partialV e j u)

lemma major_step (e : Frame) (n : ℕ) (u : U) (i : Idx) (x : V) :
    ev x (major e n u) ≤ row i x (major e (n+1) u) := by
  induction n generalizing u with
  | zero =>
    simp only [major, map_sum, map_add, map_smul, vec_app, smul_eq_mul]
    have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => row_sq e i x (u j)
    simp only [map_add, map_smul, map_sum, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at h
    rw [Finset.sum_comm (f := fun j k => row i x (D (e k) (u j) ^ 2))] at h
    exact h
  | succ n ih =>
    conv_lhs => rw [major]
    conv_rhs => rw [major]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih u) (by norm_num))
      (Finset.sum_le_sum fun j _ => ih (partialV e j u))

lemma major_bound (e : Frame) (n : ℕ) (u : U) {M : ℝ}
    (h : ∀ k ≤ n, level e k u ≤ M) : avg (major e n u) ≤ 5^n*M := by
  induction n generalizing u with
  | zero =>
    rw [major, map_sum, pow_zero, one_mul]
    exact h 0 le_rfl
  | succ n ih =>
    rw [major, map_add, map_smul, smul_eq_mul, map_sum]
    have hu := ih u (fun k hk => h k (Nat.le_succ_of_le hk))
    have hv (j : Idx) : avg (major e n (partialV e j u)) ≤ 5^n*M :=
      ih _ (fun k hk => (step_le e k u j).trans (h _ (Nat.succ_le_succ hk)))
    have ht := Finset.sum_le_sum (s := Finset.univ) fun j _ => hv j
    simp [Idx] at ht
    rw [pow_succ]
    linarith only [hu,ht]

lemma vel_sq (e : Frame) (u : U) (x : V) {M : ℝ} (h : ∀ k ≤ 3, level e k u ≤ M) :
    ∑ j, (ev x (u j))^2 ≤ 5^3 * M := by
  have h0 : (major e 0 u).val x ≤ P 2 (major e 1 u).val x := major_step e 0 u 2 x
  have h1 : ∀ y, (major e 1 u).val y ≤ P 1 (major e 2 u).val y := major_step e 1 u 1
  have h2 : ∀ y, (major e 2 u).val y ≤ P 0 (major e 3 u).val y := major_step e 2 u 0
  have he : ∑ j, (ev x (u j))^2 = ev x (major e 0 u) := by
    simp only [major, map_sum, map_pow]
  rw [he]
  exact h0.trans ((P_mono 2 h1 x).trans ((P_mono 2 (P_mono 1 h2) x).trans
    ((P_const (major e 3 u) x).le.trans (major_bound e 3 u h))))

/- ## Commuting space and time derivatives inside the open time interval -/

section

abbrev ST := V × ℝ
def strip (T : ℝ) : Set ST := Set.univ ×ˢ Set.Ioo 0 T
def asFun (f : ℝ → S) (z : ST) : ℝ := ev z.1 (f z.2)
def along (F : ST → ℝ) (v z : ST) := fderiv ℝ F z v

lemma strip_nhds {T : ℝ} {z : ST} (h : z ∈ strip T) : strip T ∈ 𝓝 z :=
  (isOpen_univ.prod isOpen_Ioo).mem_nhds h

lemma spacetime_der {F : ST → ℝ} {x : V} {t : ℝ}
    (h : DifferentiableAt ℝ F (x,t)) :
    HasDerivAt (fun s => F (x,s)) (along F (0,1) (x,t)) t := by
  exact h.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))

lemma space_der {F : ST → ℝ} {x : V} {t : ℝ}
    (h : DifferentiableAt ℝ F (x,t)) (v : V) :
    fderiv ℝ (fun y => F (y,t)) x v = along F (v,0) (x,t) := by
  have hf := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
  change fderiv ℝ (F ∘ (fun y : V => (id y,t))) x v = _
  rw [(h.hasFDerivAt.comp x hf).fderiv]
  rfl

lemma along_smooth {F : ST → ℝ} {z : ST} (h : ContDiffAt ℝ ∞ F z) (a : ST) :
    ContDiffAt ℝ ∞ (along F a) z :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma along_symm {F : ST → ℝ} {z : ST} (h : ContDiffAt ℝ ∞ F z) (a b : ST) :
    along (along F a) b z = along (along F b) a z := by
  have H (d c : ST) : along (along F d) c z = fderiv ℝ (fderiv ℝ F) z c d := by
    unfold along
    rw [fderiv_clm_apply ((h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
      (differentiableAt_const d)]
    simp
  rw [H, H]
  exact ((contDiffAt_infty.1 h 2).isSymmSndFDerivAt (by simp)).eq b a

structure Evolves (T : ℝ) (f g : ℝ → S) : Prop where
  smooth : ∀ z ∈ strip T, ContDiffAt ℝ ∞ (asFun f) z
  time : ∀ z ∈ strip T, asFun g z = along (asFun f) (0,1) z

variable {T : ℝ} {f g : ℝ → S}

lemma Evolves.space (h : Evolves T f g) (v : V) (z : ST) (hz : z ∈ strip T) :
    asFun (fun t => D v (f t)) z = along (asFun f) (v,0) z :=
  space_der ((h.smooth z hz).differentiableAt (by simp)) v

lemma Evolves.spatial (h : Evolves T f g) (v : V) :
    Evolves T (fun t => D v (f t)) (fun t => D v (g t)) := by
  have hs (z : ST) (hz : z ∈ strip T) :
      asFun (fun t => D v (f t)) =ᶠ[𝓝 z] along (asFun f) (v,0) :=
    Filter.eventuallyEq_of_mem (strip_nhds hz) (h.space v)
  constructor
  · intro z hz
    exact (along_smooth (h.smooth z hz) _).congr_of_eventuallyEq (hs z hz)
  · intro z hz
    have ht : asFun g =ᶠ[𝓝 z] along (asFun f) (0,1) :=
      Filter.eventuallyEq_of_mem (strip_nhds hz) h.time
    have hg := (along_smooth (h.smooth z hz) (0,1)).congr_of_eventuallyEq ht
    calc
      _ = along (asFun g) (v,0) z := space_der (hg.differentiableAt (by simp)) v
      _ = along (along (asFun f) (0,1)) (v,0) z := by
        exact congrArg (fun L : ST →L[ℝ] ℝ => L (v,0)) (ht.fderiv_eq)
      _ = along (along (asFun f) (v,0)) (0,1) z := along_symm (h.smooth z hz) _ _
      _ = _ := congrArg (fun L : ST →L[ℝ] ℝ => L (0,1)) (hs z hz).fderiv_eq.symm

lemma Evolves.hasDeriv (h : Evolves T f g) (x : V) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => ev x (f s)) (ev x (g t)) t := by
  have hz : (x,t) ∈ strip T := ⟨mem_univ _,ht⟩
  change HasDerivAt (fun s => asFun f (x,s)) (asFun g (x,t)) t
  rw [h.time _ hz]
  exact spacetime_der ((h.smooth _ hz).differentiableAt (by simp))

lemma Evolves.ctime (h : Evolves T f g) : ContinuousOn (asFun g) (strip T) := by
  apply ContinuousOn.congr (f := along (asFun f) (0,1)) _ h.time
  intro z hz
  exact (along_smooth (h.smooth _ hz) _).continuousAt.continuousWithinAt

end

/- ## Differentiating the average on a compact cell -/

abbrev CubePt := ℝ × ℝ × ℝ

def edge : Set ℝ := Set.Icc 0 1
def box3 : Set CubePt := edge ×ˢ (edge ×ˢ edge)
abbrev productVol : Measure CubePt :=
  (volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))
def param (a : CubePt) : V :=
  0 + a.1 • ax 2 + a.2.1 • ax 1 + a.2.2 • ax 0

lemma param_cont : Continuous param := by unfold param; fun_prop
lemma box_compact : IsCompact box3 := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- Realize the successive averages as one integral over a compact set. -/
lemma cell_average (f : S) :
    avg f = ∫ a in box3, f.val (param a) ∂productVol := by
  let m : Measure ℝ := volume.restrict edge
  let F := fun q : CubePt => f.val (param q)
  have he : m.prod (m.prod m) = productVol.restrict box3 := by
    simp only [m, productVol, box3, Measure.prod_restrict]
  have ht : Integrable F (m.prod (m.prod m)) := by
    rw [he]
    exact (f.val.continuous.comp param_cont).continuousOn.integrableOn_compact box_compact
  have hs (r : ℝ) : Integrable (fun q : ℝ × ℝ => F (r,q)) (m.prod m) := by
    unfold m
    rw [Measure.prod_restrict]
    have hc : Continuous (fun q : ℝ × ℝ => F (r,q)) :=
      (f.val.continuous.comp param_cont).comp (continuous_const.prodMk continuous_id)
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [← he, integral_prod F ht]
  have h (r : ℝ) : (∫ q : ℝ × ℝ, F (r,q) ∂m.prod m) =
      ∫ a, ∫ b, F (r,a,b) ∂m ∂m := integral_prod _ (hs r)
  simp_rw [h]
  simp only [avg_def, mean_def, P_def, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  rfl

lemma avg_derivative {T t : ℝ} {f g : ℝ → S} (ht : t ∈ Ioo 0 T)
    (hc : ContinuousOn (asFun g) (strip T))
    (hd : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => ev x (f r)) (ev x (g s)) s) :
    HasDerivAt (fun r => avg (f r)) (avg (g t)) t := by
  let F := fun r (a : CubePt) => (f r).val (param a)
  let G := fun r (a : CubePt) => (g r).val (param a)
  obtain ⟨s, hs, ht', hsub⟩ := exists_compact_subset isOpen_Ioo ht
  replace ht' := mem_interior_iff_mem_nhds.mp ht'
  have H : ContinuousOn (fun z : CubePt × ℝ => G z.2 z.1) (box3 ×ˢ s) := by
    refine hc.comp (f := fun z : CubePt × ℝ => (param z.1, z.2))
      ((param_cont.comp continuous_fst).prodMk continuous_snd).continuousOn ?_
    exact fun _ hz => ⟨mem_univ _, hsub hz.2⟩
  obtain ⟨C,hC⟩ := (box_compact.prod hs).exists_bound_of_continuousOn H
  have hcF (r : ℝ) : Continuous (F r) := (f r).val.continuous.comp param_cont
  have hcG (r : ℝ) : Continuous (G r) := (g r).val.continuous.comp param_cont
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := productVol.restrict box3) (F := F) (F' := G) (bound := fun _ => C)
    ht' (Filter.Eventually.of_forall fun r => (hcF r).aestronglyMeasurable)
    ((hcF t).continuousOn.integrableOn_compact box_compact)
    (hcG t).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem box_compact.measurableSet] with a ha
      exact fun r hr => hC (a,r) ⟨ha,hr⟩)
    (integrableOn_const box_compact.measure_ne_top)
    (Filter.Eventually.of_forall fun a r hr => hd r (hsub hr) (param a))
  simp_rw [cell_average]
  exact hder.2

lemma en_derivative {T t : ℝ} {f g : ℝ → S} (h : Evolves T f g) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => en (f s)) (2 * avg (f t * g t)) t := by
  have hc : ContinuousOn (asFun f) (strip T) :=
    fun z hz => (h.smooth z hz).continuousAt.continuousWithinAt
  have hv : ContinuousOn (asFun (fun r => (2:ℝ) • (f r * g r))) (strip T) := by
    exact (continuousOn_const (c := (2:ℝ))).mul (hc.mul h.ctime)
  have hd (r : ℝ) (hr : r ∈ Ioo 0 T) (x : V) :
      HasDerivAt (fun s => ev x ((f s)^2)) (ev x ((2:ℝ) • (f r * g r))) r := by
    simp only [map_pow, map_smul, map_mul, smul_eq_mul]
    simpa [mul_assoc] using! (h.hasDeriv x hr).pow 2
  simpa only [map_smul, smul_eq_mul, en] using
    avg_derivative (f := fun r => (f r)^2) ht hv hd

/- ## Time derivatives of the energies -/

section

def PathEq (T : ℝ) (u v : ℝ → U) : Prop :=
  ∀ i, Evolves T (fun t => u t i) (fun t => v t i)

variable {T t : ℝ} {u v : ℝ → U}

lemma PathEq.partialV (h : PathEq T u v) (e : Frame) (i : Idx) :
    PathEq T (fun r => NSOne.partialV e i (u r)) (fun r => NSOne.partialV e i (v r)) :=
  fun j => (h j).spatial (e i)

lemma PathEq.energy (h : PathEq T u v) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => energy (u s)) (2 * ip (u t) (v t)) t := by
  simp only [NSOne.energy, ip, Finset.mul_sum]
  exact HasDerivAt.fun_sum (A := fun i r => en (u r i))
    (A' := fun i => 2 * avg (u t i * v t i))
    (fun i _ => en_derivative (f := fun r => u r i) (g := fun r => v r i) (h i) ht)

lemma PathEq.level (h : PathEq T u v) (e : Frame) (ht : t ∈ Ioo 0 T) (n : ℕ) :
    HasDerivAt (fun s => level e n (u s)) (rate e n (u t) (v t)) t := by
  induction n generalizing u v with
  | zero => exact h.energy ht
  | succ n ih =>
    simp only [NSOne.level, rate]
    exact HasDerivAt.fun_sum fun i _ => ih (h.partialV e i)

lemma path_dynamics {e : Frame} {p : ℝ → S} (hT : 0 < T)
    (hd : ∀ t ∈ Ioo 0 T, divU e (u t) = 0)
    (h : PathEq T u (fun r => flow e (u r) (u r) (p r) 0)) :
    Dynamics e u p T := by
  have hi (s : ℝ) (hs : s ∈ late T) : s ∈ Ioo 0 T :=
    ⟨lt_of_lt_of_le (half_pos hT) hs.1, hs.2⟩
  refine ⟨fun r hr => hd r (hi r hr), fun r hr => h.level e (hi r hr), ?_⟩
  intro r hr
  exact ((h.partialV e 0).energy (hi r hr)).add ((h.partialV e 1).energy (hi r hr))

end

/- ## Uniform bound in the chosen frame -/

lemma bounded_levels {T M : ℝ} {e : Frame} {u : ℝ → U} {p : ℝ → S} (hT : 0 < T)
    (h : Dynamics e u p T) (hM : ∀ t ∈ late T, ∀ x, |ev x (u t 2)| ≤ M) :
    ∃ B : ℝ, ∀ t ∈ late T, ∀ x : V, ∑ i, (ev x (u t i))^2 ≤ B := by
  have b₁ := h.first hT (h.plane hM)
  have b₂ := h.second hT b₁
  have b₃ := h.third hT b₁ b₂
  obtain ⟨a,_,ha⟩ := h.basic.bound hT (fun _ => lvl_nn _ _ _)
  obtain ⟨b,_,hb⟩ := b₁.bound hT (fun _ => lvl_nn _ _ _)
  obtain ⟨c,_,hc⟩ := b₂.bound hT (fun _ => lvl_nn _ _ _)
  obtain ⟨d,_,hd⟩ := b₃.bound hT (fun _ => lvl_nn _ _ _)
  let L := max (max a b) (max c d)
  refine ⟨5^3 * L, fun t ht x => vel_sq e _ x ?_⟩
  intro n hn
  interval_cases n
  · exact (ha t ht).trans ((le_max_left a b).trans (le_max_left _ _))
  · exact (hb t ht).trans ((le_max_right a b).trans (le_max_left _ _))
  · exact (hc t ht).trans ((le_max_left c d).trans (le_max_right _ _))
  · exact (hd t ht).trans ((le_max_right c d).trans (le_max_right _ _))

/- ## Choosing the frame and projecting the original equation -/

open NavierStokes InnerProductSpace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H2_R1
open scoped Laplacian

lemma choose_frame (a : V) (ha : a ≠ 0) : ∃ e : Frame, e 2 = ‖a‖⁻¹ • a := by
  let b : Frame := EuclideanSpace.basisFun Idx ℝ
  let w := ‖a‖⁻¹ • a
  have hn : ‖b 2‖ = ‖w‖ := by
    rw [b.norm_eq_one, show ‖w‖ = 1 by
      unfold w
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]]
  refine ⟨b.map (Submodule.reflection (ℝ ∙ (b 2 - w))ᗮ), ?_⟩
  exact Submodule.reflection_sub hn

lemma bundle {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {w : V → ℝ → F} (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico 0 T))
    (hp : ∀ t ∈ Ico 0 T, IsOnePeriodic (w · t)) (L : F →L[ℝ] ℝ) :
    ∃ f : ℝ → S, ∀ t ∈ Ico 0 T, ∀ x, ev x (f t) = L (w x t) := by
  have h (t : ℝ) : ∃ f : S, ∀ x, t ∈ Ico 0 T → ev x f = L (w x t) := by
    by_cases ht : t ∈ Ico 0 T
    · have hc : ContDiff ℝ ∞ (fun x => L (w x t)) := L.contDiff.comp (slice_x hw ht)
      refine ⟨⟨⟨_, hc.continuous⟩, hc, ?_⟩, fun x _ => rfl⟩
      intro x i
      exact congrArg L (hp t ht x i)
    · exact ⟨0, fun _ ht' => (ht ht').elim⟩
  choose f hf using h
  exact ⟨f,fun t ht x => hf t x ht⟩

lemma projected_deriv {v : V → V} (hv : ContDiff ℝ ∞ v) (L : V →L[ℝ] ℝ)
    {f : S} (hf : ∀ x, ev x f = L (v x)) (x z : V) :
    ev x (D z f) = L (fderiv ℝ v x z) := by
  have he : ⇑f.val = L ∘ v := funext hf
  rw [D_eval, he, (L.hasFDerivAt.comp x ((hv.differentiable (by simp)) x).hasFDerivAt).fderiv]
  rfl

lemma projection_lap (e : Frame) (f : S) (x : V) :
    ev x (∑ j, D (e j) (D (e j) f)) = Δ (⇑f.val) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e, map_sum]
  simp only [D_eval2, iteratedFDeriv_two_apply]
  rfl

lemma incompressible (e : Frame) {v : V → V} (hv : ContDiff ℝ ∞ v)
    {u : U} (hu : ∀ i x, ev x (u i) = ⟪e i, v x⟫_ℝ)
    (hd : ∀ x, NavierStokes.divergence v x = 0) : divU e u = 0 := by
  apply sExt
  intro x
  rw [divU, map_sum, map_zero, ← hd x, NavierStokes.divergence]
  rw [LinearMap.trace_eq_sum_inner _ e]
  exact Fintype.sum_congr _ _ fun i => projected_deriv hv (innerSL ℝ (e i)) (hu i) x (e i)

lemma transport (e : Frame) {v : V → V} (hv : ContDiff ℝ ∞ v)
    {u : U} (hu : ∀ i x, ev x (u i) = ⟪e i, v x⟫_ℝ) (x : V) (i : Idx) :
    ev x (adv e u u i) = ⟪e i, fderiv ℝ v x (v x)⟫_ℝ := by
  have h := projected_deriv hv (innerSL ℝ (e i)) (hu i) x (v x)
  rw [D_expand e] at h
  simpa only [adv, map_sum, map_mul, hu, map_smul, smul_eq_mul, innerSL_apply_apply] using h

lemma flow_value (e : Frame) {v : V → V} (hv : ContDiff ℝ ∞ v) {P : V → ℝ}
    {u : U} {p : S} (hu : ∀ i x, ev x (u i) = ⟪e i, v x⟫_ℝ) (hp : ∀ x, ev x p = P x)
    (x w : V) (he : w + fderiv ℝ v x (v x) = Δ v x - gradient P x) (i : Idx) :
    ev x (flow e u u p 0 i) = ⟪e i, w⟫_ℝ := by
  let L := innerSL ℝ (e i)
  have hv' : ⇑(u i).val = L ∘ v := funext (hu i)
  have hp' : ⇑p.val = P := funext hp
  have hl : ev x (lapU e u i) = L (Δ v x) := by
    rw [lapU, projection_lap, hv']
    exact (contDiff_infty.1 hv 2).contDiffAt.laplacian_CLM_comp_left (l := L) (x := x)
  have hg : ev x (gradU e p i) = L (gradient P x) := by
    rw [gradU, D_eval, hp']
    simp [L, inner_gradient_right]
  simp only [flow, sub_zero, Pi.sub_apply, Pi.zero_apply, map_sub, hl, hg, transport e hv hu]
  rw [← map_sub, ← he, map_add]
  exact add_sub_cancel_right (L w) (L (fderiv ℝ v x (v x)))

/- ## Time regularity of the projections and the initial compact interval -/

lemma component_path {T : ℝ} {v : V → ℝ → V}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) (L : V →L[ℝ] ℝ)
    {f g : ℝ → S} (hf : ∀ t ∈ Ico 0 T, ∀ x, ev x (f t) = L (v x t))
    (hg : ∀ t ∈ Ioo 0 T, ∀ x, ev x (g t) = L (derivWithin (v x ·) (Ici 0) t)) :
    Evolves T f g := by
  have hs (z : ST) (hz : z ∈ strip T) : ContDiffAt ℝ ∞ (asFun f) z := by
    have hq : (univ : Set V) ×ˢ Ico 0 T ∈ 𝓝 z :=
      mem_of_superset (strip_nhds hz) (fun _ h => ⟨h.1, h.2.1.le,h.2.2⟩)
    apply (L.contDiff.contDiffAt.comp z (hv.contDiffAt hq)).congr_of_eventuallyEq
    exact Filter.eventuallyEq_of_mem hq fun y hy => hf _ hy.2 _
  refine ⟨hs, ?_⟩
  rintro ⟨x,t⟩ hz
  have ht : t ∈ Ioo 0 T := hz.2
  have h0 : t ∈ Ico 0 T := ⟨ht.1.le,ht.2⟩
  have h1 := (slice_t hv x h0).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds ht.1)
  have h2 : HasDerivAt (fun s => asFun f (x,s)) (L (derivWithin (v x ·) (Ici 0) t)) t := by
    apply (L.hasFDerivAt.comp_hasDerivAt t h1).congr_of_eventuallyEq
    exact Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)
      fun s hs' => hf s ⟨hs'.1.le,hs'.2⟩ x
  exact (hg _ ht x).trans (h2.unique (spacetime_der ((hs _ hz).differentiableAt (by simp))))

lemma early_bound {T : ℝ} (hT : 0 < T) {v : V → ℝ → V}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hper : ∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) :
    ∃ C : ℝ, ∀ x t, t ∈ Icc 0 (T/2) → ‖v x t‖ ≤ C := by
  have hc := cube_compact.prod (isCompact_Icc (a := (0 : ℝ)) (b := T/2))
  have hi : Icc (0 : ℝ) (T/2) ⊆ Ico 0 T :=
    fun _ h => ⟨h.1, lt_of_le_of_lt h.2 (half_lt_self hT)⟩
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    (hv.continuousOn.mono (fun _ h => ⟨mem_univ _,hi h.2⟩))
  refine ⟨C, ?_⟩
  intro x t ht
  rw [per_rep (hper t (hi ht)) x]
  exact hC (_,t) ⟨rep_mem x,ht⟩

end NSOne
end

open NSOne NavierStokes OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H2_R1 Set InnerProductSpace
open scoped ContDiff

theorem OMA.solution : OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H2_R1.H1 := by
  intro u₀ _ T hT v p h _ _ _ _ a ha _ hb
  obtain ⟨hns, hd, _, hv, hp, hvp, hpp⟩ := h
  obtain ⟨A,hA⟩ := hb
  obtain ⟨e,he⟩ := choose_frame a ha
  choose w hw using fun i : Idx => bundle hv hvp (innerSL ℝ (e i))
  let u : ℝ → U := fun t i => w i t
  have hu (t : ℝ) (ht : t ∈ Ico 0 T) (i : Idx) (x : V) :
      ev x (u t i) = ⟪e i, v x t⟫_ℝ := hw i t ht x
  obtain ⟨q,hq⟩ := bundle hp hpp (ContinuousLinearMap.id ℝ ℝ)
  have dyn : Dynamics e u q T := by
    apply path_dynamics hT
    · intro t ht
      have ht' : t ∈ Ico 0 T := ⟨ht.1.le,ht.2⟩
      exact incompressible e (slice_x hv ht') (hu t ht') (fun x => hd x t ht')
    · intro i
      apply component_path hv (innerSL ℝ (e i)) (hw i)
      intro t ht x
      have ht' : t ∈ Ico 0 T := ⟨ht.1.le,ht.2⟩
      exact flow_value e (slice_x hv ht') (P := (p · t)) (hu t ht') (hq t ht')
        x _ (hns x t ht') i
  have hi (t : ℝ) (ht : t ∈ late T) : t ∈ Ico 0 T := ⟨(half_pos hT).le.trans ht.1,ht.2⟩
  have hbnd (t : ℝ) (ht : t ∈ late T) (x : V) : |ev x (u t 2)| ≤ ‖a‖⁻¹ * A := by
    rw [hu t (hi t ht), he, real_inner_smul_left, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a‖⁻¹)]
    exact mul_le_mul_of_nonneg_left (hA x t (hi t ht)) (by positivity)
  obtain ⟨B,hB⟩ := bounded_levels hT dyn hbnd
  obtain ⟨C,hC⟩ := early_bound hT hv hvp
  refine ⟨max C (B+1), ?_⟩
  intro x t ht
  rcases le_total t (T/2) with ht'|ht'
  · exact (hC x t ⟨ht.1,ht'⟩).trans (le_max_left _ _)
  · have hsq := hB t ⟨ht',ht.2⟩ x
    simp only [hu t ht, e.sum_sq_inner_right] at hsq
    exact le_trans (by nlinarith [sq_nonneg (‖v x t‖ - 1)] : ‖v x t‖ ≤ B+1) (le_max_right _ _)
