import OMAStatements.S_mo_110710
open Filter MeasureTheory OMA.S_mo_110710
open scoped ContDiff InnerProductSpace Topology
noncomputable section
namespace OMA_Helpers
variable {n : ℕ}

abbrev H (n : ℕ) (V : Type) [NormedAddCommGroup V] := Lp V 2 (volume : Measure (E n))
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

-- Translations act continuously and isometrically on the whole-space L² spaces.
def T (a : E n) : H n V →ₗᵢ[ℝ] H n V :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_right volume a)

lemma coT (a : E n) (p : H n V) : ⇑(T a p) =ᵐ[volume] fun x => p (x+a) :=
  Lp.coeFn_compMeasurePreserving p (measurePreserving_add_right volume a)

lemma TC (p : H n V) : Continuous (fun a : E n => T a p) := by
  let g : E n → C(E n, E n) := fun a => ⟨fun x => x+a, by fun_prop⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : E n × E n => z.2 + z.1)
    fun_prop
  exact continuous_const.compMeasurePreservingLp hg
    (fun a => measurePreserving_add_right volume a) (by norm_num)

lemma T0 (p : H n V) : T 0 p = p := by
  apply Lp.ext
  simpa using coT 0 p

lemma adj (a : E n) (p q : H n V) :
    ⟪T a p - p, q⟫_ℝ = ⟪p, T (-a) q - q⟫_ℝ := by
  rw [inner_sub_left, inner_sub_right, L2.inner_def, L2.inner_def, L2.inner_def]
  congr 1
  refine (integral_congr_ae ?_).trans ((integral_add_right_eq_self
    (fun x => ⟪p x, q (x + -a)⟫_ℝ) a).trans (integral_congr_ae ?_))
  · filter_upwards [coT a p] with x hx
    simp [hx]
  · filter_upwards [coT (-a) q] with x hx
    simp [hx]

structure S (n : ℕ) where
  f : E n → ℝ
  d : ContDiff ℝ ∞ f
  c : HasCompactSupport f

namespace S
variable (v : S n)

lemma diff : Differentiable ℝ v.f := v.d.differentiable (by simp)

lemma gc : Continuous (gradient v.f) :=
  (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp
    (v.d.continuous_fderiv (by simp))

lemma gs : HasCompactSupport (gradient v.f) :=
  (v.c.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ (E n)).symm) (map_zero _)

def L : H n ℝ := (v.d.continuous.memLp_of_hasCompactSupport v.c).toLp v.f
def G : H n (E n) := (v.gc.memLp_of_hasCompactSupport v.gs).toLp (gradient v.f)
lemma l : ⇑v.L =ᵐ[volume] v.f := MemLp.coeFn_toLp _
lemma g : ⇑v.G =ᵐ[volume] gradient v.f := MemLp.coeFn_toLp _

def D (a : E n) : S n where
  f x := v.f (x+a) - v.f x
  d := (v.d.comp (contDiff_id.add contDiff_const)).sub v.d
  c := (v.c.comp_homeomorph (Homeomorph.addRight a)).sub v.c

lemma gd (a x : E n) : gradient (v.D a).f x = gradient v.f (x+a) - gradient v.f x := by
  have h := ((v.diff (x+a)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).add_const a)).sub (v.diff x).hasFDerivAt
  unfold gradient
  rw [show fderiv ℝ (v.D a).f x = _ from h.fderiv, map_sub]
  rfl

lemma LD (a : E n) : (v.D a).L = T a v.L - v.L := by
  apply Lp.ext
  filter_upwards [(v.D a).l, Lp.coeFn_sub (T a v.L) v.L, coT a v.L, v.l,
    (measurePreserving_add_right volume a).quasiMeasurePreserving.ae v.l] with x h j k m r
  simp only [h, j, Pi.sub_apply, k, m, r]
  rfl

lemma GD (a : E n) : (v.D a).G = T a v.G - v.G := by
  apply Lp.ext
  filter_upwards [(v.D a).g, Lp.coeFn_sub (T a v.G) v.G, coT a v.G, v.g,
    (measurePreserving_add_right volume a).quasiMeasurePreserving.ae v.g] with x h j k m r
  simp only [h, j, Pi.sub_apply, k, m, r, gd]

end S

def P (e : E n) : H n (E n) →L[ℝ] H n ℝ :=
  (innerSL ℝ e).compLpL 2 volume

lemma coP (e : E n) (p : H n (E n)) :
    ∀ᵐ x ∂volume, P e p x = ⟪e, p x⟫_ℝ :=
  (innerSL ℝ e).coeFn_compLp p

lemma pbound (e : E n) (p : H n (E n)) : ‖P e p‖ ≤ ‖e‖ * ‖p‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coP e p] with x hx
  rw [hx]
  exact norm_inner_le_norm _ _

namespace S
variable (v : S n)

-- Differentiate the pairing against an integrable function by dominated convergence.
set_option maxHeartbeats 800000 in
lemma deriv (e : E n) (q : H n ℝ) (hq : Integrable (⇑q) volume) (s : ℝ) :
    HasDerivAt (fun t : ℝ => ⟪q, T (t • e) v.L⟫_ℝ)
      ⟪q, T (s • e) (P e v.G)⟫_ℝ s := by
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport v.c v.d (by simp)
  let F (t : ℝ) (x : E n) := t⁻¹ • (v.f (x+s • e+t • e) - v.f (x+s • e)) * q x
  let R (x : E n) := fderiv ℝ v.f (x+s • e) e * q x
  have hh : Tendsto (fun t => ∫ x, F t x) (𝓝[≠] (0 : ℝ)) (𝓝 (∫ x, R x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => (↑C * ‖e‖) * ‖q x‖) ?_ ?_ (hq.norm.const_mul _) ?_
    · exact Eventually.of_forall fun t =>
        (show Continuous (fun x => t⁻¹ • (v.f (x+s • e+t • e) - v.f (x+s • e))) from
          by have := v.d.continuous; fun_prop).aestronglyMeasurable.mul hq.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
      refine ae_of_all _ fun x => ?_
      unfold F
      rw [norm_mul, norm_smul, norm_inv]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have a := hC.dist_le_mul (x+s • e+t • e) (x+s • e)
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul] at a
      calc
        _ ≤ ‖t‖⁻¹ * (C * (‖t‖ * ‖e‖)) := by gcongr
        _ = _ := by field_simp
    · refine ae_of_all _ fun x => ?_
      exact ((v.diff (x+s • e)).hasFDerivAt.hasLineDerivAt
        (v := e)).tendsto_slope_zero.mul tendsto_const_nhds
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hr : ⟪q, T (s • e) (P e v.G)⟫_ℝ = ∫ x, R x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    have m := (measurePreserving_add_right volume (s • e)).quasiMeasurePreserving
    filter_upwards [coT (s • e) (P e v.G), m.ae (coP e v.G), m.ae v.g] with x a b c
    dsimp [R] at *
    rw [a,b,c,real_inner_comm _ e, ← InnerProductSpace.toDual_apply_apply,
      toDual_gradient, RCLike.conj_to_real]
  rw [hr]
  refine hh.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← inner_sub_right, smul_eq_mul, ← real_inner_smul_right, L2.inner_def]
  apply integral_congr_ae
  let a := (s+t) • e
  let b := s • e
  filter_upwards [Lp.coeFn_smul t⁻¹ (T a v.L - T b v.L), Lp.coeFn_sub (T a v.L) (T b v.L),
    coT a v.L, coT b v.L, (measurePreserving_add_right volume a).quasiMeasurePreserving.ae v.l,
    (measurePreserving_add_right volume b).quasiMeasurePreserving.ae v.l] with x h j k l m r
  change F t x = ⟪q x, (t⁻¹ • (T a v.L - T b v.L)) x⟫_ℝ
  rw [h,Pi.smul_apply,j,Pi.sub_apply,k,l,m,r]
  simp [a,b,F,add_smul,add_assoc,mul_comm]

-- Use the translated difference itself as the second factor in the pairing.
lemma estimate (a : E n) : ‖(v.D a).L‖ ≤ ‖a‖ * ‖v.G‖ := by
  let q := (v.D a).L
  have hq : Integrable (⇑q) volume :=
    ((v.D a).d.continuous.integrable_of_hasCompactSupport (v.D a).c).congr (v.D a).l.symm
  have hd := v.deriv a q hq
  obtain ⟨s,_,hs⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => hd x)
  rw [one_smul, zero_smul, T0, sub_zero, div_one, ← inner_sub_right, ← LD,
    show (v.D a).L = q from rfl, real_inner_self_eq_norm_sq] at hs
  have h := norm_inner_le_norm (𝕜 := ℝ) q (T (s • a) (P a v.G))
  rw [hs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), LinearIsometry.norm_map] at h
  change ‖q‖ ≤ _
  rcases eq_or_ne q 0 with hz|hz
  · rw [hz,norm_zero]; positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  rw [← sq]
  exact h.trans (mul_le_mul_of_nonneg_left (pbound _ _) (norm_nonneg _))

def prod (w : S n) : S n :=
  ⟨v.f * w.f, v.d.mul w.d, v.c.mul_right⟩

lemma gp (w : S n) (x : E n) :
    gradient (v.prod w).f x = v.f x • gradient w.f x + w.f x • gradient v.f x := by
  apply (InnerProductSpace.toDual ℝ (E n)).injective
  simp only [map_add, map_smul, toDual_gradient]
  exact ((v.diff x).hasFDerivAt.mul (w.diff x).hasFDerivAt).fderiv

end S

namespace S
variable (w : S n)

lemma bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖w.f x‖ ≤ C := by
  obtain ⟨C,h⟩ := w.c.exists_bound_of_continuous w.d.continuous
  exact ⟨C, (norm_nonneg _).trans (h 0), h⟩

lemma boundG : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖gradient w.f x‖ ≤ C := by
  obtain ⟨C,h⟩ := w.gs.exists_bound_of_continuous w.gc
  exact ⟨C, (norm_nonneg _).trans (h 0), h⟩

lemma mem (p : H n V) : MemLp (fun x => w.f x • p x) 2 volume := by
  obtain ⟨C,_,h⟩ := w.bound
  apply (Lp.memLp p).of_le_mul (c := C)
    (w.d.continuous.aestronglyMeasurable.smul (Lp.memLp p).1)
  exact ae_of_all _ fun x => by change ‖w.f x • p x‖ ≤ _; rw [norm_smul]; gcongr; exact h x

def M (p : H n V) : H n V := (w.mem p).toLp _
lemma m (p : H n V) : ∀ᵐ x ∂volume, w.M p x = w.f x • p x := (w.mem p).coeFn_toLp

lemma mb (p : H n V) {C : ℝ} (h : ∀ x, ‖w.f x‖ ≤ C) : ‖w.M p‖ ≤ C * ‖p‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [w.m p] with x hx
  rw [hx, norm_smul]; gcongr; exact h x

lemma mc : Continuous (w.M (V := V)) := by
  obtain ⟨C,hC,h⟩ := w.bound
  apply LipschitzWith.continuous (K := ⟨C,hC⟩)
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (w.M p) (w.M q), Lp.coeFn_sub p q, w.m p, w.m q] with x a b c d
  rw [a,b,Pi.sub_apply,Pi.sub_apply,c,d,← smul_sub,norm_smul]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

lemma ma (p q : H n V) : ⟪p,w.M q⟫_ℝ = ⟪w.M p,q⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [w.m p,w.m q] with x a b
  rw [a,b,real_inner_smul_left, real_inner_smul_right]

lemma ml (v : S n) : (w.prod v).L = w.M v.L := by
  apply Lp.ext
  filter_upwards [(w.prod v).l,w.m v.L,v.l] with x a b c
  rw [a,b,c]
  rfl

-- Factor one cutoff out of the gradient of w²v, keeping the error bounded by v.
lemma factorG (v : S n) {C : ℝ} (h : ∀ x, ‖gradient w.f x‖ ≤ C) :
    ∃ r : H n (E n), ‖r‖ ≤ (2*C) * ‖v.L‖ ∧
      (w.prod (w.prod v)).G = w.M (w.M v.G + r) := by
  let r := (w.prod v).G - w.M v.G
  have hr : ∀ᵐ x ∂volume, r x = v.f x • gradient w.f x := by
    filter_upwards [Lp.coeFn_sub (w.prod v).G (w.M v.G), (w.prod v).g, w.m v.G, v.g]
      with x a b c d
    unfold r
    rw [a,Pi.sub_apply,b,c,d,gp,add_sub_cancel_left]
  refine ⟨r+r, ?_, ?_⟩
  · have hh : ‖r‖ ≤ C * ‖v.L‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hr,v.l] with x a b
      rw [a,b,norm_smul,mul_comm]; gcongr; exact h x
    linarith [norm_add_le r r]
  · apply Lp.ext
    filter_upwards [(w.prod (w.prod v)).g, w.m (w.M v.G + (r+r)),
      Lp.coeFn_add (w.M v.G) (r+r), Lp.coeFn_add r r, w.m v.G, v.g,hr] with x a b c d e f g
    rw [a,b,c,Pi.add_apply,d,Pi.add_apply,e,f,g,gp,gp]
    simp only [prod,Pi.mul_apply]
    module

end S

def Weak (Ω : Set (E n)) (p : H n (E n)) (q : H n ℝ) :=
  ∀ v : S n, tsupport v.f ⊆ Ω → ⟪p,v.G⟫_ℝ = ⟪q,v.L⟫_ℝ

variable {Ω : Set (E n)} {p : H n (E n)} {q : H n ℝ}
open Metric

lemma near (ho : IsOpen Ω) (w : S n) (hw : tsupport w.f ⊆ Ω) :
    ∀ᶠ a : E n in 𝓝 0, ∀ v : S n, tsupport ((w.prod v).D (-a)).f ⊆ Ω := by
  obtain ⟨δ,hd,hδ⟩ := w.c.exists_cthickening_subset_open ho hw
  filter_upwards [Metric.ball_mem_nhds (0 : E n) hd] with a ha v
  rw [mem_ball,dist_zero_right] at ha
  apply Set.Subset.trans _ hδ
  apply closure_minimal _ isClosed_cthickening
  intro x hx
  change w.f (x + -a) * v.f (x + -a) - w.f x * v.f x ≠ 0 at hx
  by_cases h : w.f x = 0
  · have hh : w.f (x + -a) ≠ 0 := by intro he; simp [he,h] at hx
    apply mem_cthickening_of_dist_le x (x + -a) _ _ (subset_tsupport _ hh)
    simpa [dist_eq_norm] using ha.le
  · exact mem_cthickening_of_dist_le x x _ _ (subset_tsupport _ h) (by simpa using hd.le)

-- Test with the backward difference of w² times the forward difference of φ.
-- Passing to the limit in the gradients bounds the localized difference of p.
set_option maxHeartbeats 1000000 in
lemma energy (ho : IsOpen Ω) (hwk : Weak Ω p q)
    (φ : ℕ → S n) (hl : Tendsto (fun i => (φ i).G) atTop (𝓝 p))
    (w : S n) (hw : tsupport w.f ⊆ Ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ a in 𝓝 (0 : E n), ‖w.M (T a p - p)‖ ≤ K * ‖a‖ := by
  obtain ⟨C,hC,h⟩ := w.bound
  obtain ⟨B,hB,b⟩ := w.boundG
  refine ⟨2 * (‖q‖ * C + 2*B*‖p‖), by positivity, ?_⟩
  filter_upwards [near ho w hw] with a ha
  let z := w.M (T a p - p)
  let A := ‖q‖ * C * ‖a‖
  let R := 2*B*‖a‖
  have main (v : S n) :
      ⟪z,w.M (T a v.G - v.G)⟫_ℝ ≤
      A * (‖w.M (T a v.G - v.G)‖ + R * ‖v.G‖) + ‖z‖ * (R * ‖v.G‖) := by
    let u := v.D a
    let y := w.prod (w.prod u)
    obtain ⟨r,hr,he⟩ := w.factorG u b
    have hr' : ‖r‖ ≤ R * ‖v.G‖ :=
      hr.trans ((mul_le_mul_of_nonneg_left (v.estimate a) (by positivity : 0 ≤ 2*B)).trans
        (by unfold R; exact le_of_eq (by ring)))
    let m := w.M u.G
    have eq : ⟪z,m+r⟫_ℝ = ⟪q,(y.D (-a)).L⟫_ℝ := by
      unfold z m
      rw [← w.ma, ← he, adj, ← S.GD]
      exact hwk _ (ha (w.prod u))
    have hh : ⟪z,m+r⟫_ℝ ≤ A * (‖m‖ + R * ‖v.G‖) := by
      rw [eq]
      apply (real_inner_le_norm _ _).trans
      have hy : ‖y.G‖ ≤ C * (‖m‖ + R * ‖v.G‖) := by
        rw [show y.G = w.M (m+r) from he]
        exact (w.mb _ h).trans (mul_le_mul_of_nonneg_left
          ((norm_add_le m r).trans (add_le_add_right hr' _)) hC)
      have hd := y.estimate (-a)
      rw [norm_neg] at hd
      unfold A
      calc
        _ ≤ ‖q‖ * (‖a‖ * (C * (‖m‖ + R * ‖v.G‖))) :=
          mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))) (norm_nonneg _)
        _ = _ := by ring
    rw [inner_add_right] at hh
    have hn := (neg_le_abs _).trans (abs_real_inner_le_norm z r) |>.trans
      (mul_le_mul_of_nonneg_left hr' (norm_nonneg _))
    rw [← S.GD]
    change ⟪z,m⟫_ℝ ≤ A * (‖m‖ + R * ‖v.G‖) + ‖z‖ * (R * ‖v.G‖)
    linarith
  have ht : Tendsto (fun i => w.M (T a (φ i).G - (φ i).G)) atTop (𝓝 z) :=
    w.mc.continuousAt.tendsto.comp (((T a).continuous.continuousAt.tendsto.comp hl).sub hl)
  have hi : Tendsto (fun i => ⟪z,w.M (T a (φ i).G - (φ i).G)⟫_ℝ) atTop (𝓝 ⟪z,z⟫_ℝ) :=
    tendsto_const_nhds.inner ht
  have he := le_of_tendsto_of_tendsto
    hi
    ((tendsto_const_nhds (x := A) |>.mul (ht.norm.add (hl.norm.const_mul R))).add
      ((hl.norm.const_mul R).const_mul ‖z‖)) (Eventually.of_forall fun i => main (φ i))
  rw [real_inner_self_eq_norm_sq] at he
  have hA : 0 ≤ A := by unfold A; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  change ‖z‖ ≤ _
  rw [show 2 * (‖q‖ * C + 2*B*‖p‖) * ‖a‖ = 2 * (A + R*‖p‖) by unfold A R; ring]
  by_contra! hlt
  have hpos : 0 < ‖z‖ + (A+R*‖p‖) := by linarith [mul_nonneg hR (norm_nonneg p)]
  nlinarith only [he, mul_pos (sub_pos.mpr hlt) hpos,
    sq_nonneg (A - R*‖p‖), sq_nonneg (A + R*‖p‖)]

def cut {s : Set (E n)} (hs : MeasurableSet s) (r : H n ℝ) : H n ℝ :=
  ((Lp.memLp r).indicator hs).toLp _

lemma cocut {s : Set (E n)} (hs : MeasurableSet s) (r : H n ℝ) :
    ⇑(cut hs r) =ᵐ[volume] s.indicator ⇑r := MemLp.coeFn_toLp _

lemma cb {s : Set (E n)} (hs : MeasurableSet s) (r : H n ℝ) : ‖cut hs r‖ ≤ ‖r‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cocut hs r] with x hx
  rw [hx]
  by_cases h : x ∈ s <;> simp [h]

lemma shift (e a : E n) (w : S n) (v : S n) :
    ⟪P e (w.M (T a p - p)),v.L⟫_ℝ =
      ⟪P e p,T (-a) (w.prod v).L - (w.prod v).L⟫_ℝ := by
  rw [← adj, S.ml, w.ma]
  congr 1
  apply Lp.ext
  filter_upwards [coP e (w.M (T a p - p)),w.m (T a p - p), Lp.coeFn_sub (T a p) p,
    coT a p,w.m (T a (P e p) - P e p), Lp.coeFn_sub (T a (P e p)) (P e p),
    coT a (P e p),coP e p,(measurePreserving_add_right volume a).quasiMeasurePreserving.ae (coP e p)]
    with x h j k l m r u y z
  rw [h,j,k,Pi.sub_apply,l,m,r,Pi.sub_apply,u,y,z,real_inner_smul_right,inner_sub_right,smul_eq_mul]

-- On the overlap of the zero set and its translate the difference of p vanishes.
lemma vanish {s : Set (E n)} (hs : MeasurableSet s) (hz : ∀ᵐ x ∂volume, x ∈ s → p x = 0)
    (e a : E n) (w : S n) (r : H n ℝ) :
    ⟪P e (w.M (T a p - p)),cut hs r⟫_ℝ =
      ⟪P e (w.M (T a p - p)),cut hs (cut hs r - T a (cut hs r))⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  have μ := (measurePreserving_add_right volume a).quasiMeasurePreserving
  filter_upwards [coP e (w.M (T a p - p)),w.m (T a p - p), Lp.coeFn_sub (T a p) p,
    coT a p,cocut hs r,cocut hs (cut hs r - T a (cut hs r)),Lp.coeFn_sub (cut hs r) (T a (cut hs r)),
    coT a (cut hs r), μ.ae (cocut hs r),hz,μ.ae hz] with x h j k l m u b c d f g
  rw [h,j,k,Pi.sub_apply,l,u]
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx,b,Pi.sub_apply,c,d]
    by_cases hy : x+a ∈ s
    · simp [f hx,g hy]
    · simp [hy]
  · simp [m,hx]

-- The translation error for the restricted function tends to zero in L².
set_option maxHeartbeats 900000 in
lemma localBound {s : Set (E n)} (hs : MeasurableSet s) (hz : ∀ᵐ x ∂volume, x ∈ s → p x = 0)
    (e : E n) (w v : S n) (r : H n ℝ)
    (hp : Integrable (⇑(P e p)) volume)
    {K : ℝ} (hk : ∀ᶠ a in 𝓝 (0 : E n), ‖w.M (T a p - p)‖ ≤ K * ‖a‖) :
    ‖⟪P e p, P e (w.prod v).G⟫_ℝ‖ ≤ (‖e‖ * K * ‖e‖) * ‖v.L - cut hs r‖ := by
  let u := cut hs r
  let a (t : ℝ) := -(t • e)
  have ha : Tendsto a (𝓝[≠] 0) (𝓝 0) := by
    have h : Continuous a := by unfold a; fun_prop
    have hx := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    rw [show a 0 = 0 by simp [a]] at hx
    exact hx
  have ht := ((w.prod v).deriv e (P e p) hp 0).tendsto_slope_zero
  simp only [zero_add,zero_smul,T0] at ht
  have hu : Tendsto (fun t => ‖u - T (a t) u‖) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Tendsto (fun t => T (a t) u) (𝓝[≠] 0) (𝓝 u) := by
      simpa only [T0, Function.comp_def] using ((TC u).tendsto 0).comp ha
    simpa using ((tendsto_const_nhds (x := u)).sub hc).norm
  have hb := ((tendsto_const_nhds (x := ‖v.L-u‖)).add hu).const_mul (‖e‖*K*‖e‖)
  rw [add_zero] at hb
  refine le_of_tendsto_of_tendsto ht.norm hb ?_
  filter_upwards [ha.eventually hk,self_mem_nhdsWithin] with t h ht0
  have hn : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht0
  let y := P e (w.M (T (a t) p - p))
  have eq : ⟪y,v.L⟫_ℝ = ⟪y,v.L-u + cut hs (u - T (a t) u)⟫_ℝ := by
    rw [inner_add_right,inner_sub_right,show ⟪y,u⟫_ℝ = _ from vanish hs hz e (a t) w r]
    ring
  have hc : ‖t‖⁻¹ * ‖y‖ ≤ ‖e‖ * K * ‖e‖ := by
    have hy := (pbound e (w.M (T (a t) p - p))).trans
      (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    calc
      _ ≤ ‖t‖⁻¹ * (‖e‖ * (K * ‖a t‖)) := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = _ := by unfold a; rw [norm_neg,norm_smul]; field_simp
  have sh := shift (p := p) e (a t) w v
  rw [show -(a t) = t • e by simp [a]] at sh
  rw [← inner_sub_right,← sh,eq,norm_smul,norm_inv]
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity : 0 ≤ ‖t‖⁻¹)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul hc ((norm_add_le _ _).trans (add_le_add_right (cb hs _) _))
    (norm_nonneg _) ((by positivity : 0 ≤ ‖t‖⁻¹ * ‖y‖).trans hc)

lemma decomp (p z : H n (E n)) (b : OrthonormalBasis (Fin n) ℝ (E n)) :
    ⟪p,z⟫_ℝ = ∑ i, ⟪P (b i) p, P (b i) z⟫_ℝ := by
  simp only [L2.inner_def]
  rw [← integral_finsetSum _ (fun i _ => L2.integrable_inner (P (b i) p) (P (b i) z))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i => coP (b i) p),ae_all_iff.mpr (fun i => coP (b i) z)]
    with x h k
  rw [← b.sum_inner_mul_inner (p x) (z x)]
  apply Finset.sum_congr rfl
  intro i _
  rw [h,k,real_inner_comm (b i) (p x)]
  simp [mul_comm]

-- Approximate q restricted to the zero set by smooth functions and sum over a basis.
set_option maxHeartbeats 800000 in
lemma mainAux (ho : IsOpen Ω) (hwk : Weak Ω p q)
    (φ : ℕ → S n) (hl : Tendsto (fun i => (φ i).G) atTop (𝓝 p))
    (hp : ∀ e, Integrable (⇑(P e p)) volume) :
    ∀ᵐ x ∂volume, x ∈ Ω → p x = 0 → q x = 0 := by
  let s := {x | p x = 0}
  have hs : MeasurableSet s := measurableSet_eq_fun (Lp.stronglyMeasurable p).measurable measurable_const
  have hz : ∀ᵐ x ∂volume, x ∈ s → p x = 0 := ae_of_all _ fun _ h => h
  let r := cut hs q
  have hr : Integrable (fun x => ⟪q x,r x⟫_ℝ) volume := L2.integrable_inner q r
  suffices hh : ∀ᵐ x ∂volume, x ∈ Ω → ⟪q x,r x⟫_ℝ = 0 by
    filter_upwards [hh,cocut hs q] with x a b hx he
    have := a hx
    rw [show r x = q x from b.trans (Set.indicator_of_mem (show x ∈ s from he) _), inner_self_eq_zero] at this
    exact this
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hr.locallyIntegrable.locallyIntegrableOn Ω)
  intro f hf hc hw
  let w : S n := ⟨f,hf,hc⟩
  obtain ⟨K,_,hk⟩ := energy ho hwk φ hl w hw
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let C := ∑ i, ‖b i‖ * K * ‖b i‖
  have ineq (v : S n) : ‖⟪q,w.M v.L⟫_ℝ‖ ≤ C * ‖v.L-r‖ := by
    have hsub : tsupport (w.prod v).f ⊆ Ω := tsupport_mul_subset_left.trans hw
    rw [← S.ml, ← hwk (w.prod v) hsub, decomp p _ b]
    unfold C
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      localBound hs hz (b i) w v q (hp _) hk)
  have he : ‖⟪q,w.M r⟫_ℝ‖ ≤ C * ‖r-r‖ := by
    have hdens := Lp.dense_hasCompactSupport_contDiff (by norm_num : (2 : ENNReal) ≠ ⊤) r
    refine closure_minimal (s := _) ?_ (isClosed_le (f := fun z : H n ℝ => ‖⟪q,w.M z⟫_ℝ‖)
      (g := fun z => C * ‖z-r‖) ((continuous_const.inner w.mc).norm)
      (by fun_prop)) hdens
    · intro z hz
      obtain ⟨v,hv,hc,hd⟩ := hz
      have h : z = (S.mk v hd hc).L := Lp.ext (hv.trans (S.l (S.mk v hd hc)).symm)
      change ‖⟪q,w.M z⟫_ℝ‖ ≤ C * ‖z-r‖
      rw [h]
      exact ineq _
  simp only [sub_self,norm_zero,mul_zero,norm_le_zero_iff] at he
  rw [← he,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [w.m r] with x a
  rw [a]
  exact (real_inner_smul_right _ _ _).symm

lemma gradSupport (v : S n) : Function.support (gradient v.f) ⊆ tsupport v.f :=
  (subset_tsupport _).trans ((tsupport_comp_subset
    (g := (InnerProductSpace.toDual ℝ (E n)).symm) (map_zero _) (fderiv ℝ v.f)).trans
      (tsupport_fderiv_subset ℝ))

end OMA_Helpers

open OMA_Helpers

set_option maxHeartbeats 1400000 in
theorem OMA.solution : type_of% @OMA.S_mo_110710.main := by
  intro n Ω ho _ hb u f g hu hf hw Γ hΓ hm _ hz
  obtain ⟨_,hg,φ,hφ,_,hl⟩ := hu
  have hs := ho.measurableSet
  have pg : MemLp (Ω.indicator g) 2 volume := (memLp_indicator_iff_restrict hs).mpr hg
  have qf : MemLp (Ω.indicator f) 2 volume := (memLp_indicator_iff_restrict hs).mpr hf
  let p := pg.toLp _
  let q := qf.toLp _
  have ep : ⇑p =ᵐ[volume] Ω.indicator g := pg.coeFn_toLp
  have eq : ⇑q =ᵐ[volume] Ω.indicator f := qf.coeFn_toLp
  let v : ℕ → S n := fun i => ⟨φ i,(hφ i).1,(hφ i).2.1⟩
  have ht : Tendsto (fun i => (v i).G) atTop (𝓝 p) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hl.congr' (Eventually.of_forall fun i => ?_)
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs]
    apply eLpNorm_congr_ae
    filter_upwards [(v i).g,ep] with x a b
    rw [Pi.sub_apply,a,b]
    by_cases h : x ∈ Ω
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
      rfl
    · have he : gradient (v i).f x = 0 := by
        by_contra hn
        exact h ((hφ i).2.2 (gradSupport (v i) hn))
      simp [h,he]
  have hwk : Weak Ω p q := by
    intro w h
    rw [L2.inner_def,L2.inner_def]
    have hi := hw w.f ⟨w.d,w.c,h⟩
    rw [← integral_indicator hs,← integral_indicator hs] at hi
    refine (integral_congr_ae ?_).trans (hi.trans (integral_congr_ae ?_))
    · filter_upwards [ep,w.g] with x a b
      rw [a,b]
      by_cases hx : x ∈ Ω <;> simp [hx]
    · filter_upwards [eq,w.l] with x a b
      rw [a,b]
      by_cases hx : x ∈ Ω <;> simp [hx,mul_comm]
  have hp (e : E n) : Integrable (⇑(P e p)) volume := by
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hb.measure_lt_top⟩
    have ig : Integrable (Ω.indicator g) volume :=
      (integrable_indicator_iff hs).mpr (hg.integrable (by norm_num))
    have he : ⇑(P e p) =ᵐ[volume] fun x => ⟪e,p x⟫_ℝ := coP e p
    exact ((ig.congr ep.symm).const_inner e).congr he.symm
  have hh := mainAux ho hwk v ht hp
  rw [ae_restrict_iff'₀ hm] at hz ⊢
  filter_upwards [hh,hz,ep,eq] with x a b c d hx
  rw [Set.indicator_of_mem (hΓ hx)] at c d
  exact d.symm.trans (a (hΓ hx) (c.trans (b hx)))
