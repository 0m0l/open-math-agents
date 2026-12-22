import OMAStatements.S_mo_438220
import Mathlib

/-!
# A Dirichlet counterexample in the open ball with constant forcing
Source: https://mathoverflow.net/questions/438220
Credit: @Cameron-Lyons

Use the inward unit vector e at the exceptional boundary point −e. Set
z=x+e, r=‖z‖, N=z/r, c=⟪N,e⟫, W=e−cN, t=(1+a)r/(2a). The choice
a=2−n/p is exactly critical for L^(np/(n−p)). In these coordinates

  u = (1−‖x‖²) r^(a−1),
  Du = 2 r^(a−1) (a(c−t)N + W),
  F = 2 r^(a−1) (a(c−t^(2−a))N + β W).

The idea of anisotropic radial and tangential coefficients comes from
N. Meyers (1963), §5, https://www.numdam.org/item/ASNSP_1963_3_17_3_189_0/.
The extra terms here enforce zero boundary values and constant divergence.
A symmetric rank-two modification of a scalar matrix maps Du to F. Using the
divided difference of t ↦ t^(2−a) resolves the simultaneous vanishing at
c=t=1 without introducing a singularity inside the ball. The coefficients
are smooth on the open ball, but do not extend smoothly across −e.
-/

namespace OMA.S_mo_438220

open Filter Set Function MeasureTheory Metric
open scoped Topology BigOperators RealInnerProductSpace ContDiff ENNReal

noncomputable section

/-! ## Parameters, the tangential eigenvalue and a divided difference -/

section

structure Good (n : ℕ) (a : ℝ) : Prop where
  dim : 2 ≤ n
  pos : 0 < a
  lt : a < 1

def scale (a : ℝ) := (1+a)/(2*a)
def beta (n : ℕ) (a : ℝ) := a * (a+(n:ℝ)-2) / ((n:ℝ)-1)
def gam (a : ℝ) := a * scale a ^ (2-a)
def force (n : ℕ) (a : ℝ) := 2 * gam a * (n:ℝ)
def ratio (a : ℝ) := dslope (fun x : ℝ => x ^ (2-a)) 1
def off (a c t : ℝ) := a * (ratio a t - 1) / (1+c)
def tang (n : ℕ) (a c t : ℝ) := beta n a - off a c t * (a*(c-t))

variable {n : ℕ} {a : ℝ}

lemma Good.dimR (h : Good n a) : 2 ≤ (n:ℝ) := by exact_mod_cast h.dim

lemma Good.sc (h : Good n a) : 0 < scale a := by
  have := h.pos; unfold scale; positivity

lemma Good.fp (h : Good n a) : 0 < force n a := by
  have := h.pos
  have hs := h.sc
  have hn : (0:ℝ) < n := by linarith [h.dimR]
  unfold force gam; positivity

lemma Good.be (h : Good n a) : a^2 ≤ beta n a := by
  rw [beta, le_div_iff₀ (by linarith [h.dimR])]
  nlinarith [mul_nonneg (mul_nonneg h.pos.le (sub_nonneg.mpr h.lt.le))
    (show 0 ≤ (n:ℝ)-2 by linarith [h.dimR])]

lemma Good.bp (h : Good n a) : 0 < beta n a :=
  (sq_pos_of_pos h.pos).trans_le h.be

lemma Good.cancel (h : Good n a) :
    beta n a * (a-1) + (a-beta n a)*(a-2+n) = 0 := by
  have : (n:ℝ)-1 ≠ 0 := by linarith [h.dimR]
  unfold beta; field_simp; ring

lemma ratio_id (a t : ℝ) :
    (t-1) * ratio a t = t^(2-a) - 1 := by
  simpa [ratio, smul_eq_mul] using sub_smul_dslope (fun x : ℝ => x^(2-a)) 1 t

lemma ratio_one (a : ℝ) : ratio a 1 = 2-a := by
  rw [ratio, dslope_same]
  simp

lemma ratio_ge (ha : a < 1) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ ratio a t := by
  have hh := ratio_id a t
  rcases ht.eq_or_lt with rfl|ht
  · rw [Real.zero_rpow (by linarith : 2-a ≠ 0)] at hh
    linarith
  rcases lt_trichotomy t 1 with h|rfl|h
  · have he := Real.rpow_le_rpow_of_exponent_ge ht h.le (show (1:ℝ) ≤ 2-a by linarith)
    rw [Real.rpow_one] at he
    nlinarith
  · rw [ratio_one]; linarith
  · have he := Real.rpow_le_rpow_of_exponent_le h.le (show (1:ℝ) ≤ 2-a by linarith)
    rw [Real.rpow_one] at he
    nlinarith

end

/-! ## Removing the singularity at t = 1 and bounding the determinant -/

lemma ratio_smooth (a : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ ∞ (ratio a) t := by
  by_cases h : t = 1
  · subst t
    have ha : AnalyticAt ℝ (fun x : ℝ => x^(2-a)) 1 := by
      refine ((analyticAt_log (by norm_num : (0:ℝ) < 1)).mul
        (analyticAt_const (v := 2-a))).rexp.congr ?_
      filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ) < 1)] with x hx
      exact (Real.rpow_def_of_pos hx _).symm
    obtain ⟨P,hP⟩ := ha
    exact (show AnalyticAt ℝ (ratio a) 1 from
      ⟨_,hP.has_fpower_series_dslope_fslope⟩).contDiffAt
  · have hr : ContDiffAt ℝ ∞ (fun x : ℝ => (x^(2-a)-1)/(x-1)) t :=
      ((Real.contDiffAt_rpow_const_of_ne ht.ne').sub contDiffAt_const).div
        (contDiffAt_id.sub contDiffAt_const) (sub_ne_zero.mpr h)
    apply hr.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds h] with y hy
    rw [ratio, dslope_of_ne _ hy, slope_def_field, Real.one_rpow]

lemma ratio_cont {a t : ℝ} (ha : a < 1) : ContinuousAt (ratio a) t := by
  by_cases h : t = 1
  · exact (ratio_smooth a (show 0 < t by linarith)).continuousAt
  · have hr : ContinuousAt (fun x : ℝ => (x^(2-a)-1)/(x-1)) t :=
      ((Real.continuousAt_rpow_const t (2-a) (Or.inr (by linarith))).sub
        continuousAt_const).div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr h)
    apply hr.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds h] with y hy
    rw [ratio, dslope_of_ne _ hy, slope_def_field, Real.one_rpow]

lemma off_id {a c : ℝ} (t : ℝ) (hc : 0 ≤ c) :
    off a c t * (1+c) = a * (ratio a t - 1) :=
  div_mul_cancel₀ _ (by linarith)

lemma radial_id {a c : ℝ} (t : ℝ) (hc : 0 ≤ c) :
    ratio a t * (a*(c-t)) + off a c t * (1-c^2) = a*(c-t^(2-a)) := by
  linear_combination (1-c) * off_id (a := a) t hc - a * ratio_id a t

lemma det_id (n : ℕ) {a c : ℝ} (t : ℝ) (hc : 0 ≤ c) :
    ratio a t * tang n a c t - (off a c t)^2 * (1-c^2) =
      ratio a t * beta n a - a * off a c t * (c-t^(2-a)) := by
  unfold tang
  linear_combination -off a c t * radial_id (a := a) t hc

lemma determinant {n : ℕ} {a c t : ℝ} (h : Good n a) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    0 < ratio a t * tang n a c t - (off a c t)^2 * (1-c^2) := by
  rw [det_id _ _ hc]
  have hg := ratio_ge h.lt ht
  have ho : 0 ≤ off a c t := by
    unfold off; have := h.pos; have := sub_nonneg.mpr hg; positivity
  have hi : a * off a c t * (c-t^(2-a)) ≤ beta n a * (ratio a t - 1) := calc
    _ ≤ a * off a c t * (1+c) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg h.pos.le ho)
      linarith [Real.rpow_nonneg ht (2-a)]
    _ = a^2 * (ratio a t - 1) := by rw [mul_assoc, off_id _ hc]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.be (sub_nonneg.mpr hg)
  linarith [h.bp]

/-! ## A symmetric matrix in radial and tangential coordinates -/

section

variable {n : ℕ} {e N : Space n} {a t : ℝ}

structure Frame (e N : Space n) : Prop where
  he : ‖e‖ = 1
  hn : ‖N‖ = 1
  hc : 0 ≤ ⟪N,e⟫

def perp (N v : Space n) := v - ⟪N,v⟫ • N

def mat (a : ℝ) (e N : Space n) (t : ℝ) : Space n →L[ℝ] Space n :=
  let c := ⟪N,e⟫
  let W := perp N e
  let P := (innerSL ℝ N).smulRight N
  ratio a t • P + off a c t • ((innerSL ℝ W).smulRight N +
    (innerSL ℝ N).smulRight W) + tang n a c t • (ContinuousLinearMap.id ℝ (Space n) - P)

lemma mat_apply (a : ℝ) (e N : Space n) (t : ℝ) (v : Space n) :
    mat a e N t v = ratio a t • (⟪N,v⟫ • N) +
      off a ⟪N,e⟫ t • (⟪perp N e,v⟫ • N + ⟪N,v⟫ • perp N e) +
      tang n a ⟪N,e⟫ t • perp N v := rfl

lemma symmetric (a : ℝ) (e N : Space n) (t : ℝ) (v w : Space n) :
    ⟪mat a e N t v,w⟫ = ⟪v,mat a e N t w⟫ := by
  simp only [mat_apply, perp, inner_add_left, inner_sub_left, inner_add_right,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm N v,
    real_inner_comm e v]
  ring

lemma Frame.unit (H : Frame e N) : ⟪N,N⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, H.hn, one_pow]

lemma Frame.ortho (H : Frame e N) (v : Space n) : ⟪N,perp N v⟫ = 0 := by
  rw [perp, inner_sub_right, real_inner_smul_right, H.unit]; ring

lemma Frame.dec (H : Frame e N) (v : Space n) :
    ⟪perp N v,perp N v⟫ = ‖v‖^2 - ⟪N,v⟫^2 := by
  simp only [perp, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, H.unit, real_inner_comm N v]
  rw [real_inner_self_eq_norm_sq v]
  ring

lemma Frame.w (H : Frame e N) : ⟪perp N e,perp N e⟫ = 1 - ⟪N,e⟫^2 := by
  rw [H.dec, H.he, one_pow]

lemma Frame.gram (H : Frame e N) (v : Space n) :
    ⟪perp N e,v⟫^2 ≤ (1 - ⟪N,e⟫^2) * (‖v‖^2 - ⟪N,v⟫^2) := by
  have hi : ⟪perp N e,perp N v⟫ = ⟪perp N e,v⟫ := by
    change ⟪perp N e,v-⟪N,v⟫ • N⟫ = _
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm N, H.ortho]; ring
  simpa only [H.w, H.dec v, hi, pow_two] using
    real_inner_mul_inner_self_le (perp N e) (perp N v)

lemma quad (a : ℝ) (e N : Space n) (t : ℝ) (v : Space n) :
    ⟪v, mat a e N t v⟫ = ratio a t * ⟪N,v⟫^2 +
    2 * off a ⟪N,e⟫ t * ⟪perp N e,v⟫ * ⟪N,v⟫ +
    tang n a ⟪N,e⟫ t * (‖v‖^2 - ⟪N,v⟫^2) := by
  have h : ⟪v,perp N v⟫ = ‖v‖^2 - ⟪N,v⟫^2 := by
    rw [perp, inner_sub_right, real_inner_smul_right, real_inner_comm N,
      real_inner_self_eq_norm_sq]; ring
  simp only [mat_apply, inner_add_right, real_inner_smul_right, h,
    real_inner_comm N v, real_inner_comm (perp N e) v]
  ring

end

/-! ## Positivity and the action on the gradient -/

section

lemma quad_pos {g b d c x y L : ℝ} (hg : 0 < g) (hD : 0 < g*d-b^2*(1-c^2))
    (hl : 0 < L) (hx : x^2 ≤ L) (hy : y^2 ≤ (1-c^2)*(L-x^2)) :
    0 < g*x^2 + 2*b*y*x + d*(L-x^2) := by
  rcases hx.eq_or_lt with h|h
  · have h0 : y = 0 := by nlinarith [show L-x^2 = 0 by linarith]
    rw [h0, h]; simpa using mul_pos hg hl
  · apply pos_of_mul_pos_right _ hg.le
    have hi := mul_pos hD (sub_pos.mpr h)
    have hb := mul_le_mul_of_nonneg_left hy (sq_nonneg b)
    nlinarith only [hi,hb,sq_nonneg (g*x+b*y)]

variable {n : ℕ} {e N : Space n} {a t : ℝ}

lemma positive (h : Good n a) (H : Frame e N) (ht : 0 ≤ t) {v : Space n} (hv : ‖v‖ = 1) :
    0 < ⟪v,mat a e N t v⟫ := by
  rw [quad]
  exact quad_pos (by linarith [ratio_ge h.lt ht]) (determinant h H.hc ht)
    (by simp [hv]) (by
      have hp := real_inner_self_nonneg (x := perp N v)
      rw [H.dec] at hp
      linarith) (H.gram v)

lemma acts (_h : Good n a) (H : Frame e N) (t : ℝ) :
    mat a e N t ((a*(⟪N,e⟫-t)) • N + perp N e) =
      (a*(⟪N,e⟫-t^(2-a))) • N + beta n a • perp N e := by
  let x := a*(⟪N,e⟫-t)
  have hr : ⟪N, x • N + perp N e⟫ = x := by
    rw [inner_add_right, real_inner_smul_right, H.unit, H.ortho]; ring
  have hw : ⟪perp N e, x • N + perp N e⟫ = 1 - ⟪N,e⟫^2 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_comm N, H.ortho, H.w]; ring
  have hp : perp N (x • N + perp N e) = perp N e := by
    change x • N + perp N e - ⟪N, x • N + perp N e⟫ • N = _
    rw [hr, add_sub_cancel_left]
  change mat a e N t (x • N + perp N e) = _
  rw [mat_apply, hr, hw, hp, ← radial_id t H.hc]
  unfold tang x; module

end

/-! ## Uniform ellipticity by compactness of the extended parameter range -/

section

variable {n : ℕ} {a : ℝ} {e : Space n}

lemma scaled_quad (M : Space n →L[ℝ] Space n) {l L : ℝ}
    (h : ∀ w : Space n, ‖w‖ = 1 → l ≤ ⟪w,M w⟫ ∧ ⟪w,M w⟫ ≤ L) (v : Space n) :
    l * ‖v‖^2 ≤ ⟪v,M v⟫ ∧ ⟪v,M v⟫ ≤ L * ‖v‖^2 := by
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  have hw : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
  obtain ⟨h₁,h₂⟩ := h _ hw
  rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h₁ h₂
  constructor <;> field_simp at h₁ h₂ ⊢ <;> linarith

lemma quad_cont (h : Good n a) (p : ℝ × Space n × Space n) (hc : 0 ≤ ⟪p.2.1,e⟫) :
    ContinuousAt (fun y : ℝ × Space n × Space n => ⟪y.2.2,mat a e y.2.1 y.1 y.2.2⟫) p := by
  have hx : 1 + ⟪p.2.1,e⟫ ≠ 0 := by linarith
  have hr : ContinuousAt (fun y : ℝ × Space n × Space n => ratio a y.1) p :=
    (ratio_cont h.lt).comp continuousAt_fst
  have ho : ContinuousAt (fun y : ℝ × Space n × Space n => off a ⟪y.2.1,e⟫ y.1) p := by
    unfold off; fun_prop (disch := exact hx)
  have hd : ContinuousAt (fun y : ℝ × Space n × Space n => tang n a ⟪y.2.1,e⟫ y.1) p := by
    unfold tang; fun_prop
  simp only [quad,perp]
  fun_prop

lemma uniform_bounds (h : Good n a) (he : ‖e‖ = 1) :
    ∃ l L : ℝ, 0 < l ∧ ∀ N : Space n, Frame e N → ∀ t ∈ Icc (0:ℝ) (scale a * 2),
      ∀ v : Space n, l * ‖v‖^2 ≤ ⟪v,mat a e N t v⟫ ∧ ⟪v,mat a e N t v⟫ ≤ L * ‖v‖^2 := by
  let S := sphere (0 : Space n) 1
  let K := (Icc (0:ℝ) (scale a * 2)) ×ˢ ((S ∩ {N | 0 ≤ ⟪N,e⟫}) ×ˢ S)
  have hc' : IsClosed {N : Space n | 0 ≤ ⟪N,e⟫} :=
    isClosed_le continuous_const (by fun_prop)
  have hS : IsCompact S := isCompact_sphere _ _
  have hk : IsCompact K := isCompact_Icc.prod ((hS.inter_right hc').prod hS)
  have em : e ∈ S := by simpa [S] using he
  have hne : K.Nonempty := ⟨(0,e,e),⟨le_rfl,by linarith [h.sc]⟩,⟨em,real_inner_self_nonneg (x := e)⟩,em⟩
  let Q := fun p : ℝ × Space n × Space n => ⟪p.2.2,mat a e p.2.1 p.1 p.2.2⟫
  have hc : ContinuousOn Q K := by
    intro p hp
    exact (quad_cont h p (e := e) hp.2.1.2).continuousWithinAt
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn hne hc
  obtain ⟨y,_,hmax⟩ := hk.exists_isMaxOn hne hc
  have eq {z : Space n} : z ∈ S ↔ ‖z‖ = 1 := by simp [S]
  have fx : Frame e x.2.1 := ⟨he,eq.mp hx.2.1.1,hx.2.1.2⟩
  refine ⟨Q x,Q y,positive h fx (t := x.1) (v := x.2.2) hx.1.1 (eq.mp hx.2.2),?_⟩
  intro N H t ht
  apply scaled_quad (mat a e N t) (l := Q x) (L := Q y)
  intro v hv
  have hmem : (t,N,v) ∈ K := ⟨ht,⟨eq.mpr H.hn,H.hc⟩,eq.mpr hv⟩
  change Q x ≤ Q (t,N,v) ∧ Q (t,N,v) ≤ Q y
  exact ⟨hmin hmem,hmax hmem⟩

end

/-! ## The functions on the ball -/

section

variable {n : ℕ}

def unitVec (z : Space n) := ‖z‖⁻¹ • z

def potential (a : ℝ) (e x : Space n) :=
  (1 - ‖x‖^2) * ‖x+e‖ ^ (a-1)

def coeff (a : ℝ) (e x : Space n) :=
  mat a e (unitVec (x+e)) (scale a * ‖x+e‖)

def field (a : ℝ) (e x : Space n) :=
  let z := x+e
  let N := unitVec z
  (2 * ‖z‖^(a-1)) • ((a*(⟪N,e⟫ - scale a * ‖z‖)) • N + perp N e)

def flux (a : ℝ) (e x : Space n) :=
  let z := x+e
  (2:ℝ) • ((beta n a * ‖z‖^(a-1)) • e +
    ((a-beta n a) * ‖z‖^(a-3) * ⟪e,z⟫) • z - gam a • z)

variable {a : ℝ} {e x z : Space n}

lemma unit_len (hz : z ≠ 0) : ‖unitVec z‖ = 1 := by
  have hp := norm_pos_iff.mpr hz
  rw [unitVec, norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']

lemma height (he : ‖e‖ = 1) (x : Space n) :
    1 - ‖x‖^2 = 2 * ⟪e,x+e⟫ - ‖x+e‖^2 := by
  rw [inner_add_right, norm_add_sq_real, real_inner_self_eq_norm_sq, he, real_inner_comm e x]
  ring

lemma nonzero (he : ‖e‖ = 1) (hx : x ∈ ball (0 : Space n) 1) : x ≠ -e := by
  intro hh
  simp [hh, he] at hx

lemma nz_add (hx : x ≠ -e) : x + e ≠ 0 := by
  rwa [Ne, add_eq_zero_iff_eq_neg]

lemma frame (he : ‖e‖ = 1) (hx : x ∈ closedBall (0 : Space n) 1) (hne : x ≠ -e) :
    Frame e (unitVec (x+e)) := by
  refine ⟨he,unit_len (nz_add hne),?_⟩
  rw [unitVec, real_inner_smul_left, real_inner_comm e]
  apply mul_nonneg (by positivity)
  rw [mem_closedBall,dist_zero_right] at hx
  nlinarith [norm_nonneg x, height he x, sq_nonneg ‖x+e‖]

lemma Frame.le (H : Frame e z) : ⟪z,e⟫ ≤ 1 := by
  have hi := real_inner_self_nonneg (x := perp z e)
  rw [H.w] at hi
  nlinarith

lemma dist_bound (he : ‖e‖ = 1) (hx : x ∈ ball (0 : Space n) 1) :
    ‖x+e‖ ≤ 2 := by
  rw [mem_ball,dist_zero_right] at hx
  linarith [norm_add_le x e]

lemma coeff_bounds (h : Good n a) (he : ‖e‖ = 1) :
    ∃ l L : ℝ, 0 < l ∧ ∀ x ∈ ball (0 : Space n) 1, ∀ v w : Space n,
        ⟪coeff a e x v, w⟫ = ⟪v, coeff a e x w⟫ ∧
        l * ‖v‖^2 ≤ ⟪v, coeff a e x v⟫ ∧ ⟪v, coeff a e x v⟫ ≤ L * ‖v‖^2 := by
  obtain ⟨l,L,hl,hb⟩ := uniform_bounds h he
  refine ⟨l,L,hl,?_⟩
  intro x hx v w
  have ht : scale a * ‖x+e‖ ∈ Icc (0:ℝ) (scale a * 2) :=
    ⟨mul_nonneg h.sc.le (norm_nonneg _),mul_le_mul_of_nonneg_left (dist_bound he hx) h.sc.le⟩
  exact ⟨symmetric _ _ _ _ _ _,hb _ (frame he (ball_subset_closedBall hx) (nonzero he hx)) _ ht v⟩

end

/-! ## The flux in Cartesian coordinates -/

section

variable {n : ℕ} {a : ℝ} {e x z : Space n}

lemma powers {r : ℝ} (hr : 0 < r) (b : ℝ) :
    r^(b-2) = r^b / r^2 := by
  rw [Real.rpow_sub hr, Real.rpow_two]

lemma step_pow {r : ℝ} (hr : 0 < r) (a : ℝ) :
    r^(a-3) = r^(a-1) / r^2 := by
  rw [← powers hr, show a-1-2=a-3 by ring]

lemma gam_id (h : Good n a) {r : ℝ} (hr : 0 < r) :
    a * r^(a-1) * (scale a * r)^(2-a) / r = gam a := by
  rw [Real.mul_rpow h.sc.le hr.le, gam,
    show a * r^(a-1) * (scale a ^ (2-a) * r^(2-a)) =
      a * scale a ^ (2-a) * (r^(a-1) * r^(2-a)) by ring,
    ← Real.rpow_add hr, show a-1+(2-a)=1 by ring, Real.rpow_one,
    mul_div_cancel_right₀ _ hr.ne']

lemma flux_eq (h : Good n a) (he : ‖e‖ = 1) (hx : x ∈ ball (0 : Space n) 1) :
    coeff a e x (field a e x) = flux a e x := by
  have H := frame he (ball_subset_closedBall hx) (nonzero he hx)
  have hr := norm_pos_iff.mpr (nz_add (nonzero he hx))
  simp only [field, coeff, map_smul, acts h H]
  simp only [flux, perp, unitVec,
    real_inner_smul_left, real_inner_comm e (x+e)]
  rw [step_pow hr, ← gam_id h hr]
  module

end

/-! ## Smoothness away from the exceptional point -/

section

variable {n : ℕ} {a : ℝ} {e x : Space n}

lemma pow_smooth (b : ℝ) (hx : x ≠ -e) :
    ContDiffAt ℝ ∞ (fun y => ‖y+e‖^b) x := by
  have hp := norm_pos_iff.mpr (nz_add hx)
  exact (Real.contDiffAt_rpow_const_of_ne hp.ne').comp x
    (f := fun y => ‖y+e‖) ((contDiffAt_id.add contDiffAt_const).norm ℝ (nz_add hx))

lemma pot_smooth (a : ℝ) (hx : x ≠ -e) : ContDiffAt ℝ ∞ (potential a e) x :=
  (contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).mul (pow_smooth _ hx)

lemma flux_smooth (a : ℝ) (hx : x ≠ -e) : ContDiffAt ℝ ∞ (flux a e) x := by
  have h1 := pow_smooth (a-1) hx
  have h3 := pow_smooth (a-3) hx
  have hi : ContDiffAt ℝ ∞ (fun y => ⟪e,y+e⟫) x :=
    contDiffAt_const.inner ℝ (contDiffAt_id.add contDiffAt_const)
  unfold flux
  dsimp only
  fun_prop

lemma field_smooth (a : ℝ) (hx : x ≠ -e) : ContDiffAt ℝ ∞ (field a e) x := by
  have h1 := pow_smooth (a-1) hx
  have hr : ContDiffAt ℝ ∞ (fun y => ‖y+e‖) x :=
    (contDiffAt_id.add contDiffAt_const).norm ℝ (nz_add hx)
  have hu : ContDiffAt ℝ ∞ (fun y => unitVec (y+e)) x :=
    (hr.inv (norm_pos_iff.mpr (nz_add hx)).ne').smul (contDiffAt_id.add contDiffAt_const)
  have hi : ContDiffAt ℝ ∞ (fun y => ⟪unitVec (y+e),e⟫) x := hu.inner ℝ contDiffAt_const
  unfold field; dsimp only [perp]
  fun_prop

lemma coeff_smooth (h : Good n a) (he : ‖e‖ = 1) (hx : x ∈ closedBall (0 : Space n) 1)
    (hne : x ≠ -e) (v : Space n) :
    ContDiffAt ℝ ∞ (fun y => coeff a e y v) x := by
  have H := frame he hx hne
  have hm : 1 + ⟪unitVec (x+e),e⟫ ≠ 0 := by linarith [H.hc]
  have hp := norm_pos_iff.mpr (nz_add hne)
  have hr : ContDiffAt ℝ ∞ (fun y => ‖y+e‖) x :=
    (contDiffAt_id.add contDiffAt_const).norm ℝ (nz_add hne)
  have hu : ContDiffAt ℝ ∞ (fun y => unitVec (y+e)) x :=
    (hr.inv hp.ne').smul (contDiffAt_id.add contDiffAt_const)
  have ht : ContDiffAt ℝ ∞ (fun y => scale a * ‖y+e‖) x := contDiffAt_const.mul hr
  have hg : ContDiffAt ℝ ∞ (fun y => ratio a (scale a * ‖y+e‖)) x :=
    (ratio_smooth a (mul_pos h.sc hp)).comp x (f := fun y => scale a * ‖y+e‖) ht
  have hb : ContDiffAt ℝ ∞ (fun y => off a ⟪unitVec (y+e),e⟫ (scale a * ‖y+e‖)) x := by
    unfold off
    exact (contDiffAt_const.mul (hg.sub contDiffAt_const)).div
      (contDiffAt_const.add (hu.inner ℝ contDiffAt_const)) hm
  have hi : ContDiffAt ℝ ∞ (fun y => ⟪unitVec (y+e),e⟫) x := hu.inner ℝ contDiffAt_const
  have hv : ContDiffAt ℝ ∞ (fun y => ⟪unitVec (y+e),v⟫) x := hu.inner ℝ contDiffAt_const
  have hw : ContDiffAt ℝ ∞ (fun y => ⟪e - ⟪unitVec (y+e),e⟫ • unitVec (y+e),v⟫) x :=
    (contDiffAt_const.sub (hi.smul hu)).inner ℝ contDiffAt_const
  have hd : ContDiffAt ℝ ∞ (fun y => tang n a ⟪unitVec (y+e),e⟫ (scale a * ‖y+e‖)) x := by
    unfold tang; fun_prop
  simp only [coeff, mat_apply, perp]
  fun_prop

end

/-! ## Differentiating the potential -/

section

variable {n : ℕ} {a : ℝ} {e x : Space n}

lemma pow_deriv (b : ℝ) (hx : x ≠ -e) :
    HasFDerivAt (fun y => ‖y+e‖^b)
      ((b * ‖x+e‖^(b-2)) • innerSL ℝ (x+e)) x := by
  have hp := norm_pos_iff.mpr (nz_add hx)
  have hf := ((hasFDerivAt_id (𝕜 := ℝ) x).add_const e).norm_sq.sqrt (by
    simp only [id_eq]; positivity)
  simp only [Real.sqrt_sq (norm_nonneg _), id_eq] at hf
  have hg := hf.rpow_const (p := b) (Or.inl hp.ne')
  convert hg using 1
  all_goals try rfl
  ext v
  simp [Real.rpow_sub_one hp.ne', powers hp, innerSL]
  field_simp

lemma dot_field (h : Good n a) (he : ‖e‖ = 1) (hx : x ≠ -e) (v : Space n) :
    ⟪field a e x,v⟫ =
      (1 - ‖x‖^2) * ((a-1) * ‖x+e‖^(a-1-2) * ⟪x+e,v⟫) -
        ‖x+e‖^(a-1) * (2*⟪x,v⟫) := by
  have hp := norm_pos_iff.mpr (nz_add hx)
  have ha := h.pos
  rw [height he, powers hp]
  simp only [field, perp, unitVec, inner_add_left, inner_sub_left,
    real_inner_smul_left, real_inner_comm e x, inner_add_right, scale]
  field_simp
  ring

lemma grad (h : Good n a) (he : ‖e‖ = 1) (hx : x ≠ -e) :
    HasGradientAt (potential a e) (field a e x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.const_sub 1).mul (pow_deriv (a-1) hx)
  convert hd using 1
  all_goals try rfl
  ext v
  rw [InnerProductSpace.toDual_apply_apply, dot_field h he hx]
  simp [innerSL, inner_add_left]
  ring

end

/-! ## Directional derivatives of the flux -/

section

variable {n : ℕ} {a : ℝ} {e x : Space n}

def component (a : ℝ) (e v x : Space n) := ⟪v,flux a e x⟫

lemma comp_smooth (a : ℝ) (v : Space n) (hx : x ≠ -e) :
    ContDiffAt ℝ ∞ (component a e v) x :=
  contDiffAt_const.inner ℝ (flux_smooth a hx)

lemma partial_flux (a : ℝ) {v : Space n} (hv : ‖v‖ = 1) (hx : x ≠ -e) :
    fderiv ℝ (component a e v) x v =
      2 * (((beta n a * (a-1) + (a-beta n a)) * ‖x+e‖^(a-3)) *
          (⟪e,v⟫ * ⟪v,x+e⟫) +
        ((a-beta n a) * (a-3) * ‖x+e‖^(a-3-2) * ⟪e,x+e⟫) *
          (⟪x+e,v⟫ * ⟪v,x+e⟫) +
        ((a-beta n a) * ‖x+e‖^(a-3) * ⟪e,x+e⟫ - gam a)) := by
  have dz := (hasFDerivAt_id (𝕜 := ℝ) x).add_const e
  have dp : HasFDerivAt (fun y => ⟪e,y+e⟫) (innerSL ℝ e) x :=
    (innerSL ℝ e).hasFDerivAt.comp x dz
  have d₁ := ((pow_deriv (a-1) hx).const_mul (beta n a)).smul (hasFDerivAt_const e x)
  have d₂ := (((pow_deriv (a-3) hx).const_mul (a-beta n a)).mul dp).smul dz
  have d₃ := dz.const_smul (gam a)
  have dh := ((d₁.add d₂).sub d₃).const_smul (2:ℝ)
  have df := (innerSL ℝ v).hasFDerivAt.comp x dh
  have hf : HasFDerivAt (component a e v) _ x := df
  rw [hf.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    add_apply, sub_apply,
    ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, Pi.mul_apply, id_eq, smul_eq_mul, smul_zero, zero_add]
  simp only [innerSL_apply_apply, inner_smul_right, inner_add_right, inner_sub_right,
    real_inner_self_eq_norm_sq v, hv, real_inner_comm e v, real_inner_comm v (x+e),
    show a-1-2=a-3 by ring]
  ring

end

/-! ## Cancellation of the nonconstant terms in the divergence -/

section

variable {n : ℕ} {a : ℝ} {e x : Space n}

abbrev basis (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ

lemma sum_partial (h : Good n a) (hx : x ≠ -e) :
    ∑ i : Fin n, fderiv ℝ (component a e (basis n i)) x (basis n i) = -force n a := by
  have hp := norm_pos_iff.mpr (nz_add hx)
  simp_rw [fun i => partial_flux a ((basis n).norm_eq_one i) hx]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, (basis n).sum_inner_mul_inner,
    (basis n).sum_inner_mul_inner, real_inner_self_eq_norm_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, powers hp]
  unfold force
  field_simp
  linear_combination ‖x+e‖^(a-3) * ⟪e,x+e⟫ * h.cancel

lemma basis_expand (v : Space n) (f : Space n →L[ℝ] ℝ) :
    f v = ∑ i : Fin n, ⟪basis n i,v⟫ * f (basis n i) := by
  simpa only [map_sum, map_smul, smul_eq_mul, OrthonormalBasis.repr_apply_apply] using
    (congrArg f ((basis n).sum_repr v)).symm

end

/-! ## Testing against smooth functions with compact support -/

section

variable {n : ℕ} {φ : Space n → ℝ}

lemma compact_integral (hφ : HasCompactSupport φ) (f : Space n → ℝ)
    (hc : ∀ x ∈ tsupport φ, ContinuousAt f x) (hz : ∀ x ∉ tsupport φ, f x = 0) :
    Integrable f := by
  have hs : support f ⊆ tsupport φ := by
    intro x hx
    by_contra h
    exact hx (hz x h)
  exact (integrableOn_iff_integrable_of_support_subset hs).mp
    (ContinuousOn.integrableOn_compact hφ (fun x hx => (hc x hx).continuousWithinAt))

lemma ibp (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {f : Space n → ℝ} (hf : ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ f x) (v : Space n) :
    Integrable (fun x => f x * fderiv ℝ φ x v) ∧
    Integrable (fun x => fderiv ℝ f x v * φ x) ∧
    (∫ x, f x * fderiv ℝ φ x v) = -(∫ x, fderiv ℝ f x v * φ x) := by
  have h1 : Integrable (fun x => f x * fderiv ℝ φ x v) := by
    refine compact_integral hc _ (fun x hx => (hf x hx).continuousAt.mul
      ((hφ.contDiffAt.continuousAt_fderiv (by simp)).clm_apply continuousAt_const)) ?_
    intro x hx
    simp [fderiv_of_notMem_tsupport ℝ hx]
  have h2 : Integrable (fun x => fderiv ℝ f x v * φ x) := by
    refine compact_integral hc _ (fun x hx => (((hf x hx).continuousAt_fderiv
      (by simp)).clm_apply continuousAt_const).mul hφ.continuous.continuousAt) ?_
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  refine ⟨h1,h2,integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2 h1 ?_ ?_ ?_⟩
  · apply compact_integral hc _ (fun x hx => (hf x hx).continuousAt.mul
      hφ.continuous.continuousAt)
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  · exact fun x hx => (hf x hx).differentiableAt (by simp)
  · exact fun x _ => hφ.differentiable (by simp) x

end

lemma weak {n : ℕ} {a : ℝ} {e : Space n} (h : Good n a) (he : ‖e‖ = 1)
    (φ : Space n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ball 0 1) :
    (∫ x in ball (0 : Space n) 1, fderiv ℝ φ x (coeff a e x (field a e x))) =
      ∫ x in ball (0 : Space n) 1, force n a * φ x := by
  let f := fun i => component a e (basis n i)
  have hi (i : Fin n) := ibp hφ hc (f := f i)
    (fun x hx => comp_smooth _ _ (nonzero he (hs hx))) (basis n i)
  have h1 (x : Space n) :
      fderiv ℝ φ x (coeff a e x (field a e x)) =
      ∑ i : Fin n, f i x * fderiv ℝ φ x (basis n i) := by
    by_cases hx : x ∈ tsupport φ
    · rw [flux_eq h he (hs hx)]; exact basis_expand _ _
    · simp [fderiv_of_notMem_tsupport ℝ hx]
  have h2 (x : Space n) :
      (∑ i : Fin n, fderiv ℝ (f i) x (basis n i) * φ x) = -(force n a * φ x) := by
    by_cases hx : x ∈ tsupport φ
    · rw [← Finset.sum_mul, neg_mul_eq_neg_mul]
      exact congrArg (fun y => y * φ x) (sum_partial h (nonzero he (hs hx)))
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        simp [fderiv_of_notMem_tsupport ℝ (mt (@hs x) hx)]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)])]
  simp_rw [h1]
  rw [integral_finsetSum _ (fun i _ => (hi i).1)]
  simp_rw [fun i => (hi i).2.2]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => (hi i).2.1)]
  simp_rw [h2, integral_neg, neg_neg]

/-! ## Boundary behavior and the square integrability of u -/

section

variable {n : ℕ} {a : ℝ} {e x N : Space n}

lemma boundary (a : ℝ) (e : Space n) (x : Space n) (hx : x ∈ sphere (0 : Space n) 1) :
    potential a e x = 0 := by
  rw [mem_sphere, dist_zero_right] at hx
  simp [potential,hx]

lemma pot_bound (a : ℝ) (he : ‖e‖ = 1) (hx : x ∈ closedBall (0 : Space n) 1) :
    ‖potential a e x‖ ≤ 2*‖x+e‖^a := by
  by_cases h : x = -e
  · subst x; rw [boundary a e _ (by simp [he]), norm_zero]; positivity
  have hz := norm_pos_iff.mpr (nz_add h)
  rw [mem_closedBall, dist_zero_right] at hx
  have hn := norm_nonneg x
  have he' : 1-‖x‖ ≤ ‖x+e‖ := by
    simpa [sub_eq_add_neg, he, add_comm] using norm_sub_norm_le e (-x)
  have hi : 1-‖x‖^2 ≤ 2*‖x+e‖ := by nlinarith
  rw [potential, Real.norm_of_nonneg (mul_nonneg (by nlinarith)
    (Real.rpow_nonneg (norm_nonneg _) _)), Real.rpow_sub_one hz.ne']
  calc
    _ ≤ 2*‖x+e‖ * (‖x+e‖^a / ‖x+e‖) := mul_le_mul_of_nonneg_right hi (by positivity)
    _ = _ := by field_simp

lemma pot_cont (h : Good n a) (he : ‖e‖ = 1) :
    ContinuousOn (potential a e) (closedBall 0 1) := by
  intro x _
  by_cases hn : x = -e
  · subst x
    rw [ContinuousWithinAt, boundary a e _ (by simp [he])]
    apply squeeze_zero_norm' (a := fun y => 2*‖y+e‖^a)
    · filter_upwards [self_mem_nhdsWithin] with y hy using pot_bound a he hy
    · have hc : Continuous (fun y => 2*‖y+e‖^a) :=
        continuous_const.mul ((Real.continuous_rpow_const h.pos.le).comp
          (continuous_id.add continuous_const).norm)
      simpa [Real.zero_rpow h.pos.ne'] using
        (hc.continuousWithinAt (x := -e) (s := closedBall 0 1)).tendsto
  · exact (pot_smooth _ hn).continuousAt.continuousWithinAt

lemma pot_mem (h : Good n a) (he : ‖e‖ = 1) :
    MemLp (potential a e) 2 (volume.restrict (ball 0 1)) := by
  have hc := pot_cont h he
  rw [memLp_two_iff_integrable_sq_norm
    ((hc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)]
  exact ((hc.norm.pow 2).integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

lemma field_form (a : ℝ) (e x : Space n) :
    field a e x = (2 * ‖x+e‖^(a-1)) •
      (e - ((1-a)*⟪unitVec (x+e),e⟫ + a*(scale a * ‖x+e‖)) • unitVec (x+e)) := by
  unfold field perp; module

end

/-! ## Two-sided control of the gradient at the singularity -/

section

variable {n : ℕ} {a : ℝ} {e x : Space n}

lemma grad_bounds (h : Good n a) (he : ‖e‖ = 1) (hx : x ∈ ball (0 : Space n) 1) :
    ‖field a e x‖ ≤ (4 + 4*scale a) * ‖x+e‖^(a-1) ∧
    (scale a * ‖x+e‖ ≤ 1/2 → a * ‖x+e‖^(a-1) ≤ ‖field a e x‖) := by
  have H := frame he (ball_subset_closedBall hx) (nonzero he hx)
  let N := unitVec (x+e)
  let t := scale a * ‖x+e‖
  let y := (1-a)*⟪N,e⟫ + a*t
  have ht : 0 ≤ t := mul_nonneg h.sc.le (norm_nonneg _)
  have htu : t ≤ scale a*2 := mul_le_mul_of_nonneg_left (dist_bound he hx) h.sc.le
  have h1 : 0 ≤ y := add_nonneg (mul_nonneg (by linarith [h.lt]) H.hc) (mul_nonneg h.pos.le ht)
  have h2 : y ≤ 1-a + a*t := add_le_add_left
    (mul_le_of_le_one_right (by linarith [h.lt]) H.le) _
  have h3 : ‖y • N‖ = y := by rw [norm_smul_of_nonneg h1, show ‖N‖ = 1 from H.hn,mul_one]
  have hp := Real.rpow_nonneg (norm_nonneg (x+e)) (a-1)
  rw [field_form, norm_smul_of_nonneg (by positivity)]
  change 2*‖x+e‖^(a-1)*‖e-y • N‖ ≤ _ ∧ (t ≤ 1/2 → _ ≤ 2*‖x+e‖^(a-1)*‖e-y • N‖)
  constructor
  · have hb := norm_sub_le e (y • N)
    have hi : 2 * ‖e-y • N‖ ≤ 4 + 4*scale a := by
      nlinarith [h.pos, mul_le_of_le_one_left ht h.lt.le]
    nlinarith only [mul_le_mul_of_nonneg_right hi hp]
  · intro ht'
    have hb := norm_sub_norm_le e (y • N)
    have hi : a ≤ 2 * ‖e-y • N‖ := by
      nlinarith [mul_le_mul_of_nonneg_left ht' h.pos.le]
    nlinarith only [mul_le_mul_of_nonneg_right hi hp]

lemma shifted_power (he : ‖e‖ = 1) (hn : 2 ≤ n) {s : ℝ} (hs : s < n) :
    IntegrableOn (fun x => ‖x+e‖^(-s)) (ball (0 : Space n) 1) := by
  let f := fun z : Space n => ‖z‖^(-s)
  have hd : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hf : LocallyIntegrable f volume := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := s) (by omega) (by rwa [hd])
    · filter_upwards with z
      change ‖‖z‖^(-s)‖ ≤ _
      rw [Real.norm_of_nonneg (by positivity), one_mul]
    · exact (by unfold f; fun_prop : Measurable f).aestronglyMeasurable
  have hi := hf.integrableOn_isCompact (isCompact_closedBall (0 : Space n) 2)
  have hv := ((measurePreserving_add_right volume e).restrict_preimage
    measurableSet_closedBall).integrable_comp hi.aestronglyMeasurable
  apply IntegrableOn.mono_set (show IntegrableOn (f ∘ (fun x => x+e))
    ((fun x => x+e) ⁻¹' closedBall 0 2) volume from hv.mpr hi)
  intro x hx
  simp only [mem_preimage,mem_closedBall,dist_zero_right]
  exact dist_bound he hx

end

/-! ## Finite energy and the balls used to test critical integrability -/

section

variable {n : ℕ} {a : ℝ} {e : Space n}

lemma field_mem (h : Good n a) (he : ‖e‖ = 1) :
    MemLp (field a e) 2 (volume.restrict (ball 0 1)) := by
  have hc : ContinuousOn (field a e) (ball 0 1) :=
    fun _ hx => (field_smooth a (nonzero he hx)).continuousAt.continuousWithinAt
  rw [memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable measurableSet_ball)]
  have hi := shifted_power he h.dim (s := 2*(1-a)) (by linarith [h.dimR,h.pos])
  refine (Integrable.const_mul hi ((4+4*scale a)^2)).mono'
    ((hc.norm.pow 2).aestronglyMeasurable measurableSet_ball) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), show -(2*(1-a))=(a-1)*2 by ring,
    Real.rpow_mul (norm_nonneg _), Real.rpow_two, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (grad_bounds h he hx).1 2

def patch (e : Space n) (δ : ℝ) := ball ((δ-1) • e) δ

lemma patch_inside (he : ‖e‖ = 1) {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1)
    {x : Space n} (hx : x ∈ patch e δ) :
    x ∈ ball (0 : Space n) 1 ∧ ‖x+e‖ ≤ 2*δ := by
  rw [patch,mem_ball,dist_eq_norm] at hx
  have h₁ : ‖(δ-1) • e‖ = 1-δ := by
    rw [norm_smul, he, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
  have h₂ : ‖δ • e‖ = δ := by rw [norm_smul_of_nonneg hd.le, he, mul_one]
  constructor
  · rw [mem_ball,dist_zero_right]
    linarith [norm_sub_norm_le x ((δ-1) • e)]
  · have h := norm_add_le (x - (δ-1) • e) (δ • e)
    rw [show x - (δ-1) • e + δ • e = x + e by module] at h
    linarith

end

/-! ## A lower bound on the critical power on shrinking balls -/

section

variable {n : ℕ} {a : ℝ} {e : Space n}

def inside (n : ℕ) := (volume : Measure (Space n)).restrict (ball 0 1)
def volU (n : ℕ) := volume (ball (0 : Space n) 1)

lemma patch_volume (hn : 2 ≤ n) (he : ‖e‖ = 1) {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) :
    inside n (patch e δ) = ENNReal.ofReal (δ^n) * volU n := by
  have : NeZero n := ⟨by omega⟩
  have hsub : patch e δ ⊆ ball 0 1 := fun _ hx => (patch_inside he hd hu hx).1
  rw [inside, Measure.restrict_apply (show MeasurableSet (patch e δ) from measurableSet_ball),
    inter_eq_left.mpr hsub, patch, Measure.addHaar_ball _ _ hd.le]
  simp [Space,volU]

lemma small_volume (hn : 2 ≤ n) (he : ‖e‖ = 1) :
    Tendsto (inside n ∘ patch e) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun δ : ℝ => δ^n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [zero_pow (by omega : n ≠ 0)] using!
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
        (continuousAt_id.pow n).tendsto (a := (0:ℝ)))
  have hm : volU n ≠ ⊤ := measure_ball_lt_top.ne
  have hv := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ht) (Or.inr hm)
  rw [ENNReal.ofReal_zero, zero_mul] at hv
  apply hv.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with δ hd hu
  exact (patch_volume hn he hd (le_of_lt hu)).symm

lemma lower_power (h : Good n a) (he : ‖e‖ = 1) {s : ℝ}
    (hs : 0 < s) (hs' : (a-1)*s = -(n:ℝ))
    {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (ht : scale a * (2*δ) ≤ 1/2)
    {x : Space n} (hx : x ∈ patch e δ) :
    a^s / (2*δ)^n ≤ ‖field a e x‖^s := by
  obtain ⟨hi,hz⟩ := patch_inside he hd hu hx
  have hp := norm_pos_iff.mpr (nz_add (nonzero he hi))
  have h1 := (grad_bounds h he hi).2
    ((mul_le_mul_of_nonneg_left hz h.sc.le).trans ht)
  have h2 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hp hz (by linarith [h.lt] : a-1 ≤ 0)) h.pos.le
  have h3 := Real.rpow_le_rpow (mul_nonneg h.pos.le
    (Real.rpow_nonneg (by positivity : 0 ≤ 2*δ) _)) (h2.trans h1) hs.le
  rwa [Real.mul_rpow h.pos.le (by positivity), ← Real.rpow_mul (by positivity), hs',
    Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv] at h3

end

/-! ## Contradiction with absolute continuity of the integral -/

lemma field_not_mem {n : ℕ} {a : ℝ} {e : Space n} (h : Good n a)
    (he : ‖e‖ = 1) {s : ℝ} (hs : 0 < s) (hs' : (a-1)*s = -(n:ℝ)) :
    ¬ MemLp (field a e) (ENNReal.ofReal s) (inside n) := by
  intro hmem
  have hi := hmem.integrable_norm_rpow (by exact (ENNReal.ofReal_pos.mpr hs).ne')
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hs.le] at hi
  have hm := hi.tendsto_setIntegral_nhds_zero (small_volume h.dim he)
  have hv : 0 < (volU n).toReal := ENNReal.toReal_pos_iff.mpr
    ⟨measure_ball_pos _ _ zero_lt_one,measure_ball_lt_top⟩
  let C := (volU n).toReal * a^s / (2:ℝ)^n
  have hc : 0 < C := by have := h.pos; unfold C; positivity
  have ht : ∀ᶠ δ : ℝ in 𝓝[>] 0, scale a * (2*δ) < 1/2 :=
    ((show ContinuousAt (fun δ : ℝ => scale a * (2*δ)) 0 by fun_prop).continuousWithinAt).eventually
      (gt_mem_nhds (by norm_num))
  have he₁ : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have he₂ : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨δ, hδ, hlt, hu, ht'⟩ := (he₁.and ((hm.eventually (gt_mem_nhds hc)).and
    (he₂.and ht))).exists
  have hvol := patch_volume h.dim he hδ hu.le
  have hfin : inside n (patch e δ) ≠ ⊤ := by
    rw [hvol]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hge := setIntegral_ge_of_const_le
    (show MeasurableSet (patch e δ) from measurableSet_ball) hfin
    (fun x hx => lower_power h he hs hs' hδ hu.le ht'.le hx) hi.integrableOn
  apply hlt.not_ge
  refine le_trans ?_ hge
  rw [Measure.real_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, mul_pow]
  unfold C
  apply le_of_eq; field_simp

end

end OMA.S_mo_438220

open OMA.S_mo_438220 MeasureTheory Metric

theorem OMA.solution : type_of% @OMA.S_mo_438220.main := by
  intro n hn p hp hp' e he
  have hdim : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hpos : 0 < p := by linarith
  let a := 2-(n:ℝ)/p
  have h : Good n a := by
    refine ⟨hn,sub_pos.mpr ((div_lt_iff₀ hpos).mpr (by linarith)),?_⟩
    have hi := (lt_div_iff₀ hpos).mpr (show (1:ℝ)*p < n by linarith)
    unfold a; linarith
  obtain ⟨l,L,hl,hb⟩ := coeff_bounds h he
  refine ⟨coeff a e,l,L,force n a,potential a e,field a e,hl,h.fp,?_,hb,
    pot_cont h he,boundary a e,fun x hx => grad h he (nonzero he hx),
    pot_mem h he,field_mem h he,?_,weak h he,?_⟩
  · exact fun _ hx hne => ⟨pot_smooth a hne,coeff_smooth h he hx hne⟩
  · have : IsFiniteMeasure (volume.restrict (ball (0 : Space n) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact memLp_const _
  · have hd : 0 < (n:ℝ)-p := by linarith
    have hd' : 0 < (n:ℝ) := by linarith
    apply field_not_mem h he (by positivity)
    unfold a; field_simp; ring
