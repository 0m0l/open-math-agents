import OMAStatements.S_mo_110925
-- Credit: @samuelkahessay
import Mathlib

namespace MO110925

noncomputable section

open CategoryTheory AlgebraicTopology Topology Filter
open scoped Classical

-- From MO110925/WedgeGeometry.lean





/-- Concrete alias for `TopCat.sphere.{0} n`. -/
abbrev Sph (n : ℕ) : TopCat.{0} := TopCat.sphere.{0} n

/-- Construct a point of `Sph n` from a unit vector in `EuclideanSpace ℝ (Fin (n + 1))`. -/
def mkSph {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 1))) (hv : ‖v‖ = 1) : Sph n :=
  ULift.up ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩

/-- Underlying vector in `EuclideanSpace ℝ (Fin (n + 1))` of a point of `Sph n`. -/
def sphVec {n : ℕ} (x : Sph n) : EuclideanSpace ℝ (Fin (n + 1)) := x.down.1

lemma norm_sphVec {n : ℕ} (x : Sph n) : ‖sphVec x‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.down.2

lemma sph_ext {n : ℕ} {x y : Sph n} (h : sphVec x = sphVec y) : x = y := by
  cases x with | up xv =>
  cases y with | up yv =>
  congr 1
  exact Subtype.ext h

lemma continuous_sphVec {n : ℕ} : Continuous (@sphVec n) :=
  continuous_subtype_val.comp continuous_uliftDown

/-- Initial `n` coordinates of a vector in `ℝ^{n+1}`. -/
def initVec {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n => v i.castSucc)

/-- Last coordinate of a vector in `ℝ^{n+1}`. -/
def lastCoord {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  v (Fin.last n)

/-- Glue `(y, t) ∈ ℝ^n × ℝ` into `ℝ^{n+1}`. -/
def glueVec {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin n => y i) t)

lemma initVec_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    initVec v i = v i.castSucc := rfl

lemma glueVec_castSucc {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin n) :
    glueVec y t i.castSucc = y i := by
  simp [glueVec]

lemma glueVec_last {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    glueVec y t (Fin.last n) = t := by
  simp [glueVec]

lemma glueVec_init_last {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 1))) :
    glueVec (initVec v) (lastCoord v) = v := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · exact glueVec_last _ _
  · intro j; exact glueVec_castSucc _ _ j

lemma norm_sq_split {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖v‖ ^ 2 = ‖initVec v‖ ^ 2 + (lastCoord v) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq v, EuclideanSpace.norm_sq_eq (initVec v), Fin.sum_univ_castSucc]
  simp [initVec_apply, lastCoord, Real.norm_eq_abs]

lemma norm_sq_glueVec {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖glueVec y t‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq (glueVec y t), EuclideanSpace.norm_sq_eq y, Fin.sum_univ_castSucc]
  simp [glueVec_castSucc, glueVec_last, Real.norm_eq_abs]

lemma continuous_initVec {n : ℕ} : Continuous (@initVec n) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
    (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i.castSucc)

lemma continuous_lastCoord {n : ℕ} : Continuous (@lastCoord n) :=
  PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) (Fin.last n)

lemma continuous_glueVec {n : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ => glueVec p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp (continuous_pi fun i => ?_)
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]; exact continuous_snd
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp continuous_fst

/-- The south pole `(0, ..., 0, -1)` of `Sph n`. -/
def basePt (n : ℕ) : Sph n :=
  mkSph (glueVec 0 (-1)) (by
    have h : ‖glueVec (0 : EuclideanSpace ℝ (Fin n)) (-1)‖ ^ 2 = 1 := by
      rw [norm_sq_glueVec]; simp
    nlinarith [norm_nonneg (glueVec (0 : EuclideanSpace ℝ (Fin n)) (-1))])

lemma sphVec_basePt {n : ℕ} : sphVec (basePt n) = glueVec 0 (-1) := rfl

lemma lastCoord_basePt {n : ℕ} : lastCoord (sphVec (basePt n)) = -1 :=
  glueVec_last _ _

lemma eq_basePt_iff_lastCoord {n : ℕ} (x : Sph n) :
    x = basePt n ↔ lastCoord (sphVec x) = -1 := by
  constructor
  · rintro rfl; exact lastCoord_basePt
  · intro h
    apply sph_ext
    have hsplit := norm_sq_split (sphVec x)
    rw [norm_sphVec, h] at hsplit
    have hinit : ‖initVec (sphVec x)‖ = 0 := by
      have : ‖initVec (sphVec x)‖ ^ 2 = 0 := by linarith
      nlinarith [norm_nonneg (initVec (sphVec x))]
    have h0 : initVec (sphVec x) = 0 := norm_eq_zero.mp hinit
    rw [← glueVec_init_last (sphVec x), h0, h]
    rfl

lemma lastCoord_mem_Icc {n : ℕ} (x : Sph n) :
    lastCoord (sphVec x) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hsplit := norm_sq_split (sphVec x)
  rw [norm_sphVec] at hsplit
  have hsq : (lastCoord (sphVec x)) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖initVec (sphVec x)‖]
  constructor <;> nlinarith

lemma norm_initVec_sq {n : ℕ} (x : Sph n) :
    ‖initVec (sphVec x)‖ ^ 2 = 1 - (lastCoord (sphVec x)) ^ 2 := by
  have hsplit := norm_sq_split (sphVec x)
  rw [norm_sphVec] at hsplit
  linarith

lemma norm_initVec_eq_sqrt {n : ℕ} (x : Sph n) :
    ‖initVec (sphVec x)‖ = Real.sqrt (1 - (lastCoord (sphVec x)) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_initVec_sq]


/-- Initial-coordinate part of the ball-to-sphere collapse map on `ℝ^n`. -/
def ballToSphInit {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if ‖v‖ = 0 then 0 else (Real.sin (Real.pi * min ‖v‖ 1) / ‖v‖) • v

/-- Vector part of the ball-to-sphere collapse map on `ℝ^n`. -/
def ballToSphVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  glueVec (ballToSphInit v) (Real.cos (Real.pi * min ‖v‖ 1))

lemma norm_ballToSphVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖ballToSphVec v‖ = 1 := by
  have hsq : ‖ballToSphVec v‖ ^ 2 = 1 := by
    unfold ballToSphVec ballToSphInit
    rw [norm_sq_glueVec]
    by_cases hv : ‖v‖ = 0
    · simp [hv]
    · rw [if_neg hv, norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv))]
      have hmul : |Real.sin (Real.pi * min ‖v‖ 1)| / ‖v‖ * ‖v‖ =
          |Real.sin (Real.pi * min ‖v‖ 1)| := div_mul_cancel₀ _ hv
      rw [hmul, sq_abs]
      exact Real.sin_sq_add_cos_sq _
  nlinarith [norm_nonneg (ballToSphVec v)]

/-- Continuous ball-to-sphere collapse map `ℝ^n → Sph n`, sending `{‖v‖ ≥ 1}` to `basePt n`. -/
def ballToSph (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) : Sph n :=
  mkSph (ballToSphVec v) (norm_ballToSphVec v)

lemma ballToSph_of_norm_ge_one {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : 1 ≤ ‖v‖) :
    ballToSph n v = basePt n := by
  apply sph_ext
  change ballToSphVec v = glueVec 0 (-1)
  unfold ballToSphVec ballToSphInit
  have hmin : min ‖v‖ 1 = 1 := min_eq_right hv
  have hne : ‖v‖ ≠ 0 := by linarith
  rw [if_neg hne, hmin, mul_one, Real.sin_pi, zero_div, zero_smul, Real.cos_pi]

lemma norm_sub_basePt_ballToSphVec_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖ballToSphVec v - sphVec (basePt n)‖ ^ 2 = 2 * (1 + Real.cos (Real.pi * min ‖v‖ 1)) := by
  rw [norm_sq_split (ballToSphVec v - sphVec (basePt n))]
  have hinit : initVec (ballToSphVec v - sphVec (basePt n)) = initVec (ballToSphVec v) := by
    ext i
    change ballToSphVec v i.castSucc - glueVec (0 : EuclideanSpace ℝ (Fin n)) (-1) i.castSucc =
      ballToSphVec v i.castSucc
    rw [glueVec_castSucc]; simp
  have hlast : lastCoord (ballToSphVec v - sphVec (basePt n)) =
      Real.cos (Real.pi * min ‖v‖ 1) + 1 := by
    change ballToSphVec v (Fin.last n) - glueVec (0 : EuclideanSpace ℝ (Fin n)) (-1) (Fin.last n) = _
    unfold ballToSphVec
    rw [glueVec_last, glueVec_last]; ring
  rw [hinit, hlast]
  have hns : ‖initVec (ballToSphVec v)‖ ^ 2 = 1 - (Real.cos (Real.pi * min ‖v‖ 1)) ^ 2 := by
    have hsp := norm_sq_split (ballToSphVec v)
    rw [norm_ballToSphVec] at hsp
    have hl : lastCoord (ballToSphVec v) = Real.cos (Real.pi * min ‖v‖ 1) := glueVec_last _ _
    rw [hl] at hsp
    linarith
  linarith

lemma continuous_ballToSphInit {n : ℕ} : Continuous (@ballToSphInit n) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : ‖v‖ = 0
  · have hv0 : v = 0 := norm_eq_zero.mp hv
    subst hv0
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / Real.pi, div_pos hε Real.pi_pos, fun u hu => ?_⟩
    have h0val : ballToSphInit (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
      unfold ballToSphInit; simp
    rw [h0val]
    rw [dist_zero_right] at hu ⊢
    unfold ballToSphInit
    by_cases hu0 : ‖u‖ = 0
    · rw [if_pos hu0, norm_zero]; exact hε
    · rw [if_neg hu0, norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)),
        div_mul_cancel₀ _ hu0]
      have hsin : |Real.sin (Real.pi * min ‖u‖ 1)| ≤ |Real.pi * min ‖u‖ 1| :=
        Real.abs_sin_le_abs
      have hmin_nonneg : 0 ≤ min ‖u‖ 1 := le_min (norm_nonneg u) (by norm_num)
      have hprod : |Real.pi * min ‖u‖ 1| = Real.pi * min ‖u‖ 1 :=
        abs_of_nonneg (mul_nonneg Real.pi_pos.le hmin_nonneg)
      have hlt : Real.pi * min ‖u‖ 1 < ε := by
        have h1 : min ‖u‖ 1 ≤ ‖u‖ := min_le_left _ _
        have h2 : Real.pi * ‖u‖ < ε := by
          have := (lt_div_iff₀ Real.pi_pos).mp hu
          linarith
        nlinarith [Real.pi_pos]
      exact lt_of_le_of_lt (hsin.trans_eq hprod) hlt
  · have hne : ∀ᶠ u in 𝓝 v, ‖u‖ ≠ 0 :=
      continuous_norm.continuousAt.eventually_ne hv
    have hcont : ContinuousAt
        (fun u : EuclideanSpace ℝ (Fin n) => (Real.sin (Real.pi * min ‖u‖ 1) / ‖u‖) • u) v := by
      refine ContinuousAt.smul (ContinuousAt.div ?_ continuous_norm.continuousAt hv) continuousAt_id
      exact Real.continuous_sin.continuousAt.comp
        (continuousAt_const.mul (continuous_norm.continuousAt.min continuousAt_const))
    exact hcont.congr (hne.mono fun u hu => by unfold ballToSphInit; rw [if_neg hu])

lemma continuous_ballToSphVec {n : ℕ} : Continuous (@ballToSphVec n) :=
  continuous_glueVec.comp
    (continuous_ballToSphInit.prodMk
      (Real.continuous_cos.comp (continuous_const.mul (continuous_norm.min continuous_const))))

lemma continuous_ballToSph (n : ℕ) : Continuous (ballToSph n) := by
  change Continuous (fun v => ULift.up
    (⟨ballToSphVec v, mem_sphere_zero_iff_norm.mpr (norm_ballToSphVec v)⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
  exact continuous_uliftUp.comp (continuous_ballToSphVec.subtype_mk _)

/-- Inverse of `ballToSph n` on `Sph n \ {basePt n}`. -/
noncomputable def sphToBall (n : ℕ) (x : Sph n) : EuclideanSpace ℝ (Fin n) :=
  let y := initVec (sphVec x)
  if ‖y‖ = 0 then 0 else (Real.arccos (lastCoord (sphVec x)) / (Real.pi * ‖y‖)) • y

lemma norm_sphToBall {n : ℕ} {x : Sph n} (hx : x ≠ basePt n) :
    ‖sphToBall n x‖ = Real.arccos (lastCoord (sphVec x)) / Real.pi := by
  unfold sphToBall
  dsimp only
  set y := initVec (sphVec x)
  set t := lastCoord (sphVec x)
  by_cases hy : ‖y‖ = 0
  · rw [if_pos hy, norm_zero]
    have hsq := norm_initVec_sq x
    change ‖y‖ ^ 2 = 1 - t ^ 2 at hsq
    rw [hy] at hsq
    have ht : t = 1 ∨ t = -1 := by
      have : t ^ 2 = 1 := by linarith
      exact sq_eq_one_iff.mp this
    rcases ht with ht1 | htm1
    · rw [ht1, Real.arccos_one, zero_div]
    · exact absurd ((eq_basePt_iff_lastCoord x).mpr htm1) hx
  · rw [if_neg hy, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (Real.arccos_nonneg _),
      abs_of_pos (mul_pos Real.pi_pos (lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)))]
    field_simp [Real.pi_ne_zero, hy]

lemma norm_sphToBall_lt_one {n : ℕ} {x : Sph n} (hx : x ≠ basePt n) :
    ‖sphToBall n x‖ < 1 := by
  rw [norm_sphToBall hx, div_lt_one Real.pi_pos]
  have hmem := lastCoord_mem_Icc x
  have hne : lastCoord (sphVec x) ≠ -1 := fun h => hx ((eq_basePt_iff_lastCoord x).mpr h)
  have hgt : -1 < lastCoord (sphVec x) := lt_of_le_of_ne hmem.1 (Ne.symm hne)
  rw [← Real.arccos_neg_one]
  exact Real.strictAntiOn_arccos ⟨le_refl _, by norm_num⟩ hmem hgt

lemma continuousAt_sphToBall {n : ℕ} {x : Sph n} (hx : x ≠ basePt n) :
    ContinuousAt (sphToBall n) x := by
  set y := initVec (sphVec x)
  by_cases hy : ‖y‖ = 0
  · have hval : sphToBall n x = 0 := by unfold sphToBall; simp [y, hy]
    have hsq := norm_initVec_sq x
    change ‖y‖ ^ 2 = 1 - (lastCoord (sphVec x)) ^ 2 at hsq
    rw [hy] at hsq
    have ht1 : lastCoord (sphVec x) = 1 := by
      have : (lastCoord (sphVec x)) ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp this with h1 | hm1
      · exact h1
      · exact absurd ((eq_basePt_iff_lastCoord x).mpr hm1) hx
    rw [ContinuousAt, hval, Metric.tendsto_nhds]
    intro ε hε
    have hcont : ContinuousAt (fun z : Sph n => Real.arccos (lastCoord (sphVec z)) / Real.pi) x :=
      (Real.continuous_arccos.continuousAt.comp
        (continuous_lastCoord.continuousAt.comp continuous_sphVec.continuousAt)).div_const Real.pi
    have hlim : Tendsto (fun z : Sph n => Real.arccos (lastCoord (sphVec z)) / Real.pi) (𝓝 x) (𝓝 0) := by
      simpa [ht1, Real.arccos_one] using hcont.tendsto
    have hne : ∀ᶠ z in 𝓝 x, z ≠ basePt n := by
      have hopen : IsOpen {z : Sph n | sphVec z ≠ sphVec (basePt n)} :=
        isOpen_ne.preimage continuous_sphVec
      exact Filter.Eventually.mono (hopen.mem_nhds (fun h => hx (sph_ext h)))
        (fun z hz h => hz (congrArg sphVec h))
    filter_upwards [hlim.eventually (gt_mem_nhds hε), hne] with z hz hzne
    rw [dist_zero_right, norm_sphToBall hzne]
    exact hz
  · have hne : ∀ᶠ z in 𝓝 x, ‖initVec (sphVec z)‖ ≠ 0 :=
      (continuous_norm.comp (continuous_initVec.comp continuous_sphVec)).continuousAt.eventually_ne hy
    have hcont : ContinuousAt
        (fun z : Sph n =>
          (Real.arccos (lastCoord (sphVec z)) / (Real.pi * ‖initVec (sphVec z)‖)) •
            initVec (sphVec z)) x := by
      refine ContinuousAt.smul
        (f := fun z : Sph n => Real.arccos (lastCoord (sphVec z)) / (Real.pi * ‖initVec (sphVec z)‖))
        (g := fun z : Sph n => initVec (sphVec z)) ?_
        (continuous_initVec.comp continuous_sphVec).continuousAt
      refine ContinuousAt.div ?_ ?_ (mul_ne_zero Real.pi_ne_zero hy)
      · exact Real.continuous_arccos.continuousAt.comp
          (continuous_lastCoord.comp continuous_sphVec).continuousAt
      · exact continuousAt_const.mul
          (continuous_norm.comp (continuous_initVec.comp continuous_sphVec)).continuousAt
    exact hcont.congr (hne.mono fun z hz => by unfold sphToBall; simp [hz])

lemma ballToSph_ne_basePt {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ < 1) :
    ballToSph n v ≠ basePt n := by
  intro h
  rw [eq_basePt_iff_lastCoord] at h
  have hl : lastCoord (sphVec (ballToSph n v)) = Real.cos (Real.pi * min ‖v‖ 1) :=
    glueVec_last _ _
  rw [hl, min_eq_left hv.le] at h
  have h0 : 0 ≤ Real.pi * ‖v‖ := mul_nonneg Real.pi_pos.le (norm_nonneg v)
  have hlt : Real.pi * ‖v‖ < Real.pi := by nlinarith [Real.pi_pos]
  have hlt2 : Real.cos Real.pi < Real.cos (Real.pi * ‖v‖) :=
    Real.strictAntiOn_cos ⟨h0, hlt.le⟩ ⟨Real.pi_pos.le, le_refl _⟩ hlt
  rw [Real.cos_pi, h] at hlt2
  exact lt_irrefl _ hlt2

lemma sphToBall_ballToSph {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ < 1) :
    sphToBall n (ballToSph n v) = v := by
  by_cases hv0 : ‖v‖ = 0
  · have hveq : v = 0 := norm_eq_zero.mp hv0
    subst hveq
    have hy0 : initVec (sphVec (ballToSph n 0)) = 0 := by
      ext i
      change glueVec _ _ i.castSucc = (0 : EuclideanSpace ℝ (Fin n)) i
      rw [glueVec_castSucc]; unfold ballToSphInit; simp
    unfold sphToBall
    dsimp only
    rw [hy0, norm_zero, if_pos rfl]
  · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    have hmin : min ‖v‖ 1 = ‖v‖ := min_eq_left hv.le
    have hsin_pos : 0 < Real.sin (Real.pi * ‖v‖) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hvpos) (by nlinarith [Real.pi_pos])
    have hy : initVec (sphVec (ballToSph n v)) = (Real.sin (Real.pi * ‖v‖) / ‖v‖) • v := by
      ext i
      change glueVec _ _ i.castSucc = _
      rw [glueVec_castSucc]; unfold ballToSphInit; rw [if_neg hv0, hmin]
    have hnormy : ‖initVec (sphVec (ballToSph n v))‖ = Real.sin (Real.pi * ‖v‖) := by
      rw [hy, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hsin_pos, abs_of_pos hvpos,
        div_mul_cancel₀ _ hv0]
    have ht : lastCoord (sphVec (ballToSph n v)) = Real.cos (Real.pi * ‖v‖) := by
      change glueVec _ _ (Fin.last n) = _
      rw [glueVec_last, hmin]
    have harccos : Real.arccos (Real.cos (Real.pi * ‖v‖)) = Real.pi * ‖v‖ :=
      Real.arccos_cos (mul_nonneg Real.pi_pos.le (norm_nonneg v)) (by nlinarith [Real.pi_pos])
    unfold sphToBall
    dsimp only
    rw [hnormy, if_neg hsin_pos.ne', ht, harccos, hy, smul_smul]
    have hcoeff : Real.pi * ‖v‖ / (Real.pi * Real.sin (Real.pi * ‖v‖)) *
        (Real.sin (Real.pi * ‖v‖) / ‖v‖) = 1 := by
      field_simp [Real.pi_ne_zero, hsin_pos.ne', hv0]
    rw [hcoeff, one_smul]

lemma ballToSph_sphToBall {n : ℕ} {x : Sph n} (hx : x ≠ basePt n) :
    ballToSph n (sphToBall n x) = x := by
  set y := initVec (sphVec x)
  set t := lastCoord (sphVec x)
  have hmem := lastCoord_mem_Icc x
  have hlt1 : ‖sphToBall n x‖ < 1 := norm_sphToBall_lt_one hx
  have hnorm_eq : ‖sphToBall n x‖ = Real.arccos t / Real.pi := norm_sphToBall hx
  have hmin : min ‖sphToBall n x‖ 1 = Real.arccos t / Real.pi := by
    rw [min_eq_left hlt1.le, hnorm_eq]
  have hpi_min : Real.pi * min ‖sphToBall n x‖ 1 = Real.arccos t := by
    rw [hmin]; field_simp [Real.pi_ne_zero]
  apply sph_ext
  change ballToSphVec (sphToBall n x) = sphVec x
  rw [← glueVec_init_last (sphVec x)]
  unfold ballToSphVec ballToSphInit
  rw [hpi_min, Real.cos_arccos hmem.1 hmem.2]
  congr 1
  by_cases hy : ‖y‖ = 0
  · have hy0 : y = 0 := norm_eq_zero.mp hy
    have hsb0 : sphToBall n x = 0 := by unfold sphToBall; simp [y, hy]
    rw [if_pos (by simp [hsb0])]
    exact hy0.symm
  · have hsb_ne : ‖sphToBall n x‖ ≠ 0 := by
      rw [hnorm_eq]
      have ht_lt1 : t < 1 := by
        have hsq := norm_initVec_sq x
        change ‖y‖ ^ 2 = 1 - t ^ 2 at hsq
        have hpos : 0 < ‖y‖ ^ 2 := sq_pos_of_ne_zero hy
        nlinarith
      have harc_pos : 0 < Real.arccos t := by
        rw [← Real.arccos_one]
        exact Real.strictAntiOn_arccos hmem ⟨by norm_num, le_refl _⟩ ht_lt1
      exact (div_pos harc_pos Real.pi_pos).ne'
    rw [if_neg hsb_ne]
    have hsin : Real.sin (Real.arccos t) = ‖y‖ := by
      rw [Real.sin_arccos, norm_initVec_eq_sqrt]
    rw [hsin, hnorm_eq]
    change (‖y‖ / (Real.arccos t / Real.pi)) •
      (if ‖y‖ = 0 then (0 : EuclideanSpace ℝ (Fin n)) else
        (Real.arccos t / (Real.pi * ‖y‖)) • y) = y
    rw [if_neg hy, smul_smul]
    have harc_ne : Real.arccos t ≠ 0 := by
      intro h; apply hsb_ne; rw [hnorm_eq, h, zero_div]
    have hcoeff : ‖y‖ / (Real.arccos t / Real.pi) * (Real.arccos t / (Real.pi * ‖y‖)) = 1 := by
      field_simp [Real.pi_ne_zero, hy, harc_ne]
    rw [hcoeff, one_smul]


/-- The `d`-fold wedge of `Sph n` embedded as a subspace of `Fin d → Sph n`. -/
def wedgeSet (n d : ℕ) : Set (Fin d → Sph n) :=
  {w | ∀ i j : Fin d, w i ≠ basePt n → w j ≠ basePt n → i = j}

/-- `Wedge n d` as an object of `TopCat.{0}`. -/
abbrev Wedge (n d : ℕ) : TopCat.{0} := TopCat.of (wedgeSet n d)

/-- Basepoint of `Wedge n d`. -/
def wedgeBase (n d : ℕ) : Wedge n d :=
  ⟨fun _ => basePt n, fun _ _ h => (h rfl).elim⟩

/-- Canonical `k`-th inclusion `Sph n ⟶ Wedge n d`. -/
def wedgeIota (n d : ℕ) (k : Fin d) : Sph n ⟶ Wedge n d :=
  TopCat.ofHom
    { toFun := fun x =>
        ⟨Function.update (fun _ : Fin d => basePt n) k x, by
          intro i j hi hj
          have hik : i = k := by
            by_contra hne
            exact hi (Function.update_of_ne hne x (fun _ : Fin d => basePt n))
          have hjk : j = k := by
            by_contra hne
            exact hj (Function.update_of_ne hne x (fun _ : Fin d => basePt n))
          exact hik.trans hjk.symm⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun j => ?_
        by_cases hjk : j = k
        · subst hjk
          exact continuous_id.congr (fun a : Sph n =>
            (Function.update_self j a (fun _ : Fin d => basePt n)).symm)
        · exact continuous_const.congr (fun a : Sph n =>
            (Function.update_of_ne hjk a (fun _ : Fin d => basePt n)).symm) }

/-- Canonical `k`-th projection `Wedge n d ⟶ Sph n`. -/
def wedgeProj (n d : ℕ) (k : Fin d) : Wedge n d ⟶ Sph n :=
  TopCat.ofHom
    { toFun := fun w => w.1 k
      continuous_toFun := (continuous_apply k).comp continuous_subtype_val }

lemma wedgeIota_comp_proj_self (n d : ℕ) (k : Fin d) :
    wedgeIota n d k ≫ wedgeProj n d k = 𝟙 (Sph n) := by
  ext x
  change Function.update (fun _ => basePt n) k x k = x
  simp

lemma wedgeIota_comp_proj_ne (n d : ℕ) {j k : Fin d} (h : j ≠ k) :
    ∀ x : Sph n, wedgeProj n d k (wedgeIota n d j x) = basePt n := by
  intro x
  change Function.update (fun _ => basePt n) j x k = basePt n
  exact Function.update_of_ne h.symm _ _

/-- The fold map `Wedge n d ⟶ Sph n`. -/
def wedgeFold (n d : ℕ) : Wedge n d ⟶ Sph n :=
  TopCat.ofHom
    { toFun := fun w =>
        if h : ∃ k : Fin d, w.1 k ≠ basePt n then w.1 (Classical.choose h) else basePt n
      continuous_toFun := by
        by_cases hd : d = 0
        · subst hd
          exact (continuous_const (y := basePt n)).congr (fun w : Wedge n 0 => by simp)
        · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
          let g : Wedge n d → Sph n := fun w =>
            if h : ∃ k : Fin d, w.1 k ≠ basePt n then w.1 (Classical.choose h) else basePt n
          have hg_eq : ∀ k : Fin d, ∀ w : Wedge n d,
              (∀ j : Fin d, j ≠ k → w.1 j = basePt n) → g w = w.1 k := by
            intro k w hw
            dsimp only [g]
            by_cases h : ∃ i : Fin d, w.1 i ≠ basePt n
            · rw [dif_pos h]
              have hchoose := Classical.choose_spec h
              have heq : Classical.choose h = k := by
                by_contra hne; exact hchoose (hw _ hne)
              rw [heq]
            · rw [dif_neg h]
              push Not at h
              exact (h k).symm
          let C : Fin d → Set (Wedge n d) := fun k => {w | ∀ j : Fin d, j ≠ k → w.1 j = basePt n}
          have hC_closed : ∀ k : Fin d, IsClosed (C k) := by
            intro k
            have hC_eq : C k = ⋂ j : {j : Fin d // j ≠ k},
                {w : Wedge n d | sphVec (w.1 j.1) = sphVec (basePt n)} := by
              ext w
              simp only [C, Set.mem_iInter, Subtype.forall]
              exact ⟨fun h j hj => congrArg sphVec (h j hj), fun h j hj => sph_ext (h j hj)⟩
            rw [hC_eq]
            refine isClosed_iInter fun j => ?_
            exact isClosed_eq
              (continuous_sphVec.comp ((continuous_apply j.1).comp continuous_subtype_val))
              continuous_const
          have hcover : (⋃ k : Fin d, C k) = Set.univ := by
            ext w
            simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
            by_cases h : ∃ k : Fin d, w.1 k ≠ basePt n
            · rcases h with ⟨k, hk⟩
              refine ⟨k, fun j hjk => ?_⟩
              by_contra hj
              exact hjk (w.2 j k hj hk)
            · push Not at h
              exact ⟨⟨0, hdpos⟩, fun j _ => h j⟩
          change Continuous g
          rw [continuous_iff_isClosed]
          intro s hs
          have hpre : g ⁻¹' s = ⋃ k : Fin d, (C k ∩ (fun w : Wedge n d => w.1 k) ⁻¹' s) := by
            ext w
            simp only [Set.mem_iUnion, Set.mem_inter_iff]
            constructor
            · intro hgw
              have hmem : w ∈ ⋃ k : Fin d, C k := by rw [hcover]; trivial
              rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
              refine ⟨k, hk, ?_⟩
              change w.1 k ∈ s
              rw [← hg_eq k w hk]
              exact hgw
            · rintro ⟨k, hk, hwk⟩
              change g w ∈ s
              rw [hg_eq k w hk]
              exact hwk
          rw [hpre]
          refine isClosed_iUnion_of_finite fun k => (hC_closed k).inter ?_
          exact hs.preimage ((continuous_apply k).comp continuous_subtype_val) }

lemma wedgeFold_apply_of_eq {n d : ℕ} (w : Wedge n d) (k : Fin d)
    (hw : ∀ j : Fin d, j ≠ k → w.1 j = basePt n) :
    wedgeFold n d w = w.1 k := by
  change (if h : ∃ i : Fin d, w.1 i ≠ basePt n then w.1 (Classical.choose h) else basePt n) = w.1 k
  by_cases h : ∃ i : Fin d, w.1 i ≠ basePt n
  · rw [dif_pos h]
    have heq : Classical.choose h = k := by
      by_contra hne; exact Classical.choose_spec h (hw _ hne)
    rw [heq]
  · rw [dif_neg h]; push Not at h; exact (h k).symm

lemma wedgeIota_comp_fold (n d : ℕ) (k : Fin d) :
    wedgeIota n d k ≫ wedgeFold n d = 𝟙 (Sph n) := by
  ext x
  change wedgeFold n d (wedgeIota n d k x) = x
  rw [wedgeFold_apply_of_eq _ k (fun j hj => wedgeIota_comp_proj_ne n d hj.symm x)]
  change Function.update (fun _ : Fin d => basePt n) k x k = x
  exact Function.update_self k x (fun _ : Fin d => basePt n)


/-- Center of the `k`-th disjoint open ball inside `B^n(0, 1)`. -/
noncomputable def pinchCenter (n d : ℕ) (hn : 0 < n) (k : Fin d) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n => if i = ⟨0, hn⟩ then -(1 / 2 : ℝ) + (k.1 : ℝ) / (d : ℝ) else 0)

/-- Common radius `1 / (4 * d)` of the `d` disjoint open balls. -/
noncomputable def pinchRadius (d : ℕ) : ℝ := 1 / (4 * (d : ℝ))

lemma pinchRadius_pos {d : ℕ} (hd : 0 < d) : 0 < pinchRadius d := by
  unfold pinchRadius
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  positivity

lemma pinchRadius_le_quarter {d : ℕ} (hd : 0 < d) : pinchRadius d ≤ 1 / 4 := by
  unfold pinchRadius
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma norm_pinchCenter_le_half (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (k : Fin d) :
    ‖pinchCenter n d hn k‖ ≤ 1 / 2 := by
  have hsq : ‖pinchCenter n d hn k‖ ^ 2 = (-(1 / 2 : ℝ) + (k.1 : ℝ) / (d : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq (pinchCenter n d hn k)]
    have hsum : (∑ i : Fin n, ‖pinchCenter n d hn k i‖ ^ 2) =
        ‖-(1 / 2 : ℝ) + (k.1 : ℝ) / (d : ℝ)‖ ^ 2 := by
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · change ‖if (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ then -(1 / 2 : ℝ) + (k.1 : ℝ) / (d : ℝ) else 0‖ ^ 2 = _
        simp
      · intro i _ hi
        change ‖if i = ⟨0, hn⟩ then -(1 / 2 : ℝ) + (k.1 : ℝ) / (d : ℝ) else (0 : ℝ)‖ ^ 2 = 0
        simp [hi]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum, Real.norm_eq_abs, sq_abs]
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) / d := div_nonneg (Nat.cast_nonneg _) hd'.le
  have hk1 : (k.1 : ℝ) / d < 1 := (div_lt_one hd').mpr (by exact_mod_cast k.2)
  have habs : |-(1 / 2 : ℝ) + (k.1 : ℝ) / d| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith
  have hle : (-(1 / 2 : ℝ) + (k.1 : ℝ) / d) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (-(1 / 2 : ℝ) + (k.1 : ℝ) / d)]
  nlinarith [norm_nonneg (pinchCenter n d hn k)]

lemma dist_pinchCenter_ge {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {j k : Fin d} (hjk : j ≠ k) :
    1 / (d : ℝ) ≤ ‖pinchCenter n d hn j - pinchCenter n d hn k‖ := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcoord : (pinchCenter n d hn j - pinchCenter n d hn k) ⟨0, hn⟩ =
      ((j.1 : ℝ) - (k.1 : ℝ)) / (d : ℝ) := by
    change (-(1 / 2 : ℝ) + (j.1 : ℝ) / d) - (-(1 / 2 : ℝ) + (k.1 : ℝ) / d) = _
    ring
  have hle : |((j.1 : ℝ) - (k.1 : ℝ)) / d| ≤ ‖pinchCenter n d hn j - pinchCenter n d hn k‖ := by
    rw [← hcoord, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (pinchCenter n d hn j - pinchCenter n d hn k) ⟨0, hn⟩
  have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
  have habs_int : (1 : ℝ) ≤ |(j.1 : ℝ) - (k.1 : ℝ)| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have h1 : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hdiv : 1 / (d : ℝ) ≤ |((j.1 : ℝ) - (k.1 : ℝ)) / d| := by
    rw [abs_div, abs_of_pos hd']
    exact div_le_div_of_nonneg_right habs_int hd'.le
  exact hdiv.trans hle

/-- The `k`-th coordinate homotopy `I × Sph n → Sph n` from `pinchCoord k` to `id`. -/
noncomputable def pinchHomotopyFun (n d : ℕ) (hn : 0 < n) (k : Fin d)
    (p : unitInterval × Sph n) : Sph n :=
  let s : ℝ := p.1.1
  let cs := (1 - s) • pinchCenter n d hn k
  let rs := (1 - s) * pinchRadius d + s
  if p.2 = basePt n then basePt n else ballToSph n (rs⁻¹ • (sphToBall n p.2 - cs))

lemma pinchHomotopy_rs_ge {d : ℕ} (hd : 0 < d) (s : unitInterval) :
    pinchRadius d ≤ (1 - (s : ℝ)) * pinchRadius d + (s : ℝ) := by
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hr : pinchRadius d ≤ 1 := (pinchRadius_le_quarter hd).trans (by norm_num)
  nlinarith

lemma pinchHomotopy_rs_le {d : ℕ} (hd : 0 < d) (s : unitInterval) :
    (1 - (s : ℝ)) * pinchRadius d + (s : ℝ) ≤ (1 + 3 * (s : ℝ)) / 4 := by
  have h1s : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
  have hr : pinchRadius d ≤ 1 / 4 := pinchRadius_le_quarter hd
  nlinarith

lemma continuous_pinchHomotopyFun (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (k : Fin d) :
    Continuous (pinchHomotopyFun n d hn k) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, x₀⟩
  by_cases hx0 : x₀ = basePt n
  · subst hx0
    have hval : pinchHomotopyFun n d hn k (s₀, basePt n) = basePt n := by
      unfold pinchHomotopyFun; simp
    rw [ContinuousAt, hval]
    have hvec : Tendsto (fun p : unitInterval × Sph n => sphVec (pinchHomotopyFun n d hn k p))
        (𝓝 (s₀, basePt n)) (𝓝 (sphVec (basePt n))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      -- Near `basePt n`, `1 - ‖sphToBall x‖` is arbitrarily small, forcing `min ‖...‖ 1` near `1`
      -- uniformly in `s ∈ [0, 1]`.
      have hcos_lim : Tendsto (fun r : ℝ => 2 * (1 + Real.cos (Real.pi * min r 1)))
          (𝓝 1) (𝓝 0) := by
        have hc : Continuous (fun r : ℝ => 2 * (1 + Real.cos (Real.pi * min r 1))) :=
          continuous_const.mul (continuous_const.add
            (Real.continuous_cos.comp (continuous_const.mul (continuous_id.min continuous_const))))
        simpa [Real.cos_pi] using hc.tendsto 1
      rcases Metric.tendsto_nhds.mp hcos_lim (ε ^ 2) (sq_pos_of_pos hε) |>
          Metric.eventually_nhds_iff.mp with ⟨δ, hδ, hδ_prop⟩
      have harc_lim : Tendsto (fun x : Sph n => 1 - Real.arccos (lastCoord (sphVec x)) / Real.pi)
          (𝓝 (basePt n)) (𝓝 0) := by
        have hc : Continuous (fun x : Sph n => 1 - Real.arccos (lastCoord (sphVec x)) / Real.pi) :=
          continuous_const.sub ((Real.continuous_arccos.comp
            (continuous_lastCoord.comp continuous_sphVec)).div_const Real.pi)
        have h0 : 1 - Real.arccos (lastCoord (sphVec (basePt n))) / Real.pi = 0 := by
          rw [lastCoord_basePt, Real.arccos_neg_one, div_self Real.pi_ne_zero, sub_self]
        simpa [h0] using hc.tendsto (basePt n)
      have hr0 : 0 < pinchRadius d := pinchRadius_pos hd
      have hsmall : ∀ᶠ p : unitInterval × Sph n in 𝓝 (s₀, basePt n),
          1 - Real.arccos (lastCoord (sphVec p.2)) / Real.pi < δ * pinchRadius d :=
        (harc_lim.comp (continuous_snd.continuousAt (x := (s₀, basePt n)))).eventually
          (gt_mem_nhds (mul_pos hδ hr0))
      filter_upwards [hsmall] with p hp
      rw [dist_eq_norm]
      by_cases hpx : p.2 = basePt n
      · unfold pinchHomotopyFun; dsimp only; rw [if_pos hpx, sub_self, norm_zero]; exact hε
      · unfold pinchHomotopyFun
        dsimp only
        rw [if_neg hpx]
        set s : ℝ := p.1.1
        set cs := (1 - s) • pinchCenter n d hn k
        set rs := (1 - s) * pinchRadius d + s
        set w := rs⁻¹ • (sphToBall n p.2 - cs)
        have hrs_ge : pinchRadius d ≤ rs := pinchHomotopy_rs_ge hd p.1
        have hrs_pos : 0 < rs := lt_of_lt_of_le hr0 hrs_ge
        have hrs_le : rs ≤ (1 + 3 * s) / 4 := pinchHomotopy_rs_le hd p.1
        have hcs_le : ‖cs‖ ≤ (1 - s) / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.1.2.2)]
          have hc := norm_pinchCenter_le_half n d hn hd k
          nlinarith [sub_nonneg.mpr p.1.2.2]
        have hnorm_v : ‖sphToBall n p.2‖ = Real.arccos (lastCoord (sphVec p.2)) / Real.pi :=
          norm_sphToBall hpx
        have hw_lb : 1 - δ < ‖w‖ := by
          have h1 : ‖sphToBall n p.2‖ - ‖cs‖ ≤ ‖sphToBall n p.2 - cs‖ :=
            norm_sub_norm_le _ _
          have h2 : rs - (1 - ‖sphToBall n p.2‖) ≤ ‖sphToBall n p.2 - cs‖ := by
            have hs1 : s ≤ 1 := p.1.2.2
            linarith
          have hw_eq : ‖w‖ = ‖sphToBall n p.2 - cs‖ / rs := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrs_pos, inv_mul_eq_div]
          rw [hw_eq]
          have hdiv : (rs - (1 - ‖sphToBall n p.2‖)) / rs ≤ ‖sphToBall n p.2 - cs‖ / rs :=
            div_le_div_of_nonneg_right h2 hrs_pos.le
          have hgap : (1 - ‖sphToBall n p.2‖) / rs < δ := by
            rw [div_lt_iff₀ hrs_pos]
            have hnonneg : 0 ≤ 1 - ‖sphToBall n p.2‖ :=
              sub_nonneg.mpr (norm_sphToBall_lt_one hpx).le
            rw [hnorm_v] at hnonneg ⊢
            nlinarith
          have hrew : (rs - (1 - ‖sphToBall n p.2‖)) / rs = 1 - (1 - ‖sphToBall n p.2‖) / rs := by
            rw [sub_div, div_self hrs_pos.ne']
          linarith
        have hsq_eq : ‖ballToSphVec w - sphVec (basePt n)‖ ^ 2 =
            2 * (1 + Real.cos (Real.pi * min ‖w‖ 1)) := norm_sub_basePt_ballToSphVec_sq w
        have hsq_lt : ‖ballToSphVec w - sphVec (basePt n)‖ ^ 2 < ε ^ 2 := by
          rw [hsq_eq]
          by_cases hw1 : 1 ≤ ‖w‖
          · rw [min_eq_right hw1, mul_one, Real.cos_pi]; nlinarith [sq_pos_of_pos hε]
          · push Not at hw1
            have hdist : dist ‖w‖ 1 < δ := by
              rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
            have hres := hδ_prop hdist
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
              have := Real.neg_one_le_cos (Real.pi * min ‖w‖ 1); linarith)] at hres
            exact hres
        have hnn : 0 ≤ ‖ballToSphVec w - sphVec (basePt n)‖ := norm_nonneg _
        change ‖ballToSphVec w - sphVec (basePt n)‖ < ε
        nlinarith
    -- Lift convergence in `ℝ^{n+1}` back to `Sph n` (subtype + ULift).
    have hsub : Tendsto (fun p => (pinchHomotopyFun n d hn k p).down)
        (𝓝 (s₀, basePt n)) (𝓝 (basePt n).down) :=
      tendsto_subtype_rng.mpr hvec
    exact continuous_uliftUp.continuousAt.tendsto.comp hsub
  · have hopen : IsOpen {p : unitInterval × Sph n | sphVec p.2 ≠ sphVec (basePt n)} :=
      isOpen_ne.preimage (continuous_sphVec.comp continuous_snd)
    have hne : ∀ᶠ p : unitInterval × Sph n in 𝓝 (s₀, x₀), p.2 ≠ basePt n :=
      Filter.Eventually.mono (hopen.mem_nhds (fun h => hx0 (sph_ext h)))
        (fun p hp h => hp (congrArg sphVec h))
    have hrs_pos : 0 < (1 - (s₀ : ℝ)) * pinchRadius d + (s₀ : ℝ) :=
      lt_of_lt_of_le (pinchRadius_pos hd) (pinchHomotopy_rs_ge hd s₀)
    have hcont : ContinuousAt (fun p : unitInterval × Sph n =>
        ballToSph n (((1 - (p.1 : ℝ)) * pinchRadius d + (p.1 : ℝ))⁻¹ •
          (sphToBall n p.2 - (1 - (p.1 : ℝ)) • pinchCenter n d hn k))) (s₀, x₀) := by
      refine (continuous_ballToSph n).continuousAt.comp ?_
      refine ContinuousAt.smul
        (f := fun p : unitInterval × Sph n => ((1 - (p.1 : ℝ)) * pinchRadius d + (p.1 : ℝ))⁻¹)
        (g := fun p : unitInterval × Sph n =>
          sphToBall n p.2 - (1 - (p.1 : ℝ)) • pinchCenter n d hn k) ?_ ?_
      · refine ContinuousAt.inv₀ ?_ hrs_pos.ne'
        exact ((continuousAt_const.sub (continuous_subtype_val.comp continuous_fst).continuousAt).mul
          continuousAt_const).add (continuous_subtype_val.comp continuous_fst).continuousAt
      · refine ((continuousAt_sphToBall hx0).comp
          (continuous_snd.continuousAt (x := (s₀, x₀)))).sub ?_
        exact (continuousAt_const.sub (continuous_subtype_val.comp continuous_fst).continuousAt).smul
          continuousAt_const
    exact hcont.congr (hne.mono fun p hp => by unfold pinchHomotopyFun; dsimp only; rw [if_neg hp])

/-- The `k`-th pinch coordinate map `Sph n → Sph n`. -/
def pinchCoord (n d : ℕ) (hn : 0 < n) (k : Fin d) (x : Sph n) : Sph n :=
  pinchHomotopyFun n d hn k (0, x)

lemma continuous_pinchCoord (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (k : Fin d) :
    Continuous (pinchCoord n d hn k) :=
  (continuous_pinchHomotopyFun n d hn hd k).comp (continuous_const.prodMk continuous_id)

lemma pinchCoord_mem_wedge (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (x : Sph n) :
    (fun k : Fin d => pinchCoord n d hn k x) ∈ wedgeSet n d := by
  intro i j hi hj
  by_contra hij
  by_cases hx : x = basePt n
  · apply hi; unfold pinchCoord pinchHomotopyFun; dsimp only; rw [if_pos hx]
  · have hi_lt : ‖(pinchRadius d)⁻¹ • (sphToBall n x - pinchCenter n d hn i)‖ < 1 := by
      by_contra hge
      push Not at hge
      apply hi
      unfold pinchCoord pinchHomotopyFun
      dsimp only
      simp only [Set.Icc.coe_zero, sub_zero, one_smul, one_mul, add_zero, if_neg hx]
      exact ballToSph_of_norm_ge_one hge
    have hj_lt : ‖(pinchRadius d)⁻¹ • (sphToBall n x - pinchCenter n d hn j)‖ < 1 := by
      by_contra hge
      push Not at hge
      apply hj
      unfold pinchCoord pinchHomotopyFun
      dsimp only
      simp only [Set.Icc.coe_zero, sub_zero, one_smul, one_mul, add_zero, if_neg hx]
      exact ballToSph_of_norm_ge_one hge
    have hrpos : 0 < pinchRadius d := pinchRadius_pos hd
    have hi_ball : ‖sphToBall n x - pinchCenter n d hn i‖ < pinchRadius d := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrpos, inv_mul_eq_div,
        div_lt_one hrpos] at hi_lt
      exact hi_lt
    have hj_ball : ‖sphToBall n x - pinchCenter n d hn j‖ < pinchRadius d := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrpos, inv_mul_eq_div,
        div_lt_one hrpos] at hj_lt
      exact hj_lt
    have htri : ‖pinchCenter n d hn i - pinchCenter n d hn j‖ ≤
        ‖sphToBall n x - pinchCenter n d hn i‖ + ‖sphToBall n x - pinchCenter n d hn j‖ := by
      have h1 : pinchCenter n d hn i - pinchCenter n d hn j =
          (sphToBall n x - pinchCenter n d hn j) - (sphToBall n x - pinchCenter n d hn i) := by abel
      rw [h1]
      linarith [norm_sub_le (sphToBall n x - pinchCenter n d hn j) (sphToBall n x - pinchCenter n d hn i)]
    have hsep := dist_pinchCenter_ge hn hd hij
    have h2r : 2 * pinchRadius d < 1 / (d : ℝ) := by
      unfold pinchRadius
      have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have : 2 * (1 / (4 * (d : ℝ))) = 1 / (2 * (d : ℝ)) := by ring
      rw [this]
      rw [div_lt_div_iff₀ (by positivity) hd']
      linarith
    linarith

/-- The `d`-fold pinch morphism `Sph n ⟶ Wedge n d`. -/
noncomputable def wedgePinch (n d : ℕ) (hn : 0 < n) (hd : 0 < d) : Sph n ⟶ Wedge n d :=
  TopCat.ofHom
    { toFun := fun x => ⟨fun k => pinchCoord n d hn k x, pinchCoord_mem_wedge n d hn hd x⟩
      continuous_toFun := Continuous.subtype_mk
        (continuous_pi fun k => continuous_pinchCoord n d hn hd k) _ }

/-- Explicit homotopy `wedgePinch ≫ wedgeProj k ≃ 𝟙 (Sph n)`. -/
def proj_comp_pinch_homotopy (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (k : Fin d) :
    TopCat.Homotopy (wedgePinch n d hn hd ≫ wedgeProj n d k) (𝟙 (Sph n)) where
  toFun := pinchHomotopyFun n d hn k
  continuous_toFun := continuous_pinchHomotopyFun n d hn hd k
  map_zero_left := fun _ => rfl
  map_one_left := fun x => by
    unfold pinchHomotopyFun
    dsimp only
    simp only [Set.Icc.coe_one, sub_self, zero_smul, zero_mul, zero_add, inv_one, one_smul, sub_zero]
    by_cases hx : x = basePt n
    · rw [if_pos hx, hx]; rfl
    · rw [if_neg hx]; exact ballToSph_sphToBall hx

/-- The degree-`d` pinch-and-fold self-map `Sph n ⟶ Sph n`. -/
def pinchFold (n d : ℕ) (hn : 0 < n) (hd : 0 < d) : Sph n ⟶ Sph n :=
  wedgePinch n d hn hd ≫ wedgeFold n d

lemma surjective_pinchFold (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    Function.Surjective (pinchFold n d hn hd) := by
  intro y
  by_cases hy : y = basePt n
  · refine ⟨basePt n, ?_⟩
    subst hy
    change wedgeFold n d (wedgePinch n d hn hd (basePt n)) = basePt n
    have h0 : wedgePinch n d hn hd (basePt n) = wedgeBase n d := by
      apply Subtype.ext; funext k
      change pinchCoord n d hn k (basePt n) = basePt n
      unfold pinchCoord pinchHomotopyFun; dsimp only; rw [if_pos rfl]
    rw [h0]
    exact wedgeFold_apply_of_eq (wedgeBase n d) ⟨0, hd⟩ (fun _ _ => rfl)
  · set k0 : Fin d := ⟨0, hd⟩
    set u := sphToBall n y
    have hu : ‖u‖ < 1 := norm_sphToBall_lt_one hy
    set v := pinchCenter n d hn k0 + pinchRadius d • u
    have hv_lt : ‖v‖ < 1 := by
      have hc := norm_pinchCenter_le_half n d hn hd k0
      have hr := pinchRadius_le_quarter hd
      have hrpos := pinchRadius_pos hd
      have hnorm_ru : ‖pinchRadius d • u‖ < pinchRadius d := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos]
        nlinarith
      calc ‖v‖ ≤ ‖pinchCenter n d hn k0‖ + ‖pinchRadius d • u‖ := norm_add_le _ _
        _ < 1 / 2 + pinchRadius d := by linarith
        _ ≤ 1 := by linarith
    set x := ballToSph n v
    have hx_ne : x ≠ basePt n := ballToSph_ne_basePt hv_lt
    have hsb_x : sphToBall n x = v := sphToBall_ballToSph hv_lt
    have hcoord0 : pinchCoord n d hn k0 x = y := by
      unfold pinchCoord pinchHomotopyFun
      dsimp only
      simp only [Set.Icc.coe_zero, sub_zero, one_smul, one_mul, add_zero, if_neg hx_ne, hsb_x]
      have hsub : v - pinchCenter n d hn k0 = pinchRadius d • u := by simp [v]
      rw [hsub, smul_smul, inv_mul_cancel₀ (pinchRadius_pos hd).ne', one_smul]
      exact ballToSph_sphToBall hy
    refine ⟨x, ?_⟩
    change wedgeFold n d (wedgePinch n d hn hd x) = y
    have hother : ∀ j : Fin d, j ≠ k0 → (wedgePinch n d hn hd x).1 j = basePt n := by
      intro j hjk
      by_contra hj
      have h0ne : (wedgePinch n d hn hd x).1 k0 ≠ basePt n := by
        change pinchCoord n d hn k0 x ≠ basePt n; rwa [hcoord0]
      exact hjk ((wedgePinch n d hn hd x).2 j k0 hj h0ne)
    rw [wedgeFold_apply_of_eq _ k0 hother]
    exact hcoord0


/-- Open southern hemisphere `{x ∈ Sph n | x_n < 0}`, a contractible open neighborhood of `basePt n`. -/
def southOpen (n : ℕ) : Set (Sph n) := {x | lastCoord (sphVec x) < 0}

lemma isOpen_southOpen (n : ℕ) : IsOpen (southOpen n) :=
  isOpen_lt (continuous_lastCoord.comp continuous_sphVec) continuous_const

lemma basePt_mem_southOpen (n : ℕ) : basePt n ∈ southOpen n := by
  change lastCoord (sphVec (basePt n)) < 0
  rw [lastCoord_basePt]; norm_num

/-- Radial straight-line retraction of `southOpen n` onto `basePt n`. -/
noncomputable def southRetractVec {n : ℕ} (s : unitInterval) (x : Sph n) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (1 - (s : ℝ)) • sphVec x + (s : ℝ) • sphVec (basePt n)

lemma lastCoord_southRetractVec_neg {n : ℕ} (s : unitInterval) {x : Sph n}
    (hx : x ∈ southOpen n) :
    lastCoord (southRetractVec s x) < 0 := by
  change (1 - (s : ℝ)) * lastCoord (sphVec x) + (s : ℝ) * lastCoord (sphVec (basePt n)) < 0
  rw [lastCoord_basePt]
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have hlt : lastCoord (sphVec x) < 0 := hx
  rcases eq_or_lt_of_le hs0 with h0 | hpos
  · rw [← h0]; linarith
  · nlinarith

lemma southRetractVec_ne_zero {n : ℕ} (s : unitInterval) {x : Sph n} (hx : x ∈ southOpen n) :
    southRetractVec s x ≠ 0 := by
  intro h
  have hlt := lastCoord_southRetractVec_neg s hx
  have h0 : lastCoord (southRetractVec s x) = 0 := by rw [h]; rfl
  linarith

/-- Normalized contraction `I × southOpen n → Sph n` staying inside `southOpen n`. -/
noncomputable def southContract (n : ℕ) (s : unitInterval) (x : Sph n) : Sph n :=
  if h : southRetractVec s x = 0 then basePt n
  else mkSph (‖southRetractVec s x‖⁻¹ • southRetractVec s x) (by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr h),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)])

lemma southContract_mem_southOpen {n : ℕ} (s : unitInterval) {x : Sph n}
    (hx : x ∈ southOpen n) :
    southContract n s x ∈ southOpen n := by
  have hne := southRetractVec_ne_zero s hx
  unfold southContract
  rw [dif_neg hne]
  change ‖southRetractVec s x‖⁻¹ * lastCoord (southRetractVec s x) < 0
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hne)) (lastCoord_southRetractVec_neg s hx)

lemma southContract_zero {n : ℕ} {x : Sph n} (hx : x ∈ southOpen n) :
    southContract n 0 x = x := by
  have hvec : southRetractVec 0 x = sphVec x := by
    unfold southRetractVec; simp
  have hne := southRetractVec_ne_zero 0 hx
  unfold southContract
  rw [dif_neg hne]
  apply sph_ext
  change ‖southRetractVec 0 x‖⁻¹ • southRetractVec 0 x = sphVec x
  rw [hvec, norm_sphVec, inv_one, one_smul]

lemma southContract_one {n : ℕ} {x : Sph n} (hx : x ∈ southOpen n) :
    southContract n 1 x = basePt n := by
  have hvec : southRetractVec 1 x = sphVec (basePt n) := by
    unfold southRetractVec; simp
  have hne := southRetractVec_ne_zero 1 hx
  unfold southContract
  rw [dif_neg hne]
  apply sph_ext
  change ‖southRetractVec 1 x‖⁻¹ • southRetractVec 1 x = sphVec (basePt n)
  rw [hvec, norm_sphVec, inv_one, one_smul]

lemma southContract_basePt {n : ℕ} (s : unitInterval) :
    southContract n s (basePt n) = basePt n := by
  have hvec : southRetractVec s (basePt n) = sphVec (basePt n) := by
    unfold southRetractVec
    rw [← add_smul, sub_add_cancel, one_smul]
  have hne := southRetractVec_ne_zero s (basePt_mem_southOpen n)
  unfold southContract
  rw [dif_neg hne]
  apply sph_ext
  change ‖southRetractVec s (basePt n)‖⁻¹ • southRetractVec s (basePt n) = sphVec (basePt n)
  rw [hvec, norm_sphVec, inv_one, one_smul]

lemma continuousAt_southContract {n : ℕ} (s : unitInterval) {x : Sph n} (hx : x ∈ southOpen n) :
    ContinuousAt (fun p : unitInterval × Sph n => southContract n p.1 p.2) (s, x) := by
  have hopen : IsOpen ((Set.univ : Set unitInterval) ×ˢ southOpen n) :=
    isOpen_univ.prod (isOpen_southOpen n)
  have hmem : (s, x) ∈ (Set.univ : Set unitInterval) ×ˢ southOpen n := ⟨trivial, hx⟩
  have hne : ∀ᶠ p : unitInterval × Sph n in 𝓝 (s, x), southRetractVec p.1 p.2 ≠ 0 :=
    Filter.Eventually.mono (hopen.mem_nhds hmem) fun p hp => southRetractVec_ne_zero p.1 hp.2
  have hcont_rv : Continuous (fun p : unitInterval × Sph n => southRetractVec p.1 p.2) := by
    unfold southRetractVec
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_sphVec.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have hcont_normed : ContinuousAt
      (fun p : unitInterval × Sph n => ‖southRetractVec p.1 p.2‖⁻¹ • southRetractVec p.1 p.2) (s, x) :=
    ((continuous_norm.comp hcont_rv).continuousAt.inv₀
      (norm_ne_zero_iff.mpr (southRetractVec_ne_zero s hx))).smul hcont_rv.continuousAt
  have hcont_vec : ContinuousAt
      (fun p : unitInterval × Sph n => sphVec (southContract n p.1 p.2)) (s, x) :=
    hcont_normed.congr (hne.mono fun p hp => by dsimp only; unfold southContract; rw [dif_neg hp]; rfl)
  have hsub : Tendsto (fun p : unitInterval × Sph n => (southContract n p.1 p.2).down)
      (𝓝 (s, x)) (𝓝 (southContract n s x).down) :=
    tendsto_subtype_rng.mpr hcont_vec.tendsto
  exact continuous_uliftUp.continuousAt.tendsto.comp hsub

/-- Open neighborhood `U_k ⊆ Wedge n d` of the `k`-th sphere. -/
def wedgeOpen (n d : ℕ) (k : Fin d) : Set (Wedge n d) :=
  {w | ∀ j : Fin d, j ≠ k → w.1 j ∈ southOpen n}

/-- Common pairwise intersection `V = ⋂_k U_k ⊆ Wedge n d`. -/
def wedgeInter (n d : ℕ) : Set (Wedge n d) :=
  {w | ∀ j : Fin d, w.1 j ∈ southOpen n}

lemma isOpen_wedgeOpen (n d : ℕ) (k : Fin d) : IsOpen (wedgeOpen n d k) := by
  have heq : wedgeOpen n d k = ⋂ j : {j : Fin d // j ≠ k},
      (fun w : Wedge n d => w.1 j.1) ⁻¹' southOpen n := by
    ext w; simp [wedgeOpen]
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    (isOpen_southOpen n).preimage ((continuous_apply j.1).comp continuous_subtype_val)

lemma isOpen_wedgeInter (n d : ℕ) : IsOpen (wedgeInter n d) := by
  have heq : wedgeInter n d = ⋂ j : Fin d, (fun w : Wedge n d => w.1 j) ⁻¹' southOpen n := by
    ext w; simp [wedgeInter]
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    (isOpen_southOpen n).preimage ((continuous_apply j).comp continuous_subtype_val)

lemma wedgeInter_subset_wedgeOpen (n d : ℕ) (k : Fin d) :
    wedgeInter n d ⊆ wedgeOpen n d k := fun _ hw j _ => hw j

lemma wedgeOpen_inter_eq (n d : ℕ) {j k : Fin d} (hjk : j ≠ k) :
    wedgeOpen n d j ∩ wedgeOpen n d k = wedgeInter n d := by
  ext w
  constructor
  · rintro ⟨hj, hk⟩ i
    by_cases hij : i = j
    · subst hij; exact hk i hjk
    · exact hj i hij
  · intro hw; exact ⟨fun i _ => hw i, fun i _ => hw i⟩

lemma wedgeOpen_cover (n d : ℕ) (hd : 0 < d) :
    (⋃ k : Fin d, wedgeOpen n d k) = Set.univ := by
  ext w
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases h : ∃ k : Fin d, w.1 k ≠ basePt n
  · rcases h with ⟨k, hk⟩
    refine ⟨k, fun j hjk => ?_⟩
    have hj : w.1 j = basePt n := by by_contra hne; exact hjk (w.2 j k hne hk)
    rw [hj]; exact basePt_mem_southOpen n
  · push Not at h
    exact ⟨⟨0, hd⟩, fun j _ => by rw [h j]; exact basePt_mem_southOpen n⟩

lemma wedgeBase_mem_wedgeInter (n d : ℕ) : wedgeBase n d ∈ wedgeInter n d :=
  fun _ => basePt_mem_southOpen n

/-- Subspace `V` as an object of `TopCat.{0}`. -/
abbrev WedgeInterObj (n d : ℕ) : TopCat.{0} := TopCat.of (wedgeInter n d)

/-- Subspace `U_k` as an object of `TopCat.{0}`. -/
abbrev WedgeOpenObj (n d : ℕ) (k : Fin d) : TopCat.{0} := TopCat.of (wedgeOpen n d k)

/-- Inclusion `V ⟶ Wedge n d`. -/
def wedgeInterIncl (n d : ℕ) : WedgeInterObj n d ⟶ Wedge n d :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Inclusion `U_k ⟶ Wedge n d`. -/
def wedgeOpenIncl (n d : ℕ) (k : Fin d) : WedgeOpenObj n d k ⟶ Wedge n d :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Constant map `WedgeInterObj n d ⟶ WedgeInterObj n d` to `wedgeBase n d`. -/
def wedgeInterConst (n d : ℕ) : WedgeInterObj n d ⟶ WedgeInterObj n d :=
  TopCat.ofHom ⟨fun _ => ⟨wedgeBase n d, wedgeBase_mem_wedgeInter n d⟩, continuous_const⟩

lemma continuous_wedgeInter_coord (n d : ℕ) (j : Fin d) :
    Continuous (fun w : WedgeInterObj n d => w.1.1 j) :=
  (continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)

lemma continuous_wedgeOpen_coord (n d : ℕ) (k j : Fin d) :
    Continuous (fun w : WedgeOpenObj n d k => w.1.1 j) :=
  (continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)

def wedgeInterContractFun (n d : ℕ) (p : unitInterval × WedgeInterObj n d) : WedgeInterObj n d :=
  ⟨⟨fun j => southContract n p.1 (p.2.1.1 j), by
    intro i j hi hj
    dsimp only at hi hj
    have hi' : p.2.1.1 i ≠ basePt n := fun h => hi (by rw [h, southContract_basePt])
    have hj' : p.2.1.1 j ≠ basePt n := fun h => hj (by rw [h, southContract_basePt])
    exact p.2.1.2 i j hi' hj'⟩,
    fun j => southContract_mem_southOpen p.1 (p.2.2 j)⟩

lemma continuous_southContract_comp {α : Type*} [TopologicalSpace α] {n : ℕ}
    {f : α → unitInterval} {g : α → Sph n}
    (hf : Continuous f) (hg : Continuous g) (hmem : ∀ a, g a ∈ southOpen n) :
    Continuous (fun a => southContract n (f a) (g a)) := by
  rw [continuous_iff_continuousAt]
  intro a
  exact (continuousAt_southContract (f a) (hmem a)).comp
    (f := fun x => (f x, g x)) (hf.continuousAt.prodMk hg.continuousAt)

lemma continuous_wedgeInterContractFun (n d : ℕ) : Continuous (wedgeInterContractFun n d) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
  exact continuous_southContract_comp continuous_fst
    ((continuous_wedgeInter_coord n d j).comp continuous_snd) (fun p => p.2.2 j)

/-- Explicit contraction of `WedgeInterObj n d` onto `wedgeBase n d`. -/
def wedgeInter_contract_homotopy (n d : ℕ) :
    TopCat.Homotopy (𝟙 (WedgeInterObj n d)) (wedgeInterConst n d) where
  toFun := wedgeInterContractFun n d
  continuous_toFun := continuous_wedgeInterContractFun n d
  map_zero_left := fun w => by
    apply Subtype.ext; apply Subtype.ext; funext j
    exact southContract_zero (w.2 j)
  map_one_left := fun w => by
    apply Subtype.ext; apply Subtype.ext; funext j
    exact southContract_one (w.2 j)

lemma pathConnectedSpace_wedgeInter (n d : ℕ) : PathConnectedSpace (WedgeInterObj n d) := by
  refine ⟨⟨⟨wedgeBase n d, wedgeBase_mem_wedgeInter n d⟩⟩, fun x y => ?_⟩
  have h1 : Joined x ⟨wedgeBase n d, wedgeBase_mem_wedgeInter n d⟩ :=
    ⟨{ toFun := fun s => wedgeInterContractFun n d (s, x)
       continuous_toFun := (continuous_wedgeInterContractFun n d).comp
         (continuous_id.prodMk continuous_const)
       source' := (wedgeInter_contract_homotopy n d).map_zero_left x
       target' := (wedgeInter_contract_homotopy n d).map_one_left x }⟩
  have h2 : Joined y ⟨wedgeBase n d, wedgeBase_mem_wedgeInter n d⟩ :=
    ⟨{ toFun := fun s => wedgeInterContractFun n d (s, y)
       continuous_toFun := (continuous_wedgeInterContractFun n d).comp
         (continuous_id.prodMk continuous_const)
       source' := (wedgeInter_contract_homotopy n d).map_zero_left y
       target' := (wedgeInter_contract_homotopy n d).map_one_left y }⟩
  exact h1.trans h2.symm

def wedgeOpenSelfFun (n d : ℕ) (k : Fin d) (p : unitInterval × WedgeOpenObj n d k) : Wedge n d :=
  ⟨fun j => if j = k then p.2.1.1 k else southContract n p.1 (p.2.1.1 j), by
    intro i j hi hj
    dsimp only at hi hj
    have hi' : p.2.1.1 i ≠ basePt n := by
      by_cases hik : i = k
      · subst hik; simpa using hi
      · rw [if_neg hik] at hi; exact fun h => hi (by rw [h, southContract_basePt])
    have hj' : p.2.1.1 j ≠ basePt n := by
      by_cases hjk : j = k
      · subst hjk; simpa using hj
      · rw [if_neg hjk] at hj; exact fun h => hj (by rw [h, southContract_basePt])
    exact p.2.1.2 i j hi' hj'⟩

lemma continuous_wedgeOpenSelfFun (n d : ℕ) (k : Fin d) : Continuous (wedgeOpenSelfFun n d k) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  by_cases hjk : j = k
  · subst hjk
    simp only [ite_true]
    exact (continuous_wedgeOpen_coord n d j j).comp continuous_snd
  · simp only [if_neg hjk]
    exact continuous_southContract_comp continuous_fst
      ((continuous_wedgeOpen_coord n d k j).comp continuous_snd) (fun p => p.2.2 j hjk)

/-- Homotopy on `U_k`: `incl_k ≃ incl_k ≫ proj k ≫ iota k`. -/
def wedgeOpen_self_homotopy (n d : ℕ) (k : Fin d) :
    TopCat.Homotopy (wedgeOpenIncl n d k)
      (wedgeOpenIncl n d k ≫ wedgeProj n d k ≫ wedgeIota n d k) where
  toFun := wedgeOpenSelfFun n d k
  continuous_toFun := continuous_wedgeOpenSelfFun n d k
  map_zero_left := fun w => by
    apply Subtype.ext; funext j
    change (if j = k then w.1.1 k else southContract n 0 (w.1.1 j)) = w.1.1 j
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, southContract_zero (w.2 j hjk)]
  map_one_left := fun w => by
    apply Subtype.ext; funext j
    change (if j = k then w.1.1 k else southContract n 1 (w.1.1 j)) =
      Function.update (fun _ => basePt n) k (w.1.1 k) j
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, southContract_one (w.2 j hjk)]

/-- Constant map `WedgeOpenObj n d k ⟶ Wedge n d` to `wedgeBase n d`. -/
def wedgeOpenConstBase (n d : ℕ) (k : Fin d) : WedgeOpenObj n d k ⟶ Wedge n d :=
  TopCat.ofHom ⟨fun _ => wedgeBase n d, continuous_const⟩

def wedgeOpenOtherFun (n d : ℕ) (j k : Fin d) (p : unitInterval × WedgeOpenObj n d k) : Wedge n d :=
  wedgeIota n d j (southContract n p.1 (p.2.1.1 j))

lemma continuous_wedgeOpenOtherFun (n d : ℕ) {j k : Fin d} (hjk : j ≠ k) :
    Continuous (wedgeOpenOtherFun n d j k) :=
  (wedgeIota n d j).hom.continuous.comp
    (continuous_southContract_comp continuous_fst
      ((continuous_wedgeOpen_coord n d k j).comp continuous_snd) (fun p => p.2.2 j hjk))

/-- Homotopy on `U_k` for `j ≠ k`: `incl_k ≫ proj j ≫ iota j ≃ const wedgeBase`. -/
def wedgeOpen_other_homotopy (n d : ℕ) {j k : Fin d} (hjk : j ≠ k) :
    TopCat.Homotopy (wedgeOpenIncl n d k ≫ wedgeProj n d j ≫ wedgeIota n d j)
      (wedgeOpenConstBase n d k) where
  toFun := wedgeOpenOtherFun n d j k
  continuous_toFun := continuous_wedgeOpenOtherFun n d hjk
  map_zero_left := fun w => by
    change wedgeIota n d j (southContract n 0 (w.1.1 j)) = wedgeIota n d j (w.1.1 j)
    rw [southContract_zero (w.2 j hjk)]
  map_one_left := fun w => by
    change wedgeIota n d j (southContract n 1 (w.1.1 j)) = wedgeBase n d
    rw [southContract_one (w.2 j hjk)]
    apply Subtype.ext; funext i
    change Function.update (fun _ : Fin d => basePt n) j (basePt n) i = basePt n
    simp



-- From MO110925/BarycentricSubdiv.lean






/-- Standard topological `k`-simplex `SimplexCategory.toTop.obj [k]`. -/
abbrev ΔTop (k : ℕ) : TopCat.{0} :=
  SimplexCategory.toTop.{0}.obj (SimplexCategory.mk k)

/-- Type of singular `k`-simplices in `X : TopCat.{0}`. -/
abbrev SingSimp (X : TopCat.{0}) (k : ℕ) : Type 0 :=
  (TopCat.toSSet.{0}.obj X).obj (Opposite.op (SimplexCategory.mk k))

/-- Extract the underlying morphism `ΔTop k ⟶ X` of a singular `k`-simplex. -/
def singHom {X : TopCat.{0}} {k : ℕ} (σ : SingSimp X k) : ΔTop k ⟶ X :=
  σ.down

/-- Construct a singular `k`-simplex from a morphism `ΔTop k ⟶ X`. -/
def mkSingSimp {X : TopCat.{0}} {k : ℕ} (f : ΔTop k ⟶ X) : SingSimp X k :=
  ULift.up f

lemma singHom_mkSingSimp {X : TopCat.{0}} {k : ℕ} (f : ΔTop k ⟶ X) :
    singHom (mkSingSimp f) = f := rfl

lemma singSimp_ext {X : TopCat.{0}} {k : ℕ} {σ τ : SingSimp X k}
    (h : singHom σ = singHom τ) : σ = τ :=
  ULift.ext _ _ h

/-- Underlying point evaluation of a singular `k`-simplex on `stdSimplex ℝ (Fin (k + 1))`. -/
def singEval {X : TopCat.{0}} {k : ℕ} (σ : SingSimp X k)
    (t : stdSimplex ℝ (Fin (k + 1))) : X :=
  singHom σ (ULift.up t)

lemma continuous_singEval {X : TopCat.{0}} {k : ℕ} (σ : SingSimp X k) :
    Continuous (singEval σ) :=
  (singHom σ).hom.continuous.comp continuous_uliftUp

/-- Concrete `ℤ`-module of singular `k`-chains in `X`. -/
abbrev SChain (X : TopCat.{0}) (k : ℕ) : Type 0 :=
  SingSimp X k →₀ ℤ

/-- Mathlib's singular chain complex with `ℤ` coefficients. -/
abbrev singChain (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj X

/-- Morphism of singular chain complexes induced by `f : X ⟶ Y`. -/
abbrev singChainMap {X Y : TopCat.{0}} (f : X ⟶ Y) : singChain X ⟶ singChain Y :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map f

/-- `i`-th face of a singular `(k + 1)`-simplex. -/
def singFace {X : TopCat.{0}} {k : ℕ} (i : Fin (k + 2)) (σ : SingSimp X (k + 1)) :
    SingSimp X k :=
  (TopCat.toSSet.{0}.obj X).δ i σ

/-- Pushforward of a singular `k`-simplex along `f : X ⟶ Y`. -/
def singSimpMap {X Y : TopCat.{0}} (f : X ⟶ Y) {k : ℕ} (σ : SingSimp X k) :
    SingSimp Y k :=
  (TopCat.toSSet.{0}.map f).app (Opposite.op (SimplexCategory.mk k)) σ

lemma singHom_singSimpMap {X Y : TopCat.{0}} (f : X ⟶ Y) {k : ℕ} (σ : SingSimp X k) :
    singHom (singSimpMap f σ) = singHom σ ≫ f := rfl

lemma singHom_singFace {X : TopCat.{0}} {k : ℕ} (i : Fin (k + 2)) (σ : SingSimp X (k + 1)) :
    singHom (singFace i σ) = SimplexCategory.toTop.{0}.map (SimplexCategory.δ i) ≫ singHom σ := rfl

lemma singSimpMap_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) {k : ℕ} (σ : SingSimp X k) :
    singSimpMap (f ≫ g) σ = singSimpMap g (singSimpMap f σ) := by
  apply singSimp_ext
  exact (Category.assoc (singHom σ) f g).symm

lemma singSimpMap_id {X : TopCat.{0}} {k : ℕ} (σ : SingSimp X k) :
    singSimpMap (𝟙 X) σ = σ := by
  apply singSimp_ext
  exact Category.comp_id (singHom σ)

lemma singSimpMap_face {X Y : TopCat.{0}} (f : X ⟶ Y) {k : ℕ} (i : Fin (k + 2))
    (σ : SingSimp X (k + 1)) :
    singFace i (singSimpMap f σ) = singSimpMap f (singFace i σ) := by
  apply singSimp_ext
  rw [singHom_singFace, singHom_singSimpMap, singHom_singSimpMap, singHom_singFace, Category.assoc]

/-- Pushforward of concrete singular chains along `f : X ⟶ Y`. -/
def sChainMap {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) : SChain X k →ₗ[ℤ] SChain Y k :=
  Finsupp.lmapDomain ℤ ℤ (singSimpMap f)

lemma sChainMap_single {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) (σ : SingSimp X k) (a : ℤ) :
    sChainMap f k (Finsupp.single σ a) = Finsupp.single (singSimpMap f σ) a := by
  rw [sChainMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma sChainMap_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (k : ℕ) (c : SChain X k) :
    sChainMap (f ≫ g) k c = sChainMap g k (sChainMap f k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a => simp [sChainMap_single, singSimpMap_comp]

lemma sChainMap_id {X : TopCat.{0}} (k : ℕ) (c : SChain X k) :
    sChainMap (𝟙 X) k c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a => simp [sChainMap_single, singSimpMap_id]

/-- Boundary map on concrete singular chains `SChain X (k + 1) →ₗ[ℤ] SChain X k`. -/
def sChainBdry (X : TopCat.{0}) (k : ℕ) : SChain X (k + 1) →ₗ[ℤ] SChain X k :=
  Finsupp.linearCombination ℤ fun σ : SingSimp X (k + 1) =>
    ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (singFace i σ) (1 : ℤ)

lemma sChainBdry_single (X : TopCat.{0}) (k : ℕ) (σ : SingSimp X (k + 1)) :
    sChainBdry X k (Finsupp.single σ 1) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (singFace i σ) (1 : ℤ) := by
  simp [sChainBdry]

lemma sChainMap_bdry {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) (c : SChain X (k + 1)) :
    sChainBdry Y k (sChainMap f (k + 1) c) = sChainMap f k (sChainBdry X k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
    rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    rw [sChainMap_single, sChainBdry_single, sChainBdry_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, sChainMap_single, singSimpMap_face]

/-- Augmentation `ε : SChain X 0 →ₗ[ℤ] ℤ` summing coefficients. -/
def sChainAug (X : TopCat.{0}) : SChain X 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun _ : SingSimp X 0 => (1 : ℤ))

lemma sChainAug_single (X : TopCat.{0}) (σ : SingSimp X 0) :
    sChainAug X (Finsupp.single σ 1) = 1 := by
  simp [sChainAug]

lemma sChainAug_bdry (X : TopCat.{0}) (c : SChain X 1) :
    sChainAug X (sChainBdry X 0 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
    rw [h1, map_zsmul, map_zsmul]
    have h0 : sChainAug X (sChainBdry X 0 (Finsupp.single σ 1)) = 0 := by
      rw [sChainBdry_single, Fin.sum_univ_two]
      simp [sChainAug_single]
    rw [h0, smul_zero]

/-- Generator `ι σ 1` inside `↥((singChain X).X k)`. -/
def singIota (X : TopCat.{0}) (k : ℕ) (σ : SingSimp X k) : ↥((singChain X).X k) :=
  (Limits.Sigma.ι (fun _ : SingSimp X k => ModuleCat.of ℤ ℤ) σ) (1 : ℤ)

/-- Linear map `SChain X k →ₗ[ℤ] ↥((singChain X).X k)` sending `single σ 1 ↦ singIota X k σ`. -/
def chainToObj (X : TopCat.{0}) (k : ℕ) : SChain X k →ₗ[ℤ] ↥((singChain X).X k) :=
  Finsupp.linearCombination ℤ (singIota X k)

/-- Categorical inverse `(singChain X).X k ⟶ ModuleCat.of ℤ (SChain X k)`. -/
def objToChainHom (X : TopCat.{0}) (k : ℕ) :
    (singChain X).X k ⟶ ModuleCat.of ℤ (SChain X k) :=
  Limits.Sigma.desc fun σ : SingSimp X k =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (SChain X k) (Finsupp.single σ (1 : ℤ)))

lemma objToChain_chainToObj (X : TopCat.{0}) (k : ℕ) (c : SChain X k) :
    objToChainHom X k (chainToObj X k c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
    rw [h1, LinearMap.map_smul, (objToChainHom X k).hom.map_smul]
    congr 1
    have hval : chainToObj X k (Finsupp.single σ 1) = singIota X k σ := by
      unfold chainToObj
      rw [Finsupp.linearCombination_single]
      exact @MulAction.one_smul ℤ ↥((singChain X).X k) _ ((singChain X).X k).isModule.toMulAction _
    rw [hval]
    have hcomp : Limits.Sigma.ι (fun _ : SingSimp X k => ModuleCat.of ℤ ℤ) σ ≫ objToChainHom X k =
        ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (SChain X k) (Finsupp.single σ (1 : ℤ))) :=
      Limits.Sigma.ι_desc _ σ
    have hev := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (SChain X k) => f.hom (1 : ℤ)) hcomp
    simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul] at hev
    exact hev

lemma chainToObj_objToChain (X : TopCat.{0}) (k : ℕ) (x : ↥((singChain X).X k)) :
    chainToObj X k (objToChainHom X k x) = x := by
  let g : (∐ fun _ : SingSimp X k => ModuleCat.of ℤ ℤ) ⟶
      (∐ fun _ : SingSimp X k => ModuleCat.of ℤ ℤ) :=
    objToChainHom X k ≫ ModuleCat.ofHom (chainToObj X k)
  have hcomp : g = 𝟙 (∐ fun _ : SingSimp X k => ModuleCat.of ℤ ℤ) := by
    apply Limits.Sigma.hom_ext
    intro σ
    rw [Category.comp_id]
    change (Limits.Sigma.ι (fun _ : SingSimp X k => ModuleCat.of ℤ ℤ) σ ≫ objToChainHom X k) ≫
        ModuleCat.ofHom (chainToObj X k) =
      Limits.Sigma.ι (fun _ : SingSimp X k => ModuleCat.of ℤ ℤ) σ
    have h1 : Limits.Sigma.ι (fun _ : SingSimp X k => ModuleCat.of ℤ ℤ) σ ≫ objToChainHom X k =
        ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (SChain X k) (Finsupp.single σ (1 : ℤ))) :=
      Limits.Sigma.ι_desc _ σ
    rw [h1]
    ext
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.toSpanSingleton_apply, one_smul]
    unfold chainToObj
    rw [Finsupp.linearCombination_single]
    exact @MulAction.one_smul ℤ ↥((singChain X).X k) _ ((singChain X).X k).isModule.toMulAction _
  have hev := congrArg
    (fun f : (∐ fun _ : SingSimp X k => ModuleCat.of ℤ ℤ) ⟶
        (∐ fun _ : SingSimp X k => ModuleCat.of ℤ ℤ) => f.hom x) hcomp
  simp only [g, ModuleCat.hom_id] at hev
  exact hev

/-- Canonical `LinearEquiv` between `SChain X k` and `↥((singChain X).X k)`. -/
def chainIso (X : TopCat.{0}) (k : ℕ) : SChain X k ≃ₗ[ℤ] ↥((singChain X).X k) :=
  LinearEquiv.ofLinearMap (chainToObj X k) (objToChainHom X k).hom
    (LinearMap.ext (chainToObj_objToChain X k))
    (LinearMap.ext (objToChain_chainToObj X k))

lemma chainIso_apply_single (X : TopCat.{0}) (k : ℕ) (σ : SingSimp X k) :
    chainIso X k (Finsupp.single σ 1) = singIota X k σ := by
  change chainToObj X k (Finsupp.single σ 1) = singIota X k σ
  unfold chainToObj
  rw [Finsupp.linearCombination_single]
  exact @MulAction.one_smul ℤ ↥((singChain X).X k) _ ((singChain X).X k).isModule.toMulAction _

lemma singChain_d_comp_iota (X : TopCat.{0}) (k : ℕ) (σ : SingSimp X (k + 1)) :
    ((singChain X).d (k + 1) k) (singIota X (k + 1) σ) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • singIota X k (singFace i σ) := by
  let d' : (∐ fun _ : SingSimp X (k + 1) => ModuleCat.of ℤ ℤ) ⟶
      (∐ fun _ : SingSimp X k => ModuleCat.of ℤ ℤ) :=
    ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
      Limits.Sigma.map' (f := fun _ : SingSimp X (k + 1) => ModuleCat.of ℤ ℤ)
        (g := fun _ : SingSimp X k => ModuleCat.of ℤ ℤ)
        (singFace i) (fun _ => 𝟙 (ModuleCat.of ℤ ℤ))
  have hd : ((singChain X).d (k + 1) k :
      (∐ fun _ : SingSimp X (k + 1) => ModuleCat.of ℤ ℤ) ⟶
      (∐ fun _ : SingSimp X k => ModuleCat.of ℤ ℤ)) = d' := by
    simp [d', singChain, singularChainComplexFunctor, SSet.chainComplexFunctor,
      alternatingFaceMapComplex]; rfl
  have hcomp : Limits.Sigma.ι (fun _ : SingSimp X (k + 1) => ModuleCat.of ℤ ℤ) σ ≫ d' =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
        Limits.Sigma.ι (fun _ : SingSimp X k => ModuleCat.of ℤ ℤ) (singFace i σ) := by
    dsimp only [d']
    rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.comp_zsmul, Limits.Sigma.ι_comp_map', Category.id_comp]
  have hcomp' : Limits.Sigma.ι (fun _ : SingSimp X (k + 1) => ModuleCat.of ℤ ℤ) σ ≫
      (singChain X).d (k + 1) k =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
        Limits.Sigma.ι (fun _ : SingSimp X k => ModuleCat.of ℤ ℤ) (singFace i σ) := by
    change Limits.Sigma.ι (fun _ : SingSimp X (k + 1) => ModuleCat.of ℤ ℤ) σ ≫
      ((singChain X).d (k + 1) k :
        (∐ fun _ : SingSimp X (k + 1) => ModuleCat.of ℤ ℤ) ⟶
        (∐ fun _ : SingSimp X k => ModuleCat.of ℤ ℤ)) = _
    rw [hd]; exact hcomp
  have hev := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ (singChain X).X k => f.hom (1 : ℤ)) hcomp'
  have hrhs : (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
      Limits.Sigma.ι (fun _ : SingSimp X k => ModuleCat.of ℤ ℤ) (singFace i σ)).hom (1 : ℤ) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • singIota X k (singFace i σ) := by
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ModuleCat.hom_zsmul]
    rfl
  exact hev.trans hrhs

lemma chainIso_bdry (X : TopCat.{0}) (k : ℕ) (c : SChain X (k + 1)) :
    ((singChain X).d (k + 1) k) (chainIso X (k + 1) c) = chainIso X k (sChainBdry X k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
    rw [h1, LinearEquiv.map_smul, ((singChain X).d (k + 1) k).hom.map_smul,
      LinearMap.map_smul, LinearEquiv.map_smul]
    congr 1
    rw [chainIso_apply_single, singChain_d_comp_iota, sChainBdry_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, chainIso_apply_single]

lemma chainIso_map {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) (c : SChain X k) :
    ((singChainMap f).f k) (chainIso X k c) = chainIso Y k (sChainMap f k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
    rw [h1, LinearEquiv.map_smul, ((singChainMap f).f k).hom.map_smul,
      LinearMap.map_smul, LinearEquiv.map_smul]
    congr 1
    rw [chainIso_apply_single, sChainMap_single, chainIso_apply_single]
    have hcomp : Limits.Sigma.ι (fun _ : SingSimp X k => ModuleCat.of ℤ ℤ) σ ≫ (singChainMap f).f k =
        Limits.Sigma.ι (fun _ : SingSimp Y k => ModuleCat.of ℤ ℤ) (singSimpMap f σ) :=
      Limits.colimit.ι_desc _ _
    have hev := congrArg (fun g : ModuleCat.of ℤ ℤ ⟶ (singChain Y).X k => g.hom (1 : ℤ)) hcomp
    exact hev

lemma sChainBdry_comp_bdry (X : TopCat.{0}) (k : ℕ) (c : SChain X (k + 2)) :
    sChainBdry X k (sChainBdry X (k + 1) c) = 0 := by
  apply (chainIso X k).injective
  rw [map_zero, ← chainIso_bdry, ← chainIso_bdry]
  have hd2 := HomologicalComplex.d_comp_d (singChain X) (k + 2) (k + 1) k
  have hev := congrArg (fun f : (singChain X).X (k + 2) ⟶ (singChain X).X k =>
    f.hom (chainIso X (k + 2) c)) hd2
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at hev
  exact hev


/-- Type of vertices of an affine `k`-simplex in `stdSimplex ℝ (Fin (m + 1))`. -/
abbrev AffVert (m k : ℕ) : Type 0 := Fin (k + 1) → stdSimplex ℝ (Fin (m + 1))

/-- Free `ℤ`-module of formal affine `k`-chains in `Δ^m`. -/
abbrev AffChain (m k : ℕ) : Type 0 := AffVert m k →₀ ℤ

/-- Affine map `Δ^k → Δ^m` spanned by vertices `v : AffVert m k`. -/
def affFun {m k : ℕ} (v : AffVert m k) (t : stdSimplex ℝ (Fin (k + 1))) :
    stdSimplex ℝ (Fin (m + 1)) :=
  ⟨∑ r : Fin (k + 1), t.1 r • (v r).1, by
    refine ⟨fun j => ?_, ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun r _ => mul_nonneg (t.2.1 r) ((v r).2.1 j)
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ r : Fin (k + 1), ∑ j : Fin (m + 1), t.1 r * (v r).1 j = t.1 r := fun r => by
        rw [← Finset.mul_sum, (v r).2.2, mul_one]
      simp_rw [hterm]
      exact t.2.2⟩

lemma continuous_affFun {m k : ℕ} (v : AffVert m k) : Continuous (affFun v) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_finsetSum Finset.univ fun r _ => ?_
  exact ((continuous_apply r).comp continuous_subtype_val).smul continuous_const

/-- Singular `k`-simplex in `ΔTop m` associated with vertices `v : AffVert m k`. -/
def affSimp {m k : ℕ} (v : AffVert m k) : SingSimp (ΔTop m) k :=
  mkSingSimp (TopCat.ofHom
    { toFun := fun t => ULift.up (affFun v t.down)
      continuous_toFun := continuous_uliftUp.comp ((continuous_affFun v).comp continuous_uliftDown) })

/-- Standard basis vertices of `Δ^m`. -/
def stdVert (m : ℕ) : AffVert m m := fun r =>
  ⟨Pi.single (M := fun _ => ℝ) r (1 : ℝ), by
    refine ⟨fun j => ?_, ?_⟩
    · by_cases h : j = r
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · simp⟩

lemma affFun_stdVert {m : ℕ} (t : stdSimplex ℝ (Fin (m + 1))) :
    affFun (stdVert m) t = t := by
  apply Subtype.ext
  funext j
  simp only [affFun, stdVert, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro r _ hr; simp [Pi.single_eq_of_ne (Ne.symm hr)]
  · intro h; exact (h (Finset.mem_univ j)).elim

lemma affFun_apply_stdVert {m k : ℕ} (v : AffVert m k) (r : Fin (k + 1)) :
    affFun v (stdVert k r) = v r := by
  apply Subtype.ext
  funext c
  simp only [affFun, stdVert, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hs; simp [Pi.single_eq_of_ne hs]
  · intro h; exact (h (Finset.mem_univ r)).elim

lemma affSimp_injective {m k : ℕ} : Function.Injective (@affSimp m k) := by
  intro u v h
  funext r
  have hr := congrArg (fun σ : SingSimp (ΔTop m) k => (singEval σ (stdVert k r)).down) h
  change affFun u (stdVert k r) = affFun v (stdVert k r) at hr
  rwa [affFun_apply_stdVert, affFun_apply_stdVert] at hr

lemma affSimp_stdVert (m : ℕ) : affSimp (stdVert m) = mkSingSimp (𝟙 (ΔTop m)) := by
  apply singSimp_ext
  ext t
  cases t with | up s =>
  change ULift.up (affFun (stdVert m) s) = ULift.up s
  exact congrArg ULift.up (affFun_stdVert s)

lemma singSimpMap_affSimp_id {X : TopCat.{0}} {k : ℕ} (σ : SingSimp X k) :
    singSimpMap (singHom σ) (affSimp (stdVert k)) = σ := by
  apply singSimp_ext
  rw [singHom_singSimpMap, affSimp_stdVert, singHom_mkSingSimp, Category.id_comp]

lemma stdSimplex_map_sum {m p q : ℕ} (f : Fin (p + 1) → Fin (q + 1))
    (t : stdSimplex ℝ (Fin (p + 1))) (g : Fin (q + 1) → Fin (m + 1) → ℝ) :
    ∑ j : Fin (q + 1), (stdSimplex.map f t).1 j • g j = ∑ r : Fin (p + 1), t.1 r • g (f r) := by
  have h1 : (stdSimplex.map f t).1 =
      ⇑(Finsupp.mapDomain f (Finsupp.equivFunOnFinite.symm t.1)) := rfl
  rw [h1]
  have hL : ∑ j : Fin (q + 1),
      (Finsupp.mapDomain f (Finsupp.equivFunOnFinite.symm t.1) j) • g j =
      (Finsupp.mapDomain f (Finsupp.equivFunOnFinite.symm t.1)).sum (fun j a => a • g j) :=
    (Finsupp.sum_fintype (Finsupp.mapDomain f (Finsupp.equivFunOnFinite.symm t.1))
      (fun j a => a • g j) (fun j => zero_smul ℝ (g j))).symm
  have hR : ∑ r : Fin (p + 1), t.1 r • g (f r) =
      (Finsupp.equivFunOnFinite.symm t.1).sum (fun r a => a • g (f r)) :=
    (Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm t.1)
      (fun r a => a • g (f r)) (fun r => zero_smul ℝ (g (f r)))).symm
  rw [hL, hR]
  exact Finsupp.sum_mapDomain_index (h := fun j a => a • g j)
    (fun j => zero_smul ℝ (g j)) (fun j a b => add_smul a b (g j))

lemma affFun_stdSimplex_map {m p q : ℕ} (v : AffVert m q) (f : Fin (p + 1) → Fin (q + 1))
    (t : stdSimplex ℝ (Fin (p + 1))) :
    affFun v (stdSimplex.map f t) = affFun (v ∘ f) t := by
  apply Subtype.ext
  exact stdSimplex_map_sum f t (fun j => (v j).1)

lemma singFace_affSimp {m k : ℕ} (i : Fin (k + 2)) (v : AffVert m (k + 1)) :
    singFace i (affSimp v) = affSimp (v ∘ Fin.succAbove i) := by
  apply singSimp_ext
  ext t
  cases t with | up s =>
  change ULift.up (affFun v (stdSimplex.map (Fin.succAbove i) s)) =
    ULift.up (affFun (v ∘ Fin.succAbove i) s)
  exact congrArg ULift.up (affFun_stdSimplex_map v (Fin.succAbove i) s)

lemma affFun_comp_affFun {m p k : ℕ} (u : AffVert m p) (v : AffVert p k)
    (t : stdSimplex ℝ (Fin (k + 1))) :
    affFun u (affFun v t) = affFun (fun r => affFun u (v r)) t := by
  apply Subtype.ext
  funext c
  simp only [affFun, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma singSimpMap_affSimp {m p k : ℕ} (u : AffVert m p) (v : AffVert p k) :
    singSimpMap (singHom (affSimp u)) (affSimp v) = affSimp (fun r => affFun u (v r)) := by
  apply singSimp_ext
  ext t
  cases t with | up s =>
  change ULift.up (affFun u (affFun v s)) = ULift.up (affFun (fun r => affFun u (v r)) s)
  exact congrArg ULift.up (affFun_comp_affFun u v s)

/-- Realization `AffChain m k →ₗ[ℤ] SChain (ΔTop m) k`. -/
def affToSing (m k : ℕ) : AffChain m k →ₗ[ℤ] SChain (ΔTop m) k :=
  Finsupp.lmapDomain ℤ ℤ (@affSimp m k)

lemma affToSing_single (m k : ℕ) (v : AffVert m k) (a : ℤ) :
    affToSing m k (Finsupp.single v a) = Finsupp.single (affSimp v) a := by
  rw [affToSing, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma affToSing_injective (m k : ℕ) : Function.Injective (affToSing m k) :=
  Finsupp.mapDomain_injective affSimp_injective

/-- Affine boundary map `AffChain m (k + 1) →ₗ[ℤ] AffChain m k`. -/
def affBdry (m k : ℕ) : AffChain m (k + 1) →ₗ[ℤ] AffChain m k :=
  Finsupp.linearCombination ℤ fun v : AffVert m (k + 1) =>
    ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (v ∘ Fin.succAbove i) (1 : ℤ)

lemma affBdry_single (m k : ℕ) (v : AffVert m (k + 1)) :
    affBdry m k (Finsupp.single v 1) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (v ∘ Fin.succAbove i) (1 : ℤ) := by
  simp [affBdry]

lemma affToSing_bdry (m k : ℕ) (c : AffChain m (k + 1)) :
    sChainBdry (ΔTop m) k (affToSing m (k + 1) c) = affToSing m k (affBdry m k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
    rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    rw [affToSing_single, sChainBdry_single, affBdry_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, affToSing_single, singFace_affSimp]

/-- Affine augmentation `AffChain m 0 →ₗ[ℤ] ℤ`. -/
def affAug (m : ℕ) : AffChain m 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun _ : AffVert m 0 => (1 : ℤ))

lemma affAug_single (m : ℕ) (v : AffVert m 0) : affAug m (Finsupp.single v 1) = 1 := by
  simp [affAug]

lemma affAug_bdry (m : ℕ) (c : AffChain m 1) : affAug m (affBdry m 0 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
    rw [h1, map_zsmul, map_zsmul]
    have h0 : affAug m (affBdry m 0 (Finsupp.single v 1)) = 0 := by
      rw [affBdry_single, Fin.sum_univ_two]
      simp [affAug_single]
    rw [h0, smul_zero]

lemma affBdry_comp_bdry (m k : ℕ) (c : AffChain m (k + 2)) :
    affBdry m k (affBdry m (k + 1) c) = 0 := by
  apply affToSing_injective m k
  rw [map_zero, ← affToSing_bdry, ← affToSing_bdry]
  exact sChainBdry_comp_bdry (ΔTop m) k (affToSing m (k + 2) c)

/-- Cone operator `AffChain m k →ₗ[ℤ] AffChain m (k + 1)` from a vertex `w ∈ Δ^m`. -/
def affCone {m k : ℕ} (w : stdSimplex ℝ (Fin (m + 1))) :
    AffChain m k →ₗ[ℤ] AffChain m (k + 1) :=
  Finsupp.lmapDomain ℤ ℤ (fun v : AffVert m k => Fin.cons w v)

lemma affCone_single {m k : ℕ} (w : stdSimplex ℝ (Fin (m + 1))) (v : AffVert m k) (a : ℤ) :
    affCone w (Finsupp.single v a) = Finsupp.single (Fin.cons w v) a := by
  rw [affCone, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma affBdry_affCone_zero {m : ℕ} (w : stdSimplex ℝ (Fin (m + 1))) (c : AffChain m 0) :
    affBdry m 0 (affCone w c) = c - affAug m c • Finsupp.single (fun _ : Fin 1 => w) (1 : ℤ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, add_smul]; abel
  | single v a =>
    have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
    rw [h1, map_zsmul, map_zsmul, map_zsmul, smul_assoc, ← smul_sub]
    congr 1
    rw [affCone_single, affBdry_single, affAug_single, one_smul, Fin.sum_univ_two]
    have h0 : Fin.cons w v ∘ Fin.succAbove (0 : Fin 2) = v := by
      funext r; fin_cases r; rfl
    have h1' : Fin.cons w v ∘ Fin.succAbove (1 : Fin 2) = fun _ : Fin 1 => w := by
      funext r; fin_cases r; rfl
    rw [h0, h1']
    simp [sub_eq_add_neg]

lemma affBdry_affCone_succ {m k : ℕ} (w : stdSimplex ℝ (Fin (m + 1))) (c : AffChain m (k + 1)) :
    affBdry m (k + 1) (affCone w c) = c - affCone w (affBdry m k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]; abel
  | single v a =>
    have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
    rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← smul_sub]
    congr 1
    rw [affCone_single, affBdry_single, Fin.sum_univ_succ, affBdry_single, map_sum]
    have h0 : Fin.cons w v ∘ Fin.succAbove (0 : Fin (k + 3)) = v := by
      funext r; simp [Fin.succAbove_zero]
    rw [h0]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ', neg_one_mul, neg_smul,
      Finset.sum_neg_distrib, sub_eq_add_neg]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, affCone_single]
    congr 2
    funext r
    refine Fin.cases ?_ ?_ r
    · simp only [Function.comp_apply, Fin.succ_succAbove_zero, Fin.cons_zero]
    · intro s
      simp only [Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ]

/-- Pushforward of affine chains along any map `g : Δ^p → Δ^m`. -/
def affMap {p m : ℕ} (g : stdSimplex ℝ (Fin (p + 1)) → stdSimplex ℝ (Fin (m + 1))) (k : ℕ) :
    AffChain p k →ₗ[ℤ] AffChain m k :=
  Finsupp.lmapDomain ℤ ℤ (fun v : AffVert p k => g ∘ v)

lemma affMap_single {p m : ℕ} (g : stdSimplex ℝ (Fin (p + 1)) → stdSimplex ℝ (Fin (m + 1)))
    (k : ℕ) (v : AffVert p k) (a : ℤ) :
    affMap g k (Finsupp.single v a) = Finsupp.single (g ∘ v) a := by
  rw [affMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma affMap_bdry {p m : ℕ} (g : stdSimplex ℝ (Fin (p + 1)) → stdSimplex ℝ (Fin (m + 1)))
    (k : ℕ) (c : AffChain p (k + 1)) :
    affBdry m k (affMap g (k + 1) c) = affMap g k (affBdry p k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
    rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    rw [affMap_single, affBdry_single, affBdry_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, affMap_single]; rfl

lemma affMap_cone {p m : ℕ} (g : stdSimplex ℝ (Fin (p + 1)) → stdSimplex ℝ (Fin (m + 1)))
    (k : ℕ) (w : stdSimplex ℝ (Fin (p + 1))) (c : AffChain p k) :
    affMap g (k + 1) (affCone w c) = affCone (g w) (affMap g k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    rw [affCone_single, affMap_single, affMap_single, affCone_single]
    congr 1
    funext r
    refine Fin.cases rfl (fun _ => rfl) r

/-- Barycenter of vertices `v : AffVert m k` in `Δ^m`. -/
def affBary {m k : ℕ} (v : AffVert m k) : stdSimplex ℝ (Fin (m + 1)) :=
  ⟨((k + 1 : ℝ)⁻¹) • ∑ r : Fin (k + 1), (v r).1, by
    have hk : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    refine ⟨fun j => ?_, ?_⟩
    · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hk.le) (Finset.sum_nonneg fun r _ => (v r).2.1 j)
    · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 : ∀ r : Fin (k + 1), ∑ j : Fin (m + 1), (v r).1 j = 1 := fun r => (v r).2.2
      simp_rw [h1]
      simp [hk.ne']⟩

/-- Predicate that a map `g : Δ^p → Δ^m` preserves barycenters (satisfied by all affine maps). -/
def PreservesBary {p m : ℕ} (g : stdSimplex ℝ (Fin (p + 1)) → stdSimplex ℝ (Fin (m + 1))) : Prop :=
  ∀ (k : ℕ) (v : AffVert p k), g (affBary v) = affBary (g ∘ v)

lemma preservesBary_affFun {m p : ℕ} (u : AffVert m p) : PreservesBary (affFun u) := by
  intro k v
  apply Subtype.ext
  funext c
  simp only [affFun, affBary, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Barycentric subdivision `affSd m k : AffChain m k →ₗ[ℤ] AffChain m k`. -/
def affSd (m : ℕ) : ∀ k : ℕ, AffChain m k →ₗ[ℤ] AffChain m k
  | 0 => LinearMap.id
  | k + 1 =>
    Finsupp.linearCombination ℤ fun v : AffVert m (k + 1) =>
      affCone (affBary v) (affSd m k (affBdry m k (Finsupp.single v 1)))

lemma affSd_zero (m : ℕ) (c : AffChain m 0) : affSd m 0 c = c := rfl

lemma affSd_succ_single (m k : ℕ) (v : AffVert m (k + 1)) :
    affSd m (k + 1) (Finsupp.single v 1) =
      affCone (affBary v) (affSd m k (affBdry m k (Finsupp.single v 1))) := by
  simp [affSd]

lemma affMap_affSd {p m : ℕ} {g : stdSimplex ℝ (Fin (p + 1)) → stdSimplex ℝ (Fin (m + 1))}
    (hg : PreservesBary g) : ∀ (k : ℕ) (c : AffChain p k),
    affMap g k (affSd p k c) = affSd m k (affMap g k c)
  | 0, _ => rfl
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v a =>
      have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
      rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
      congr 1
      rw [affMap_single, affSd_succ_single, affSd_succ_single, affMap_cone, hg (k + 1) v,
        affMap_affSd hg k, ← affMap_bdry, affMap_single]

lemma affBdry_affSd (m : ℕ) : ∀ (k : ℕ) (c : AffChain m (k + 1)),
    affBdry m k (affSd m (k + 1) c) = affSd m k (affBdry m k c)
  | 0, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v a =>
      have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
      rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
      congr 1
      rw [affSd_succ_single, affSd_zero, affBdry_affCone_zero, affAug_bdry, zero_smul, sub_zero]
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v a =>
      have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
      rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
      congr 1
      rw [affSd_succ_single, affBdry_affCone_succ, affBdry_affSd m k, affBdry_comp_bdry,
        map_zero, map_zero, sub_zero]

/-- Chain homotopy `affHomotopy m k : AffChain m k →ₗ[ℤ] AffChain m (k + 1)` from `id` to `affSd`. -/
def affHomotopy (m : ℕ) : ∀ k : ℕ, AffChain m k →ₗ[ℤ] AffChain m (k + 1)
  | 0 => 0
  | k + 1 =>
    Finsupp.linearCombination ℤ fun v : AffVert m (k + 1) =>
      affCone (affBary v)
        (Finsupp.single v 1 - affSd m (k + 1) (Finsupp.single v 1) -
          affHomotopy m k (affBdry m k (Finsupp.single v 1)))

lemma affHomotopy_zero (m : ℕ) (c : AffChain m 0) : affHomotopy m 0 c = 0 := rfl

lemma affHomotopy_succ_single (m k : ℕ) (v : AffVert m (k + 1)) :
    affHomotopy m (k + 1) (Finsupp.single v 1) =
      affCone (affBary v)
        (Finsupp.single v 1 - affSd m (k + 1) (Finsupp.single v 1) -
          affHomotopy m k (affBdry m k (Finsupp.single v 1))) := by
  simp [affHomotopy]

lemma affMap_affHomotopy {p m : ℕ} {g : stdSimplex ℝ (Fin (p + 1)) → stdSimplex ℝ (Fin (m + 1))}
    (hg : PreservesBary g) : ∀ (k : ℕ) (c : AffChain p k),
    affMap g (k + 1) (affHomotopy p k c) = affHomotopy m k (affMap g k c)
  | 0, _ => by simp [affHomotopy]
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v a =>
      have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
      rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
      congr 1
      rw [affMap_single, affHomotopy_succ_single, affHomotopy_succ_single, affMap_cone,
        hg (k + 1) v]
      congr 1
      rw [map_sub, map_sub, affMap_single, affMap_affSd hg (k + 1), affMap_single,
        affMap_affHomotopy hg k, ← affMap_bdry, affMap_single]

lemma affBdry_affHomotopy (m : ℕ) : ∀ (k : ℕ) (c : AffChain m (k + 1)),
    affBdry m (k + 1) (affHomotopy m (k + 1) c) + affHomotopy m k (affBdry m k c) =
      c - affSd m (k + 1) c
  | 0, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [add_add_add_comm, hx, hy]; abel
    | single v a =>
      have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
      rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← smul_add, ← smul_sub]
      congr 1
      rw [affHomotopy_succ_single, affHomotopy_zero, sub_zero, add_zero, affBdry_affCone_succ,
        map_sub, affBdry_affSd m 0, affSd_zero, sub_self, map_zero, sub_zero]
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [add_add_add_comm, hx, hy]; abel
    | single v a =>
      have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
      rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← smul_add, ← smul_sub]
      congr 1
      rw [affHomotopy_succ_single, affBdry_affCone_succ]
      have hinner : affBdry m (k + 1)
          (Finsupp.single v 1 - affSd m (k + 2) (Finsupp.single v 1) -
            affHomotopy m (k + 1) (affBdry m (k + 1) (Finsupp.single v 1))) = 0 := by
        rw [map_sub, map_sub, affBdry_affSd m (k + 1)]
        have hIH := affBdry_affHomotopy m k (affBdry m (k + 1) (Finsupp.single v 1))
        rw [affBdry_comp_bdry, map_zero, add_zero] at hIH
        rw [hIH, sub_self]
      rw [hinner, map_zero, sub_zero, sub_add_cancel]


lemma mem_support_linearMap {α β : Type*} (L : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)) (c : α →₀ ℤ) {b : β}
    (hb : b ∈ (L c).support) :
    ∃ a ∈ c.support, b ∈ (L (Finsupp.single a 1)).support := by
  have hexp : c = ∑ a ∈ c.support, (c a) • Finsupp.single a (1 : ℤ) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun a _ => by simp [Finsupp.smul_single]
  rw [hexp, map_sum] at hb
  rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb) with ⟨a, ha, hba⟩
  rw [map_zsmul] at hba
  exact ⟨a, ha, Finsupp.support_smul hba⟩

lemma dist_affBary_le {m k : ℕ} {D : ℝ} (v : AffVert m k)
    (hv : ∀ i j : Fin (k + 1), dist (v i) (v j) ≤ D) (i : Fin (k + 1)) :
    dist (v i) (affBary v) ≤ (k : ℝ) / (k + 1 : ℝ) * D := by
  have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  rw [Subtype.dist_eq, dist_eq_norm]
  have hdiff : (v i).1 - (affBary v).1 =
      ((k + 1 : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i, ((v i).1 - (v j).1) := by
    have hsum : (v i).1 - (affBary v).1 = ((k + 1 : ℝ)⁻¹) • ∑ j : Fin (k + 1), ((v i).1 - (v j).1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_sub, ← Nat.cast_smul_eq_nsmul ℝ (k + 1), smul_smul]
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
      rw [hcast, inv_mul_cancel₀ hkpos.ne', one_smul]
      rfl
    rw [hsum]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, zero_add]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hkpos]
  have hnorm_sum : ‖∑ j ∈ Finset.univ.erase i, ((v i).1 - (v j).1)‖ ≤ (k : ℝ) * D := by
    calc ‖∑ j ∈ Finset.univ.erase i, ((v i).1 - (v j).1)‖
        ≤ ∑ j ∈ Finset.univ.erase i, ‖(v i).1 - (v j).1‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.univ.erase i, D :=
          Finset.sum_le_sum fun j _ => by
            simpa [Subtype.dist_eq, dist_eq_norm] using hv i j
      _ = (k : ℝ) * D := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
  calc (k + 1 : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, ((v i).1 - (v j).1)‖
      ≤ (k + 1 : ℝ)⁻¹ * ((k : ℝ) * D) := mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr hkpos.le)
    _ = (k : ℝ) / (k + 1 : ℝ) * D := by ring

lemma affSd_mem_convex {m : ℕ} (S : Set (Fin (m + 1) → ℝ)) (hS : Convex ℝ S) :
    ∀ (k : ℕ) (v : AffVert m k), (∀ i, (v i).1 ∈ S) →
      ∀ w ∈ (affSd m k (Finsupp.single v 1)).support, ∀ i, (w i).1 ∈ S
  | 0, v, hv, w, hw, i => by
    rw [affSd_zero] at hw
    have hweq : w = v := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    subst hweq
    exact hv i
  | k + 1, v, hv, w, hw, i => by
    rw [affSd_succ_single, affCone, Finsupp.lmapDomain_apply] at hw
    have hmem : ∃ u ∈ (affSd m k (affBdry m k (Finsupp.single v 1))).support, Fin.cons (affBary v) u = w := by
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hw) with ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
    rcases hmem with ⟨u, hu, rfl⟩
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero]
      have hkpos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
      have hbary : (affBary v).1 =
          ∑ r : Fin (k + 2), ((k + 2 : ℝ)⁻¹) • (v r).1 := by
        simp only [affBary]
        rw [Finset.smul_sum]
        have hcast : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
        rw [hcast]
      rw [hbary]
      refine hS.sum_mem (fun _ _ => inv_nonneg.mpr hkpos.le) ?_ (fun r _ => hv r)
      simp [hkpos.ne']
    · intro r
      simp only [Fin.cons_succ]
      rw [affBdry_single, map_sum] at hu
      rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu) with ⟨j, _, hj⟩
      rw [map_zsmul] at hj
      have hj' : u ∈ (affSd m k (Finsupp.single (v ∘ Fin.succAbove j) 1)).support :=
        Finsupp.support_smul hj
      exact affSd_mem_convex S hS k (v ∘ Fin.succAbove j) (fun s => hv (j.succAbove s)) u hj' r

lemma affSd_mesh (m : ℕ) : ∀ (k : ℕ) {D : ℝ}, 0 ≤ D → ∀ (v : AffVert m k),
    (∀ i j, dist (v i) (v j) ≤ D) →
      ∀ w ∈ (affSd m k (Finsupp.single v 1)).support,
        ∀ i j, dist (w i) (w j) ≤ (k : ℝ) / (k + 1 : ℝ) * D
  | 0, _, _, _, _, _, _, i, j => by
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp
  | k + 1, D, hD, v, hv, w, hw, i, j => by
    rw [affSd_succ_single, affCone, Finsupp.lmapDomain_apply] at hw
    have hmem : ∃ u ∈ (affSd m k (affBdry m k (Finsupp.single v 1))).support, Fin.cons (affBary v) u = w := by
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hw) with ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
    rcases hmem with ⟨u, hu, rfl⟩
    rw [affBdry_single, map_sum] at hu
    rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu) with ⟨p, _, hp⟩
    rw [map_zsmul] at hp
    have hu_face : u ∈ (affSd m k (Finsupp.single (v ∘ Fin.succAbove p) 1)).support :=
      Finsupp.support_smul hp
    set R : ℝ := ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) * D
    have hball : ∀ r : Fin (k + 1), dist (u r) (affBary v) ≤ R := by
      have hconv : Convex ℝ (Metric.closedBall (affBary v).1 R) := convex_closedBall _ _
      have hv_in : ∀ s : Fin (k + 1), ((v ∘ Fin.succAbove p) s).1 ∈ Metric.closedBall (affBary v).1 R := by
        intro s
        rw [Metric.mem_closedBall]
        exact dist_affBary_le v hv (p.succAbove s)
      intro r
      have hr := affSd_mem_convex (Metric.closedBall (affBary v).1 R) hconv k
        (v ∘ Fin.succAbove p) hv_in u hu_face r
      simpa [Metric.mem_closedBall, Subtype.dist_eq] using hr
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases ?_ ?_ j
      · simp only [Fin.cons_zero, dist_self]
        positivity
      · intro s
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [dist_comm]
        exact hball s
    · intro r
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.cons_zero, Fin.cons_succ]
        exact hball r
      · intro s
        simp only [Fin.cons_succ]
        have hIH := affSd_mesh m k hD (v ∘ Fin.succAbove p)
          (fun a b => hv (p.succAbove a) (p.succAbove b)) u hu_face r s
        have hfrac : (k : ℝ) / (k + 1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) := by
          push_cast
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact hIH.trans (mul_le_mul_of_nonneg_right hfrac hD)

/-- Iterated affine barycentric subdivision `(affSd m k)^r`. -/
def affSdIter (m k : ℕ) : ℕ → AffChain m k →ₗ[ℤ] AffChain m k
  | 0 => LinearMap.id
  | r + 1 => (affSd m k).comp (affSdIter m k r)

lemma affSdIter_mesh (m k : ℕ) : ∀ (r : ℕ) {D : ℝ}, 0 ≤ D → ∀ (v : AffVert m k),
    (∀ i j, dist (v i) (v j) ≤ D) →
      ∀ w ∈ (affSdIter m k r (Finsupp.single v 1)).support,
        ∀ i j, dist (w i) (w j) ≤ ((k : ℝ) / (k + 1 : ℝ)) ^ r * D
  | 0, _, _, v, hv, w, hw, i, j => by
    have hweq : w = v := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    subst hweq
    simpa using hv i j
  | r + 1, D, hD, v, hv, w, hw, i, j => by
    change w ∈ (affSd m k (affSdIter m k r (Finsupp.single v 1))).support at hw
    rcases mem_support_linearMap (affSd m k) _ hw with ⟨u, hu, hwu⟩
    have hD' : 0 ≤ ((k : ℝ) / (k + 1 : ℝ)) ^ r * D := by positivity
    have hu_mesh := affSdIter_mesh m k r hD v hv u hu
    have hstep := affSd_mesh m k hD' u hu_mesh w hwu i j
    rw [pow_succ']
    linarith [hstep, show ((k : ℝ) / (k + 1 : ℝ)) * (((k : ℝ) / (k + 1 : ℝ)) ^ r * D) =
      (((k : ℝ) / (k + 1 : ℝ)) * ((k : ℝ) / (k + 1 : ℝ)) ^ r) * D by ring]

lemma dist_affFun_le {m k : ℕ} {D : ℝ} (v : AffVert m k)
    (hv : ∀ i j, dist (v i) (v j) ≤ D) (t : stdSimplex ℝ (Fin (k + 1))) :
    dist (affFun v t) (v 0) ≤ D := by
  rw [Subtype.dist_eq, dist_eq_norm]
  have hdiff : (affFun v t).1 - (v 0).1 = ∑ r : Fin (k + 1), t.1 r • ((v r).1 - (v 0).1) := by
    rw [Finset.sum_congr rfl fun r _ => smul_sub (t.1 r) (v r).1 (v 0).1,
      Finset.sum_sub_distrib, ← Finset.sum_smul, t.2.2, one_smul]
    rfl
  rw [hdiff]
  calc ‖∑ r : Fin (k + 1), t.1 r • ((v r).1 - (v 0).1)‖
      ≤ ∑ r : Fin (k + 1), ‖t.1 r • ((v r).1 - (v 0).1)‖ := norm_sum_le _ _
    _ = ∑ r : Fin (k + 1), t.1 r * ‖(v r).1 - (v 0).1‖ := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (t.2.1 r)]
    _ ≤ ∑ r : Fin (k + 1), t.1 r * D :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
          (by simpa [Subtype.dist_eq, dist_eq_norm] using hv r 0) (t.2.1 r)
    _ = D := by rw [← Finset.sum_mul, t.2.2, one_mul]

lemma stdVert_mesh (k : ℕ) (i j : Fin (k + 1)) :
    dist (stdVert k i) (stdVert k j) ≤ 1 := by
  rw [Subtype.dist_eq, dist_eq_norm, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro r
  rw [Pi.sub_apply, Real.norm_eq_abs]
  dsimp only [stdVert]
  by_cases hi : r = i <;> by_cases hj : r = j
  · subst hi; subst hj; simp
  · subst hi; simp [Pi.single_eq_of_ne hj]
  · subst hj; simp [Pi.single_eq_of_ne hi]
  · simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj]


/-- Singular barycentric subdivision `singSd X k : SChain X k →ₗ[ℤ] SChain X k`. -/
def singSd (X : TopCat.{0}) (k : ℕ) : SChain X k →ₗ[ℤ] SChain X k :=
  Finsupp.linearCombination ℤ fun σ : SingSimp X k =>
    sChainMap (singHom σ) k (affToSing k k (affSd k k (Finsupp.single (stdVert k) 1)))

/-- Singular chain homotopy `singHomotopy X k : SChain X k →ₗ[ℤ] SChain X (k + 1)`. -/
def singHomotopy (X : TopCat.{0}) (k : ℕ) : SChain X k →ₗ[ℤ] SChain X (k + 1) :=
  Finsupp.linearCombination ℤ fun σ : SingSimp X k =>
    sChainMap (singHom σ) (k + 1) (affToSing k (k + 1) (affHomotopy k k (Finsupp.single (stdVert k) 1)))

lemma singSd_single (X : TopCat.{0}) (k : ℕ) (σ : SingSimp X k) :
    singSd X k (Finsupp.single σ 1) =
      sChainMap (singHom σ) k (affToSing k k (affSd k k (Finsupp.single (stdVert k) 1))) := by
  simp [singSd]

lemma singHomotopy_single (X : TopCat.{0}) (k : ℕ) (σ : SingSimp X k) :
    singHomotopy X k (Finsupp.single σ 1) =
      sChainMap (singHom σ) (k + 1)
        (affToSing k (k + 1) (affHomotopy k k (Finsupp.single (stdVert k) 1))) := by
  simp [singHomotopy]

lemma sChainMap_affToSing_affFun {m p k : ℕ} (u : AffVert m p) (c : AffChain p k) :
    sChainMap (singHom (affSimp u)) k (affToSing p k c) = affToSing m k (affMap (affFun u) k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    rw [affToSing_single, sChainMap_single, singSimpMap_affSimp, affMap_single, affToSing_single]
    rfl

lemma singSd_affSimp {m k : ℕ} (v : AffVert m k) :
    singSd (ΔTop m) k (Finsupp.single (affSimp v) 1) =
      affToSing m k (affSd m k (Finsupp.single v 1)) := by
  rw [singSd_single, sChainMap_affToSing_affFun, affMap_affSd (preservesBary_affFun v), affMap_single]
  have hv : affFun v ∘ stdVert k = v := by
    funext r; exact affFun_apply_stdVert v r
  rw [hv]

lemma singHomotopy_affSimp {m k : ℕ} (v : AffVert m k) :
    singHomotopy (ΔTop m) k (Finsupp.single (affSimp v) 1) =
      affToSing m (k + 1) (affHomotopy m k (Finsupp.single v 1)) := by
  rw [singHomotopy_single, sChainMap_affToSing_affFun, affMap_affHomotopy (preservesBary_affFun v),
    affMap_single]
  have hv : affFun v ∘ stdVert k = v := by
    funext r; exact affFun_apply_stdVert v r
  rw [hv]

lemma sChainMap_singSd {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) (c : SChain X k) :
    sChainMap f k (singSd X k c) = singSd Y k (sChainMap f k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
    rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    rw [singSd_single, sChainMap_single, singSd_single, ← sChainMap_comp, singHom_singSimpMap]

lemma sChainMap_singHomotopy {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) (c : SChain X k) :
    sChainMap f (k + 1) (singHomotopy X k c) = singHomotopy Y k (sChainMap f k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
    rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    rw [singHomotopy_single, sChainMap_single, singHomotopy_single, ← sChainMap_comp,
      singHom_singSimpMap]

lemma sChainBdry_singSd (X : TopCat.{0}) (k : ℕ) (c : SChain X (k + 1)) :
    sChainBdry X k (singSd X (k + 1) c) = singSd X k (sChainBdry X k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
    rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    rw [singSd_single, sChainMap_bdry, affToSing_bdry, affBdry_affSd]
    rw [affBdry_single, map_sum, map_sum, map_sum, sChainBdry_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    rw [← singSd_affSimp, sChainMap_singSd, sChainMap_single]
    have hface : singSimpMap (singHom σ) (affSimp (stdVert (k + 1) ∘ Fin.succAbove i)) = singFace i σ := by
      rw [← singFace_affSimp, ← singSimpMap_face, singSimpMap_affSimp_id]
    rw [hface]

lemma sChainBdry_singHomotopy (X : TopCat.{0}) (k : ℕ) (c : SChain X (k + 1)) :
    sChainBdry X (k + 1) (singHomotopy X (k + 1) c) + singHomotopy X k (sChainBdry X k c) =
      c - singSd X (k + 1) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    rw [add_add_add_comm, hx, hy]; abel
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
    rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← smul_add, ← smul_sub]
    congr 1
    have haff := affBdry_affHomotopy (k + 1) k (Finsupp.single (stdVert (k + 1)) 1)
    have hmap := congrArg (fun x => sChainMap (singHom σ) (k + 1) (affToSing (k + 1) (k + 1) x)) haff
    rw [map_add, map_add, map_sub, map_sub, ← affToSing_bdry, ← sChainMap_bdry,
      affToSing_single, sChainMap_single, singSimpMap_affSimp_id] at hmap
    rw [singHomotopy_single, singSd_single, ← hmap]
    congr 1
    rw [affBdry_single, map_sum, map_sum, map_sum, sChainBdry_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    rw [← singHomotopy_affSimp, sChainMap_singHomotopy, sChainMap_single]
    have hface : singSimpMap (singHom σ) (affSimp (stdVert (k + 1) ∘ Fin.succAbove i)) = singFace i σ := by
      rw [← singFace_affSimp, ← singSimpMap_face, singSimpMap_affSimp_id]
    rw [hface]

/-- Iterated singular barycentric subdivision `(singSd X k)^r`. -/
def singSdIter (X : TopCat.{0}) (k : ℕ) : ℕ → SChain X k →ₗ[ℤ] SChain X k
  | 0 => LinearMap.id
  | r + 1 => (singSd X k).comp (singSdIter X k r)

lemma singSdIter_affToSing (m k : ℕ) : ∀ (r : ℕ) (c : AffChain m k),
    singSdIter (ΔTop m) k r (affToSing m k c) = affToSing m k (affSdIter m k r c)
  | 0, _ => rfl
  | r + 1, c => by
    change singSd (ΔTop m) k (singSdIter (ΔTop m) k r (affToSing m k c)) =
      affToSing m k (affSd m k (affSdIter m k r c))
    rw [singSdIter_affToSing m k r c]
    set a := affSdIter m k r c
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v n =>
      have h1 : Finsupp.single v n = n • Finsupp.single v 1 := by simp [Finsupp.smul_single]
      rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul, affToSing_single, singSd_affSimp]

lemma sChainMap_singSdIter {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) :
    ∀ (r : ℕ) (c : SChain X k), sChainMap f k (singSdIter X k r c) = singSdIter Y k r (sChainMap f k c)
  | 0, _ => rfl
  | r + 1, c => by
    change sChainMap f k (singSd X k (singSdIter X k r c)) =
      singSd Y k (singSdIter Y k r (sChainMap f k c))
    rw [sChainMap_singSd, sChainMap_singSdIter f k r c]

lemma singSdIter_single (X : TopCat.{0}) (k r : ℕ) (σ : SingSimp X k) :
    singSdIter X k r (Finsupp.single σ 1) =
      sChainMap (singHom σ) k (affToSing k k (affSdIter k k r (Finsupp.single (stdVert k) 1))) := by
  rw [← singSdIter_affToSing, sChainMap_singSdIter, affToSing_single, sChainMap_single,
    singSimpMap_affSimp_id]

lemma sChainBdry_singSdIter (X : TopCat.{0}) (k : ℕ) :
    ∀ (r : ℕ) (c : SChain X (k + 1)),
      sChainBdry X k (singSdIter X (k + 1) r c) = singSdIter X k r (sChainBdry X k c)
  | 0, _ => rfl
  | r + 1, c => by
    change sChainBdry X k (singSd X (k + 1) (singSdIter X (k + 1) r c)) =
      singSd X k (singSdIter X k r (sChainBdry X k c))
    rw [sChainBdry_singSd, sChainBdry_singSdIter X k r c]

lemma exists_bdry_sub_singSdIter (X : TopCat.{0}) (k : ℕ) (z : SChain X (k + 1))
    (hz : sChainBdry X k z = 0) :
    ∀ r : ℕ, ∃ b : SChain X (k + 2), sChainBdry X (k + 1) b = z - singSdIter X (k + 1) r z
  | 0 => ⟨0, by simp [singSdIter]⟩
  | r + 1 => by
    rcases exists_bdry_sub_singSdIter X k z hz r with ⟨b, hb⟩
    set z' := singSdIter X (k + 1) r z
    have hz' : sChainBdry X k z' = 0 := by rw [sChainBdry_singSdIter, hz, map_zero]
    have hstep := sChainBdry_singHomotopy X k z'
    rw [hz', map_zero, add_zero] at hstep
    refine ⟨b + singHomotopy X (k + 1) z', ?_⟩
    rw [map_add, hb, hstep]
    change (z - z') + (z' - singSd X (k + 1) z') = z - singSd X (k + 1) z'
    abel

/-- Main Lebesgue-number subdivision theorem: every `(k + 1)`-cycle `z` in `X` is homologous
to a cycle `z'` all of whose simplices map entirely into some open set `U j` of a finite cover. -/
theorem exists_small_homologous_cycle {X : TopCat.{0}} {d : ℕ}
    (U : Fin d → Set X) (hUopen : ∀ j, IsOpen (U j)) (hUcov : (⋃ j, U j) = Set.univ)
    (k : ℕ) (z : SChain X (k + 1)) (hz : sChainBdry X k z = 0) :
    ∃ (z' : SChain X (k + 1)) (b : SChain X (k + 2)),
      sChainBdry X k z' = 0 ∧
      sChainBdry X (k + 1) b = z - z' ∧
      ∀ τ ∈ z'.support, ∃ j : Fin d, ∀ t : stdSimplex ℝ (Fin (k + 2)), singEval τ t ∈ U j := by
  have hsingle : ∀ σ : SingSimp X (k + 1), ∃ r : ℕ, ∀ r' ≥ r,
      ∀ τ ∈ (singSdIter X (k + 1) r' (Finsupp.single σ 1)).support,
        ∃ j : Fin d, ∀ t : stdSimplex ℝ (Fin (k + 2)), singEval τ t ∈ U j := by
    intro σ
    let c : Fin d → Set (stdSimplex ℝ (Fin (k + 2))) :=
      fun j => singEval σ ⁻¹' U j
    have hc_open : ∀ j, IsOpen (c j) := fun j =>
      (hUopen j).preimage (continuous_singEval σ)
    have hc_cov : (Set.univ : Set (stdSimplex ℝ (Fin (k + 2)))) ⊆ ⋃ j, c j := by
      intro t _
      have ht : singEval σ t ∈ ⋃ j, U j := by rw [hUcov]; trivial
      rcases Set.mem_iUnion.mp ht with ⟨j, hj⟩
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    have hcomp : IsCompact (Set.univ : Set (stdSimplex ℝ (Fin (k + 2)))) :=
      isCompact_iff_isCompact_univ.mp (isCompact_stdSimplex ℝ (Fin (k + 2)))
    rcases lebesgue_number_lemma_of_metric hcomp hc_open hc_cov with ⟨δ, hδ, hleb⟩
    have hratio_lt : ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; push_cast; linarith
    have hratio_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) := by positivity
    rcases exists_pow_lt_of_lt_one hδ hratio_lt with ⟨r, hr⟩
    refine ⟨r, fun r' hr' τ hτ => ?_⟩
    rw [singSdIter_single, sChainMap, affToSing, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply] at hτ
    have hmem : ∃ w ∈ (affSdIter (k + 1) (k + 1) r' (Finsupp.single (stdVert (k + 1)) 1)).support,
        singSimpMap (singHom σ) (affSimp w) = τ := by
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ) with ⟨ρ, hρ, rfl⟩
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hρ) with ⟨w, hw, rfl⟩
      exact ⟨w, hw, rfl⟩
    rcases hmem with ⟨w, hw, rfl⟩
    have hw_mesh := affSdIter_mesh (k + 1) (k + 1) r' (by norm_num) (stdVert (k + 1))
      (stdVert_mesh (k + 1)) w hw
    rcases hleb (w 0) (Set.mem_univ _) with ⟨j, hj⟩
    refine ⟨j, fun t => ?_⟩
    have hdist : dist (affFun w t) (w 0) < δ := by
      have h1 := dist_affFun_le w hw_mesh t
      have hpow : (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) ^ r' ≤
          (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) ^ r :=
        pow_le_pow_of_le_one hratio_nn hratio_lt.le hr'
      have h2 : (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) ^ r' * 1 < δ := by linarith
      exact lt_of_le_of_lt h1 h2
    exact hj (Metric.mem_ball.mpr hdist)
  choose rFun hrFun using hsingle
  let R : ℕ := z.support.sup rFun
  set z' := singSdIter X (k + 1) R z
  rcases exists_bdry_sub_singSdIter X k z hz R with ⟨b, hb⟩
  refine ⟨z', b, ?_, hb, ?_⟩
  · rw [sChainBdry_singSdIter, hz, map_zero]
  · intro τ hτ
    rcases mem_support_linearMap (singSdIter X (k + 1) R) z hτ with ⟨σ, hσ, hτσ⟩
    exact hrFun σ R (Finset.le_sup hσ) τ hτσ



-- From MO110925/WedgeSplitting.lean






/-- Singular homology `H_n(X; ℤ)` as an object of `ModuleCat.{0} ℤ`. -/
abbrev H (n : ℕ) (X : TopCat.{0}) : ModuleCat.{0} ℤ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X

/-- Induced map `H_n(f)` on `ℤ`-singular homology. -/
abbrev Hmap (n : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) : H n X ⟶ H n Y :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map f

lemma Hmap_id (n : ℕ) (X : TopCat.{0}) : Hmap n (𝟙 X) = 𝟙 (H n X) :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map_id X

lemma Hmap_comp (n : ℕ) {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hmap n (f ≫ g) = Hmap n f ≫ Hmap n g :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map_comp f g

lemma Hmap_congr_homotopy (n : ℕ) {X Y : TopCat.{0}} {f g : X ⟶ Y} (h : TopCat.Homotopy f g) :
    Hmap n f = Hmap n g :=
  h.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) n

lemma prev_down_nat (n : ℕ) : (ComplexShape.down ℕ).prev n = n + 1 :=
  (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (n + 1) n by rfl)

lemma next_down_nat (k : ℕ) : (ComplexShape.down ℕ).next (k + 1) = k :=
  (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (k + 1) k by rfl)

/-- Cycle element in `(singChain X).cycles (k + 1)` attached to a concrete cycle `z : SChain X (k + 1)`. -/
def toCycle (X : TopCat.{0}) (k : ℕ) (z : SChain X (k + 1)) (hz : sChainBdry X k z = 0) :
    ↥((singChain X).cycles (k + 1)) :=
  (((singChain X).sc (k + 1)).moduleCatCyclesIso.inv)
    ⟨chainIso X (k + 1) z, by
      change (((singChain X).d (k + 1) ((ComplexShape.down ℕ).next (k + 1))).hom) (chainIso X (k + 1) z) = 0
      rw [next_down_nat k]
      change ((singChain X).d (k + 1) k) (chainIso X (k + 1) z) = 0
      rw [chainIso_bdry, hz, map_zero]⟩

/-- Homology class in `H (k + 1) X` represented by a concrete cycle `z : SChain X (k + 1)`. -/
def toHomology (X : TopCat.{0}) (k : ℕ) (z : SChain X (k + 1)) (hz : sChainBdry X k z = 0) :
    ↥(H (k + 1) X) :=
  ((singChain X).homologyπ (k + 1)) (toCycle X k z hz)

lemma iCycles_toCycle (X : TopCat.{0}) (k : ℕ) (z : SChain X (k + 1)) (hz : sChainBdry X k z = 0) :
    ((singChain X).iCycles (k + 1)) (toCycle X k z hz) = chainIso X (k + 1) z := by
  let S := (singChain X).sc (k + 1)
  have hcomp := S.moduleCatLeftHomologyData.cyclesIso_hom_comp_i
  have hinv : S.moduleCatCyclesIso.inv ≫ S.iCycles = S.moduleCatLeftHomologyData.i := by
    rw [← hcomp]
    exact Iso.inv_hom_id_assoc S.moduleCatLeftHomologyData.cyclesIso S.moduleCatLeftHomologyData.i
  let elem : ↥S.moduleCatLeftHomologyData.K :=
    ⟨chainIso X (k + 1) z, by
      change (((singChain X).d (k + 1) ((ComplexShape.down ℕ).next (k + 1))).hom) (chainIso X (k + 1) z) = 0
      rw [next_down_nat k]
      change ((singChain X).d (k + 1) k) (chainIso X (k + 1) z) = 0
      rw [chainIso_bdry, hz, map_zero]⟩
  have h3 := congrArg (fun g : S.moduleCatLeftHomologyData.K ⟶ S.X₂ => g.hom elem) hinv
  rw [ModuleCat.hom_comp, LinearMap.comp_apply] at h3
  exact h3

lemma toHomology_surjective (X : TopCat.{0}) (k : ℕ) (h : ↥(H (k + 1) X)) :
    ∃ (z : SChain X (k + 1)) (hz : sChainBdry X k z = 0), toHomology X k z hz = h := by
  let S := (singChain X).sc (k + 1)
  have hsurj : Function.Surjective (S.homologyπ : ↥S.cycles → ↥S.homology) := by
    have hepi : Epi S.homologyπ := inferInstance
    exact (ModuleCat.epi_iff_surjective S.homologyπ).mp hepi
  rcases hsurj h with ⟨c, rfl⟩
  let u := S.moduleCatCyclesIso.hom c
  let z : SChain X (k + 1) := (chainIso X (k + 1)).symm u.1
  have hz_iso : chainIso X (k + 1) z = u.1 := LinearEquiv.apply_symm_apply (chainIso X (k + 1)) u.1
  have hz : sChainBdry X k z = 0 := by
    apply (chainIso X k).injective
    rw [map_zero, ← chainIso_bdry, hz_iso]
    have h0 := u.2
    change (((singChain X).d (k + 1) ((ComplexShape.down ℕ).next (k + 1))).hom) u.1 = 0 at h0
    rwa [next_down_nat k] at h0
  refine ⟨z, hz, ?_⟩
  unfold toHomology toCycle
  congr 1
  have heq : (⟨chainIso X (k + 1) z, by
      change (((singChain X).d (k + 1) ((ComplexShape.down ℕ).next (k + 1))).hom) (chainIso X (k + 1) z) = 0
      rw [next_down_nat k]
      change ((singChain X).d (k + 1) k) (chainIso X (k + 1) z) = 0
      rw [chainIso_bdry, hz, map_zero]⟩ : ↥S.moduleCatLeftHomologyData.K) = u :=
    Subtype.ext hz_iso
  change S.moduleCatCyclesIso.inv _ = c
  rw [heq]
  have hinv := congrArg (fun f : S.cycles ⟶ S.cycles => f.hom c) S.moduleCatCyclesIso.hom_inv_id
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at hinv
  exact hinv

lemma toCycle_eq_of_iCycles (X : TopCat.{0}) (k : ℕ) {c₁ c₂ : ↥((singChain X).cycles (k + 1))}
    (h : ((singChain X).iCycles (k + 1)) c₁ = ((singChain X).iCycles (k + 1)) c₂) :
    c₁ = c₂ := by
  have hmono : Mono ((singChain X).iCycles (k + 1)) := inferInstance
  exact (ModuleCat.mono_iff_injective ((singChain X).iCycles (k + 1))).mp hmono h

lemma toHomology_zero (X : TopCat.{0}) (k : ℕ) :
    toHomology X k 0 (map_zero _) = 0 := by
  have hc : toCycle X k 0 (map_zero _) = 0 := by
    apply toCycle_eq_of_iCycles
    rw [iCycles_toCycle, map_zero, map_zero]
  unfold toHomology
  rw [hc, map_zero]
  rfl

lemma toHomology_add (X : TopCat.{0}) (k : ℕ) {z₁ z₂ : SChain X (k + 1)}
    (h₁ : sChainBdry X k z₁ = 0) (h₂ : sChainBdry X k z₂ = 0) :
    toHomology X k (z₁ + z₂) (by rw [map_add, h₁, h₂, add_zero]) =
      toHomology X k z₁ h₁ + toHomology X k z₂ h₂ := by
  have hc : toCycle X k (z₁ + z₂) (by rw [map_add, h₁, h₂, add_zero]) =
      toCycle X k z₁ h₁ + toCycle X k z₂ h₂ := by
    apply toCycle_eq_of_iCycles
    rw [iCycles_toCycle, map_add, map_add, iCycles_toCycle, iCycles_toCycle]
  unfold toHomology
  rw [hc, map_add]
  rfl

lemma toHomology_sub (X : TopCat.{0}) (k : ℕ) {z₁ z₂ : SChain X (k + 1)}
    (h₁ : sChainBdry X k z₁ = 0) (h₂ : sChainBdry X k z₂ = 0) :
    toHomology X k (z₁ - z₂) (by rw [map_sub, h₁, h₂, sub_self]) =
      toHomology X k z₁ h₁ - toHomology X k z₂ h₂ := by
  have hc : toCycle X k (z₁ - z₂) (by rw [map_sub, h₁, h₂, sub_self]) =
      toCycle X k z₁ h₁ - toCycle X k z₂ h₂ := by
    apply toCycle_eq_of_iCycles
    rw [iCycles_toCycle, map_sub, map_sub, iCycles_toCycle, iCycles_toCycle]
  unfold toHomology
  rw [hc, map_sub]
  rfl

lemma toHomology_sum {ι : Type*} (s : Finset ι) (X : TopCat.{0}) (k : ℕ)
    (z : ι → SChain X (k + 1)) (hz : ∀ i, sChainBdry X k (z i) = 0) :
    toHomology X k (∑ i ∈ s, z i) (by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => hz i) =
      ∑ i ∈ s, toHomology X k (z i) (hz i) := by
  induction s using Finset.induction_on with
  | empty => simp [toHomology_zero]
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [toHomology_add X k (hz a) (by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => hz i), ih]

lemma toHomology_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ)
    (z : SChain X (k + 1)) (hz : sChainBdry X k z = 0) :
    (Hmap (k + 1) f) (toHomology X k z hz) =
      toHomology Y k (sChainMap f (k + 1) z) (by rw [sChainMap_bdry, hz, map_zero]) := by
  unfold toHomology
  have hnat := HomologicalComplex.homologyπ_naturality (singChainMap f) (k + 1)
  have hev := congrArg (fun g : (singChain X).cycles (k + 1) ⟶ (singChain Y).homology (k + 1) =>
    g.hom (toCycle X k z hz)) hnat
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply] at hev
  change (HomologicalComplex.homologyMap (singChainMap f) (k + 1)).hom
    (((singChain X).homologyπ (k + 1)).hom (toCycle X k z hz)) = _
  rw [hev]
  congr 1
  have hmono : Mono ((singChain Y).iCycles (k + 1)) := inferInstance
  apply (ModuleCat.mono_iff_injective ((singChain Y).iCycles (k + 1))).mp hmono
  have hi := HomologicalComplex.cyclesMap_i (singChainMap f) (k + 1)
  have hev2 := congrArg (fun g : (singChain X).cycles (k + 1) ⟶ (singChain Y).X (k + 1) =>
    g.hom (toCycle X k z hz)) hi
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply] at hev2
  change ((singChain Y).iCycles (k + 1)).hom
    ((HomologicalComplex.cyclesMap (singChainMap f) (k + 1)).hom (toCycle X k z hz)) = _
  rw [hev2]
  change ((singChainMap f).f (k + 1)) (((singChain X).iCycles (k + 1)) (toCycle X k z hz)) =
    ((singChain Y).iCycles (k + 1)) (toCycle Y k (sChainMap f (k + 1) z) _)
  rw [iCycles_toCycle, iCycles_toCycle, chainIso_map]

lemma moduleCat_shortComplex_pi_eq_zero_iff {R : Type*} [Ring R]
    (S : ShortComplex (ModuleCat R)) (x : ↥(S.g.hom.ker)) :
    S.moduleCatLeftHomologyData.π.hom x = 0 ↔ ∃ y : ↥S.X₁, S.f.hom y = x.1 := by
  change S.moduleCatToCycles.range.mkQ x = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨y, congrArg Subtype.val hy⟩
  · rintro ⟨y, hy⟩; exact ⟨y, Subtype.ext hy⟩

lemma toHomology_eq_zero_iff (X : TopCat.{0}) (k : ℕ) (z : SChain X (k + 1))
    (hz : sChainBdry X k z = 0) :
    toHomology X k z hz = 0 ↔ ∃ b : SChain X (k + 2), sChainBdry X (k + 1) b = z := by
  let S := (singChain X).sc (k + 1)
  let elem : ↥(S.g.hom.ker) :=
    ⟨chainIso X (k + 1) z, by
      change (((singChain X).d (k + 1) ((ComplexShape.down ℕ).next (k + 1))).hom)
        (chainIso X (k + 1) z) = 0
      rw [next_down_nat k]
      change ((singChain X).d (k + 1) k) (chainIso X (k + 1) z) = 0
      rw [chainIso_bdry, hz, map_zero]⟩
  let cyc : ↥S.cycles := S.moduleCatLeftHomologyData.cyclesIso.inv elem
  have hpi := S.moduleCatLeftHomologyData.homologyπ_comp_homologyIso_hom
  have heq_img : S.moduleCatLeftHomologyData.homologyIso.hom.hom (S.homologyπ.hom cyc) =
      S.moduleCatLeftHomologyData.π.hom elem := by
    have h1 := congrArg (fun g : S.cycles ⟶ S.moduleCatLeftHomologyData.H => g.hom cyc) hpi
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    rw [h1]
    congr 1
    let elemK : ↥S.moduleCatLeftHomologyData.K := elem
    have h2 := congrArg (fun g : S.moduleCatLeftHomologyData.K ⟶ S.moduleCatLeftHomologyData.K =>
      g.hom elemK) S.moduleCatLeftHomologyData.cyclesIso.inv_hom_id
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at h2
    exact h2
  have hinj : Function.Injective S.moduleCatLeftHomologyData.homologyIso.hom.hom :=
    (ModuleCat.mono_iff_injective S.moduleCatLeftHomologyData.homologyIso.hom).mp inferInstance
  have hiff0 : S.homologyπ.hom cyc = 0 ↔
      S.moduleCatLeftHomologyData.homologyIso.hom.hom (S.homologyπ.hom cyc) = 0 :=
    ⟨fun h => by rw [h, map_zero], fun h => hinj (by rw [h, map_zero])⟩
  change S.homologyπ.hom cyc = 0 ↔ _
  rw [hiff0, heq_img, moduleCat_shortComplex_pi_eq_zero_iff S elem]
  constructor
  · rintro ⟨y, hy⟩
    change ((singChain X).d ((ComplexShape.down ℕ).prev (k + 1)) (k + 1)).hom y =
      chainIso X (k + 1) z at hy
    have hprev : (ComplexShape.down ℕ).prev (k + 1) = k + 2 := prev_down_nat (k + 1)
    have haux : ∀ p : ℕ, p = k + 2 → ∀ u : ↥((singChain X).X p),
        ((singChain X).d p (k + 1)).hom u = chainIso X (k + 1) z →
        ∃ b : SChain X (k + 2), sChainBdry X (k + 1) b = z := by
      rintro _ rfl u hu
      refine ⟨(chainIso X (k + 2)).symm u, ?_⟩
      apply (chainIso X (k + 1)).injective
      rw [← chainIso_bdry, LinearEquiv.apply_symm_apply]
      exact hu
    exact haux _ hprev y hy
  · rintro ⟨b, rfl⟩
    have haux : ∀ p : ℕ, p = k + 2 →
        ∃ u : ↥((singChain X).X p),
          ((singChain X).d p (k + 1)).hom u = chainIso X (k + 1) (sChainBdry X (k + 1) b) := by
      rintro _ rfl
      exact ⟨chainIso X (k + 2) b, chainIso_bdry X (k + 1) b⟩
    exact haux _ (prev_down_nat (k + 1))

lemma toHomology_eq_of_bdry (X : TopCat.{0}) (k : ℕ) {z z' : SChain X (k + 1)}
    (hz : sChainBdry X k z = 0) (hz' : sChainBdry X k z' = 0)
    (b : SChain X (k + 2)) (hb : sChainBdry X (k + 1) b = z - z') :
    toHomology X k z hz = toHomology X k z' hz' := by
  have h0 : toHomology X k (z - z') (by rw [map_sub, hz, hz', sub_self]) = 0 :=
    (toHomology_eq_zero_iff X k (z - z') _).mpr ⟨b, hb⟩
  rw [toHomology_sub X k hz hz'] at h0
  exact sub_eq_zero.mp h0

lemma const_Hmap_eq_zero (k : ℕ) {X Y : TopCat.{0}} (y₀ : Y)
    (f : X ⟶ Y) (hf : ∀ x : X, f x = y₀) :
    Hmap (k + 1) f = 0 := by
  let P : TopCat.{0} := TopCat.of PUnit.{1}
  let toP : X ⟶ P := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  let fromP : P ⟶ Y := TopCat.ofHom ⟨fun _ => y₀, continuous_const⟩
  have hfac : f = toP ≫ fromP := by
    ext x; exact hf x
  rw [hfac, Hmap_comp]
  have hzero : Limits.IsZero (H (k + 1) P) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℤ) (k + 1) (ModuleCat.of ℤ ℤ) P (Nat.succ_ne_zero k)
  rw [hzero.eq_of_tgt (Hmap (k + 1) toP) 0, Limits.zero_comp]


lemma wedgeInter_cycle_eq_bdry_succ (n d k : ℕ)
    (z : SChain (WedgeInterObj n d) (k + 1)) (hz : sChainBdry _ k z = 0) :
    ∃ b : SChain (WedgeInterObj n d) (k + 2), sChainBdry _ (k + 1) b = z := by
  rw [← toHomology_eq_zero_iff _ k z hz]
  have hhtpy : Hmap (k + 1) (𝟙 (WedgeInterObj n d)) = Hmap (k + 1) (wedgeInterConst n d) :=
    Hmap_congr_homotopy (k + 1) (wedgeInter_contract_homotopy n d)
  have hconst : Hmap (k + 1) (wedgeInterConst n d) = 0 :=
    const_Hmap_eq_zero k (⟨wedgeBase n d, wedgeBase_mem_wedgeInter n d⟩ : WedgeInterObj n d)
      (wedgeInterConst n d) (fun _ => rfl)
  rw [Hmap_id, hconst] at hhtpy
  have hev := congrArg (fun g : H (k + 1) (WedgeInterObj n d) ⟶ H (k + 1) (WedgeInterObj n d) =>
    g.hom (toHomology _ k z hz)) hhtpy
  simpa using hev

/-- Constant 0-simplex at `wedgeBase n d` inside `WedgeInterObj n d`. -/
def wedgeInterBaseSimp0 (n d : ℕ) : SingSimp (WedgeInterObj n d) 0 :=
  mkSingSimp (TopCat.ofHom ⟨fun _ => ⟨wedgeBase n d, wedgeBase_mem_wedgeInter n d⟩, continuous_const⟩)

/-- Contraction 1-simplex from a 0-simplex `σ` in `WedgeInterObj n d` to `wedgeBase n d`. -/
def wedgeInterContractSimp1 (n d : ℕ) (σ : SingSimp (WedgeInterObj n d) 0) :
    SingSimp (WedgeInterObj n d) 1 :=
  let x₀ : WedgeInterObj n d := singEval σ (stdVert 0 0)
  mkSingSimp (TopCat.ofHom
    { toFun := fun u =>
        wedgeInterContractFun n d
          (⟨u.down.1 0, u.down.2.1 0, by
            have hsum := u.down.2.2
            rw [Fin.sum_univ_two] at hsum
            linarith [u.down.2.1 1]⟩, x₀)
      continuous_toFun :=
        (continuous_wedgeInterContractFun n d).comp
          ((Continuous.subtype_mk
            ((continuous_apply (0 : Fin 2)).comp (continuous_subtype_val.comp continuous_uliftDown)) _).prodMk
            continuous_const) })

lemma wedgeInterContractSimp1_face0 (n d : ℕ) (σ : SingSimp (WedgeInterObj n d) 0) :
    singFace (0 : Fin 2) (wedgeInterContractSimp1 n d σ) = σ := by
  apply singSimp_ext
  apply ConcreteCategory.hom_ext
  intro u
  cases u with | up s =>
  have hs : s = stdVert 0 0 := by
    apply Subtype.ext; funext i
    rw [Fin.eq_zero i]
    have h1 := s.2.2
    rw [Fin.sum_univ_one] at h1
    simpa [stdVert] using h1
  subst hs
  have hmap0 : (stdSimplex.map (S := ℝ) (Fin.succAbove (0 : Fin 2)) (stdVert 0 0)).1 0 = 0 := by
    have hsum := stdSimplex_map_sum (m := 0) (Fin.succAbove (0 : Fin 2)) (stdVert 0 0)
      (fun j => fun _ : Fin 1 => if j = (0 : Fin 2) then (1 : ℝ) else 0)
    have h0 := congrFun hsum 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    rw [Fin.sum_univ_two, Fin.sum_univ_one] at h0
    have hval1 : (stdVert 0 0).1 0 = 1 := by simp [stdVert]
    have hsuc : Fin.succAbove (0 : Fin 2) (0 : Fin 1) = (1 : Fin 2) := rfl
    rw [hval1, hsuc] at h0
    have hne : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
    simp only [ite_true, if_neg hne, mul_one, mul_zero, add_zero] at h0
    exact h0
  change wedgeInterContractFun n d (⟨(stdSimplex.map (S := ℝ) (Fin.succAbove (0 : Fin 2))
      (stdVert 0 0)).1 0, by rw [hmap0], by rw [hmap0]; norm_num⟩,
      singEval σ (stdVert 0 0)) = singEval σ (stdVert 0 0)
  have hzero : (⟨(stdSimplex.map (S := ℝ) (Fin.succAbove (0 : Fin 2))
      (stdVert 0 0)).1 0, by rw [hmap0], by rw [hmap0]; norm_num⟩ : unitInterval) = 0 :=
    Subtype.ext hmap0
  rw [hzero]
  exact (wedgeInter_contract_homotopy n d).map_zero_left _

lemma wedgeInterContractSimp1_face1 (n d : ℕ) (σ : SingSimp (WedgeInterObj n d) 0) :
    singFace (1 : Fin 2) (wedgeInterContractSimp1 n d σ) = wedgeInterBaseSimp0 n d := by
  apply singSimp_ext
  apply ConcreteCategory.hom_ext
  intro u
  cases u with | up s =>
  have hs : s = stdVert 0 0 := by
    apply Subtype.ext; funext i
    rw [Fin.eq_zero i]
    have h1 := s.2.2
    rw [Fin.sum_univ_one] at h1
    simpa [stdVert] using h1
  subst hs
  have hmap1 : (stdSimplex.map (S := ℝ) (Fin.succAbove (1 : Fin 2)) (stdVert 0 0)).1 0 = 1 := by
    have hsum := stdSimplex_map_sum (m := 0) (Fin.succAbove (1 : Fin 2)) (stdVert 0 0)
      (fun j => fun _ : Fin 1 => if j = (0 : Fin 2) then (1 : ℝ) else 0)
    have h0 := congrFun hsum 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    rw [Fin.sum_univ_two, Fin.sum_univ_one] at h0
    have hval1 : (stdVert 0 0).1 0 = 1 := by simp [stdVert]
    have hsuc : Fin.succAbove (1 : Fin 2) (0 : Fin 1) = (0 : Fin 2) := rfl
    rw [hval1, hsuc] at h0
    have hne : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
    simp only [ite_true, if_neg hne, mul_one, mul_zero, add_zero] at h0
    exact h0
  change wedgeInterContractFun n d (⟨(stdSimplex.map (S := ℝ) (Fin.succAbove (1 : Fin 2))
      (stdVert 0 0)).1 0, by rw [hmap1]; norm_num, by rw [hmap1]⟩,
      singEval σ (stdVert 0 0)) =
    ⟨wedgeBase n d, wedgeBase_mem_wedgeInter n d⟩
  have hone : (⟨(stdSimplex.map (S := ℝ) (Fin.succAbove (1 : Fin 2))
      (stdVert 0 0)).1 0, by rw [hmap1]; norm_num, by rw [hmap1]⟩ : unitInterval) = 1 :=
    Subtype.ext hmap1
  rw [hone]
  exact (wedgeInter_contract_homotopy n d).map_one_left _

lemma wedgeInter_aug_zero_eq_bdry (n d : ℕ)
    (c : SChain (WedgeInterObj n d) 0) (haug : sChainAug _ c = 0) :
    ∃ b : SChain (WedgeInterObj n d) 1, sChainBdry _ 0 b = c := by
  let lift : SChain (WedgeInterObj n d) 0 →ₗ[ℤ] SChain (WedgeInterObj n d) 1 :=
    Finsupp.linearCombination ℤ fun σ => Finsupp.single (wedgeInterContractSimp1 n d σ) (1 : ℤ)
  have hbdry : ∀ x : SChain (WedgeInterObj n d) 0,
      sChainBdry _ 0 (lift x) = x - sChainAug _ x • Finsupp.single (wedgeInterBaseSimp0 n d) (1 : ℤ) := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp [hu, hv, add_smul]; abel
    | single σ a =>
      have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
      rw [h1, map_zsmul, map_zsmul, map_zsmul, smul_assoc, ← smul_sub]
      congr 1
      have hlift : lift (Finsupp.single σ 1) = Finsupp.single (wedgeInterContractSimp1 n d σ) 1 := by
        simp [lift]
      rw [hlift, sChainBdry_single, sChainAug_single, one_smul, Fin.sum_univ_two,
        wedgeInterContractSimp1_face0, wedgeInterContractSimp1_face1]
      simp [sub_eq_add_neg]
  refine ⟨lift c, ?_⟩
  rw [hbdry c, haug, zero_smul, sub_zero]


lemma singSimpMap_subtype_injective {X : TopCat.{0}} (S : Set X) (k : ℕ) :
    Function.Injective (singSimpMap (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of S ⟶ X) (k := k)) := by
  intro σ τ h
  apply singSimp_ext
  ext u
  exact congrArg (fun ρ : SingSimp X k => singHom ρ u) h

lemma sChainMap_subtype_injective {X : TopCat.{0}} (S : Set X) (k : ℕ) :
    Function.Injective (sChainMap (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of S ⟶ X) k) := by
  intro c₁ c₂ h
  rw [sChainMap, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply] at h
  exact Finsupp.mapDomain_injective (singSimpMap_subtype_injective S k) h

lemma lift_chain_to_subtype {X : TopCat.{0}} (S : Set X) (k : ℕ) (c : SChain X k)
    (hc : ∀ σ ∈ c.support, ∀ t : stdSimplex ℝ (Fin (k + 1)), singEval σ t ∈ S) :
    ∃ c' : SChain (TopCat.of S) k,
      sChainMap (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of S ⟶ X) k c' = c := by
  let incl : TopCat.of S ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hsingle : ∀ σ : SingSimp X k,
      (∀ t : stdSimplex ℝ (Fin (k + 1)), singEval σ t ∈ S) →
      ∃ σ' : SingSimp (TopCat.of S) k, singSimpMap incl σ' = σ := by
    intro σ hσ
    let σ' : SingSimp (TopCat.of S) k :=
      mkSingSimp (TopCat.ofHom
        { toFun := fun u => ⟨singHom σ u, hσ u.down⟩
          continuous_toFun := Continuous.subtype_mk (singHom σ).hom.continuous _ })
    refine ⟨σ', ?_⟩
    apply singSimp_ext
    ext u; rfl
  let liftF : SingSimp X k → SChain (TopCat.of S) k := fun σ =>
    if h : ∀ t : stdSimplex ℝ (Fin (k + 1)), singEval σ t ∈ S then
      Finsupp.single (Classical.choose (hsingle σ h)) 1
    else 0
  refine ⟨∑ σ ∈ c.support, (c σ) • liftF σ, ?_⟩
  rw [map_sum]
  have hterm : ∀ σ ∈ c.support,
      sChainMap incl k ((c σ) • liftF σ) = Finsupp.single σ (c σ) := by
    intro σ hσ
    rw [map_zsmul]
    dsimp only [liftF]
    rw [dif_pos (hc σ hσ), sChainMap_single, Classical.choose_spec (hsingle σ (hc σ hσ))]
    simp [Finsupp.smul_single]
  rw [Finset.sum_congr rfl hterm]
  exact Finsupp.sum_single c

lemma support_bdry_subset_image {X : TopCat.{0}} (S : Set X) (k : ℕ) (c : SChain X (k + 1))
    (hc : ∀ σ ∈ c.support, ∀ t : stdSimplex ℝ (Fin (k + 2)), singEval σ t ∈ S) :
    ∀ ρ ∈ (sChainBdry X k c).support, ∀ t : stdSimplex ℝ (Fin (k + 1)), singEval ρ t ∈ S := by
  intro ρ hρ t
  rcases mem_support_linearMap (sChainBdry X k) c hρ with ⟨σ, hσ, hρσ⟩
  rw [sChainBdry_single] at hρσ
  rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hρσ) with ⟨i, _, hi⟩
  have hρ_eq : ρ = singFace i σ :=
    Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hi))
  subst hρ_eq
  exact hc σ hσ (stdSimplex.map (S := ℝ) (Fin.succAbove i) t)

lemma sChainAug_map {X Y : TopCat.{0}} (f : X ⟶ Y) (c : SChain X 0) :
    sChainAug Y (sChainMap f 0 c) = sChainAug X c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
    rw [h1, map_zsmul, map_zsmul, map_zsmul, sChainMap_single, sChainAug_single, sChainAug_single]


/-- Canonical inclusion `V ⟶ U_m` inside `Wedge n d`. -/
def wedgeInterToOpen (n d : ℕ) (m : Fin d) : WedgeInterObj n d ⟶ WedgeOpenObj n d m :=
  TopCat.ofHom
    { toFun := fun w => ⟨w.1, wedgeInter_subset_wedgeOpen n d m w.2⟩
      continuous_toFun := Continuous.subtype_mk continuous_subtype_val _ }

lemma wedgeInterToOpen_comp_incl (n d : ℕ) (m : Fin d) :
    wedgeInterToOpen n d m ≫ wedgeOpenIncl n d m = wedgeInterIncl n d := by
  ext w; rfl

/-- Fundamental wedge splitting on `H_{k+1}(Wedge n d)`:
`∑ j : Fin d, Hmap (k + 1) (wedgeProj j ≫ wedgeIota j) = 𝟙 _`. -/
theorem sum_proj_iota_homology_eq_id (n d k : ℕ) (hd : 0 < d) :
    ∑ j : Fin d, Hmap (k + 1) (wedgeProj n d j ≫ wedgeIota n d j) =
      𝟙 (H (k + 1) (Wedge n d)) := by
  let W : TopCat.{0} := Wedge n d
  let F : H (k + 1) W ⟶ H (k + 1) W :=
    ∑ j : Fin d, Hmap (k + 1) (wedgeProj n d j ≫ wedgeIota n d j)
  -- First show `Hmap (k + 1) (wedgeOpenIncl m) ≫ F = Hmap (k + 1) (wedgeOpenIncl m)` for every `m`.
  have hF_open : ∀ m : Fin d,
      Hmap (k + 1) (wedgeOpenIncl n d m) ≫ F = Hmap (k + 1) (wedgeOpenIncl n d m) := by
    intro m
    dsimp only [F]
    rw [Preadditive.comp_sum, Finset.sum_eq_single m]
    · rw [← Hmap_comp]
      exact (Hmap_congr_homotopy (k + 1) (wedgeOpen_self_homotopy n d m)).symm
    · intro j _ hjm
      rw [← Hmap_comp]
      rw [Hmap_congr_homotopy (k + 1) (wedgeOpen_other_homotopy n d hjm)]
      exact const_Hmap_eq_zero k (wedgeBase n d) (wedgeOpenConstBase n d m) (fun _ => rfl)
    · intro h; exact (h (Finset.mem_univ m)).elim
  -- Now verify `F = 𝟙` on every element of `H (k + 1) W`.
  apply ModuleCat.hom_ext
  ext h
  rw [ModuleCat.hom_id, LinearMap.id_apply]
  rcases toHomology_surjective W k h with ⟨z, hz, rfl⟩
  rcases exists_small_homologous_cycle (wedgeOpen n d) (isOpen_wedgeOpen n d)
      (wedgeOpen_cover n d hd) k z hz with ⟨z', b₀, hz', hb₀, hsmall⟩
  rw [toHomology_eq_of_bdry W k hz hz' b₀ hb₀]
  -- Decompose `z' = ∑ m : Fin d, c m` with `c m` supported in `wedgeOpen n d m`.
  let idx : SingSimp W (k + 1) → Fin d := fun τ =>
    if h : ∃ j : Fin d, ∀ t : stdSimplex ℝ (Fin (k + 2)), singEval τ t ∈ wedgeOpen n d j then
      Classical.choose h
    else ⟨0, hd⟩
  let c : Fin d → SChain W (k + 1) := fun m =>
    ∑ τ ∈ z'.support.filter (fun τ => idx τ = m), (z' τ) • Finsupp.single τ (1 : ℤ)
  have hsum_c : ∑ m : Fin d, c m = z' := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := z'.support) (t := (Finset.univ : Finset (Fin d)))
      (g := idx) (fun _ _ => Finset.mem_univ _)
      (f := fun τ => (z' τ) • Finsupp.single τ (1 : ℤ))
    rw [hfib]
    have hexp : ∑ τ ∈ z'.support, (z' τ) • Finsupp.single τ (1 : ℤ) =
        ∑ τ ∈ z'.support, Finsupp.single τ (z' τ) :=
      Finset.sum_congr rfl fun τ _ => by simp [Finsupp.smul_single]
    rw [hexp]
    exact Finsupp.sum_single z'
  have hc_supp : ∀ m : Fin d, ∀ τ ∈ (c m).support,
      ∀ t : stdSimplex ℝ (Fin (k + 2)), singEval τ t ∈ wedgeOpen n d m := by
    intro m τ hτ t
    rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτ) with ⟨σ, hσ, hτσ⟩
    have hτ_eq : τ = σ := Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hτσ))
    subst hτ_eq
    rcases Finset.mem_filter.mp hσ with ⟨hσz, hidx⟩
    have hex := hsmall τ hσz
    have hspec := Classical.choose_spec hex
    have hidx' : Classical.choose hex = m := by
      dsimp only [idx] at hidx
      rwa [dif_pos hex] at hidx
    rw [← hidx']
    exact hspec t
  -- Each `∂ (c m)` is supported in `wedgeInter n d = ⋂_j U_j`!
  have hbdry_inter : ∀ m : Fin d, ∀ ρ ∈ (sChainBdry W k (c m)).support,
      ∀ t : stdSimplex ℝ (Fin (k + 1)), singEval ρ t ∈ wedgeInter n d := by
    intro m ρ hρ t
    have hmem_m : singEval ρ t ∈ wedgeOpen n d m :=
      support_bdry_subset_image (wedgeOpen n d m) k (c m) (hc_supp m) ρ hρ t
    have hsum_bdry : ∑ j : Fin d, sChainBdry W k (c j) = 0 := by
      rw [← map_sum, hsum_c, hz']
    have hcm_eq : sChainBdry W k (c m) = - ∑ j ∈ Finset.univ.erase m, sChainBdry W k (c j) := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j => sChainBdry W k (c j)) (Finset.mem_univ m)
      rw [hsum_bdry] at hsplit
      exact eq_neg_of_add_eq_zero_left hsplit
    rw [hcm_eq, Finsupp.support_neg] at hρ
    rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hρ) with ⟨j, hj, hρj⟩
    have hjm : j ≠ m := Finset.ne_of_mem_erase hj
    have hmem_j : singEval ρ t ∈ wedgeOpen n d j :=
      support_bdry_subset_image (wedgeOpen n d j) k (c j) (hc_supp j) ρ hρj t
    rw [← wedgeOpen_inter_eq n d hjm]
    exact ⟨hmem_j, hmem_m⟩
  -- For each `m`, lift `c m` to `U_m` and fill `∂ (c m)` inside contractible `V`.
  have hfill : ∀ m : Fin d, ∃ w : SChain (WedgeInterObj n d) (k + 1),
      sChainMap (wedgeInterIncl n d) k (sChainBdry _ k w) = sChainBdry W k (c m) := by
    intro m
    rcases lift_chain_to_subtype (wedgeInter n d) k (sChainBdry W k (c m)) (hbdry_inter m) with ⟨v, hv⟩
    have hv' : sChainMap (wedgeInterIncl n d) k v = sChainBdry W k (c m) := hv
    cases k with
    | zero =>
      have haug : sChainAug (WedgeInterObj n d) v = 0 := by
        rw [← sChainAug_map (wedgeInterIncl n d) v, hv', sChainAug_bdry]
      rcases wedgeInter_aug_zero_eq_bdry n d v haug with ⟨w, hw⟩
      exact ⟨w, by rw [hw, hv']⟩
    | succ k' =>
      have hv_cyc : sChainBdry (WedgeInterObj n d) k' v = 0 := by
        apply sChainMap_subtype_injective (wedgeInter n d) k'
        change sChainMap (wedgeInterIncl n d) k' (sChainBdry (WedgeInterObj n d) k' v) =
          sChainMap (wedgeInterIncl n d) k' 0
        rw [map_zero, ← sChainMap_bdry, hv', sChainBdry_comp_bdry]
      rcases wedgeInter_cycle_eq_bdry_succ n d k' v hv_cyc with ⟨w, hw⟩
      exact ⟨w, by rw [hw, hv']⟩
  choose w hw using hfill
  choose u hu_raw using fun m : Fin d =>
    lift_chain_to_subtype (wedgeOpen n d m) (k + 1) (c m) (hc_supp m)
  have hu : ∀ m : Fin d, sChainMap (wedgeOpenIncl n d m) (k + 1) (u m) = c m := hu_raw
  -- Adjusted cycles `u' m = u m - (V → U_m)_* (w m)` inside `U_m`.
  let u' : ∀ m : Fin d, SChain (WedgeOpenObj n d m) (k + 1) :=
    fun m => u m - sChainMap (wedgeInterToOpen n d m) (k + 1) (w m)
  have hu'_cyc : ∀ m : Fin d, sChainBdry (WedgeOpenObj n d m) k (u' m) = 0 := by
    intro m
    apply sChainMap_subtype_injective (wedgeOpen n d m) k
    change sChainMap (wedgeOpenIncl n d m) k (sChainBdry (WedgeOpenObj n d m) k (u' m)) =
      sChainMap (wedgeOpenIncl n d m) k 0
    rw [map_zero, ← sChainMap_bdry]
    dsimp only [u']
    rw [map_sub, map_sub, hu m, ← sChainMap_comp, wedgeInterToOpen_comp_incl, sChainMap_bdry,
      hw m, sub_self]
  -- `w_sum = ∑ m, w m` is a `(k + 1)`-cycle in contractible `V`, hence a boundary `∂ B`!
  let wSum : SChain (WedgeInterObj n d) (k + 1) := ∑ m : Fin d, w m
  have hwSum_cyc : sChainBdry (WedgeInterObj n d) k wSum = 0 := by
    apply sChainMap_subtype_injective (wedgeInter n d) k
    change sChainMap (wedgeInterIncl n d) k (sChainBdry (WedgeInterObj n d) k wSum) =
      sChainMap (wedgeInterIncl n d) k 0
    rw [map_zero]
    dsimp only [wSum]
    rw [map_sum, map_sum]
    simp_rw [hw]
    rw [← map_sum, hsum_c, hz']
  rcases wedgeInter_cycle_eq_bdry_succ n d k wSum hwSum_cyc with ⟨B, hB⟩
  -- Therefore `[z'] = ∑ m, Hmap (k + 1) (wedgeOpenIncl m) ([u' m])`!
  have hz'_decomp : toHomology W k z' hz' =
      ∑ m : Fin d, (Hmap (k + 1) (wedgeOpenIncl n d m))
        (toHomology (WedgeOpenObj n d m) k (u' m) (hu'_cyc m)) := by
    have hsum_push : ∑ m : Fin d, sChainMap (wedgeOpenIncl n d m) (k + 1) (u' m) =
        z' - sChainBdry W (k + 1) (sChainMap (wedgeInterIncl n d) (k + 2) B) := by
      have hlhs : ∀ m : Fin d, sChainMap (wedgeOpenIncl n d m) (k + 1) (u' m) =
          c m - sChainMap (wedgeInterIncl n d) (k + 1) (w m) := fun m => by
        dsimp only [u']
        rw [map_sub, hu m, ← sChainMap_comp, wedgeInterToOpen_comp_incl]
      simp_rw [hlhs]
      rw [Finset.sum_sub_distrib, hsum_c, ← map_sum, sChainMap_bdry, hB]
    have hterm_cyc : ∀ m : Fin d,
        sChainBdry W k (sChainMap (wedgeOpenIncl n d m) (k + 1) (u' m)) = 0 := fun m => by
      rw [sChainMap_bdry, hu'_cyc m, map_zero]
    have hsum_cyc : sChainBdry W k (∑ m : Fin d, sChainMap (wedgeOpenIncl n d m) (k + 1) (u' m)) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun m _ => hterm_cyc m
    have hbdry_diff : sChainBdry W (k + 1) (sChainMap (wedgeInterIncl n d) (k + 2) B) =
        z' - ∑ m : Fin d, sChainMap (wedgeOpenIncl n d m) (k + 1) (u' m) := by
      rw [hsum_push]; abel
    rw [toHomology_eq_of_bdry W k hz' hsum_cyc _ hbdry_diff, toHomology_sum Finset.univ W k _ hterm_cyc]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact (toHomology_natural (wedgeOpenIncl n d m) k (u' m) (hu'_cyc m)).symm
  -- Apply `F` term-by-term using `hF_open`!
  rw [hz'_decomp, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hev := congrArg (fun g : H (k + 1) (WedgeOpenObj n d m) ⟶ H (k + 1) W =>
    g.hom (toHomology (WedgeOpenObj n d m) k (u' m) (hu'_cyc m))) (hF_open m)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply] at hev
  exact hev

/-- The pinch-and-fold map `pinchFold (k + 1) d` acts as multiplication by `d` on `H_{k+1}(S^{k+1})`. -/
theorem homology_pinchFold_eq_nsmul (k d : ℕ) (hd : 0 < d) :
    Hmap (k + 1) (pinchFold (k + 1) d (Nat.succ_pos k) hd) =
      d • 𝟙 (H (k + 1) (Sph (k + 1))) := by
  unfold pinchFold
  rw [Hmap_comp, ← Category.id_comp (Hmap (k + 1) (wedgeFold (k + 1) d)),
    ← sum_proj_iota_homology_eq_id (k + 1) d k hd, Preadditive.sum_comp, Preadditive.comp_sum]
  have hterm : ∀ j : Fin d,
      Hmap (k + 1) (wedgePinch (k + 1) d (Nat.succ_pos k) hd) ≫
        Hmap (k + 1) (wedgeProj (k + 1) d j ≫ wedgeIota (k + 1) d j) ≫
        Hmap (k + 1) (wedgeFold (k + 1) d) =
      𝟙 (H (k + 1) (Sph (k + 1))) := by
    intro j
    rw [Hmap_comp (k + 1) (wedgeProj (k + 1) d j) (wedgeIota (k + 1) d j),
      ← Category.assoc, ← Category.assoc, ← Hmap_comp,
      Hmap_congr_homotopy (k + 1) (proj_comp_pinch_homotopy (k + 1) d (Nat.succ_pos k) hd j),
      Hmap_id, Category.id_comp, ← Hmap_comp, wedgeIota_comp_fold, Hmap_id]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]



-- From MO110925/InfiniteFiber.lean






/-- Countable sequence of odd dyadic rationals in `(0, 1)`, dense in `(0, 1)`. -/
def qSeq (m : ℕ) : ℝ :=
  let p := Nat.unpair m
  ((2 * (p.1 % 2 ^ p.2) + 1 : ℕ) : ℝ) / ((2 ^ (p.2 + 1) : ℕ) : ℝ)

lemma qSeq_pos (m : ℕ) : 0 < qSeq m := by
  unfold qSeq
  dsimp only
  positivity

lemma qSeq_lt_one (m : ℕ) : qSeq m < 1 := by
  unfold qSeq
  dsimp only
  have hden : (0 : ℝ) < ((2 ^ ((Nat.unpair m).2 + 1) : ℕ) : ℝ) := by positivity
  rw [div_lt_one hden]
  have hmod : (Nat.unpair m).1 % 2 ^ (Nat.unpair m).2 < 2 ^ (Nat.unpair m).2 :=
    Nat.mod_lt _ (by positivity)
  have hnat : 2 * ((Nat.unpair m).1 % 2 ^ (Nat.unpair m).2) + 1 < 2 ^ ((Nat.unpair m).2 + 1) := by
    rw [pow_succ]; omega
  exact_mod_cast hnat

lemma exists_qSeq_mem_Ioo {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ m : ℕ, a < qSeq m ∧ qSeq m < b := by
  have hhalf : 0 < (b - a) / 2 := by linarith
  rcases exists_pow_lt_of_lt_one hhalf (by norm_num : (1 / 2 : ℝ) < 1) with ⟨N, hN⟩
  have h2Npos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
  have hinv : (1 : ℝ) / (2 ^ N : ℝ) < (b - a) / 2 := by
    simpa [one_div, inv_pow] using hN
  set mid : ℝ := (a + b) / 2
  have hmid0 : 0 ≤ mid := by dsimp only [mid]; linarith
  have hmid1 : mid < 1 := by dsimp only [mid]; linarith
  set j : ℕ := ⌊mid * (2 ^ N : ℝ)⌋₊
  have hj_le : (j : ℝ) ≤ mid * (2 ^ N : ℝ) := Nat.floor_le (mul_nonneg hmid0 h2Npos.le)
  have hj_lt : mid * (2 ^ N : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj_lt_pow : j < 2 ^ N := by
    have hlt_r : (j : ℝ) < (2 ^ N : ℝ) := by nlinarith
    exact_mod_cast hlt_r
  refine ⟨Nat.pair j N, ?_⟩
  have hval : qSeq (Nat.pair j N) = ((j : ℝ) + 1 / 2) / (2 ^ N : ℝ) := by
    unfold qSeq
    rw [Nat.unpair_pair]
    dsimp only
    rw [Nat.mod_eq_of_lt hj_lt_pow]
    push_cast
    rw [pow_succ]
    field_simp [h2Npos.ne']
  rw [hval]
  constructor
  · rw [lt_div_iff₀ h2Npos]
    have h1 : (1 : ℝ) < (b - a) / 2 * (2 ^ N : ℝ) := by
      rwa [div_lt_iff₀ h2Npos] at hinv
    dsimp only [mid] at hj_le hj_lt
    nlinarith
  · rw [div_lt_iff₀ h2Npos]
    have h1 : (1 : ℝ) < (b - a) / 2 * (2 ^ N : ℝ) := by
      rwa [div_lt_iff₀ h2Npos] at hinv
    dsimp only [mid] at hj_le hj_lt
    nlinarith

/-- Strictly expanding jump function `J : ℝ → ℝ` mapping `[0, 1]` into `[0, 2]` with a jump of
size `≥ 2^{-(k+1)}` at every `qSeq k`. -/
def jumpFun (u : ℝ) : ℝ :=
  u + ∑' k : ℕ, if qSeq k < u then (1 / 2 : ℝ) ^ (k + 1) else 0

lemma summable_geom_half_succ : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
  simpa [pow_succ'] using (summable_geometric_two.mul_left (1 / 2 : ℝ))

lemma tsum_geom_half_succ : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
  have h1 : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) = fun k => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    funext k; rw [pow_succ']
  rw [h1, tsum_mul_left, tsum_geometric_two]
  norm_num

lemma summable_jumpTerm (u : ℝ) :
    Summable (fun k : ℕ => if qSeq k < u then (1 / 2 : ℝ) ^ (k + 1) else 0) :=
  Summable.of_nonneg_of_le
    (fun k => by split_ifs <;> positivity)
    (fun k => by split_ifs <;> [exact le_refl _; positivity])
    summable_geom_half_succ

lemma jumpFun_zero : jumpFun 0 = 0 := by
  unfold jumpFun
  have h0 : (fun k : ℕ => if qSeq k < (0 : ℝ) then (1 / 2 : ℝ) ^ (k + 1) else 0) = fun _ => 0 := by
    funext k
    rw [if_neg (not_lt.mpr (qSeq_pos k).le)]
  rw [h0, tsum_zero, add_zero]

lemma jumpFun_one : jumpFun 1 = 2 := by
  unfold jumpFun
  have h1 : (fun k : ℕ => if qSeq k < (1 : ℝ) then (1 / 2 : ℝ) ^ (k + 1) else 0) =
      fun k => (1 / 2 : ℝ) ^ (k + 1) := by
    funext k
    rw [if_pos (qSeq_lt_one k)]
  rw [h1, tsum_geom_half_succ]
  norm_num

lemma jumpFun_sub_ge {u v : ℝ} (huv : u ≤ v) : v - u ≤ jumpFun v - jumpFun u := by
  unfold jumpFun
  have htsum : (∑' k : ℕ, if qSeq k < u then (1 / 2 : ℝ) ^ (k + 1) else 0) ≤
      (∑' k : ℕ, if qSeq k < v then (1 / 2 : ℝ) ^ (k + 1) else 0) := by
    refine (summable_jumpTerm u).tsum_le_tsum (fun k => ?_) (summable_jumpTerm v)
    by_cases hku : qSeq k < u
    · rw [if_pos hku, if_pos (lt_of_lt_of_le hku huv)]
    · rw [if_neg hku]; split_ifs <;> positivity
  linarith

lemma jumpFun_mono : Monotone jumpFun := by
  intro u v huv
  linarith [jumpFun_sub_ge huv]

lemma jumpFun_jump_at (k : ℕ) {u : ℝ} (hu : qSeq k < u) :
    jumpFun (qSeq k) + (1 / 2 : ℝ) ^ (k + 1) < jumpFun u := by
  unfold jumpFun
  have hdiff : (∑' m : ℕ, if qSeq m < u then (1 / 2 : ℝ) ^ (m + 1) else 0) -
      (∑' m : ℕ, if qSeq m < qSeq k then (1 / 2 : ℝ) ^ (m + 1) else 0) ≥
      (1 / 2 : ℝ) ^ (k + 1) := by
    rw [← (summable_jumpTerm u).tsum_sub (summable_jumpTerm (qSeq k))]
    have hnn : ∀ m : ℕ, 0 ≤ (if qSeq m < u then (1 / 2 : ℝ) ^ (m + 1) else 0) -
        (if qSeq m < qSeq k then (1 / 2 : ℝ) ^ (m + 1) else 0) := by
      intro m
      by_cases hmk : qSeq m < qSeq k
      · rw [if_pos (lt_trans hmk hu), if_pos hmk, sub_self]
      · rw [if_neg hmk, sub_zero]; split_ifs <;> positivity
    have hle := Summable.le_tsum ((summable_jumpTerm u).sub (summable_jumpTerm (qSeq k))) k
      (fun m _ => hnn m)
    simpa [hu, lt_irrefl] using hle
  linarith

/-- Generalized inverse `phi : ℝ → ℝ` of `jumpFun` on `[0, 2]`. -/
def phi (s : ℝ) : ℝ :=
  sSup {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ jumpFun u ≤ max 0 (min s 2)}

lemma phi_set_nonempty (s : ℝ) :
    ({u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ jumpFun u ≤ max 0 (min s 2)}).Nonempty :=
  ⟨0, ⟨⟨le_refl _, by norm_num⟩, by rw [jumpFun_zero]; exact le_max_left _ _⟩⟩

lemma phi_set_bddAbove (s : ℝ) :
    BddAbove {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ jumpFun u ≤ max 0 (min s 2)} :=
  ⟨1, fun _ hu => hu.1.2⟩

lemma phi_mem_Icc (s : ℝ) : phi s ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact le_csSup (phi_set_bddAbove s) ⟨⟨le_refl _, by norm_num⟩, by rw [jumpFun_zero]; exact le_max_left _ _⟩
  · exact csSup_le (phi_set_nonempty s) fun _ hu => hu.1.2

lemma phi_zero : phi 0 = 0 := by
  apply le_antisymm
  · refine csSup_le (phi_set_nonempty 0) fun u hu => ?_
    have hmax : max (0 : ℝ) (min 0 2) = 0 := by norm_num
    have hle := hu.2
    rw [hmax] at hle
    have hsub := jumpFun_sub_ge hu.1.1
    rw [jumpFun_zero] at hsub
    linarith
  · exact (phi_mem_Icc 0).1

lemma phi_two : phi 2 = 1 := by
  apply le_antisymm
  · exact (phi_mem_Icc 2).2
  · refine le_csSup (phi_set_bddAbove 2) ⟨⟨by norm_num, le_refl _⟩, ?_⟩
    rw [jumpFun_one]; norm_num

lemma phi_mono : Monotone phi := by
  intro s₁ s₂ h12
  refine csSup_le_csSup (phi_set_bddAbove s₂) (phi_set_nonempty s₁) ?_
  intro u hu
  refine ⟨hu.1, hu.2.trans ?_⟩
  exact max_le_max_left 0 (min_le_min_right 2 h12)

lemma phi_lipschitz : LipschitzWith 1 phi := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s₁ s₂
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  suffices hstep : ∀ a b : ℝ, a ≤ b → phi b - phi a ≤ b - a by
    rcases le_total s₁ s₂ with h12 | h21
    · rw [abs_of_nonpos (sub_nonpos.mpr (phi_mono h12)), abs_of_nonpos (sub_nonpos.mpr h12)]
      linarith [hstep s₁ s₂ h12]
    · rw [abs_of_nonneg (sub_nonneg.mpr (phi_mono h21)), abs_of_nonneg (sub_nonneg.mpr h21)]
      exact hstep s₂ s₁ h21
  intro a b hab
  set a' : ℝ := max 0 (min a 2)
  set b' : ℝ := max 0 (min b 2)
  have hab' : a' ≤ b' := max_le_max_left 0 (min_le_min_right 2 hab)
  have hdiff_le : b' - a' ≤ b - a := by
    dsimp only [a', b']
    rcases le_total a 0 with ha0 | ha0 <;> rcases le_total a 2 with ha2 | ha2 <;>
      rcases le_total b 0 with hb0 | hb0 <;> rcases le_total b 2 with hb2 | hb2 <;>
      simp [*] <;> linarith
  have hphi_le : phi b ≤ phi a + (b' - a') := by
    refine csSup_le (phi_set_nonempty b) fun u hu => ?_
    set v : ℝ := u - (b' - a')
    by_cases hv0 : v ≤ 0
    · have h0 : 0 ≤ phi a := (phi_mem_Icc a).1
      linarith
    · push Not at hv0
      have hv_mem : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv0.le, by linarith [hu.1.2]⟩
      have hJv : jumpFun v ≤ a' := by
        have hsub := jumpFun_sub_ge (show v ≤ u by linarith)
        have hJu : jumpFun u ≤ b' := hu.2
        linarith
      have hv_le : v ≤ phi a := le_csSup (phi_set_bddAbove a) ⟨hv_mem, hJv⟩
      linarith
  linarith

lemma phi_eq_qSeq_on_gap (k : ℕ) {s : ℝ}
    (hs1 : jumpFun (qSeq k) < s) (hs2 : s < jumpFun (qSeq k) + (1 / 2 : ℝ) ^ (k + 1)) :
    phi s = qSeq k := by
  have hs0 : 0 ≤ s := by
    have h1 := jumpFun_sub_ge (qSeq_pos k).le
    rw [jumpFun_zero] at h1
    linarith [qSeq_pos k]
  have hs_le2 : s ≤ 2 := by
    have h1 := jumpFun_jump_at k (qSeq_lt_one k)
    rw [jumpFun_one] at h1
    linarith
  have hclamp : max 0 (min s 2) = s := by
    rw [min_eq_left hs_le2, max_eq_right hs0]
  apply le_antisymm
  · refine csSup_le (phi_set_nonempty s) fun u hu => ?_
    by_contra hgt
    push Not at hgt
    have hJu := jumpFun_jump_at k hgt
    have hle := hu.2
    rw [hclamp] at hle
    linarith
  · refine le_csSup (phi_set_bddAbove s) ⟨⟨(qSeq_pos k).le, (qSeq_lt_one k).le⟩, ?_⟩
    rw [hclamp]
    exact hs1.le

/-- Rescaled latitude function `psi : ℝ → ℝ` mapping `[-1, 1]` to `[-1, 1]` with `psi (-1) = -1`,
`psi 1 = 1`, and constant value `2 * qSeq k - 1` on a nonempty open subinterval of `(-1, 1)`. -/
def psi (t : ℝ) : ℝ := 2 * phi (t + 1) - 1

lemma continuous_psi : Continuous psi :=
  (continuous_const.mul (phi_lipschitz.continuous.comp (continuous_id.add continuous_const))).sub
    continuous_const

lemma psi_neg_one : psi (-1) = -1 := by
  unfold psi; norm_num [phi_zero]

lemma psi_one : psi 1 = 1 := by
  unfold psi; norm_num [phi_two]

lemma psi_mem_Icc (t : ℝ) : psi t ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := phi_mem_Icc (t + 1)
  unfold psi
  constructor <;> linarith [h.1, h.2]


/-- Linear homotopy between `id` and `psi` on `[-1, 1]`. -/
def psiHom (s : unitInterval) (t : ℝ) : ℝ :=
  (1 - (s : ℝ)) * t + (s : ℝ) * psi t

lemma continuous_psiHom : Continuous (fun p : unitInterval × ℝ => psiHom p.1 p.2) := by
  unfold psiHom
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_snd).add
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_psi.comp continuous_snd))

lemma psiHom_mem_Icc (s : unitInterval) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    psiHom s t ∈ Set.Icc (-1 : ℝ) 1 := by
  have hpsi := psi_mem_Icc t
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  unfold psiHom
  constructor <;> nlinarith [ht.1, ht.2, hpsi.1, hpsi.2]

lemma psiHom_neg_one (s : unitInterval) : psiHom s (-1) = -1 := by
  unfold psiHom; rw [psi_neg_one]; ring

lemma psiHom_one (s : unitInterval) : psiHom s 1 = 1 := by
  unfold psiHom; rw [psi_one]; ring

/-- Initial-coordinate vector of the latitude homotopy on `I × Sph n`. -/
def latHomInit {n : ℕ} (p : unitInterval × Sph n) : EuclideanSpace ℝ (Fin n) :=
  let y := initVec (sphVec p.2)
  let t := lastCoord (sphVec p.2)
  if ‖y‖ = 0 then 0 else (Real.sqrt (1 - (psiHom p.1 t) ^ 2) / ‖y‖) • y

/-- Full vector of the latitude homotopy on `I × Sph n`. -/
def latHomVec {n : ℕ} (p : unitInterval × Sph n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  glueVec (latHomInit p) (psiHom p.1 (lastCoord (sphVec p.2)))

lemma norm_latHomVec {n : ℕ} (p : unitInterval × Sph n) : ‖latHomVec p‖ = 1 := by
  have hmem := psiHom_mem_Icc p.1 (lastCoord_mem_Icc p.2)
  have h1sq : 0 ≤ 1 - (psiHom p.1 (lastCoord (sphVec p.2))) ^ 2 := by
    nlinarith [hmem.1, hmem.2]
  have hsq : ‖latHomVec p‖ ^ 2 = 1 := by
    unfold latHomVec latHomInit
    rw [norm_sq_glueVec]
    dsimp only
    by_cases hy : ‖initVec (sphVec p.2)‖ = 0
    · rw [if_pos hy, norm_zero, zero_pow (by norm_num), zero_add]
      have htsq : (lastCoord (sphVec p.2)) ^ 2 = 1 := by
        have hsp := norm_initVec_sq p.2; rw [hy] at hsp; linarith
      rcases sq_eq_one_iff.mp htsq with h1 | hm1
      · rw [h1, psiHom_one]; norm_num
      · rw [hm1, psiHom_neg_one]; norm_num
    · rw [if_neg hy, norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)),
        div_mul_cancel₀ _ hy, Real.sq_sqrt h1sq]
      ring
  nlinarith [norm_nonneg (latHomVec p)]

lemma continuous_latHomInit {n : ℕ} : Continuous (@latHomInit n) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, x₀⟩
  by_cases hy0 : ‖initVec (sphVec x₀)‖ = 0
  · have hval : latHomInit (s₀, x₀) = 0 := by unfold latHomInit; simp [hy0]
    have htsq : (lastCoord (sphVec x₀)) ^ 2 = 1 := by
      have hsp := norm_initVec_sq x₀; rw [hy0] at hsp; linarith
    have hpsi_sq : (psiHom s₀ (lastCoord (sphVec x₀))) ^ 2 = 1 := by
      rcases sq_eq_one_iff.mp htsq with h1 | hm1
      · rw [h1, psiHom_one]; norm_num
      · rw [hm1, psiHom_neg_one]; norm_num
    rw [ContinuousAt, hval, Metric.tendsto_nhds]
    intro ε hε
    have hrad : Continuous (fun p : unitInterval × Sph n =>
        Real.sqrt (1 - (psiHom p.1 (lastCoord (sphVec p.2))) ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_psiHom.comp
          (continuous_fst.prodMk (continuous_lastCoord.comp (continuous_sphVec.comp continuous_snd)))).pow 2))
    have hlim : Tendsto (fun p : unitInterval × Sph n =>
        Real.sqrt (1 - (psiHom p.1 (lastCoord (sphVec p.2))) ^ 2)) (𝓝 (s₀, x₀)) (𝓝 0) := by
      simpa [hpsi_sq] using hrad.tendsto (s₀, x₀)
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with p hp
    rw [dist_zero_right]
    unfold latHomInit
    dsimp only
    by_cases hyp : ‖initVec (sphVec p.2)‖ = 0
    · rw [if_pos hyp, norm_zero]; exact hε
    · rw [if_neg hyp, norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hyp)),
        div_mul_cancel₀ _ hyp]
      exact hp
  · have hne : ∀ᶠ p : unitInterval × Sph n in 𝓝 (s₀, x₀), ‖initVec (sphVec p.2)‖ ≠ 0 :=
      (continuous_norm.comp (continuous_initVec.comp (continuous_sphVec.comp continuous_snd))).continuousAt.eventually_ne hy0
    have hcont : ContinuousAt (fun p : unitInterval × Sph n =>
        (Real.sqrt (1 - (psiHom p.1 (lastCoord (sphVec p.2))) ^ 2) / ‖initVec (sphVec p.2)‖) •
          initVec (sphVec p.2)) (s₀, x₀) := by
      refine ContinuousAt.smul
        (f := fun p : unitInterval × Sph n =>
          Real.sqrt (1 - (psiHom p.1 (lastCoord (sphVec p.2))) ^ 2) / ‖initVec (sphVec p.2)‖)
        (g := fun p : unitInterval × Sph n => initVec (sphVec p.2)) ?_
        (continuous_initVec.comp (continuous_sphVec.comp continuous_snd)).continuousAt
      refine ContinuousAt.div ?_
        (continuous_norm.comp (continuous_initVec.comp (continuous_sphVec.comp continuous_snd))).continuousAt hy0
      exact (Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_psiHom.comp
          (continuous_fst.prodMk (continuous_lastCoord.comp (continuous_sphVec.comp continuous_snd)))).pow 2))).continuousAt
    exact hcont.congr (hne.mono fun p hp => by unfold latHomInit; dsimp only; rw [if_neg hp])

lemma continuous_latHomVec {n : ℕ} : Continuous (@latHomVec n) :=
  continuous_glueVec.comp (continuous_latHomInit.prodMk
    (continuous_psiHom.comp
      (continuous_fst.prodMk (continuous_lastCoord.comp (continuous_sphVec.comp continuous_snd)))))

/-- Latitude self-map `latMap n : Sph n ⟶ Sph n`. -/
def latMap (n : ℕ) : Sph n ⟶ Sph n :=
  TopCat.ofHom
    { toFun := fun x => mkSph (latHomVec (1, x)) (norm_latHomVec (1, x))
      continuous_toFun := continuous_uliftUp.comp
        ((continuous_latHomVec.comp (continuous_const.prodMk continuous_id)).subtype_mk _) }

/-- Explicit homotopy `𝟙 (Sph n) ≃ latMap n`. -/
def latMap_homotopy (n : ℕ) : TopCat.Homotopy (𝟙 (Sph n)) (latMap n) where
  toFun := fun p => mkSph (latHomVec p) (norm_latHomVec p)
  continuous_toFun := continuous_uliftUp.comp (continuous_latHomVec.subtype_mk _)
  map_zero_left := fun x => by
    apply sph_ext
    change latHomVec (0, x) = sphVec x
    rw [← glueVec_init_last (sphVec x)]
    unfold latHomVec latHomInit
    dsimp only
    have hpsi0 : psiHom 0 (lastCoord (sphVec x)) = lastCoord (sphVec x) := by
      unfold psiHom; simp
    rw [hpsi0]
    congr 1
    by_cases hy : ‖initVec (sphVec x)‖ = 0
    · rw [if_pos hy]; exact (norm_eq_zero.mp hy).symm
    · rw [if_neg hy, ← norm_initVec_eq_sqrt x, div_self hy, one_smul]
  map_one_left := fun _ => rfl


/-- Dense latitude set on `Sph n` over which `latMap n` has infinite fibers. -/
def denseLatSet (n : ℕ) : Set (Sph n) :=
  {x | ∃ k : ℕ, lastCoord (sphVec x) = 2 * qSeq k - 1}

lemma dense_denseLatSet {n : ℕ} (hn : 0 < n) : Dense (denseLatSet n) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  rcases hUne with ⟨x, hx⟩
  set y := initVec (sphVec x)
  set t₀ := lastCoord (sphVec x)
  have ht₀ : t₀ ∈ Set.Icc (-1 : ℝ) 1 := lastCoord_mem_Icc x
  let e : EuclideanSpace ℝ (Fin n) :=
    if ‖y‖ = 0 then WithLp.toLp 2 (fun i : Fin n => if i = ⟨0, hn⟩ then (1 : ℝ) else 0)
    else ‖y‖⁻¹ • y
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    by_cases hy : ‖y‖ = 0
    · rw [if_pos hy]
      have hsq : ‖WithLp.toLp 2 (fun i : Fin n => if i = ⟨0, hn⟩ then (1 : ℝ) else 0)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        rw [Finset.sum_eq_single ⟨0, hn⟩]
        · change ‖if (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ then (1 : ℝ) else 0‖ ^ 2 = 1; simp
        · intro i _ hi; change ‖if i = ⟨0, hn⟩ then (1 : ℝ) else 0‖ ^ 2 = 0; simp [hi]
        · intro h; exact (h (Finset.mem_univ _)).elim
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin n => if i = ⟨0, hn⟩ then (1 : ℝ) else 0))]
    · rw [if_neg hy, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)), inv_mul_cancel₀ hy]
  have he_scale : ‖y‖ • e = y := by
    dsimp only [e]
    by_cases hy : ‖y‖ = 0
    · rw [if_pos hy, hy, zero_smul]; exact (norm_eq_zero.mp hy).symm
    · rw [if_neg hy, smul_smul, mul_inv_cancel₀ hy, one_smul]
  -- Continuous meridian curve `γ : [-1, 1] → Sph n` passing through `x` at `t₀`.
  let γVec : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun r =>
    glueVec (Real.sqrt (max 0 (1 - r ^ 2)) • e) (max (-1) (min r 1))
  have hγ_norm : ∀ r ∈ Set.Icc (-1 : ℝ) 1, ‖γVec r‖ = 1 := by
    intro r hr
    have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hsq : ‖γVec r‖ ^ 2 = 1 := by
      dsimp only [γVec]
      rw [norm_sq_glueVec, max_eq_right h1r, min_eq_left hr.2, max_eq_right hr.1,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), he_norm, mul_one,
        Real.sq_sqrt h1r]
      ring
    nlinarith [norm_nonneg (γVec r)]
  let γ : Set.Icc (-1 : ℝ) 1 → Sph n := fun r => mkSph (γVec r.1) (hγ_norm r.1 r.2)
  have hγ_cont : Continuous γ := by
    refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
    refine continuous_glueVec.comp (Continuous.prodMk ?_ ?_)
    · exact (Real.continuous_sqrt.comp (continuous_const.max
        (continuous_const.sub (continuous_subtype_val.pow 2)))).smul continuous_const
    · exact continuous_const.max (continuous_subtype_val.min continuous_const)
  have hγ_at : γ ⟨t₀, ht₀⟩ = x := by
    apply sph_ext
    change γVec t₀ = sphVec x
    rw [← glueVec_init_last (sphVec x)]
    dsimp only [γVec]
    have h1t : 0 ≤ 1 - t₀ ^ 2 := by nlinarith [ht₀.1, ht₀.2]
    rw [max_eq_right h1t, min_eq_left ht₀.2, max_eq_right ht₀.1, ← norm_initVec_eq_sqrt x, he_scale]
  have hopen_pre : IsOpen (γ ⁻¹' U) := hU.preimage hγ_cont
  have hmem_pre : (⟨t₀, ht₀⟩ : Set.Icc (-1 : ℝ) 1) ∈ γ ⁻¹' U := by
    change γ ⟨t₀, ht₀⟩ ∈ U; rwa [hγ_at]
  rcases Metric.isOpen_iff.mp hopen_pre ⟨t₀, ht₀⟩ hmem_pre with ⟨δ, hδ, hball⟩
  set lo : ℝ := max (-1) (t₀ - δ / 2)
  set hi : ℝ := min 1 (t₀ + δ / 2)
  have hlohi : lo < hi := by
    dsimp only [lo, hi]
    rcases le_total (-1) (t₀ - δ / 2) with h1 | h1 <;> rcases le_total 1 (t₀ + δ / 2) with h2 | h2
    · rw [max_eq_right h1, min_eq_left h2]; linarith [ht₀.1, ht₀.2]
    · rw [max_eq_right h1, min_eq_right h2]; linarith
    · rw [max_eq_left h1, min_eq_left h2]; norm_num
    · rw [max_eq_left h1, min_eq_right h2]; linarith [ht₀.1, ht₀.2]
  have hlo_ge : -1 ≤ lo := le_max_left _ _
  have hhi_le : hi ≤ 1 := min_le_left _ _
  rcases exists_qSeq_mem_Ioo (a := (lo + 1) / 2) (b := (hi + 1) / 2)
      (by linarith) (by linarith) (by linarith) with ⟨k, hk1, hk2⟩
  set r : ℝ := 2 * qSeq k - 1
  have hr_mem : r ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [qSeq_pos k], by linarith [qSeq_lt_one k]⟩
  have hr_in_ball : (⟨r, hr_mem⟩ : Set.Icc (-1 : ℝ) 1) ∈ Metric.ball ⟨t₀, ht₀⟩ δ := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have hlo_lt : lo < r := by linarith
    have hr_lt_hi : r < hi := by linarith
    have hlo2 : t₀ - δ / 2 ≤ lo := le_max_right _ _
    have hhi2 : hi ≤ t₀ + δ / 2 := min_le_right _ _
    constructor <;> linarith
  refine ⟨γ ⟨r, hr_mem⟩, hball hr_in_ball, ⟨k, ?_⟩⟩
  change lastCoord (γVec r) = r
  dsimp only [γVec]
  unfold lastCoord
  rw [glueVec_last, min_eq_left hr_mem.2, max_eq_right hr_mem.1]

lemma infinite_fiber_latMap {n : ℕ} {x₀ : Sph n} (hx₀ : x₀ ∈ denseLatSet n) :
    (latMap n ⁻¹' {x₀}).Infinite := by
  rcases hx₀ with ⟨k, hk⟩
  set y₀ := initVec (sphVec x₀)
  set t₀ := lastCoord (sphVec x₀)
  have ht₀_lt : -1 < t₀ ∧ t₀ < 1 := by
    constructor <;> linarith [qSeq_pos k, qSeq_lt_one k]
  have hy₀_pos : 0 < ‖y₀‖ := by
    rw [norm_initVec_eq_sqrt x₀]
    apply Real.sqrt_pos.mpr
    have h1 : t₀ ^ 2 < 1 := by nlinarith [ht₀_lt.1, ht₀_lt.2]
    linarith
  set a : ℝ := jumpFun (qSeq k) - 1
  set b : ℝ := jumpFun (qSeq k) + (1 / 2 : ℝ) ^ (k + 1) - 1
  have hab : a < b := by dsimp only [a, b]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) by positivity]
  have ha_ge : -1 < a := by
    have h1 := jumpFun_sub_ge (qSeq_pos k).le
    rw [jumpFun_zero] at h1
    dsimp only [a]
    linarith [qSeq_pos k]
  have hb_le : b < 1 := by
    have h1 := jumpFun_jump_at k (qSeq_lt_one k)
    rw [jumpFun_one] at h1
    dsimp only [b]
    linarith
  -- Construct an injection `(a, b) ↪ latMap n ⁻¹' {x₀}`.
  let pre : Set.Ioo a b → Sph n := fun t =>
    let v : EuclideanSpace ℝ (Fin (n + 1)) :=
      glueVec ((Real.sqrt (1 - t.1 ^ 2) / ‖y₀‖) • y₀) t.1
    mkSph v (by
      have ht1 : 0 ≤ 1 - t.1 ^ 2 := by
        have ht_neg : -1 < t.1 := lt_trans ha_ge t.2.1
        have ht_pos : t.1 < 1 := lt_trans t.2.2 hb_le
        nlinarith
      have hsq : ‖v‖ ^ 2 = 1 := by
        dsimp only [v]
        rw [norm_sq_glueVec, norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hy₀_pos,
          div_mul_cancel₀ _ hy₀_pos.ne', Real.sq_sqrt ht1]
        ring
      nlinarith [norm_nonneg v])
  have hpre_inj : Function.Injective pre := by
    intro t₁ t₂ h
    apply Subtype.ext
    have hl := congrArg (fun z : Sph n => lastCoord (sphVec z)) h
    change glueVec _ t₁.1 (Fin.last n) = glueVec _ t₂.1 (Fin.last n) at hl
    rwa [glueVec_last, glueVec_last] at hl
  have hpre_maps : ∀ t : Set.Ioo a b, pre t ∈ latMap n ⁻¹' {x₀} := by
    intro t
    change latMap n (pre t) = x₀
    apply sph_ext
    change latHomVec (1, pre t) = sphVec x₀
    rw [← glueVec_init_last (sphVec x₀)]
    have hlast_pre : lastCoord (sphVec (pre t)) = t.1 := glueVec_last _ _
    have hinit_pre : initVec (sphVec (pre t)) = (Real.sqrt (1 - t.1 ^ 2) / ‖y₀‖) • y₀ := by
      ext i; exact glueVec_castSucc _ _ i
    have ht1_pos : 0 < 1 - t.1 ^ 2 := by
      have ht_neg : -1 < t.1 := lt_trans ha_ge t.2.1
      have ht_pos : t.1 < 1 := lt_trans t.2.2 hb_le
      nlinarith
    have hnorm_pre : ‖initVec (sphVec (pre t))‖ = Real.sqrt (1 - t.1 ^ 2) := by
      rw [hinit_pre, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_pos hy₀_pos, div_mul_cancel₀ _ hy₀_pos.ne']
    have hnorm_pos : 0 < ‖initVec (sphVec (pre t))‖ := by
      rw [hnorm_pre]; exact Real.sqrt_pos.mpr ht1_pos
    have hpsi_t : psi t.1 = t₀ := by
      unfold psi
      rw [phi_eq_qSeq_on_gap k (by dsimp only [a] at t; linarith [t.2.1])
        (by dsimp only [b] at t; linarith [t.2.2]), hk]
    have hpsiHom_t : psiHom 1 t.1 = t₀ := by
      unfold psiHom; simp [hpsi_t]
    unfold latHomVec latHomInit
    dsimp only
    rw [hlast_pre, hpsiHom_t, if_neg hnorm_pos.ne', hnorm_pre, hinit_pre, smul_smul]
    congr 1
    have hsqrt_t0 : Real.sqrt (1 - t₀ ^ 2) = ‖y₀‖ := (norm_initVec_eq_sqrt x₀).symm
    rw [hsqrt_t0]
    have hcoeff : ‖y₀‖ / Real.sqrt (1 - t.1 ^ 2) * (Real.sqrt (1 - t.1 ^ 2) / ‖y₀‖) = 1 := by
      field_simp [hy₀_pos.ne', (Real.sqrt_pos.mpr ht1_pos).ne']
    rw [hcoeff, one_smul]
  have : Infinite (Set.Ioo a b) := (Set.Ioo_infinite hab).to_subtype
  have himg_inf : (Set.range pre).Infinite :=
    Set.infinite_range_of_injective (α := Set.Ioo a b) hpre_inj
  refine himg_inf.mono ?_
  rintro _ ⟨t, rfl⟩
  exact hpre_maps t



-- From MO110925/Main.lean





theorem main_proof :
    ∀ n : ℕ, 0 < n → ∀ d : ℕ, 2 ≤ d →
      ∃ f : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n,
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) n).obj
          (ModuleCat.of ℤ ℤ)).map f =
            d • 𝟙 (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) n).obj
              (ModuleCat.of ℤ ℤ)).obj (TopCat.sphere.{0} n)) ∧
        ∃ X : Set (TopCat.sphere.{0} n), Dense X ∧
          ∀ x ∈ X, Set.Infinite {y : TopCat.sphere.{0} n | f y = x} := by
  intro n hn d hd2
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ k =>
    have hd : 0 < d := lt_of_lt_of_le (by norm_num) hd2
    let p : Sph (k + 1) ⟶ Sph (k + 1) := pinchFold (k + 1) d (Nat.succ_pos k) hd
    let f : Sph (k + 1) ⟶ Sph (k + 1) := p ≫ latMap (k + 1)
    refine ⟨f, ?_, denseLatSet (k + 1), dense_denseLatSet (Nat.succ_pos k), ?_⟩
    · change Hmap (k + 1) (p ≫ latMap (k + 1)) = d • 𝟙 (H (k + 1) (Sph (k + 1)))
      rw [Hmap_comp, homology_pinchFold_eq_nsmul k d hd,
        ← Hmap_congr_homotopy (k + 1) (latMap_homotopy (k + 1)), Hmap_id, Category.comp_id]
    · intro x hx
      have hlat_inf : (latMap (k + 1) ⁻¹' {x}).Infinite := infinite_fiber_latMap hx
      have hsurj : Function.Surjective p := surjective_pinchFold (k + 1) d (Nat.succ_pos k) hd
      have hpre_eq : {y : Sph (k + 1) | f y = x} = p ⁻¹' (latMap (k + 1) ⁻¹' {x}) := by
        ext y; rfl
      rw [hpre_eq]
      exact hlat_inf.preimage (fun z _ => hsurj z)



end

end MO110925

theorem OMA.solution : type_of% @OMA.S_mo_110925.main :=
  MO110925.main_proof
