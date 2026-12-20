import OMAStatements.S_mo_414317
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

-- Credit: @PianothShaveck
-- Source: https://mathoverflow.net/questions/414317
-- Crux. Compose two reflected contractions fixing their common body.
-- The resulting fixed points contain a weighted difference of the level
-- with itself. For the area estimate pair opposite vertical sections.

namespace CentralArea
open OMA.S_mo_414317 Set MeasureTheory
open scoped ENNReal Pointwise

def slice (K : Set Plane) (x : ℝ) := Prod.mk x ⁻¹' K

lemma interval {K : Set Plane} (hc : IsCompact K) (hv : Convex ℝ K)
    {x : ℝ} (hx : x ∈ Prod.fst '' K) :
    ∃ l u : ℝ, l ≤ u ∧ slice K x = Icc l u := by
  have hn : (slice K x).Nonempty := by
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := hx
    exact ⟨b, hab⟩
  have hcomp : IsCompact (slice K x) := by
    have e : slice K x = Prod.snd '' (K ∩ {p | p.1 = x}) := by
      ext y
      constructor
      · exact fun h => ⟨(x,y), ⟨h,rfl⟩,rfl⟩
      · rintro ⟨⟨a,b⟩, ⟨hab,ha⟩, rfl⟩
        change a = x at ha
        subst a
        exact hab
    rw [e]
    exact (hc.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
  have hconv : Convex ℝ (slice K x) := by
    intro y hy z hz a b ha hb he
    have h := hv (show (x,y) ∈ K from hy) (show (x,z) ∈ K from hz) ha hb he
    change (a*x + b*x, a*y + b*z) ∈ K at h
    rw [← add_mul, he, one_mul] at h
    exact h
  exact ⟨_, _, csInf_le_csSup hn hcomp.bddBelow hcomp.bddAbove,
    eq_Icc_of_connected_compact (hconv.isConnected hn) hcomp⟩

lemma section_le {K D : Set Plane} (hc : IsCompact K) (hv : Convex ℝ K)
    (hd : IsCompact D) (hw : Convex ℝ D)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = 1)
    (h : ∀ p ∈ K, ∀ q ∈ K, a • p - b • q ∈ D)
    {c x : ℝ} (hs : x ∈ Prod.fst '' K ↔ c-x ∈ Prod.fst '' K) :
    ENNReal.ofReal a * volume (slice K x) + ENNReal.ofReal b * volume (slice K (c-x)) ≤
      volume (slice D (x-b*c)) := by
  by_cases hx : x ∈ Prod.fst '' K
  · obtain ⟨l,u,hlu,h1⟩ := interval hc hv hx
    obtain ⟨r,s,hrs,h2⟩ := interval hc hv (hs.mp hx)
    have aux (y z : ℝ) (hy : y ∈ Icc l u) (hz : z ∈ Icc r s) :
        (x-b*c, a*y-b*z) ∈ D := by
      rw [← h1] at hy
      rw [← h2] at hz
      have hh := h (x,y) hy (c-x,z) hz
      change (a*x - b*(c-x), a*y-b*z) ∈ D at hh
      rwa [show a*x - b*(c-x) = x-b*c by linarith [congrArg (fun w : ℝ => w*x) he]] at hh
    have hL := aux l s (left_mem_Icc.mpr hlu) (right_mem_Icc.mpr hrs)
    have hU := aux u r (right_mem_Icc.mpr hlu) (left_mem_Icc.mpr hrs)
    obtain ⟨v,w,_,h3⟩ := interval hd hw (show x-b*c ∈ Prod.fst '' D from ⟨_, hL, rfl⟩)
    have h4 : a*l-b*s ∈ slice D (x-b*c) := hL
    have h5 : a*u-b*r ∈ slice D (x-b*c) := hU
    rw [h3] at h4 h5
    rw [h1,h2,h3,Real.volume_Icc,Real.volume_Icc,Real.volume_Icc,
      ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_add (mul_nonneg ha (sub_nonneg.mpr hlu)) (mul_nonneg hb (sub_nonneg.mpr hrs))]
    exact ENNReal.ofReal_le_ofReal (by linarith [h4.1,h5.2])
  · have empty (z : ℝ) (hz : z ∉ Prod.fst '' K) : slice K z = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y hy => hz ⟨(z,y),hy,rfl⟩
    rw [empty x hx, empty _ (mt hs.mpr hx)]
    simp

lemma area_le {K D : Set Plane} (hc : IsCompact K) (hv : Convex ℝ K)
    (hd : IsCompact D) (hw : Convex ℝ D)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = 1)
    (h : ∀ p ∈ K, ∀ q ∈ K, a • p - b • q ∈ D) : volume K ≤ volume D := by
  rcases K.eq_empty_or_nonempty with h0 | hn
  · simp [h0]
  have hi := eq_Icc_of_connected_compact ((hv.isConnected hn).image _ continuous_fst.continuousOn)
    (hc.image continuous_fst)
  let c := sInf (Prod.fst '' K) + sSup (Prod.fst '' K)
  have hs (x : ℝ) : x ∈ Prod.fst '' K ↔ c-x ∈ Prod.fst '' K := by
    unfold c
    generalize hS : sInf (Prod.fst '' K) = l
    generalize hT : sSup (Prod.fst '' K) = u
    rw [hS,hT] at hi
    rw [hi,mem_Icc,mem_Icc]
    constructor <;> intro H <;> constructor <;> linarith [H.1,H.2]
  let f (z : ℝ) := volume (slice K z)
  let g (z : ℝ) := volume (slice D z)
  have hle := lintegral_mono (μ := (volume : Measure ℝ))
    (fun x => section_le hc hv hd hw ha hb he h (hs x))
  have hm : Measurable f := measurable_measure_prodMk_left hc.measurableSet
  change (∫⁻ x, ENNReal.ofReal a * f x + ENNReal.ofReal b * f (c-x)) ≤
    ∫⁻ x, g (x-b*c) at hle
  rw [lintegral_add_left (f := fun x => ENNReal.ofReal a * f x) (measurable_const.mul hm), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_left_eq_self (μ := (volume : Measure ℝ)) f,
    lintegral_sub_right_eq_self g, ← add_mul, ← ENNReal.ofReal_add ha hb, he,
    ENNReal.ofReal_one, one_mul] at hle
  rw [Measure.volume_eq_prod, Measure.prod_apply hc.measurableSet, Measure.prod_apply hd.measurableSet]
  exact hle

lemma level_compact {K : Set Plane} (hc : IsCompact K) (t : ℝ) :
    IsCompact (level K t) := by
  have e : level K t = K ∩ ⋂ q ∈ K, {p : Plane | (1+t) • p - t • q ∈ K} := by
    ext x; simp [level]
  rw [e]
  apply hc.inter_right
  exact isClosed_iInter fun q => isClosed_iInter fun _ =>
    hc.isClosed.preimage (show Continuous (fun p : Plane => (1+t) • p - t • q) by fun_prop)

lemma level_convex {K : Set Plane} (hv : Convex ℝ K) (t : ℝ) :
    Convex ℝ (level K t) := by
  intro p hp q hq a b ha hb he
  refine ⟨hv hp.1 hq.1 ha hb he, fun z hz => ?_⟩
  have hh := hv (hp.2 z hz) (hq.2 z hz) ha hb he
  rw [show (1+t) • (a • p + b • q) - t • z =
    a • ((1+t) • p - t • z) + b • ((1+t) • q - t • z) by
      rw [show b = 1-a by linarith]; module]
  exact hh

lemma fixed {K : Set Plane} (hc : IsCompact K) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {p q : Plane} (hp : p ∈ level K t) (hq : q ∈ level K t) :
    (1-t)⁻¹ • (p - t • q) ∈ K := by
  let r := (1-t)⁻¹ • (p - t • q)
  have ht1 : 0 < 1-t := sub_pos.mpr ht.2
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn ⟨p,hp.1⟩
    (show ContinuousOn (fun z => ‖z-r‖) K by fun_prop)
  have h := hmin (hp.2 _ (hq.2 _ hx))
  change ‖x-r‖ ≤ ‖((1+t) • p - t • ((1+t) • q - t • x)) - r‖ at h
  have he : ((1+t) • p - t • ((1+t) • q - t • x)) - r = (t^2) • (x-r) := by
    ext <;> simp [r] <;> field_simp <;> ring
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] at h
  have hzero : x = r := by
    by_contra hn
    have hh : t^2 < 1 := by nlinarith [ht.1,ht.2]
    exact (not_lt_of_ge h) (mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr hn) hh)
  change r ∈ K
  rwa [← hzero]

lemma level_le {K : Set Plane} (hc : IsCompact K) (hv : Convex ℝ K)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    volume (level K t) ≤ volume (((1-t)/(1+t)) • K) := by
  have ht0 := ht.1
  have ht1 : 0 < 1-t := sub_pos.mpr ht.2
  refine area_le (level_compact hc t) (level_convex hv t) (hc.smul _) (hv.smul _)
    (a := 1/(1+t)) (b := t/(1+t)) (by positivity) (by positivity)
    (by field_simp) ?_
  intro p hp q hq
  refine ⟨_, fixed hc ht hp hq, ?_⟩
  ext <;> simp <;> field_simp

lemma symm_level {K : Set Plane} (hv : Convex ℝ K) (hs : ∀ p ∈ K, -p ∈ K)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((1-t)/(1+t)) • K ⊆ level K t := by
  rintro _ ⟨p,hp,rfl⟩
  have ht0 := ht.1
  have ht1 : 0 < 1-t := sub_pos.mpr ht.2
  have hi : 0 < 1+t := by positivity
  have hz : (0 : Plane) ∈ K := by
    have hh := hv hp (hs p hp) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simpa using hh
  refine ⟨hv.smul_mem_of_zero_mem hz hp ⟨by positivity, (div_le_one hi).mpr (by linarith)⟩, ?_⟩
  intro q hq
  rw [smul_smul, mul_div_cancel₀ _ hi.ne', sub_eq_add_neg, ← smul_neg]
  exact hv hp (hs q hq) ht1.le ht0.le (by ring)

def disk (d : ℝ) : Set Plane := {p | euclidSq p ≤ (d / 2)^2}

lemma disk_compact {d : ℝ} (hd : 0 ≤ d) : IsCompact (disk d) := by
  apply (isCompact_Icc.prod isCompact_Icc :
    IsCompact ((Icc (-d) d) ×ˢ (Icc (-d) d))).of_isClosed_subset
  · exact isClosed_le (show Continuous euclidSq by unfold euclidSq; fun_prop) continuous_const
  intro p hp
  change p.1 ^ 2 + p.2 ^ 2 ≤ (d / 2)^2 at hp
  simp only [mem_prod, mem_Icc]
  constructor <;> constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

lemma disk_convex (d : ℝ) : Convex ℝ (disk d) := by
  intro p hp q hq a b ha hb he
  change euclidSq p ≤ _ at hp
  change euclidSq q ≤ _ at hq
  have hh : euclidSq (a • p + b • q) + a*b*euclidSq (p-q) = a*euclidSq p + b*euclidSq q := by
    rw [show b = 1-a by linarith]
    simp [euclidSq]; ring
  change euclidSq (a • p + b • q) ≤ (d/2)^2
  have hpos : 0 ≤ a*b*euclidSq (p-q) := by unfold euclidSq; positivity
  linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb,
    congrArg (fun w : ℝ => w*(d/2)^2) he]

lemma disk_bound {K : Set Plane} (hc : IsCompact K) (hv : Convex ℝ K)
    {d : ℝ} (hd : HasDiameter K d) : volume K ≤ volume (disk d) := by
  refine area_le hc hv (disk_compact hd.1) (disk_convex d) (a := 1/2) (b := 1/2)
    (by norm_num) (by norm_num) (by norm_num) ?_
  intro p hp q hq
  have h := hd.2.1 p hp q hq
  change euclidSq _ ≤ (d/2)^2
  simp [euclidSq] at h ⊢
  linarith

lemma ellipse_compact {d : ℝ} (hd : 0 ≤ d) (s : ℝ) : IsCompact (ellipse d s) :=
  (disk_compact hd).image (show Continuous (fun p : Plane => (p.1, s * p.2)) by fun_prop)

lemma ellipse_convex (d s : ℝ) : Convex ℝ (ellipse d s) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ a b ha hb he
  refine ⟨_, disk_convex d hp hq ha hb he, ?_⟩
  ext <;> simp
  ring

lemma ellipse_symm (d s : ℝ) : ∀ p ∈ ellipse d s, -p ∈ ellipse d s := by
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨-p, ?_, ?_⟩
  · simpa [euclidSq] using hp
  · simp

lemma ellipse_area {d s : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) :
    volume (ellipse d s) = ENNReal.ofReal s * volume (disk d) := by
  have hi (x : ℝ) : slice (ellipse d s) x = s • slice (disk d) x := by
    ext y
    constructor
    · rintro ⟨⟨a,b⟩,hp,h⟩
      change (a,s*b) = (x,y) at h
      cases h
      exact ⟨b,hp,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(x,z),hz,rfl⟩
  rw [Measure.volume_eq_prod, Measure.prod_apply (ellipse_compact hd s).measurableSet,
    Measure.prod_apply (disk_compact hd).measurableSet, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  change volume (slice (ellipse d s) x) = ENNReal.ofReal s * volume (slice (disk d) x)
  rw [hi, Measure.addHaar_smul_of_nonneg volume hs]
  simp

lemma ellipse_diam {d s : ℝ} (hd : 0 ≤ d) (hs : s ∈ Ioc (0 : ℝ) 1) :
    HasDiameter (ellipse d s) d := by
  refine ⟨hd, ?_, ?_⟩
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    change euclidSq p ≤ _ at hp
    change euclidSq q ≤ _ at hq
    have hh : s^2 ≤ 1 := by nlinarith [hs.1,hs.2]
    have hy := mul_le_mul_of_nonneg_right hh (sq_nonneg (p.2 - q.2))
    simp [euclidSq] at hp hq ⊢
    linarith [sq_nonneg (p.1 + q.1),sq_nonneg (p.2 + q.2)]
  · refine ⟨_, ⟨(d/2,0), ?_, rfl⟩, _, ⟨(-(d/2),0), ?_, rfl⟩, ?_⟩ <;>
      simp [euclidSq]

lemma compare {K H : Set Plane} (hk : Body K) (hh : Body H) (hs : ∀ p ∈ H, -p ∈ H)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    volume (level K t) ≤ volume (level H t) := by
  refine (level_le hk.1 hk.2.1 ht).trans (le_trans ?_ (measure_mono (symm_level hh.2.1 hs ht)))
  let : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
    inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ)))
  rw [Measure.addHaar_smul, Measure.addHaar_smul, hk.2.2, hh.2.2]

end CentralArea

open OMA.S_mo_414317 CentralArea Set MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_414317.main := by
  rintro d ⟨A,hA,hD⟩
  have hd := hD.1
  have hle : 1 ≤ volume (disk d) := hA.2.2 ▸ disk_bound hA.1 hA.2.1 hD
  have hfin := (disk_compact hd).measure_lt_top (μ := volume)
  let s := (volume (disk d)).toReal⁻¹
  have hone : 1 ≤ (volume (disk d)).toReal := by
    simpa using ENNReal.toReal_mono hfin.ne hle
  have hs : s ∈ Ioc (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ hone⟩
  have hb : Body (ellipse d s) := by
    refine ⟨ellipse_compact hd _, ellipse_convex _ _, ?_⟩
    unfold s at *
    rw [ellipse_area hd hs.1.le, ENNReal.ofReal_inv_of_pos (by linarith),
      ENNReal.ofReal_toReal hfin.ne, ENNReal.inv_mul_cancel (ne_of_gt (lt_of_lt_of_le zero_lt_one hle)) hfin.ne]
  refine ⟨s,hs,hb,ellipse_diam hd hs,?_⟩
  intro K hK
  have hcomp (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) := compare hK hb (ellipse_symm d s) ht
  exact ⟨lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hcomp), hcomp⟩
