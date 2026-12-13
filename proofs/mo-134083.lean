import OMAStatements.S_mo_134083
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #187416 by xor2k.

open OMA.S_mo_134083
open Set

namespace OMA.Mo134083Proof

lemma le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra! hab
  have hh := mul_pos (sub_pos.mpr hab) (show 0 < a + b by linarith)
  nlinarith only [h, hh]

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma frontier_mem_iff {A : Set E} (hA : IsClosed A) {x : E} :
    x ∈ frontier A ↔ x ∈ A ∧ x ∉ interior A := by
  change (x ∈ closure A ∧ x ∉ interior A) ↔ x ∈ A ∧ x ∉ interior A
  rw [hA.closure_eq]

lemma unit_direction {v : E} (hv : v ≠ 0) :
    ∃ n : E, ‖n‖ = 1 ∧ v = ‖v‖ • n := by
  have h : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul_of_nonneg (inv_nonneg.mpr h.le), inv_mul_cancel₀ h.ne']
  · rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]

lemma interior_move {A : Set E} {q n : E} (hq : q ∈ interior A) (hn : ‖n‖ = 1) :
    ∃ e : ℝ, 0 < e ∧ q + e • n ∈ A := by
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  refine ⟨d / 2, by positivity, hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
    norm_smul_of_nonneg (by positivity : 0 ≤ d / 2), hn, mul_one]
  linarith

lemma support_not_interior {A : Set E} {q n : E} (hn : ‖n‖ = 1)
    (h : ∀ a ∈ A, inner ℝ n a ≤ inner ℝ n q) : q ∉ interior A := by
  intro hq
  obtain ⟨e, he, ham⟩ := interior_move hq hn
  have hh := h _ ham
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn] at hh
  norm_num at hh
  linarith

lemma boundary_support [CompleteSpace E] {A : Set E} (hconv : Convex ℝ A)
    (hint : (interior A).Nonempty) {q : E} (hq : q ∉ interior A) :
    ∃ n : E, ‖n‖ = 1 ∧ ∀ a ∈ A, inner ℝ n a ≤ inner ℝ n q := by
  obtain ⟨L, hL, hsupport⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hconv hq hint
  let v : E := (InnerProductSpace.toDual ℝ E).symm L
  have hv : v ≠ 0 := by
    intro he
    apply hL
    have hh := (InnerProductSpace.toDual ℝ E).apply_symm_apply L
    change (InnerProductSpace.toDual ℝ E) v = L at hh
    simpa [he] using hh.symm
  obtain ⟨n, hn, hvn⟩ := unit_direction hv
  refine ⟨n, hn, fun a ha => ?_⟩
  have heval (b : E) : inner ℝ v b = L b := by
    simp [v]
  have h := hsupport a ha
  rw [← heval a, ← heval q, hvn, real_inner_smul_left, real_inner_smul_left] at h
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hv)).mp h

def IsProjection (A : Set E) (p q : E) : Prop :=
  q ∈ A ∧ ∀ z ∈ A, inner ℝ (p - q) (z - q) ≤ 0

lemma projection_exists [CompleteSpace E] {A : Set E}
    (hA : IsCompact A) (hne : A.Nonempty) (hconv : Convex ℝ A) :
    ∃ P : E → E, ∀ p, IsProjection A p (P p) := by
  classical
  have h (p : E) : ∃ q, IsProjection A p q := by
    obtain ⟨q, hq, he⟩ := exists_norm_eq_iInf_of_complete_convex hne hA.isComplete hconv p
    exact ⟨q, hq, (norm_eq_iInf_iff_real_inner_le_zero hconv hq).mp he⟩
  choose P hP using h
  exact ⟨P, hP⟩

lemma projection_short {A : Set E} {p p' q q' : E}
    (h : IsProjection A p q) (h' : IsProjection A p' q') :
    ‖q - q'‖ ≤ ‖p - p'‖ := by
  have h₁ := h.2 q' h'.1
  have h₂ := h'.2 q h.1
  have hs : 0 ≤ inner ℝ ((p - q) - (p' - q')) (q - q') := by
    simp only [inner_sub_left, inner_sub_right] at h₁ h₂ ⊢
    linarith
  rw [show (p - q) - (p' - q') = (p - p') - (q - q') by abel,
    inner_sub_left, real_inner_self_eq_norm_sq] at hs
  have hb := real_inner_le_norm (p - p') (q - q')
  by_contra! hf
  have hp := mul_pos (sub_pos.mpr hf) ((norm_nonneg (p - p')).trans_lt hf)
  nlinarith only [hs, hb, hp]

lemma projection_eq {A : Set E} {p q q' : E}
    (h : IsProjection A p q) (h' : IsProjection A p q') : q = q' := by
  have hh := projection_short h h'
  rw [sub_self, norm_zero] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

lemma projection_normal {A : Set E} {p q : E} (h : IsProjection A p q) (hp : p ≠ q) :
    ∃ n : E, ‖n‖ = 1 ∧ p = q + ‖p - q‖ • n ∧
      ∀ a ∈ A, inner ℝ n a ≤ inner ℝ n q := by
  obtain ⟨n, hn, he⟩ := unit_direction (sub_ne_zero.mpr hp)
  refine ⟨n, hn, ?_, fun a ha => ?_⟩
  · rw [← he] <;> abel
  · have hh := h.2 a ha
    rw [he, real_inner_smul_left, inner_sub_right] at hh
    by_contra! hbad
    exact (not_lt_of_ge hh)
      (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp)) (sub_pos.mpr hbad))

lemma projection_boundary {A B : Set E} (hAB : A ⊆ B)
    (hA : IsClosed A) {p q : E} (hp : p ∈ frontier B) (h : IsProjection A p q) :
    q ∈ frontier A := by
  refine (frontier_mem_iff hA).mpr ⟨h.1, ?_⟩
  by_cases he : p = q
  · subst p
    exact fun hi => (show q ∉ interior B from hp.2) (interior_mono hAB hi)
  · obtain ⟨n, hn, _, hsup⟩ := projection_normal h he
    exact support_not_interior hn hsup

lemma projection_onto [CompleteSpace E] {A B : Set E} (hAB : A ⊆ B)
    (hB : IsCompact B) (hA : IsClosed A) (hconv : Convex ℝ A)
    (hint : (interior A).Nonempty) {P : E → E} (hP : ∀ p, IsProjection A p (P p))
    {q : E} (hq : q ∈ frontier A) : ∃ p ∈ frontier B, P p = q := by
  have hLip : LipschitzWith 1 P := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using projection_short (hP x) (hP y)
  have hqc := (frontier_mem_iff hA).mp hq
  obtain ⟨n, hn, hsup⟩ := boundary_support hconv hint hqc.2
  let S := B ∩ P ⁻¹' ({q} : Set E)
  have hS : IsCompact S := hB.inter_right (isClosed_singleton.preimage hLip.continuous)
  have hPq : P q = q := projection_eq (hP q) ⟨hqc.1, by simp⟩
  have hsne : S.Nonempty := ⟨q, hAB hqc.1, by simpa using hPq⟩
  have hc : Continuous (fun x : E => inner ℝ n x) := by
    first
    | fun_prop
    | exact (InnerProductSpace.toDual ℝ E n).continuous
  obtain ⟨p, hp, hm⟩ := hS.exists_isMaxOn hsne hc.continuousOn
  have hpp : P p = q := by simpa using hp.2
  refine ⟨p, (frontier_mem_iff hB.isClosed).mpr ⟨hp.1, ?_⟩, hpp⟩
  intro hpi
  obtain ⟨e, he, hpe⟩ := interior_move hpi hn
  have hvar : IsProjection A (p + e • n) q := by
    refine ⟨hqc.1, fun a ha => ?_⟩
    have hpvar := (hP p).2 a ha
    rw [hpp] at hpvar
    rw [show p + e • n - q = (p - q) + e • n by abel, inner_add_left,
      real_inner_smul_left, inner_sub_right n]
    exact add_nonpos hpvar (mul_nonpos_of_nonneg_of_nonpos he.le (sub_nonpos.mpr (hsup a ha)))
  have hp' : p + e • n ∈ S :=
    ⟨hpe, by simpa using projection_eq (hP _) hvar⟩
  have hmax : inner ℝ n (p + e • n) ≤ inner ℝ n p := hm hp'
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn] at hmax
  norm_num at hmax
  linarith

def family (K : Set E) (t : ℝ) : Set E :=
  convexHull ℝ (K ∪ Metric.closedBall 0 t)

lemma family_left (K : Set E) (t : ℝ) : K ⊆ family K t :=
  Subset.trans subset_union_left (subset_convexHull ℝ _)

lemma family_right (K : Set E) (t : ℝ) : Metric.closedBall 0 t ⊆ family K t :=
  Subset.trans subset_union_right (subset_convexHull ℝ _)

lemma family_mono (K : Set E) {s t : ℝ} (h : s ≤ t) : family K s ⊆ family K t := by
  apply convexHull_mono
  rintro x (hx | hx)
  · exact Or.inl hx
  · exact Or.inr (Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hx).trans h))

lemma family_mem {K : Set E} (hc : Convex ℝ K) (hn : K.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) {p : E} :
    p ∈ family K t ↔
      ∃ (k : ℝ) (a z : E), k ∈ Icc 0 1 ∧ a ∈ K ∧ ‖z‖ ≤ t ∧
        p = k • a + (1 - k) • z := by
  unfold family
  rw [hc.convexHull_union (convex_closedBall (0 : E) t)
    hn ⟨0, Metric.mem_closedBall_self ht⟩, mem_convexJoin]
  constructor
  · rintro ⟨a, ha, z, hz, hp⟩
    rw [segment_symm, segment_eq_image] at hp
    obtain ⟨k, hk, he⟩ := hp
    exact ⟨k, a, z, hk, ha, by simpa only [Metric.mem_closedBall, dist_zero_right] using hz,
      by simpa only [add_comm] using he.symm⟩
  · rintro ⟨k, a, z, hk, ha, hz, he⟩
    refine ⟨a, ha, z, by simpa only [Metric.mem_closedBall, dist_zero_right] using hz, ?_⟩
    rw [segment_symm, segment_eq_image]
    exact ⟨k, hk, by simpa only [add_comm] using he.symm⟩

lemma family_compact [ProperSpace E] {K : Set E} (hK : IsCompact K)
    (hc : Convex ℝ K) (hn : K.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    IsCompact (family K t) := by
  let F : ℝ × E × E → E := fun x => x.1 • x.2.1 + (1 - x.1) • x.2.2
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  have he : family K t = F '' ((Icc 0 1 : Set ℝ) ×ˢ (K ×ˢ Metric.closedBall 0 t)) := by
    ext x
    rw [family_mem hc hn ht]
    constructor
    · rintro ⟨k, a, z, hk, ha, hz, rfl⟩
      exact ⟨(k, a, z), ⟨hk, ha, by simpa only [Metric.mem_closedBall, dist_zero_right] using hz⟩, rfl⟩
    · rintro ⟨⟨k, a, z⟩, ⟨hk, ha, hz⟩, rfl⟩
      exact ⟨k, a, z, hk, ha, by simpa only [Metric.mem_closedBall, dist_zero_right] using hz, rfl⟩
  rw [he]
  exact (isCompact_Icc.prod (hK.prod (isCompact_closedBall 0 t))).image hF

lemma family_bound {K : Set E} {t R : ℝ}
    (hK : K ⊆ Metric.closedBall 0 R) (ht : t ≤ R) :
    family K t ⊆ Metric.closedBall 0 R := by
  apply convexHull_min _ (convex_closedBall (0 : E) R)
  rintro x (hx | hx)
  · exact hK hx
  · exact Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hx).trans ht)

structure ProjectionData (K : Set E) (s t η : ℝ) (p q : E) where
  n : E
  a : E
  k : ℝ
  b : ℝ
  unit : ‖n‖ = 1
  anchor : a ∈ K
  weight : k ∈ Icc 0 1
  shift_nonneg : 0 ≤ b
  shift_le : b ≤ (t - s) * (1 - k)
  shift_eq : p = q + b • n
  support : ∀ z ∈ family K s, inner ℝ n z ≤ inner ℝ n q
  height : s ≤ inner ℝ n q
  anchor_error : k * (inner ℝ n q - inner ℝ n a) ≤ t - s
  ball_error : (1 - k) * (inner ℝ n q - s) ≤ t - s
  residual : ‖q - (k • a + s • ((1 - k) • n))‖ ≤ 2 * η

set_option maxHeartbeats 0 in
lemma projection_data [CompleteSpace E] {K : Set E} (hc : Convex ℝ K)
    (hK : K.Nonempty) {s t R η : ℝ} (hs : 0 < s) (hst : s ≤ t) (htR : t ≤ R)
    (hη : 0 ≤ η) (hstep : t - s ≤ η) (hsmall : 2 * R * (t - s) ≤ η ^ 2)
    {p q : E} (hp : p ∈ family K t) (hq : q ∈ frontier (family K s))
    (hproj : IsProjection (family K s) p q) :
    Nonempty (ProjectionData K s t η p q) := by
  have ht := hs.trans_le hst
  have hd : 0 ≤ t - s := sub_nonneg.mpr hst
  have hsc : Convex ℝ (family K s) := convex_convexHull ℝ _
  have hInt : (interior (family K s)).Nonempty :=
    ⟨0, interior_maximal (Subset.trans Metric.ball_subset_closedBall (family_right K s))
      Metric.isOpen_ball (Metric.mem_ball_self hs)⟩
  have hnex : ∃ n : E, ∃ b : ℝ, ‖n‖ = 1 ∧ 0 ≤ b ∧ p = q + b • n ∧
      ∀ z ∈ family K s, inner ℝ n z ≤ inner ℝ n q := by
    by_cases he : p = q
    · obtain ⟨n, hn, hsup⟩ := boundary_support hsc hInt (show q ∉ interior (family K s) from hq.2)
      exact ⟨n, 0, hn, le_rfl, by simpa using he, hsup⟩
    · obtain ⟨n, hn, heq, hsup⟩ := projection_normal hproj he
      exact ⟨n, ‖p - q‖, hn, norm_nonneg _, heq, hsup⟩
  obtain ⟨n, b, hn, hb, hshift, hsup⟩ := hnex
  obtain ⟨k, a, z, hk, ha, hz, heq⟩ := (family_mem hc hK ht.le).mp hp
  have hh : s ≤ inner ℝ n q := by
    have hm : s • n ∈ Metric.closedBall (0 : E) s := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul_of_nonneg hs.le, hn, mul_one, le_rfl]
    have h := hsup _ (family_right K s hm)
    simpa only [real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] using h
  have han := hsup _ (family_left K s ha)
  have hzn : inner ℝ n z ≤ t := by
    have h := real_inner_le_norm n z
    rw [hn, one_mul] at h
    exact h.trans hz
  have hedup : inner ℝ n (k • a + (1 - k) • z) = inner ℝ n (q + b • n) :=
    congrArg (inner ℝ n) (heq.symm.trans hshift)
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn,
    one_pow, mul_one] at hedup
  have hidentity :
      (t - s) * (1 - k) =
        b + k * (inner ℝ n q - inner ℝ n a) +
          (1 - k) * (inner ℝ n q - s) + (1 - k) * (t - inner ℝ n z) := by
    linear_combination hedup
  have hk0 : 0 ≤ k := hk.1
  have hk1 : k ≤ 1 := hk.2
  have hw : 0 ≤ 1 - k := sub_nonneg.mpr hk1
  have hka := mul_nonneg hk0 (sub_nonneg.mpr han)
  have hbs := mul_nonneg hw (sub_nonneg.mpr hh)
  have hzz := mul_nonneg hw (sub_nonneg.mpr hzn)
  have htot : (t - s) * (1 - k) ≤ t - s := by
    nlinarith only [mul_nonneg hd hk0]
  have hbb : b ≤ (t - s) * (1 - k) := by
    linarith only [hidentity, hka, hbs, hzz]
  have hza : (1 - k) * (t - inner ℝ n z) ≤ t - s := by
    linarith only [hidentity, htot, hb, hka, hbs]
  refine ⟨⟨n, a, k, b, hn, ha, hk, hb, hbb, hshift, hsup, hh, ?_, ?_, ?_⟩⟩
  · linarith only [hidentity, htot, hb, hbs, hzz]
  · linarith only [hidentity, htot, hb, hka, hzz]
  · have hraw : ‖z - t • n‖ ^ 2 ≤ 2 * t * (t - inner ℝ n z) := by
      rw [norm_sub_sq_real, norm_smul_of_nonneg ht.le, hn, mul_one,
        real_inner_smul_right, real_inner_comm n z]
      nlinarith only [pow_le_pow_left₀ (norm_nonneg z) hz 2]
    have hweighted : ‖(1 - k) • (z - t • n)‖ ≤ η := by
      apply le_of_sq_le hη
      rw [norm_smul_of_nonneg hw, mul_pow]
      calc
        (1 - k) ^ 2 * ‖z - t • n‖ ^ 2 ≤
            (1 - k) ^ 2 * (2 * t * (t - inner ℝ n z)) :=
          mul_le_mul_of_nonneg_left hraw (sq_nonneg _)
        _ = 2 * t * ((1 - k) * ((1 - k) * (t - inner ℝ n z))) := by ring
        _ ≤ 2 * t * (t - s) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (mul_le_of_le_one_left hzz (by linarith only [hk0])).trans hza
        _ ≤ 2 * R * (t - s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htR (by norm_num)) hd
        _ ≤ η ^ 2 := hsmall
    have hvec : q - (k • a + s • ((1 - k) • n)) =
        (1 - k) • (z - t • n) + ((t - s) * (1 - k) - b) • n := by
      calc
        q - (k • a + s • ((1 - k) • n)) =
            p - b • n - (k • a + s • ((1 - k) • n)) := by rw [hshift] <;> abel
        _ = _ := by rw [heq] <;> module
    rw [hvec]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul_of_nonneg (sub_nonneg.mpr hbb), hn, mul_one]
    linarith only [hweighted, htot, hstep, hb]

lemma weighted_product {k l u v δ : ℝ}
    (hk : k ∈ Icc 0 1) (hl : l ∈ Icc 0 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ δ) (hv' : v ≤ δ) : -δ ≤ (k - l) * (u - v) := by
  have hk0 : 0 ≤ k := hk.1
  have hk1 : k ≤ 1 := hk.2
  have hl0 : 0 ≤ l := hl.1
  have hl1 : l ≤ 1 := hl.2
  have h₁ : |k - l| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : |u - v| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₃ : |(k - l) * (u - v)| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₁).trans h₂
  linarith only [h₃, neg_abs_le ((k - l) * (u - v))]

set_option maxHeartbeats 0 in
lemma projection_pair {K : Set E} {s t R η r ε : ℝ}
    (hr : 0 < r) (hrs : r ≤ s) (hst : s ≤ t) (htR : t ≤ R)
    (hη : 0 ≤ η) (hstep : t - s ≤ η) (hε : 0 ≤ ε)
    (herr : 46 * R * η ≤ ε * r ^ 3) {p p' q q' : E}
    (hq : q ∈ family K s) (hq' : q' ∈ family K s)
    (hK : K ⊆ Metric.closedBall 0 R) (hqn : ‖q‖ ≤ R) (hq'n : ‖q'‖ ≤ R)
    (d : ProjectionData K s t η p q) (d' : ProjectionData K s t η p' q') :
    ‖p - p'‖ ^ 2 / t ^ 2 ≤ ‖q - q'‖ ^ 2 / s ^ 2 + ε * (t - s) := by
  let δ := t - s
  let k := d.k
  let l := d'.k
  let n := d.n
  let m := d'.n
  let B := k • d.a - l • d'.a
  let V := (1 - k) • n - (1 - l) • m
  let W := d.b • n - d'.b • m
  let X := q - q'
  let Z := X - (B + s • V)
  let A := inner ℝ n q
  let A' := inner ℝ m q'
  have hs : 0 < s := hr.trans_le hrs
  have ht := hs.trans_le hst
  have hR := ht.trans_le htR
  have hsR := hst.trans htR
  have hδ : 0 ≤ δ := sub_nonneg.mpr hst
  have hδη : δ ≤ η := hstep
  have hk0 : 0 ≤ k := d.weight.1
  have hk1 : k ≤ 1 := d.weight.2
  have hl0 : 0 ≤ l := d'.weight.1
  have hl1 : l ≤ 1 := d'.weight.2
  have hkn : 0 ≤ 1 - k := sub_nonneg.mpr hk1
  have hln : 0 ≤ 1 - l := sub_nonneg.mpr hl1
  have hsA : s ≤ A := d.height
  have hsA' : s ≤ A' := d'.height
  have ha : ‖d.a‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hK d.anchor
  have ha' : ‖d'.a‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hK d'.anchor
  have hB : ‖B‖ ≤ 2 * R := by
    change ‖k • d.a - l • d'.a‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul_of_nonneg hk0, norm_smul_of_nonneg hl0]
    have h₁ := (mul_le_of_le_one_left (norm_nonneg d.a) hk1).trans ha
    have h₂ := (mul_le_of_le_one_left (norm_nonneg d'.a) hl1).trans ha'
    linarith only [h₁, h₂]
  have hX : ‖X‖ ≤ 2 * R := (norm_sub_le q q').trans (by linarith only [hqn, hq'n])
  have hZ : ‖Z‖ ≤ 4 * η := by
    have he : Z = (q - (k • d.a + s • ((1 - k) • n))) -
        (q' - (l • d'.a + s • ((1 - l) • m))) := by
      dsimp only [Z, X, B, V]
      module
    rw [he]
    have hd₁ : ‖q - (k • d.a + s • ((1 - k) • n))‖ ≤ 2 * η := d.residual
    have hd₂ : ‖q' - (l • d'.a + s • ((1 - l) • m))‖ ≤ 2 * η := d'.residual
    exact (norm_sub_le _ _).trans (by linarith only [hd₁, hd₂])
  have hnB : (k - l) * A - δ ≤ inner ℝ n B := by
    have h₁ : k * (A - inner ℝ n d.a) ≤ δ := d.anchor_error
    have h₂ : inner ℝ n d'.a ≤ A := d.support _ (family_left K s d'.anchor)
    dsimp only [B]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    nlinarith only [h₁, mul_nonneg hl0 (sub_nonneg.mpr h₂)]
  have hmB : inner ℝ m B ≤ (k - l) * A' + δ := by
    have h₁ : l * (A' - inner ℝ m d'.a) ≤ δ := d'.anchor_error
    have h₂ : inner ℝ m d.a ≤ A' := d'.support _ (family_left K s d.anchor)
    dsimp only [B]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    nlinarith only [h₁, mul_nonneg hk0 (sub_nonneg.mpr h₂)]
  have hgap : s * |k - l| ≤ ‖B‖ + δ := by
    rcases le_total l k with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      have hc : inner ℝ n B ≤ ‖B‖ := by
        have hn : ‖n‖ = 1 := d.unit
        simpa only [hn, one_mul] using real_inner_le_norm n B
      nlinarith only [hnB, hc, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hsA)]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      have hc : -‖B‖ ≤ inner ℝ m B := by
        have hh := abs_real_inner_le_norm m B
        rw [show ‖m‖ = 1 from d'.unit, one_mul] at hh
        linarith only [hh, neg_abs_le (inner ℝ m B)]
      nlinarith only [hmB, hc, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hsA')]
  have hweight : |k - l| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hgapR : s * |k - l| ≤ R :=
    (mul_le_of_le_one_right hs.le hweight).trans hsR
  have hBsquare : s ^ 2 * (k - l) ^ 2 ≤ ‖B‖ ^ 2 + 2 * R * δ := by
    have h₁ := mul_nonneg (show 0 ≤ s * |k - l| by positivity)
      (sub_nonneg.mpr hgap)
    have h₂ := sq_nonneg (‖B‖ - s * |k - l|)
    have h₃ := mul_nonneg (sub_nonneg.mpr hgapR) hδ
    have h₄ : (s * |k - l|) ^ 2 = s ^ 2 * (k - l) ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith only [h₁, h₂, h₃, h₄]
  have hVB : -(s * (k - l) ^ 2 + 3 * δ) ≤ inner ℝ V B := by
    have hd₁ : (1 - k) * (A - s) ≤ δ := d.ball_error
    have hd₂ : (1 - l) * (A' - s) ≤ δ := d'.ball_error
    have hprod := weighted_product (show k ∈ Icc 0 1 from d.weight)
      (show l ∈ Icc 0 1 from d'.weight)
      (mul_nonneg hkn (sub_nonneg.mpr hsA)) (mul_nonneg hln (sub_nonneg.mpr hsA'))
      hd₁ hd₂
    have h₁ := mul_le_mul_of_nonneg_left hnB hkn
    have h₂ := mul_le_mul_of_nonneg_left hmB hln
    dsimp only [V]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith only [hprod, h₁, h₂, mul_nonneg hk0 hδ, mul_nonneg hl0 hδ]
  have hZX : |inner ℝ Z X| ≤ 8 * R * η := by
    calc
      _ ≤ ‖Z‖ * ‖X‖ := abs_real_inner_le_norm _ _
      _ ≤ (4 * η) * (2 * R) := mul_le_mul hZ hX (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hZB : |inner ℝ Z B| ≤ 8 * R * η := by
    calc
      _ ≤ ‖Z‖ * ‖B‖ := abs_real_inner_le_norm _ _
      _ ≤ (4 * η) * (2 * R) := mul_le_mul hZ hB (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hXB : -(5 * R * δ + 8 * R * η) ≤ inner ℝ X B := by
    have hsplit : X = Z + (B + s • V) := by dsimp only [Z]; abel
    rw [hsplit, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hv := mul_le_mul_of_nonneg_left hVB hs.le
    nlinarith only [hv, hBsquare, hZB, neg_abs_le (inner ℝ Z B),
      mul_nonneg (sub_nonneg.mpr hsR) hδ]
  have hVX : s * inner ℝ V X ≤ ‖X‖ ^ 2 + 21 * R * η := by
    have he : s • V = X - B - Z := by dsimp only [Z]; abel
    have hI : s * inner ℝ V X = ‖X‖ ^ 2 - inner ℝ X B - inner ℝ Z X := by
      rw [← real_inner_smul_left, he, inner_sub_left, inner_sub_left,
        real_inner_self_eq_norm_sq, real_inner_comm B X]
    nlinarith only [hI, hXB, hZX, neg_abs_le (inner ℝ Z X),
      mul_nonneg hR.le (sub_nonneg.mpr hδη)]
  have hnX : 0 ≤ inner ℝ n X := by
    change 0 ≤ inner ℝ n (q - q')
    rw [inner_sub_right]
    exact sub_nonneg.mpr (d.support _ hq')
  have hmX : inner ℝ m X ≤ 0 := by
    change inner ℝ m (q - q') ≤ 0
    rw [inner_sub_right]
    exact sub_nonpos.mpr (d'.support _ hq)
  have hb : d.b ≤ δ * (1 - k) := d.shift_le
  have hb' : d'.b ≤ δ * (1 - l) := d'.shift_le
  have hWX : inner ℝ W X ≤ δ * inner ℝ V X := by
    dsimp only [W, V]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    have h₁ := mul_le_mul_of_nonneg_right hb hnX
    have h₂ := mul_le_mul_of_nonneg_right hb' (neg_nonneg.mpr hmX)
    nlinarith only [h₁, h₂]
  have hSW : s * inner ℝ W X ≤ δ * (‖X‖ ^ 2 + 21 * R * η) := by
    have h₁ := mul_le_mul_of_nonneg_left hWX hs.le
    have h₂ := mul_le_mul_of_nonneg_left hVX hδ
    nlinarith only [h₁, h₂]
  have hW : ‖W‖ ≤ 2 * δ := by
    change ‖d.b • n - d'.b • m‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul_of_nonneg d.shift_nonneg, norm_smul_of_nonneg d'.shift_nonneg,
      show ‖n‖ = 1 from d.unit, show ‖m‖ = 1 from d'.unit, mul_one, mul_one]
    nlinarith only [hb, hb', mul_nonneg hδ hk0, mul_nonneg hδ hl0]
  have hpX : p - p' = X + W := by
    calc
      p - p' = (q + d.b • n) - (q' + d'.b • m) :=
        congrArg₂ (fun u v : E => u - v) d.shift_eq d'.shift_eq
      _ = X + W := by
        dsimp only [X, W]
        abel
  have hnorm := norm_add_sq_real X W
  rw [← hpX, real_inner_comm W X] at hnorm
  have hWB : s * ‖W‖ ^ 2 ≤ 4 * R * η * δ := by
    calc
      _ ≤ s * (2 * δ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hW 2) hs.le
      _ = 4 * (s * δ) * δ := by ring
      _ ≤ 4 * (R * η) * δ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul hsR hδη hδ hR.le) (by norm_num)) hδ
      _ = _ := by ring
  have hscaled : s ^ 2 * ‖p - p'‖ ^ 2 ≤ t ^ 2 * ‖X‖ ^ 2 + 46 * R * η * δ * s := by
    have h₁ := mul_le_mul_of_nonneg_left hSW hs.le
    have h₂ := mul_le_mul_of_nonneg_left hWB hs.le
    have h₃ := congrArg (fun u : ℝ => s ^ 2 * u) hnorm
    have h₄ := mul_nonneg (sq_nonneg δ) (sq_nonneg ‖X‖)
    dsimp only [δ] at h₁ h₂ h₄ ⊢
    nlinarith only [h₁, h₂, h₃, h₄]
  have hrst : r ^ 3 ≤ s * t ^ 2 := by
    calc
      r ^ 3 = r * r ^ 2 := by ring
      _ ≤ s * t ^ 2 := mul_le_mul hrs
        (pow_le_pow_left₀ hr.le (hrs.trans hst) 2) (sq_nonneg _) hs.le
  have hlast : 46 * R * η * δ * s ≤ ε * δ * (s ^ 2 * t ^ 2) := by
    have hh := mul_le_mul_of_nonneg_right
      (herr.trans (mul_le_mul_of_nonneg_left hrst hε))
      (show 0 ≤ δ * s from mul_nonneg hδ hs.le)
    nlinarith only [hh]
  apply (mul_le_mul_iff_left₀ (show 0 < s ^ 2 * t ^ 2 by positivity)).mp
  calc
    ‖p - p'‖ ^ 2 / t ^ 2 * (s ^ 2 * t ^ 2) = s ^ 2 * ‖p - p'‖ ^ 2 := by
      field_simp [ht.ne'] <;> ring
    _ ≤ t ^ 2 * ‖X‖ ^ 2 + 46 * R * η * δ * s := hscaled
    _ ≤ t ^ 2 * ‖X‖ ^ 2 + ε * δ * (s ^ 2 * t ^ 2) := add_le_add le_rfl hlast
    _ = (‖q - q'‖ ^ 2 / s ^ 2 + ε * (t - s)) * (s ^ 2 * t ^ 2) := by
      dsimp only [X, δ]
      field_simp [hs.ne'] <;> ring

def Approximation (K : Set E) (ε s t : ℝ) : Prop :=
  ∃ f : ↥(frontier (family K t)) → ↥(frontier (family K s)),
    Function.Surjective f ∧
    (∀ x y, dist (f x) (f y) ≤ dist x y) ∧
    ∀ x y, dist x y ^ 2 / t ^ 2 ≤ dist (f x) (f y) ^ 2 / s ^ 2 + ε * (t - s)

lemma approximation_comp {K : Set E} {ε s u t : ℝ}
    (h₁ : Approximation K ε u t) (h₂ : Approximation K ε s u) :
    Approximation K ε s t := by
  obtain ⟨f, hf, hfs, hfl⟩ := h₁
  obtain ⟨g, hg, hgs, hgl⟩ := h₂
  refine ⟨g ∘ f, hg.comp hf, fun x y => (hgs _ _).trans (hfs _ _), ?_⟩
  intro x y
  have hx := hfl x y
  have hy := hgl (f x) (f y)
  change dist x y ^ 2 / t ^ 2 ≤ dist (g (f x)) (g (f y)) ^ 2 / s ^ 2 + ε * (t - s)
  linarith only [hx, hy, show ε * (t - s) = ε * (t - u) + ε * (u - s) by ring]

set_option maxHeartbeats 0 in
lemma approximations [ProperSpace E] [CompleteSpace E] {K : Set E}
    (hK : IsCompact K) (hc : Convex ℝ K) (hne : K.Nonempty)
    {r R ε : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hKR : K ⊆ Metric.closedBall 0 R) (hε : 0 < ε) : Approximation K ε r R := by
  have hR := hr.trans_le hrR
  let η := ε * r ^ 3 / (46 * R)
  have hη : 0 < η := by dsimp [η]; positivity
  have herr : 46 * R * η ≤ ε * r ^ 3 := by
    dsimp only [η]
    have he : 46 * R * (ε * r ^ 3 / (46 * R)) = ε * r ^ 3 := by
      field_simp [hR.ne'] <;> ring
    exact he.le
  let D := min η (η ^ 2 / (2 * R))
  have hD : 0 < D := lt_min hη (by positivity)
  have hbase {s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t) (htR : t ≤ R) (hd : t - s ≤ D) :
      Approximation K ε s t := by
    have hs := hr.trans_le hrs
    have ht := hs.trans_le hst
    have hAs := family_compact hK hc hne hs.le
    have hAt := family_compact hK hc hne ht.le
    have hcv : Convex ℝ (family K s) := convex_convexHull ℝ _
    have hi : (interior (family K s)).Nonempty :=
      ⟨0, interior_maximal (Subset.trans Metric.ball_subset_closedBall (family_right K s))
        Metric.isOpen_ball (Metric.mem_ball_self hs)⟩
    obtain ⟨P, hP⟩ := projection_exists hAs
      (⟨0, family_right K s (Metric.mem_closedBall_self hs.le)⟩) hcv
    let f : ↥(frontier (family K t)) → ↥(frontier (family K s)) :=
      fun x => ⟨P x, projection_boundary (family_mono K hst) hAs.isClosed x.property (hP x)⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · intro q
      obtain ⟨p, hp, he⟩ := projection_onto (family_mono K hst) hAt hAs.isClosed hcv hi hP q.property
      exact ⟨⟨p, hp⟩, Subtype.ext he⟩
    · intro x y
      change dist (P x) (P y) ≤ dist (x : E) (y : E)
      simpa only [dist_eq_norm] using projection_short (hP x) (hP y)
    · intro x y
      have hdη : t - s ≤ η := hd.trans (min_le_left _ _)
      have hdsmall : 2 * R * (t - s) ≤ η ^ 2 := by
        have hd' : t - s ≤ η ^ 2 / (2 * R) := hd.trans (min_le_right _ _)
        have hh := (le_div_iff₀ (show 0 < 2 * R by positivity)).mp hd'
        simpa only [mul_comm (2 * R)] using hh
      have hx := (frontier_mem_iff hAt.isClosed).mp x.property
      have hy := (frontier_mem_iff hAt.isClosed).mp y.property
      obtain ⟨dx⟩ := projection_data hc hne hs hst htR hη.le hdη hdsmall hx.1 (f x).property (hP x)
      obtain ⟨dy⟩ := projection_data hc hne hs hst htR hη.le hdη hdsmall hy.1 (f y).property (hP y)
      have hqx : P x ∈ family K s := (hP x).1
      have hqy : P y ∈ family K s := (hP y).1
      have hbound := family_bound hKR (hst.trans htR)
      have hxR : ‖P x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hbound hqx
      have hyR : ‖P y‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hbound hqy
      change dist (x : E) (y : E) ^ 2 / t ^ 2 ≤ dist (P x) (P y) ^ 2 / s ^ 2 + ε * (t - s)
      simpa only [dist_eq_norm] using
        projection_pair hr hrs hst htR hη.le hdη hε.le herr hqx hqy hKR hxR hyR dx dy
  have hiter : ∀ N : ℕ, ∀ {s t : ℝ}, r ≤ s → s ≤ t → t ≤ R →
      t - s ≤ (N : ℝ) * D → Approximation K ε s t := by
    intro N
    induction N with
    | zero =>
        intro s t hrs hst htR hh
        have hh' : t - s ≤ 0 := by simpa using hh
        exact hbase hrs hst htR (hh'.trans hD.le)
    | succ N ih =>
        intro s t hrs hst htR hh
        by_cases hd : t - s ≤ D
        · exact hbase hrs hst htR hd
        · let u := t - D
          have hsu : s ≤ u := by dsimp [u]; linarith
          have hut : u ≤ t := by dsimp [u]; linarith
          have hsmesh : u - s ≤ (N : ℝ) * D := by
            push_cast at hh
            dsimp [u]
            linarith only [hh]
          exact approximation_comp (hbase (hrs.trans hsu) hut htR (by dsimp [u]; linarith))
            (ih hrs hsu (hut.trans htR) hsmesh)
  obtain ⟨N, hN⟩ := exists_nat_gt ((R - r) / D)
  exact hiter N le_rfl hrR le_rfl ((div_lt_iff₀ hD).mp hN).le

end Geometry

section Limit

variable {U V : Type*} [MetricSpace U] [MetricSpace V] [CompactSpace U] [CompactSpace V]

set_option maxHeartbeats 0 in
lemma exact_bounds {r R : ℝ}
    (happrox : ∀ ε > 0, ∃ f : U → V, Function.Surjective f ∧
      (∀ x y, dist (f x) (f y) ≤ R * dist x y) ∧
      ∀ x y, dist x y ^ 2 ≤ dist (f x) (f y) ^ 2 / r ^ 2 + ε) :
    ∃ f : U → V, Function.Surjective f ∧
      (∀ x y, dist (f x) (f y) ≤ R * dist x y) ∧
      ∀ x y, dist x y ^ 2 ≤ dist (f x) (f y) ^ 2 / r ^ 2 := by
  classical
  let P := (U → V) × (V → U)
  have ev₁ (x : U) : Continuous (fun p : P => p.1 x) := (continuous_apply x).comp continuous_fst
  have ev₂ (y : V) : Continuous (fun p : P => p.2 y) := (continuous_apply y).comp continuous_snd
  let A : Set P := ⋂ (x : U) (y : U), {p | dist (p.1 x) (p.1 y) ≤ R * dist x y}
  let B : Set P := ⋂ (x : U) (y : V), {p | dist (p.1 x) y ≤ R * dist x (p.2 y)}
  let C (e : ℝ) : Set P :=
    ⋂ (x : U) (y : U), {p | dist x y ^ 2 ≤ dist (p.1 x) (p.1 y) ^ 2 / r ^ 2 + e}
  let T (e : Ioi (0 : ℝ)) : Set P := (A ∩ B) ∩ C e
  have hA : IsClosed A := by
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((ev₁ x).dist (ev₁ y)) continuous_const
  have hB : IsClosed B := by
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((ev₁ x).dist continuous_const)
        (continuous_const.mul (continuous_const.dist (ev₂ y)))
  have hC (e : ℝ) : IsClosed (C e) := by
    have hc (x y : U) :
        Continuous (fun p : P => dist (p.1 x) (p.1 y) ^ 2 / r ^ 2 + e) :=
      ((((ev₁ x).dist (ev₁ y)).pow 2).div_const (r ^ 2)).add continuous_const
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le continuous_const (hc x y)
  have hT (e : Ioi (0 : ℝ)) : IsClosed (T e) := (hA.inter hB).inter (hC e)
  have hTne (e : Ioi (0 : ℝ)) : (T e).Nonempty := by
    obtain ⟨f, hsurj, hup, hlo⟩ := happrox e (mem_Ioi.mp e.property)
    choose g hg using hsurj
    refine ⟨(f, g), ?_⟩
    simp only [T, A, B, C, mem_inter_iff, mem_iInter, mem_setOf_eq]
    refine ⟨⟨hup, fun x y => ?_⟩, hlo⟩
    simpa only [hg y] using hup x (g y)
  have hmono {e d : Ioi (0 : ℝ)} (h : (e : ℝ) ≤ d) : T e ⊆ T d := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    have hh := hp.2
    change p ∈ C e at hh
    change p ∈ C d
    simp only [C, mem_iInter, mem_setOf_eq] at hh ⊢
    exact fun x y => (hh x y).trans (add_le_add le_rfl h)
  let one : Ioi (0 : ℝ) := ⟨1, mem_Ioi.mpr (by norm_num)⟩
  letI : Nonempty (Ioi (0 : ℝ)) := ⟨one⟩
  have hd : Directed (fun X Y : Set P => X ⊇ Y) T := by
    intro e d
    let b : Ioi (0 : ℝ) :=
      ⟨min e.val d.val, mem_Ioi.mpr
        (lt_min (mem_Ioi.mp e.property) (mem_Ioi.mp d.property))⟩
    exact ⟨b, hmono (min_le_left _ _), hmono (min_le_right _ _)⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T hd hTne (fun e => (hT e).isCompact) hT
  have hh (e : Ioi (0 : ℝ)) := mem_iInter.mp hp e
  have hbase := (hh one).1
  have hup : p ∈ A := hbase.1
  have hpre : p ∈ B := hbase.2
  simp only [A, B, mem_iInter, mem_setOf_eq] at hup hpre
  refine ⟨p.1, ?_, hup, ?_⟩
  · intro y
    refine ⟨p.2 y, dist_le_zero.mp ?_⟩
    simpa only [dist_self, mul_zero] using hpre (p.2 y) y
  · intro x y
    by_contra! hn
    let e : Ioi (0 : ℝ) :=
      ⟨(dist x y ^ 2 - dist (p.1 x) (p.1 y) ^ 2 / r ^ 2) / 2, by
        apply mem_Ioi.mpr
        linarith only [hn]⟩
    have he : p ∈ C e := (hh e).2
    simp only [C, mem_iInter, mem_setOf_eq] at he
    have hf := he x y
    dsimp [e] at hf
    linarith only [hf, hn]

end Limit

end OMA.Mo134083Proof

open OMA.Mo134083Proof

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_134083.main := by
  classical
  intro K hK
  obtain ⟨hcompact, hconv, hzero, hneg, _⟩ := hK
  letI : InnerProductSpace ℝ ℂ := InnerProductSpace.complexToReal
  have hclosed := hcompact.isClosed
  have hzK : (0 : ℂ) ∈ K := interior_subset hzero
  obtain ⟨a, ha, hmax⟩ := hcompact.exists_isMaxOn ⟨0, hzK⟩
    (continuous_norm.continuousOn : ContinuousOn (fun z : ℂ => ‖z‖) K)
  let R : ℝ := ‖a‖
  have hmax' : ∀ z ∈ K, ‖z‖ ≤ R := hmax
  have hKR : K ⊆ Metric.closedBall 0 R := fun z hz => by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hmax' z hz
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzero)
  have hR : 0 < R := by
    have hn : ‖(d / 2) • (1 : ℂ)‖ = d / 2 := by
      rw [norm_smul_of_nonneg (by positivity), norm_one, mul_one]
    have hmem : (d / 2) • (1 : ℂ) ∈ K := hball (by
      rw [Metric.mem_ball, dist_zero_right, hn]
      linarith)
    have h := hmax' _ hmem
    rw [hn] at h
    linarith
  have hfront (x : ℂ) (hx : x ∈ K) (hn : ‖x‖ = R) : x ∈ frontier K := by
    refine (frontier_mem_iff hclosed).mpr ⟨hx, ?_⟩
    intro hi
    have hm := interior_mono hKR hi
    rw [interior_closedBall (0 : ℂ) hR.ne', Metric.mem_ball, dist_zero_right, hn] at hm
    exact (lt_irrefl R) hm
  have haf : a ∈ frontier K := hfront a ha rfl
  have hana : -a ∈ frontier K := hfront (-a) ((hneg a).mp ha) (norm_neg a)
  have hfc : IsCompact (frontier K) :=
    hcompact.of_isClosed_subset isClosed_frontier (fun _ h => ((frontier_mem_iff hclosed).mp h).1)
  have hdiam : Metric.diam (frontier K) / 2 = R := by
    have hlow := Metric.dist_le_diam_of_mem hfc.isBounded haf hana
    have hdia : dist a (-a) = 2 * R := by
      rw [dist_eq_norm, show a - -a = (2 : ℝ) • a by module,
        norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hdia] at hlow
    have hu := Metric.diam_le_of_subset_closedBall hR.le
      (show frontier K ⊆ Metric.closedBall (0 : ℂ) R from
        fun _ h => hKR ((frontier_mem_iff hclosed).mp h).1)
    linarith only [hlow, hu]
  let r := innerRadius K
  have hrle (z : ℂ) (hz : z ∈ frontier K) : r ≤ ‖z‖ := by
    have hz' : ‖z‖ ∈ (fun w : ℂ => ‖w‖) '' frontier K := ⟨z, hz, rfl⟩
    have hb : BddBelow ((fun w : ℂ => ‖w‖) '' frontier K) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨w, _, rfl⟩
      exact norm_nonneg w
    exact csInf_le hb hz'
  have hr : 0 < r := by
    have hm := (hfc.image (continuous_norm : Continuous (fun z : ℂ => ‖z‖))).sInf_mem
      (show ((fun z : ℂ => ‖z‖) '' frontier K).Nonempty from ⟨‖a‖, a, haf, rfl⟩)
    obtain ⟨z, hz, hze⟩ := hm
    have hz0 : z ≠ 0 := by
      intro he
      exact ((frontier_mem_iff hclosed).mp hz).2 (he.symm ▸ hzero)
    change ‖z‖ = r at hze
    rw [← hze]
    exact norm_pos_iff.mpr hz0
  have hrR : r ≤ R := hrle a haf
  have hrK : Metric.closedBall (0 : ℂ) r ⊆ K := by
    obtain ⟨P, hP⟩ := projection_exists hcompact ⟨0, hzK⟩ hconv
    intro p hp
    by_contra hnot
    let q := P p
    have hq : IsProjection K p q := hP p
    have hpq : p ≠ q := fun he => hnot (he.symm ▸ hq.1)
    obtain ⟨n, hn, _, hsup⟩ := projection_normal hq hpq
    have hqf : q ∈ frontier K :=
      (frontier_mem_iff hclosed).mpr ⟨hq.1, support_not_interior hn hsup⟩
    have hpR : ‖p‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hp
    have hpQ : ‖p‖ ≤ ‖q‖ := hpR.trans (hrle q hqf)
    have hnvar := hq.2 0 hzK
    simp only [zero_sub, inner_neg_right] at hnvar
    have hsquare := norm_add_sq_real (p - q) q
    rw [sub_add_cancel] at hsquare
    have hdpos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
    nlinarith only [hsquare, hnvar, sq_pos_of_pos hdpos,
      pow_le_pow_left₀ (norm_nonneg p) hpQ 2]
  have hfR : family K R = Metric.closedBall 0 R :=
    le_antisymm (family_bound hKR le_rfl) (family_right K R)
  have hfr : family K r = K :=
    le_antisymm (convexHull_min (union_subset Subset.rfl hrK) hconv) (family_left K r)
  have hRmem (z : ℂ) : z ∈ frontier (Metric.closedBall (0 : ℂ) R) ↔ ‖z‖ = R := by
    rw [frontier_closedBall (0 : ℂ) hR.ne', Metric.mem_sphere, dist_zero_right]
  let X := ↥(frontier (Metric.closedBall (0 : ℂ) R))
  let scale : UnitCircle → X := fun x => ⟨R • (x : ℂ), (hRmem _).mpr (by
    have hx : ‖(x : ℂ)‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using x.property
    rw [norm_smul_of_nonneg hR.le, hx, mul_one])⟩
  have hscale : Function.Surjective scale := by
    intro x
    have hxR : ‖(x : ℂ)‖ = R := (hRmem _).mp x.property
    have hx : R⁻¹ • (x : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul_of_nonneg (inv_nonneg.mpr hR.le),
        hxR, inv_mul_cancel₀ hR.ne']
    refine ⟨⟨_, hx⟩, Subtype.ext ?_⟩
    change R • (R⁻¹ • (x : ℂ)) = (x : ℂ)
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hscaled (x y : UnitCircle) : dist (scale x) (scale y) = R * dist x y := by
    change dist (R • (x : ℂ)) (R • (y : ℂ)) = R * dist (x : ℂ) (y : ℂ)
    simp only [dist_eq_norm]
    rw [← smul_sub, norm_smul_of_nonneg hR.le]
  letI : CompactSpace UnitCircle := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI : CompactSpace ↥(frontier K) := isCompact_iff_compactSpace.mp hfc
  have happ (ε : ℝ) (hε : 0 < ε) :
      ∃ f : UnitCircle → ↥(frontier K), Function.Surjective f ∧
        (∀ x y, dist (f x) (f y) ≤ R * dist x y) ∧
        ∀ x y, dist x y ^ 2 ≤ dist (f x) (f y) ^ 2 / r ^ 2 + ε := by
    let η := ε / (R + 1)
    have hη : 0 < η := by dsimp [η]; positivity
    have hmap := approximations hcompact hconv ⟨0, hzK⟩ hr hrR hKR hη
    unfold Approximation at hmap
    rw [hfr, hfR] at hmap
    obtain ⟨g, hgs, hgu, hgl⟩ := hmap
    refine ⟨g ∘ scale, hgs.comp hscale, fun x y => (hgu _ _).trans_eq (hscaled x y), ?_⟩
    intro x y
    have h := hgl (scale x) (scale y)
    rw [hscaled] at h
    have hcancel : (R * dist x y) ^ 2 / R ^ 2 = dist x y ^ 2 := by
      field_simp [hR.ne'] <;> ring
    rw [hcancel] at h
    have hE : η * (R - r) ≤ ε := by
      calc
        _ ≤ η * (R + 1) := mul_le_mul_of_nonneg_left (by linarith only [hr]) hη.le
        _ = ε := by dsimp [η]; field_simp [show R + 1 ≠ 0 by positivity]
    change dist x y ^ 2 ≤ dist (g (scale x)) (g (scale y)) ^ 2 / r ^ 2 + ε
    exact h.trans (add_le_add le_rfl hE)
  obtain ⟨f, hf, hup, hlo⟩ := exact_bounds happ
  have hl (x y : UnitCircle) : r * dist x y ≤ dist (f x) (f y) := by
    apply le_of_sq_le (dist_nonneg : 0 ≤ dist (f x) (f y))
    have hh := (le_div_iff₀ (show 0 < r ^ 2 by positivity)).mp (hlo x y)
    simpa only [mul_pow, mul_comm (r ^ 2)] using hh
  have hinj : Function.Injective f := by
    intro x y he
    have h := hl x y
    rw [he, dist_self] at h
    apply dist_le_zero.mp
    by_contra! hpos
    exact (not_lt_of_ge h) (mul_pos hr hpos)
  let e : UnitCircle ≃ ↥(frontier K) := Equiv.ofBijective f ⟨hinj, hf⟩
  have hec : Continuous e := by
    change Continuous f
    exact ((LipschitzWith.of_dist_le_mul hup : LipschitzWith ⟨R, hR.le⟩ f)).continuous
  let g := hec.homeoOfEquivCompactToT2
  have hgu : upper g := by
    intro x y
    rw [hdiam]
    exact hup x y
  exact ⟨⟨g, hgu, hl⟩, ⟨g, hgu⟩⟩
