import OMAStatements.S_mo_500121
import Mathlib

namespace Aux500121

open OMA.S_mo_500121

noncomputable def vec (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a, b, c]

@[simp] lemma vec_0 (a b c : ℝ) : vec a b c 0 = a := rfl
@[simp] lemma vec_1 (a b c : ℝ) : vec a b c 1 = b := rfl
@[simp] lemma vec_2 (a b c : ℝ) : vec a b c 2 = c := rfl

def KK (w1 w2 w3 : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ a1 a2 b2 b3 : ℝ, a1^2 + a2^2 ≤ 1 ∧ b2^2 + b3^2 ≤ 1 ∧
    x = vec (a1 + (a2+b2)*w1) ((a2+b2)*w2) (b3 + (a2+b2)*w3)}

lemma val_eq (u : EuclideanSpace ℝ (Fin 3)) (w1 w2 w3 a1 a2 b2 b3 : ℝ) :
    ∑ i, u i * (vec (a1 + (a2+b2)*w1) ((a2+b2)*w2) (b3 + (a2+b2)*w3)) i
      = (u 0 * a1 + (u 0 * w1 + u 1 * w2 + u 2 * w3) * a2)
        + ((u 0 * w1 + u 1 * w2 + u 2 * w3) * b2 + u 2 * b3) := by
  rw [Fin.sum_univ_three]
  simp only [vec_0, vec_1, vec_2]
  ring

lemma cs1 (e1 e2 a1 a2 : ℝ) (he : e1^2 + e2^2 = 1) (ha : a1^2 + a2^2 ≤ 1) :
    e1 * a1 + e2 * a2 ≤ 1 := by
  nlinarith [sq_nonneg (a1 - e1), sq_nonneg (a2 - e2)]

lemma cs2 (e1 e2 a1 a2 : ℝ) (he : e1^2 + e2^2 = 1) (ha : a1^2 + a2^2 ≤ 1)
    (h : 1 ≤ e1 * a1 + e2 * a2) : a1 = e1 ∧ a2 = e2 := by
  have h1 : (a1 - e1)^2 + (a2 - e2)^2 ≤ 0 := by nlinarith
  constructor <;> nlinarith [sq_nonneg (a1 - e1), sq_nonneg (a2 - e2)]

lemma faceL (u : EuclideanSpace ℝ (Fin 3)) (w1 w2 w3 r s e1 e2 f1 f2 : ℝ)
    (hr : 0 < r) (hs : 0 < s) (he : e1^2 + e2^2 = 1) (hf : f1^2 + f2^2 = 1)
    (h1 : u 0 = r * e1) (h2 : u 0 * w1 + u 1 * w2 + u 2 * w3 = r * e2)
    (h3 : u 0 * w1 + u 1 * w2 + u 2 * w3 = s * f1) (h4 : u 2 = s * f2) :
    directionalFace (KK w1 w2 w3) u =
      {vec (e1 + (e2+f1)*w1) ((e2+f1)*w2) (f2 + (e2+f1)*w3)} := by
  have hmem : vec (e1 + (e2+f1)*w1) ((e2+f1)*w2) (f2 + (e2+f1)*w3) ∈ KK w1 w2 w3 :=
    ⟨e1, e2, f1, f2, he.le, hf.le, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = u 0 * w1 + u 1 * w2 + u 2 * w3 := ⟨_, rfl⟩
  rw [← hc] at h2 h3
  have h6 : u 0 * e1 + c * e2 = r := by
    rw [h1, h2]; linear_combination r * he
  have h7 : c * f1 + u 2 * f2 = s := by
    rw [h3, h4]; linear_combination s * hf
  have h8 : ∀ a1 a2 : ℝ, u 0 * a1 + c * a2 = r * (e1 * a1 + e2 * a2) := by
    intro a1 a2; rw [h1, h2]; ring
  have h9 : ∀ b2 b3 : ℝ, c * b2 + u 2 * b3 = s * (f1 * b2 + f2 * b3) := by
    intro b2 b3; rw [h3, h4]; ring
  ext x
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨a1, a2, b2, b3, ha, hb, rfl⟩, hmax⟩
    have h5 := hmax _ hmem
    rw [val_eq, val_eq, ← hc] at h5
    have ca := cs1 e1 e2 a1 a2 he ha
    have cb := cs1 f1 f2 b2 b3 hf hb
    rw [h6, h7, h8, h9] at h5
    have ha1 : 1 ≤ e1 * a1 + e2 * a2 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hr (sub_pos.mpr hc), mul_nonneg hs.le (sub_nonneg.mpr cb)]
    have hb1 : 1 ≤ f1 * b2 + f2 * b3 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hs (sub_pos.mpr hc), mul_nonneg hr.le (sub_nonneg.mpr ca)]
    obtain ⟨q1, q2⟩ := cs2 e1 e2 a1 a2 he ha ha1
    obtain ⟨q3, q4⟩ := cs2 f1 f2 b2 b3 hf hb hb1
    rw [q1, q2, q3, q4]
  · rintro rfl
    refine ⟨hmem, ?_⟩
    rintro y ⟨a1, a2, b2, b3, ha, hb, rfl⟩
    rw [val_eq, val_eq, ← hc, h6, h7, h8, h9]
    have ca := cs1 e1 e2 a1 a2 he ha
    have cb := cs1 f1 f2 b2 b3 hf hb
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr ca), mul_nonneg hs.le (sub_nonneg.mpr cb)]

lemma par (p1 p2 e1 e2 : ℝ) (he : e1^2 + e2^2 = 1)
    (h : ∀ a1 a2 : ℝ, a1^2 + a2^2 ≤ 1 → p1 * a1 + p2 * a2 ≤ p1 * e1 + p2 * e2) :
    ∃ l : ℝ, 0 ≤ l ∧ p1 = l * e1 ∧ p2 = l * e2 := by
  by_cases h0 : p1^2 + p2^2 = 0
  · refine ⟨0, le_refl 0, ?_, ?_⟩ <;> nlinarith [sq_nonneg p1, sq_nonneg p2]
  · have hpos : 0 < p1^2 + p2^2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hr := Real.sqrt_pos.mpr hpos
    have hsq := Real.sq_sqrt hpos.le
    set r := Real.sqrt (p1^2 + p2^2) with hrdef
    have h1 := h (p1 / r) (p2 / r) (by
      rw [div_pow, div_pow, ← add_div, hsq, div_self hpos.ne'])
    have h2 : p1 * (p1 / r) + p2 * (p2 / r) = r := by
      field_simp
      nlinarith
    rw [h2] at h1
    have h3 : (p1 - r * e1)^2 + (p2 - r * e2)^2 ≤ 0 := by nlinarith
    refine ⟨r, hr.le, ?_, ?_⟩ <;> nlinarith [sq_nonneg (p1 - r * e1), sq_nonneg (p2 - r * e2)]

lemma memM (v : EuclideanSpace ℝ (Fin 3)) (w1 w2 w3 e1 e2 f1 f2 : ℝ)
    (he : e1^2 + e2^2 = 1) (hf : f1^2 + f2^2 = 1)
    (hmem : vec (e1 + (e2+f1)*w1) ((e2+f1)*w2) (f2 + (e2+f1)*w3) ∈
      directionalFace (KK w1 w2 w3) v) :
    ∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ v 0 = l * e1 ∧ v 0 * w1 + v 1 * w2 + v 2 * w3 = l * e2 ∧
      v 0 * w1 + v 1 * w2 + v 2 * w3 = m * f1 ∧ v 2 = m * f2 := by
  obtain ⟨_, hmax⟩ := hmem
  obtain ⟨l, hl, hl1, hl2⟩ := par (v 0) (v 0 * w1 + v 1 * w2 + v 2 * w3) e1 e2 he (by
    intro a1 a2 ha
    have := hmax _ ⟨a1, a2, f1, f2, ha, hf.le, rfl⟩
    rw [val_eq, val_eq] at this
    linarith)
  obtain ⟨m, hm, hm1, hm2⟩ := par (v 0 * w1 + v 1 * w2 + v 2 * w3) (v 2) f1 f2 hf (by
    intro b2 b3 hb
    have := hmax _ ⟨e1, e2, b2, b3, he.le, hb, rfl⟩
    rw [val_eq, val_eq] at this
    linarith)
  exact ⟨l, m, hl, hm, hl1, hl2, hm1, hm2⟩

lemma disc_conv (a b p1 p2 q1 q2 : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hp : p1^2 + p2^2 ≤ 1) (hq : q1^2 + q2^2 ≤ 1) :
    (a * p1 + b * q1)^2 + (a * p2 + b * q2)^2 ≤ 1 := by
  have h1 := mul_nonneg (mul_nonneg ha ha) (sub_nonneg.mpr hp)
  have h2 := mul_nonneg (mul_nonneg hb hb) (sub_nonneg.mpr hq)
  have h3 : 0 ≤ 2 - 2 * (p1 * q1 + p2 * q2) := by
    nlinarith [sq_nonneg (p1 - q1), sq_nonneg (p2 - q2)]
  have h4 := mul_nonneg (mul_nonneg ha hb) h3
  have h5 : (a + b)^2 = 1 := by rw [hab]; norm_num
  nlinarith

lemma KK_convex (w1 w2 w3 : ℝ) : Convex ℝ (KK w1 w2 w3) := by
  rintro x ⟨a1, a2, b2, b3, ha, hb, rfl⟩ y ⟨a1', a2', b2', b3', ha', hb', rfl⟩ a b h0a h0b hab
  refine ⟨a * a1 + b * a1', a * a2 + b * a2', a * b2 + b * b2', a * b3 + b * b3',
    disc_conv a b a1 a2 a1' a2' h0a h0b hab ha ha', disc_conv a b b2 b3 b2' b3' h0a h0b hab hb hb', ?_⟩
  ext i
  fin_cases i
  · show a * (a1 + (a2+b2)*w1) + b * (a1' + (a2'+b2')*w1) = _
    simp only [Fin.zero_eta, vec_0]
    ring
  · show a * ((a2+b2)*w2) + b * ((a2'+b2')*w2) = _
    simp only [Fin.mk_one, vec_1]
    ring
  · show a * (b3 + (a2+b2)*w3) + b * (b3' + (a2'+b2')*w3) = _
    show _ = vec _ _ _ 2
    simp only [vec_2]
    ring

lemma KK_compact (w1 w2 w3 : ℝ) : IsCompact (KK w1 w2 w3) := by
  have hS : IsCompact {p : ℝ × ℝ | p.1^2 + p.2^2 ≤ 1} := by
    apply IsCompact.of_isClosed_subset
      ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1:ℝ)) (b := 1)))
    · exact isClosed_le (by fun_prop) continuous_const
    · rintro ⟨p1, p2⟩ hp
      simp only [Set.mem_ofPred_eq] at hp
      exact ⟨abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg p2])),
        abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg p1]))⟩
  have hg : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      vec (q.1.1 + (q.1.2+q.2.1)*w1) ((q.1.2+q.2.1)*w2) (q.2.2 + (q.1.2+q.2.1)*w3)) := by
    unfold vec
    refine (ContinuousLinearEquiv.continuous _).comp (continuous_pi (fun i => ?_))
    fin_cases i <;> simp <;> fun_prop
  have hK : KK w1 w2 w3 = (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      vec (q.1.1 + (q.1.2+q.2.1)*w1) ((q.1.2+q.2.1)*w2) (q.2.2 + (q.1.2+q.2.1)*w3)) ''
      ({p : ℝ × ℝ | p.1^2 + p.2^2 ≤ 1} ×ˢ {p : ℝ × ℝ | p.1^2 + p.2^2 ≤ 1}) := by
    ext x
    constructor
    · rintro ⟨a1, a2, b2, b3, ha, hb, rfl⟩
      exact ⟨((a1, a2), (b2, b3)), ⟨ha, hb⟩, rfl⟩
    · rintro ⟨⟨⟨a1, a2⟩, ⟨b2, b3⟩⟩, ⟨ha, hb⟩, rfl⟩
      exact ⟨a1, a2, b2, b3, ha, hb, rfl⟩
  rw [hK]
  exact (hS.prod hS).image hg

open MeasureTheory in
lemma generic (D : Set (EuclideanSpace ℝ (Fin 3))) (hD : D.Countable)
    (hu : ∀ u ∈ D, ‖u‖ = 1) :
    ∃ w : EuclideanSpace ℝ (Fin 3), w 1 ≠ 0 ∧ ∀ u ∈ D, u 0 * w 0 + u 1 * w 1 + u 2 * w 2 ≠ 0 := by
  classical
  have hne : ∀ u ∈ insert (vec 0 1 0) D, u ≠ 0 := by
    intro u hu'
    rcases Set.mem_insert_iff.mp hu' with rfl | h
    · intro h0
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h0
      simp at this
    · intro h0
      have := hu u h
      rw [h0, norm_zero] at this
      exact zero_ne_one this
  have hnull : (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (⋃ u ∈ insert (vec 0 1 0) D, (((ℝ ∙ u)ᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))) = 0 := by
    rw [measure_biUnion_null_iff (hD.insert _)]
    intro u hu'
    apply Measure.addHaar_submodule
    intro htop
    have : u ∈ (ℝ ∙ u)ᗮ := by rw [htop]; trivial
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    exact hne u hu' (inner_self_eq_zero.mp this)
  have hex : ∃ w : EuclideanSpace ℝ (Fin 3), w ∉ ⋃ u ∈ insert (vec 0 1 0) D, (((ℝ ∙ u)ᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) := by
    by_contra h
    push Not at h
    rw [Set.eq_univ_of_forall h] at hnull
    exact (isOpen_univ.measure_pos volume Set.univ_nonempty).ne' hnull
  obtain ⟨w, hw⟩ := hex
  simp only [Set.mem_iUnion, not_exists] at hw
  have key : ∀ u ∈ insert (vec 0 1 0) D, u 0 * w 0 + u 1 * w 1 + u 2 * w 2 ≠ 0 := by
    intro u hu' h0
    apply hw u hu'
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    linarith
  refine ⟨w, ?_, fun u hu' => key u (Set.mem_insert_of_mem _ hu')⟩
  have := key (vec 0 1 0) (Set.mem_insert _ _)
  simpa using this

lemma nsq (v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ = 1) : (v 0)^2 + (v 1)^2 + (v 2)^2 = 1 := by
  have := EuclideanSpace.real_norm_sq_eq v
  rw [hv, Fin.sum_univ_three] at this
  linarith

lemma hyp (D : Set (EuclideanSpace ℝ (Fin 3))) (hDu : ∀ u ∈ D, ‖u‖ = 1)
    (w : EuclideanSpace ℝ (Fin 3)) (hw1 : w 1 ≠ 0)
    (hw : ∀ u ∈ D, u 0 * w 0 + u 1 * w 1 + u 2 * w 2 ≠ 0) :
    ∀ u ∈ D, ∃ x, directionalFace (KK (w 0) (w 1) (w 2)) u = {x} ∧
      uniqueSupportingPlane (KK (w 0) (w 1) (w 2)) x u := by
  intro u hu
  obtain ⟨c, hc⟩ : ∃ c, c = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ hw u hu
  have hcp : 0 < c^2 := by positivity
  have hrp : 0 < (u 0)^2 + c^2 := by nlinarith [sq_nonneg (u 0)]
  have hsp : 0 < c^2 + (u 2)^2 := by nlinarith [sq_nonneg (u 2)]
  obtain ⟨r, hrdef⟩ : ∃ r, r = Real.sqrt ((u 0)^2 + c^2) := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt (c^2 + (u 2)^2) := ⟨_, rfl⟩
  have hr : 0 < r := hrdef ▸ Real.sqrt_pos.mpr hrp
  have hs : 0 < s := hsdef ▸ Real.sqrt_pos.mpr hsp
  have hr2 : r^2 = (u 0)^2 + c^2 := hrdef ▸ Real.sq_sqrt hrp.le
  have hs2 : s^2 = c^2 + (u 2)^2 := hsdef ▸ Real.sq_sqrt hsp.le
  have he : (u 0 / r)^2 + (c / r)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hr2, div_self hrp.ne']
  have hf : (c / s)^2 + (u 2 / s)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hs2, div_self hsp.ne']
  refine ⟨_, faceL u (w 0) (w 1) (w 2) r s (u 0 / r) (c / r) (c / s) (u 2 / s) hr hs he hf
    (by field_simp) (by rw [← hc]; field_simp) (by rw [← hc]; field_simp) (by field_simp), ?_⟩
  intro v hv hmem
  obtain ⟨l, m, hl, hm, g1, g2, g3, g4⟩ := memM v (w 0) (w 1) (w 2) _ _ _ _ he hf hmem
  left
  obtain ⟨c', hc'⟩ : ∃ c', c' = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := ⟨_, rfl⟩
  rw [← hc'] at g2 g3
  have hlm : l / r = m / s := by
    have h1 : l * (c / r) = m * (c / s) := g2.symm.trans g3
    have h2 : c * (l / r) = c * (m / s) := by linear_combination h1
    exact mul_left_cancel₀ hc0 h2
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = l / r := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := hτ ▸ div_nonneg hl hr.le
  have e0 : v 0 = τ * u 0 := by rw [g1, hτ]; ring
  have e2 : v 2 = τ * u 2 := by rw [g4, hτ, hlm]; ring
  have ec : c' = τ * c := by rw [g2, hτ]; ring
  have e1 : v 1 = τ * u 1 := by
    have h3 : (v 1 - τ * u 1) * w 1 = 0 := by
      rw [hc', hc] at ec
      linear_combination ec - w 0 * e0 - w 2 * e2
    rcases mul_eq_zero.mp h3 with h | h
    · linarith
    · exact absurd h hw1
  have nv := nsq v hv
  have nu := nsq u (hDu u hu)
  have hτ1 : τ = 1 := by
    have h4 : τ^2 * ((u 0)^2 + (u 1)^2 + (u 2)^2) = 1 := by
      rw [e0, e1, e2] at nv
      linear_combination nv
    rw [nu, mul_one] at h4
    have h5 : (τ - 1) * (τ + 1) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp h5 with h | h
    · linarith
    · linarith
  ext i
  fin_cases i
  · simpa [hτ1] using e0
  · simpa [hτ1] using e1
  · simpa [hτ1] using e2

end Aux500121

open Aux500121 OMA.S_mo_500121 in
theorem OMA.solution : type_of% @OMA.S_mo_500121.main := by
  intro Hall
  obtain ⟨D, hDc, hDu, hD⟩ := Hall 3
  obtain ⟨w, hw1, hw⟩ := generic D hDc hDu
  have hK := hD _ (KK_compact (w 0) (w 1) (w 2)) (KK_convex (w 0) (w 1) (w 2)) (hyp D hDu w hw1 hw)
  have hr1 : vec 1 (-(w 0 + w 2) / w 1) 1 ≠ 0 := by
    intro h0
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h0
    simp at this
  have hr2 : vec 1 (-(w 0 + 2 * w 2) / w 1) 2 ≠ 0 := by
    intro h0
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h0
    simp at this
  have n1 := norm_pos_iff.mpr hr1
  have n2 := norm_pos_iff.mpr hr2
  obtain ⟨ρ1, hρ1⟩ : ∃ ρ, ρ = ‖vec 1 (-(w 0 + w 2) / w 1) 1‖⁻¹ := ⟨_, rfl⟩
  obtain ⟨ρ2, hρ2⟩ : ∃ ρ, ρ = ‖vec 1 (-(w 0 + 2 * w 2) / w 1) 2‖⁻¹ := ⟨_, rfl⟩
  have p1 : 0 < ρ1 := hρ1 ▸ inv_pos.mpr n1
  have p2 : 0 < ρ2 := hρ2 ▸ inv_pos.mpr n2
  have u1 : ‖ρ1 • vec 1 (-(w 0 + w 2) / w 1) 1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos p1, hρ1, inv_mul_cancel₀ n1.ne']
  have u2 : ‖ρ2 • vec 1 (-(w 0 + 2 * w 2) / w 1) 2‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos p2, hρ2, inv_mul_cancel₀ n2.ne']
  have f1 := faceL (ρ1 • vec 1 (-(w 0 + w 2) / w 1) 1) (w 0) (w 1) (w 2) ρ1 ρ1 1 0 0 1 p1 p1
    (by norm_num) (by norm_num) (by simp) (by simp; field_simp; ring) (by simp; field_simp; ring) (by simp)
  have f2 := faceL (ρ2 • vec 1 (-(w 0 + 2 * w 2) / w 1) 2) (w 0) (w 1) (w 2) ρ2 (2 * ρ2) 1 0 0 1 p2
    (by linarith) (by norm_num) (by norm_num) (by simp) (by simp; field_simp; ring)
    (by simp; field_simp; ring) (by simp; ring)
  have hu := hK _ u1 _ f1 _ u2 (by rw [f2]; exact Set.mem_singleton _)
  rcases hu with h | h
  · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
    simp at h0 h2
    linarith
  · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    simp at h0
    linarith
