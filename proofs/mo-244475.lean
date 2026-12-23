import OMAStatements.S_mo_244475
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_244475.Apollonius

def T (p a : Disc) : Prop :=
  p.r ≠ a.r ∧ (p.x - a.x)^2 + (p.y - a.y)^2 = (p.r - a.r)^2

lemma touches_iff (p a : Disc) (hp : 0 < p.r) (ha : 0 < a.r) :
    touches p a ↔ ∃ i, T p (orient a i) := by
  have hS : 0 ≤ (p.x - a.x)^2 + (p.y - a.y)^2 := by positivity
  simp only [touches, Bool.exists_bool, T, orient]
  simp only [if_true, Bool.false_eq_true, if_false]
  constructor
  · rintro ⟨h0, h | h⟩
    · left
      refine ⟨by linarith, ?_⟩
      rw [← Real.sq_sqrt hS, h]; ring
    · right
      refine ⟨?_, ?_⟩
      · intro e
        rw [h, e] at h0
        simp at h0
      · rw [← Real.sq_sqrt hS, h, sq_abs]
  · rintro (⟨h0, h⟩ | ⟨h0, h⟩)
    · have e : p.r - -a.r = p.r + a.r := by ring
      rw [h, e, Real.sqrt_sq (by linarith)]
      exact ⟨by linarith, Or.inl rfl⟩
    · rw [h, Real.sqrt_sq_eq_abs]
      exact ⟨abs_pos.mpr (sub_ne_zero.mpr h0), Or.inr rfl⟩

lemma section_iff (l : Cut) (u v : ℝ) :
    sectionAt l u v ↔ valueAt l u v = 0 ∧ u^2 + v^2 = 1 := by
  simp only [sectionAt, valueAt]
  split_ifs with hn
  · have hx : l.x = 0 := by nlinarith [sq_nonneg l.x, sq_nonneg l.y]
    have hy : l.y = 0 := by nlinarith [sq_nonneg l.x, sq_nonneg l.y]
    simp [hx, hy]
  · constructor
    · rintro ⟨h0, w, hw, rfl, rfl⟩
      have hw2 : w^2 = l.x^2 + l.y^2 - l.z^2 := by
        rcases hw with rfl | rfl
        · exact Real.sq_sqrt h0
        · rw [neg_sq]; exact Real.sq_sqrt h0
      constructor
      · field_simp
        ring
      · field_simp
        linear_combination (l.x^2 + l.y^2) * hw2
    · rintro ⟨h1, h2⟩
      have hz : l.z = -(l.x*u + l.y*v) := by linarith
      have key : l.x^2 + l.y^2 - l.z^2 = (l.x*v - l.y*u)^2 := by
        rw [hz]; linear_combination (-(l.x^2 + l.y^2)) * h2
      refine ⟨by rw [key]; positivity, l.x*v - l.y*u, ?_, ?_, ?_⟩
      · rw [key, Real.sqrt_sq_eq_abs]
        rcases abs_choice (l.x*v - l.y*u) with h | h
        · left; exact h.symm
        · right; rw [h]; ring
      · rw [eq_div_iff hn, hz]; ring
      · rw [eq_div_iff hn, hz]; ring

lemma scales_iff (d k t : ℝ) (ht : t ≠ 0) : scales d k t ↔ t * d = k := by
  unfold scales
  split_ifs with h
  · subst h; simp [eq_comm]
  · rw [eq_div_iff h]

lemma construct_iff (a b c p : Disc) :
    construct a b c p ↔ T p a ∧ T p b ∧ T p c := by
  simp only [construct]
  constructor
  · rintro ⟨u, v, t, hd, h1, h2, ht, hb, hc, rfl⟩
    rw [scales_iff _ _ _ ht] at h1 h2
    have huv : u^2 + v^2 = 1 := by
      unfold directions at hd
      split_ifs at hd
      · exact ((section_iff _ _ _).1 hd.1).2
      · exact ((section_iff _ _ _).1 hd).2
    simp only [valueAt, polar, powerDiff] at h1 h2
    simp only [T, through]
    refine ⟨⟨by simpa using ht, ?_⟩, ⟨hb, ?_⟩, ⟨hc, ?_⟩⟩
    · linear_combination t^2 * huv
    · linear_combination t^2 * huv - h1
    · linear_combination t^2 * huv - h2
  · rintro ⟨⟨ha, ea⟩, ⟨hb, eb⟩, ⟨hc, ec⟩⟩
    have ht : p.r - a.r ≠ 0 := sub_ne_zero.mpr ha
    obtain ⟨t, htd⟩ : ∃ t, t = p.r - a.r := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, u = (p.x - a.x) / t := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = (p.y - a.y) / t := ⟨_, rfl⟩
    rw [← htd] at ht
    rw [eq_div_iff ht] at hu hv
    have px : p.x = a.x + t * u := by linarith
    have py : p.y = a.y + t * v := by linarith
    have pr : p.r = a.r + t := by linarith
    rw [px, py, pr] at ea eb ec
    have huv : u^2 + v^2 = 1 := by
      have : t^2 * (u^2 + v^2 - 1) = 0 := by linear_combination ea
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (pow_ne_zero 2 ht)
      · linarith
    have h1 : t * valueAt (polar a b) u v = powerDiff a b := by
      simp only [valueAt, polar, powerDiff]
      linear_combination t^2 * huv - eb
    have h2 : t * valueAt (polar a c) u v = powerDiff a c := by
      simp only [valueAt, polar, powerDiff]
      linear_combination t^2 * huv - ec
    refine ⟨u, v, t, ?_, (scales_iff _ _ _ ht).2 h1, (scales_iff _ _ _ ht).2 h2, ht,
      by rwa [← pr], by rwa [← pr], ?_⟩
    · unfold directions
      split_ifs with h
      · rw [h.1] at h1
        rw [h.2] at h2
        exact ⟨(section_iff _ _ _).2 ⟨(mul_eq_zero.1 h1).resolve_left ht, huv⟩,
          (section_iff _ _ _).2 ⟨(mul_eq_zero.1 h2).resolve_left ht, huv⟩⟩
      · refine (section_iff _ _ _).2 ⟨?_, huv⟩
        rw [← h1, ← h2]
        simp only [eliminate, valueAt]
        ring
    · cases p
      simp only [through, Disc.mk.injEq]
      exact ⟨px, py, pr⟩

lemma three (a b c : Disc) (ha : 0 < a.r) (hb : 0 < b.r) (hc : 0 < c.r) :
    {p : Disc | 0 < p.r ∧ touches p a ∧ touches p b ∧ touches p c} = answers a b c := by
  ext p
  simp only [answers, Set.mem_setOf_eq, construct_iff]
  refine and_congr_right fun hp => ?_
  rw [touches_iff p a hp ha, touches_iff p b hp hb, touches_iff p c hp hc]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩
    exact ⟨i, j, k, hi, hj, hk⟩
  · rintro ⟨i, j, k, hi, hj, hk⟩
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_244475.main := by
  refine ⟨fun a b ha hb => ?_, OMA_Helpers.three⟩
  rw [← OMA_Helpers.three a b b ha hb hb]
  simp only [and_self]
