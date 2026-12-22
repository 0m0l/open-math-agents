import OMAStatements.S_mo_377302
import Mathlib
-- Credit: @pankajarm

namespace OMA.X234W1.P377302
open OMA.S_mo_377302

theorem bij (u v w t : ℂ) (h : u + v + w + t = 0) : Function.Bijective (forget u v w t) := by
  constructor
  · rintro ⟨⟨x, p⟩, hp⟩ ⟨⟨y, q⟩, hq⟩ hxy
    simp only [forget] at hxy
    subst hxy
    obtain ⟨p1, p2, p3, p4⟩ := hp
    obtain ⟨q1, q2, q3, q4⟩ := hq
    have ha : p.a = q.a := by linear_combination q1 - p1
    have hc : p.c = q.c := by rw [p2, q2]
    have hb : p.b = q.b := by
      simp only [eval] at p3 q3
      linear_combination p3 - q3 - ha - hc
    have : p = q := by cases p; cases q; simp_all
    subst this; rfl
  · intro x
    refine ⟨⟨⟨x, ⟨-u, w * (1 - x.val) + u - v * x.val, v * x.val⟩⟩, ?_⟩, rfl⟩
    refine ⟨by ring, rfl, by simp only [eval]; ring, ?_⟩
    simp only [eval]
    have ht : t = -(u + v + w) := by linear_combination h
    rw [ht]; ring

end OMA.X234W1.P377302

open OMA.S_mo_377302 in
theorem OMA.solution : type_of% @OMA.S_mo_377302.main := by
  refine ⟨OMA.X234W1.P377302.bij, OMA.X234W1.P377302.bij _ _ _ _ (by norm_num),
    OMA.X234W1.P377302.bij _ _ _ _ (by norm_num), ?_⟩
  intro x
  obtain ⟨⟨⟨y, p⟩, hp⟩, hy⟩ := (OMA.X234W1.P377302.bij 3 (-1) (-1) (-1) (by norm_num)).2 x
  obtain ⟨⟨⟨z, q⟩, hq⟩, hz⟩ := (OMA.X234W1.P377302.bij 1 1 (-1) (-1) (by norm_num)).2 x
  simp only [forget] at hy hz
  subst hy; subst hz
  refine ⟨p, q, hp, hq, ?_⟩
  intro hpq
  have h1 := hp.1
  have h2 := hq.1
  rw [hpq] at h1
  have : (3 : ℂ) = 1 := by rw [← h1, ← h2]
  norm_num at this
