import OMAStatements.S_mo_385734
import Mathlib

open OMA.S_mo_385734 in
theorem OMA.solution : type_of% @OMA.S_mo_385734.main := by
  intro Curve overQ genus maps leg isog weak compact X₁ h1 htr h3 h4 h5 h6
  have hv : valid ((3,1) : R) := by simp [valid]
  have hvb : valid (bar ((3,1) : R)) := by simp [valid, bar]
  obtain ⟨X, hX, hXm, hg⟩ := h1 (3,1) hv hvb ⟨some (3,1), by simp [branch, bar]⟩
    ⟨some (3,-1), by simp [branch, bar]⟩
    [none, some (0,0), some (1,0), some (3,1), some (3,-1)] (by decide)
    (by intro x; simp [branch, bar]; tauto)
  refine ⟨X, hX, by simp at hg; omega, ?_⟩
  intro G hG hw
  have hc := h3 G X hG (by simp at hg; omega) hw
  obtain ⟨n, hn, hP⟩ := hG
  have hm := h4 G n (n*n) ⟨n, hn, hP⟩ hn (by positivity) (by
    rintro A ⟨a, b, c, d, rfl⟩
    refine ⟨(1 + n*(n*a), n*b, n*c, 1 + n*(n*d)), hP _ ⟨n*a, b, c, n*d, rfl⟩, ?_⟩
    simp only [diagLeft, diagRight, Prod.mk.injEq]
    refine ⟨by ring, trivial, by ring, by ring⟩)
  have hi := h6 _ _ hv hvb (h5 (n*n) (3,1) (by positivity) hv (htr _ _ _ (htr _ _ _ hm hc) hXm))
  have hb : integralAt (bar ((3,1) : R)) := by
    refine ⟨num (bar (3,1)), den (bar (3,1)), ?_, ?_⟩
    · simp only [OMA.S_mo_385734.mul, num, den, OMA.S_mo_385734.sq, bar]; ext <;> ring
    · simp only [OMA.S_mo_385734.mul, num, den, OMA.S_mo_385734.sq, bar]; norm_num
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, he, hb7⟩ := hi.2 hb
  simp only [OMA.S_mo_385734.mul, num, den, OMA.S_mo_385734.sq, Prod.mk.injEq] at he
  norm_num at he hb7
  omega
