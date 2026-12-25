import OMAStatements.S_mo_264672
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_264672.main := by
  intro R S _ _ q a b hq hker ha hb d₂ d₁
  have hinj : Function.Injective d₂ := by
    intro s t h
    have h2 : a * s = a * t := congrArg Prod.snd h
    exact sub_eq_zero.mp (ha (s - t) (by rw [mul_sub, h2, sub_self]))
  refine ⟨hinj, ?_, ?_, hq⟩
  · rintro ⟨x, y⟩
    constructor
    · intro h
      have h' : a * x + b * y = 0 := h
      obtain ⟨t, rfl⟩ := hb y (-x) (by linear_combination h')
      have hx : x + b * t = 0 := ha _ (by linear_combination h')
      have e : d₂ t = (x, a * t) :=
        Prod.ext (show -b * t = x by linear_combination -hx) rfl
      exact ⟨t, e, fun s hs => hinj (hs.trans e.symm)⟩
    · rintro ⟨t, h, -⟩
      rw [← h]
      show a * (-b * t) + b * (a * t) = 0
      ring
  · intro x
    rw [hker]
    constructor
    · rintro ⟨u, v, h⟩
      exact ⟨(u, v), h.symm⟩
    · rintro ⟨⟨u, v⟩, h⟩
      exact ⟨u, v, h.symm⟩
