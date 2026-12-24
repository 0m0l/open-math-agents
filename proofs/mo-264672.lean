import OMAStatements.S_mo_264672
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_264672.main := by
  intro R S _ _ q a b hq hk ha hb
  dsimp only
  have inj : Function.Injective (fun t : R => ((-b*t, a*t) : R × R)) := by
    intro s t h
    have h2 : a*s = a*t := congrArg Prod.snd h
    have := ha (s - t) (by rw [mul_sub, h2, sub_self])
    exact sub_eq_zero.mp this
  refine ⟨inj, ?_, ?_, hq⟩
  · rintro ⟨x, y⟩
    constructor
    · intro h
      simp only at h
      have h1 : b*y = a*(-x) := by linear_combination h
      obtain ⟨t, ht⟩ := hb y (-x) h1
      have hx : -b*t = x := by
        have : a*(-b*t - x) = 0 := by
          rw [ht] at h
          linear_combination -h
        exact sub_eq_zero.mp (ha _ this)
      have e : ((-b*t, a*t) : R × R) = (x, y) := by rw [hx, ← ht]
      exact ⟨t, e, fun s hs => inj (hs.trans e.symm)⟩
    · rintro ⟨t, ht, -⟩
      simp only [Prod.mk.injEq] at ht
      obtain ⟨h1, h2⟩ := ht
      subst h1 h2
      simp only
      ring
  · intro x
    rw [hk]
    constructor
    · rintro ⟨u, v, h⟩
      exact ⟨(u, v), h.symm⟩
    · rintro ⟨⟨u, v⟩, h⟩
      exact ⟨u, v, h.symm⟩
