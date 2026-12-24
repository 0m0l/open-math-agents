import OMAStatements.S_mo_265796

/-!
Source: https://mathoverflow.net/questions/265796
Credit: @Kay0k1

Conditional Honda-Tate count over F5. Given realization of each Hasse trace and the trace criterion for isogeny, construct a bijection from the class set to nine indices. Does not prove the classification or the trace formula.
-/

open OMA.S_mo_265796

theorem OMA.solution : type_of% @OMA.S_mo_265796.main := by
  intro C t hi hb hr
  have bound (c : C) : -4 ≤ t c ∧ t c ≤ 4 := by
    constructor <;> by_contra h <;> nlinarith [hb c]
  let f : C → Fin 9 := fun c => ⟨(t c + 4).toNat, by have := bound c; omega⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro a b h
    have e := congrArg Fin.val h
    simp only [f] at e
    have := bound a
    have := bound b
    apply hi
    omega
  · intro i
    have h : (i.val : ℤ) - 4 ≤ 4 := by omega
    obtain ⟨c,hc⟩ := hr (i.val - 4) (by nlinarith [Nat.cast_nonneg (α := ℤ) i.val])
    exact ⟨c, Fin.ext (by simp only [f]; omega)⟩
