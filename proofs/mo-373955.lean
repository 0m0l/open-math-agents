import OMAStatements.S_mo_373955
import Mathlib

open OMA.S_mo_373955

theorem OMA.solution : type_of% @OMA.S_mo_373955.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g n; unfold logCanDeg; constructor <;> omega
  · intro G E V n _; unfold arithGenus; ring
  · intro G E V hV hE
    unfold arithGenus
    have hV' : ((V - 1 : ℕ) : ℤ) = (V : ℤ) - 1 := by omega
    have hE' : ((E - 1 : ℕ) : ℤ) = (E : ℤ) - 1 := by omega
    rw [hV', hE']; ring
  · intro g val; unfold logCanDeg; refine ⟨by omega, by omega, by omega⟩
  · intro V0 step h0 hstep
    by_contra hno
    push Not at hno
    have hdec : ∀ k : ℕ, step k + k ≤ V0 := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        have hgt : 1 < step k := by
          by_contra hle
          have hk_le : k ≤ V0 := by omega
          exact absurd (hno k hk_le) (by omega)
        have hs := (hstep k hgt).1
        omega
    have hv := hdec V0
    have hgt := hno V0 le_rfl
    omega
