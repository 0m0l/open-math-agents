import OMAStatements.S_mo_454095
import Mathlib

/-!
Source: https://mathoverflow.net/questions/454095
Credit: @Kay0k1

Linear function on the affine line at twist parameter one: d/dx + 1 is bijective on polynomials, hence both twisted cohomology groups vanish. No comparison theorem for varying parameter or singular fibers.
-/

theorem OMA.solution : type_of% @OMA.S_mo_454095.main := by
  let D := Polynomial.derivative (R := ℚ)
  have nil : ∀ p : Polynomial ℚ, ∃ n : ℕ, D^[n] p = 0 := by
    intro p
    exact ⟨p.natDegree+1, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _)⟩
  have aux : ∀ n : ℕ, ∀ p : Polynomial ℚ, D^[n] p = 0 →
      (D p + p = 0 → p = 0) ∧ ∃ q, D q + q = p := by
    intro n
    induction n with
    | zero =>
      intro p hp
      change p = 0 at hp
      subst p
      exact ⟨fun _ => rfl, 0, by simp⟩
    | succ n ih =>
      intro p hp
      rw [Function.iterate_succ_apply] at hp
      obtain ⟨hi,q,hq⟩ := ih (D p) hp
      constructor
      · intro h
        have z := hi (by simpa using congrArg D h)
        simpa [z] using h
      · refine ⟨p-q, ?_⟩
        rw [map_sub, ← hq]
        abel
  constructor
  · intro p q h
    obtain ⟨n,hn⟩ := nil (p-q)
    apply sub_eq_zero.mp
    apply (aux n _ hn).1
    change D p + p = D q + q at h
    rw [map_sub]
    linear_combination h
  · intro p
    obtain ⟨n,hn⟩ := nil p
    exact (aux n p hn).2
