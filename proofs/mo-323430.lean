import OMAStatements.S_mo_323430
import Mathlib

/-!
A finitely generated monoid is a countable image of words. Diagonalization excludes a list of integer sequences.
-/

theorem OMA.solution : type_of% @OMA.S_mo_323430.main := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro h
  obtain ⟨α, _, φ, hφ⟩ := Monoid.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    (inferInstance : Monoid.FG (Multiplicative (ℕ → ℤ)))
  have : Countable (ℕ → ℤ) := hφ.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → ℤ)
  obtain ⟨n, hn⟩ := hf (fun i => f i i + 1)
  have e : f n n = f n n + 1 := congrFun hn n
  omega
