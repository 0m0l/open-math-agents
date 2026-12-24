import OMAStatements.S_mo_237758

/-!
Source: https://mathoverflow.net/questions/237758
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: algebraic torsion structure only. For an Enriques surface over a finite
field of odd characteristic the standard computation gives second 2-adic etale
cohomology isomorphic to Z_2^10 + Z/2 (rank 10, torsion from the 2-torsion
canonical class). We take that group as the model and prove: every torsion
element is killed by 2, so there is no element of order 4 or more, and the
torsion subgroup has exactly one nonzero element. The identification of etale
cohomology with this model is not formalized.
-/

open OMA.S_mo_237758


theorem OMA.solution : type_of% @OMA.S_mo_237758.main := by
  have key : ∀ (a : Fin 10 → ℤ_[2]) (b : ZMod 2) (n : ℕ), n ≠ 0 →
      n • (a, b) = (0 : (Fin 10 → ℤ_[2]) × ZMod 2) → a = 0 := by
    intro a b n hn h
    funext i
    have h1 : n • a i = 0 := by
      have := congrArg (fun p : (Fin 10 → ℤ_[2]) × ZMod 2 => p.1 i) h
      simpa using this
    rcases smul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hn
    · simpa using h2
  have two : ∀ b : ZMod 2, 2 • b = 0 := by decide
  have zo : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨n, hn, h⟩
    have ha := key a b n hn h
    subst ha
    exact Prod.ext (by simp) (by simpa using two b)
  · refine ⟨(0, 1), ?_, ?_⟩
    · intro h
      have := congrArg Prod.snd h
      revert this
      decide
    · exact Prod.ext (by simp) (by simpa using two 1)
  · rintro ⟨a, b⟩ h
    have ha := key a b 2 (by norm_num) h
    subst ha
    rcases zo b with rfl | rfl
    · left; rfl
    · right; rfl
