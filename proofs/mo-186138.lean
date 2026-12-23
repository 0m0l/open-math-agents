import OMAStatements.S_mo_186138
import Mathlib

-- Problem: mo-186138
-- Upstream: https://mathoverflow.net/questions/186138
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open LaurentPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_186138.main := by
  intro K _
  have key : ∀ a b : Polynomial K, OMA.S_mo_186138.DualPair a b → a = 0 ∧ b = 0 := by
    intro a b h
    have h2 : Polynomial.toLaurent (a * Polynomial.X) = invert (Polynomial.toLaurent b) := by
      rw [map_mul, Polynomial.toLaurent_X, h, mul_assoc, ← T_add]
      simp
    have cpos : ∀ (f : Polynomial K) (n : ℕ), (Polynomial.toLaurent f).coeff (n:ℤ) = f.coeff n := by
      intro f n
      rw [coeff_toLaurent]
      exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ n
    have cneg : ∀ (f : Polynomial K) (n : ℕ), (Polynomial.toLaurent f).coeff (-((n:ℤ)+1)) = 0 := by
      intro f n
      rw [coeff_toLaurent]
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨k, hk⟩
      have : (k:ℤ) = -((n:ℤ)+1) := hk
      omega
    constructor
    · ext n
      have := congrArg (fun f => f.coeff ((n+1:ℕ):ℤ)) h2
      simp only [invert_apply, cpos] at this
      rw [Polynomial.coeff_mul_X, show -(((n+1:ℕ)):ℤ) = -((n:ℤ)+1) by push_cast; rfl, cneg] at this
      simpa using this
    · ext m
      have := congrArg (fun f => f.coeff (-(m:ℤ))) h2
      simp only [invert_apply, neg_neg, cpos] at this
      rcases m with _ | m
      · have c0 := cpos b 0
        have c1 := cpos (a * Polynomial.X) 0
        simp only [Nat.cast_zero, neg_zero] at this c0 c1
        rw [c1] at this
        simpa using this.symm
      · rw [show -(((m+1:ℕ)):ℤ) = -((m:ℤ)+1) by push_cast; rfl, cneg] at this
        simpa using this.symm
  refine ⟨⟨Polynomial.X, 1, 1, Polynomial.X, ?_, ?_, ⟨0, 1, by simp⟩, ⟨1, 0, by simp⟩⟩, key, ?_⟩
  · unfold OMA.S_mo_186138.SectionPair
    rw [Polynomial.toLaurent_X, map_one, map_one, ← T_add]
    norm_num
  · unfold OMA.S_mo_186138.SectionPair
    simp
  · rintro ⟨a, b, c, d, h1, h2, ⟨x, y, hu⟩, -⟩
    obtain ⟨rfl, -⟩ := key a c h1
    obtain ⟨rfl, -⟩ := key b d h2
    simp at hu
