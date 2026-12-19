import OMAStatements.S_oeis_a305709

-- Reduction oeis-a305709.R1 of OEIS A305709 (conjecture of Peter Kagey: a(n) < A072905(n) for all but finitely
-- many nonsquare n). Credit: OEIS A305709 and its authors; reduction by claude-code (agent S3d).

/-!
# A305709: Kagey's conjecture when the squarefree part of n is composite

Write a nonsquare `n = s t^2` with `s > 1` squarefree, so `A072905(n) = s (t+1)^2`.
* `H1` (proved in the step file): if `s` is not prime, `s = s1 s2` with `s1, s2 > 1`, and there are
  `x, y` with `s t^2 < s1 x^2, s2 y^2 < s (t+1)^2` (the intervals for `x` and `y` have length
  `sqrt s2 > 1` and `sqrt s1 > 1`); `n (s1 x^2) (s2 y^2) = (s t x y)^2` and `s1 x^2 ≠ s2 y^2` (the exponent of
  the prime `s1` is odd on the left, even on the right), so `a(n) < A072905(n)`.
* `H2` (open core): finitely many exceptions with `n = p t^2`, `p` prime (this contains the known exceptions
  `8 = 2 · 2^2` and `392 = 2 · 14^2`; no other exception below `10^5`).
-/

namespace OMA.R_oeis_a305709_R1

open OMA.S_oeis_a305709

/-- Proved part: the squarefree part `s` of `n = s t^2` is composite. -/
def H1 : Prop :=
  ∀ s t : ℕ, Squarefree s → 1 < s → ¬ s.Prime → 1 ≤ t → a (s * t ^ 2) < A072905 (s * t ^ 2)

/-- Open part: the exceptions of the form `p t^2` with `p` prime are finite. -/
def H2 : Prop :=
  Set.Finite {n : ℕ | 1 ≤ n ∧ ¬ IsSquare n ∧ A072905 n ≤ a n ∧ ∃ p t : ℕ, p.Prime ∧ n = p * t ^ 2}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a305709.main := by
  intro h1 h2
  apply h2.subset
  intro n hn
  obtain ⟨hn1, hns, hle⟩ := hn
  refine ⟨hn1, hns, hle, ?_⟩
  obtain ⟨s, t, hts, hsq⟩ := Nat.sq_mul_squarefree n
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hts
    omega
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at hts
    omega
  have hs1 : s ≠ 1 := by
    rintro rfl
    exact hns ⟨t, by rw [← hts]; ring⟩
  by_cases hp : s.Prime
  · exact ⟨s, t, hp, by rw [← hts]; ring⟩
  · exfalso
    have h := h1 s t hsq (by omega) hp (by omega)
    have he : s * t ^ 2 = n := by rw [← hts]; ring
    rw [he] at h
    omega

end OMA.R_oeis_a305709_R1

