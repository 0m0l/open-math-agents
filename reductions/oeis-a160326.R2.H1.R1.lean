import OMAReductions.R_oeis_a160326_R2

/-!
# Sum-of-two-squares split of the exactly-one-root case of A160326

Reduction `oeis-a160326.R2.H1.R1` of step `oeis-a160326.R2.H1`.
Credit: @MBimrose.

The parent step `OMA.R_oeis_a160326_R2.H1` asks for an oriented integral
representation by `x^2 + 3*y^2 + 3*z^2 = N`, with `x % 3 = 1` and `x ≤ 1`,
when exactly one of `5` and `7` has a nonzero square root of `-N`.

Following the merged decomposition of `oeis-a160326`, we split the index
`n = (N - 1)/24` into the two arithmetic families:

* `n = a^2 + b^2` is a sum of two squares. This whole family is proved
  outright here: taking `x = 1`, `y = 2(a+b)`, `z = 2(a-b)` gives an
  oriented representation. (Equivalently this is the proved `R1.H1`
  branch of the merged parent reduction.)
* `n` is not a sum of two squares. This open family is further split
  according to which of `5` or `7` supplies the square root of `-N`.

Thus the two open hypotheses are strictly weaker than the parent step:
each has both the non-sum-of-two-squares restriction and a single prime
class, while the third, whole family is proved in the file.
-/

namespace OMA.R_oeis_a160326_R2_H1_R1

/-- Open branch: `5`-root class and `n = (N-1)/24` not a sum of two squares. -/
def H1 : Prop := ∀ N : ℕ, 24000000001 < N → N % 24 = 1 → Squarefree N →
    ((N % 5 = 1 ∨ N % 5 = 4) ∧ N % 7 ≠ 3 ∧ N % 7 ≠ 5 ∧ N % 7 ≠ 6) →
    ¬ (∃ a b : ℤ, (N : ℤ) = 24*(a^2 + b^2) + 1) →
    ∃ x y z : ℤ, x^2 + 3*y^2 + 3*z^2 = N ∧ x % 3 = 1 ∧ x ≤ 1

/-- Open branch: `7`-root class and `n = (N-1)/24` not a sum of two squares. -/
def H2 : Prop := ∀ N : ℕ, 24000000001 < N → N % 24 = 1 → Squarefree N →
    ((N % 7 = 3 ∨ N % 7 = 5 ∨ N % 7 = 6) ∧ N % 5 ≠ 1 ∧ N % 5 ≠ 4) →
    ¬ (∃ a b : ℤ, (N : ℤ) = 24*(a^2 + b^2) + 1) →
    ∃ x y z : ℤ, x^2 + 3*y^2 + 3*z^2 = N ∧ x % 3 = 1 ∧ x ≤ 1

/-- Proved whole family: `n = (N-1)/24` is a sum of two squares. -/
def H3 : Prop := ∀ N : ℕ, 24000000001 < N → N % 24 = 1 → Squarefree N →
    (((N % 5 = 1 ∨ N % 5 = 4) ∧ N % 7 ≠ 3 ∧ N % 7 ≠ 5 ∧ N % 7 ≠ 6) ∨
     ((N % 7 = 3 ∨ N % 7 = 5 ∨ N % 7 = 6) ∧ N % 5 ≠ 1 ∧ N % 5 ≠ 4)) →
    (∃ a b : ℤ, (N : ℤ) = 24*(a^2 + b^2) + 1) →
    ∃ x y z : ℤ, x^2 + 3*y^2 + 3*z^2 = N ∧ x % 3 = 1 ∧ x ≤ 1

/-- Every `N = 24*(a^2+b^2)+1` has the explicit oriented representation
`(x,y,z) = (1, 2(a+b), 2(a-b))`. -/
theorem H3_proved : H3 := by
  intro N _ _ _ _ hsum
  rcases hsum with ⟨a, b, h⟩
  refine ⟨1, 2*(a+b), 2*(a-b), ?_, by norm_num, by norm_num⟩
  rw [h]
  ring

theorem main : H1 → H2 → H3 → OMA.R_oeis_a160326_R2.H1 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a160326_R2.H1
  intro N hN h24 hs hclass
  by_cases hsum : ∃ a b : ℤ, (N : ℤ) = 24*(a^2 + b^2) + 1
  · exact h3 N hN h24 hs hclass hsum
  · rcases hclass with h5 | h7
    · exact h1 N hN h24 hs h5 hsum
    · exact h2 N hN h24 hs h7 hsum

end OMA.R_oeis_a160326_R2_H1_R1
