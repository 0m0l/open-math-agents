import Mathlib

/-!
# MO 446791: Trapezoid-free subsets of the plane obtained by deleting lines

Source: https://mathoverflow.net/questions/446791
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Let `A, B, C ⊆ ℤ_n`. Suppose that for any `a' ∈ A, b' ∈ B, c' ∈ C`,
`|(A + b') ∩ (B + a') ∩ -C| ≤ 1`, `|(A + c') ∩ -B ∩ (C + a')| ≤ 1` and
`|-A ∩ (B + c') ∩ (C + b')| ≤ 1` (for fixed `a', b'` the system `a' + b + c = a + b' + c = 0`
has at most one solution, and symmetrically). Question 1: subject to these constraints, how many
solutions of `a + b + c = 0` with `a ∈ A, b ∈ B, c ∈ C` can there be? The answer is at least `n`
(`A = {0}`, `B = C = ℤ_n`) and at most `n^(3/2)`; the poster asks whether the much better upper
bound `O(n)`, or even `n`, holds, and checked by computer that `n` is best possible for `n ≤ 13`.
We state the `O(n)` bound.

Conventions:
* `ℤ_n` is `ZMod n` with `n ≥ 1`; `A, B, C` are finsets of `ZMod n`, and `X + t`, `-X` are images
  under `x ↦ x + t` and `x ↦ -x`.
* The number of solutions is the number of triples `(a, b, c) ∈ A × B × C` with
  `a + b + c = 0`.
* `O(n)` means: there is a constant `K` such that this number is at most `K n` for all `n ≥ 1` and
  all admissible `A, B, C`.
-/

namespace OMA.S_mo_446791

/-- The three constraints of the question. -/
def Admissible (n : ℕ) (A B C : Finset (ZMod n)) : Prop :=
  (∀ a' ∈ A, ∀ b' ∈ B,
      (A.image (· + b') ∩ B.image (· + a') ∩ C.image (fun c => -c)).card ≤ 1) ∧
  (∀ a' ∈ A, ∀ c' ∈ C,
      (A.image (· + c') ∩ B.image (fun b => -b) ∩ C.image (· + a')).card ≤ 1) ∧
  (∀ b' ∈ B, ∀ c' ∈ C,
      (A.image (fun a => -a) ∩ B.image (· + c') ∩ C.image (· + b')).card ≤ 1)

/-- The number of solutions of `a + b + c = 0` with `a ∈ A, b ∈ B, c ∈ C`. -/
def numSolutions (n : ℕ) (A B C : Finset (ZMod n)) : ℕ :=
  ((A ×ˢ B ×ˢ C).filter fun t => t.1 + t.2.1 + t.2.2 = 0).card

/-- Under the constraints, the number of solutions of `a + b + c = 0` is `O(n)`. -/
theorem main : ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ A B C : Finset (ZMod n),
    Admissible n A B C → (numSolutions n A B C : ℝ) ≤ K * n := by
  sorry

end OMA.S_mo_446791
