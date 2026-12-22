import OMAStatements.S_oeis_a309791
import Mathlib

/-!
# oeis-a309791, reduction R1: the contracting maps are handled outright

Target `OMA.S_oeis_a309791.main`: every chain that uses only a fixed finite set `maps` of the
partial maps of A309791 must terminate.

A step of map `i` satisfies `(6y-2) * 3^((i+3)/2) = 2^((i+2)/2) * (24x-9)`. If the map contracts,
i.e. `4 * 2^((i+2)/2) ≤ 3^((i+3)/2)`, then `y < x` (`step_decrease` below), so a chain that uses
only contracting maps strictly decreases a positive integer and cannot be infinite. This is proved
outright here (`H1_holds`).

What remains open (`H2`) is the expanding case: at least one map of the finite set fails the
contraction inequality — exactly the indices `0, 2, 4` — where the step can increase the value and
the argument above says nothing. `main` is then the case split.
-/

namespace OMA.R_oeis_a309791_R1

open OMA.S_oeis_a309791

/-- The contracting case: every map of the finite set satisfies the contraction inequality. -/
def H1 : Prop :=
  ∀ maps : Finset ℕ, (∀ i ∈ maps, 4 * 2 ^ ((i + 2) / 2) ≤ 3 ^ ((i + 3) / 2)) →
    ¬ ∃ chain : ℕ → ℕ, ∀ k : ℕ, ∃ i ∈ maps, MapsTo i (chain k) (chain (k + 1))

/-- The open residual case: the finite set contains a map that does not contract. -/
def H2 : Prop :=
  ∀ maps : Finset ℕ, (∃ i ∈ maps, ¬ (4 * 2 ^ ((i + 2) / 2) ≤ 3 ^ ((i + 3) / 2))) →
    ¬ ∃ chain : ℕ → ℕ, ∀ k : ℕ, ∃ i ∈ maps, MapsTo i (chain k) (chain (k + 1))

/-- A step with `4 * 2^a ≤ 3^b` strictly decreases the value.
Credit: `proofs/oeis-a309791.lem3.lean` (lead sw-8bz.6.6), same argument. -/
theorem step_decrease (i x y : ℕ) (h : MapsTo i x y)
    (hc : 4 * 2 ^ ((i + 2) / 2) ≤ 3 ^ ((i + 3) / 2)) : y < x := by
  obtain ⟨hx, hy, heq⟩ := h
  by_contra hcon
  push_neg at hcon
  have hxy : 6 * x - 2 ≤ 6 * y - 2 := by omega
  have hA : 0 < 2 ^ ((i + 2) / 2) := pow_pos (by norm_num) _
  have h1 : (6 * x - 2) * 3 ^ ((i + 3) / 2) ≤ 2 ^ ((i + 2) / 2) * (24 * x - 9) := by
    rw [← heq]
    exact Nat.mul_le_mul_right _ hxy
  have h2 : (6 * x - 2) * (4 * 2 ^ ((i + 2) / 2)) ≤ (6 * x - 2) * 3 ^ ((i + 3) / 2) :=
    Nat.mul_le_mul_left _ hc
  have h3 : (6 * x - 2) * (4 * 2 ^ ((i + 2) / 2)) ≤ 2 ^ ((i + 2) / 2) * (24 * x - 9) :=
    le_trans h2 h1
  have h3' : 2 ^ ((i + 2) / 2) * (4 * (6 * x - 2)) ≤ 2 ^ ((i + 2) / 2) * (24 * x - 9) := by
    calc 2 ^ ((i + 2) / 2) * (4 * (6 * x - 2))
        = (6 * x - 2) * (4 * 2 ^ ((i + 2) / 2)) := by ring
      _ ≤ 2 ^ ((i + 2) / 2) * (24 * x - 9) := h3
  have h4 : 4 * (6 * x - 2) ≤ 24 * x - 9 := Nat.le_of_mul_le_mul_left h3' hA
  omega

/-- **H1 proved outright**: a finite set of contracting maps builds only finite chains. -/
theorem H1_holds : H1 := by
  intro maps hc
  rintro ⟨chain, hchain⟩
  have hdec : ∀ k : ℕ, chain (k + 1) < chain k := by
    intro k
    obtain ⟨i, hi, hm⟩ := hchain k
    exact step_decrease i (chain k) (chain (k + 1)) hm (hc i hi)
  have hk : ∀ k : ℕ, chain k + k ≤ chain 0 := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
        have h1 : chain (n + 1) + 1 ≤ chain n := hdec n
        omega
  have hcontra := hk (chain 0 + 1)
  omega

/-- The reduction: `main` follows from the open expanding case, because the contracting case is
proved above. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309791.main := by
  intro h1 h2 maps
  by_cases hall : ∀ i ∈ maps, 4 * 2 ^ ((i + 2) / 2) ≤ 3 ^ ((i + 3) / 2)
  · exact h1 maps hall
  · refine h2 maps ?_
    push_neg at hall
    obtain ⟨i, hi, hlt⟩ := hall
    exact ⟨i, hi, Nat.not_le.mpr hlt⟩

end OMA.R_oeis_a309791_R1
