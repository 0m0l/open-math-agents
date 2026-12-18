import OMAStatements.S_oeis_a070788

/-!
# Reduction R1 of A070788: the mod-9 invariant, and the same-class core

`T n = n + rev n`, and reversing the base-10 digits preserves the number modulo `9`, so
`rev n ≡ n (mod 9)` and `T n ≡ 2 n (mod 9)`. As `2` is invertible modulo `9`, the two predicates
`3 ∣ n` and `9 ∣ n` are invariant under `T`, hence under every iterate `T^[i]`. So two
trajectories that meet must agree on both predicates, and only terms in the same class can
collide.

* `H1` (the invariant, one step) is elementary but not free: it needs `rev n ≡ n (mod 9)` from
  `Nat.ofDigits`/`Nat.digits`.
* `H2` (the open core) is distinct listed terms in the same class never meeting. The split does
  not weaken the difficulty of that core; it only removes the pairs that the invariant kills.

-/

namespace OMA.R_oeis_a070788_R1

open OMA.S_oeis_a070788

/-- The mod-9 invariant of one Reverse and Add! step. -/
def H1 : Prop := ∀ n : ℕ, (3 ∣ T n ↔ 3 ∣ n) ∧ (9 ∣ T n ↔ 9 ∣ n)

/-- Distinct listed terms lying in the same class never meet. -/
def H2 : Prop := ∀ x ∈ terms, ∀ y ∈ terms, x ≠ y → (3 ∣ x ↔ 3 ∣ y) → (9 ∣ x ↔ 9 ∣ y) →
  ∀ i j : ℕ, T^[i] x ≠ T^[j] y

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a070788.main := by
  intro h1 h2
  have key : ∀ (k n : ℕ), (3 ∣ T^[k] n ↔ 3 ∣ n) ∧ (9 ∣ T^[k] n ↔ 9 ∣ n) := by
    intro k
    induction k with
    | zero => intro n; exact ⟨Iff.rfl, Iff.rfl⟩
    | succ k ih =>
      intro n
      rw [Function.iterate_succ_apply]
      exact ⟨((ih (T n)).1).trans (h1 n).1, ((ih (T n)).2).trans (h1 n).2⟩
  intro x hx y hy hxy i j hij
  refine h2 x hx y hy hxy ?_ ?_ i j hij
  · rw [← (key i x).1, hij, (key j y).1]
  · rw [← (key i x).2, hij, (key j y).2]

end OMA.R_oeis_a070788_R1
