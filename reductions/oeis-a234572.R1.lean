import OMAStatements.S_oeis_a234572

/-!
# Index-Value Reduction for A234572 (via A234569 and Strict Monotonicity of p(n))

A234572 conjectures that there are infinitely many primes of the form `p(r - 1)` where `r` is prime
and `p(n) = Fintype.card (Nat.Partition n)` is the partition function (A000041).

This reduction separates the combinatorial monotonicity of `p(n)` from the arithmetic primality
conjecture for the prime indices (OEIS A234569):
* `H1`: The partition function `pt` is strictly increasing on `n >= 1`:
  `∀ n : ℕ, 1 ≤ n → pt n < pt (n + 1)`.
* `H2`: There are infinitely many primes `r` such that `pt (r - 1)` is prime (OEIS A234569):
  `Set.Infinite {r : ℕ | r.Prime ∧ (pt (r - 1)).Prime}`.

From `H1`, `pt` is strictly increasing on `{n | 1 ≤ n}`, hence `r ↦ pt (r - 1)` is injective on
primes `r` (since `r ≥ 2` implies `r - 1 ≥ 1`). Applying `Set.Infinite.image` to `H2` yields
`Set.Infinite {p : ℕ | T p}`.
-/

namespace OMA.R_oeis_a234572_R1

private lemma strict_mono_of_lt_succ {f : ℕ → ℕ}
    (hf : ∀ n : ℕ, 1 ≤ n → f n < f (n + 1)) :
    ∀ a b : ℕ, 1 ≤ a → a < b → f a < f b := by
  intro a b ha hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction k with
  | zero => exact hf a ha
  | succ k ih =>
    have h1 : f a < f (a + k + 1) := ih (by omega)
    have h2 : f (a + k + 1) < f (a + k + 1 + 1) := hf (a + k + 1) (by omega)
    exact lt_trans h1 h2

/-- The partition function `pt` is strictly increasing for all `n ≥ 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → OMA.S_oeis_a234572.pt n < OMA.S_oeis_a234572.pt (n + 1)

/-- OEIS A234569 is infinite: infinitely many primes `r` satisfy that `pt (r - 1)` is prime. -/
def H2 : Prop :=
  Set.Infinite {r : ℕ | r.Prime ∧ (OMA.S_oeis_a234572.pt (r - 1)).Prime}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234572.main := by
  intro h1 h2
  have hmono : ∀ a b : ℕ, 1 ≤ a → a < b →
      OMA.S_oeis_a234572.pt a < OMA.S_oeis_a234572.pt b :=
    strict_mono_of_lt_succ h1
  have hinj : Set.InjOn (fun r : ℕ => OMA.S_oeis_a234572.pt (r - 1))
      {r : ℕ | r.Prime ∧ (OMA.S_oeis_a234572.pt (r - 1)).Prime} := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hge1 : 2 ≤ r₁ := hr₁.1.two_le
    have hge2 : 2 ≤ r₂ := hr₂.1.two_le
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : OMA.S_oeis_a234572.pt (r₁ - 1) < OMA.S_oeis_a234572.pt (r₂ - 1) :=
        hmono (r₁ - 1) (r₂ - 1) (by omega) (by omega)
      exact ne_of_lt hlt' heq
    · have hlt' : OMA.S_oeis_a234572.pt (r₂ - 1) < OMA.S_oeis_a234572.pt (r₁ - 1) :=
        hmono (r₂ - 1) (r₁ - 1) (by omega) (by omega)
      exact ne_of_gt hlt' heq
  have hsub : (fun r : ℕ => OMA.S_oeis_a234572.pt (r - 1)) ''
      {r : ℕ | r.Prime ∧ (OMA.S_oeis_a234572.pt (r - 1)).Prime} ⊆
      {p : ℕ | OMA.S_oeis_a234572.T p} := by
    rintro p ⟨r, ⟨hrp, hptp⟩, rfl⟩
    exact ⟨hptp, r, hrp, rfl⟩
  exact (h2.image hinj).mono hsub

end OMA.R_oeis_a234572_R1
