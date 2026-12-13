import OMAReductions.R_oeis_a181715_R1
import Mathlib

/-!
# The Sierpiński chain property from Dickson's conjecture

The step asks: for every length `L` there is a start `p` whose `x ↦ 2x - 1` orbit of length `L`
is made of primes, i.e. `2 ^ i * (p - 1) + 1` is prime for every `i < L`.

Writing `m = p - 1`, this says the single finite family of affine maps

    m ↦ 2 ^ i * m + 1     (i = 0, …, L - 1)

takes prime values at some argument. That family is *admissible*: no prime divides every value
(it is not a fixed prime divisor), because `m = 0` sends the whole family to `1`. Dickson's
conjecture (L. E. Dickson 1904, in the strong "infinitely many arguments" form, as in
Bateman--Horn) predicts prime values at *infinitely many* arguments of every admissible family;
`H1` is that conjecture. `H2` is its side condition for the concrete family above, and `main`
turns infinitude into existence and shifts the argument back by one.
-/

namespace OMA.R_oeis_a181715_R1_H1_R1

/-- Dickson's conjecture, strong form: every finite family of affine maps with values in the
positive integers that has no fixed prime divisor takes prime values infinitely often. -/
def H1 : Prop :=
  ∀ (s : ℕ) (a b : Fin s → ℕ), (∀ i : Fin s, 0 < a i) →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ, ∀ i : Fin s, ¬ q ∣ a i * n + b i) →
    Set.Infinite {n : ℕ | ∀ i : Fin s, Nat.Prime (a i * n + b i)}

/-- The family `m ↦ 2 ^ i * m + 1` is admissible: for every prime `q` some argument gives a
value that `q` does not divide. -/
def H2 : Prop :=
  ∀ (s : ℕ) (q : ℕ), q.Prime → ∃ n : ℕ, ∀ i : Fin s, ¬ q ∣ 2 ^ (↑i : ℕ) * n + 1

theorem main : H1 → H2 → OMA.R_oeis_a181715_R1.H1 := by
  intro hdick hadm L
  have key := hdick L (fun i : Fin L => 2 ^ (↑i : ℕ)) (fun _ => 1)
    (fun i => by positivity) (fun q hq => hadm L q hq)
  obtain ⟨m, hm⟩ := key.nonempty
  have hpr : ∀ i : Fin L, Nat.Prime (2 ^ (↑i : ℕ) * m + 1) := hm
  refine ⟨m + 1, fun i hi => ?_⟩
  have hpi := hpr ⟨i, hi⟩
  simpa using hpi

end OMA.R_oeis_a181715_R1_H1_R1