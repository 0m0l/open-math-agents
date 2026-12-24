import OMAStatements.S_oeis_a227627
import Mathlib

/-!
# A227627 via divisors supported on new primes

Call a divisor of F(5k) new if it is coprime to every earlier positive-index
Fibonacci number. This condition excludes even a single old prime factor.
H1 characterizes exactly when these divisors are the full divisor set of
F(5k)/(5 F(k)). H2 asks for infinitely many such indices with just one
nonunit new divisor. This counts prime powers with their multiplicities
in the sense that a square and its prime root are different divisors.

Source: https://oeis.org/A227627. The index restriction for prime
quotients was proved by @Chihiro-g in A227627 desk note #141367.
-/

namespace OMA.R_oeis_a227627_R1
open Nat

/-- Exact characterization of the indices with purely new quotient. -/
def H1 : Prop := ∀ k : ℕ, 1 < k →
  ((k.Prime ∨ ∃ a : ℕ, k = 5^a) ↔
    ∀ d : ℕ, d ∣ fib (5*k) / (5*fib k) ↔
      d ∣ fib (5*k) ∧ ∀ i : ℕ, 0 < i → i < 5*k → d.Coprime (fib i))

/-- Infinitely often the new part has only one nonunit divisor. -/
def H2 : Prop := {k : ℕ | 1 < k ∧ (k.Prime ∨ ∃ a : ℕ, k = 5^a) ∧
  ∃! d : ℕ, 1 < d ∧ d ∣ fib (5*k) ∧ ∀ i : ℕ, 0 < i → i < 5*k → d.Coprime (fib i)}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227627.main := by
  intro classify many
  apply Set.Infinite.mono _ many
  rintro k ⟨hk,idx,d,hd,uniq⟩
  let q := fib (5*k) / (5*fib k)
  have law := (classify k hk).mp idx
  have hdq : d ∣ q := (law d).mpr hd.2
  have hp : 0 < q := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hdiv : q ∣ fib (5*k) := ((law q).mp dvd_rfl).1
    rw [hz, zero_dvd_iff] at hdiv
    exact (fib_pos.mpr (by omega : 0 < 5*k)).ne' hdiv
  have hq : 1 < q := hd.1.trans_le (Nat.le_of_dvd hp hdq)
  have eq : q = d := uniq q ⟨hq,(law q).mp dvd_rfl⟩
  refine ⟨by omega, Nat.prime_def_lt'.mpr ⟨hq, ?_⟩⟩
  intro m hm hlt hdiv
  have := uniq m ⟨hm,(law m).mp hdiv⟩
  exact hlt.ne (this.trans eq.symm)

end OMA.R_oeis_a227627_R1
