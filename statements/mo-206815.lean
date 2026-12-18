import Mathlib

/-!
Source: https://mathoverflow.net/questions/206815
Credit: @sturdy4days

The author asks whether one can decide the triple version in polynomial time
and specifies the binary lengths of the input prime list, the list of triples
of prime values, and the integer bound. Triples below are represented by their
positions in the prime list internally, but are encoded by their prime values.
The pair variant is a follow-up question about relative difficulty.
-/

namespace OMA.S_mo_206815

/-- An instance with an ordered list of distinct primes, a list representation
of a set of ordered triples, and a signed bound. -/
structure Input where
  n : ℕ
  primes : Fin n → ℕ
  prime : ∀ i, Nat.Prime (primes i)
  distinct : Function.Injective primes
  triples : List (Fin n × Fin n × Fin n)
  nodup : triples.Nodup
  bound : ℤ

/-- Accept if one permutation of the prime list makes the factored integer
strictly smaller than the input threshold. -/
def Accepts (s : Input) : Prop :=
  ∃ π : Equiv.Perm (Fin s.n),
    ((s.triples.map (fun (i,j,k) =>
      (s.primes (π i)) ^ (s.primes (π j) * s.primes (π k)))).prod : ℕ) < s.bound

/-- A binary natural number, followed by a separator. The digit order is
least-significant first. The empty binary magnitude denotes zero. -/
def number (n : ℕ) : List (Fin 5) :=
  (n.bits.map (fun b => if b then 1 else 0)) ++ [2]

/-- Encode the two sections with separator 3, and use a sign symbol followed
by a binary magnitude for the final integer. Each triple has three numbers. -/
def encode (s : Input) : List (Fin 5) :=
  (List.ofFn s.primes).flatMap number ++ [3] ++
    s.triples.flatMap (fun (i,j,k) =>
      number (s.primes i) ++ number (s.primes j) ++ number (s.primes k)) ++ [3] ++
    [if s.bound < 0 then 4 else 0] ++ number s.bound.natAbs

/-- Is there a deterministic Turing decision procedure running in time
polynomial in the length of this binary input? -/
theorem main : ∃ answer : Input → Bool,
    (∀ s, answer s = true ↔ Accepts s) ∧
    ∃ machine : Turing.TM2ComputableInPolyTime encode (fun b : Bool => [b]) answer,
      ∀ k, Finite (machine.tm.Γ k) := by
  sorry

end OMA.S_mo_206815
