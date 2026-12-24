import Mathlib

/-!
# Constant-factor approximation for telephone broadcasting

Source: M. Elkin and G. Kortsarz, Sublogarithmic approximation for telephone multicast,
J. Comput. System Sci. 72 (2006); TCS500 catalogue, https://vaclavrozhon.github.io/TCS500/
Problem: https://lefttosolve.com/p/e-telephone-broadcast-approx
Credit: @nlhoahiep

Question, as the source states it: "Given a graph G and a source s, the telephone broadcast time
b(G,s) is the minimum number of rounds to inform all vertices when each informed vertex may call
one neighbour per round. Is there a polynomial-time algorithm computing a schedule within a
constant factor of b(G,s) on every graph?"

Conventions:
* A graph on the vertices `0, …, n-1` is a symmetric irreflexive adjacency matrix
  `A : Fin n → Fin n → Bool`; the source is `s : Fin n`. Only connected graphs have a finite
  broadcast time; for the others the statement asks nothing.
* A schedule is a list of rounds, a round a list of calls `(u, v)`. Starting from the informed set
  `{s}`, a round is valid if every caller `u` is informed, every call is along an edge `u v`, and
  no vertex makes two calls in the round; after it the called vertices are informed too. The
  schedule broadcasts if all `n` vertices are informed at the end. (A vertex receiving two calls in
  one round gains nothing, so forbidding it as well would not change `b(G,s)`.)
* `b(G,s)` is never named: "within a constant factor `C` of `b(G,s)`" is stated as: the output
  schedule has at most `C * r` rounds for every `r` such that some schedule with `r` rounds
  broadcasts.
* Polynomial time: a deterministic polynomial-time finite-alphabet TM2 machine (Mathlib's
  `Turing.TM2ComputableInPolyTime`) with input and output alphabet `Bool`.
* Encoding: two-bit symbols `[true, d]` (digit `d`), `[false, true]` (end of a number) and
  `[false, false]` (end of a round). The input is `n` digits `1`, end; `s` digits `1`, end; the
  `n²` entries `A i j` (row by row) as digits. The output is the schedule: each call as the binary
  digits (`Nat.bits`) of `u`, end, those of `v`, end; each round followed by end of round.

`main` states the positive answer. Its negation answers the question too (that would follow, for
instance, from NP-hardness of a constant-factor approximation together with `P ≠ NP`).
-/

namespace OMA.S_e_telephone_broadcast_approx

/-- `g` is computable in deterministic polynomial time by a finite-alphabet TM2 machine. -/
def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ k, Finite (machine.tm.Γ k)

/-- `(u, v)` is an edge of `A` (both ends are vertices). -/
def IsEdge {n : ℕ} (A : Fin n → Fin n → Bool) (u v : ℕ) : Prop :=
  ∃ (hu : u < n) (hv : v < n), A ⟨u, hu⟩ ⟨v, hv⟩ = true

/-- Starting from the informed set `I`, the rounds `R` are valid and inform every vertex. -/
def Broadcasts {n : ℕ} (A : Fin n → Fin n → Bool) : Finset ℕ → List (List (ℕ × ℕ)) → Prop
  | I, [] => ∀ v < n, v ∈ I
  | I, R :: rs =>
      (∀ c ∈ R, c.1 ∈ I ∧ IsEdge A c.1 c.2) ∧ (R.map Prod.fst).Nodup ∧
        Broadcasts A (I ∪ (R.map Prod.snd).toFinset) rs

/-- Two-bit symbol for a digit. -/
def digit (d : Bool) : List Bool := [true, d]

/-- End of a number. -/
def endNum : List Bool := [false, true]

/-- End of a round. -/
def endRound : List Bool := [false, false]

/-- A natural number in binary, then end of a number. -/
def encodeNat (m : ℕ) : List Bool := (Nat.bits m).flatMap digit ++ endNum

/-- Unary encoding, then end of a number. -/
def unary (m : ℕ) : List Bool := (List.replicate m true).flatMap digit ++ endNum

/-- The input: `n`, `s`, then the adjacency matrix row by row. -/
def encodeInput {n : ℕ} (A : Fin n → Fin n → Bool) (s : Fin n) : List Bool :=
  unary n ++ unary s ++ (List.ofFn fun i => (List.ofFn (A i)).flatMap digit).flatten

/-- The output: the rounds, each a list of calls, each round followed by end of round. -/
def encodeSchedule (S : List (List (ℕ × ℕ))) : List Bool :=
  S.flatMap fun R => R.flatMap (fun c => encodeNat c.1 ++ encodeNat c.2) ++ endRound

/-- Telephone broadcasting has a polynomial-time constant-factor approximation. -/
theorem main :
    ∃ (C : ℕ) (g : List Bool → List Bool), PolyTimeFun g ∧
      ∀ (n : ℕ) (A : Fin n → Fin n → Bool) (s : Fin n),
        (∀ i j, A i j = A j i) → (∀ i, A i i = false) →
        ∀ S₀ : List (List (ℕ × ℕ)), Broadcasts A {(s : ℕ)} S₀ →
          ∃ S, g (encodeInput A s) = encodeSchedule S ∧ Broadcasts A {(s : ℕ)} S ∧
            S.length ≤ C * S₀.length := by
  sorry

end OMA.S_e_telephone_broadcast_approx
