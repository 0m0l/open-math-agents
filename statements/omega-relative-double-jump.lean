import Mathlib

/-!
# Can a relativised Omega compute the double jump?

Source: https://arxiv.org/abs/2507.03972
Credit: @nlhoahiep

Question, as the problem states it: "For a set X let Omega^X be the probability that a fixed universal
prefix-free machine with oracle X halts on random bits. Is there an X such that Omega^X computes the
double jump of the empty set (the halting problem of machines that may ask the halting problem)?"

Conventions:
* Oracles are partial functions `ℕ →. ℕ`, and `TuringReducible` is Mathlib's Turing reducibility between them;
  a set `A ⊆ ℕ` is used as the oracle `chi A` (its characteristic function). `RecursiveIn {g} f`
  says `f` is computed with the oracle `g`.
* An `X`-machine is a partial map of bit strings, computed with the oracle `chi X`, whose domain is
  prefix-free (no program is a proper prefix of another). `halting f` is the measure of its halting
  set, `∑' p ∈ dom f, 2^{-|p|}` — the probability that it halts on random bits (by Kraft's
  inequality this is at most `1`).
* `U` is a universal prefix-free oracle machine when `U X` is an `X`-machine for every `X` and,
  for each `X`, it dominates every `X`-machine up to an additive constant on program lengths
  (`KM`). `Omega^X` is then `halting (U X)`. The problem fixes one such `U`; `main` is stated for
  every one of them.
* The double jump of the empty set: `jump0` is the halting set of the universal partial recursive
  function on `Nat.Partrec.Code` (the halting problem), and a `jump0`-universal machine is an
  enumeration `ev` of all partial functions computed with the oracle `chi jump0`, uniformly
  computed with that oracle; `jump2 ev = {e | (ev e e).Dom}` is then the halting problem of
  machines that may ask the halting problem. Any two such enumerations give Turing-equivalent sets,
  and `main` is stated for every one of them.
* "`Omega^X` computes a set `A`" is `TuringReducible (chi A) (chi (bits (Omega^X)))`, where `bits r` is the set of `n`
  with the `n`-th binary digit of `r` equal to `1`.

`main` states the positive answer. Its negation is the negative answer.
-/

namespace OMA.S_omega_relative_double_jump

open Classical in
/-- The characteristic function of a set, as an oracle. -/
noncomputable def chi (A : Set ℕ) : ℕ →. ℕ := fun n => Part.some (if n ∈ A then 1 else 0)

/-- `f` is a prefix-free machine with the oracle `chi X`. -/
def IsMachine (X : Set ℕ) (f : List Bool →. List Bool) : Prop :=
  RecursiveIn {chi X} f ∧ ∀ p q, p ≠ q → (f p).Dom → (f q).Dom → ¬ p <+: q

/-- `K_f(s)`: the length of a shortest `f`-program for `s`. -/
noncomputable def KM (f : List Bool →. List Bool) (s : List Bool) : ℕ :=
  sInf {l | ∃ p : List Bool, p.length = l ∧ s ∈ f p}

/-- `U` is a universal prefix-free oracle machine. -/
def IsUniversal (U : Set ℕ → List Bool →. List Bool) : Prop :=
  (∀ X, IsMachine X (U X)) ∧
    ∀ X g, IsMachine X g → ∃ c, ∀ s, KM (U X) s ≤ KM g s + c

open Classical in
/-- The probability that `f` halts on random bits. -/
noncomputable def halting (f : List Bool →. List Bool) : ℝ :=
  ∑' p : List Bool, if (f p).Dom then (2 : ℝ) ^ (-(p.length : ℤ)) else 0

/-- The set of positions of the binary digits of `r` that are `1`. -/
def bits (r : ℝ) : Set ℕ := {n | Odd ⌊r * 2 ^ n⌋}

/-- The halting problem: the halting set of the universal partial recursive function. -/
def jump0 : Set ℕ := {e | (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e) e).Dom}

/-- `ev` enumerates, uniformly in the oracle `chi jump0`, every partial function computed with that
oracle. -/
def IsJumpUniversal (ev : ℕ → ℕ →. ℕ) : Prop :=
  RecursiveIn {chi jump0} (fun x : ℕ × ℕ => ev x.1 x.2) ∧
    ∀ g : ℕ →. ℕ, RecursiveIn {chi jump0} g → ∃ e, ev e = g

/-- The double jump of the empty set, from such an enumeration. -/
def jump2 (ev : ℕ → ℕ →. ℕ) : Set ℕ := {e | (ev e e).Dom}

/-- Some oracle makes the relativised Omega compute the double jump of the empty set. -/
theorem main : ∀ U : Set ℕ → List Bool →. List Bool, IsUniversal U →
    ∀ ev : ℕ → ℕ →. ℕ, IsJumpUniversal ev →
      ∃ X : Set ℕ, TuringReducible (chi (jump2 ev)) (chi (bits (halting (U X)))) := by
  sorry

end OMA.S_omega_relative_double_jump
