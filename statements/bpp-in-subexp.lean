import Mathlib

/-!
# Is BPP in deterministic subexponential time unconditionally?

Source: S. Vadhan, Pseudorandomness, Foundations and Trends in TCS (2012), Open Problem on
unconditional derandomization; TCS500 catalogue (TCS-1005),
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupC/Machines.lean#L36
Problem: https://lefttosolve.com/cs/p/bpp-in-subexp
Credit: @nlhoahiep

Question, as the source states it: "Prove, with no unproven assumption, that every language in BPP
is decidable deterministically in time 2^{n^{ε}} for every ε>0."

Conventions:
* Languages are predicates `L : List Bool → Prop` on bit strings; `n` is the input length.
* Machines are Mathlib's bundled multi-stack Turing machines (`Turing.FinTM2`) on `List Bool`,
  with finite stack alphabets, and time is Mathlib's step count (`Turing.TM2ComputableInTime`,
  `Turing.TM2ComputableInPolyTime`). Every reasonable deterministic model simulates every other with
  polynomial slowdown, and a polynomial of `2 ^ (n ^ ε)` is at most `2 ^ (n ^ ε')` for any `ε' > ε`
  and large `n`, so the class `⋂_{ε > 0} DTIME(2 ^ (n ^ ε))` does not depend on the model.
* BPP: `L ∈ BPP` if there are a polynomial `p` and a deterministic polynomial-time verifier `V`
  such that for every input `x`, at least two thirds of the random strings `r ∈ {0,1}^{p(|x|)}` make
  `V` answer correctly: `V ⟨x, r⟩ = [true]` exactly when `L x`. The pair `⟨x, r⟩` is encoded
  unambiguously as `x` with every bit doubled (`b ↦ [true, b]`), then `[false, false]`, then `r`.
* Deterministic time `2 ^ (n ^ ε)`: some machine outputs `[f x]` on every input `x`, where
  `f x = true ↔ L x`, within `C * ⌈2 ^ (n ^ ε)⌉` steps on inputs of length `n`, for a constant `C`
  (big-O, as in TCS-1005). The exponent `ε` ranges over all positive reals.

`main` states the positive answer: every language in BPP is in `DTIME(2 ^ (n ^ ε))` for every
`ε > 0`. Its negation answers the question too.
-/

namespace OMA.S_bpp_in_subexp

/-- `g` is computable in deterministic polynomial time by a finite-alphabet TM2 machine. -/
def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ k, Finite (machine.tm.Γ k)

/-- Unambiguous encoding of the pair `⟨x, r⟩`. -/
def pairEnc (x r : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false, false] ++ r

/-- `L` is in BPP: a polynomial-time verifier `V` and a polynomial `p` such that, for every input
`x`, at least two thirds of the random strings of length `p(|x|)` make `V` answer correctly. -/
def BPP (L : List Bool → Prop) : Prop :=
  ∃ (p : Polynomial ℕ) (V : List Bool → List Bool), PolyTimeFun V ∧
    ∀ x : List Bool,
      2 * 2 ^ (p.eval x.length) ≤
        3 * Nat.card {r : Fin (p.eval x.length) → Bool //
          (V (pairEnc x (List.ofFn r)) = [true] ↔ L x)}

/-- `L` is decided by a deterministic finite-alphabet TM2 machine within `T n` steps on inputs of
length `n`: the machine outputs `[f x]` and `f x = true ↔ L x`. -/
def DecidableInTime (L : List Bool → Prop) (T : ℕ → ℕ) : Prop :=
  ∃ (f : List Bool → Bool) (machine : Turing.TM2ComputableInTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) (fun x => [f x])),
    (∀ k, Finite (machine.tm.Γ k)) ∧ (∀ x, f x = true ↔ L x) ∧ ∀ n, machine.time n ≤ T n

/-- Every language in BPP is decidable deterministically in time `O(2 ^ (n ^ ε))` for every
`ε > 0`. -/
theorem main :
    ∀ L : List Bool → Prop, BPP L → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℕ, DecidableInTime L (fun n => C * ⌈(2 : ℝ) ^ ((n : ℝ) ^ ε)⌉₊) := by
  sorry

end OMA.S_bpp_in_subexp
