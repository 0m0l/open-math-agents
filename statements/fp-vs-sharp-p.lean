import Mathlib

/-!
# FP versus #P

Source: L. G. Valiant, The complexity of computing the permanent, Theoret. Comput. Sci. 8 (1979)
(the class #P); S. Toda, PP is as hard as the polynomial-time hierarchy, SIAM J. Comput. 20 (1991).
Problem: https://lefttosolve.com/cs/p/fp-vs-sharp-p
Credit: @nlhoahiep

Can every #P function (the number of accepting witnesses of a polynomial-time verifier) be
computed exactly by a deterministic polynomial-time algorithm, i.e. is `FP = #P`?

Conventions:
* Polynomial time is Mathlib's `Turing.TM2ComputableInPolyTime` on `List Bool`, with finite stack
  alphabets (one output bit for a verifier, a bit string for a function).
* A #P function is given by a polynomial-time verifier `V` and a polynomial `p`: it maps `x` to
  the number of witnesses `w ∈ {0,1}^{p(|x|)}` with `V (pair x w) = true`, where `pair x w` doubles
  every bit of `x` (`b ↦ [true, b]`), then writes `[false, false]`, then `w`.
* A natural number is output in binary as `Nat.bits` (least significant bit first).
* `main` states that every #P function is in FP. Its negation answers the question too.
-/

namespace OMA.S_fp_vs_sharp_p

/-- `f : List Bool → Bool` is computable in deterministic polynomial time by a finite-alphabet
TM2 machine. -/
def PolyTimeBool (f : List Bool → Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (fun b : Bool => [b]) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- `g : List Bool → List Bool` is computable in deterministic polynomial time by a
finite-alphabet TM2 machine. -/
def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ k, Finite (machine.tm.Γ k)

/-- An instance and a witness, as one bit string. -/
def pair (x w : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false, false] ++ w

/-- The #P function of the verifier `V` with witness length `p`: the number of accepted
witnesses of length `p (|x|)`. -/
def countWitnesses (V : List Bool → Bool) (p : Polynomial ℕ) (x : List Bool) : ℕ :=
  (Finset.univ.filter fun w : Fin (p.eval x.length) → Bool => V (pair x (List.ofFn w)) = true).card

/-- Every #P function is computable in deterministic polynomial time (`FP = #P`). (A proof of the
negation answers the question too.) -/
theorem main : ∀ (V : List Bool → Bool) (p : Polynomial ℕ), PolyTimeBool V →
    ∃ g : List Bool → List Bool, PolyTimeFun g ∧
      ∀ x, g x = Nat.bits (countWitnesses V p x) := by
  sorry

end OMA.S_fp_vs_sharp_p
