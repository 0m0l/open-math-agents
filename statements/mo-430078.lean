import Mathlib

/-!
# Uniformity of splitting for n-REA degrees

Source: https://mathoverflow.net/questions/430078
Credit: @bufoproover

Sacks proved that if C is recursively enumerable, D is Turing reducible to C,
and neither C nor D is computable, then there are sets C₀ and C₁ whose join is
Turing equivalent to C and neither of which computes D. This result
relativizes. In the recursively enumerable case, indices for C₀ and C₁ can be
computed from a recursively enumerable index for C and an index for the
reduction of D to C. Shore and Slaman extend the splitting theorem to
n-REA degrees for finite n, but their proof is nonuniform. The question is
whether the analogous selection of n-REA indices fails to be uniform in
the unrelativized case. ([mathoverflow.net](https://mathoverflow.net/questions/430078/uniformity-of-splitting-for-n-rea-degrees))

All sets are subsets of the natural numbers, starting at zero. Oracle
answers are 1 for membership and 0 otherwise. Oracle program indices are
natural numbers decoded using Mathlib's partial recursive codes. The code
starts at state 2x on input x. A code output of 2y halts with value y;
an output of 2p + 1 decodes p as a pair (q, k), queries q, and resumes at
state 2 * Nat.pair k b + 1 with oracle answer b. The relative recursively
enumerable set W_e^A is the domain of program e with oracle A. A reduction
index must compute the total characteristic function of D with oracle C.

The join places the first set on the even numbers and the second on the odd
numbers. A level-zero index denotes the empty set, and a level-one index e
denotes W_e^∅. At level n + 1 for n ≥ 1, an index decodes as a pair (a, b),
denoting the join of the set A with level-n index a and W_b^A. No properness
condition is imposed on the n-REA sets.

The asserted failure is that at some finite level n there is no total
computable function taking the n-REA index of C and the reduction index to
two n-REA indices at that same level. The function may depend on n, and its
outputs are unrestricted on inputs that do not meet the hypotheses. On
admissible inputs the two output sets need only give the stated splitting
up to Turing equivalence, not a partition of C.
-/

namespace OMA.S_mo_430078

noncomputable def membershipBit (A : Set ℕ) : ℕ → ℕ :=
  Set.indicator A (fun _ => 1)

noncomputable def characteristic (A : Set ℕ) : PFun ℕ ℕ :=
  PFun.lift (membershipBit A)

noncomputable def oracleEval (e : ℕ) (A : Set ℕ) : PFun ℕ ℕ :=
  fun x =>
    PFun.fix
      (fun s : ℕ =>
        ((Nat.Partrec.Code.ofNatCode e).eval s).map fun z =>
          if z % 2 = 0 then Sum.inl (z / 2)
          else
            let p := Nat.unpair (z / 2)
            Sum.inr (2 * Nat.pair p.2 (membershipBit A p.1) + 1))
      (2 * x)

noncomputable def relativeCE (e : ℕ) (A : Set ℕ) : Set ℕ :=
  PFun.Dom (oracleEval e A)

def setJoin (A B : Set ℕ) : Set ℕ :=
  {x | if x % 2 = 0 then x / 2 ∈ A else x / 2 ∈ B}

noncomputable def reaSet : ℕ → ℕ → Set ℕ
  | 0, _ => ∅
  | n + 1, e =>
      if n = 0 then relativeCE e ∅
      else
        let p := Nat.unpair e
        let A := reaSet n p.1
        setJoin A (relativeCE p.2 A)

theorem main :
    ¬ (∀ n : ℕ, ∃ f : ℕ × ℕ → ℕ × ℕ,
      Computable f ∧
        ∀ (e j : ℕ) (D : Set ℕ),
          let C := reaSet n e
          oracleEval j C = characteristic D →
          ¬ TuringReducible (characteristic D) (characteristic ∅) →
          ¬ TuringReducible (characteristic C) (characteristic ∅) →
          let C₀ := reaSet n (f (e, j)).1
          let C₁ := reaSet n (f (e, j)).2
          TuringEquivalent (characteristic C) (characteristic (setJoin C₀ C₁)) ∧
            ¬ TuringReducible (characteristic D) (characteristic C₀) ∧
            ¬ TuringReducible (characteristic D) (characteristic C₁)) := by
  sorry

end OMA.S_mo_430078
