import Mathlib

/-!
# Improving the approximation ratio for deterministic matroid blocking
Credit: @brownjasonlee

Source: O. Papadigenopoulos and C. Caramanis, NeurIPS 2021, Theorem 4.2,
Remark 4.3 and the question on pp. 9–10.
https://proceedings.neurips.cc/paper_files/paper/2021/file/c44bebb973e14fe539676e0e9155b121-Paper.pdf
Statement with the precise horizon, error term and input convention:
https://lefttosolve.com/p/matroid-blocking-approximation-ratio

A single finite-control machine uses four binary stacks. At each step it sees
their tops, the answer to one independence query on the mask in stack 1,
and a fresh fair bit. It can emit the queried set as the next round.
The horizon is never an input. Worst-case time includes the construction of the query
on the stack, one bit at a time. Reading a length-n mask and printing it
can also be charged O(n) per step without changing polynomiality. Stack
machines and multitape machines simulate one another with polynomial
overhead. Two work stacks already simulate a Turing tape.

At each horizon the expectation uses exactly the prefix of the random
tape needed for the stated time bound. Quantifying over every feasible
benchmark includes the optimum, which is attained since the horizon and
ground set are finite.
-/

namespace OMA.S_matroid_blocking_approximation_ratio

open scoped Classical

variable {n : ℕ}

structure Instance (n : ℕ) where
  M : Matroid (Fin n)
  ground : M.E = Set.univ
  w : Fin n → ℚ
  hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1
  d : Fin n → ℕ
  hd : ∀ i, 0 < d i

/-- A self-delimiting binary integer. Each bit is preceded by true,
and false alone terminates the string. Digits are least significant first. -/
def code (k : ℕ) : List Bool :=
  (Nat.digits 2 k).flatMap (fun b => [true, decide (b = 1)]) ++ [false]

/-- Only n, rational rewards and delays are on the input stack. -/
def input (I : Instance n) : List Bool :=
  code n ++ (List.finRange n).flatMap fun i =>
    code (I.w i).num.natAbs ++ code (I.w i).den ++ code (I.d i)

noncomputable def rank (I : Instance n) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin n) => I.M.Indep (S : Set (Fin n))).sup Finset.card

def feasible (I : Instance n) {T : ℕ} (S : Fin T → Finset (Fin n)) : Prop :=
  (∀ t, I.M.Indep (S t : Set (Fin n))) ∧
    ∀ t u : Fin T, t < u → ∀ i ∈ S t, i ∈ S u → t.val + I.d i ≤ u.val

noncomputable def reward (I : Instance n) {T : ℕ} (S : Fin T → Finset (Fin n)) : ℝ :=
  ∑ t, ∑ i ∈ S t, (I.w i : ℝ)

inductive Op where
  | keep
  | pop
  | push (b : Bool)

def update : Op → List Bool → List Bool
  | .keep, bs => bs
  | .pop, bs => bs.tail
  | .push b, bs => b :: bs

structure Machine where
  q : ℕ
  start : Fin q
  step : Fin q → (Fin 4 → Option Bool) → Bool → Bool → Fin q × (Fin 4 → Op) × Bool

structure Config (A : Machine) (n : ℕ) where
  state : Fin A.q
  stack : Fin 4 → List Bool
  rounds : List (Finset (Fin n))

/-- Absent query bits are false. Bits after the first n are ignored. -/
def mask (n : ℕ) (bits : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => bits.getD i.val false = true

noncomputable def advance (A : Machine) (I : Instance n) (x : Config A n)
    (bit : Bool) : Config A n :=
  let S := mask n (x.stack 1)
  let a := A.step x.state (fun j => (x.stack j).head?) (decide (I.M.Indep (S : Set (Fin n)))) bit
  ⟨a.1, fun j => update (a.2.1 j) (x.stack j),
    if a.2.2 then x.rounds ++ [S] else x.rounds⟩

/-- Fold the same transition over the fair bits. The machine cannot read
the length of this list, the horizon, the step budget or the matroid itself. -/
noncomputable def run (A : Machine) (I : Instance n) {B : ℕ} (bits : Fin B → Bool) :
    List (Finset (Fin n)) :=
  ((List.ofFn bits).foldl (advance A I)
    ⟨A.start, fun j => if j = 0 then input I else [], []⟩).rounds

def firstRounds (T : ℕ) (L : List (Finset (Fin n))) (t : Fin T) : Finset (Fin n) :=
  L.getD t.val ∅

def guarantee (A : Machine) (I : Instance n) (T B : ℕ) (ε C : ℝ) : Prop :=
  (∀ bits : Fin B → Bool, T ≤ (run A I bits).length ∧
    feasible I (firstRounds T (run A I bits))) ∧
  ∀ S : Fin T → Finset (Fin n), feasible I S →
    (1 - Real.exp (-1) + ε) * reward I S -
      C * (Finset.univ.sup I.d : ℕ) * rank I ≤
        (∑ bits : Fin B → Bool, reward I (firstRounds T (run A I bits))) / (2 : ℝ) ^ B

/-- A uniform improvement over 1 − 1/e for known rewards. One exponent
suffices for all inputs and all horizons, on every random tape. -/
theorem main : ∃ (ε C : ℝ) (A : Machine) (k : ℕ), 0 < ε ∧ 0 ≤ C ∧
    ∀ (n : ℕ), 0 < n → ∀ (I : Instance n) (T : ℕ), 0 < T →
      guarantee A I T ((T + (input I).length + 2) ^ k) ε C := by
  sorry

end OMA.S_matroid_blocking_approximation_ratio
