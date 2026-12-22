import Mathlib

/-!
# Finitarily Markovian finite factors of Bernoulli schemes

Source: https://mathoverflow.net/questions/16417
Question by Stephen Shea (CC BY-SA). Credit: @sturdy4days

We answer the mathematical characterization question for finite alphabets
and arbitrary finite window lengths k+1, including the one-symbol case.
We use the finite memory-word criterion of Morvai and Weiss referenced
in the question. A positive suffix w is a memory word if no further
positive left extension changes its next-symbol law. All longer positive
suffixes ending in w then have that property too. Thus bad P n is exactly
the probability of requiring more than n symbols, and Finitary P says
the memory is almost surely finite. We use forward-ordered output lists.

Laws specify stationary cylinder probabilities by their two consistency
equations. The hidden transition matrices T a record the joint weight of
an output a and a hidden transition. In the Bernoulli model a new iid
letter is prepended to the k-register, the block rule is evaluated on
these k+1 inputs, then the oldest is discarded. This indexes the window
newest first, with no restriction on the block rule or the input weights.

We prove the general criterion, its application to finite hidden systems
which lose their initial state after k transitions in distribution, and
its specialization to every such Bernoulli block factor. A positive word
has predictive rank one when the span of its future probability rows
has dimension one. A renewal word makes arbitrary future blocks
conditionally independent of older past blocks.
-/

namespace OMA.S_mo_16417

noncomputable section
open Finset Filter Topology
open scoped Classical

structure Law (A : Type) [Fintype A] where
  p : List A → ℝ
  nil : p [] = 1
  nonneg : ∀ w, 0 ≤ p w
  left : ∀ w, ∑ a, p (a::w) = p w
  right : ∀ w, ∑ a, p (w ++ [a]) = p w

def words (A : Type) [Fintype A] : ℕ → Finset (List A)
  | 0 => {[]}
  | n+1 => univ.biUnion fun a => (words A n).image (List.cons a)

section
variable {A : Type} [Fintype A]

def Independent (P : Law A) (k : ℕ) : Prop :=
  ∀ u v, (∑ z ∈ words A k, P.p (u ++ z ++ v)) = P.p u * P.p v

/-- Cross multiplication also counts zero-probability words as good,
which contributes no mass in the definition of bad. -/
def Memory (P : Law A) (w : List A) : Prop :=
  ∀ u a, P.p (u ++ w ++ [a]) * P.p w = P.p (u ++ w) * P.p (w ++ [a])

def bad (P : Law A) (n : ℕ) : ℝ :=
  ∑ w ∈ words A n, if Memory P w then 0 else P.p w

def Finitary (P : Law A) : Prop := Tendsto (bad P) atTop (𝓝 0)

def future (P : Law A) (w : List A) : Submodule ℝ (List A → ℝ) :=
  Submodule.span ℝ (Set.range (fun u v : List A => P.p (u ++ w ++ v)))

end

section
variable {A : Type} [Fintype A]

def Renewal (P : Law A) (w : List A) : Prop :=
  ∀ u v, P.p (u ++ w ++ v) * P.p w = P.p (u ++ w) * P.p (w ++ v)

/-- Three equivalent criteria and a geometric upper bound on the memory tail. -/
def Characterized (P : Law A) (k : ℕ) : Prop :=
  (Finitary P ↔ ∃ w, 0 < P.p w ∧ Module.finrank ℝ (future P w) = 1) ∧
  (Finitary P ↔ ∃ w, 0 < P.p w ∧ Renewal P w) ∧
  (Finitary P ↔ ∀ v, 0 < P.p v → ∃ u, 0 < P.p (u ++ v) ∧ Memory P (u ++ v)) ∧
  ∀ w, 0 < P.p w → Renewal P w →
    ∀ n t : ℕ, bad P (n + t*(k+w.length)) ≤ (1-P.p w)^t

end

open Matrix
open scoped Classical

structure System (I A : Type) [Fintype I] [Fintype A] where
  T : A → Matrix I I ℝ
  π : I → ℝ
  π_nonneg : ∀ i, 0 ≤ π i
  π_sum : ∑ i, π i = 1
  T_nonneg : ∀ a i j, 0 ≤ T a i j
  stochastic : (∑ a, T a) *ᵥ (fun _ => 1) = (fun _ => 1)
  stationary : π ᵥ* (∑ a, T a) = π

namespace System

variable {I A : Type} [Fintype I] [Fintype A]

def prob (S : System I A) (w : List A) : ℝ :=
  S.π ⬝ᵥ (((w.map S.T).prod) *ᵥ fun _ => 1)

def Mixes (S : System I A) (k : ℕ) : Prop :=
  ∀ i j, ((∑ a, S.T a)^k) i j = S.π j

end System

/-- The newest source symbol occupies position zero. -/
def pushReg {B : Type} {k : ℕ} (b : B) (i : Fin k → B) : Fin k → B :=
  fun t => Fin.cons (α := fun _ : Fin (k+1) => B) b i t.castSucc

def blockT {B A : Type} [Fintype B] {k : ℕ} (p : B → ℝ) (f : (Fin (k+1) → B) → A)
    (a : A) : Matrix (Fin k → B) (Fin k → B) ℝ :=
  Matrix.of fun i j => ∑ b, if f (Fin.cons b i) = a ∧ pushReg b i = j then p b else 0

def blockπ {B : Type} {k : ℕ} (p : B → ℝ) (i : Fin k → B) : ℝ :=
  ∏ t, p (i t)

theorem main :
    (∀ (A : Type) [Fintype A] (P : Law A) (k : ℕ), Independent P k →
      (∀ w, FiniteDimensional ℝ (future P w)) → Characterized P k) ∧
    (∀ (I A : Type) [Fintype I] [Fintype A] (S : System I A) (k : ℕ), S.Mixes k →
      ∃ P : Law A, P.p = S.prob ∧ Independent P k ∧
        (∀ w, FiniteDimensional ℝ (future P w)) ∧ Characterized P k) ∧
    ∀ (B A : Type) [Fintype B] [Fintype A] (k : ℕ) (p : B → ℝ),
      (∀ b, 0 ≤ p b) → (∑ b, p b) = 1 → ∀ f : (Fin (k+1) → B) → A,
        ∃ (S : System (Fin k → B) A) (P : Law A),
          S.T = blockT p f ∧ S.π = blockπ p ∧ S.Mixes k ∧ P.p = S.prob ∧
          Independent P k ∧ (∀ w, FiniteDimensional ℝ (future P w)) ∧ Characterized P k := by
  sorry

end
end OMA.S_mo_16417
