import Mathlib

/-!
# Second moment of ranks

Source: https://mathoverflow.net/questions/318774

The model draws each item from those remaining with probability proportional
to its positive weight. Normalizing the initial weights gives the probabilities
in the question. The displayed products for prescribed initial draws are joint
probabilities: conditional on the preceding draws, the next draw contributes
only its own remaining-weight ratio. This is the proportional model giving the
stated rank marginals and the ranks of independent exponential clocks.

A moment of order k is a sum of averages over lists of at most 2k labels.
Repeated target labels give powers of ranks. The second moment in particular
uses a quadratic number of averages over lists of at most four labels.

The squared rank has expectation tending to 1 as the normalized first-draw
probability tends to 1. Its expectation tends to n² when the target weight
divided by each competing weight tends to zero. The three-label path
with weights (1, t, t) as t decreases to zero disproves the claim based
solely on a vanishing first-draw probability.
-/

open Filter
open scoped BigOperators Topology

namespace OMA.S_mo_318774

variable {A : Type*} [DecidableEq A]

/-- Expectation under successive weighted draws without replacement.
The recursion conditions on the first label drawn from the current set. -/
noncomputable def average (w : A → ℝ) (s : Finset A) (f : List A → ℝ) : ℝ :=
  if _hs : s.Nonempty then
    ∑ a ∈ s.attach, (w a / ∑ b ∈ s, w b) *
      average w (s.erase a) (fun xs => f (a.val :: xs))
  else f []
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem a.property

/-- Indicator that the first occurrence of either label belongs to the first
label alone. Within a permutation this tests strict precedence. -/
def before (a i : A) : List A → ℝ
  | [] => 0
  | x :: xs => if x = i then 0 else if x = a then 1 else before a i xs

/-- Each other label contributes one precisely when it precedes the target.
The target itself contributes the initial one in the one-based rank. -/
def rankTerm (a i : A) (xs : List A) : ℝ :=
  if a = i then 1 else before a i xs

/-- The one-based rank in a permutation of the given set. -/
def rank (s : Finset A) (i : A) (xs : List A) : ℝ :=
  ∑ a ∈ s, rankTerm a i xs

/-- The labels needed to compare each chosen label with its target. -/
def comparisonLabels {k : ℕ} (a i : Fin k → A) : Finset A :=
  Finset.univ.image a ∪ Finset.univ.image i

/-- Probability of drawing the given label first from the given set. -/
noncomputable def initialProbability (w : A → ℝ) (s : Finset A) (i : A) : ℝ :=
  w i / ∑ a ∈ s, w a

/-- Second moment of the one-based rank of the given label. -/
noncomputable def squaredRankMean (w : A → ℝ) (s : Finset A) (i : A) : ℝ :=
  average w s (fun xs => rank s i xs ^ 2)

/-- The three-label weight family with weights one, t and t. -/
def threeWeights (t : ℝ) (a : Fin 3) : ℝ :=
  if a = 0 then 1 else t

/-- Subset reduction, mixed rank moments, and the endpoint behavior of
the squared rank mean in the successive proportional drawing model. -/
theorem main :
  (∀ (w : A → ℝ) (_ : ∀ a, 0 < w a) (s : Finset A),
    (∀ (t : Finset A), t ⊆ s → ∀ f : List A → ℝ,
      average w s (fun xs => f (xs.filter (· ∈ t))) = average w t f) ∧
    (∀ i ∈ s, ∀ j ∈ s,
      average w s (fun xs => rank s i xs * rank s j xs) =
        ∑ a ∈ s, ∑ b ∈ s,
          average w ({a, i, b, j} : Finset A)
            (fun xs => rankTerm a i xs * rankTerm b j xs)) ∧
    (∀ (k : ℕ) (i : Fin k → A), (∀ l, i l ∈ s) →
      average w s (fun xs => ∏ l, rank s (i l) xs) =
        ∑ a ∈ Fintype.piFinset (fun _ : Fin k => s),
          average w (comparisonLabels a i) (fun xs => ∏ l, rankTerm (a l) (i l) xs)) ∧
    (∀ i ∈ s,
      let n : ℝ := s.card
      let m := average w s (fun xs => rank s i xs ^ 2)
      1 ≤ m ∧ m ≤ n ^ 2 ∧
        m - 1 ≤ (n + 1) * (∑ a ∈ s.erase i, w a / (w a + w i)) ∧
        n ^ 2 - m ≤ 2 * n * (∑ a ∈ s.erase i, w i / (w a + w i)))) ∧
  (∀ (s : Finset A) (i : A), i ∈ s →
    ∀ {B : Type*} (l : Filter B) (w : B → A → ℝ),
      (∀ᶠ x in l, ∀ a, 0 < w x a) →
      (Tendsto (fun x => initialProbability (w x) s i) l (𝓝 1) →
        Tendsto (fun x => squaredRankMean (w x) s i) l (𝓝 1)) ∧
      ((∀ a ∈ s.erase i, Tendsto (fun x => w x i / w x a) l (𝓝 0)) →
        Tendsto (fun x => squaredRankMean (w x) s i) l (𝓝 ((s.card : ℝ) ^ 2)))) ∧
  (let l := 𝓝[Set.Ioi (0 : ℝ)] 0
   let s : Finset (Fin 3) := Finset.univ
   (∀ᶠ t in l, ∀ a, 0 < threeWeights t a) ∧
   Tendsto (fun t => initialProbability (threeWeights t) s 1) l (𝓝 0) ∧
   Tendsto (fun t => squaredRankMean (threeWeights t) s 1) l (𝓝 (13 / 2)) ∧
   ¬ Tendsto (fun t => squaredRankMean (threeWeights t) s 1) l (𝓝 ((s.card : ℝ) ^ 2))) := by
  sorry

end OMA.S_mo_318774
