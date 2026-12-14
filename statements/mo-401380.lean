import Mathlib

/-!
Source: https://mathoverflow.net/questions/401380

The question asks for the threshold at which every set of a fixed positive
fraction of the vertices contains a clique of a prescribed size t.
A graph is a subset of the two-element subsets of Fin n. A t-subset is a
clique exactly when its two-element subsets are present. The probability
is the Bernoulli product law, written as its finite sum over edge sets.
The integer convention uses all subsets of size at least ε times n.

The threshold is n to the power minus two divided by t, in the ordinary
threshold-function sense. The theorem gives limits zero and one when the
edge probability divided by this function tends to zero and infinity
respectively. It does not require εn to be integral.
There is no posted MathOverflow answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_401380

open Finset Filter
open scoped Topology

def edges {α : Type*} (S : Finset α) : Finset (Finset α) := S.powersetCard 2

noncomputable def expectation {α : Type*} (U : Finset α) (p : ℝ)
    (f : Finset α → ℝ) : ℝ :=
  ∑ G ∈ U.powerset, p^G.card * (1-p)^(U.card-G.card) * f G

def covers (n t : ℕ) (ε : ℝ) (G : Finset (Finset (Fin n))) : Prop :=
  ∀ S : Finset (Fin n), ε*n ≤ S.card → ∃ K ∈ S.powersetCard t, edges K ⊆ G

open Classical in
noncomputable def probability (n t : ℕ) (ε p : ℝ) : ℝ :=
  expectation (edges (univ : Finset (Fin n))) p (fun G => if covers n t ε G then 1 else 0)

theorem main : ∀ (t : ℕ), 3 ≤ t → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ p : ℕ → ℝ, (∀ n, p n ∈ Set.Icc 0 1) →
    (Tendsto (fun n : ℕ => p n * (n : ℝ)^(2/(t : ℝ))) atTop (𝓝 0) →
      Tendsto (fun n => probability n t ε (p n)) atTop (𝓝 0)) ∧
    (Tendsto (fun n : ℕ => p n * (n : ℝ)^(2/(t : ℝ))) atTop atTop →
      Tendsto (fun n => probability n t ε (p n)) atTop (𝓝 1)) := by
  sorry

end OMA.S_mo_401380
