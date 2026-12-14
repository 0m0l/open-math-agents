import Mathlib

/-!
# The threshold for a perfect matching in a random subgraph of a regular bipartite graph?
Source: https://mathoverflow.net/questions/267627

The post conjectures that the disappearance of isolated vertices ensures a perfect matching
with high probability in an independently sampled subgraph of a balanced regular bipartite
graph. The conjecture is false even above twice the proposed retention threshold.

Two copies of the same index type represent the two sides. The edge set is a relation
between the sides, and an equivalence using only retained edges is a perfect matching.
A product of Bernoulli measures independently selects each potential edge, with coordinates
for nonedges ignored. There is a sequence of regular host graphs for which the probability
of having neither an isolated vertex nor a perfect matching tends to one.

Here each side has `n = k² + 1` vertices with `k = (m+1)⁴`, so `k ≈ √n`. The host is `k`
copies of `K_{k,k}` with one edge removed from each, joined through one extra vertex on each
side; a perfect matching needs both external edges of a single block, probability about `k p²`.

This answer is already in the literature. The construction is the one analyzed in Proposition
A.2 of Glebov, Luria and Simkin, arXiv:1805.06944, attributed there to Goel, Kapralov and
Khanna. The same paper proves the conjecture (hitting-time form) for all
`k = ω(n / log^{1/3} n)`; this file formalizes only the refutation for sparser hosts and
does not classify thresholds of arbitrary host families.
-/

namespace OMA.S_mo_267627

open Filter MeasureTheory ProbabilityTheory
open scoped unitInterval

def degree (m : ℕ) : ℕ := (m + 1) ^ 4

abbrev Side (m : ℕ) := Option (Fin (degree m) × Fin (degree m))

abbrev Coin (m : ℕ) := Side m × Side m → Bool

noncomputable def keepProbability (m : ℕ) : I :=
  ⟨(1 / ((m : ℝ) + 1)) ^ 3, by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    have h' : 1 / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    exact ⟨pow_nonneg h _, pow_le_one₀ h h'⟩⟩

noncomputable def sampling (m : ℕ) : Measure (Coin m) :=
  Measure.pi fun _ : Side m × Side m ↦ bernoulliMeasure true false (keepProbability m)

def retained {m : ℕ} (H : Side m → Side m → Prop) (ω : Coin m) (l r : Side m) : Prop :=
  H l r ∧ ω (l, r) = true

def noIsolated {α : Type} (G : α → α → Prop) : Prop :=
  (∀ l, ∃ r, G l r) ∧ (∀ r, ∃ l, G l r)

def hasPerfectMatching {α : Type} (G : α → α → Prop) : Prop :=
  ∃ f : α ≃ α, ∀ l, G l (f l)

theorem main :
    ∃ H : (m : ℕ) → Side m → Side m → Prop,
      (∀ m, (∀ l, Nat.card {r // H m l r} = degree m) ∧
            (∀ r, Nat.card {l // H m l r} = degree m)) ∧
      (∀ᶠ m in atTop, 2 * Real.log (Fintype.card (Side m) : ℝ) / (degree m : ℝ) ≤
        (keepProbability m : ℝ)) ∧
      Tendsto (fun m ↦ (sampling m).real
        {ω | noIsolated (retained (H m) ω) ∧ ¬ hasPerfectMatching (retained (H m) ω)})
        atTop (nhds 1) := by
  sorry

end OMA.S_mo_267627
