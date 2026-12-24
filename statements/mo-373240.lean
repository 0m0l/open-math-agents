import Mathlib

/-!
# Noise in the proposer-optimal stable matching

Source: Vilhelm Agdur, https://mathoverflow.net/questions/373240 .
Credit: @seionwon (Codex).

The author confirmed in a comment that one side proposes. We take women as
proposers and return their recipient partners. The correlation statistic is the
expected fraction of partners retained. Independent uniform matchings agree
on average on a fraction 1/n. Time counts the actual, non-lazy transpositions.
The relaxation time is n(n−1), the reciprocal of the ordinary spectral gap.
The question asks for the relation at each positive multiple of this scale.
The bounds below exclude both independent outputs and agreement on all but a
vanishing fraction. The last clause gives the loss of macroscopic overlap on
longer scales. The parameter k enumerates market sizes n=k+2.
-/

namespace OMA.S_mo_373240

open Filter
open scoped Topology

abbrev Matching (n : ℕ) := Equiv.Perm (Fin n)
abbrev Profile (n : ℕ) := (Fin n → Matching n) × (Fin n → Matching n)

/-- Each permutation maps a possible partner to their rank, with lower preferred. -/
def stable {n : ℕ} (p : Profile n) (m : Matching n) : Prop := ∀ i j,
    ¬ (p.1 i j < p.1 i (m i) ∧ p.2 j i < p.2 j (m.symm j))

def proposerOptimal {n : ℕ} (p : Profile n) (m : Matching n) : Prop :=
  stable p m ∧ ∀ m' : Matching n, stable p m' → ∀ i, p.1 i (m i) ≤ p.1 i (m' i)

/-- Gale–Shapley guarantees a unique such matching for every complete strict profile. -/
noncomputable def partner {n : ℕ} (p : Profile n) : Matching n := by
  classical
  exact if h : ∃ m, proposerOptimal p m then h.choose else Equiv.refl _

noncomputable def avg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

abbrev Move (n : ℕ) := (Bool × Fin n) × (Fin n × Fin n)

def swapAt {n : ℕ} (x : Profile n) (m : Move n) : Profile n :=
  let swap := Equiv.swap m.2.1 m.2.2
  if m.1.1 then (Function.update x.1 m.1.2 ((x.1 m.1.2).trans swap), x.2)
  else (x.1, Function.update x.2 m.1.2 ((x.2 m.1.2).trans swap))

def moveCount (n : ℕ) : ℝ := 2 * (n : ℝ)^2 * ((n : ℝ) - 1)

/-- Add the mean increment over the 2n people and n(n−1) ordered distinct
pairs. The n diagonal terms per person have zero increment. Every actual
transposition occurs twice. This is exactly the non-lazy transition law. -/
noncomputable def step {n : ℕ} (f : Profile n → ℝ) (x : Profile n) : ℝ :=
  f x + (∑ m : Move n, (f (swapAt x m) - f x)) / moveCount n

/-- An independent uniform tagged pair stays fixed throughout the walk. -/
abbrev TaggedState (n : ℕ) := (Fin n × Fin n) × Profile n

noncomputable def tagStep {n : ℕ} (f : TaggedState n → ℝ) (x : TaggedState n) : ℝ :=
  step (fun p => f (x.1,p)) x.2

noncomputable def matched {n : ℕ} (x : TaggedState n) : ℝ :=
  if partner x.2 x.1.1 = x.1.2 then 1 else 0

/-- n times the chance that a uniformly tagged pair is matched both times.
Each shared edge has probability 1/n² of being the tagged pair, so this is
the expected number of shared partners divided by n. -/
noncomputable def overlap (n t : ℕ) : ℝ := (n : ℝ) * avg fun x : TaggedState n =>
  matched x * ((tagStep^[t]) matched) x

def relaxation (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ)-1)
noncomputable def ticks (n : ℕ) (c : ℝ) : ℕ := ⌊c * relaxation n⌋₊

/-- Finite uniform inner product used by the tagged-pair statistics. -/
noncomputable def moment {α : Type*} [Fintype α] (f g : α → ℝ) := avg fun x => f x * g x

/-- A two-rank test with support on a triangle in the scaled rank plane. -/
noncomputable def triangle (n : ℕ) (r s : Fin n) : ℝ :=
  max 0 (1 - (((r.val+1 : ℕ) : ℝ) / Real.log n +
    ((s.val+1 : ℕ) : ℝ) * Real.log n / n) / 4)

/-- Remove both one-rank averages, leaving the two-coordinate part of the test. -/
noncomputable def witness (k : ℕ) (x : TaggedState (k+2)) : ℝ :=
  let r := x.2.1 x.1.1 x.1.2
  let s := x.2.2 x.1.2 x.1.1
  let h := triangle (k+2)
  h r s - avg (h r) - avg (fun i => h i s) + avg (fun i => avg (h i))

noncomputable def tagged (k : ℕ) (x : TaggedState (k+2)) : ℝ := matched x

noncomputable def eigen (k : ℕ) : ℝ := 1 - 2 / relaxation (k+2)
noncomputable def mass (k : ℕ) : ℝ := ((k+2 : ℕ) : ℝ) * moment (tagged k) (witness k)
noncomputable def energy (k : ℕ) : ℝ := ((k+2 : ℕ) : ℝ) * moment (witness k) (witness k)

theorem main :
    (∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      3 / 16 * Real.exp (-(2*c)) - ε ≤ overlap (k+2) (ticks (k+2) c) ∧
      overlap (k+2) (ticks (k+2) c) ≤ Real.exp (-c) + ε) ∧
    (∀ t : ℕ → ℕ, Tendsto (fun k => (t k : ℝ) / relaxation (k+2)) atTop atTop →
      Tendsto (fun k => overlap (k+2) (t k)) atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_373240
