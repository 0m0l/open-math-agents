import Mathlib

/-!
# Switching oriented paths in a graph

Source: https://mathoverflow.net/questions/322484
Credit: @bufoproover

Start with any orientation of a finite nonempty simple graph, for example a finite
part of the square grid. At each step draw an ordered pair uniformly from all
vertex pairs, independently of the past. If there is a directed path from the
first vertex to the second, record a success and reverse every edge on the
chosen path. Otherwise record a failure and leave the orientation unchanged.

A path is a nonempty list of distinct vertices, with each consecutive edge
directed forward. Diagonal pairs are included: their singleton paths count as
successes and reverse no edges. The same path-selection rule is used at every
step, conditional only on the current orientation and the drawn pair. It must
give positive probability to the one-edge path whenever that path is available.
This allows uniform choice among paths or choice of a shortest path with a
fixed tie-breaking rule.

In the static version, choose the orientation uniformly from all orientations,
independently of the uniform ordered pair. The probability of a path is the
uniform average of the fraction of reachable ordered pairs in each orientation.

In the dynamic version, does the probability of success converge for every
initial orientation, and what is the long-run frequency of successes? The
affirmative answer computes both limits by solving the stationarity equations
for the orientation transition matrix. A stationary probability mass function
exists, and weighting the reachable-pair fractions by any such mass function
gives the limit of the step probabilities and the almost-sure limit of the
empirical frequencies. The initial orientation is the state before step zero.
The frequency after n steps uses steps zero through n minus one and is set to
zero at n = 0. The process is realized by independent transition samples for
each step and each possible current orientation, using only the sample
corresponding to the actual current orientation.
-/

namespace OMA.S_mo_322484

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

variable {V : Type*}

abbrev Orientation (G : SimpleGraph V) :=
  {d : Digraph V // ∀ u v,
    (G.Adj u v ↔ d.Adj u v ∨ d.Adj v u) ∧ ¬ (d.Adj u v ∧ d.Adj v u)}

def IsDirectedPath {G : SimpleGraph V} (d : Orientation G)
    (ab : V × V) (p : List V) : Prop :=
  p.head? = some ab.1 ∧ p.getLast? = some ab.2 ∧ p.Nodup ∧ p.IsChain d.val.Adj

abbrev PathRule (G : SimpleGraph V) :=
  Orientation G → V × V → PMF (Option (List V))

def IsPathRule {G : SimpleGraph V} (q : PathRule G) : Prop :=
  (∀ d ab p, q d ab p ≠ 0 →
    match p with
    | none => ¬ ∃ l, IsDirectedPath d ab l
    | some l => IsDirectedPath d ab l) ∧
  (∀ d u v, d.val.Adj u v → 0 < q d (u, v) (some [u, v]))

noncomputable def reversePath {G : SimpleGraph V} (d : Orientation G)
    (p : List V) : Orientation G := by
  classical
  let uses : V → V → Prop := fun u v =>
    (u, v) ∈ p.zip p.tail ∨ (v, u) ∈ p.zip p.tail
  refine ⟨{ Adj := fun u v => if uses u v then d.val.Adj v u else d.val.Adj u v }, ?_⟩
  intro u v
  by_cases h : uses u v
  · have hr : uses v u := Or.elim h Or.inr Or.inl
    simpa only [if_pos h, if_pos hr, or_comm, and_comm] using d.property u v
  · have hr : ¬ uses v u := fun hv => h (Or.elim hv Or.inr Or.inl)
    simpa only [if_neg h, if_neg hr] using d.property u v

noncomputable def step [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (q : PathRule G) (d : Orientation G) : PMF (Orientation G × Bool) :=
  (PMF.uniformOfFintype (V × V)).bind fun ab =>
    (q d ab).map fun
      | none => (d, false)
      | some p => (reversePath d p, true)

noncomputable def transition [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (q : PathRule G) : Matrix (Orientation G) (Orientation G) ℝ≥0∞ :=
  fun d e => step q d (e, false) + step q d (e, true)

def Stationary [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (q : PathRule G) (π : PMF (Orientation G)) : Prop :=
  ∀ e, (∑' d : Orientation G, π d * transition q d e) = π e

noncomputable def reachRate [Fintype V] {G : SimpleGraph V} (d : Orientation G) : ℝ :=
  (({ab : V × V | ∃ p, IsDirectedPath d ab p}).ncard : ℝ) /
    (Fintype.card (V × V) : ℝ)

abbrev Tape (G : SimpleGraph V) :=
  (ℕ × Orientation G) → Orientation G × Bool

abbrev tapeSpace (G : SimpleGraph V) : MeasurableSpace (Tape G) :=
  @MeasurableSpace.pi (ℕ × Orientation G) (fun _ => Orientation G × Bool)
    (fun _ => ⊤)

noncomputable def tapeLaw [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (q : PathRule G) : @Measure (Tape G) (tapeSpace G) := by
  letI : MeasurableSpace (Orientation G × Bool) := ⊤
  exact Measure.infinitePi (fun i : ℕ × Orientation G => (step q i.2).toMeasure)

def state {G : SimpleGraph V} (d : Orientation G) (ω : Tape G) : ℕ → Orientation G
  | 0 => d
  | n + 1 => (ω (n, state d ω n)).1

def success {G : SimpleGraph V} (d : Orientation G) (ω : Tape G) (n : ℕ) : Bool :=
  (ω (n, state d ω n)).2

theorem main :
    ∀ (V : Type*) [Fintype V] [Nonempty V] (G : SimpleGraph V),
    letI : MeasurableSpace (Tape G) := tapeSpace G
    ((({x : Orientation G × (V × V) | ∃ p, IsDirectedPath x.1 x.2 p}).ncard : ℝ) /
        (Nat.card (Orientation G × (V × V)) : ℝ) =
      (∑' d : Orientation G, reachRate d) / (Nat.card (Orientation G) : ℝ)) ∧
    (∀ q : PathRule G, IsPathRule q →
      (∃ π : PMF (Orientation G), Stationary q π) ∧
      ∀ π : PMF (Orientation G), Stationary q π →
        ∀ d : Orientation G,
          let L : ℝ := ∑' e : Orientation G, (π e).toReal * reachRate e
          Tendsto (fun n : ℕ => ((tapeLaw q) {ω | success d ω n = true}).toReal)
            atTop (𝓝 L) ∧
          (∀ᵐ ω ∂(tapeLaw q),
            Tendsto (fun n : ℕ =>
              (∑ i ∈ Finset.range n, if success d ω i = true then (1 : ℝ) else 0) /
                (n : ℝ)) atTop (𝓝 L))) := by
  sorry

end OMA.S_mo_322484
