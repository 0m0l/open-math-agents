import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

/-!
# Random walk in a switching scenery

Source: https://mathoverflow.net/questions/366228

The walk starts at zero by translation invariance. At a finite regular grid
we record cumulative left and right jump counts, the initial signs at sites
visited on the grid (including zero), and the cumulative Poisson counts at
those sites. The joint law below uses the Poisson count of walk jumps and,
given that count, the binomial law of their directions. Scenery counts on
disjoint intervals and at distinct sites are independent, and the initial
signs are independent fair bits.

The answer integrates the limit of explicitly weighted grid survival
probabilities. The grids exclude the upper endpoint, so their limit gives
the probability that the continuous first encounter time is at least that
endpoint.
-/

open scoped BigOperators ENNReal
open MeasureTheory Set

noncomputable section

namespace OMA.S_mo_366228

abbrev Walk (n : ℕ) := Fin n → ℕ × ℕ

def grid (d : ℝ) {n : ℕ} (i : Fin n) : ℝ := ((i.val + 1 : ℕ) : ℝ) * d

def position {n : ℕ} (a : Walk n) (i : Fin n) : ℤ := ((a i).1 : ℤ) - (a i).2

def sites {n : ℕ} (a : Walk n) : Finset ℤ :=
  insert 0 (Finset.univ.image (position a))

abbrev Data (n : ℕ) := (a : Walk n) × ((z : sites a) → Bool × (Fin n → ℕ))

def startSite {n : ℕ} (a : Walk n) : sites a := ⟨0, by simp [sites]⟩

def sampleSite {n : ℕ} (a : Walk n) (i : Fin n) : sites a :=
  ⟨position a i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩

def parity (b : Bool) (k : ℕ) : ℕ := ((if b then 1 else 0) + k) % 2

def positionAt {Ω : Type*} (walk : ℝ → Ω → ℕ × ℕ) (t : ℝ) (ω : Ω) : ℤ :=
  ((walk t ω).1 : ℤ) - (walk t ω).2

def different {Ω : Type*} (walk : ℝ → Ω → ℕ × ℕ) (sign : ℤ → Ω → Bool)
    (flips : ℤ → ℝ → Ω → ℕ) (t : ℝ) (ω : Ω) : Prop :=
  let z := positionAt walk t ω
  parity (sign z ω) (flips z t ω) ≠ parity (sign 0 ω) 0

def encode {Ω : Type*} (walk : ℝ → Ω → ℕ × ℕ) (sign : ℤ → Ω → Bool)
    (flips : ℤ → ℝ → Ω → ℕ) (n : ℕ) (d : ℝ) (ω : Ω) : Data n :=
  ⟨fun i => walk (grid d i) ω, fun z => (sign z ω, fun i => flips z (grid d i) ω)⟩

def survives {n : ℕ} (a : Data n) : Prop :=
  ∀ i : Fin n, parity (a.2 (sampleSite a.1 i)).1 ((a.2 (sampleSite a.1 i)).2 i) =
    parity (a.2 (startSite a.1)).1 0

instance {n : ℕ} (a : Data n) : Decidable (survives a) := by
  unfold survives
  infer_instance

def poisson (r : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-r) * r ^ k / (k.factorial : ℝ))

def previous {n : ℕ} {A : Type*} [Zero A] (a : Fin n → A) (i : Fin n) : A :=
  if h : 0 < i.val then a ⟨i.val - 1, by omega⟩ else 0

def walkMass {n : ℕ} (d : ℝ) (a : Walk n) : ℝ≥0∞ :=
  ∏ i : Fin n, if (previous a i).1 ≤ (a i).1 ∧ (previous a i).2 ≤ (a i).2 then
    let right := (a i).1 - (previous a i).1
    let left := (a i).2 - (previous a i).2
    poisson d (right + left) * ENNReal.ofReal (((right + left).choose right : ℝ) / 2 ^ (right + left))
  else 0

def siteMass {n : ℕ} (r : ℝ) (a : Fin n → ℕ) : ℝ≥0∞ :=
  (1 / 2) * ∏ i : Fin n, if previous a i ≤ a i then poisson r (a i - previous a i) else 0

def mass (lam d : ℝ) {n : ℕ} (a : Data n) : ℝ≥0∞ :=
  walkMass d a.1 * ∏ z : sites a.1, siteMass (lam * d) (a.2 z).2

/-- The primitive local laws of the independent walk, initial signs, and switching
clocks. The grid law concerns raw cumulative counts, including all initial signs
and counts on any fixed finite set of sites. Right local constancy is the
right-continuous counting path property. -/
structure SwitchingWalk (lam : ℝ) (Ω : Type*) [MeasurableSpace Ω] where
  μ : Measure Ω
  probability : IsProbabilityMeasure μ
  walk : ℝ → Ω → ℕ × ℕ
  sign : ℤ → Ω → Bool
  flips : ℤ → ℝ → Ω → ℕ
  walk_zero : ∀ ω, walk 0 ω = 0
  flips_zero : ∀ z ω, flips z 0 ω = 0
  walk_measurable : ∀ t, Measurable (walk t)
  sign_measurable : ∀ z, Measurable (sign z)
  flips_measurable : ∀ z t, Measurable (flips z t)
  walk_right : ∀ ω t, 0 ≤ t → ∃ e > 0, ∀ u ∈ Ico t (t + e), walk u ω = walk t ω
  flips_right : ∀ z ω t, 0 ≤ t → ∃ e > 0, ∀ u ∈ Ico t (t + e), flips z u ω = flips z t ω
  joint_counts : ∀ n d, 0 < d → ∀ (a : Walk n) (s : Finset ℤ)
    (b : (z : s) → Bool × (Fin n → ℕ)),
    μ {ω | (∀ i : Fin n, walk (grid d i) ω = a i) ∧
        ∀ z : s, sign z ω = (b z).1 ∧ ∀ i : Fin n, flips z (grid d i) ω = (b z).2 i} =
      walkMass d a * ∏ z : s, siteMass (lam * d) (b z).2

/-- The continuous-time infimum of all strictly positive times with a changed sign. -/
def firstEncounter {lam : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (m : SwitchingWalk lam Ω) (ω : Ω) : ℝ≥0∞ :=
  ⨅ t : {t : ℝ // 0 < t ∧ different m.walk m.sign m.flips t ω}, ENNReal.ofReal t.val

def gridSurvival (lam d : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑' a : Data n, if survives a then mass lam d a else 0

def mesh (t : ℝ) (n : ℕ) : ℝ := t / (2 : ℝ) ^ n

/-- An explicit value for the mean, in terms of Poisson and binomial sums. -/
def answer (lam : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ⨅ n : ℕ, gridSurvival lam (mesh t n) (2 ^ n - 1)

/-- The grid formula gives the survival probability of the original
continuous-time first encounter and hence its mean. -/
theorem main :
    ∀ lam : ℝ, 0 < lam → ∀ {Ω : Type*} [MeasurableSpace Ω] (m : SwitchingWalk lam Ω),
    (∀ t : ℝ, 0 < t → m.μ {ω | ENNReal.ofReal t ≤ firstEncounter m ω} =
      ⨅ n : ℕ, gridSurvival lam (mesh t n) (2 ^ n - 1)) ∧
    (∫⁻ ω, firstEncounter m ω ∂m.μ) = answer lam := by sorry

end OMA.S_mo_366228
