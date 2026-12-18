import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Algebra.Order.Field

/-!
# MathOverflow 248586: Does the General Density Theorem Imply the Closing Lemma?

We formalize the exact logical relationship between the General Density Theorem (GDT)
and the Closing Lemma for continuous dynamical systems:
1. First-principles properties of periodic points `periodicSet f` and nonwandering points
   `nonwanderingSet f` (`Ω(f)`): `Per(f) ⊆ Ω(f)` and `Ω(f)` is closed.
2. Positive bridge (Lower Semicontinuity Criterion): in any Baire space `X` of self-maps
   satisfying GDT, the Weak Closing Lemma holds at every `f ∈ X` where `g ↦ Ω(g)` is
   lower semicontinuous; if local conjugacy transitivity also holds at `(f, p)`, the
   exact Pointwise Closing Lemma holds at `(f, p)`.
3. Exact obstruction and concrete smooth counterexample on the 2-sphere `S²`: an explicit
   jointly continuous 1-parameter family `sphereFamily : ℝ → UnitSphere → UnitSphere` of
   homeomorphisms of `S²` (parametrized by the Baire space `ℝ`) such that GDT holds on the
   open dense set `ℝ \ {0}` (where `Ω(f_t) = {N, S} = Per(f_t)`), yet both the Weak and
   Pointwise Closing Lemmas fail at `t = 0` (at the equatorial nonwandering point
   `(1, 0, 0) ∈ Ω(f_0)`) precisely because `g ↦ Ω(g)` fails lower semicontinuity at `t = 0`.
4. Converse direction (Pugh Baire-category argument): on any second-countable space `M`
   and Baire space `X`, the Persistent Closing Lemma implies GDT.
-/

namespace OMA.S_mo_248586

/-- A point `p` is periodic for `f` if `f^[n] p = p` for some positive integer `n`. -/
def IsPeriodicPoint {M : Type} (f : M → M) (p : M) : Prop :=
  ∃ n : ℕ, 0 < n ∧ f^[n] p = p

/-- The set of periodic points of `f`. -/
def periodicSet {M : Type} (f : M → M) : Set M :=
  {p | IsPeriodicPoint f p}

/-- A point `p` is nonwandering for `f` if every open neighborhood `U` of `p`
returns to itself under some positive iterate `f^[n]`. -/
def IsNonwandering {M : Type} [TopologicalSpace M] (f : M → M) (p : M) : Prop :=
  ∀ U : Set M, IsOpen U → p ∈ U → ∃ n : ℕ, 0 < n ∧ (U ∩ f^[n] '' U).Nonempty

/-- The nonwandering set `Ω(f)`. -/
def nonwanderingSet {M : Type} [TopologicalSpace M] (f : M → M) : Set M :=
  {p | IsNonwandering f p}

/-- A subset of a topological space is residual if it contains a countable intersection
of open dense sets. -/
def IsResidual {X : Type} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ U : ℕ → Set X, (∀ n, IsOpen (U n) ∧ Dense (U n)) ∧ (⋂ n, U n) ⊆ S

/-- The General Density Theorem (GDT) property for a family `eval : X → M → M`:
the set of maps whose periodic points are dense in their nonwandering set is residual. -/
def SatisfiesGDT {X M : Type} [TopologicalSpace X] [TopologicalSpace M]
    (eval : X → M → M) : Prop :=
  IsResidual {f : X | nonwanderingSet (eval f) ⊆ closure (periodicSet (eval f))}

/-- Lower semicontinuity of the nonwandering set `g ↦ Ω(eval g)` at `f`. -/
def IsOmegaLSC {X M : Type} [TopologicalSpace X] [TopologicalSpace M]
    (eval : X → M → M) (f : X) : Prop :=
  ∀ p ∈ nonwanderingSet (eval f), ∀ V : Set M, IsOpen V → p ∈ V →
    ∃ W : Set X, IsOpen W ∧ f ∈ W ∧ ∀ g ∈ W, (nonwanderingSet (eval g) ∩ V).Nonempty

/-- The Weak (neighborhood) Closing Lemma at `f`: every nonwandering point of `eval f`
can be approximated by a periodic point of an arbitrarily close map `eval g`. -/
def SatisfiesWeakClosingAt {X M : Type} [TopologicalSpace X] [TopologicalSpace M]
    (eval : X → M → M) (f : X) : Prop :=
  ∀ p ∈ nonwanderingSet (eval f), ∀ W : Set X, IsOpen W → f ∈ W →
    ∀ V : Set M, IsOpen V → p ∈ V → ∃ g ∈ W, ∃ q ∈ V, IsPeriodicPoint (eval g) q

/-- The Pointwise Closing Lemma at `(f, p)`: arbitrarily close to `f` there is a map
for which `p` itself is periodic. -/
def SatisfiesPointwiseClosingAt {X M : Type} [TopologicalSpace X] [TopologicalSpace M]
    (eval : X → M → M) (f : X) (p : M) : Prop :=
  ∀ W : Set X, IsOpen W → f ∈ W → ∃ g ∈ W, IsPeriodicPoint (eval g) p

/-- Local conjugacy transitivity at `(f, p)`: any periodic point `q` near `p` for a map
`g` near `f` can be conjugated to `p` by a homeomorphism while keeping the conjugated
map in any prescribed neighborhood `W` of `f`. -/
def HasLocalConjugacy {X M : Type} [TopologicalSpace X] [TopologicalSpace M]
    (eval : X → M → M) (f : X) (p : M) : Prop :=
  ∀ W : Set X, IsOpen W → f ∈ W →
    ∃ W' : Set X, IsOpen W' ∧ f ∈ W' ∧
      ∃ V : Set M, IsOpen V ∧ p ∈ V ∧
        ∀ g ∈ W', ∀ q ∈ V,
          ∃ g' ∈ W, ∃ h : M ≃ₜ M, h q = p ∧ ∀ x, eval g' (h x) = h (eval g x)

/-- The Persistent Closing Lemma: every nonwandering point of `eval f` can be closed
in any prescribed neighborhood `V` persistently on a nonempty open subset `W' ⊆ W`. -/
def SatisfiesPersistentClosing {X M : Type} [TopologicalSpace X] [TopologicalSpace M]
    (eval : X → M → M) : Prop :=
  ∀ f : X, ∀ p ∈ nonwanderingSet (eval f),
    ∀ W : Set X, IsOpen W → f ∈ W →
    ∀ V : Set M, IsOpen V → p ∈ V →
      ∃ W' : Set X, IsOpen W' ∧ W'.Nonempty ∧ W' ⊆ W ∧
        ∀ g ∈ W', (periodicSet (eval g) ∩ V).Nonempty

/-- The unit 2-sphere `S² ⊂ ℝ³`. -/
def UnitSphere : Type :=
  {p : ℝ × ℝ × ℝ // p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1}

instance : TopologicalSpace UnitSphere :=
  inferInstanceAs (TopologicalSpace {p : ℝ × ℝ × ℝ // p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1})

/-- North pole `(0, 0, 1) ∈ S²`. -/
def northPole : UnitSphere :=
  ⟨(0, 0, 1), by norm_num⟩

/-- South pole `(0, 0, -1) ∈ S²`. -/
def southPole : UnitSphere :=
  ⟨(0, 0, -1), by norm_num⟩

/-- Equatorial point `(1, 0, 0) ∈ S²`. -/
def equatorPoint : UnitSphere :=
  ⟨(1, 0, 0), by norm_num⟩

/-- Rational north-south Möbius drift parameter `τ(t) ∈ [0, 1)`. -/
noncomputable def mobiusTau (t : ℝ) : ℝ :=
  let s := t ^ 2 / (1 + t ^ 2)
  2 * s / (1 + s ^ 2)

/-- Rational horizontal contraction factor `c(t) = √(1 - τ(t)²) ∈ (0, 1]`. -/
noncomputable def mobiusScale (t : ℝ) : ℝ :=
  let s := t ^ 2 / (1 + t ^ 2)
  (1 - s ^ 2) / (1 + s ^ 2)

/-- Ambient rational formula for the 1-parameter family of homeomorphisms of `S²`:
infinite-order Pythagorean rotation `(3/5, -4/5; 4/5, 3/5)` around the `z`-axis
composed with north-south Möbius drift `z ↦ (z - τ(t)) / (1 - τ(t) z)`. -/
noncomputable def sphereMapRaw (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let τ := mobiusTau t
  let c := mobiusScale t
  let d := 1 - τ * p.2.2
  (c / d * ((3 * p.1 - 4 * p.2.1) / 5),
   c / d * ((4 * p.1 + 3 * p.2.1) / 5),
   (p.2.2 - τ) / d)

/-- The explicit 1-parameter family `sphereFamily : ℝ → UnitSphere → UnitSphere`. -/
noncomputable def sphereFamily (t : ℝ) (p : UnitSphere) : UnitSphere :=
  ⟨sphereMapRaw t p.1, by
    have hp := p.2
    have h1 : 0 < 1 + t ^ 2 := by positivity
    set s := t ^ 2 / (1 + t ^ 2) with hs_def
    have hs_nonneg : 0 ≤ s := div_nonneg (sq_nonneg t) (le_of_lt h1)
    have hs_lt : s < 1 := by
      rw [hs_def, div_lt_one h1]
      linarith
    have h1s : 0 < 1 + s ^ 2 := by positivity
    have htau_lt : 2 * s / (1 + s ^ 2) < 1 := by
      rw [div_lt_one h1s]
      nlinarith [sq_nonneg (1 - s)]
    have htau_nonneg : 0 ≤ 2 * s / (1 + s ^ 2) := div_nonneg (by linarith) (le_of_lt h1s)
    have hz_le : p.1.2.2 ≤ 1 := by nlinarith [sq_nonneg p.1.1, sq_nonneg p.1.2.1]
    have hd_pos : 0 < 1 - (2 * s / (1 + s ^ 2)) * p.1.2.2 := by nlinarith
    have hd_ne : 1 - mobiusTau t * p.1.2.2 ≠ 0 := by
      change 1 - (2 * s / (1 + s ^ 2)) * p.1.2.2 ≠ 0
      exact ne_of_gt hd_pos
    have hpyth : mobiusScale t ^ 2 + mobiusTau t ^ 2 = 1 := by
      change ((1 - s ^ 2) / (1 + s ^ 2)) ^ 2 + (2 * s / (1 + s ^ 2)) ^ 2 = 1
      have h1s_ne : 1 + s ^ 2 ≠ 0 := ne_of_gt h1s
      field_simp [h1s_ne]
      ring
    simp only [sphereMapRaw]
    field_simp [hd_ne]
    nlinarith [hp, hpyth]⟩

theorem main :
    -- Part 1: Foundations of periodic and nonwandering sets
    (∀ (M : Type) [TopologicalSpace M] (f : M → M),
      periodicSet f ⊆ nonwanderingSet f ∧
      IsClosed (nonwanderingSet f) ∧
      (nonwanderingSet f ⊆ closure (periodicSet f) ↔
        closure (periodicSet f) = nonwanderingSet f)) ∧
    -- Part 2: GDT + lower semicontinuity of Ω implies Weak Closing (and Pointwise Closing
    -- under local conjugacy transitivity)
    (∀ (X M : Type) [TopologicalSpace X] [BaireSpace X] [TopologicalSpace M]
      (eval : X → M → M),
      SatisfiesGDT eval →
      ∀ f : X, IsOmegaLSC eval f →
        SatisfiesWeakClosingAt eval f ∧
        (∀ p ∈ nonwanderingSet (eval f),
          HasLocalConjugacy eval f p → SatisfiesPointwiseClosingAt eval f p)) ∧
    -- Part 3: Concrete smooth counterexample on S² showing GDT does NOT imply Closing
    (Continuous (fun p : ℝ × UnitSphere => sphereFamily p.1 p.2) ∧
      (∀ t : ℝ, ∃ h : UnitSphere ≃ₜ UnitSphere, ∀ p, h p = sphereFamily t p) ∧
      SatisfiesGDT sphereFamily ∧
      (∀ t : ℝ, t ≠ 0 →
        nonwanderingSet (sphereFamily t) = ({northPole, southPole} : Set UnitSphere) ∧
        periodicSet (sphereFamily t) = ({northPole, southPole} : Set UnitSphere)) ∧
      equatorPoint ∈ nonwanderingSet (sphereFamily 0) ∧
      (∃ V : Set UnitSphere, IsOpen V ∧ equatorPoint ∈ V ∧
        ∀ t : ℝ, periodicSet (sphereFamily t) ∩ V = ∅) ∧
      ¬ SatisfiesWeakClosingAt sphereFamily 0 ∧
      ¬ SatisfiesPointwiseClosingAt sphereFamily 0 equatorPoint ∧
      ¬ IsOmegaLSC sphereFamily 0) ∧
    -- Part 4: Converse (Pugh Baire-category argument): Persistent Closing implies GDT
    (∀ (X M : Type) [TopologicalSpace X] [BaireSpace X] [TopologicalSpace M]
      (B : ℕ → Set M) (_hB_open : ∀ n, IsOpen (B n))
      (_hB_basis : ∀ U : Set M, IsOpen U → ∀ x ∈ U, ∃ n, x ∈ B n ∧ B n ⊆ U)
      (eval : X → M → M),
      SatisfiesPersistentClosing eval → SatisfiesGDT eval) := by
  sorry

end OMA.S_mo_248586
