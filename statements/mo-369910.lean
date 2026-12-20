import Mathlib.Analysis.Complex.Circle

/-!
# A uniform component bound for integral surgery descriptions of lens spaces

Marc Kegel, MathOverflow 369910
https://mathoverflow.net/questions/369910

Use the cyclic quotient of the unit sphere in ℂ² for L(p,q), with weights
1 and q. A link is described by disjoint open solid-torus charts around its
components. The exterior is obtained by deleting the open unit disk in each
fiber. A homeomorphism of the two exteriors identifies the boundaries.

An integral filling sends the new meridian to a slope of longitudinal
coefficient one, up to orientation. In circle coordinates on the original
boundary torus, a representative is (z, z ^ a) for an integer a. The charts
can be chosen to parametrize such a meridian. The longitude of the chart
may differ from the preferred longitude by an integral meridian twist.

Formalized by Codex for Alienchisel.
-/

namespace OMA.S_mo_369910

abbrev Sphere3 := {z : ℂ × ℂ // Complex.normSq z.1 + Complex.normSq z.2 = 1}

noncomputable def rotation (p : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / p)

/-- Two points are identified if they lie in the same orbit of the cyclic
action with weights 1 and q. -/
def lensRel (p : ℕ) (q : ℤ) (x y : Sphere3) : Prop :=
  ∃ k : ℤ, y.1.1 = rotation p k * x.1.1 ∧ y.1.2 = rotation p (q * k) * x.1.2

def LensSpace (p : ℕ) (q : ℤ) := Quot (lensRel p q)

noncomputable instance (p : ℕ) (q : ℤ) : TopologicalSpace (LensSpace p q) :=
  TopologicalSpace.coinduced (Quot.mk (lensRel p q)) inferInstance

abbrev Tube := Circle × ℂ

/-- Open tube charts provide collars on both sides of their unit boundaries. -/
structure Tubes (n : ℕ) (X : Type) [TopologicalSpace X] where
  chart : Fin n → Tube → X
  embedding : ∀ i, Topology.IsOpenEmbedding (chart i)
  disjoint : ∀ i j, i ≠ j → Disjoint (Set.range (chart i)) (Set.range (chart j))

def exterior {n : ℕ} {X : Type} [TopologicalSpace X] (t : Tubes n X) : Set X :=
  {x | ¬ ∃ (i : Fin n) (u : Tube), ‖u.2‖ < 1 ∧ t.chart i u = x}

def boundaryPoint {n : ℕ} {X : Type} [TopologicalSpace X]
    (t : Tubes n X) (i : Fin n) (longitude meridian : Circle) : ↥(exterior t) :=
  ⟨t.chart i (longitude, (meridian : ℂ)), by
    rintro ⟨j, u, hu, he⟩
    by_cases hji : j = i
    · subst j
      have h := (t.embedding i).injective he
      have hnorm : ‖u.2‖ = 1 := by rw [congrArg Prod.snd h, Circle.norm_coe]
      exact (lt_irrefl 1) (hnorm ▸ hu)
    · exact Set.disjoint_left.mp (t.disjoint j i hji) ⟨u, he⟩
        ⟨(longitude, (meridian : ℂ)), rfl⟩⟩

/-- An exterior homeomorphism carries each meridian of the filling tubes to
a slope of the form (1,a) on the corresponding original boundary torus. -/
def IntegralSurgery (n : ℕ) (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (t : Tubes n Sphere3) (s : Tubes n X)
    (e : ↥(exterior s) ≃ₜ ↥(exterior t))
    (perm : Equiv.Perm (Fin n)) (framing : Fin n → ℤ),
    ∀ (i : Fin n) (z : Circle),
      e (boundaryPoint s i 1 z) = boundaryPoint t (perm i) z (z ^ framing i)

theorem main : ∃ bound : ℕ, ∀ (p : ℕ) (q : ℤ), 0 < p → p.Coprime q.natAbs →
    ∃ n ≤ bound, IntegralSurgery n (LensSpace p q) := by
  sorry

end OMA.S_mo_369910
