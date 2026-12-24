import Mathlib

/-!
# The two descriptions of complex points on the open modular curve

Source: https://mathoverflow.net/questions/150180

For every positive integer N, the isomorphism classes of pairs (E, C), where E is
a complex elliptic curve and C is a cyclic subgroup of order N, correspond to
the isomorphism classes of cyclic isogenies E → E' of degree N. The maps are
f ↦ (E, ker f) and (E, C) ↦ (E → E/C). Isomorphisms of isogenies preserve the
order of source and target and commute with the isogeny.

We use the analytic lattice presentation E = ℂ/Λ from the question.
A lattice is a discrete additive subgroup of ℂ that spans ℂ over ℝ.
An isogeny in this presentation is induced by multiplication by a nonzero
complex number, and its degree is the size of its kernel. The period lattice
of E/C is the inverse image of C under ℂ → ℂ/Λ. The question concerns complex
points of the modular curve. The comparison of fields of definition and the
request for references do not enter the claim.
-/

namespace OMA.S_mo_150180

structure PeriodLattice where
  periods : AddSubgroup ℂ
  discrete : DiscreteTopology periods
  spans : Submodule.span ℝ (periods : Set ℂ) = ⊤

abbrev Point (L : PeriodLattice) := ℂ ⧸ L.periods

def scale (a : ℂˣ) : ℂ →+ ℂ where
  toFun z := (a : ℂ) * z
  map_zero' := mul_zero _
  map_add' := mul_add _

def pointMap {L M : PeriodLattice} (a : ℂˣ)
    (h : L.periods ≤ M.periods.comap (scale a)) : Point L →+ Point M :=
  QuotientAddGroup.map L.periods M.periods (scale a) h

structure Enhanced (N : ℕ) where
  curve : PeriodLattice
  level : AddSubgroup (Point curve)
  cyclic : IsAddCyclic level
  order : Nat.card level = N

structure CyclicIsogeny (N : ℕ) where
  source : PeriodLattice
  target : PeriodLattice
  scalar : ℂˣ
  maps_periods : source.periods ≤ target.periods.comap (scale scalar)
  cyclic : IsAddCyclic (pointMap scalar maps_periods).ker
  degree : Nat.card (pointMap scalar maps_periods).ker = N

def CyclicIsogeny.enhanced {N : ℕ} (f : CyclicIsogeny N) : Enhanced N where
  curve := f.source
  level := (pointMap f.scalar f.maps_periods).ker
  cyclic := f.cyclic
  order := f.degree

def Enhanced.liftedPeriods {N : ℕ} (x : Enhanced N) : AddSubgroup ℂ :=
  x.level.comap (QuotientAddGroup.mk' x.curve.periods)

def ScalesTo (a : ℂˣ) (L M : AddSubgroup ℂ) : Prop :=
  ∀ z, scale a z ∈ M ↔ z ∈ L

def EnhancedIso {N : ℕ} (x y : Enhanced N) : Prop :=
  ∃ a : ℂˣ, ScalesTo a x.curve.periods y.curve.periods ∧
    ScalesTo a x.liftedPeriods y.liftedPeriods

def IsogenyIso {N : ℕ} (f g : CyclicIsogeny N) : Prop :=
  ∃ a b : ℂˣ, ScalesTo a f.source.periods g.source.periods ∧
    ScalesTo b f.target.periods g.target.periods ∧ b * f.scalar = g.scalar * a

theorem main : ∀ N : ℕ, 0 < N →
    ∃ e : Quot (@IsogenyIso N) ≃ Quot (@EnhancedIso N),
      (∀ f, e (Quot.mk _ f) = Quot.mk _ f.enhanced) ∧
      (∀ x : Enhanced N, ∃ f : CyclicIsogeny N,
        f.source = x.curve ∧ f.scalar = 1 ∧ f.target.periods = x.liftedPeriods ∧
          e.symm (Quot.mk _ x) = Quot.mk _ f) := by sorry

end OMA.S_mo_150180
