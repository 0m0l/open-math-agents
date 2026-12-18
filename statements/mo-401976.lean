import Mathlib

/-!
# A regular map from a Zariski open subset of CP^n to CP^m need not extend continuously
Source: https://mathoverflow.net/questions/401976
In the edit the asker asks: is it possible to extend every regular map `U ⊆ CP^n → CP^m`
(`U` Zariski open) to a continuous map `CP^n → CP^m`?  The answer is NO, for every `n ≥ 2` and
every `m ≥ 1`: the claim below produces a nonempty Zariski open `U ⊆ CP^n` and a map
`f : CP^n → CP^m` which is regular on `U` (locally given by tuples of homogeneous polynomials
of equal degree with no common zero at the point), such that no continuous `g : CP^n → CP^m`
agrees with `f` on `U`.
Here `CP k` is `Projectivization ℂ (Fin (k+1) → ℂ)` with the usual quotient topology.
-/

namespace OMA.S_mo_401976

/-- Complex projective `k`-space. -/
abbrev CP (k : ℕ) := Projectivization ℂ (Fin (k + 1) → ℂ)

/-- The classical topology on `CP k`: the quotient topology from the nonzero vectors. -/
noncomputable instance (k : ℕ) : TopologicalSpace (CP k) :=
  TopologicalSpace.coinduced (Projectivization.mk' ℂ : {v : Fin (k + 1) → ℂ // v ≠ 0} → CP k)
    inferInstance

/-- Zariski open subsets of `CP k`: the set of points where some member of a family of
homogeneous polynomials does not vanish. -/
def IsZariskiOpen {k : ℕ} (U : Set (CP k)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin (k + 1)) ℂ), (∀ P ∈ S, ∃ d, P.IsHomogeneous d) ∧
    ∀ (v : Fin (k + 1) → ℂ) (hv : v ≠ 0),
      Projectivization.mk ℂ v hv ∈ U ↔ ∃ P ∈ S, MvPolynomial.eval v P ≠ 0

/-- `f` is regular on `U`: near each point of `U` it is given, wherever the polynomials do not
all vanish, by a tuple of homogeneous polynomials of a common degree not all vanishing at the
point. -/
def IsRegularOn {n m : ℕ} (U : Set (CP n)) (f : CP n → CP m) : Prop :=
  ∀ p ∈ U, ∃ (d : ℕ) (F : Fin (m + 1) → MvPolynomial (Fin (n + 1)) ℂ),
    (∀ i, (F i).IsHomogeneous d) ∧
    (∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv = p →
      (fun i => MvPolynomial.eval v (F i)) ≠ 0) ∧
    ∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv ∈ U →
      ∀ hF : (fun i => MvPolynomial.eval v (F i)) ≠ 0,
        f (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ _ hF

theorem main : ∀ n m : ℕ, ∃ (U : Set (CP (n + 2))) (f : CP (n + 2) → CP (m + 1)),
    IsZariskiOpen U ∧ U.Nonempty ∧ IsRegularOn U f ∧
    ¬ ∃ g : CP (n + 2) → CP (m + 1), Continuous g ∧ ∀ p ∈ U, g p = f p := by
  sorry

end OMA.S_mo_401976
