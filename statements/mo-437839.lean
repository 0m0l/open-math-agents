import Mathlib

namespace OMA.S_mo_437839

open CategoryTheory AlgebraicTopology
open scoped unitInterval

abbrev Sphere (n : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

noncomputable def sphereBasepoint (n : ℕ) : Sphere n :=
  ⟨EuclideanSpace.single 0 1, by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩

noncomputable def HasDegree {n : ℕ} (f : C(Sphere n, Sphere n)) (d : ℕ) : Prop :=
  let H := (singularHomologyFunctor (ModuleCat ℤ) n).obj (ModuleCat.of ℤ ℤ)
  let collapse := TopCat.ofHom (ContinuousMap.const (Sphere n) (PUnit.unit : PUnit.{1}))
  ∀ z : H.obj (TopCat.of (Sphere n)),
    (H.map collapse).hom z = 0 →
    (H.map (TopCat.ofHom f)).hom z = (d : ℤ) • z

def inCollapsedSubset {X : Type*} (x₀ : X) (p : X × I) : Prop :=
  p.1 = x₀ ∨ p.2 = 0 ∨ p.2 = 1

def suspensionSetoid {X : Type*} (x₀ : X) : Setoid (X × I) where
  r p q := p = q ∨ (inCollapsedSubset x₀ p ∧ inCollapsedSubset x₀ q)
  iseqv := by
    refine ⟨fun p => Or.inl rfl, ?_, ?_⟩
    · rintro p q (rfl | ⟨hp, hq⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hq, hp⟩
    · rintro p q r (rfl | ⟨hp, hq⟩) hqr
      · exact hqr
      · rcases hqr with rfl | ⟨_, hr⟩
        · exact Or.inr ⟨hp, hq⟩
        · exact Or.inr ⟨hp, hr⟩

abbrev Suspension {X : Type*} (x₀ : X) := Quotient (suspensionSetoid x₀)

def suspensionBasepoint {X : Type*} (x₀ : X) : Suspension x₀ :=
  Quotient.mk (suspensionSetoid x₀) (x₀, 0)

def suspensionMap {X : Type*} [TopologicalSpace X] {x₀ : X}
    (f : C(X, X)) (hf : f x₀ = x₀) : C(Suspension x₀, Suspension x₀) := by
  let productMap : X × I → X × I := fun p => (f p.1, p.2)
  have mapsCollapsed (p : X × I) (hp : inCollapsedSubset x₀ p) :
      inCollapsedSubset x₀ (productMap p) :=
    hp.imp (fun h => (congrArg f h).trans hf) id
  have respects (p q : X × I) (h : (suspensionSetoid x₀).r p q) :
      (suspensionSetoid x₀).r (productMap p) (productMap q) := by
    rcases h with rfl | ⟨hp, hq⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨mapsCollapsed p hp, mapsCollapsed q hq⟩
  exact ⟨Quot.map productMap respects,
    continuous_quot_map respects ((f.continuous.comp continuous_fst).prodMk continuous_snd)⟩

def loopMap {X : Type*} [TopologicalSpace X] {x₀ : X}
    (f : C(X, X)) (hf : f x₀ = x₀) : C(Path x₀ x₀, Path x₀ x₀) where
  toFun γ := (γ.map f.continuous).cast hf.symm hf.symm
  continuous_toFun := Path.continuous_uncurry_iff.mp <| f.continuous.comp continuous_eval

def loopedSuspension {X : Type*} [TopologicalSpace X] {x₀ : X}
    (f : C(X, X)) (hf : f x₀ = x₀) :
    C(Path (suspensionBasepoint x₀) (suspensionBasepoint x₀),
      Path (suspensionBasepoint x₀) (suspensionBasepoint x₀)) :=
  loopMap (suspensionMap f hf) (by
    change Quotient.mk (suspensionSetoid x₀) (f x₀, (0 : I)) =
      Quotient.mk (suspensionSetoid x₀) (x₀, (0 : I))
    rw [hf])

noncomputable def loopPower {X : Type*} [TopologicalSpace X] {x₀ : X}
    (γ : Path x₀ x₀) : ℕ → Path x₀ x₀
  | 0 => Path.refl x₀
  | 1 => γ
  | d + 2 => (loopPower γ (d + 1)).trans γ

noncomputable def loopPowerMap {X : Type*} [TopologicalSpace X] (x₀ : X) (d : ℕ) :
    C(Path x₀ x₀, Path x₀ x₀) where
  toFun γ := loopPower γ d
  continuous_toFun := by
    induction d with
    | zero => simpa only [loopPower] using
        (continuous_const : Continuous fun _ : Path x₀ x₀ => Path.refl x₀)
    | succ d ih =>
      cases d with
      | zero => simpa only [loopPower] using
          (continuous_id' : Continuous fun γ : Path x₀ x₀ => γ)
      | succ d => simpa only [loopPower, Function.comp_def] using
          Path.continuous_trans.comp (ih.prodMk continuous_id')

/--
Jacob, Loop-suspension of degree d map of sphere.
https://mathoverflow.net/questions/437839

For a based self-map of the n-sphere of degree d ≥ 1, is its looped suspension
homotopic to the map that traverses each input loop d times?

The opening sentence specifies a basepoint-preserving map of degree d ≥ 1.
Use the Euclidean unit n-sphere with first coordinate vector as basepoint.
Degree means multiplication by d on integral reduced homology in degree n,
expressed as the kernel of the homology map to a point. This includes S⁰.
The vertical arrows Sⁿ → ΩΣSⁿ are read as the usual suspension–loop unit,
so Σ is the reduced suspension, collapsing both ends and the basepoint line
of the cylinder to the suspension basepoint. For the loop product in the
definition of g, use left-associated path concatenation on the unit interval.
The loop space has the compact-open topology. Read homotopic in the first
question as ordinary homotopy of continuous maps.

Not stated here: the weaker question about homotopy commutativity after
precomposition with the suspension–loop unit, since the first question
asks for homotopy on the whole loop space.

For n = 1, the numerical control compares the multipliers on the adjoint Hopf
class given in Tyrone’s comment. At d = 1, 2, 3, the looped suspension gives
1, 4, 9 and the power map gives 1, 2, 3, respectively.
https://mathoverflow.net/questions/437839#comment-1128919
-/
theorem main :
    ∀ (n d : ℕ), 1 ≤ d → ∀ (f : C(Sphere n, Sphere n))
      (hf : f (sphereBasepoint n) = sphereBasepoint n), HasDegree f d →
      (loopedSuspension f hf).Homotopic (loopPowerMap (suspensionBasepoint (sphereBasepoint n)) d) := by
  sorry

end OMA.S_mo_437839
