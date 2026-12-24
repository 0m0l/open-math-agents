import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

universe u

namespace OMA.S_mo_461210

open MeasureTheory
open scoped BoundedContinuousFunction ENNReal ZeroAtInfty

/-- Predicate that `act : X → A → X` makes a complex Banach space `X` a contractive right Banach
module over a complex Banach algebra `A`. -/
def IsRightBanachModule {A X : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (act : X → A → X) : Prop :=
  (∀ x y a, act (x + y) a = act x a + act y a) ∧
  (∀ x a b, act x (a + b) = act x a + act x b) ∧
  (∀ (c : ℂ) x a, act (c • x) a = c • act x a) ∧
  (∀ (c : ℂ) x a, act x (c • a) = c • act x a) ∧
  (∀ x a b, act x (a * b) = act (act x a) b) ∧
  (∀ x a, ‖act x a‖ ≤ ‖x‖ * ‖a‖)

/-- A continuous linear operator `ξ : X →L[ℂ] Y` is a morphism of right Banach `A`-modules if it
intertwines the right `A`-actions. -/
def IsRightModuleMorphism {A X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (actX : X → A → X) (actY : Y → A → Y)
    (ξ : X →L[ℂ] Y) : Prop :=
  ∀ x a, ξ (actX x a) = actY (ξ x) a

/-- Projective cross-norm on the algebraic tensor product `X ⊗[ℂ] F`. -/
noncomputable def projCrossNorm (X F : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (t : TensorProduct ℂ X F) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (x : Fin n → X) (z : Fin n → F),
    t = ∑ i, TensorProduct.tmul ℂ (x i) (z i) ∧ r = ∑ i, ‖x i‖ * ‖z i‖}

/-- The `A`-balancing subspace of `X ⊗[ℂ] F`, spanned by `(x · a) ⊗ z - x ⊗ (a · z)`. -/
def balancingSubmodule {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F) :
    Submodule ℂ (TensorProduct ℂ X F) :=
  Submodule.span ℂ {t | ∃ (x : X) (a : A) (z : F),
    t = TensorProduct.tmul ℂ (actX x a) z - TensorProduct.tmul ℂ x (actF a z)}

/-- The `A`-module projective tensor seminorm on `X ⊗[ℂ] F`. -/
noncomputable def modProjTensorNorm {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F)
    (t : TensorProduct ℂ X F) : ℝ :=
  sInf {r : ℝ | ∃ b ∈ balancingSubmodule actX actF, r = projCrossNorm X F (t - b)}

/-- Characterization of the completed Banach module projective tensor product `X ⊗̂_A F`. -/
def IsModuleProjectiveTensor {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F)
    (T : Type u) [NormedAddCommGroup T] [NormedSpace ℂ T]
    (ι : TensorProduct ℂ X F →ₗ[ℂ] T) : Prop :=
  CompleteSpace T ∧ DenseRange ι ∧ ∀ t, ‖ι t‖ = modProjTensorNorm actX actF t

/-- Strict flatness of a left Banach `A`-module `(F, actF)`: for every isometric morphism
`ξ : X → Y` of right Banach `A`-modules, the induced continuous linear operator
`ξ ⊗̂_A 1_F : X ⊗̂_A F → Y ⊗̂_A F` is bounded below. -/
def IsStrictlyFlat {A F : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actF : A → F → F) : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (actX : X → A → X), IsRightBanachModule actX →
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (actY : Y → A → Y), IsRightBanachModule actY →
  ∀ (ξ : X →L[ℂ] Y), IsRightModuleMorphism actX actY ξ → Isometry ξ →
  ∀ (TX : Type u) [NormedAddCommGroup TX] [NormedSpace ℂ TX]
    (ιX : TensorProduct ℂ X F →ₗ[ℂ] TX), IsModuleProjectiveTensor actX actF TX ιX →
  ∀ (TY : Type u) [NormedAddCommGroup TY] [NormedSpace ℂ TY]
    (ιY : TensorProduct ℂ Y F →ₗ[ℂ] TY), IsModuleProjectiveTensor actY actF TY ιY →
  ∃ (op : TX →L[ℂ] TY) (c : ℝ),
    (∀ x z, op (ιX (TensorProduct.tmul ℂ x z)) = ιY (TensorProduct.tmul ℂ (ξ x) z)) ∧
    0 < c ∧ ∀ u : TX, c * ‖u‖ ≤ ‖op u‖

/-- Canonical pointwise left Banach `C₀(S, ℂ)`-module action on `L_∞(S, μ) = Lp ℂ ∞ μ`. -/
noncomputable def c0LinftyAction {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] (μ : Measure S) (f : C₀(S, ℂ)) (g : Lp ℂ ∞ μ) : Lp ℂ ∞ μ :=
  (BoundedContinuousFunction.memLp_top (μ := μ) f.toBCF).toLp f.toBCF • g

/-- Local essential multiplicity at least `n` of `μ` at `s ∈ S`. -/
def HasMultiplicityAtLeast {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    (μ : Measure S) (s : S) (n : ℕ) : Prop :=
  ∃ E : Fin n → Set S,
    (∀ j, MeasurableSet (E j)) ∧
    Pairwise (fun i j => Disjoint (E i) (E j)) ∧
    ∀ j (U : Set S), IsOpen U → s ∈ U → 0 < μ (E j ∩ U)

/-- Local essential multiplicity `m_μ(s) ∈ ℕ∞` of `μ` at `s ∈ S`. -/
noncomputable def essentialMultiplicity {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    (μ : Measure S) (s : S) : ℕ∞ :=
  sSup {m : ℕ∞ | ∃ n : ℕ, m = n ∧ HasMultiplicityAtLeast μ s n}

/-- Essential multiplicity at least `n` of `μ` at infinity. -/
def HasInftyMultiplicityAtLeast {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    (μ : Measure S) (n : ℕ) : Prop :=
  ∃ E : Fin n → Set S,
    (∀ j, MeasurableSet (E j)) ∧
    Pairwise (fun i j => Disjoint (E i) (E j)) ∧
    ∀ j (L : Set S), IsCompact L → 0 < μ (E j \ L)

/-- Essential multiplicity `m_μ(∞) ∈ ℕ∞` of `μ` at infinity. -/
noncomputable def essentialMultiplicityAtInfty {S : Type u} [TopologicalSpace S]
    [MeasurableSpace S] (μ : Measure S) : ℕ∞ :=
  sSup {m : ℕ∞ | ∃ n : ℕ, m = n ∧ HasInftyMultiplicityAtLeast μ n}

/-- Characterization of strict flatness of the left Banach `C_0(S)`-module `L_∞(S, μ)` for a
locally compact Hausdorff space `S` and a finite regular Borel measure `μ` on `S`. -/
theorem main :
    ∀ {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
      [MeasurableSpace S] [BorelSpace S] (μ : Measure S) [IsFiniteMeasure μ] [μ.Regular],
      IsStrictlyFlat (c0LinftyAction μ) ↔
        (∀ s : S, essentialMultiplicity μ s < ⊤) ∧ essentialMultiplicityAtInfty μ < ⊤ := by
  sorry

end OMA.S_mo_461210
