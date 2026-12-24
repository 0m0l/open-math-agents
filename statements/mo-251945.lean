import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.ContinuousMap.Basic

/-!
# What is the cup-product structure like on a hyperbolic 5-manifold?

Source: https://mathoverflow.net/questions/251945

We formalize the question of whether there exists a complete, connected, finite-volume
hyperbolic 5-manifold `X` admitting a torsion class in `H²(X; ℤ)` whose cup-product square
in `H⁴(X; ℤ)` is nonzero. Using the Killing-Hopf classification, such a manifold `X` is
realized as the quotient `ℍ⁵ / Γ` of 5-dimensional hyperbolic space in the hyperboloid model
by a subgroup `Γ` of the isometry group `O⁺(5, 1)` acting freely and properly discontinuously
with finite hyperbolic covolume, and `Hⁿ(X; ℤ)` with its cup product is defined by standard
integral singular cohomology.
-/

namespace OMA.S_mo_251945

/-- The standard Lorentzian bilinear form of signature `(5, 1)` on `ℝ⁶`,
`⟨x, y⟩ = -x₀ y₀ + x₁ y₁ + x₂ y₂ + x₃ y₃ + x₄ y₄ + x₅ y₅`. -/
def lorentzInner (x y : Fin 6 → ℝ) : ℝ :=
  -(x 0 * y 0) + ∑ i : Fin 5, x i.succ * y i.succ

/-- Five-dimensional hyperbolic space `ℍ⁵` in the upper-sheet hyperboloid model
`{x ∈ ℝ⁶ | ⟨x, x⟩ = -1 ∧ x₀ > 0}`. -/
def HyperbolicSpace5 : Type :=
  {x : Fin 6 → ℝ // lorentzInner x x = -1 ∧ 0 < x 0}

instance instTopologicalSpaceHyperbolicSpace5 : TopologicalSpace HyperbolicSpace5 :=
  instTopologicalSpaceSubtype

instance instMeasurableSpaceHyperbolicSpace5 : MeasurableSpace HyperbolicSpace5 :=
  Subtype.instMeasurableSpace

/-- A linear automorphism of `ℝ⁶` belongs to the orthochronous Lorentz group `O⁺(5, 1) = Isom(ℍ⁵)`
if it preserves `lorentzInner` and preserves the upper sheet of the hyperboloid (equivalently for
both `g` and `g⁻¹`). -/
def IsOrthochronousLorentz (g : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)) : Prop :=
  (∀ x y : Fin 6 → ℝ, lorentzInner (g x) (g y) = lorentzInner x y) ∧
    (∀ x : HyperbolicSpace5, 0 < g x.1 0) ∧
    (∀ x : HyperbolicSpace5, 0 < g.symm x.1 0)

/-- The full isometry group `O⁺(5, 1)` of 5-dimensional hyperbolic space `ℍ⁵`. -/
def OPlus51 : Type :=
  {g : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ) // IsOrthochronousLorentz g}

/-- The isometric action of `O⁺(5, 1)` on `ℍ⁵`. -/
def hypAct (g : OPlus51) (x : HyperbolicSpace5) : HyperbolicSpace5 :=
  ⟨g.1 x.1, ⟨(g.2.1 x.1 x.1).trans x.2.1, g.2.2.1 x⟩⟩

/-- The inverse in `O⁺(5, 1)`. -/
def oplusInv (g : OPlus51) : OPlus51 :=
  ⟨g.1.symm,
    ⟨fun x y =>
        (g.2.1 (g.1.symm x) (g.1.symm y)).symm.trans
          (congrArg₂ lorentzInner (g.1.apply_symm_apply x) (g.1.apply_symm_apply y)),
      g.2.2.2, g.2.2.1⟩⟩

instance instGroupOPlus51 : Group OPlus51 where
  one := ⟨LinearEquiv.refl ℝ (Fin 6 → ℝ), ⟨fun _ _ => rfl, fun x => x.2.2, fun x => x.2.2⟩⟩
  mul g h :=
    ⟨h.1.trans g.1,
      ⟨fun x y => (g.2.1 (h.1 x) (h.1 y)).trans (h.2.1 x y),
        fun x => g.2.2.1 (hypAct h x),
        fun x => h.2.2.2 (hypAct (oplusInv g) x)⟩⟩
  inv := oplusInv
  mul_assoc _ _ _ := Subtype.ext (LinearEquiv.ext fun _ => rfl)
  one_mul _ := Subtype.ext (LinearEquiv.ext fun _ => rfl)
  mul_one _ := Subtype.ext (LinearEquiv.ext fun _ => rfl)
  inv_mul_cancel g := Subtype.ext (LinearEquiv.ext g.1.symm_apply_apply)

/-- Global spatial-coordinate diffeomorphism `ℝ⁵ → ℍ⁵`, `v ↦ (√(1 + ‖v‖²), v)`. -/
noncomputable def hyperboloidChart (v : Fin 5 → ℝ) : HyperbolicSpace5 :=
  let s : ℝ := ∑ i : Fin 5, v i * v i
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have h1s : 0 < 1 + s := add_pos_of_pos_of_nonneg zero_lt_one hs
  ⟨Fin.cons (Real.sqrt (1 + s)) v,
    ⟨(congrArg (fun a => -a + s) (Real.mul_self_sqrt (le_of_lt h1s))).trans
        ((congrArg (· + s) (neg_add (1 : ℝ) s)).trans (neg_add_cancel_right (-1 : ℝ) s)),
      Real.sqrt_pos_of_pos h1s⟩⟩

/-- The Riemannian hyperbolic 5-volume measure on `ℍ⁵` (for the constant sectional curvature `-1`
metric induced by `lorentzInner`, with coordinate density `(1 + ‖v‖²)⁻¹/² dv` on `ℝ⁵`). -/
noncomputable def hypVolume : MeasureTheory.Measure HyperbolicSpace5 :=
  (MeasureTheory.volume.withDensity fun v : Fin 5 → ℝ =>
    ENNReal.ofReal (Real.sqrt (1 + ∑ i : Fin 5, v i * v i))⁻¹).map hyperboloidChart

/-- A subgroup `Γ ≤ O⁺(5, 1)` defines a complete, connected, finite-volume hyperbolic 5-manifold
`ℍ⁵ / Γ` if `Γ` acts freely and properly discontinuously on `ℍ⁵` and admits a measurable set
of finite hyperbolic 5-volume meeting every `Γ`-orbit. -/
structure IsFiniteVolumeHyperbolicLattice (Γ : Subgroup OPlus51) : Prop where
  acts_freely : ∀ g : OPlus51, g ∈ Γ → ∀ x : HyperbolicSpace5, hypAct g x = x → g = 1
  properly_discontinuous :
    ∀ K : Set HyperbolicSpace5, IsCompact K →
      {g : Γ | (hypAct g.1 '' K) ∩ K ≠ ∅}.Finite
  finite_covolume :
    ∃ F : Set HyperbolicSpace5, MeasurableSet F ∧
      (∀ x : HyperbolicSpace5, ∃ g ∈ Γ, hypAct g x ∈ F) ∧
      hypVolume F < ⊤

/-- The orbit equivalence relation of a subgroup `Γ ≤ O⁺(5, 1)` acting on `ℍ⁵`. -/
def hyperbolicOrbitSetoid (Γ : Subgroup OPlus51) : Setoid HyperbolicSpace5 where
  r x y := ∃ g ∈ Γ, hypAct g x = y
  iseqv :=
    { refl := fun _ => ⟨1, Γ.one_mem, Subtype.ext rfl⟩
      symm := fun ⟨g, hg, hxy⟩ =>
        ⟨g⁻¹, Γ.inv_mem hg,
          (congrArg (hypAct g⁻¹) hxy.symm).trans (Subtype.ext (g.1.symm_apply_apply _))⟩
      trans := fun ⟨g, hg, hxy⟩ ⟨h, hh, hyz⟩ =>
        ⟨h * g, Γ.mul_mem hh hg, (congrArg (hypAct h) hxy).trans hyz⟩ }

/-- The quotient space `X = ℍ⁵ / Γ`, equipped with the quotient topology. -/
def HyperbolicQuotient (Γ : Subgroup OPlus51) : Type :=
  Quotient (hyperbolicOrbitSetoid Γ)

instance instTopologicalSpaceHyperbolicQuotient (Γ : Subgroup OPlus51) :
    TopologicalSpace (HyperbolicQuotient Γ) :=
  instTopologicalSpaceQuotient

/-- The standard topological `n`-simplex
`Δⁿ = {t : Fin (n + 1) → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1}`. -/
abbrev StdSimplex (n : ℕ) : Type :=
  ↥(stdSimplex ℝ (Fin (n + 1)))

/-- Affine map `Δᵐ → Δⁿ` induced by a vertex map `f : Fin (m + 1) → Fin (n + 1)`. -/
def simplexMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    C(StdSimplex m, StdSimplex n) where
  toFun t :=
    ⟨fun j => ∑ k : Fin (m + 1), (if f k = j then (1 : ℝ) else 0) * t.1 k,
      ⟨fun j =>
          Finset.sum_nonneg fun k _ =>
            mul_nonneg
              (dite (f k = j) (fun h => (if_pos h).symm ▸ zero_le_one)
                (fun h => (if_neg h).symm ▸ le_rfl))
              (t.2.1 k),
        Finset.sum_comm.trans
          ((Finset.sum_congr rfl fun k _ =>
              (Finset.sum_mul Finset.univ (fun j => if f k = j then (1 : ℝ) else 0)
                (t.1 k)).symm.trans
                ((congrArg (· * t.1 k)
                    (Finset.sum_ite_eq Finset.univ (f k) fun _ => (1 : ℝ))).trans
                  ((congrArg (· * t.1 k) (if_pos (Finset.mem_univ (f k)))).trans
                    (one_mul (t.1 k))))).trans
            t.2.2)⟩⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_pi fun _ =>
        continuous_finsetSum Finset.univ fun k _ =>
          continuous_const.mul ((continuous_apply k).comp continuous_subtype_val))
      _

/-- The `i`-th face inclusion `dᵢ : Δⁿ → Δⁿ⁺¹` omitting vertex `i`. -/
def simplexFace {n : ℕ} (i : Fin (n + 2)) : C(StdSimplex n, StdSimplex (n + 1)) :=
  simplexMap i.succAbove

/-- The front `p`-face inclusion `Δ^p → Δ^{p + q}` onto vertices `0, …, p`. -/
def frontSimplex (p q : ℕ) : C(StdSimplex p, StdSimplex (p + q)) :=
  simplexMap fun k =>
    ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.add_le_add_right (Nat.le_add_right p q) 1)⟩

/-- The back `q`-face inclusion `Δ^q → Δ^{p + q}` onto vertices `p, …, p + q`. -/
def backSimplex (p q : ℕ) : C(StdSimplex q, StdSimplex (p + q)) :=
  simplexMap fun k => ⟨p + k.1, Nat.add_lt_add_left k.2 p⟩

/-- Singular `n`-simplices `Δⁿ → X` in a topological space `X`. -/
abbrev SingularSimplex (X : Type*) [TopologicalSpace X] (n : ℕ) : Type _ :=
  C(StdSimplex n, X)

/-- Integral singular `n`-cochains `Cⁿ(X; ℤ)`. -/
abbrev SingularCochain (X : Type*) [TopologicalSpace X] (n : ℕ) : Type _ :=
  SingularSimplex X n → ℤ

/-- The singular coboundary homomorphism `δⁿ : Cⁿ(X; ℤ) →+ Cⁿ⁺¹(X; ℤ)`,
`(δⁿ φ)(σ) = ∑_{i = 0}^{n + 1} (-1)ⁱ φ(σ ∘ dᵢ)`. -/
def singularCoboundary (X : Type*) [TopologicalSpace X] (n : ℕ) :
    SingularCochain X n →+ SingularCochain X (n + 1) where
  toFun φ σ := ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) * φ (σ.comp (simplexFace i))
  map_zero' := funext fun _ => Finset.sum_eq_zero fun _ _ => mul_zero _
  map_add' φ ψ :=
    funext fun σ =>
      (Finset.sum_congr rfl fun (i : Fin (n + 2)) _ =>
          mul_add ((-1 : ℤ) ^ (i : ℕ)) (φ (σ.comp (simplexFace i)))
            (ψ (σ.comp (simplexFace i)))).trans
        Finset.sum_add_distrib

/-- Integral singular `n`-cocycles `Zⁿ(X; ℤ) = ker δⁿ`. -/
def singularCocycles (X : Type*) [TopologicalSpace X] (n : ℕ) :
    AddSubgroup (SingularCochain X n) :=
  (singularCoboundary X n).ker

/-- Integral singular `n`-coboundaries `Bⁿ(X; ℤ)` (`0` for `n = 0`, `im δⁿ⁻¹` for `n ≥ 1`). -/
def singularCoboundaries (X : Type*) [TopologicalSpace X] :
    (n : ℕ) → AddSubgroup (SingularCochain X n)
  | 0 => ⊥
  | n + 1 => (singularCoboundary X n).range

/-- The `n`-th integral singular cohomology group `Hⁿ(X; ℤ) = Zⁿ(X; ℤ) / Bⁿ(X; ℤ)`. -/
def SingularCohomology (X : Type*) [TopologicalSpace X] (n : ℕ) : Type _ :=
  ↥(singularCocycles X n) ⧸
    (singularCoboundaries X n).comap (singularCocycles X n).subtype

instance instAddCommGroupSingularCohomology (X : Type*) [TopologicalSpace X] (n : ℕ) :
    AddCommGroup (SingularCohomology X n) :=
  QuotientAddGroup.Quotient.addCommGroup _

/-- The Alexander-Whitney cochain cup product `C^p(X; ℤ) → C^q(X; ℤ) → C^{p + q}(X; ℤ)`. -/
def cochainCup {X : Type*} [TopologicalSpace X] {p q : ℕ}
    (φ : SingularCochain X p) (ψ : SingularCochain X q) : SingularCochain X (p + q) :=
  fun σ => φ (σ.comp (frontSimplex p q)) * ψ (σ.comp (backSimplex p q))

/-- The relation `γ = α ⌣ β` in integral singular cohomology
`H^p(X; ℤ) × H^q(X; ℤ) → H^{p + q}(X; ℤ)`:
there exist representing cocycles `φ ∈ Z^p(X; ℤ)` of `α` and `ψ ∈ Z^q(X; ℤ)` of `β` whose
Alexander-Whitney cup product `φ ⌣ ψ ∈ Z^{p + q}(X; ℤ)` represents `γ`. (By the graded Leibniz rule
for `cochainCup`, such a class `γ` exists and is unique for every `α` and `β`.) -/
def IsCupProduct {X : Type*} [TopologicalSpace X] {p q : ℕ}
    (α : SingularCohomology X p) (β : SingularCohomology X q)
    (γ : SingularCohomology X (p + q)) : Prop :=
  ∃ (φ : singularCocycles X p) (ψ : singularCocycles X q) (η : singularCocycles X (p + q)),
    QuotientAddGroup.mk φ = α ∧ QuotientAddGroup.mk ψ = β ∧ QuotientAddGroup.mk η = γ ∧
      η.1 = cochainCup φ.1 ψ.1

/-- There exists a complete, connected, finite-volume hyperbolic 5-manifold `X = ℍ⁵ / Γ` and a
torsion class `α ∈ H²(X; ℤ)` whose cup-product square `α ⌣ α ∈ H⁴(X; ℤ)` is nonzero. -/
theorem main :
    ∃ Γ : Subgroup OPlus51,
      IsFiniteVolumeHyperbolicLattice Γ ∧
      ∃ (α : SingularCohomology (HyperbolicQuotient Γ) 2)
        (γ : SingularCohomology (HyperbolicQuotient Γ) 4),
        IsOfFinAddOrder α ∧ IsCupProduct α α γ ∧ γ ≠ 0 := by
  sorry

end OMA.S_mo_251945
