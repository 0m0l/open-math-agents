import Mathlib.Data.Real.Basic

namespace OMA.S_mo_270151

universe u v

/-!
# Problem mo-270151: On the Relation Between Lipschitz Free-Spaces

We formalize pointed metric spaces, the space `Lip_0(X)` of base-point-preserving
Lipschitz real-valued functions, the Lipschitz free space `F(X)` of finitely supported
molecules equipped with the Kantorovich-Rubinstein norm bound, and the exact structural
relations between `F(X_1 ×_∞ X_2)`, `F(X_1)`, and `F(X_2)` for the max-product metric:

1. Metric axioms for the max-distance on `X_1 × X_2`, exact Kantorovich-Rubinstein
   isometry `‖δ(x) - δ(y)‖_{F(X)} = d(x, y)`, and functorial pushforward contraction.
2. Canonical 1-complemented isometric embeddings of `F(X_1)` and `F(X_2)` into
   `F(X_1 ×_∞ X_2)` via the axis inclusions and coordinate retractions.
3. Exact 2-isomorphic direct-sum embedding `J(μ_1, μ_2) = (ι_1)_*(μ_1) + (ι_2)_*(μ_2)`
   with sharp constants `1/2` and `1` (attained on the 2-point space `{0, 1}`).
4. Quantitative separation of off-axis molecules: for any `x_1 ∈ X_1, x_2 ∈ X_2`,
   `δ(x_1, x_2)` lies at Kantorovich-Rubinstein distance at least
   `min(d_1(x_1, 0_1), d_2(x_2, 0_2))` from the entire sum `(ι_1)_*(F(X_1)) + (ι_2)_*(F(X_2))`.
-/

/-- A pointed metric space `(X, d, base)`. -/
structure PointedMetric (X : Type u) where
  base : X
  dist : X → X → ℝ
  dist_nonneg : ∀ x y : X, 0 ≤ dist x y
  dist_self : ∀ x : X, dist x x = 0
  eq_of_dist_zero : ∀ x y : X, dist x y = 0 → x = y
  dist_symm : ∀ x y : X, dist x y = dist y x
  dist_triangle : ∀ x y z : X, dist x z ≤ dist x y + dist y z

/-- Product pointed metric space `X₁ ×_∞ X₂` with the max-distance. -/
noncomputable def prodMaxMetric {X₁ : Type u} {X₂ : Type v}
    (M₁ : PointedMetric X₁) (M₂ : PointedMetric X₂) : PointedMetric (X₁ × X₂) where
  base := (M₁.base, M₂.base)
  dist p q := max (M₁.dist p.1 q.1) (M₂.dist p.2 q.2)
  dist_nonneg p q := le_trans (M₁.dist_nonneg p.1 q.1) (le_max_left _ _)
  dist_self p := by simp [M₁.dist_self, M₂.dist_self]
  eq_of_dist_zero p q h := by
    have h1 : M₁.dist p.1 q.1 ≤ 0 := le_trans (le_max_left _ _) (le_of_eq h)
    have h2 : M₂.dist p.2 q.2 ≤ 0 := le_trans (le_max_right _ _) (le_of_eq h)
    have heq1 : p.1 = q.1 := M₁.eq_of_dist_zero p.1 q.1 (le_antisymm h1 (M₁.dist_nonneg p.1 q.1))
    have heq2 : p.2 = q.2 := M₂.eq_of_dist_zero p.2 q.2 (le_antisymm h2 (M₂.dist_nonneg p.2 q.2))
    exact Prod.ext heq1 heq2
  dist_symm p q := by rw [M₁.dist_symm, M₂.dist_symm]
  dist_triangle p q r := by
    refine max_le ?_ ?_
    · exact le_trans (M₁.dist_triangle p.1 q.1 r.1) (add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact le_trans (M₂.dist_triangle p.2 q.2 r.2) (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- A function `f : X → ℝ` is in the unit ball of `Lip_0(X)` if `f(base) = 0` and
    `|f(x) - f(y)| ≤ d(x, y)` for all `x, y ∈ X`. -/
def IsLip0Unit {X : Type u} (M : PointedMetric X) (f : X → ℝ) : Prop :=
  f M.base = 0 ∧ ∀ x y : X, |f x - f y| ≤ M.dist x y

/-- A finitely supported formal `ℝ`-linear combination (molecule) in the Lipschitz free space `F(X)`. -/
abbrev Molecule (X : Type u) : Type u := List (ℝ × X)

/-- Canonical pairing `⟨f, μ⟩ = ∑ c_i f(x_i)` between `Lip_0(X)` and `F(X)`. -/
def evalMol {X : Type u} (f : X → ℝ) : Molecule X → ℝ
  | [] => 0
  | (c, x) :: tl => c * f x + evalMol f tl

/-- Addition of molecules in `F(X)`. -/
def addMol {X : Type u} (μ ν : Molecule X) : Molecule X := μ ++ ν

/-- Negation of a molecule in `F(X)`. -/
def negMol {X : Type u} (μ : Molecule X) : Molecule X := μ.map (fun p => (-p.1, p.2))

/-- Functorial pushforward `T_* : F(X) → F(Y)` induced by a map `T : X → Y`. -/
def pushMol {X : Type u} {Y : Type v} (T : X → Y) (μ : Molecule X) : Molecule Y :=
  μ.map (fun p => (p.1, T p.2))

/-- Kantorovich-Rubinstein norm upper bound: `‖μ‖_{F(X)} ≤ K`. -/
def KRBound {X : Type u} (M : PointedMetric X) (μ : Molecule X) (K : ℝ) : Prop :=
  ∀ f : X → ℝ, IsLip0Unit M f → |evalMol f μ| ≤ K

/-- Exact Kantorovich-Rubinstein norm: `‖μ‖_{F(X)} = K`. -/
def IsExactKRNorm {X : Type u} (M : PointedMetric X) (μ : Molecule X) (K : ℝ) : Prop :=
  KRBound M μ K ∧ ∀ K' : ℝ, KRBound M μ K' → K ≤ K'

/-- Canonical axis inclusions and coordinate projections for `X₁ ×_∞ X₂`. -/
def incl₁ {X₁ : Type u} {X₂ : Type v} (M₂ : PointedMetric X₂) (x₁ : X₁) : X₁ × X₂ :=
  (x₁, M₂.base)

def incl₂ {X₁ : Type u} {X₂ : Type v} (M₁ : PointedMetric X₁) (x₂ : X₂) : X₁ × X₂ :=
  (M₁.base, x₂)

/-- The 2-point pointed metric space `{false, true}` with `base = false` and `d(false, true) = 1`. -/
def twoPointMetric : PointedMetric Bool where
  base := false
  dist a b := if a = b then 0 else 1
  dist_nonneg a b := by cases a <;> cases b <;> norm_num
  dist_self a := by simp
  eq_of_dist_zero a b h := by cases a <;> cases b <;> simp_all
  dist_symm a b := by cases a <;> cases b <;> simp
  dist_triangle a b c := by cases a <;> cases b <;> cases c <;> norm_num

theorem main :
    -- Part 1: Exact KR isometry of δ(x) - δ(y) and functorial pushforward contraction
    (∀ (X : Type u) (M : PointedMetric X) (x y : X),
      IsExactKRNorm M [(1, x), (-1, y)] (M.dist x y)) ∧
    (∀ (X : Type u) (Y : Type v) (MX : PointedMetric X) (MY : PointedMetric Y)
      (T : X → Y) (C : ℝ),
      0 ≤ C → T MX.base = MY.base →
      (∀ x₁ x₂ : X, MY.dist (T x₁) (T x₂) ≤ C * MX.dist x₁ x₂) →
      ∀ (μ : Molecule X) (K : ℝ), KRBound MX μ K → KRBound MY (pushMol T μ) (C * K)) ∧
    -- Part 2: Canonical 1-complemented isometric embeddings of F(X₁) and F(X₂) into F(X₁ ×_∞ X₂)
    (∀ (X₁ : Type u) (X₂ : Type v) (M₁ : PointedMetric X₁) (M₂ : PointedMetric X₂),
      let M := prodMaxMetric M₁ M₂
      (∀ (μ₁ : Molecule X₁) (K : ℝ),
        KRBound M₁ μ₁ K ↔ KRBound M (pushMol (incl₁ M₂) μ₁) K) ∧
      (∀ (μ₂ : Molecule X₂) (K : ℝ),
        KRBound M₂ μ₂ K ↔ KRBound M (pushMol (incl₂ M₁) μ₂) K) ∧
      (∀ μ : Molecule (X₁ × X₂),
        pushMol (incl₁ M₂) (pushMol Prod.fst (pushMol (incl₁ M₂) (pushMol Prod.fst μ))) =
          pushMol (incl₁ M₂) (pushMol Prod.fst μ)) ∧
      (∀ (μ : Molecule (X₁ × X₂)) (K : ℝ),
        KRBound M μ K → KRBound M (pushMol (incl₁ M₂) (pushMol Prod.fst μ)) K) ∧
      (∀ (μ : Molecule (X₁ × X₂)) (K : ℝ),
        KRBound M μ K → KRBound M (pushMol (incl₂ M₁) (pushMol Prod.snd μ)) K)) ∧
    -- Part 3: Sharp 2-isomorphic direct-sum embedding J(μ₁, μ₂) = (ι₁)_* μ₁ + (ι₂)_* μ₂
    (∀ (X₁ : Type u) (X₂ : Type v) (M₁ : PointedMetric X₁) (M₂ : PointedMetric X₂)
      (μ₁ : Molecule X₁) (μ₂ : Molecule X₂) (K₁ K₂ : ℝ),
      let M := prodMaxMetric M₁ M₂
      let J := addMol (pushMol (incl₁ M₂) μ₁) (pushMol (incl₂ M₁) μ₂)
      (KRBound M₁ μ₁ K₁ → KRBound M₂ μ₂ K₂ → KRBound M J (K₁ + K₂)) ∧
      (∀ K : ℝ, KRBound M J K →
        ∀ (f₁ : X₁ → ℝ) (f₂ : X₂ → ℝ),
          IsLip0Unit M₁ f₁ → IsLip0Unit M₂ f₂ →
          (|evalMol f₁ μ₁| + |evalMol f₂ μ₂|) / 2 ≤ K)) ∧
    (let M := prodMaxMetric twoPointMetric twoPointMetric
     IsExactKRNorm M
       (addMol (pushMol (incl₁ twoPointMetric) [(1, true)])
               (pushMol (incl₂ twoPointMetric) [(-1, true)])) 1 ∧
     IsExactKRNorm M
       (addMol (pushMol (incl₁ twoPointMetric) [(1, true)])
               (pushMol (incl₂ twoPointMetric) [(1, true)])) 2) ∧
    -- Part 4: Quantitative off-axis separation from (ι₁)_*(F(X₁)) + (ι₂)_*(F(X₂))
    (∀ (X₁ : Type u) (X₂ : Type v) (M₁ : PointedMetric X₁) (M₂ : PointedMetric X₂)
      (x₁ : X₁) (x₂ : X₂) (μ₁ : Molecule X₁) (μ₂ : Molecule X₂) (K : ℝ),
      let M := prodMaxMetric M₁ M₂
      let sumAxis := addMol (pushMol (incl₁ M₂) μ₁) (pushMol (incl₂ M₁) μ₂)
      KRBound M (addMol [(1, (x₁, x₂))] (negMol sumAxis)) K →
      min (M₁.dist x₁ M₁.base) (M₂.dist x₂ M₂.base) ≤ K) := by
  sorry

end OMA.S_mo_270151
