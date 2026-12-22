import Mathlib

/-!
Source: https://mathoverflow.net/questions/107748
Credit: @kent234535
-/

namespace OMA.S_mo_107748

abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

noncomputable def lorentzDot {n : ℕ} (u v : Euc (n + 1)) : ℝ :=
  -(u 0 * v 0) + ∑ i : Fin n, u i.succ * v i.succ

def SphereModel (n : ℕ) : Set (Euc (n + 1)) :=
  {x | ‖x‖ = 1}

def HyperbolicModel (n : ℕ) : Set (Euc (n + 1)) :=
  {x | 0 < x 0 ∧ lorentzDot x x = -1}

noncomputable def geodesicR {n : ℕ} (p q : Euc n) (t : ℝ) : Euc n :=
  (1 - t) • p + t • q

noncomputable def radialR {n : ℕ} (p q : Euc n) : Euc n :=
  (1 / ‖q - p‖) • (q - p)

noncomputable def geodesicS {n : ℕ} (p q : SphereModel n) (t : ℝ) : Euc (n + 1) :=
  if (p : Euc (n + 1)) = q then p.1 else
    let θ := Real.arccos (@inner ℝ (Euc (n + 1)) _ p.1 q.1)
    (Real.sin ((1 - t) * θ) / Real.sin θ) • p.1 +
      (Real.sin (t * θ) / Real.sin θ) • q.1

noncomputable def radialS {n : ℕ} (p q : SphereModel n) : Euc (n + 1) :=
  let v := (@inner ℝ (Euc (n + 1)) _ p.1 q.1) • q.1 - p.1
  (1 / ‖v‖) • v

noncomputable def geodesicH {n : ℕ} (p q : HyperbolicModel n) (t : ℝ) : Euc (n + 1) :=
  if (p : Euc (n + 1)) = q then p.1 else
    let a := -lorentzDot p.1 q.1
    let d := Real.log (a + Real.sqrt (a ^ 2 - 1))
    (Real.sinh ((1 - t) * d) / Real.sinh d) • p.1 +
      (Real.sinh (t * d) / Real.sinh d) • q.1

noncomputable def radialH {n : ℕ} (p q : HyperbolicModel n) : Euc (n + 1) :=
  let v := (-lorentzDot p.1 q.1) • q.1 - p.1
  (1 / Real.sqrt (lorentzDot v v)) • v

def EuclideanStarShapedCase (n : ℕ) : Prop :=
  ∀ (p : Euc n) (Ω : Set (Euc n)) (ν : Euc n → Euc n),
    IsOpen Ω →
    IsConnected Ω →
    p ∈ Ω →
    (∀ q ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1, geodesicR p q t ∈ Ω) →
    (∀ q ∈ frontier Ω,
      ‖ν q‖ = 1 ∧
      ∃ (U : Set (Euc n)) (g : Euc n → ℝ) (c : ℝ),
        IsOpen U ∧ q ∈ U ∧ ContDiffOn ℝ ⊤ g U ∧ g q = 0 ∧
        (∀ y ∈ U, y ∈ Ω ↔ g y < 0) ∧
        0 < c ∧ ∀ v : Euc n, @inner ℝ (Euc n) _ (ν q) v = c * fderiv ℝ g q v) →
    ∀ q ∈ frontier Ω, 0 ≤ @inner ℝ (Euc n) _ (radialR p q) (ν q)

def SphereStarShapedCase (n : ℕ) : Prop :=
  ∀ (p : SphereModel n) (Ω : Set (SphereModel n)) (ν : SphereModel n → Euc (n + 1)),
    IsOpen Ω →
    IsConnected Ω →
    p ∈ Ω →
    (∀ hp : (-p.1) ∈ SphereModel n, (⟨-p.1, hp⟩ : SphereModel n) ∉ Ω) →
    (∀ q ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1, geodesicS p q t ∈ Subtype.val '' Ω) →
    (∀ q ∈ frontier Ω,
      @inner ℝ (Euc (n + 1)) _ q.1 (ν q) = 0 ∧
      ‖ν q‖ = 1 ∧
      ∃ (U : Set (Euc (n + 1))) (g : Euc (n + 1) → ℝ) (c : ℝ),
        IsOpen U ∧ q.1 ∈ U ∧ ContDiffOn ℝ ⊤ g U ∧ g q.1 = 0 ∧
        (∀ y : SphereModel n, y.1 ∈ U → (y ∈ Ω ↔ g y.1 < 0)) ∧
        0 < c ∧
        ∀ v : Euc (n + 1), @inner ℝ (Euc (n + 1)) _ q.1 v = 0 →
          @inner ℝ (Euc (n + 1)) _ (ν q) v = c * fderiv ℝ g q.1 v) →
    ∀ q ∈ frontier Ω, q.1 ≠ -p.1 →
      0 ≤ @inner ℝ (Euc (n + 1)) _ (radialS p q) (ν q)

def HyperbolicStarShapedCase (n : ℕ) : Prop :=
  ∀ (p : HyperbolicModel n) (Ω : Set (HyperbolicModel n))
    (ν : HyperbolicModel n → Euc (n + 1)),
    IsOpen Ω →
    IsConnected Ω →
    p ∈ Ω →
    (∀ q ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1, geodesicH p q t ∈ Subtype.val '' Ω) →
    (∀ q ∈ frontier Ω,
      lorentzDot q.1 (ν q) = 0 ∧
      lorentzDot (ν q) (ν q) = 1 ∧
      ∃ (U : Set (Euc (n + 1))) (g : Euc (n + 1) → ℝ) (c : ℝ),
        IsOpen U ∧ q.1 ∈ U ∧ ContDiffOn ℝ ⊤ g U ∧ g q.1 = 0 ∧
        (∀ y : HyperbolicModel n, y.1 ∈ U → (y ∈ Ω ↔ g y.1 < 0)) ∧
        0 < c ∧
        ∀ v : Euc (n + 1), lorentzDot q.1 v = 0 →
          lorentzDot (ν q) v = c * fderiv ℝ g q.1 v) →
    ∀ q ∈ frontier Ω, 0 ≤ lorentzDot (radialH p q) (ν q)

def statement : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    EuclideanStarShapedCase n ∧ SphereStarShapedCase n ∧ HyperbolicStarShapedCase n

theorem main : statement := by
  sorry

end OMA.S_mo_107748
