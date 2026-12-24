import Mathlib

namespace OMA.S_mo_257665

abbrev Sphere (n : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The wedge map for each pair of based sphere maps extends over the product. -/
def WhiteheadProductsVanish (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (p q : ℕ) (a : Sphere (p + 1)) (b : Sphere (q + 1))
    (f : C(Sphere (p + 1), X)) (g : C(Sphere (q + 1), X)), f a = g b →
    ∃ h : C(Sphere (p + 1) × Sphere (q + 1), X),
      (∀ u, h (u, b) = f u) ∧ (∀ v, h (a, v) = g v)

/-- A connected Eilenberg–Mac Lane space with possible homotopy in degree n. -/
def IsEM (n : ℕ) (K : TopCat.{0}) : Prop :=
  PathConnectedSpace K ∧
    ∀ (k : K) (m : ℕ), m ≠ n → Subsingleton (HomotopyGroup.Pi m K k)

def mapLoop {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} {n : ℕ} (p : GenLoop (Fin n) X x) :
    GenLoop (Fin n) Y (f x) :=
  ⟨f.comp p.val, fun t ht => congrArg f (p.property t ht)⟩

/-- A splitting into Eilenberg–Mac Lane factors up to weak homotopy equivalence. -/
def HasSplitPostnikovTower (X : Type) [TopologicalSpace X] : Prop :=
  ∃ K : ℕ → TopCat.{0}, (∀ i, IsEM (i + 1) (K i)) ∧
    ∃ f : C(X, ∀ i, K i), ∀ (x : X) (n : ℕ),
      ∃ e : HomotopyGroup.Pi n X x ≃ HomotopyGroup.Pi n (∀ i, K i) (f x),
        ∀ p : GenLoop (Fin n) X x, e (Quotient.mk _ p) = Quotient.mk _ (mapLoop f p)

/-- The Lie group SU(2) has underlying space S³. -/
theorem main : WhiteheadProductsVanish (Sphere 3) ∧
    ¬ HasSplitPostnikovTower (Sphere 3) := by sorry

end OMA.S_mo_257665
