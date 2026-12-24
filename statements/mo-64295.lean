import Mathlib

namespace OMA.S_mo_64295

open Set
abbrev E (n : ℕ) := Fin n → ℂ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ

-- Only the restriction of coord to dom is used.
structure Chart (X : Type) [TopologicalSpace X] where
  n : ℕ
  dom : Set X
  coord : X → E n
  emb : Topology.IsEmbedding (dom.domRestrict coord)

variable {X : Type} [TopologicalSpace X]

def LocalZeros {n : ℕ} (S : Set (E n)) (x : E n) : Prop :=
  ∃ U : Set (E n), IsOpen U ∧ x ∈ U ∧ ∃ F : Set (E n → ℂ),
    (∀ f ∈ F, AnalyticOnNhd ℂ f U) ∧ ∀ z ∈ U, (z ∈ S ↔ ∀ f ∈ F, f z = 0)

def Hol (a b : Chart X) : Prop :=
  ∀ x ∈ a.dom ∩ b.dom, ∃ f : E a.n → E b.n, AnalyticAt ℂ f (a.coord x) ∧
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U ∩ (a.dom ∩ b.dom), f (a.coord y) = b.coord y

def Space (A : Set (Chart X)) : Prop :=
  (∀ x, ∃ a ∈ A, x ∈ a.dom) ∧
  ∀ a ∈ A, IsOpen a.dom ∧ (∀ x ∈ a.dom, LocalZeros (a.coord '' a.dom) (a.coord x)) ∧
    ∀ b ∈ A, Hol a b

-- Dimension at least two iff some chart contains a holomorphic patch of dimension two.
def DimGTOne (A : Set (Chart X)) : Prop :=
  ∃ a ∈ A, ∃ U : Set (E 2), IsOpen U ∧ U.Nonempty ∧
    ∃ f : E 2 → E a.n, AnalyticOnNhd ℂ f U ∧ InjOn f U ∧ MapsTo f U (a.coord '' a.dom)

def AnalyticClosed (A : Set (Chart X)) (Z : Set X) : Prop :=
  IsClosed Z ∧ ∀ a ∈ A, ∀ x ∈ a.dom ∩ Z, LocalZeros (a.coord '' (a.dom ∩ Z)) (a.coord x)

-- Each overlap is covered by principal opens with regular coordinate changes.
def Regular (a b : Chart X) : Prop :=
  ∀ x ∈ a.dom ∩ b.dom, ∃ q : Poly a.n, MvPolynomial.eval (a.coord x) q ≠ 0 ∧
    ∃ p : Fin b.n → Poly a.n, ∀ y ∈ a.dom, MvPolynomial.eval (a.coord y) q ≠ 0 →
      y ∈ b.dom ∧ ∀ i, b.coord y i = MvPolynomial.eval (a.coord y) (p i) /
        MvPolynomial.eval (a.coord y) q

-- Reduced affine charts glue to a scheme locally of finite type over ℂ.
def Algebraic (A : Set (Chart X)) (Y : Set X) : Prop :=
  ∃ B : Set (Chart X), (∀ x ∈ Y, ∃ b ∈ B, x ∈ b.dom) ∧
    ∀ b ∈ B, (∃ U : Set X, IsOpen U ∧ b.dom = Y ∩ U) ∧
      (∃ F : Set (Poly b.n), b.coord '' b.dom = {z | ∀ p ∈ F, MvPolynomial.eval z p = 0}) ∧
      (∀ a ∈ A, Hol a b ∧ Hol b a) ∧ ∀ c ∈ B, Regular b c

-- Reduction preserves embeddings and dimension. Positive dimension means nondiscrete.
-- The two Boolean values encode the unrestricted and analytic Zariski versions.
theorem main : ∀ zariski : Bool, ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
    (_ : SecondCountableTopology X) (A : Set (Chart X)), Space A ∧ DimGTOne A ∧
    ∀ Y : Set X, (zariski = true → ∃ Z W, AnalyticClosed A Z ∧ AnalyticClosed A W ∧
      Y = Z \ W) → Algebraic A Y → DiscreteTopology Y := by sorry

end OMA.S_mo_64295
