import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Morphisms for regularity structures

Source: https://mathoverflow.net/questions/306620 (user69208)
Credit: @PianothShaveck (astra63-campaign5-A, gpt-6.3-astra)

Use Hairer, A theory of regularity structures (arXiv:1303.5113), §§2.1,
2.2, 2.4. Compare the intertwining suggestion by plm203 in the comments.
The direction of the group map here is chosen to pull back models.

We construct an ambient category and take the full subcategory on
regularity structures. A Frame records only the data used on arrows,
not a replacement definition of regularity structure. Take the actual
algebraic direct sum V of Banach grades, P its component projections
(extended by zero off the index set), G the structure group and Γ its
action. All results about arrows apply without imposing extra conditions
on these objects. Band control is uniform on each bounded degree interval,
as in Hairer's upper triangular condition since the index set is locally
finite. Linear maps go forwards, structure groups backwards.

We check the category laws, inclusion of the D after (1+L) maps with
intertwining (for invertible M, s(g) acts as M⁻¹Γ(g)M), uniqueness
for injective maps with faithful source, and pullback of the algebraic
model identities. No analytic estimates on models are asserted.
Variable injections, in particular d into d+1, give actual polynomial
examples for the Euclidean scaling, with translation vectors restricted
to the selected coordinates.
-/

open MvPolynomial Function
noncomputable section
namespace OMA.S_mo_306620
universe u w

structure Frame where
  V : ModuleCat.{u} ℝ
  G : GrpCat.{u}
  P : ℝ → V →ₗ[ℝ] V
  act : G → V →ₗ[ℝ] V

def Band (S : Frame) (a b : ℝ) (x : S.V) :=
  ∀ r, S.P r x ≠ 0 → a ≤ r ∧ r ≤ b

structure Arrow (S T : Frame.{u}) where
  M : S.V →ₗ[ℝ] T.V
  s : T.G →* S.G
  upper : ∀ a b, ∃ d, ∀ x, Band S a b x → Band T a d (M x)
  equiv : ∀ g x, T.act g (M x) = M (S.act (s g) x)

def Laws : Prop :=
  ∃ (I : ∀ S : Frame.{u}, Arrow S S)
    (C : ∀ {S T U : Frame.{u}}, Arrow S T → Arrow T U → Arrow S U),
    (∀ S, (I S).M = LinearMap.id ∧ (I S).s = MonoidHom.id _) ∧
    (∀ {S T U} (f : Arrow S T) (g : Arrow T U),
      (C f g).M = g.M.comp f.M ∧ (C f g).s = f.s.comp g.s) ∧
    (∀ {S T} (f : Arrow S T), C (I S) f = f ∧ C f (I T) = f) ∧
    ∀ {S T U W} (f : Arrow S T) (g : Arrow T U) (h : Arrow U W),
      C (C f g) h = C f (C g h)

def Extension : Prop :=
  ∀ (S : Frame.{u}) (D : S.V ≃ₗ[ℝ] S.V) (L : S.V →ₗ[ℝ] S.V)
    (s : S.G →* S.G),
    (∀ r x, S.P r (D x) = D (S.P r x)) →
    (∀ a b, ∃ d, ∀ x, Band S a b x → ∀ r, S.P r (L x) ≠ 0 → a < r ∧ r ≤ d) →
    (∀ g x, S.act g (D (x + L x)) = D (S.act (s g) x + L (S.act (s g) x))) →
    ∃ f : Arrow S S, (∀ x, f.M x = D (x + L x)) ∧ f.s = s

def Pull : Prop :=
  ∀ (S T : Frame.{u}) (f : Arrow S T),
    (Injective f.M → Injective S.act → ∀ g : Arrow S T, f.M = g.M → f = g) ∧
    ∀ (X : Type*) (W : ModuleCat.{w} ℝ) (π : X → T.V →ₗ[ℝ] W) (γ : X → X → T.G),
      (∀ x y z, γ x y * γ y z = γ x z) → (∀ x y v, π x (T.act (γ x y) v) = π y v) →
      (∀ x y z, f.s (γ x y) * f.s (γ y z) = f.s (γ x z)) ∧
      ∀ x y v, π x (f.M (S.act (f.s (γ x y)) v)) = π y (f.M v)

abbrev Trans (n : ℕ) := Multiplicative (Fin n → ℝ)

def shift {n : ℕ} (h : Trans n) : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  aeval fun i => X i + C (h.toAdd i)

def poly (n : ℕ) : Frame.{0} where
  V := ModuleCat.of ℝ (MvPolynomial (Fin n) ℝ)
  G := GrpCat.of (Trans n)
  P r := if 0 ≤ r ∧ (⌊r⌋₊ : ℝ) = r then homogeneousComponent ⌊r⌋₊ else 0
  act h := (shift h).toLinearMap

def Example : Prop :=
  (∀ n, shift (1 : Trans n) = AlgHom.id ℝ _ ∧
    ∀ g h : Trans n, shift (g*h) = (shift g).comp (shift h)) ∧
  ∀ (m n : ℕ) (i : Fin m ↪ Fin n),
    ∃ f : Arrow (poly m) (poly n), Injective f.M ∧ Surjective f.s ∧
      (∀ x : MvPolynomial (Fin m) ℝ, f.M x = rename i x) ∧
      ∀ g : Trans n, f.s g = Multiplicative.ofAdd (g.toAdd ∘ i)

theorem main : Laws ∧ Extension ∧ Pull ∧ Example := by
  sorry

end OMA.S_mo_306620
