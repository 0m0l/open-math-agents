import Mathlib

/-!
Source: https://mathoverflow.net/questions/119681

In a free pro-p product, is the centralizer of a nonidentity element of a free factor
already its centralizer in that factor? As in the discrete comparison in the question,
the element is nonidentity. The identity centralizes the whole product.
We use compact Hausdorff totally disconnected groups and continuous homomorphisms.
Being pro-p is expressed by separation of points by maps to finite p-groups, and the
free product is specified by its universal property in precisely this category.
A comment mentions letters of Serre to Schneps. There is no posted MathOverflow answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_119681

def ProP (p : ℕ) (G : ProfiniteGrp.{0}) : Prop :=
  ∀ g h : G, g ≠ h → ∃ (Q : ProfiniteGrp.{0}) (_ : Finite Q),
    IsPGroup p Q ∧ ∃ q : G →ₜ* Q, q g ≠ q h

def Coproduct {n : ℕ} (p : ℕ) (F : Fin n → ProfiniteGrp.{0}) (G : ProfiniteGrp.{0})
    (ι : ∀ j, F j →ₜ* G) : Prop :=
  ∀ Y : ProfiniteGrp.{0}, ProP p Y →
    Function.Bijective (fun h : G →ₜ* Y => fun j => h.comp (ι j))

theorem main : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (F : Fin n → ProfiniteGrp.{0})
    (G : ProfiniteGrp.{0}) (ι : ∀ j, F j →ₜ* G), (∀ j, ProP p (F j)) → ProP p G →
    Coproduct p F G ι → ∀ (j : Fin n) (a : F j), a ≠ 1 → ∀ z : G,
    Commute z (ι j a) ↔ ∃ b : F j, ι j b = z ∧ Commute b a := by
  sorry

end OMA.S_mo_119681
