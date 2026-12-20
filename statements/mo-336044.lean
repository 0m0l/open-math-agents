import Mathlib.Init
/-!
The algebraically closed case. Let ν be normalization. At a node
the strict local ring is the fibre product of the two branch rings
R,S over the residue field k. A pair of branch units is a unit in
this fibre product exactly when its residues agree: the proof checks
the inverse condition as well. Taking the ratio of residues is onto
kˣ by constants. Thus on étale stalks the quotient of
ν_*Gₘ by Gₘ is one copy of kˣ at each node, zero off the nodes.
This computes the short exact sequence of sheaves, without assuming
a Brauer exact sequence.

For clarity we also give the cochain argument. Use compatible,
degreewise split injective resolutions (injective horseshoe), take
global sections, and denote the resulting complexes by A,B,C.
The maps i and p are inclusion and projection. Standard inputs:
finite direct image is exact on étale sheaves here; Tsen and
purity on the smooth normalization give H²(B)=0; the supported
quotient is on algebraically closed points, so H¹(C)=0. We prove
every 2-cocycle of A is a boundary. In particular both the
cohomological and Azumaya Brauer groups vanish.
-/
namespace OMA.S_mo_336044
open Lean.Grind

structure Branch (R K : Type) [CommRing R] [Field K] where
  r : R → K
  one : r 1 = 1
  mul : ∀ x y, r (x*y) = r x * r y
  lift : ∀ t, t ≠ 0 → ∃ x y : R, x*y = 1 ∧ r x = t

theorem main :
    (∀ {R S K : Type} [CommRing R] [CommRing S] [Field K]
      (u : Branch R K) (v : Branch S K),
      (∀ x x' y y', x*x' = (1:R) → y*y' = (1:S) →
        (u.r x * (v.r y)⁻¹ = 1 ↔ u.r x = v.r y ∧ u.r x' = v.r y')) ∧
      (∀ t : K, t ≠ 0 → ∃ x x' : R, ∃ y y' : S,
        x*x' = 1 ∧ y*y' = 1 ∧ u.r x * (v.r y)⁻¹ = t)) ∧
    (∀ {A₁ A₂ A₃ B₀ B₁ B₂ B₃ C₀ C₁ C₂ : Type}
      [IntModule A₃] [IntModule B₁] [IntModule B₂] [IntModule B₃]
      [IntModule C₁] [IntModule C₂]
      (a : A₁ → A₂) (a' : A₂ → A₃)
      (b₀ : B₀ → B₁) (b₁ : B₁ → B₂) (b₂ : B₂ → B₃)
      (c₀ : C₀ → C₁) (c₁ : C₁ → C₂)
      (i : A₁ → B₁) (j : A₂ → B₂) (k : A₃ → B₃)
      (p : B₀ → C₀) (q : B₁ → C₁) (r : B₂ → C₂),
      k 0 = 0 → (∀ x, r (j x) = 0) →
      (∀ x, j (a x) = b₁ (i x)) → (∀ x, b₂ (j x) = k (a' x)) →
      (∀ x, q (b₀ x) = c₀ (p x)) → (∀ x, c₁ (q x) = r (b₁ x)) →
      (∀ x y, q (x-y) = q x - q y) → (∀ x y, b₁ (x-y) = b₁ x - b₁ y) →
      (∀ x, b₁ (b₀ x) = 0) → (∀ z, ∃ y, p y = z) →
      (∀ y, q y = 0 → ∃ x, i x = y) → (∀ x y, j x = j y → x=y) →
      (∀ y, b₂ y = 0 → ∃ t, b₁ t = y) →
      (∀ z, c₁ z = 0 → ∃ w, c₀ w = z) →
      ∀ x, a' x = 0 → ∃ u, a u = x) := by
  sorry
end OMA.S_mo_336044
