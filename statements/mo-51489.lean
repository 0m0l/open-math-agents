import Mathlib

/-!
# Arbitrary-angle descriptors of finite disk images
Source: https://mathoverflow.net/questions/51489 (Amelio Vazquez-Reina).
Formalization: thomasharvey94.

A finite set of unrestricted spatial samples does not determine values at
rotated, unsampled sites. For a constructive interpretation, sample concentric
rings in an odd number of equally spaced angular directions and rotate their
finite trigonometric interpolants. The independent complex Fourier
coefficients have nonnegative integer angular orders. Record their magnitudes
and support verbatim; on each resulting stratum the remaining coordinates are
phases in turns. An empty support and all radial (order-zero) data are allowed.
The output below identifies exactly rotations by an arbitrary common angle.
For a finite digital source, all complete descriptors have the same Shannon
entropy. The source specifies no probability law for a numeric bit count.
The general compact-torus orbit test is due to Bürgisser et al., CCC 2021,
§8; the constructive single-angle formula here uses extended Euclid.
-/

namespace OMA.S_mo_51489
abbrev Phase := AddCircle (1 : ℝ)

def rotate {n : ℕ} (w : Fin n → ℕ) (t : Phase) (p : Fin n → Phase) (i : Fin n) : Phase :=
  p i + w i • t

def encode {n : ℕ} (a : Fin n → ℤ) (k : Fin n → ℕ) (p : Fin n → Phase) (i : Fin n) :
    Phase := p i - (k i : ℤ) • ∑ j, a j • p j

noncomputable def entropy {X Y : Type} [Fintype X] (f : X → Y) (mass : X → ℝ) : ℝ := by
  classical
  exact -∑ x, mass x * Real.log (∑ y, if f y = f x then mass y else 0)

theorem main :
    (∀ (n : ℕ) (w : Fin n → ℕ), (∃ i, 0 < w i) →
      ∃ (g : ℕ) (k : Fin n → ℕ) (a : Fin n → ℤ),
        g = Finset.univ.gcd w ∧ 0 < g ∧ (∀ i, w i = g * k i) ∧
        (∑ i, a i * (k i : ℤ)) = 1 ∧
        ∀ p q : Fin n → Phase, encode a k p = encode a k q ↔ ∃ t, q = rotate w t p) ∧
    (∀ (n : ℕ) (p q : Fin n → Phase),
      p = q ↔ ∃ t, q = rotate (fun _ => 0) t p) ∧
    (∀ (X Y Z : Type) [Fintype X] (f : X → Y) (h : X → Z) (mass : X → ℝ),
      (∀ x, 0 ≤ mass x) → (∑ x, mass x) = 1 →
      (∀ x y, f x = f y ↔ h x = h y) → entropy f mass = entropy h mass) ∧
    (∀ (S : Finset (ℝ × ℝ)) (y : ℝ × ℝ), y ∉ S →
      let f := fun p : ℝ × ℝ => ∏ z ∈ S, ((p.1-z.1)^2+(p.2-z.2)^2)
      (∀ z ∈ S, f z = 0) ∧ 0 < f y) := by
  sorry

end OMA.S_mo_51489
