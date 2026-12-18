import Mathlib

/-!
# Polynomial self-maps of the quaternion unit sphere

Source: https://mathoverflow.net/questions/84877
Question: user12806. Formalization: ANaka.

The sphere has its Euclidean metric, supplied by the norm on real quaternions.
Polynomial means the restriction of four real polynomials in four real coordinates;
there is no homogeneity or degree restriction. Isometries mean bijective isometries
of the sphere. Generated is the least class with all the source's generators and
closure operations, including both orientations of isometry and pointwise products.
The question asks whether every polynomial self-map belongs to that class.
-/

namespace OMA.S_mo_84877

abbrev Sphere := {q : Quaternion ℝ // ‖q‖ = 1}

def coordinates (q : Quaternion ℝ) : Fin 4 → ℝ :=
  ![q.re, q.imI, q.imJ, q.imK]

def IsPolynomial (f : Sphere → Sphere) : Prop :=
  ∃ p : Fin 4 → MvPolynomial (Fin 4) ℝ,
    ∀ q : Sphere, ∀ i : Fin 4,
      coordinates (f q).val i = MvPolynomial.eval (coordinates q.val) (p i)

noncomputable def conjugate (q : Sphere) : Sphere :=
  ⟨star q.val, by rw [Quaternion.norm_star, q.property]⟩

noncomputable def multiply (q r : Sphere) : Sphere :=
  ⟨q.val * r.val, by rw [norm_mul, q.property, r.property, one_mul]⟩

inductive Generated : (Sphere → Sphere) → Prop
  | constant (q : Sphere) : Generated (fun _ => q)
  | identity : Generated id
  | isometry (e : Sphere ≃ᵢ Sphere) : Generated e
  | conjugation {f : Sphere → Sphere} :
      Generated f → Generated (fun q => conjugate (f q))
  | composition {f g : Sphere → Sphere} :
      Generated f → Generated g → Generated (f ∘ g)
  | product {f g : Sphere → Sphere} :
      Generated f → Generated g → Generated (fun q => multiply (f q) (g q))

theorem main : ∀ f : Sphere → Sphere, IsPolynomial f → Generated f := by
  sorry

end OMA.S_mo_84877
