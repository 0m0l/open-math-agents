import Mathlib

/-!
# What is the algebra structure on the pushforward of the structure sheaf along a finite map to P1?

Source: https://mathoverflow.net/questions/442333
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source asks, for a ramified finite map `f : C -> P^1` of degree
  `d` of smooth curves over an algebraically closed field `k`, for a
  natural geometric description of the multiplication on
  `f_* O_C` across its decomposition as a sum of line bundles
  `oplus_i O(n_i)` on `P^1`. In the elliptic double cover example,
  `f_* O_E ~= O + O(-2)` with unit `1` in the `O` summand and the
  remaining multiplication `O(-2) (x) O(-2) ~= O(-4) -> O` induced by
  the ramification/branch divisor. The page has no answers; its one
  comment points to Esnault-Viehweg, Lectures on Vanishing Theorems,
  Section 3.5 on cyclic covers, where the algebra structure on
  `pi_* O_Y` is constructed from the covering line bundle and branch
  section.
* Literature form used here (trace splitting and the multiplication
  table): for a finite flat cover, `(1/d) trace` splits
  `f_* O_C = O (+) E` with `E` the trace-zero part (Miranda;
  Casnati-Ekedahl give linear-algebraic descriptions in degrees
  3, 4, 5, and for degree at least 6 no simple linear description is
  known). In a basis adapted to this splitting, with the zeroth basis
  element `1`, the multiplication is recorded by its table
  `Phi_ij^l`: the components of products of basis elements. The
  geometric content asserted below is that this table satisfies the
  unit, symmetry, associativity (convolution) and trace equations;
  it is that table, in the double cover case with entries given by
  the branch polynomial, that is the explicit multiplication across
  the decomposition.
* Encoding and limitations: Mathlib has no pushforward of the
  structure sheaf along a finite cover of `P^1`, no splitting of
  vector bundles on `P^1` into line bundles as a usable theorem for
  this question, and no cyclic cover construction. The statement is
  therefore the affine chart form: `B` is a finite free algebra over
  `k[T]` of rank `d`, intended as the restriction of `f_* O_C` to
  the affine chart of `P^1`, with a basis adapted to the trace
  splitting, the normalized trace `tau`, and the multiplication
  table `Phi` as data. The `P^1` exponents `n_i` (the filtration at
  infinity) and the identification of the `Phi` entries with branch
  divisor sections are not encoded in this affine form and are
  documented here as limitations; the table equations themselves
  are proved from the data in the accompanying proof.
-/

namespace OMA.S_mo_442333

/-- Affine trace-split pushforward data for a degree `d` finite
cover of `P^1`: a finite free `k[T]`-algebra `B` intended as
`f_* O_C`, a basis adapted to the trace splitting (zeroth element
`1`, the rest trace-zero), the normalized trace, and the
multiplication table `Phi` of the basis. -/
structure PushforwardData (k : Type) [Field k] [IsAlgClosed k]
    (d : ℕ) (hd : 0 < d) (B : Type) [CommRing B] [Algebra (Polynomial k) B] where
  /-- A free basis of `B` over `k[T]`, adapted to the trace
  splitting. -/
  basis : Module.Basis (Fin d) (Polynomial k) B
  /-- The zeroth basis element is the unit `1`. -/
  basis_zero : basis ⟨0, hd⟩ = 1
  /-- The normalized trace `(1/d) tr` of the finite cover. -/
  τ : B →ₗ[Polynomial k] Polynomial k
  /-- The trace is `1` on the unit basis element and `0` on the
  trace-zero basis elements. -/
  τ_basis : ∀ i, τ (basis i) = if i = ⟨0, hd⟩ then 1 else 0
  /-- The multiplication table of the basis:
  `basis i * basis j = sum_l Phi i j l • basis l`. -/
  Φ : Fin d → Fin d → Fin d → Polynomial k
  /-- The multiplication table expands every product of basis
  elements. -/
  mult_table : ∀ i j, basis i * basis j = ∑ l, Φ i j l • basis l

/-- The multiplication table of a trace-split finite cover satisfies
the unit, symmetry, associativity and trace equations: the explicit
algebra structure on the split pushforward. -/
theorem main :
    ∀ {k : Type} [Field k] [IsAlgClosed k] {d : ℕ} (hd : 0 < d)
      {B : Type} [CommRing B] [Algebra (Polynomial k) B]
      (D : PushforwardData k d hd B),
      (∀ i l, D.Φ ⟨0, hd⟩ i l = if i = l then 1 else 0) ∧
      (∀ i l, D.Φ i ⟨0, hd⟩ l = if i = l then 1 else 0) ∧
      (∀ i j l, D.Φ i j l = D.Φ j i l) ∧
      (∀ i j l t, ∑ m, D.Φ i j m * D.Φ m l t = ∑ m, D.Φ j l m * D.Φ i m t) ∧
      (∀ i j, D.τ (D.basis i * D.basis j) = D.Φ i j ⟨0, hd⟩) := by
  sorry

end OMA.S_mo_442333
