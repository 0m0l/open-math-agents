import Mathlib

/-!
# Nodes of a linearly general union-of-hyperplanes complete intersection in P^3 (mo-326941)

Source: https://mathoverflow.net/questions/326941, Lemma in the answer (score 2).
The question asks for the maximum number of nodes of an intersection of two smooth hypersurfaces
of degrees `m` and `n` in `ℙ³` (`m, n ≥ 5`). The answer proves a Lemma: if
`(M₁, ..., Mₘ, N₁, ..., Nₙ)` is a tuple of linear forms in `H⁰(ℙ³, 𝒪(1))` in linearly general
position (every subset of at most 4 elements is linearly independent), then the complete
intersection `C = Zero(∏ Mᵢ, ∏ Nⱼ)` in `ℙ³` has exactly `m * n * (m + n - 2) / 2` nodes.

Conventions:
- `ℙ³(k)` is `Projectivization k (Fin 4 → k)` over any field `k` (in particular any algebraically
  closed field).
- Linear forms are elements of `Module.Dual k (Fin 4 → k)`, with associated homogeneous linear
  polynomial `linPoly f : MvPolynomial (Fin 4) k` and product polynomials
  `prodPoly M := ∏ i, linPoly (M i)` and `prodPoly N := ∏ j, linPoly (N j)`.
- `InLinearlyGeneralPosition L` says every subset of indices of size `≤ 4` indexes a linearly
  independent family of linear forms.
- `IsNode M N p` says `p` lies on `Zero(prodPoly M, prodPoly N)` and there is a linear change of
  homogeneous coordinates `e : (Fin 4 → k) ≃ₗ[k] (Fin 4 → k)` sending `e₃` to `p.rep`, together
  with polynomials `u, v : MvPolynomial (Fin 4) k` nonvanishing at `e₃`, such that the pulled-back
  defining polynomials are `{u * (X 0 * X 1), v * X 2}` (in either order), i.e. locally near `p`
  the intersection is the transverse union of two lines meeting at `p` (an ordinary double point).
- The theorem asserts the existence of a `Finset` collecting exactly the nodes of `Zero(M, N)` of
  cardinality `m * n * (m + n - 2) / 2`.

Credit: @yhay81

Note on what is not stated: the genus-formula upper bound and the Bertini-theorem Proposition in
the answer (producing smooth hypersurfaces `F, G` with `Zero(F, G) = C` when `m = n` and
`char k = 0`) are not formalized here. The main question for general `m ≠ n` is not resolved.
-/

namespace OMA.S_mo_326941

/-- Homogeneous linear polynomial in 4 variables corresponding to a linear form on `k⁴`. -/
noncomputable def linPoly {k : Type} [Field k] (f : Module.Dual k (Fin 4 → k)) :
    MvPolynomial (Fin 4) k :=
  ∑ a : Fin 4, MvPolynomial.C (f (Pi.single a 1)) * MvPolynomial.X a

/-- Product of the linear polynomials attached to a tuple of linear forms. -/
noncomputable def prodPoly {k : Type} [Field k] {r : ℕ}
    (L : Fin r → Module.Dual k (Fin 4 → k)) : MvPolynomial (Fin 4) k :=
  ∏ i : Fin r, linPoly (L i)

/-- Pullback of a 4-variable polynomial along a linear map `e : k⁴ → k⁴`. -/
noncomputable def pullback {k : Type} [Field k] (e : (Fin 4 → k) →ₗ[k] (Fin 4 → k)) :
    MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 4) k :=
  MvPolynomial.aeval fun a : Fin 4 =>
    ∑ b : Fin 4, MvPolynomial.C (e (Pi.single b 1) a) * MvPolynomial.X b

/-- A tuple of linear forms on `k⁴` is in linearly general position if every subset of at most 4
elements is linearly independent. -/
def InLinearlyGeneralPosition {k : Type} [Field k] {r : ℕ}
    (L : Fin r → Module.Dual k (Fin 4 → k)) : Prop :=
  ∀ s : Finset (Fin r), s.card ≤ 4 → LinearIndependent k (fun i : s => L i.1)

/-- A point `p ∈ ℙ³(k)` is a node (ordinary double point) of `Zero(∏ Mᵢ, ∏ Nⱼ)` if both products
vanish at `p.rep` and, in suitable homogeneous coordinates sending `e₃` to `p.rep`, the defining
polynomials factor as `u * (X 0 * X 1)` and `v * X 2` (in either order) with `u, v` nonvanishing
at `e₃`. -/
def IsNode {k : Type} [Field k] {m n : ℕ}
    (M : Fin m → Module.Dual k (Fin 4 → k))
    (N : Fin n → Module.Dual k (Fin 4 → k))
    (p : Projectivization k (Fin 4 → k)) : Prop :=
  (∏ i : Fin m, M i p.rep) = 0 ∧
    (∏ j : Fin n, N j p.rep) = 0 ∧
    ∃ (e : (Fin 4 → k) ≃ₗ[k] (Fin 4 → k)) (u v : MvPolynomial (Fin 4) k),
      e (Pi.single 3 1) = p.rep ∧
      MvPolynomial.eval (Pi.single 3 1) u ≠ 0 ∧
      MvPolynomial.eval (Pi.single 3 1) v ≠ 0 ∧
      ((pullback e.toLinearMap (prodPoly M) = u * (MvPolynomial.X 0 * MvPolynomial.X 1) ∧
          pullback e.toLinearMap (prodPoly N) = v * MvPolynomial.X 2) ∨
        (pullback e.toLinearMap (prodPoly M) = u * MvPolynomial.X 2 ∧
          pullback e.toLinearMap (prodPoly N) = v * (MvPolynomial.X 0 * MvPolynomial.X 1)))

/-- If `(M₁, ..., Mₘ, N₁, ..., Nₙ)` is in linearly general position in `H⁰(ℙ³, 𝒪(1))`, then
`Zero(∏ Mᵢ, ∏ Nⱼ)` has finitely many nodes and exactly `m * n * (m + n - 2) / 2` of them. -/
theorem main :
    ∀ (k : Type) [Field k] (m n : ℕ)
      (M : Fin m → Module.Dual k (Fin 4 → k))
      (N : Fin n → Module.Dual k (Fin 4 → k)),
      InLinearlyGeneralPosition (Sum.elim M N ∘ finSumFinEquiv.symm) →
      ∃ s : Finset (Projectivization k (Fin 4 → k)),
        (∀ p, p ∈ s ↔ IsNode M N p) ∧ s.card = m * n * (m + n - 2) / 2 := by
  sorry

end OMA.S_mo_326941
