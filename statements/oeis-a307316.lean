import Mathlib

/-!
# Leafless multigraphs and the asymptotic number of symmetric kinematic polynomials
Source: https://oeis.org/A307316

QUESTION: Does the number of unlabeled leafless loopless multigraphs with d edges equal the
stable number of symmetric degree-d kinematic polynomials modulo momentum conservation?
ANSWER: Yes, for at least 3(2d+1) particles. Summing a monomial over all assignments of a
multigraph's vertices to particles gives a symmetric graph polynomial. These span the
symmetric homogeneous polynomials, and those of graphs with a leaf vanish modulo the star
relations. The leafless ones are independent, as shown by substituting weighted test
particles whose weights sum to zero at each vertex.
ENCODING: One variable corresponds to each unordered pair of distinct particle indices.
The quotient imposes the star sum at each particle, as in Boels's kinematic count without
Gram constraints. The subspace is the image of the symmetric homogeneous polynomials.
Averaging over the particle permutations in characteristic zero identifies this image with
the symmetric part of the homogeneous quotient. The graph count quotients the multiplicities
of the same unordered pairs by relabeling. Isolated vertices are padding, and every active
graph with d edges has at most 2d vertices. The cited OEIS entry and Komiske, Metodiev and
Thaler formulate this equality as a conjecture.
-/

namespace OMA.S_oeis_a307316

open scoped BigOperators

abbrev Edge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

def relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  ⟨e.val.map σ, by simpa only [Sym2.isDiag_map σ.injective] using e.property⟩

abbrev PolynomialRing (n : ℕ) := MvPolynomial (Edge n) ℚ

noncomputable def momentumIdeal (n : ℕ) : Ideal (PolynomialRing n) := by
  classical
  exact Ideal.span (Set.range fun i : Fin n =>
    ∑ e : Edge n, if i ∈ e.val then MvPolynomial.X e else 0)

noncomputable def symmetricHomogeneous (n d : ℕ) : Submodule ℚ (PolynomialRing n) :=
  MvPolynomial.homogeneousSubmodule (Edge n) ℚ d ⊓
    ⨅ σ : Equiv.Perm (Fin n), LinearMap.ker
      ((MvPolynomial.rename (relabel σ)).toLinearMap - LinearMap.id)

noncomputable def restrictedPolynomials (n d : ℕ) :
    Submodule ℚ (PolynomialRing n ⧸ momentumIdeal n) :=
  (symmetricHomogeneous n d).map
    (Ideal.Quotient.mkₐ ℚ (momentumIdeal n)).toLinearMap

def Leafless (n d : ℕ) :=
  {a : Edge n → Fin (d + 1) //
    (∑ e, (a e).val) = d ∧
      ∀ v : Fin n, (∑ e : Edge n, if v ∈ e.val then (a e).val else 0) ≠ 1}

def graphIso (n d : ℕ) : Setoid (Leafless n d) where
  r a b := ∃ σ : Equiv.Perm (Fin n), ∀ e : Edge n, b.val (relabel σ e) = a.val e
  iseqv := by
    constructor
    · intro a
      refine ⟨Equiv.refl _, fun e => ?_⟩
      exact congrArg a.val (Subtype.ext (congrFun Sym2.map_id' e.val))
    · rintro a b ⟨σ, hσ⟩
      refine ⟨σ.symm, fun e => ?_⟩
      have he : relabel σ (relabel σ.symm e) = e := by
        apply Subtype.ext
        change (e.val.map σ.symm).map σ = e.val
        rw [← show Sym2.map (σ ∘ σ.symm) e.val = (e.val.map σ.symm).map σ from
          congrFun (Sym2.map_comp (g := σ) (f := σ.symm)) e.val]
        have hid : (σ : Fin n → Fin n) ∘ σ.symm = id := funext σ.apply_symm_apply
        rw [hid, Sym2.map_id]
        rfl
      simpa only [he] using (hσ (relabel σ.symm e)).symm
    · rintro a b c ⟨σ, hσ⟩ ⟨τ, hτ⟩
      refine ⟨σ.trans τ, fun e => ?_⟩
      have he : relabel (σ.trans τ) e = relabel τ (relabel σ e) := by
        apply Subtype.ext
        exact congrFun (Sym2.map_comp (g := τ) (f := σ)) e.val
      rw [he, hτ, hσ]

theorem main :
    ∀ d : ℕ, ∃ N : ℕ, 2 * d ≤ N ∧ ∀ n : ℕ, N ≤ n →
      Module.finrank ℚ (restrictedPolynomials n d) = Nat.card (Quotient (graphIso n d)) := by
  sorry

end OMA.S_oeis_a307316
