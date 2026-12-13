import Mathlib

/-!
# The chromatic quasisymmetric function distinguishes directed trees

Source: https://arxiv.org/abs/2201.11763
Credit: Sudharsan Rajendiran

Conjecture from J.-C. Aval, K. Djenabou, P. R. W. McNamara, Quasisymmetric functions distinguishing
trees (arXiv:2201.11763): as a quasisymmetric analogue of Stanley's tree conjecture, the chromatic
quasisymmetric function of Shareshian-Wachs and Ellzey distinguishes directed trees, i.e. two
directed trees with the same chromatic quasisymmetric function are isomorphic.

Conventions: a directed tree on `Fin n` is an asymmetric relation `D` (an orientation: `D u v` means
an arc `u → v`) whose underlying simple graph is a tree. Ellzey's chromatic quasisymmetric function
is `X_D(x, t) = ∑_κ t^{asc(κ)} ∏_v x_{κ(v)}`, summed over proper colorings `κ` with positive
integer colors, where `asc(κ)` counts the arcs `u → v` with `κ(u) < κ(v)`. Two such functions
(quasisymmetric with coefficients in `ℤ[t]`) are equal iff their specializations to `N` variables
agree for every `N`; we state equality in that finite form, with colorings `V → Fin N`.
The two trees are allowed different vertex counts `n` and `m`.
-/

namespace OMA.S_arxiv_2201_11763

/-- `D` is a directed tree: an orientation (asymmetric relation) whose underlying graph is a tree. -/
def IsDirTree {n : ℕ} (D : Fin n → Fin n → Prop) : Prop :=
  (∀ u v, D u v → ¬ D v u) ∧ (SimpleGraph.fromRel D).IsTree

open Classical in
/-- The number of ascents of a coloring `κ`: arcs `u → v` of `D` with `κ u < κ v`. -/
noncomputable def asc {n N : ℕ} (D : Fin n → Fin n → Prop) (κ : Fin n → Fin N) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => D p.1 p.2 ∧ κ p.1 < κ p.2)).card

open Classical in
/-- The chromatic quasisymmetric function of `D` specialized to `N` variables, with coefficients
in `ℤ[t]`: the sum over proper colorings `κ : Fin n → Fin N` of `t^{asc(κ)} ∏_v x_{κ(v)}`. -/
noncomputable def chromQuasi {n : ℕ} (D : Fin n → Fin n → Prop) (N : ℕ) :
    MvPolynomial (Fin N) (Polynomial ℤ) :=
  ∑ κ ∈ (Finset.univ : Finset (Fin n → Fin N)).filter (fun κ => ∀ u v, D u v → κ u ≠ κ v),
    MvPolynomial.C (Polynomial.X ^ asc D κ) * ∏ v, MvPolynomial.X (κ v)

theorem main :
    ∀ (n m : ℕ) (D : Fin n → Fin n → Prop) (E : Fin m → Fin m → Prop),
      IsDirTree D → IsDirTree E → (∀ N : ℕ, chromQuasi D N = chromQuasi E N) →
        ∃ e : Fin n ≃ Fin m, ∀ u v, D u v ↔ E (e u) (e v) := by
  sorry

end OMA.S_arxiv_2201_11763
