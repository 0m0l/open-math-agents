import Mathlib.Init

/-!
Question 2. A graph modification that works uniformly over finite fields.
Use a connected graph on n vertices with m≥1 oriented edges. Put x at
vertices and y at edges. For any graph polynomial F on vertex labels
(for instance a signed spanning-tree sum with the edge variables
specialized to products of endpoint variables), count zeros of

   F(x) − F(const x₀) + Σ_e (x_head(e)−x_tail(e)) y_e.

Connectivity is expressed by the usual constant-on-edges test. The
polynomial count is q^(m+1)+(q^n−q)q^(m−1). Indeed, on the q diagonal
labelings all q^m edge labelings work. For every other labeling we
construct a bijection of the solution fiber with a coordinate hyperplane
in edge space (one coordinate fixed at zero, m−1 free). The result works
even for arbitrary F as a function, and includes characteristic two.
-/
namespace OMA.S_mo_470195
open Lean.Grind
variable {K : Type} [Field K]

def dot : {m : Nat} → (Fin m → K) → (Fin m → K) → K
  | 0, _, _ => 0
  | _+1, a, y => a 0 * y 0 + dot (fun i => a i.succ) (fun i => y i.succ)

def patch {m : Nat} (y : Fin m → K) (i : Fin m) (c : K) : Fin m → K :=
  fun j => if j = i then c else y j

def eqn {n m : Nat} (l r : Fin m → Fin n) (o : Fin n)
    (F : (Fin n → K) → K) (x : Fin n → K) (y : Fin m → K) : Prop :=
  dot (fun j => x (l j) - x (r j)) y = F (fun _ => x o) - F x

theorem main : ∀ {K : Type} [Field K] {n m : Nat}
    (l r : Fin m → Fin n) (o : Fin n) (F : (Fin n → K) → K),
    (∀ x : Fin n → K, (∀ i, x (l i) = x (r i)) → ∀ j, x j = x o) →
    ∀ x : Fin n → K,
      ((∀ j, x j = x o) → ∀ y, eqn l r o F x y) ∧
      (¬(∀ j, x j = x o) →
        ∃ (i : Fin m) (solve : (Fin m → K) → (Fin m → K)),
          (∀ y, y i = 0 → eqn l r o F x (solve y) ∧ patch (solve y) i 0 = y) ∧
          (∀ y, eqn l r o F x y → patch y i 0 i = 0 ∧ solve (patch y i 0) = y)) := by
  sorry
end OMA.S_mo_470195
