import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# An anchor algorithm for strongly regular graph isomorphism

Source: https://mathoverflow.net/questions/426562
This answers the request for a useful algorithm, not a runtime claim for
the proposed patent. Use the classical distinguishing-set approach (see
On the Automorphism Groups of Strongly Regular Graphs I).
For parameters n,k,l,m, set D = 2(k - max(l,m)). If n^2 (n-D)^r < n^r,
there is a resolving tuple of r adjacency probes, by a union bound over
ordered distinct pairs. Tuple entries can repeat. Try images of a resolving
tuple in the other graph of the same order. Each trial forces at most one
vertex map by signatures. Check existence of each match and then adjacency.
The theorem gives an exact test using the signature table and the induced
edge table, with no permutation search within a trial.

The last example verifies a sharper one-bit refinement for the five-cycle:
individualizing vertex 0 and reading its adjacency row leaves a collision.
The adjacency row of vertex 2 separates all remaining pairs.
-/
namespace OMA.S_mo_426562
open Finset
variable {V : Type} [Fintype V]

def row (G : V → V → Bool) (x : V) := univ.filter fun z => G x z = true

def regular [DecidableEq V] (G : V → V → Bool) (k l m : ℕ) : Prop :=
  (∀ x, G x x = false) ∧ (∀ x y, G x y = G y x) ∧
  (∀ x, #(row G x) = k) ∧
  ∀ x y, x ≠ y → #(row G x ∩ row G y) = if G x y then l else m

def sig {r : ℕ} (G : V → V → Bool) (a : Fin r → V) (x : V) :=
  fun i => G x (a i)

def cycle (x y : Fin 5) : Bool := decide (x+1 = y ∨ y+1 = x)
def old (x : Fin 5) := (decide (x = 0),cycle x 0)

theorem main :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : V → V → Bool)
      (k l m r : ℕ), regular G k l m →
      let n := Fintype.card V
      n^2 * (n - 2*(k - max l m))^r < n^r →
      ∃ a : Fin r → V, Function.Injective (sig G a)) ∧
    (∀ (V W : Type) [Fintype V] [Fintype W] (G : V → V → Bool) (H : W → W → Bool)
      (r : ℕ) (a : Fin r → V), Fintype.card V = Fintype.card W →
      Function.Injective (sig G a) →
      ((∃ e : V ≃ W, ∀ x y, G x y = H (e x) (e y)) ↔
        ∃ b : Fin r → W, (∀ x, ∃ w, sig G a x = sig H b w) ∧
          ∀ x y u v, sig G a x = sig H b u → sig G a y = sig H b v → G x y = H u v)) ∧
    regular cycle 2 0 1 ∧ ¬ Function.Injective old ∧
    Function.Injective (fun x => (old x,cycle x 2)) := by sorry

end OMA.S_mo_426562
