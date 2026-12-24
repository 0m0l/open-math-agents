import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Sort

/-!
# Chromatic noncommutative symmetric functions of oriented paths

Sources: Hao and Zhu, *The chromatic noncommutative symmetric function of
oriented trees*, Definition 2.1 and Section 4,
https://arxiv.org/html/2606.03436v3; open question,
https://mathdb.com/p/375071/the-conjecture-that-chromatic-noncommutative-symmetric-funct.

A path with `n` edges is indexed from `0` to `n`. We represent the chromatic
noncommutative symmetric function by its signed coefficients in the first-kind
power sum basis. Each retained edge set gives a composition: list its
component sizes in decreasing order of total degree in the original digraph,
breaking ties by decreasing size. Equal degree and size need no further
ordering, since exchanging those components leaves the composition unchanged.
-/

open scoped BigOperators

namespace OMA.S_hao_zhu_oriented_path_cnsf

/-- `true` orients edge `i` from vertex `i` to `i+1`. -/
def Arrow {n : ℕ} (orient : Fin n → Bool) (u v : Fin (n + 1)) : Prop :=
  ∃ i : Fin n,
    if orient i then u.val = i.val ∧ v.val = i.val + 1
    else v.val = i.val ∧ u.val = i.val + 1

/-- All edges between `u` and `v` are retained, in either order. -/
def SameBlock {n : ℕ} (keep : Fin n → Bool) (u v : Fin (n + 1)) : Prop :=
  ∀ i : Fin n, min u.val v.val ≤ i.val → i.val < max u.val v.val → keep i = true

/-- The least vertex of the component containing `u`. -/
def IsStart {n : ℕ} (keep : Fin n → Bool) (u : Fin (n + 1)) : Prop :=
  ∀ v : Fin (n + 1), SameBlock keep u v → u.val ≤ v.val

/-- Total degree of a component is outgoing minus incoming in the full path. -/
noncomputable def blockData {n : ℕ} (orient keep : Fin n → Bool)
    (u : Fin (n + 1)) : ℤ × ℕ := by
  classical
  let vertices := Finset.univ.filter (SameBlock keep u)
  exact ((∑ v ∈ vertices, (((Finset.univ.filter (Arrow orient v)).card : ℤ) -
    ((Finset.univ.filter (fun w => Arrow orient w v)).card : ℤ))), vertices.card)

/-- The sizes of the spanning components, in the order defining the CNSF. -/
noncomputable def composition {n : ℕ} (orient keep : Fin n → Bool) : List ℕ := by
  classical
  let starts := (List.ofFn (fun u : Fin (n + 1) => u)).filter (fun u => decide (IsStart keep u))
  let data := starts.map (blockData orient keep)
  exact (data.mergeSort (fun a b => decide (b.1 < a.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2)))).map Prod.snd

/-- Coefficient indexed by a list of part sizes in the first-kind power sum basis. -/
noncomputable def coeff {n : ℕ} (orient : Fin n → Bool) (parts : List ℕ) : ℤ := by
  classical
  exact ∑ keep : Fin n → Bool,
    if composition orient keep = parts then
      (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin n => keep i = true)).card
    else 0

theorem main : ∀ (n m : ℕ) (left : Fin n → Bool) (right : Fin m → Bool),
    (∀ parts : List ℕ, coeff left parts = coeff right parts) →
    ∃ e : Fin (n + 1) ≃ Fin (m + 1),
      ∀ u v : Fin (n + 1), Arrow left u v ↔ Arrow right (e u) (e v) := by
  sorry

end OMA.S_hao_zhu_oriented_path_cnsf
