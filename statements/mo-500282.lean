import Mathlib

/-!
# A question about the length function in affine Weyl groups
Source: https://mathoverflow.net/questions/500282
Credit: @Aryan-Poonacha
Given $x$, $y\in W$, does there exist $z \in W$ such that the length of $xzy$ is the sum of the lengths of $x$, $y$, $z$? Here, the length function is in terms of the $n$ generators $w_0,\dots,w_{n-1}$.
There was no accepted answer on 2026-11-29. In his update of 2025-09-14,
Dave Benson reports Matthew Dyer's affirmative answer by an automaton argument.
Benson's comments on 2025-09-12 identify the chambers with total orders.
Only the Lean formalization is this submission's own. The proof uses the
coordinate model of affine type A. Other affine types and the nilCoxeter
algebra consequence in the update are left out.
For n = k+2 use the sum-zero translation lattice and coordinate permutations, with coordinates scaled by n.
The orbit point (0,1,…,n−1) determines the element. Length minimizes words in the cyclic simple reflections.
-/
namespace OMA.S_mo_500282

open scoped BigOperators

def Weyl (k : ℕ) :=
  {w : (Fin (k + 2) → ℤ) × Equiv.Perm (Fin (k + 2)) // ∑ i, w.1 i = 0}

def basePoint (k : ℕ) (i : Fin (k + 2)) : ℤ := (i.val : ℤ)

def act {k : ℕ} (w : Weyl k) (v : Fin (k + 2) → ℤ) (i : Fin (k + 2)) : ℤ :=
  ((k + 2 : ℕ) : ℤ) * w.val.1 i + v (w.val.2 i)

def simpleStep {k : ℕ} (i : Fin (k + 2)) (v : Fin (k + 2) → ℤ)
    (j : Fin (k + 2)) : ℤ :=
  let h : Fin (k + 2) := i + 1
  let t : ℤ := if i.val + 1 = k + 2 then ((k + 2 : ℕ) : ℤ) else 0
  if j = i then v h + t else if j = h then v i - t else v j

noncomputable def wordLengthAt {k : ℕ} (v : Fin (k + 2) → ℤ) : ℕ :=
  sInf {m : ℕ | ∃ l : List (Fin (k + 2)), l.length = m ∧
    l.foldr (simpleStep (k := k)) (basePoint k) = v}

theorem main : ∀ (k : ℕ) (x y : Weyl k),
    ∃ z : Weyl k,
      wordLengthAt (act x (act z (act y (basePoint k)))) =
        wordLengthAt (act x (basePoint k)) + wordLengthAt (act y (basePoint k)) +
        wordLengthAt (act z (basePoint k)) := by
  sorry

end OMA.S_mo_500282
