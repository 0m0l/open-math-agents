import Mathlib

/-!
# Binary and graphic matroids with prescribed independent sets

Source: https://mathoverflow.net/questions/26294
Credit: @romechenko

A binary cover of rank at most r is equivalent to a kernel of codimension
at most r avoiding nonzero vectors supported on the prescribed sets.
A graphic cover can be represented by edge incidence vectors on r+1
vertices, allowing loops and parallel edges. When the prescribed sets
are singletons and the pairs of a graph, these two cover problems
are exactly coloring with 2^r-1 and (r+1 choose 2) colors, respectively.
-/

namespace OMA.S_mo_26294

def HasBinaryCover {n : ℕ} (B : Set (Set (Fin n))) (r : ℕ) : Prop :=
  ∃ v : Fin n → Fin r → ZMod 2,
    ∀ S ∈ B, LinearIndependent (ZMod 2) (fun i : S => v i)

def HasGraphicCover {n : ℕ} (B : Set (Set (Fin n))) (r : ℕ) : Prop :=
  ∃ a b : Fin n → Fin (r + 1),
    ∀ S ∈ B, LinearIndependent (ZMod 2) (fun (i : S) (j : Fin (r + 1)) =>
      ((if a i = j then 1 else 0) + (if b i = j then 1 else 0) : ZMod 2))

def singletonAndEdgeSets {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Set (Fin n)) :=
  {S | (∃ i, S = {i}) ∨ ∃ i j, G.Adj i j ∧ S = {i, j}}

theorem main :
    (∀ (n r : ℕ) (B : Set (Set (Fin n))), HasBinaryCover B r ↔
      ∃ K : Submodule (ZMod 2) (Fin n → ZMod 2),
        Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ K) ≤ r ∧
          ∀ S ∈ B, ∀ x ∈ K, (∀ i ∉ S, x i = 0) → x = 0) ∧
    (∀ (n r : ℕ) (G : SimpleGraph (Fin n)),
      (HasBinaryCover (singletonAndEdgeSets G) r ↔ G.Colorable (2 ^ r - 1)) ∧
      (HasGraphicCover (singletonAndEdgeSets G) r ↔ G.Colorable ((r + 1).choose 2))) := by
  sorry

end OMA.S_mo_26294
