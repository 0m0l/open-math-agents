import Mathlib

/-!
# Bestvina's PL Morse Theory: Passing a Single Critical Vertex

Source: https://mathoverflow.net/q/137214
Location: Answer (score 1) giving a brief account of Bestvina's PL Morse theory, specifically
its main theorem on crossing a single vertex `v` in an interval `[a, b]`.

Statement:
Let `K` be a finite abstract simplicial complex on a finite vertex set `V` (a downward-closed
family of finite subsets of `V`) with geometric realization
`|K| = {x : V → ℝ | (∀ u, 0 ≤ x u) ∧ (∑ u, x u = 1) ∧ ∃ σ ∈ K, ∀ u, 0 < x u → u ∈ σ}`
(with the subspace topology from `V → ℝ`).
Let `f : V → ℝ` be a PL Morse function on `K`, extended affinely to `|K|` by
`F(x) = ∑ u, x u * f u`: it is nonconstant on every `1`-simplex (hence on every positive-
dimensional simplex), and the vertex image `f(V)` is finite and hence discrete.
Suppose `a < b` and `v : V` is a vertex of `K` (`{v} ∈ K`) with `f v = b` that is the unique
vertex with value in `[a, b]` (so every `u ≠ v` satisfies `f u < a ∨ b < f u`).
Define:
- the level set `A = {x ∈ |K| | F(x) = a}`,
- the slab `B = {x ∈ |K| | a ≤ F(x) ≤ b}`,
- the descending link `L = Lk⁻_f(v) = {y ∈ |K| | y v = 0 ∧ (∀ u, 0 < y u → f u < b) ∧ ∃ σ, insert v σ ∈ K ∧ ∀ u, 0 < y u → u ∈ σ}`.

Then `B` is homotopy equivalent rel `A` to `A` attached with the cone on `L` along the
explicit radial attaching map `att : L → A`,
`att(y)(u) = ((a - F(y)) / (b - F(y))) * [u = v] + ((b - a) / (b - F(y))) * y(u)`.
Specifically, forming the adjunction space `Q = Quot r` from `A ⊕ (Unit ⊕ (L × [0, 1]))`
by identifying `(y, 1) ~ ()` (cone apex) and `(y, 0) ~ att(y)` (attaching map), there exist
continuous maps `g : B → Q`, `h : Q → B`, and a continuous homotopy `H : B × [0, 1] → B`
such that `g ∘ h = id`, `H(x, 0) = x`, `H(x, 1) = h(g(x))`, and `g`, `h`, `H(·, t)` fix `A`
pointwise. (In fact `h` embeds `Q` homeomorphically onto the strong deformation retract
`A ∪ {x ∈ B | ∀ u, b < f u → x u = 0}` of `B`.)

What is not formalized:
The question asks generally about analogues of singularity theory in TOP/PL/Lipschitz
categories, and the answer also mentions polyhedral cell complexes (arbitrary convex cells
rather than simplices). Here we formalize the main theorem from the answer for finite
abstract simplicial complexes (and note it also covers the case `L = ∅`, where the cone is
a single point corresponding to the local minimum vertex `v`).

Credit: @yhay81
-/

namespace OMA.S_mo_137214

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Set (Finset V))
      (_hK_down : ∀ {σ τ : Finset V}, σ ∈ K → τ ⊆ σ → τ ∈ K)
      (f : V → ℝ)
      (_hf_edge : ∀ {u w : V}, ({u, w} : Finset V) ∈ K → u ≠ w → f u ≠ f w)
      (a b : ℝ) (_hab : a < b) (v : V) (_hv_mem : ({v} : Finset V) ∈ K)
      (_hfv : f v = b) (_huniq : ∀ u : V, u ≠ v → f u < a ∨ b < f u),
      let carrier : Set (V → ℝ) :=
        {x | (∀ u, 0 ≤ x u) ∧ (∑ u, x u = 1) ∧ ∃ σ ∈ K, ∀ u, 0 < x u → u ∈ σ}
      let F : (V → ℝ) → ℝ := fun x => ∑ u, x u * f u
      let A : Set (V → ℝ) := {x | x ∈ carrier ∧ F x = a}
      let B : Set (V → ℝ) := {x | x ∈ carrier ∧ a ≤ F x ∧ F x ≤ b}
      let L : Set (V → ℝ) :=
        {y | y ∈ carrier ∧ y v = 0 ∧ (∀ u, 0 < y u → f u < b) ∧
          ∃ σ : Finset V, insert v σ ∈ K ∧ ∀ u, 0 < y u → u ∈ σ}
      ∃ (att : L → A),
        Continuous att ∧
        (∀ (y : L) (u : V),
          (att y).1 u =
            ((a - F y.1) / (b - F y.1)) * (if u = v then 1 else 0) +
            ((b - a) / (b - F y.1)) * y.1 u) ∧
        let I := Set.Icc (0 : ℝ) 1
        let r : (A ⊕ (Unit ⊕ (L × I))) → (A ⊕ (Unit ⊕ (L × I))) → Prop := fun p q =>
          (∃ y : L,
            p = Sum.inr (Sum.inr (y, ⟨1, zero_le_one, le_rfl⟩)) ∧
            q = Sum.inr (Sum.inl ())) ∨
          (∃ y : L,
            p = Sum.inr (Sum.inr (y, ⟨0, le_rfl, zero_le_one⟩)) ∧
            q = Sum.inl (att y))
        ∃ (g : B → Quot r) (h : Quot r → B) (H : B × I → B),
          Continuous g ∧ Continuous h ∧ Continuous H ∧
          (∀ z : Quot r, g (h z) = z) ∧
          (∀ x : B, H (x, ⟨0, le_rfl, zero_le_one⟩) = x) ∧
          (∀ x : B, H (x, ⟨1, zero_le_one, le_rfl⟩) = h (g x)) ∧
          (∀ (x : B) (hxA : x.1 ∈ A),
            g x = Quot.mk r (Sum.inl ⟨x.1, hxA⟩) ∧
            h (Quot.mk r (Sum.inl ⟨x.1, hxA⟩)) = x ∧
            ∀ t : I, H (x, t) = x) := by
  sorry

end OMA.S_mo_137214
