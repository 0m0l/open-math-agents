import Mathlib

/-!
# Generalized manifolds similar to stratifolds (the two smoothness definitions on the local model)

Source: https://mathoverflow.net/questions/509544 (Vertvolt, 26 March 2026)
Credit: @sobrien032

Question 1: “Definition of Smooth Functions: how should the sheaf of smooth functions
$\mathcal{C}^\infty$ be defined ?” Vertvolt clarifies in a comment: “I want corners to essentially
standard that is smooth equals being smooth on each face separately (I don't know if it is
equivalent to extension definition).”

Scope: narrower than the question. main states the equivalence between facewise smoothness and local ambient smooth extendibility for real-valued functions on Euclidean-open patches of S_n in every finite dimension. The enlarged topology, compatibility with chart transitions, the global sheaf on M, pseudogroups, and comparison with Kreck’s stratifolds are outside its scope.

`main` states the affirmative answer to the equivalence in the comment clarifying Question 1.

Conventions:
* The ambient Euclidean space is `Fin n → ℝ`. Each `face n i` has nonnegative coordinates and
  coordinate `i` equal to zero. Their union `boundary n` is `S_n`. The statement includes the
  empty model for `n = 0` and the one-point model for `n = 1`.
* The function is defined on `U ∩ boundary n`, for `U` ambient open. This represents every
  relatively Euclidean-open subset of `S_n`, including the whole model when `U = Set.univ`.
* On a face, smoothness means local `C^∞` extendibility at every point of its intersection with
  the patch, including points where several faces meet. An extension in the face's coordinate
  hyperplane gives an ambient extension by composing with the linear projection `P_i` that
  sets coordinate `i` to zero. Conversely, an ambient extension restricts smoothly to that
  hyperplane. `LocallyExtendsSmoothly` thus uses ambient Euclidean-open neighborhoods for both
  predicates. Agreement on `Set.univ` means agreement on the entire function domain wherever
  the local extension is defined.
* If `F` extends the previously treated faces and `G_i` extends face `i`, the gluing formula is
  `F + G_i ∘ P_i - F ∘ P_i`. On face `i`, the projection fixes each point. On an earlier face,
  the projection lands in its intersection with face `i`, where the two extensions agree.
  At the chosen center the projection is fixed, so the neighborhood can be shrunk for all
  three terms. Faces missing the center can be excluded because they are closed.
* This resolves the local comparison of two candidate definitions. The question's broader
  requests concern the atlas and the resulting global structure, beyond this equivalence.
-/

namespace OMA.S_mo_509544

open scoped ContDiff

/-- Coordinate face `i` of the nonnegative orthant. -/
def face (n : ℕ) (i : Fin n) : Set (Fin n → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ x i = 0}

/-- The nonnegative orthant with its strictly positive part removed. -/
def boundary (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ i, x ∈ face n i}

/-- A smooth ambient extension near every point of the function domain lying in `s`. -/
def LocallyExtendsSmoothly {n : ℕ} {D : Set (Fin n → ℝ)}
    (f : D → ℝ) (s : Set (Fin n → ℝ)) : Prop :=
  ∀ x : D, x.val ∈ s →
    ∃ (V : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ),
      IsOpen V ∧ x.val ∈ V ∧ ContDiffOn ℝ ∞ g V ∧
        ∀ y : D, y.val ∈ V → y.val ∈ s → g y.val = f y

/-- Facewise smoothness agrees with local ambient smooth extendibility. -/
theorem main : ∀ (n : ℕ) (U : Set (Fin n → ℝ)), IsOpen U →
    ∀ f : (U ∩ boundary n : Set (Fin n → ℝ)) → ℝ,
      (∀ i : Fin n, LocallyExtendsSmoothly f (face n i)) ↔
        LocallyExtendsSmoothly f Set.univ := by
  sorry

end OMA.S_mo_509544
