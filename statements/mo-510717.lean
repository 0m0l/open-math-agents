import Mathlib

/-!
# What effects might be considered for each of the $(m,d)$ cases in EDMP?

Source: https://mathoverflow.net/questions/510717/what-effects-might-be-considered-for-each-of-the-m-d-cases-in-edmp
Credit: @chenyangsu

The question (Embedded Distance Multiplicity Problem, EDMP). Let `𝓜_{m,d}` be the set of smooth closed
(compact, boundaryless) `m`-manifolds smoothly embedded in `ℝ^d`, and for a positive integer `n` put
`F_{m,d}(n) = sup_{M ∈ 𝓜_{m,d}} min_{P ⊆ M, |P| = n} #{‖x - y‖ : x ≠ y ∈ P}`.
The first (and only precise) problem asked is: can genus, crosscap number and embedding mode
(for example a tubular trefoil knot, or a knotted net of tubes) affect `F_{2,d}(n)`?

Reading. `F_{2,d}(n)` itself is a supremum over all of `𝓜_{2,d}`, so the question asks whether the same
supremum, taken only over the surfaces of a given genus / crosscap number / embedding mode, depends on
that choice. For a connected closed surface `M ⊆ ℝ^d`, the data genus, crosscap number (orientability)
and embedding mode together are exactly its smooth ambient isotopy class: the class determines the
diffeomorphism type (hence genus and crosscap number) and the knotting. So the question is whether the
restricted value `F_{[M]}(n) := sup_{N ambient isotopic to M} min_{P ⊆ N, |P| = n} #distances(P)` is the
same for all connected closed surfaces `M` in `ℝ^d`. We state the answer `no` (it never depends on the
class); a disproof exhibits `d`, `n` and two connected closed surfaces whose classes give different
values, i.e. answers `yes`.

Conventions.
* `ℝ^d` is `EuclideanSpace ℝ (Fin d)` with its Euclidean distance `dist x y = ‖x - y‖`.
* `IsClosedSubmanifold m d M`: `M` is compact and every `x ∈ M` has a smooth slice chart, i.e. a
  partial homeomorphism `φ` of `ℝ^d`, smooth with smooth inverse on its (open) source and target, with
  `x` in its source and `φ (M ∩ source) = target ∩ (ℝ^m × 0)`. These are precisely the images of smooth
  embeddings of closed `m`-manifolds into `ℝ^d`. Connectedness is required separately (genus and
  crosscap number are invariants of connected surfaces); only `3 ≤ d` matters, since no closed surface
  embeds in `ℝ^d` for `d ≤ 2`.
* `AmbientIsotopic d M N`: there is a smooth `H : ℝ × ℝ^d → ℝ^d` with `H (0, ·) = id`, every `H (t, ·)` a
  diffeomorphism of `ℝ^d`, and `H (1, ·)` mapping `M` onto `N` (smooth ambient isotopy).
* `numDist P` is the number of distinct distances `‖x - y‖`, `x ≠ y ∈ P`; `minDist M n` is its minimum
  over `n`-point subsets `P ⊆ M` (attained, as a set of naturals); `restrictedF 𝓒 n` is the supremum of
  `minDist M n` over `M ∈ 𝓒` (attained: the values are at most `n ^ 2`). With `𝓒 = 𝓜_{2,d}` this is
  `F_{2,d}(n)` of the question.

Not formalized: the remaining parts of the post are not precise mathematical claims. The smooth-structure
part for `F_{4,d}(n)` is posed under the assumption that closed 4-manifolds admit uncountably many smooth
structures, which is false (there are only countably many compact smooth manifolds up to
diffeomorphism), and the parts about whether determining `F_{4,d}(n)` requires enumerating
classifications, or whether separation of `ℝ^d` by hypersurfaces is a key to some aspect of the
problem, are methodological.
-/

open scoped ContDiff

namespace OMA.S_mo_510717

/-- Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `M ⊆ ℝ^d` is a smooth closed (compact, boundaryless) embedded `m`-dimensional submanifold:
`M` is compact and around each of its points there is a smooth slice chart of `ℝ^d` carrying `M`
onto the coordinate plane `ℝ^m × 0`. -/
def IsClosedSubmanifold (m d : ℕ) (M : Set (E d)) : Prop :=
  IsCompact M ∧ ∀ x ∈ M, ∃ φ : PartialHomeomorph (E d) (E d),
    x ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
    φ '' (M ∩ φ.source) = φ.target ∩ {y | ∀ i : Fin d, m ≤ (i : ℕ) → y i = 0}

/-- `N` is smoothly ambient isotopic to `M` in `ℝ^d`. -/
def AmbientIsotopic (d : ℕ) (M N : Set (E d)) : Prop :=
  ∃ H : ℝ × E d → E d, ContDiff ℝ ∞ H ∧ (∀ x, H (0, x) = x) ∧
    (∀ t : ℝ, ∃ G : E d → E d, ContDiff ℝ ∞ G ∧
      Function.LeftInverse G (fun x => H (t, x)) ∧ Function.RightInverse G (fun x => H (t, x))) ∧
    (fun x => H (1, x)) '' M = N

open Classical in
/-- The number of distinct distances `‖x - y‖`, `x ≠ y`, among the points of `P`. -/
noncomputable def numDist {d : ℕ} (P : Finset (E d)) : ℕ :=
  (P.offDiag.image (fun p => dist p.1 p.2)).card

/-- `min_{P ⊆ M, |P| = n} numDist P`. -/
noncomputable def minDist {d : ℕ} (M : Set (E d)) (n : ℕ) : ℕ :=
  sInf {k | ∃ P : Finset (E d), (P : Set (E d)) ⊆ M ∧ P.card = n ∧ numDist P = k}

/-- The EDMP value restricted to a family `𝓒` of subsets of `ℝ^d`:
`sup_{M ∈ 𝓒} min_{P ⊆ M, |P| = n} numDist P`. -/
noncomputable def restrictedF {d : ℕ} (𝓒 : Set (Set (E d))) (n : ℕ) : ℕ :=
  sSup {k | ∃ M ∈ 𝓒, minDist M n = k}

/-- Genus, crosscap number and embedding mode do not affect `F_{2,d}(n)`: for every `d ≥ 3`, every
`n ≥ 1` and all connected closed smooth surfaces `M, M'` in `ℝ^d`, the EDMP value restricted to the
ambient isotopy class of `M` equals the one restricted to the class of `M'`. -/
theorem main :
    ∀ d : ℕ, 3 ≤ d → ∀ n : ℕ, 0 < n → ∀ M M' : Set (E d),
      IsClosedSubmanifold 2 d M → IsConnected M →
      IsClosedSubmanifold 2 d M' → IsConnected M' →
      restrictedF {N | IsClosedSubmanifold 2 d N ∧ AmbientIsotopic d M N} n =
        restrictedF {N | IsClosedSubmanifold 2 d N ∧ AmbientIsotopic d M' N} n := by
  sorry

end OMA.S_mo_510717
