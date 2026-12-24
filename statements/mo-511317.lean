import Mathlib

/-!
# How does the realization-filtration differential in Higher Algebra Remark 1.2.4.4 become the normalized differential?

Source: https://mathoverflow.net/questions/511317
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source asks how Lurie's assertion in Higher Algebra
  Remark 1.2.4.4 (the isomorphisms `E(n)[-n] ≃ C_n` of
  Remark 1.2.4.3, for a simplicial object in a stable
  ∞-category and its realization filtration, are compatible
  with the differentials) is justified in detail. In degree
  `1`, with `A = X_0`, `B = X_1`, `s_0` the degeneracy,
  `C_1 ≃ cofib(s_0)` and the normalized differential induced
  by `d_0 - d_1` (which kills `s_0`), the question is whether
  the filtration differential `E(1)[-1] → E(0)` is the map
  `d₀-d₁` bar, i.e. whether after taking colimits it is
  determined by the difference of the two nullhomotopies of
  the connecting map `q : Q → A[1]` supplied by the retractions
  `d_0 s_0 ≃ 1 ≃ d_1 s_0`; whether there is a clean
  ∞-categorical proof in all degrees; and whether a reference
  writes this out. The comment (Rognes) cites Segal,
  Proposition 5.1 of *Classifying spaces and spectral
  sequences* (1968) for the cohomology-of-simplicial-spaces
  comparison. The answer (Son) gives the all-degrees proof:
  with `F_r` the `r`-skeleton colimit, `p_r : X_r → C_r` and
  `δ_r` the filtration differential under `E(r) ≃ C_r[r]`,
  the face maps give a map of filtrations from
  `X_n ⊗ |sk_r Δ^n|`; the top graded piece is `p_n[n]` and
  the codimension-one face pieces are `(p_{n-1} d_i)[n-1]`;
  the simplex-filtration boundary map, followed by quotient
  by the `(n-2)`-skeleton, has component of degree `(-1)^i`
  at the `i`-th face, giving
  `δ_n p_n = p_{n-1} Σ_i (-1)^i d_i`; and since `p_n` is split
  epi in `hC` (Remark 1.2.4.3), `δ_n` is the normalized
  differential. In degree `1` the pushout turns the
  connecting map into the loop `H_1^{-1}` followed by `H_0`,
  which represents `a` under
  `π₁Map(Q, A[1]) ≃ Hom_{hC}(Q, A)` where splitting by `d_1`
  gives `d_1 = (1, 0)`, `d_0 = (1, a)`, so `δ_1 = a` and
  `a p_1 = d_0 - d_1`. As the answer also notes, the
  filtration uses coherent diagram data in `C` while the
  induced differential depends only on the image in `hC`,
  matching the source's related point that the statement is
  not naturally formulable in a triangulated category alone.
  The main statement below is the answer's algebraic
  conclusion in degree `n ≥ 1`: the filtration differential
  is the unique map precomposing with the split epi `p_n`
  to `p_{n-1}` composed with the alternating sum of faces.
* Encoding: Mathlib has simplicial objects in 1-categories
  and a normalized chain complex for simplicial sets and
  split simplicial objects (Dold-Kan), but no stable
  ∞-categories, no realization filtrations of simplicial
  objects in them, and no Lurie Higher Algebra 1.2.4 theory
  (grep-verified). The objects of `hC`, written additively,
  and the maps `p_n`, `p_{n-1}`, the face maps and the
  filtration differential are therefore recorded concretely
  as additive-group homs (the homotopy-category shadow
  adopted in the answer), with the alternating sum of faces
  defined explicitly below. The two geometric inputs are
  recorded as fields: the key identity
  `δ_n ∘ p_n = p_{n-1} ∘ Σ (-1)^i d_i` (the boundary-degree
  computation) and split-epi-ness of `p_n` (Remark 1.2.4.3).
  The normalized differential is then derived, with
  uniqueness, by composing with a section of `p_n`.
-/

namespace OMA.S_mo_511317

/-- The alternating sum of face maps `Σ_i (-1)^i d_i`. -/
def altSumOfFaces {n : ℕ} {Xn Xnm1 : Type} [AddCommGroup Xn] [AddCommGroup Xnm1]
    (face : Fin (n + 1) → (Xn →+ Xnm1)) : Xn →+ Xnm1 :=
  ∑ i : Fin (n + 1), if Even i.val then face i else -face i

/-- Realization-filtration data in degree `n` at the level of
the homotopy category: the objects `X_n`, `X_{n-1}`, `C_n`,
`C_{n-1}`, the maps `p_n`, `p_{n-1}`, the face maps, and the
filtration differential, with the key identity and the
split-epi property of `p_n` as inputs. -/
structure RealizationData (n : ℕ) (Xn Xnm1 Cn Cnm1 : Type)
    [AddCommGroup Xn] [AddCommGroup Xnm1] [AddCommGroup Cn] [AddCommGroup Cnm1] where
  /-- The projection `p_n : X_n → C_n`. -/
  p : Xn →+ Cn
  /-- The projection `p_{n-1} : X_{n-1} → C_{n-1}`. -/
  pm1 : Xnm1 →+ Cnm1
  /-- The face maps `d_i : X_n → X_{n-1}`. -/
  face : Fin (n + 1) → (Xn →+ Xnm1)
  /-- The realization-filtration differential `δ_n`. -/
  filtDiff : Cn →+ Cnm1
  /-- Key identity from the boundary-degree computation:
  `δ_n ∘ p_n = p_{n-1} ∘ Σ_i (-1)^i d_i`. -/
  key : filtDiff.comp p = pm1.comp (altSumOfFaces face)
  /-- `p_n` is split epi in `hC` (Remark 1.2.4.3). -/
  splitEpi : ∃ sec : Cn →+ Xn, p.comp sec = AddMonoidHom.id Cn

/-- In degree `n ≥ 1` the filtration differential is the
normalized differential: it is given by
`p_{n-1} ∘ (Σ_i (-1)^i d_i) ∘ sec` for a section `sec` of
`p_n`, and it is the unique map satisfying the key identity. -/
theorem main :
    ∀ {n : ℕ} {Xn Xnm1 Cn Cnm1 : Type}
      [AddCommGroup Xn] [AddCommGroup Xnm1] [AddCommGroup Cn] [AddCommGroup Cnm1]
      (D : RealizationData n Xn Xnm1 Cn Cnm1),
      1 ≤ n →
      (∃ sec : Cn →+ Xn, D.p.comp sec = AddMonoidHom.id Cn ∧
        D.filtDiff = (D.pm1.comp (altSumOfFaces D.face)).comp sec) ∧
      (∀ δ' : Cn →+ Cnm1,
        δ'.comp D.p = D.pm1.comp (altSumOfFaces D.face) → δ' = D.filtDiff) := by
  sorry

end OMA.S_mo_511317
