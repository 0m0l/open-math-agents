import Mathlib

/-!
# A hyperbolic group whose walk law on a sphere is exponentially far from uniform

Source: https://mathoverflow.net/questions/474143
Credit: @pankajarm

The question: for the simple random walk `X_n` on a Cayley graph of a non-elementary hyperbolic
group, how far from uniform is the law of `X_n` conditioned on the sphere of radius about
`v n` (`v` the drift)? It asks in particular for simple examples where it is far from uniform.

We answer the example part. The group is `F × H` with `F` free on the letters
`Alph = Fin 2 ⊕ Fin 1024` and `H` any finite group with at least `2^80` elements; it contains
the free group `F` as a subgroup of finite index, so it is non-elementary hyperbolic.
The symmetric generating set is indexed by the type `Move H`:
* a heavy letter `a ∈ Fin 2` with an exponent sign, paired with an arbitrary `h ∈ H`;
* a light letter `a ∈ Fin 1024` with an exponent sign, paired with the identity of `H`;
* a vertical move `(1, h)` with `h ≠ 1`.

Reading choices.
* Simple random walk: each step is uniform on `Move H`, so a walk of length `n` is a function
  `Fin n → Move H`, all `|Move H|^n` of them equally likely; `X_n` is the ordered product.
* We show that `mv` is injective with symmetric image avoiding the identity, and that the image
  generates the group, so it really is a simple random walk on a Cayley graph.
* Word length `wordLen` is the least number of moves reaching a point; `sphere H l` is the
  (finite) set of points at word length exactly `l`.
* The drift: the expected word length after `n` steps lies in `[n/3, n]` for every `n`, so `v`
  lies in `[1/3, 1]`. We cover every radius `l` with `l ≤ n ≤ 4 l`, hence any rounding of
  `v n` once `n` is large.
* Far from uniform: on the event `wordLen X_n = l` (which has positive probability) there is a
  set `A` of the sphere with conditional probability at least `1 - 2^(-n)` and uniform
  measure on the sphere at most `|H| 2^(-l)`. So the total variation distance between the
  conditioned law and the uniform law on the sphere is at least `1 - 2^(-n) - |H| 2^(-l)`,
  which tends to `1` exponentially fast.
-/

namespace OMA.S_mo_474143

/-- The free letters: two heavy ones and 1024 light ones. -/
abbrev Alph := Fin 2 ⊕ Fin 1024

/-- The group `F(Alph) × H`. -/
abbrev Grp (H : Type) := FreeGroup Alph × H

/-- Indices of the generators: heavy letter with sign and a fiber element, light letter with
sign, or a nontrivial vertical element. -/
abbrev Move (H : Type) [One H] := ((Fin 2 × Bool) × H) ⊕
  ((Fin 1024 × Bool) ⊕ {h : H // h ≠ 1})

/-- One signed free letter (`true` = the letter, `false` = its inverse). -/
def ltr (a : Alph) (b : Bool) : FreeGroup Alph := FreeGroup.mk [(a, b)]

/-- The generator attached to a move. -/
def mv {H : Type} [Group H] : Move H → Grp H
  | .inl ((a, b), h) => (ltr (.inl a) b, h)
  | .inr (.inl (a, b)) => (ltr (.inr a) b, 1)
  | .inr (.inr h) => (1, h.val)

/-- The endpoint of a walk: the ordered product of its generators. -/
def endpt {H : Type} [Group H] {n : ℕ} (p : Fin n → Move H) : Grp H :=
  (List.ofFn fun i => mv (p i)).prod

/-- Word length with respect to the generators `mv`. -/
noncomputable def wordLen {H : Type} [Group H] (x : Grp H) : ℕ :=
  sInf {k | ∃ p : Fin k → Move H, endpt p = x}

variable (H : Type) [Group H] [Fintype H] [DecidableEq H]

/-- The sphere of radius `l` around the identity. -/
noncomputable def sphere (l : ℕ) : Finset (Grp H) :=
  (Finset.univ.image fun p : Fin l → Move H => endpt p).filter fun x => wordLen x = l

/-- Expected word length of `X_n`. -/
noncomputable def meanLen (n : ℕ) : ℝ :=
  (∑ p : Fin n → Move H, (wordLen (endpt p) : ℝ)) / (Fintype.card (Move H) : ℝ) ^ n

/-- Walks of length `n` ending on the sphere of radius `l`. -/
noncomputable def walksOn (n l : ℕ) : Finset (Fin n → Move H) :=
  Finset.univ.filter fun p => wordLen (endpt p) = l

/-- `P(X_n ∈ A | wordLen X_n = l)`. -/
noncomputable def condProb (n l : ℕ) (A : Finset (Grp H)) : ℝ :=
  (((walksOn H n l).filter fun p => endpt p ∈ A).card : ℝ) / (walksOn H n l).card

theorem main :
    ∀ (H : Type) [Group H] [Fintype H] [DecidableEq H], 2 ^ 80 ≤ Fintype.card H →
      Function.Injective (mv (H := H)) ∧
      (∀ s : Move H, mv s ≠ 1 ∧ (mv s)⁻¹ ∈ Set.range (mv (H := H))) ∧
      Subgroup.closure (Set.range (mv (H := H))) = ⊤ ∧
      (∀ n : ℕ, (n : ℝ) / 3 ≤ meanLen H n ∧ meanLen H n ≤ n) ∧
      ∀ n l : ℕ, 0 < l → l ≤ n → n ≤ 4 * l →
        0 < (walksOn H n l).card ∧ (sphere H l).Nonempty ∧
        ∃ A : Finset (Grp H), A ⊆ sphere H l ∧
          1 - (1 / 2 : ℝ) ^ n ≤ condProb H n l A ∧
          (A.card : ℝ) / (sphere H l).card ≤ Fintype.card H * (1 / 2 : ℝ) ^ l := by
  sorry

end OMA.S_mo_474143
