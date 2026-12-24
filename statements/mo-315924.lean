import Mathlib

/-!
# Koszul-Tate Algebra of a Section and Extensions of Bundles

Source: https://mathoverflow.net/q/315924
- Question body: views the Koszul complex of a section `s` of a rank-`r` vector bundle `E`
  as a differential graded commutative algebra `K(s) = Sym(E^v[1])` with `E^v` in
  cohomological degree `-1`, asserts that a transverse (regular) section yields a
  resolution of the quotient ring `O_X`, and asks about the Koszul algebra `K(s')` of the
  image section `s'` under an extension `0 -> E -> E' -> F -> 0`.

What is formalized (over an arbitrary commutative ring `R`, affine/free-bundle model):
1. For any finite index type `I` with linear order (`Fin r`), the Koszul algebra
   `K(s) = (Finset (Fin r) -> R)` with exterior multiplication `e_S * e_T = koszulSign S T • e_{S ∪ T}`
   (when `Disjoint S T`, else `0`) and differential `d_s` of cohomological degree `+1`
   (sending `e_S` in degree `-|S|` to degree `-(|S| - 1)`):
   - Forms an associative, unital, graded-commutative `R`-algebra with `e_i * e_i = 0`.
   - Satisfies `d_s ∘ d_s = 0` and the graded Leibniz rule.
   - Characterizes `B^0(K(s)) = im(d_s : K^{-1} -> K^0)` as `{ a | IsHomogDeg 0 a ∧ a ∅ ∈ Ideal.span (Set.range s) }` (identifying `H^0(K(s))` with `R ⧸ Ideal.span (Set.range s)`).
2. Regular-sequence acyclicity:
   - If `s : Fin r -> R` is a regular sequence (each `s i` is nonzerodivisor on
     `R / (s 0, ..., s (i-1))`), then `H^{-k}(K(s)) = 0` for all `k ≥ 1`.
3. Extension `0 -> E -> E' -> F -> 0` (split free case `s' = (s, 0)` on `Fin (r + t)`):
   - The natural projection `K(s') -> K(s)` is a surjective homomorphism of graded-commutative
     dg `R`-algebras inducing an isomorphism on `H^0`.
   - If `s` is a regular sequence, `t ≥ 1`, and `Ideal.span (Set.range s) ≠ ⊤`,
     then `H^{-1}(K(s'))` is nontrivial (so `K(s')` is NOT acyclic and NOT a resolution of
     `R / (s)`), even though `B^0(K(s')) = B^0(K(s))` gives `H^0(K(s')) ≃ R / (s)`.
4. Concrete instance: for `R = MvPolynomial (Fin 2) k` over any field `k`, `s = ![X 0, X 1]`
   is a regular sequence with `K(s)` acyclic in degrees `k ≥ 1`, while extending by `0` to
   `![X 0, X 1, 0]` has `H^{-1} ≠ 0`.

What is NOT formalized:
- The full Kunneth direct-sum splitting of `H^{-k}(K(s'))` in degrees `k ≥ 2`, global
  projective-variety / vector-bundle sheafification over `P^n`, non-split extensions,
  and the Horrocks-Mumford abelian-surface example from the answer.

Conventions:
- Cohomological degree `-k` (`k : ℕ`) is represented by `IsHomogDeg k a`, meaning `a` is
  supported on subsets `S : Finset (Fin r)` of cardinality `k`.
- `koszulSign S T = (-1 : ℤ) ^ (invCount S T)` counts inversions `(a, b) ∈ S × T` with `b < a`.
- `IsExactAt s k` states that every homogeneous `k`-cycle is the differential of a homogeneous
  `(k + 1)`-element (equivalently `H^{-k}(K(s)) = 0`).

Credit: @yhay81
-/

namespace OMA.S_mo_315924

/-- Number of pairs `(a, b) ∈ S × T` with `b < a`. -/
def invCount {r : ℕ} (S T : Finset (Fin r)) : ℕ :=
  ((S ×ˢ T).filter fun p => p.2 < p.1).card

/-- Koszul sign `(-1)^{invCount S T}` in `ℤ`. -/
def koszulSign {r : ℕ} (S T : Finset (Fin r)) : ℤ :=
  (-1 : ℤ) ^ invCount S T

/-- Position sign `(-1)^{#{j ∈ S | j < i}}` in `ℤ`. -/
def eraseSign {r : ℕ} (S : Finset (Fin r)) (i : Fin r) : ℤ :=
  (-1 : ℤ) ^ (S.filter fun j => j < i).card

/-- Underlying `R`-module of the Koszul algebra on `Fin r`. -/
abbrev Koszul (r : ℕ) (R : Type) : Type := Finset (Fin r) → R

/-- Multiplication on the Koszul algebra `K(s)`. -/
def kMul {r : ℕ} {R : Type} [CommRing R] (a b : Koszul r R) : Koszul r R :=
  fun U => ∑ S ∈ U.powerset,
    if Disjoint S (U \ S) then (koszulSign S (U \ S) : R) * a S * b (U \ S) else 0

/-- Unit element `e_∅` of the Koszul algebra. -/
def kOne {r : ℕ} {R : Type} [CommRing R] : Koszul r R :=
  fun U => if U = ∅ then 1 else 0

/-- Basis element `e_S` of the Koszul algebra. -/
def kBasis {r : ℕ} {R : Type} [CommRing R] (S : Finset (Fin r)) : Koszul r R :=
  fun U => if U = S then 1 else 0

/-- Koszul differential `d_s` of cohomological degree `+1` (lowers `|S|` by `1`). -/
def kDiff {r : ℕ} {R : Type} [CommRing R] (s : Fin r → R) : Koszul r R →ₗ[R] Koszul r R where
  toFun a U := ∑ i : Fin r,
    if i ∈ U then 0 else (eraseSign (insert i U) i : R) * s i * a (insert i U)
  map_add' a b := by
    ext U
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  map_smul' c a := by
    ext U
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring

/-- Homogeneous degree `-k` condition: supported on subsets of cardinality `k`. -/
def IsHomogDeg {r : ℕ} {R : Type} [CommRing R] (k : ℕ) (a : Koszul r R) : Prop :=
  ∀ U : Finset (Fin r), U.card ≠ k → a U = 0

/-- Regular sequence predicate on `Fin r`. -/
def IsRegSeq {r : ℕ} {R : Type} [CommRing R] (s : Fin r → R) : Prop :=
  ∀ (i : Fin r) (x : R),
    s i * x ∈ Ideal.span { y : R | ∃ j : Fin r, j < i ∧ y = s j } →
    x ∈ Ideal.span { y : R | ∃ j : Fin r, j < i ∧ y = s j }

/-- Split extension section `s' = (s, 0)` on `Fin (r + t)`. -/
def extSection {r t : ℕ} {R : Type} [CommRing R] (s : Fin r → R) : Fin (r + t) → R :=
  fun i => if h : i.val < r then s ⟨i.val, h⟩ else 0

/-- Projection `K(s, 0) -> K(s)` killing all basis elements touching the last `t` indices. -/
def extProj {r t : ℕ} {R : Type} [CommRing R] : Koszul (r + t) R →ₗ[R] Koszul r R where
  toFun a U := a (U.image fun i => ⟨i.val, by omega⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exactness in degree `-k` (`k ≥ 1`): every homogeneous `k`-cycle is a boundary of a
    homogeneous `(k+1)`-element. -/
def IsExactAt {r : ℕ} {R : Type} [CommRing R] (s : Fin r → R) (k : ℕ) : Prop :=
  ∀ a : Koszul r R, IsHomogDeg k a → kDiff s a = 0 →
    ∃ b : Koszul r R, IsHomogDeg (k + 1) b ∧ kDiff s b = a

theorem main :
    (∀ (r : ℕ) (R : Type) [CommRing R] (s : Fin r → R),
      (∀ a b c : Koszul r R, kMul (kMul a b) c = kMul a (kMul b c)) ∧
      (∀ a : Koszul r R, kMul kOne a = a ∧ kMul a kOne = a) ∧
      (∀ S T : Finset (Fin r),
        kMul (kBasis S : Koszul r R) (kBasis T) =
          ((-1 : ℤ) ^ (S.card * T.card) : R) • kMul (kBasis T : Koszul r R) (kBasis S)) ∧
      (∀ i : Fin r, kMul (kBasis {i} : Koszul r R) (kBasis {i}) = 0) ∧
      (∀ (k : ℕ) (a : Koszul r R), IsHomogDeg (k + 1) a → IsHomogDeg k (kDiff s a)) ∧
      (∀ a : Koszul r R, kDiff s (kDiff s a) = 0) ∧
      (∀ (p q : ℕ) (a b : Koszul r R), IsHomogDeg p a → IsHomogDeg q b →
        kDiff s (kMul a b) =
          kMul (kDiff s a) b + ((-1 : ℤ) ^ p : R) • kMul a (kDiff s b)) ∧
      (∀ a : Koszul r R,
        (∃ b : Koszul r R, IsHomogDeg 1 b ∧ kDiff s b = a) ↔
          a ∅ ∈ Ideal.span (Set.range s) ∧ IsHomogDeg 0 a)) ∧
    (∀ (r : ℕ) (R : Type) [CommRing R] (s : Fin r → R),
      IsRegSeq s → ∀ k : ℕ, 1 ≤ k → IsExactAt s k) ∧
    (∀ (r t : ℕ) (R : Type) [CommRing R] (s : Fin r → R),
      Function.Surjective (extProj (r := r) (t := t) (R := R)) ∧
      (∀ a b : Koszul (r + t) R, extProj (kMul a b) = kMul (extProj a) (extProj b)) ∧
      extProj (r := r) (t := t) (R := R) kOne = kOne ∧
      (∀ a : Koszul (r + t) R, extProj (kDiff (extSection s) a) = kDiff s (extProj a)) ∧
      (IsRegSeq s → 1 ≤ t → Ideal.span (Set.range s) ≠ ⊤ →
        ¬ IsExactAt (extSection (t := t) s) 1)) ∧
    (∀ (k : Type) [Field k],
      let R := MvPolynomial (Fin 2) k
      let s : Fin 2 → R := ![MvPolynomial.X 0, MvPolynomial.X 1]
      IsRegSeq s ∧
      (∀ d : ℕ, 1 ≤ d → IsExactAt s d) ∧
      ¬ IsExactAt (extSection (t := 1) s) 1) := by
  sorry

end OMA.S_mo_315924
