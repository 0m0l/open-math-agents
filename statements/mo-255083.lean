import Mathlib

/-!
# Isomorphisms between minimal A-infinity algebras having identical k-truncations

Source: https://mathoverflow.net/questions/255083
Credit: @Andyi955

Let `A_m = (A, 0, m_2, m_3, ...)` and `A_n = (A, 0, n_2, n_3, ...)` be two minimal
`A_∞`-structures on a graded vector space `A`. Assume that:
  (i) `A_m` and `A_n` are isomorphic as `A_∞`-algebras, and
  (ii) `A_m` and `A_n` have the same `k`-truncation, i.e., `m_2 = n_2, ..., m_k = n_k`.

The question asks whether there must exist an `A_∞`-isomorphism between `A_m` and `A_n`
of the form `(id, 0, ..., 0, f_k, f_{k+1}, ...)`.

Translation choices.
* The underlying `ℤ`-graded `K`-vector space is modeled as `DirectSum ℤ A` for an
  indexed family `A : ℤ → Type` of `K`-vector spaces over a field `K`.
* `A_∞`-algebras and `A_∞`-morphisms use cohomological grading (`deg(m_r) = 2 - r`,
  `deg(f_r) = 1 - r`) with the standard Keller sign conventions matching the bar
  construction `b ∘ b = 0` and `F ∘ b_A = b_B ∘ F`.
* An `A_∞`-algebra is minimal when `m_1 = 0`.
* An `A_∞`-morphism `f = (f_1, f_2, ...)` is an `A_∞`-isomorphism when its linear
  component `f_1` is bijective (equivalently, invertible in the category of
  `A_∞`-algebras).
-/

namespace OMA.S_mo_255083

/-- The sign `(-1)^z` as an integer. -/
def signZ (z : ℤ) : ℤ :=
  if z % 2 = 0 then 1 else -1

/-- Extend a finite tuple of vectors by zero outside its domain. -/
def extVec {V : Type} [Zero V] {n : ℕ} (v : Fin n → V) (i : ℕ) : V :=
  if h : i < n then v ⟨i, h⟩ else 0

/-- Extend a finite tuple of degrees by zero outside its domain. -/
def extDeg {n : ℕ} (d : Fin n → ℤ) (i : ℕ) : ℤ :=
  if h : i < n then d ⟨i, h⟩ else 0

/-- Extract the contiguous sub-tuple of length `s` starting at index `r`. -/
def slice {V : Type} [Zero V] {n : ℕ} (v : Fin n → V) (r s : ℕ) : Fin s → V :=
  fun j => extVec v (r + j.1)

/-- Replace the contiguous block of length `s` starting at index `r` by a single element `y`. -/
def splice {V : Type} [Zero V] {n : ℕ} (v : Fin n → V) (r s t : ℕ) (y : V) :
    Fin (r + 1 + t) → V :=
  fun i =>
    if i.1 < r then extVec v i.1
    else if i.1 = r then y
    else extVec v (i.1 - 1 + s)

/-- All ordered compositions of `n` into positive natural numbers. -/
def compositions : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 =>
    (List.finRange (n + 1)).flatMap fun i =>
      (compositions (n - i.1)).map fun rest => (i.1 + 1) :: rest

/-- A multilinear map `φ : (⨁ d, A d)^r → (⨁ d, A d)` is homogeneous of degree `δ` if
evaluating on homogeneous elements of degrees `d_0, ..., d_{r-1}` produces a vector
concentrated in degree `(∑ i, d_i) + δ`. -/
def IsHomogeneous {K : Type} [Field K]
    {A : ℤ → Type} [∀ d, AddCommGroup (A d)] [∀ d, Module K (A d)]
    {r : ℕ} (δ : ℤ)
    (φ : MultilinearMap K (fun _ : Fin r => DirectSum ℤ A) (DirectSum ℤ A)) : Prop :=
  ∀ (d : Fin r → ℤ) (a : ∀ i : Fin r, A (d i)) (e : ℤ),
    e ≠ (∑ i : Fin r, d i) + δ →
    (φ (fun i => DirectSum.of A (d i) (a i))) e = 0

/-- An `A_∞`-algebra structure on a `ℤ`-graded `K`-vector space `⨁ d : ℤ, A d`
in cohomological grading (Keller sign conventions). -/
structure AInfinityAlgebra (K : Type) [Field K]
    (A : ℤ → Type) [∀ d, AddCommGroup (A d)] [∀ d, Module K (A d)] where
  /-- The `r`-ary multilinear operation `m_r` (for `r ≥ 1`). -/
  m : ∀ r : ℕ, MultilinearMap K (fun _ : Fin r => DirectSum ℤ A) (DirectSum ℤ A)
  /-- Each `m_r` (`r ≥ 1`) is homogeneous of degree `2 - r`. -/
  homogeneous : ∀ r : ℕ, 1 ≤ r → IsHomogeneous (2 - (r : ℤ)) (m r)
  /-- The Stasheff `A_∞`-algebra identities for every `n ≥ 1`. -/
  stasheff : ∀ (n : ℕ), 1 ≤ n →
    ∀ (d : Fin n → ℤ) (a : ∀ i : Fin n, A (d i)),
      let v : Fin n → DirectSum ℤ A := fun i => DirectSum.of A (d i) (a i)
      (∑ r ∈ Finset.range n,
        ∑ s ∈ Finset.Icc 1 (n - r),
          let t := n - r - s
          signZ (((r * s + t : ℕ) : ℤ) + (2 - (s : ℤ)) * ∑ j : Fin r, extDeg d j.1) •
            m (r + 1 + t) (splice v r s t (m s (slice v r s)))) = 0

/-- An `A_∞`-algebra is minimal if its unary differential `m_1` vanishes. -/
def AInfinityAlgebra.IsMinimal {K : Type} [Field K]
    {A : ℤ → Type} [∀ d, AddCommGroup (A d)] [∀ d, Module K (A d)]
    (alg : AInfinityAlgebra K A) : Prop :=
  alg.m 1 = 0

/-- An `A_∞`-morphism `f = (f_1, f_2, ...) : A_m → A_n` between two `A_∞`-algebras on
the graded `K`-vector space `⨁ d : ℤ, A d`. -/
structure AInfinityMorphism {K : Type} [Field K]
    {A : ℤ → Type} [∀ d, AddCommGroup (A d)] [∀ d, Module K (A d)]
    (Am An : AInfinityAlgebra K A) where
  /-- The `r`-ary multilinear component `f_r` (for `r ≥ 1`). -/
  f : ∀ r : ℕ, MultilinearMap K (fun _ : Fin r => DirectSum ℤ A) (DirectSum ℤ A)
  /-- Each `f_r` (`r ≥ 1`) is homogeneous of degree `1 - r`. -/
  homogeneous : ∀ r : ℕ, 1 ≤ r → IsHomogeneous (1 - (r : ℤ)) (f r)
  /-- The `A_∞`-morphism equations for every `n ≥ 1`. -/
  compat : ∀ (n : ℕ), 1 ≤ n →
    ∀ (d : Fin n → ℤ) (a : ∀ i : Fin n, A (d i)),
      let v : Fin n → DirectSum ℤ A := fun i => DirectSum.of A (d i) (a i)
      (∑ r ∈ Finset.range n,
        ∑ s ∈ Finset.Icc 1 (n - r),
          let t := n - r - s
          signZ (((r * s + t : ℕ) : ℤ) + (2 - (s : ℤ)) * ∑ j : Fin r, extDeg d j.1) •
            f (r + 1 + t) (splice v r s t (Am.m s (slice v r s))))
      =
      ((compositions n).map fun c =>
        let uExp : ℤ :=
          ∑ vIdx : Fin c.length, ∑ uIdx : Fin c.length,
            if uIdx.1 < vIdx.1 then
              ((c.get vIdx : ℤ) - 1) *
                ((c.get uIdx : ℤ) + ∑ j : Fin (c.get uIdx), extDeg d ((c.take uIdx.1).sum + j.1))
            else 0
        signZ uExp •
          An.m c.length (fun p : Fin c.length =>
            f (c.get p) (fun j : Fin (c.get p) => extVec v ((c.take p.1).sum + j.1)))).sum

/-- An `A_∞`-morphism `f` is an `A_∞`-isomorphism if its linear part `f_1` is bijective. -/
def AInfinityMorphism.IsIso {K : Type} [Field K]
    {A : ℤ → Type} [∀ d, AddCommGroup (A d)] [∀ d, Module K (A d)]
    {Am An : AInfinityAlgebra K A} (f : AInfinityMorphism Am An) : Prop :=
  Function.Bijective (fun x : DirectSum ℤ A => f.f 1 (fun _ => x))

theorem main :
    ∀ (K : Type) [Field K]
      (A : ℤ → Type) [∀ d, AddCommGroup (A d)] [∀ d, Module K (A d)]
      (Am An : AInfinityAlgebra K A) (k : ℕ),
      2 ≤ k →
      Am.IsMinimal →
      An.IsMinimal →
      (∃ f : AInfinityMorphism Am An, f.IsIso) →
      (∀ r : ℕ, 2 ≤ r → r ≤ k → Am.m r = An.m r) →
      ∃ g : AInfinityMorphism Am An,
        g.IsIso ∧
        (∀ x : DirectSum ℤ A, g.f 1 (fun _ => x) = x) ∧
        (∀ r : ℕ, 2 ≤ r → r < k → g.f r = 0) := by
  sorry

end OMA.S_mo_255083
