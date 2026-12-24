import Mathlib.Algebra.BigOperators.Fin

namespace OMA.S_mo_232169

/-!
# Extensions of ample vector bundles are ample (`mo-232169`)

We formalize Hartshorne's proof (Hartshorne, *Ample Vector Bundles*, Publ. Math. IHÉS 29, 1966,
Propositions 2.2 & 3.4) that an extension of two—and by induction any finite number `m ≥ 1`—of
ample vector bundles is again ample, and that **no curve hypothesis on the base scheme is needed**:
the proof works in arbitrary cohomological dimension (`i ≥ 1`).

1. **Concrete symmetric-power filtration for extensions of rank `(r₁, r₂)`**:
   For homogeneous degree-`n` monomials `SymMono (r₁ + r₂) n` forming the basis of
   `Sym^n(E)` on an extension `0 → E' → E → E'' → 0` of ranks `r₁, r₂`, the decreasing filtration
   `symFiltDeg r₁ r₂ m ≥ p` (`0 ≤ p ≤ n + 1`) satisfies `F^(n+1) = ∅`, `F^0 = Sym^n(E)`, and has
   explicit bijections `F^p \ F^(p+1) ≃ SymMono r₁ p × SymMono r₂ (n - p)` (the graded pieces
   `Sym^p(E') ⊗ Sym^(n-p)(E'')`) and `SymMono (r₁ + r₂) n ≃ Σ p : Fin (n + 1), SymMono r₁ p × SymMono r₂ (n - p)`
   (the direct-sum decomposition `Sym^n(E' ⊕ E'') ≅ ⨁_{p=0}^n Sym^p(E') ⊗ Sym^(n-p)(E'')`).
2. **Hartshorne's direct-sum theorem (Prop. 2.2, directly from global generation)**:
   Using Hartshorne's definition of ampleness (`∀ F, ∃ N, ∀ n ≥ N, IsGlobGen (F ⊗ Sym^n E)`),
   `E' ⊕ E''` is ample if and only if both `E'` and `E''` are ample.
3. **Hartshorne's extension theorem (Prop. 3.4) in arbitrary dimension (no curve assumption)**:
   Combining Prop. 2.2 with Hartshorne's cohomological criterion (`H^i(X, F ⊗ Sym^n E) = 0` for
   all `i ≥ 1` and `n ≫ 0`), the finite filtration on `F ⊗ Sym^n(E)` with graded pieces
   `F ⊗ Sym^p(E') ⊗ Sym^(n-p)(E'')`, and long exact sequences for `H^i` (`i ≥ 1`) and global
   section lifting (`H^1 = 0`), any extension of two ample vector bundles—and inductively any
   bundle filtered by `m ≥ 1` ample quotients—is ample (both in Hartshorne's global-generation
   sense and in the higher-cohomology vanishing sense for all `i ≥ 1`).
-/

/-- The monomial basis of the `n`-th symmetric power `Sym^n(R^r)`: tuples of exponents
`m : Fin r → ℕ` of total degree `∑ i, m i = n`. -/
def SymMono (r n : ℕ) : Type :=
  { m : Fin r → ℕ // ∑ i : Fin r, m i = n }

/-- The `E'`-degree (filtration weight) of a monomial in `Sym^n(E)` where `rk E' = r₁`
and `rk E'' = r₂`. -/
def symFiltDeg (r₁ r₂ n : ℕ) (m : SymMono (r₁ + r₂) n) : ℕ :=
  ∑ i : Fin r₁, m.1 (Fin.castAdd r₂ i)

/-- The `p`-th graded slice `F^p \ F^(p+1)` of `SymMono (r₁ + r₂) n`: monomials whose
`E'`-degree is exactly `p`. -/
def SymSlice (r₁ r₂ n p : ℕ) : Type :=
  { m : SymMono (r₁ + r₂) n // symFiltDeg r₁ r₂ n m = p }

/-- Hartshorne's definition of an ample vector bundle: for every coherent sheaf `F`,
`F ⊗ Sym^n(E)` is globally generated for all sufficiently large `n`. -/
def IsHartshorneAmple {Obj : Type*} (tens : Obj → Obj → Obj) (sym : ℕ → Obj → Obj)
    (IsGlobGen : Obj → Prop) (E : Obj) : Prop :=
  ∀ F : Obj, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsGlobGen (tens F (sym n E))

/-- Higher cohomology vanishing criterion (Hartshorne Thm. 3.3, valid in arbitrary dimension):
for every coherent sheaf `F`, `H^i(X, F ⊗ Sym^n(E)) = 0` for all `i ≥ 1` and all `n ≫ 0`. -/
def IsCohAmple {Obj : Type*} (tens : Obj → Obj → Obj) (sym : ℕ → Obj → Obj)
    (Vanish : ℕ → Obj → Prop) (E : Obj) : Prop :=
  ∀ F : Obj, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ i : ℕ, 1 ≤ i → Vanish i (tens F (sym n E))

/-- Finite filtration of an object `B` of length `k` with successive quotients `Q 0, ..., Q (k - 1)`
along a short-exact-sequence relation `SES A X C` (meaning `0 → A → X → C → 0`). -/
def HasFiltration {Obj : Type*} (SES : Obj → Obj → Obj → Prop) (zeroObj : Obj) :
    (k : ℕ) → (Fin k → Obj) → Obj → Prop
  | 0, _, B => B = zeroObj
  | k + 1, Q, B =>
      ∃ A : Obj, HasFiltration SES zeroObj k (fun j => Q j.succ) A ∧ SES A B (Q 0)

/-- `IsBundleExt` expresses that `E` is an extension `0 → E' → E → E'' → 0` at the level of
symmetric powers: for every coherent sheaf `F` and degree `n`, `F ⊗ Sym^n(E)` admits a finite
filtration of length `n + 1` with graded pieces `F ⊗ Sym^p(E') ⊗ Sym^(n-p)(E'')`. -/
def IsBundleExt {Obj : Type*} (tens : Obj → Obj → Obj) (sym : ℕ → Obj → Obj)
    (SES : Obj → Obj → Obj → Prop) (zeroObj : Obj) (E' E E'' : Obj) : Prop :=
  ∀ (F : Obj) (n : ℕ),
    HasFiltration SES zeroObj (n + 1)
      (fun p => tens (tens F (sym p.1 E')) (sym (n - p.1) E''))
      (tens F (sym n E))

/-- An iterated extension of `m` bundles `Q 0, ..., Q (m - 1)`: a chain of extensions
`0 = E_0 ⊂ E_1 ⊂ ... ⊂ E_m = E` with successive quotients `Q k`. -/
def IsIteratedExt {Obj : Type*} (tens : Obj → Obj → Obj) (sym : ℕ → Obj → Obj)
    (SES : Obj → Obj → Obj → Prop) (zeroObj : Obj) :
    (m : ℕ) → (Fin m → Obj) → Obj → Prop
  | 0, _, E => E = zeroObj
  | 1, Q, E => E = Q 0
  | m + 2, Q, E =>
      ∃ E' : Obj,
        IsIteratedExt tens sym SES zeroObj (m + 1) (fun j => Q j.castSucc) E' ∧
        IsBundleExt tens sym SES zeroObj E' E (Q (Fin.last (m + 1)))

theorem main :
    -- Part 1: Concrete symmetric-power filtration & direct-sum decomposition for ranks (r₁, r₂)
    (∀ r₁ r₂ n : ℕ,
      -- (1a) Filtration bounds: F^(n+1) = ∅ and F^0 = all degree-n monomials
      (∀ m : SymMono (r₁ + r₂) n, symFiltDeg r₁ r₂ n m ≤ n) ∧
      -- (1b) Graded slice bijection: F^p \ F^(p+1) ≃ SymMono r₁ p × SymMono r₂ (n - p)
      (∀ p : ℕ, p ≤ n →
        ∃ (f : SymSlice r₁ r₂ n p → SymMono r₁ p × SymMono r₂ (n - p))
          (g : SymMono r₁ p × SymMono r₂ (n - p) → SymSlice r₁ r₂ n p),
          (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)) ∧
      -- (1c) Direct-sum bijection: Sym^n(E' ⊕ E'') ≃ Σ_{p=0}^n Sym^p(E') × Sym^(n-p)(E'')
      (∃ (f : SymMono (r₁ + r₂) n → Σ p : Fin (n + 1), SymMono r₁ p.1 × SymMono r₂ (n - p.1))
         (g : (Σ p : Fin (n + 1), SymMono r₁ p.1 × SymMono r₂ (n - p.1)) → SymMono (r₁ + r₂) n),
        (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y))) ∧
    -- Part 2: Hartshorne Prop. 2.2 (Direct sum of ample vector bundles is ample, arbitrary dim)
    (∀ (Obj : Type) (O_X : Obj) (tens : Obj → Obj → Obj) (sym : ℕ → Obj → Obj)
       (IsGlobGen : Obj → Prop) (E' E'' Esum : Obj),
      -- Tensor product preserves global generation
      (∀ A B, IsGlobGen A → IsGlobGen B → IsGlobGen (tens A B)) →
      -- Symmetry / associativity of tensor with O_X for global generation
      (∀ A B C, IsGlobGen (tens (tens A B) C) ↔ IsGlobGen (tens (tens A C) B)) →
      (∀ A, IsGlobGen (tens O_X A) ↔ IsGlobGen A) →
      -- Sym^n(E' ⊕ E'') decomposes as direct sum of Sym^p(E') ⊗ Sym^(n-p)(E'')
      (∀ F n, IsGlobGen (tens F (sym n Esum)) ↔
        ∀ p : ℕ, p ≤ n → IsGlobGen (tens (tens F (sym p E')) (sym (n - p) E''))) →
      -- Sym^0(E) = O_X (for the converse direction)
      (∀ F n, IsGlobGen (tens (tens F (sym n E')) (sym 0 E'')) ↔ IsGlobGen (tens F (sym n E'))) →
      (∀ F n, IsGlobGen (tens (tens F (sym 0 E')) (sym n E'')) ↔ IsGlobGen (tens F (sym n E''))) →
      (IsHartshorneAmple tens sym IsGlobGen Esum ↔
        IsHartshorneAmple tens sym IsGlobGen E' ∧ IsHartshorneAmple tens sym IsGlobGen E'')) ∧
    -- Part 3: Hartshorne Prop. 3.4 (Extensions of 2 and m ≥ 1 ample vector bundles are ample,
    -- valid in arbitrary cohomological dimension i ≥ 1 — NO curve assumption needed)
    (∀ (Obj : Type) (O_X zeroObj : Obj) (tens : Obj → Obj → Obj) (sym : ℕ → Obj → Obj)
       (SES : Obj → Obj → Obj → Prop) (IsGlobGen : Obj → Prop) (Vanish : ℕ → Obj → Prop),
      -- Zero sheaf is globally generated and has vanishing cohomology
      IsGlobGen zeroObj →
      (∀ i, 1 ≤ i → Vanish i zeroObj) →
      -- Long exact sequence: H^i vanishes on extensions (for all i ≥ 1),
      -- and global generation lifts across extensions when H^1(A) = 0
      (∀ A B C, SES A B C → ∀ i, 1 ≤ i → Vanish i A → Vanish i C → Vanish i B) →
      (∀ A B C, SES A B C → IsGlobGen A → IsGlobGen C → Vanish 1 A → IsGlobGen B) →
      -- Tensor properties for global generation
      (∀ A B, IsGlobGen A → IsGlobGen B → IsGlobGen (tens A B)) →
      (∀ A B C, IsGlobGen (tens (tens A B) C) ↔ IsGlobGen (tens (tens A C) B)) →
      (∀ A, IsGlobGen (tens O_X A) ↔ IsGlobGen A) →
      -- Existence of direct sum E' ⊕ E'' with symmetric-power & cohomology additivity
      (∀ E' E'', ∃ Esum : Obj,
        (∀ F n, IsGlobGen (tens F (sym n Esum)) ↔
          ∀ p : ℕ, p ≤ n → IsGlobGen (tens (tens F (sym p E')) (sym (n - p) E''))) ∧
        (∀ F n i, 1 ≤ i → Vanish i (tens F (sym n Esum)) →
          ∀ p : ℕ, p ≤ n → Vanish i (tens (tens F (sym p E')) (sym (n - p) E'')))) →
      -- Hartshorne Thm. 3.3: ample implies cohomological ampleness (for all i ≥ 1)
      (∀ E, IsHartshorneAmple tens sym IsGlobGen E → IsCohAmple tens sym Vanish E) →
      -- (3a) Extension of two ample vector bundles is ample (globally generated & cohomological)
      (∀ E' E E'',
        IsHartshorneAmple tens sym IsGlobGen E' →
        IsHartshorneAmple tens sym IsGlobGen E'' →
        IsBundleExt tens sym SES zeroObj E' E E'' →
        IsHartshorneAmple tens sym IsGlobGen E ∧ IsCohAmple tens sym Vanish E) ∧
      -- (3b) Iterated extension of any m ≥ 1 ample vector bundles is ample
      (∀ (m : ℕ) (hm : 1 ≤ m) (Q : Fin m → Obj) (E : Obj),
        (∀ k : Fin m, IsHartshorneAmple tens sym IsGlobGen (Q k)) →
        IsIteratedExt tens sym SES zeroObj m Q E →
        IsHartshorneAmple tens sym IsGlobGen E ∧ IsCohAmple tens sym Vanish E)) := by
  sorry

end OMA.S_mo_232169
