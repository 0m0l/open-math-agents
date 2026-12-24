import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Formalization of MathOverflow 484138

Title: Is a triangulated category admitting a tilting object algebraic or even
equivalent to the derived category of some ring?

Given a cocomplete triangulated category `T` with a compact tilting generator `G`
(`Hom_T(G, G[n]) = 0` for all `n ≠ 0`), the question asks:
1. Whether `T` is triangle equivalent to `D(Mod-End_T(G))`; and
2. If not in general, whether `T` is algebraic (triangle equivalent to the stable
   category of a Frobenius exact category).

By Keller's theorem (1994) and Schwede–Shipley (2003), if `T` is algebraic or
dg/spectrally enhanced, then `T ≃ D(A)` for the dg-endomorphism algebra `A` of `G`,
which has `H^n(A) ≅ Hom_T(G, G[n]) = 0` for `n ≠ 0`, and **any** dg-algebra whose
cohomology is concentrated in degree `0` is intrinsically formal (`A ≃ H^0(A)`),
yielding `T ≃ D(End_T(G))` (whereas for unenhanced abstract triangulated categories
this can fail, Rizzardo–Van den Bergh 2019). Moreover, the Frobenius exactness of
degreewise-split cochain complexes `Ch(R)` (where contractible complexes are
projective-injective) is what makes `K(R)` and `D(R)` algebraic.

Working with `ℤ`-graded dg-algebras and `ℤ`-graded cochain complexes (with zero
custom structures):
1. **Intrinsic Formality of Tilting Endomorphism dg-Algebras**:
   For any `ℤ`-graded dg-algebra `(A, gr, d)` whose cohomology vanishes in all
   degrees `n ≠ 0` (`H^n(A) = 0` for `n ≠ 0`, the tilting condition
   `Hom(G, G[n]) = 0`), the canonical truncation `τ_{\le 0} A` is a dg-subalgebra,
   the inclusion `τ_{\le 0} A ↪ A` is a **dg-algebra quasi-isomorphism** in all
   degrees `n : ℤ`, and its degree-`0` subring `Z^0(A)` surjects onto the
   cohomology ring `H^0(A) = Z^0(A) / d(A^{-1})` via a ring homomorphism `π`
   inducing the `H^0` isomorphism (with `H^n(H^0(A)) = 0` for `n ≠ 0`, matching
   `H^n(τ_{\le 0} A) = 0`).
2. **Necessity of the Tilting Condition (`Hom(G, G[n]) = 0` for `n ≠ 0`)**:
   There exists an explicit `ℤ`-graded dg-algebra `(A, gr, d)` (the graded dual
   numbers `ℤ[ε]/(ε²)` with `deg ε = 1`, `d = 0`) that is **not**
   quasi-isomorphic to any concentrated degree-`0` algebra `H^0` (`H^1(A) ≠ 0`).
3. **Frobenius Exactness of Cochain Complexes `Ch(R)`**:
   Every contractible `ℤ`-graded cochain complex `(C, d)` over a commutative ring
   `R` is acyclic in all degrees, and in any degreewise-split short exact sequence
   `0 → A → B → C → 0` of cochain complexes with `C` contractible, the sequence
   **splits as a cochain complex** (contractible complexes are projective-injective
   in the degreewise-split exact structure).
-/

namespace OMA.S_mo_484138

/-- A `ℤ`-graded dg-algebra structure on a ring `A` with graded pieces `gr : ℤ → AddSubgroup A`
and differential `d : A →+ A`:
- `1 ∈ gr 0`, `gr m * gr n ⊆ gr (m + n)`,
- `d ∘ d = 0`, `d(gr n) ⊆ gr (n + 1)`,
- graded Leibniz rule: for `a ∈ gr m`, `d(a * b) = d a * b + (-1)^m • (a * d b)`. -/
def IsDGAlgebra (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A) : Prop :=
  ((1 : A) ∈ gr 0) ∧
  (∀ m n (a b : A), a ∈ gr m → b ∈ gr n → a * b ∈ gr (m + n)) ∧
  (∀ x : A, d (d x) = 0) ∧
  (∀ n (x : A), x ∈ gr n → d x ∈ gr (n + 1)) ∧
  (∀ (m : ℤ) (a b : A), a ∈ gr m →
    d (a * b) = d a * b + (if m % 2 = 0 then a * d b else -(a * d b)))

/-- `n`-th cohomology vanishing (`H^n(A) = 0`) for a graded subgroup family `F : ℤ → AddSubgroup A`. -/
def IsSubAcyclicAt (A : Type) [Ring A] (F : ℤ → AddSubgroup A) (d : A →+ A) (n : ℤ) : Prop :=
  ∀ x : A, x ∈ F n → d x = 0 → ∃ y : A, y ∈ F (n - 1) ∧ d y = x

/-- Multiplicative graded dg-algebra morphism `φ : (A, F, dA) → (B, G, dB)`. -/
def IsDGMorphism (A B : Type) [Ring A] [Ring B]
    (F : ℤ → AddSubgroup A) (dA : A →+ A)
    (G : ℤ → AddSubgroup B) (dB : B →+ B)
    (φ : A →+* B) : Prop :=
  (∀ n (x : A), x ∈ F n → φ x ∈ G n) ∧
  (∀ x : A, φ (dA x) = dB (φ x))

/-- `φ` induces an isomorphism `H^n(A, F, dA) ≃ H^n(B, G, dB)` at degree `n : ℤ`. -/
def IsCohomIsoAt (A B : Type) [Ring A] [Ring B]
    (F : ℤ → AddSubgroup A) (dA : A →+ A)
    (G : ℤ → AddSubgroup B) (dB : B →+ B)
    (φ : A →+* B) (n : ℤ) : Prop :=
  (∀ x : A, x ∈ F n → dA x = 0 →
    (∃ y' : B, y' ∈ G (n - 1) ∧ dB y' = φ x) →
    ∃ y : A, y ∈ F (n - 1) ∧ dA y = x) ∧
  (∀ x' : B, x' ∈ G n → dB x' = 0 →
    ∃ x : A, x ∈ F n ∧ dA x = 0 ∧
      ∃ y' : B, y' ∈ G (n - 1) ∧ x' - φ x = dB y')

/-- Canonical truncation `τ_{\le 0} A` of a dg-algebra `(A, gr, d)`:
equals `gr n` for `n < 0`, `gr 0 ⊓ ker(d)` for `n = 0`, and `⊥` for `n > 0`. -/
def truncLe0 (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A) (n : ℤ) :
    AddSubgroup A :=
  if n < 0 then gr n
  else if n = 0 then
    { carrier := { x | x ∈ gr 0 ∧ d x = 0 }
      zero_mem' := ⟨zero_mem _, map_zero _⟩
      add_mem' := fun hx hy => ⟨add_mem hx.1 hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩
      neg_mem' := fun hx => ⟨neg_mem hx.1, by rw [map_neg, hx.2, neg_zero]⟩ }
  else ⊥

/-- Concentrated degree-`0` cohomology algebra `H^0(A)` modeled as a `ℤ`-graded
dg-algebra with `d = 0` and grading supported in degree `0`. -/
def concDeg0 (H0 : Type) [Ring H0] (n : ℤ) : AddSubgroup H0 :=
  if n = 0 then ⊤ else ⊥

/-- Contractibility of a `ℤ`-graded cochain complex `(C, d)` of `R`-modules:
there exists a contracting homotopy `s : ∀ n, C (n + 1) →ₗ[R] C n` with
`d n (s n x) + s (n + 1) (d (n + 1) x) = x` for all `n : ℤ` and `x : C (n + 1)`. -/
def IsContractible (R : Type) [CommRing R] (C : ℤ → Type)
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n : ℤ, C n →ₗ[R] C (n + 1)) : Prop :=
  ∃ s : ∀ n : ℤ, C (n + 1) →ₗ[R] C n,
    ∀ (n : ℤ) (x : C (n + 1)), d n (s n x) + s (n + 1) (d (n + 1) x) = x

theorem main :
    -- (1) Intrinsic Formality of Tilting Endomorphism dg-Algebras (τ_{≤ 0} A ↪ A and Z^0(A) ↠ H^0(A)):
    (∀ (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A),
       IsDGAlgebra A gr d →
       (∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt A gr d n) →
       IsDGAlgebra A (truncLe0 A gr d) d ∧
       IsDGMorphism A A (truncLe0 A gr d) d gr d (RingHom.id A) ∧
       (∀ n : ℤ, IsCohomIsoAt A A (truncLe0 A gr d) d gr d (RingHom.id A) n) ∧
       ∃ (Z0 : Subring A) (H0 : Type) (_ : Ring H0) (π : Z0 →+* H0),
         (∀ x : A, x ∈ Z0 ↔ x ∈ truncLe0 A gr d 0) ∧
         (∀ x : Z0, ∀ y : A, y ∈ gr (-1) →
           ∃ dy : Z0, (dy : A) = d y ∧ π (x + dy) = π x) ∧
         (∀ x : Z0, π x = 0 → ∃ y : A, y ∈ gr (-1) ∧ d y = (x : A)) ∧
         (∀ h : H0, ∃ x : Z0, π x = h) ∧
         (∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt A (truncLe0 A gr d) d n ∧
           IsSubAcyclicAt H0 (concDeg0 H0) 0 n)) ∧
    -- (2) Necessity of Tilting (Hom(G, G[n]) = 0 for n ≠ 0): non-tilting dg-algebra not qis to H^0:
    (∃ (A : Type) (_ : Ring A) (gr : ℤ → AddSubgroup A) (d : A →+ A),
       IsDGAlgebra A gr d ∧
       ¬ IsSubAcyclicAt A gr d 1 ∧
       ∀ (H0 : Type) [Ring H0] (φ : A →+* H0),
         IsDGMorphism A H0 gr d (concDeg0 H0) 0 φ →
         ¬ IsCohomIsoAt A H0 gr d (concDeg0 H0) 0 φ 1) ∧
    -- (3) Frobenius Exactness of Cochain Complexes (Contractible Complexes are Acyclic & Projective-Injective):
    (∀ (R : Type) [CommRing R]
       (B C : ℤ → Type)
       [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
       [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
       (dB : ∀ n : ℤ, B n →ₗ[R] B (n + 1))
       (dC : ∀ n : ℤ, C n →ₗ[R] C (n + 1))
       (p : ∀ n : ℤ, B n →ₗ[R] C n)
       (σ : ∀ n : ℤ, C n →ₗ[R] B n),
       (∀ n (x : B n), dB (n + 1) (dB n x) = 0) →
       (∀ n (x : C n), dC (n + 1) (dC n x) = 0) →
       (∀ n (x : B n), p (n + 1) (dB n x) = dC n (p n x)) →
       (∀ n (c : C n), p n (σ n c) = c) →
       IsContractible R C dC →
       (∀ n (c : C (n + 1)), dC (n + 1) c = 0 → ∃ u : C n, dC n u = c) ∧
       ∃ σ' : ∀ n : ℤ, C (n + 1) →ₗ[R] B (n + 1),
         (∀ n (c : C (n + 1)), p (n + 1) (σ' n c) = c) ∧
         (∀ n (c : C (n + 1)), dB (n + 1) (σ' n c) = σ' (n + 1) (dC (n + 1) c))) := by
  sorry

end OMA.S_mo_484138
