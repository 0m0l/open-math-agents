import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Grothendieck spectral sequence and exact couples

Source: https://mathoverflow.net/questions/428263
Credit: @TeranUpchurch

This problem asks for:
1. A general proof of the convergence of the Grothendieck spectral sequence
   `E_2^{p,q} = (R^p G)((R^q F)(X)) => R^{p+q}(G o F)(X)` using exact couples;
2. The relation between exact triangles in a triangulated category and exact couples,
   including the conceptual interpretation of the derived exact couple and the abutment
   it converges to.

Reading choices:
* We formalize cohomological exact couples `(D, E, i, j, k)` in an arbitrary abelian category `C`,
  indexed by `(p, n) : Z x Z` where `p` is the filtration degree and `n = p + q` is the total
  degree (so `i` has degree `(-1, 0)`, `j` has degree `(s, 0)` on page `r = s + 1`, `k` has
  degree `(1, 1)`, and `d = k >> j` has degree `(s + 1, 1)`, matching `(r, 1 - r)` in `(p, q)`).
* Part 1 (Derived exact couples and convergence): every exact couple admits its Massey derived
  exact couple (`D' = im(i)`, `E' = H(E, d)`), and every first-quadrant bounded exact couple
  (`D(p, n) = 0` for `p > n`, `i(p, n)` an isomorphism for `p < 0`) stabilizes at finite pages
  and converges strongly to `D(0, n)` via the canonical finite decreasing filtration
  `F^p D(0, n) = im(D(p, n) -> D(0, n))`, with `F^p / F^{p+1} ≅ E_infty^{p, n}`.
* Part 2 (Exact triangles and exact couples): applying any homological functor `H : T ⥤ A` on a
  pretriangulated category `T` to a `Z`-indexed tower of distinguished triangles
  `X(p + 1) -> X(p) -> C(p) -> X(p + 1)[1]` yields a cohomological exact couple with
  `D(p, n) = H(X(p)[n])` and `E(p, n) = H(C(p)[n])` (and in particular any distinguished triangle
  `D_0 -> D_0 -> E_0 -> D_0[1]` with two coinciding objects yields an exact couple).
* Part 3 (Grothendieck spectral sequence via exact couples): for left-exact additive functors
  `F : A ⥤ B` and `G : B ⥤ C` between abelian categories with enough injectives in `A` and `B`
  such that `F` sends injectives of `A` to `G`-acyclic objects of `B`, every object `X : A`
  admits a first-quadrant bounded exact couple `EC` in `C` with abutment
  `EC.D 0 n ≅ R^n(G o F)(X)` and `E_2`-page `(seq 1).E p (p + q) ≅ (R^p G)((R^q F)(X))`,
  converging strongly via its derived exact couples.
-/

namespace OMA.S_mo_428263

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

/-- A cohomological exact couple on page `r = s + 1` in an abelian category `C`, indexed by
filtration degree `p : ℤ` and total degree `n : ℤ` (so bidegree `(p, q)` corresponds to
`(p, p + q)`). -/
structure ExactCouple (C : Type*) [Category* C] [Abelian C] (s : ℕ) where
  D : ℤ → ℤ → C
  E : ℤ → ℤ → C
  i (p n : ℤ) : D (p + 1) n ⟶ D p n
  j (p n : ℤ) : D p n ⟶ E (p + s) n
  k (p n : ℤ) : E p n ⟶ D (p + 1) (n + 1)
  comp_ij (p n : ℤ) : i p n ≫ j p n = 0
  comp_jk (p n : ℤ) : j p n ≫ k (p + s) n = 0
  comp_ki (p n : ℤ) : k p n ≫ i p (n + 1) = 0
  exact_ij (p n : ℤ) : (ShortComplex.mk (i p n) (j p n) (comp_ij p n)).Exact
  exact_jk (p n : ℤ) : (ShortComplex.mk (j p n) (k (p + s) n) (comp_jk p n)).Exact
  exact_ki (p n : ℤ) : (ShortComplex.mk (k p n) (i p (n + 1)) (comp_ki p n)).Exact

namespace ExactCouple

variable {C : Type*} [Category* C] [Abelian C] {s : ℕ}

/-- The outgoing differential `d = k ≫ j : E(p, n) ⟶ E(p + 1 + s, n + 1)`. -/
def d (EC : ExactCouple C s) (p n : ℤ) : EC.E p n ⟶ EC.E (p + 1 + s) (n + 1) :=
  EC.k p n ≫ EC.j (p + 1) (n + 1)

/-- The incoming differential `E(p - 1 - s, n - 1) ⟶ E(p, n)`. -/
def dIn (EC : ExactCouple C s) (p n : ℤ) : EC.E (p - 1 - s) (n - 1) ⟶ EC.E p n :=
  EC.d (p - 1 - s) (n - 1) ≫ eqToHom (by congr 1 <;> omega)

/-- The short complex `E(p - 1 - s, n - 1) ⟶ E(p, n) ⟶ E(p + 1 + s, n + 1)` at `(p, n)`. -/
def diffShortComplex (EC : ExactCouple C s) (p n : ℤ) : ShortComplex C :=
  ShortComplex.mk (EC.dIn p n) (EC.d p n) (by
    dsimp [dIn, d]
    rw [Category.assoc, Category.assoc]
    have hjk : ∀ (p' n' : ℤ) (hp : (p - 1 - ↑s) + 1 + ↑s = p') (hn : n - 1 + 1 = n'),
        EC.j ((p - 1 - ↑s) + 1) (n - 1 + 1) ≫
          eqToHom (by rw [hp, hn]) ≫ EC.k p' n' = 0 := by
      rintro _ _ rfl rfl
      simpa using EC.comp_jk ((p - 1 - ↑s) + 1) (n - 1 + 1)
    rw [reassoc_of% (hjk p n (by omega) (by omega)), Limits.zero_comp, Limits.comp_zero])

/-- `EC'` is the Massey derived exact couple of `EC`: `D'(p, n) ≅ im(i(p, n))`,
`E'(p, n) ≅ H(E(p, n), d)`, and `i', j', k'` are the canonical induced morphisms. -/
def IsDerivedCouple (EC : ExactCouple C s) (EC' : ExactCouple C (s + 1)) : Prop :=
  ∃ (eD : ∀ p n : ℤ, EC'.D p n ≅ Limits.image (EC.i p n))
    (eE : ∀ p n : ℤ, EC'.E p n ≅ (EC.diffShortComplex p n).homology),
    (∀ p n : ℤ,
      EC'.i p n ≫ (eD p n).hom ≫ Limits.image.ι (EC.i p n) =
        (eD (p + 1) n).hom ≫ Limits.image.ι (EC.i (p + 1) n) ≫ EC.i p n) ∧
    (∀ p n : ℤ,
      Limits.factorThruImage (EC.i p n) ≫ (eD p n).inv ≫
        EC'.j p n ≫ (eE (p + ↑(s + 1)) n).hom =
        (EC.diffShortComplex (p + ↑(s + 1)) n).liftCycles
          (EC.j (p + 1) n ≫ eqToHom (by congr 1; omega))
          (by
            show (EC.j (p + 1) n ≫ eqToHom (by congr 1; omega)) ≫
              (EC.k (p + ↑(s + 1)) n ≫ EC.j (p + ↑(s + 1) + 1) (n + 1)) = 0
            have hjk : ∀ (p' : ℤ) (hp : (p + 1) + ↑s = p'),
                EC.j (p + 1) n ≫ eqToHom (by rw [hp]) ≫ EC.k p' n = 0 := by
              rintro _ rfl
              simpa using EC.comp_jk (p + 1) n
            rw [Category.assoc, reassoc_of% (hjk (p + ↑(s + 1)) (by omega)), Limits.zero_comp]) ≫
        (EC.diffShortComplex (p + ↑(s + 1)) n).homologyπ) ∧
    (∀ p n : ℤ,
      (EC.diffShortComplex p n).homologyπ ≫ (eE p n).inv ≫
        EC'.k p n ≫ (eD (p + 1) (n + 1)).hom ≫ Limits.image.ι (EC.i (p + 1) (n + 1)) =
        (EC.diffShortComplex p n).iCycles ≫ EC.k p n)

/-- First-quadrant boundedness of an `E_1`-page exact couple: `D(p, n) = 0` for `p > n`
and `i(p, n) : D(p + 1, n) ⟶ D(p, n)` is an isomorphism for `p < 0`. -/
def IsFirstQuadrantBounded (EC : ExactCouple C 0) : Prop :=
  (∀ p n : ℤ, n < p → IsZero (EC.D p n)) ∧ (∀ p n : ℤ, p < 0 → IsIso (EC.i p n))

/-- The `r`-fold composite `D(p + r, n) ⟶ D(p, n)` of the maps `i`. -/
def iterI (EC : ExactCouple C s) (p : ℤ) : (r : ℕ) → (n : ℤ) → EC.D (p + r) n ⟶ EC.D p n
  | 0, _ => eqToHom (by simp)
  | r + 1, n => eqToHom (by rw [show p + ↑(r + 1) = p + ↑r + 1 by omega]) ≫
      EC.i (p + r) n ≫ EC.iterI p r n

/-- The canonical inclusion `F^{p+1} D(0, n) ⟶ F^p D(0, n)` in the decreasing filtration
`F^p D(0, n) = im(iterI 0 p n : D(p, n) ⟶ D(0, n))`. -/
noncomputable def filtrationIncl (EC : ExactCouple C 0) (p : ℕ) (n : ℤ) :
    Limits.image (EC.iterI 0 (p + 1) n) ⟶ Limits.image (EC.iterI 0 p n) :=
  Limits.image.lift
    { I := Limits.image (EC.iterI 0 p n)
      m := Limits.image.ι (EC.iterI 0 p n)
      m_mono := inferInstance
      e := eqToHom (by rw [show (0 : ℤ) + ↑(p + 1) = (0 : ℤ) + ↑p + 1 by omega]) ≫
        EC.i (0 + (p : ℤ)) n ≫ Limits.factorThruImage (EC.iterI 0 p n)
      fac := by
        simp only [iterI, Category.assoc, Limits.image.fac] }

end ExactCouple

theorem main :
    -- Part 1: Derived exact couples and strong convergence of first-quadrant bounded exact couples
    (∀ (C : Type*) [Category* C] [Abelian C],
      (∀ (s : ℕ) (EC : ExactCouple C s),
        ∃ EC' : ExactCouple C (s + 1), EC.IsDerivedCouple EC') ∧
      (∀ (EC : ExactCouple C 0), EC.IsFirstQuadrantBounded →
        ∃ seq : ∀ r : ℕ, ExactCouple C r,
          seq 0 = EC ∧
          (∀ r : ℕ, (seq r).IsDerivedCouple (seq (r + 1))) ∧
          (∀ (n p r : ℕ), max p (n + 1 - p) ≤ r →
            Nonempty ((seq r).E p n ≅ (seq (r + 1)).E p n)) ∧
          (∀ n : ℕ,
            Nonempty (Limits.image (EC.iterI 0 0 n) ≅ EC.D 0 n) ∧
            IsZero (Limits.image (EC.iterI 0 (n + 1) n))) ∧
          (∀ (n p : ℕ), p ≤ n → ∀ r : ℕ, max p (n + 1 - p) ≤ r →
            Nonempty (Limits.cokernel (EC.filtrationIncl p n) ≅ (seq r).E p n)))) ∧
    -- Part 2: Exact triangles (and towers of exact triangles) in a triangulated category give
    -- exact couples under any homological functor
    (∀ (T : Type*) [Category* T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
        [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
        (A : Type*) [Category* A] [Abelian A] (H : T ⥤ A) [H.IsHomological],
      (∀ (X C_obj : ℤ → T) (f : ∀ p : ℤ, X (p + 1) ⟶ X p)
          (g : ∀ p : ℤ, X p ⟶ C_obj p)
          (h : ∀ p : ℤ, C_obj p ⟶ (X (p + 1))⟦(1 : ℤ)⟧),
        (∀ p : ℤ, Triangle.mk (f p) (g p) (h p) ∈ distTriang T) →
        ∃ EC : ExactCouple A 0,
          (∀ p n : ℤ, Nonempty (EC.D p n ≅ H.obj ((X p)⟦n⟧))) ∧
          (∀ p n : ℤ, Nonempty (EC.E p n ≅ H.obj ((C_obj p)⟦n⟧)))) ∧
      (∀ (D₀ E₀ : T) (α : D₀ ⟶ D₀) (β : D₀ ⟶ E₀) (γ : E₀ ⟶ D₀⟦(1 : ℤ)⟧),
        Triangle.mk α β γ ∈ distTriang T →
        ∃ EC : ExactCouple A 0,
          (∀ p n : ℤ, Nonempty (EC.D p n ≅ H.obj (D₀⟦n⟧))) ∧
          (∀ p n : ℤ, Nonempty (EC.E p n ≅ H.obj (E₀⟦n⟧))))) ∧
    -- Part 3: Convergence of the Grothendieck spectral sequence via exact couples
    (∀ (A : Type*) [Category* A] [Abelian A] [EnoughInjectives A]
        (B : Type*) [Category* B] [Abelian B] [EnoughInjectives B]
        (C : Type*) [Category* C] [Abelian C]
        (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
        (G : B ⥤ C) [G.Additive] [PreservesFiniteLimits G],
      (∀ (I : A) [Injective I] (q : ℕ), 0 < q →
        IsZero ((G.rightDerived q).obj (F.obj I))) →
      ∀ X : A,
        ∃ (EC : ExactCouple C 0) (seq : ∀ r : ℕ, ExactCouple C r),
          seq 0 = EC ∧
          (∀ r : ℕ, (seq r).IsDerivedCouple (seq (r + 1))) ∧
          EC.IsFirstQuadrantBounded ∧
          (∀ n : ℕ, Nonempty (EC.D 0 n ≅ ((F ⋙ G).rightDerived n).obj X)) ∧
          (∀ p q : ℕ,
            Nonempty ((seq 1).E p (p + q) ≅
              (G.rightDerived p).obj ((F.rightDerived q).obj X))) ∧
          (∀ (n p r : ℕ), max p (n + 1 - p) ≤ r →
            Nonempty ((seq r).E p n ≅ (seq (r + 1)).E p n)) ∧
          (∀ n : ℕ,
            Nonempty (Limits.image (EC.iterI 0 0 n) ≅ ((F ⋙ G).rightDerived n).obj X) ∧
            IsZero (Limits.image (EC.iterI 0 (n + 1) n))) ∧
          (∀ (n p : ℕ), p ≤ n → ∀ r : ℕ, max p (n + 1 - p) ≤ r →
            Nonempty (Limits.cokernel (EC.filtrationIncl p n) ≅ (seq r).E p n))) := by
  sorry

end OMA.S_mo_428263
