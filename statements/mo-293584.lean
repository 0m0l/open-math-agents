import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Defs

/-!
# Canonical Coordinate-Independent Lubin–Tate Formal Group Scheme (mo-293584)

Let `K` be a nonarchimedean local field with ring of integers `R = O_K`, uniformizer `π`,
and finite residue field of order `q = p ^ N` (`p` prime, `N ≥ 1`). Given any Lubin–Tate
Frobenius power series `f ∈ F_π` (`f(X) ≡ π X (mod X^2)` and `f(X) ≡ X^q (mod π)`),
Lubin–Tate theory constructs a formal `R`-module `(F_f, [·]_f)` with `[π]_f = f`.

Different choices of `f ∈ F_π` correspond to different formal coordinates on a single
canonical formal `R`-module scheme `G_π` over `O_K`. We formalize from first principles:
1. The **Lubin–Tate Fundamental Lemma** in arbitrary dimension `n`: for any `f, g ∈ F_π`
   and linear form `∑ a_i X_i`, there exists a unique multivariate formal power series
   `Φ ∈ R[[X_1, ..., X_n]]` with `Φ(0) = 0`, linear part `a`, and `f(Φ(X)) = Φ(g(X_1), ..., g(X_n))`.
2. **Formal Group Law and Formal `R`-Module Structure**: each `f ∈ F_π` determines a unique
   commutative formal group law `F_f(X, Y)` admitting `f` as an endomorphism, together with
   unique formal `R`-module endomorphisms `[a]_f` (`a ∈ R`) satisfying `[π]_f = f`, `[1]_f = id`,
   `[0]_f = 0`, `[a + b]_f = F_f([a]_f, [b]_f)`, and `[a * b]_f = [a]_f ∘ [b]_f`.
3. **Canonical Coordinate-Independence (mo-293584)**: for every pair `f, g ∈ F_π`, there
   exists a unique formal `R`-module homomorphism `θ_{f, g} : F_f → F_g` with tangent map `1`
   (`θ'_{f, g}(0) = 1`); it is automatically an isomorphism intertwining `[a]_f` and `[a]_g`
   for all `a ∈ R`, and the transition maps `{θ_{f, g}}` satisfy the strict cocycle/groupoid
   identities `θ_{f, f} = id`, `θ_{g, h} ∘ θ_{f, g} = θ_{f, h}`, and `θ_{g, f} ∘ θ_{f, g} = id`.
-/

namespace OMA.S_mo_293584

open scoped BigOperators

/-- Base ring data for Lubin–Tate theory: a commutative ring `R` (modelling the ring of
integers `O_K` of a nonarchimedean local field) with a non-zero-divisor uniformizer `π`,
residue cardinality `q = p ^ N` (`p` prime, `N ≥ 1`) with `π ∣ p`, Frobenius fixedness
`a ^ q ≡ a (mod π)` for all `a ∈ R`, and `π ^ d - 1 ∈ R×` for all `d ≥ 1`. -/
structure LTBase (R : Type) [CommRing R] where
  /-- Residue characteristic `p`. -/
  p : ℕ
  /-- `p` is prime. -/
  hp : Nat.Prime p
  /-- Residue degree `N ≥ 1`, so `q = p ^ N ≥ 2`. -/
  N : ℕ
  /-- `1 ≤ N`. -/
  hN : 1 ≤ N
  /-- Uniformizer `π ∈ R`. -/
  π : R
  /-- `π` is a non-zero-divisor in `R`. -/
  π_nz : ∀ x y : R, π * x = π * y → x = y
  /-- `p ∈ (π)` in `R`. -/
  π_dvd_p : π ∣ (p : R)
  /-- Every element of `R / (π)` is fixed by the `q`-th power Frobenius (`q = p ^ N`). -/
  frob_fixed : ∀ a : R, π ∣ (a ^ (p ^ N) - a)
  /-- `π ^ d - 1` is a unit in `R` for every `d ≥ 1`. -/
  unit_pow_sub_one : ∀ d : ℕ, 1 ≤ d → IsUnit (π ^ d - 1)

/-- Residue field cardinality `q = p ^ N`. -/
def LTBase.q {R : Type} [CommRing R] (B : LTBase R) : ℕ := B.p ^ B.N

/-- A Lubin–Tate Frobenius power series `f(X) = ∑_{k ≥ 0} f_k X^k ∈ R[[X]]` satisfying
`f(0) = 0`, `f_1 = π`, and `f(X) ≡ X^q (mod π)`. -/
structure FrobSeries {R : Type} [CommRing R] (B : LTBase R) where
  /-- Power series coefficients `f_k`. -/
  coeff : ℕ → R
  /-- Zero constant term: `f(0) = 0`. -/
  coeff_zero : coeff 0 = 0
  /-- Linear term: `f'(0) = π`. -/
  coeff_one : coeff 1 = B.π
  /-- Frobenius congruence: `f(X) ≡ X^q (mod π)`. -/
  coeff_mod_π : ∀ k : ℕ, B.π ∣ (coeff k - if k = B.q then 1 else 0)

/-- `n`-variable formal power series over `R`, represented by their multi-index coefficients. -/
abbrev FPS (R : Type) (n : ℕ) : Type := (Fin n → ℕ) → R

/-- Total degree `|α| = ∑ᵢ αᵢ` of a multi-index `α : Fin n → ℕ`. -/
def mdeg {n : ℕ} (α : Fin n → ℕ) : ℕ := ∑ i : Fin n, α i

/-- Standard unit multi-index `e_i` (1 in coordinate `i`, 0 elsewhere). -/
def unitIdx {n : ℕ} (i : Fin n) : Fin n → ℕ := fun j => if j = i then 1 else 0

/-- Box `{ β : Fin n → ℕ | ∀ i, β i ≤ α i }` for Cauchy product of multivariate power series. -/
def leBox {n : ℕ} (α : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun i : Fin n => Finset.range (α i + 1))

/-- Box `{ β : Fin m → ℕ | ∀ j, β j ≤ d }` containing all multi-indices of degree `≤ d`. -/
def degBox (m d : ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset (fun _ : Fin m => Finset.range (d + 1))

/-- Multiplicative identity `1` in `FPS R n`. -/
def fpsOne {R : Type} [CommRing R] {n : ℕ} : FPS R n :=
  fun α => if α = 0 then 1 else 0

/-- Cauchy product of `n`-variable formal power series. -/
def fpsMul {R : Type} [CommRing R] {n : ℕ} (F G : FPS R n) : FPS R n :=
  fun α => ∑ β ∈ leBox α, F β * G (α - β)

/-- Natural-number power `F ^ k` in `FPS R n`. -/
def fpsPow {R : Type} [CommRing R] {n : ℕ} (F : FPS R n) : ℕ → FPS R n
  | 0 => fpsOne
  | k + 1 => fpsMul (fpsPow F k) F

/-- The `i`-th coordinate variable `X_i` in `FPS R n`. -/
def fpsVar {R : Type} [CommRing R] {n : ℕ} (i : Fin n) : FPS R n :=
  fun α => if α = unitIdx i then 1 else 0

/-- Product `∏_{j : Fin m} (G j) ^ (β j)` in `FPS R n`. -/
def fpsMonomial {R : Type} [CommRing R] {m n : ℕ}
    (G : Fin m → FPS R n) (β : Fin m → ℕ) : FPS R n :=
  (List.finRange m).foldl (fun acc j => fpsMul acc (fpsPow (G j) (β j))) fpsOne

/-- Composition `F(G_0(X), ..., G_{m-1}(X))` of `F ∈ FPS R m` with `G : Fin m → FPS R n`
(well-defined whenever each `G j` has zero constant term). -/
def fpsComp {R : Type} [CommRing R] {m n : ℕ}
    (F : FPS R m) (G : Fin m → FPS R n) : FPS R n :=
  fun α => ∑ β ∈ degBox m (mdeg α), F β * fpsMonomial G β α

/-- Embed a univariate power series `f : ℕ → R` as an element of `FPS R 1`. -/
def ofUni {R : Type} (f : ℕ → R) : FPS R 1 :=
  fun α => f (α 0)

/-- Composition `f ∘ g` of univariate power series `f, g ∈ FPS R 1`. -/
def uniComp {R : Type} [CommRing R] (f g : FPS R 1) : FPS R 1 :=
  fpsComp f (fun _ => g)

/-- Substitution `f(Φ(X))` of an `n`-variable series `Φ` into a univariate series `f`. -/
def leftComp {R : Type} [CommRing R] {n : ℕ} (f : FPS R 1) (Φ : FPS R n) : FPS R n :=
  fpsComp f (fun _ => Φ)

/-- Substitution `Φ(g(X_0), ..., g(X_{n-1}))` of a univariate series `g` into every variable of `Φ`. -/
def rightComp {R : Type} [CommRing R] {n : ℕ} (Φ : FPS R n) (g : FPS R 1) : FPS R n :=
  fpsComp Φ (fun i => leftComp g (fpsVar i))

/-- Pair two elements into a `Fin 2`-indexed tuple. -/
def pair2 {α : Type} (a b : α) : Fin 2 → α :=
  fun i => if i = 0 then a else b

/-- A bivariate formal power series `F ∈ FPS R 2` is a commutative formal group law over `R`
if `F(0, 0) = 0`, `F(X, 0) = X`, `F(0, Y) = Y`, `F(X, Y) = F(Y, X)`, and
`F(F(X, Y), Z) = F(X, F(Y, Z))`. -/
def IsFormalGroupLaw {R : Type} [CommRing R] (F : FPS R 2) : Prop :=
  F 0 = 0 ∧
  fpsComp F (pair2 (fpsVar (n := 1) 0) 0) = fpsVar 0 ∧
  fpsComp F (pair2 0 (fpsVar (n := 1) 0)) = fpsVar 0 ∧
  fpsComp F (pair2 (fpsVar (n := 2) 1) (fpsVar 0)) = F ∧
  fpsComp F (pair2 (fpsComp F (pair2 (fpsVar (n := 3) 0) (fpsVar 1))) (fpsVar 2)) =
    fpsComp F (pair2 (fpsVar (n := 3) 0) (fpsComp F (pair2 (fpsVar 1) (fpsVar 2))))

/-- A univariate formal power series `θ ∈ FPS R 1` is a formal group homomorphism `F → G`
if `θ(0) = 0` and `θ(F(X, Y)) = G(θ(X), θ(Y))`. -/
def IsFormalGroupHom {R : Type} [CommRing R] (F G : FPS R 2) (θ : FPS R 1) : Prop :=
  θ 0 = 0 ∧ leftComp θ F = rightComp G θ

/-- Main theorem (mo-293584): For any Lubin–Tate base ring `(R, B)`:
1. (Lubin–Tate Fundamental Lemma) For all `n`, any Frobenius series `f, g ∈ F_π`, and any
   linear coefficients `a : Fin n → R`, there exists a unique `Φ ∈ FPS R n` with `Φ 0 = 0`,
   `Φ (unitIdx i) = a i`, and `f(Φ(X)) = Φ(g(X_0), ..., g(X_{n-1}))`.
2. (Formal Group Law and Formal `R`-Module) For every `f ∈ F_π`, there exists a unique
   commutative formal group law `F_f` admitting `f` as an endomorphism (`IsFormalGroupHom F_f F_f (ofUni f.coeff)`),
   together with a unique family of endomorphisms `m_f : R → FPS R 1` satisfying
   `(m_f a) 0 = 0`, `(m_f a) (unitIdx 0) = a`, `f ∘ (m_f a) = (m_f a) ∘ f`, `m_f B.π = ofUni f.coeff`,
   `m_f 1 = fpsVar 0`, `m_f 0 = 0`, `IsFormalGroupHom F_f F_f (m_f a)`,
   `m_f (a + b) = fpsComp F_f ![m_f a, m_f b]`, and `m_f (a * b) = uniComp (m_f a) (m_f b)`.
3. (Canonical Coordinate-Independent Formal Group Scheme) Given any two formal `R`-module
   realizations `(F_f, m_f)` and `(F_g, m_g)` for `f, g ∈ F_π`, there exists a unique
   univariate series `θ : FPS R 1` with `θ (unitIdx 0) = 1`, `IsFormalGroupHom F_f F_g θ`,
   and `uniComp (ofUni g.coeff) θ = uniComp θ (ofUni f.coeff)`; moreover, `θ` intertwines
   `m_f a` and `m_g a` for all `a ∈ R`, and these unique transition maps form a rigid
   coherent groupoid (`θ_{f, f} = id`, `θ_{g, h} ∘ θ_{f, g} = θ_{f, h}`, `θ_{g, f} ∘ θ_{f, g} = id`). -/
theorem main :
    ∀ (R : Type) [CommRing R] (B : LTBase R),
      -- (1) Lubin–Tate Fundamental Lemma in arbitrary dimension `n`
      (∀ (n : ℕ) (f g : FrobSeries B) (a : Fin n → R),
        ∃! Φ : FPS R n,
          Φ 0 = 0 ∧
          (∀ i : Fin n, Φ (unitIdx i) = a i) ∧
          leftComp (ofUni f.coeff) Φ = rightComp Φ (ofUni g.coeff)) ∧
      -- (2) Unique Lubin–Tate formal group law and formal `R`-module for each `f ∈ F_π`
      (∀ f : FrobSeries B,
        (∃! F : FPS R 2, IsFormalGroupLaw F ∧ IsFormalGroupHom F F (ofUni f.coeff)) ∧
        (∀ F : FPS R 2, IsFormalGroupLaw F → IsFormalGroupHom F F (ofUni f.coeff) →
          ∃! m : R → FPS R 1,
            (∀ a : R, m a 0 = 0 ∧ m a (unitIdx 0) = a ∧
              uniComp (ofUni f.coeff) (m a) = uniComp (m a) (ofUni f.coeff)) ∧
            m B.π = ofUni f.coeff ∧
            m 1 = fpsVar 0 ∧
            m 0 = 0 ∧
            (∀ a : R, IsFormalGroupHom F F (m a)) ∧
            (∀ a b : R, m (a + b) = fpsComp F (pair2 (m a) (m b))) ∧
            (∀ a b : R, m (a * b) = uniComp (m a) (m b)))) ∧
      -- (3) Canonical coordinate-independent transition isomorphisms and strict cocycle law
      (∀ (f g : FrobSeries B) (F_f F_g : FPS R 2) (m_f m_g : R → FPS R 1),
        IsFormalGroupLaw F_f → IsFormalGroupHom F_f F_f (ofUni f.coeff) →
        (∀ a : R, m_f a 0 = 0 ∧ m_f a (unitIdx 0) = a ∧
          uniComp (ofUni f.coeff) (m_f a) = uniComp (m_f a) (ofUni f.coeff)) →
        IsFormalGroupLaw F_g → IsFormalGroupHom F_g F_g (ofUni g.coeff) →
        (∀ a : R, m_g a 0 = 0 ∧ m_g a (unitIdx 0) = a ∧
          uniComp (ofUni g.coeff) (m_g a) = uniComp (m_g a) (ofUni g.coeff)) →
        ∃! θ : FPS R 1,
          θ (unitIdx 0) = 1 ∧
          IsFormalGroupHom F_f F_g θ ∧
          uniComp (ofUni g.coeff) θ = uniComp θ (ofUni f.coeff) ∧
          (∀ a : R, uniComp θ (m_f a) = uniComp (m_g a) θ)) ∧
      (∀ (f g h : FrobSeries B) (θ_fg θ_gh θ_fh θ_gf θ_ff : FPS R 1),
        θ_fg 0 = 0 → θ_fg (unitIdx 0) = 1 →
        uniComp (ofUni g.coeff) θ_fg = uniComp θ_fg (ofUni f.coeff) →
        θ_gh 0 = 0 → θ_gh (unitIdx 0) = 1 →
        uniComp (ofUni h.coeff) θ_gh = uniComp θ_gh (ofUni g.coeff) →
        θ_fh 0 = 0 → θ_fh (unitIdx 0) = 1 →
        uniComp (ofUni h.coeff) θ_fh = uniComp θ_fh (ofUni f.coeff) →
        θ_gf 0 = 0 → θ_gf (unitIdx 0) = 1 →
        uniComp (ofUni f.coeff) θ_gf = uniComp θ_gf (ofUni g.coeff) →
        θ_ff 0 = 0 → θ_ff (unitIdx 0) = 1 →
        uniComp (ofUni f.coeff) θ_ff = uniComp θ_ff (ofUni f.coeff) →
        θ_ff = fpsVar 0 ∧ uniComp θ_gh θ_fg = θ_fh ∧ uniComp θ_gf θ_fg = fpsVar 0) := by
  sorry

end OMA.S_mo_293584
