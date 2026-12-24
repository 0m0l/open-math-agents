import Mathlib

/-!
# Vector bundles of the form `F ⊗ L` with `F` flat and `L` a line bundle

Source: https://mathoverflow.net/questions/501438
Location: Question body (non-uniqueness of the presentation $V = F \otimes L$ up to twisting by a
flat line bundle) and comment by Will Sawin (a rank-$r$ vector bundle on a smooth projective complex
curve can be expressed as $F \otimes L$ with $F$ flat and $L$ a line bundle only if $r \mid \deg V$,
since flat vector bundles have degree $0$).

Statement formalized:
Let $U$ be an open cover of a smooth projective curve $X$, let $O_{ij}$ be the commutative ring of
regular functions on $U_i \cap U_j$ (with subrings `Flat_{ij}` of locally constant functions on
$U_i \cap U_j$), and let `Pic` be the abelian group of line-bundle Čech cocycles (with determinant
cocycles mapping rank-$r$ bundle cocycles `g : (i j : U) → Matrix (Fin r) (Fin r) (O i j)` taking
values in `GL_r(O_{ij})` to line-bundle cocycles via `Matrix.det`), equipped with a degree
homomorphism `deg : Pic →+ ℤ` vanishing on flat line bundles.
For any rank-$r$ cocycle `F` and line-bundle cocycle `L`:
1. `det (F ⊗ L) = det F ⊗ L^{⊗ r}` (proved directly via `Matrix.det_smul`);
2. If `F` is flat, then `det F` is a flat line bundle, so `r ∣ deg (det (F ⊗ L))` (in particular,
   no bundle of rank $r$ with $r \nmid \deg V$ decomposes as $F \otimes L$);
3. For any flat line-bundle cocycle `M`, twisting `F` by `M` and `L` by `M⁻¹` preserves flatness of
   `F ⊗ M` and yields the exact same tensor-product cocycle `(F ⊗ M) ⊗ (M⁻¹ ⊗ L) = F ⊗ L`.

Conventions and limitations:
- Cech cocycles on overlaps are represented directly by matrices in `Matrix (Fin r) (Fin r) (O i j)`
  with invertible determinant (avoiding heavy algebraic-scheme API while keeping the matrix
  determinant identity `det (c • A) = c^r * det A` and flat-subring closure completely concrete).
- The existence of projectively flat connections on stable bundles (Narasimhan-Seshadri /
  Kobayashi-Hitchin) and the $H^2(X, \mathbb{C}^\times)$ Brauer obstruction are not stated here.
- Triple-overlap cocycle compatibility is not needed for the determinant/degree calculation,
  though all statements hold verbatim when restricted to cocycles satisfying the triple-overlap
  condition.

Credit: @yhay81
-/

namespace OMA.S_mo_501438

/-- A Čech transition datum for a rank-`r` vector bundle over an index type `U` with overlap
rings `O i j`. -/
structure BundleTransition (U : Type) (O : U → U → Type) [∀ i j, CommRing (O i j)] (r : ℕ) where
  g : ∀ i j : U, Matrix (Fin r) (Fin r) (O i j)
  isUnit_det : ∀ i j : U, IsUnit (g i j).det

/-- A Čech transition datum for a line bundle (`(O i j)ˣ` on each overlap). -/
abbrev LineTransition (U : Type) (O : U → U → Type) [∀ i j, CommRing (O i j)] : Type :=
  ∀ i j : U, (O i j)ˣ

/-- Twist of a rank-`r` bundle transition datum `F` by a line-bundle transition datum `L`:
`F ⊗ L` has transition matrix `L_{ij} • F_{ij}`. -/
def twist {U : Type} {O : U → U → Type} [∀ i j, CommRing (O i j)] {r : ℕ}
    (F : BundleTransition U O r) (L : LineTransition U O) : BundleTransition U O r where
  g i j := (L i j : O i j) • F.g i j
  isUnit_det i j := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact ((L i j).isUnit.pow r).mul (F.isUnit_det i j)

/-- Determinant line-bundle transition datum `det F`. -/
noncomputable def detLine {U : Type} {O : U → U → Type} [∀ i j, CommRing (O i j)] {r : ℕ}
    (F : BundleTransition U O r) : LineTransition U O :=
  fun i j => (F.isUnit_det i j).unit

/-- A rank-`r` bundle transition datum is flat if all matrix entries lie in the locally constant
subring `Flat i j`. -/
def IsFlatBundle {U : Type} {O : U → U → Type} [∀ i j, CommRing (O i j)]
    (Flat : ∀ i j, Subring (O i j)) {r : ℕ} (F : BundleTransition U O r) : Prop :=
  ∀ i j : U, ∀ a b : Fin r, F.g i j a b ∈ Flat i j

/-- A line-bundle transition datum is flat if its transition scalar lies in `Flat i j`. -/
def IsFlatLine {U : Type} {O : U → U → Type} [∀ i j, CommRing (O i j)]
    (Flat : ∀ i j, Subring (O i j)) (L : LineTransition U O) : Prop :=
  ∀ i j : U, (L i j : O i j) ∈ Flat i j

theorem main :
    ∀ (U : Type) (O : U → U → Type) [∀ i j, CommRing (O i j)]
      (Flat : ∀ i j, Subring (O i j))
      (deg : Additive (LineTransition U O) →+ ℤ)
      (hdeg_flat : ∀ L : LineTransition U O, IsFlatLine Flat L → deg (Additive.ofMul L) = 0)
      (r : ℕ) (F : BundleTransition U O r) (L : LineTransition U O),
      (detLine (twist F L) = detLine F * L ^ r) ∧
      (IsFlatBundle Flat F →
        IsFlatLine Flat (detLine F) ∧
        (r : ℤ) ∣ deg (Additive.ofMul (detLine (twist F L)))) ∧
      (∀ M : LineTransition U O, IsFlatLine Flat M →
        (IsFlatBundle Flat F → IsFlatBundle Flat (twist F M)) ∧
        twist (twist F M) M⁻¹ = F) := by
  sorry

end OMA.S_mo_501438
