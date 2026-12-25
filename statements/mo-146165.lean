import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Solvable

/-!
# Subgroup containing a given torus as a maximal torus

Source: https://mathoverflow.net/questions/146165

Let `T` be a non-trivial torus in a semisimple group `G` of adjoint type defined over `ℚ`. Does
there exist a reductive subgroup `H` of `G` (defined over `ℚ`) such that `T` is a maximal torus
of `H` and `T` is not in the centre of `H`?

In characteristic `0`, every linear algebraic group over `ℚ` embeds as a Zariski-closed
`ℚ`-subgroup of `GL_n` for some `n` (automatically smooth by Cartier's theorem), identified with
its `ℚ̄`-points cut out by `ℚ`-polynomials in the matrix entries (Borel, *Linear Algebraic Groups*,
§1.10; Milne, *Algebraic Groups*, Thm. 3.23 and Thm. 4.9). Following the standard conventions
(Borel, §§8.5, 11.21, 18.2, 22.6; Milne, Defs. 12.15, 17.80, 19.7, 21.48):
* a linear algebraic group over `ℚ` is *reductive* if it is connected and its geometric unipotent
  radical is trivial (no non-trivial connected normal unipotent closed `ℚ̄`-subgroup);
* it is *semisimple* if it is connected, non-trivial, and its geometric radical is trivial (no
  non-trivial connected solvable normal closed `ℚ̄`-subgroup), and *of adjoint type* if in addition
  its centre is trivial (in characteristic `0`, equivalent to trivial `ℚ̄`-centre);
* a closed `ℚ`-subgroup `T` is a *torus* if `T_{ℚ̄}` is connected and simultaneously diagonalizable
  in `GL_n(ℚ̄)`, and `T` is a *maximal torus* of `H` if `T ≤ H` and no strictly larger `ℚ̄`-torus
  in `H_{ℚ̄}` contains `T_{ℚ̄}`.
-/

namespace OMA.S_mo_146165

/-- Matrix-entry evaluation map `(i, j) ↦ g i j` for an element `g ∈ GL_n(ℚ̄)`. -/
abbrev glEntry {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ)) :
    Fin n × Fin n → AlgebraicClosure ℚ :=
  fun ij => (g : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) ij.1 ij.2

/-- A subset of `GL_n(ℚ̄)` is Zariski-closed if it is the common zero locus of a family of
polynomials over `ℚ̄` in the `n²` matrix entries (since `det g` is invertible on `GL_n(ℚ̄)`,
clearing denominators reduces any polynomial in `g_{ij}` and `(det g)⁻¹` to one in `g_{ij}`). -/
def IsGLZariskiClosed {n : ℕ}
    (Z : Set (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ))) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n × Fin n) (AlgebraicClosure ℚ)),
    Z = {g | ∀ p ∈ S, MvPolynomial.eval (glEntry g) p = 0}

/-- A subgroup of `GL_n(ℚ̄)` is Zariski-connected (equivalently irreducible, by smoothness in
characteristic `0`) if it cannot be covered by two Zariski-closed sets without being contained in
one of them. -/
def IsGLConnected {n : ℕ}
    (K : Subgroup (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ))) : Prop :=
  ∀ Z₁ Z₂ : Set (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ)),
    IsGLZariskiClosed Z₁ → IsGLZariskiClosed Z₂ →
    (K : Set (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ))) ⊆ Z₁ ∪ Z₂ →
    (K : Set (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ))) ⊆ Z₁ ∨
      (K : Set (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ))) ⊆ Z₂

/-- A linear algebraic group defined over `ℚ`, realized as a subgroup of `GL_n(ℚ̄)` cut out by a
set of polynomials with `ℚ`-coefficients in the matrix entries. -/
structure LinearAlgGroupQ (n : ℕ) where
  carrier : Subgroup (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ))
  definedOverQ :
    ∃ S : Set (MvPolynomial (Fin n × Fin n) ℚ),
      ∀ g : Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ),
        g ∈ carrier ↔ ∀ p ∈ S, MvPolynomial.aeval (glEntry g) p = 0

/-- `N` is a normal subgroup of `K` inside `GL_n(ℚ̄)`. -/
def IsNormalSubgroupOf {n : ℕ}
    (N K : Subgroup (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ))) : Prop :=
  N ≤ K ∧ ∀ k ∈ K, ∀ u ∈ N, k * u * k⁻¹ ∈ N

/-- A subgroup of `GL_n(ℚ̄)` is unipotent if `u - 1` is nilpotent for every `u ∈ U`. -/
def IsUnipotentSubgroup {n : ℕ}
    (U : Subgroup (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ))) : Prop :=
  ∀ u ∈ U, IsNilpotent ((u : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) - 1)

/-- A subgroup of `GL_n(ℚ̄)` is an algebraic `ℚ̄`-torus if it is Zariski-closed, connected,
commutative, and simultaneously diagonalizable by some `P ∈ GL_n(ℚ̄)`. -/
def IsGeomTorus {n : ℕ}
    (T : Subgroup (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ))) : Prop :=
  IsGLZariskiClosed (T : Set (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ))) ∧
    IsGLConnected T ∧
    (∀ a ∈ T, ∀ b ∈ T, a * b = b * a) ∧
    ∃ P : Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ),
      ∀ t ∈ T, ∀ i j : Fin n, i ≠ j →
        ((P⁻¹ * t * P : Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ)) :
          Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) i j = 0

/-- A linear algebraic group over `ℚ` is a torus if its base change to `ℚ̄` is an algebraic
`ℚ̄`-torus. -/
def IsTorus {n : ℕ} (T : LinearAlgGroupQ n) : Prop :=
  IsGeomTorus T.carrier

/-- A linear algebraic group over `ℚ` is reductive if it is connected and has no non-trivial
Zariski-closed connected normal unipotent `ℚ̄`-subgroup. -/
def IsReductive {n : ℕ} (H : LinearAlgGroupQ n) : Prop :=
  IsGLConnected H.carrier ∧
    ∀ U : Subgroup (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ)),
      IsGLZariskiClosed (U : Set (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ))) →
      IsGLConnected U →
      IsNormalSubgroupOf U H.carrier →
      IsUnipotentSubgroup U →
      U = ⊥

/-- A linear algebraic group over `ℚ` is semisimple if it is connected, non-trivial, and has no
non-trivial Zariski-closed connected solvable normal `ℚ̄`-subgroup. -/
def IsSemisimple {n : ℕ} (G : LinearAlgGroupQ n) : Prop :=
  IsGLConnected G.carrier ∧
    G.carrier ≠ ⊥ ∧
    ∀ R : Subgroup (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ)),
      IsGLZariskiClosed (R : Set (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ))) →
      IsGLConnected R →
      IsNormalSubgroupOf R G.carrier →
      Group.IsSolvable R →
      R = ⊥

/-- A linear algebraic group over `ℚ` is semisimple of adjoint type if it is semisimple and has
trivial geometric centre. -/
def IsSemisimpleAdjoint {n : ℕ} (G : LinearAlgGroupQ n) : Prop :=
  IsSemisimple G ∧ ∀ z ∈ G.carrier, (∀ g ∈ G.carrier, g * z = z * g) → z = 1

/-- `T` is a maximal torus of `H` if `T` is a `ℚ`-torus contained in `H` and no strictly larger
algebraic `ℚ̄`-torus in `H` contains `T`. -/
def IsMaximalTorus {n : ℕ} (H T : LinearAlgGroupQ n) : Prop :=
  T.carrier ≤ H.carrier ∧
    IsTorus T ∧
    ∀ S : Subgroup (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ)),
      IsGeomTorus S → T.carrier ≤ S → S ≤ H.carrier → S = T.carrier

/-- `T` is contained in the centre of `H`. -/
def IsCentralIn {n : ℕ} (T H : LinearAlgGroupQ n) : Prop :=
  ∀ t ∈ T.carrier, ∀ h ∈ H.carrier, h * t = t * h

theorem main :
    ∀ (n : ℕ) (G T : LinearAlgGroupQ n),
      IsSemisimpleAdjoint G →
      T.carrier ≤ G.carrier →
      IsTorus T →
      T.carrier ≠ ⊥ →
      ∃ H : LinearAlgGroupQ n,
        H.carrier ≤ G.carrier ∧
        IsReductive H ∧
        IsMaximalTorus H T ∧
        ¬ IsCentralIn T H := by
  sorry

end OMA.S_mo_146165
