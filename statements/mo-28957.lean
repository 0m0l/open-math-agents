import Mathlib

/-!
# A uniform bound for a true non-congruence subgroup

Source: https://mathoverflow.net/questions/28957
Credit: @chenyangsu

Let `G` be a simply connected, absolutely almost simple algebraic group over `ℚ`, realized as a
matrix group, so that `G(ℤ)` makes sense. Assume `G` has the congruence subgroup property: the
congruence kernel `C = ker (G(ℤ)^ → G(ℤ)‾)` is finite (`^` is the profinite completion and `‾`
the congruence completion). The question asks whether there is a bound `M`, depending only on
`G`, such that every subgroup `Λ` commensurable with `G(ℤ)` has a subgroup `Λ'` of index at
most `M` with `Λ'^ = Λ'‾`. The source writes `Λ‾` on the right; the preceding sentence of the
question (`Γ^ ≅ Γ‾` for a finite-index `Γ`) shows that `Λ'‾` is meant.

Conventions of this formalization.

* `Qbar` is an algebraic closure of `ℚ`. An algebraic group over `ℚ` with a matrix realization
  is a subgroup `G` of `GL_N(Qbar)` that is the common zero set of a family of polynomials with
  rational coefficients in the `N²` matrix entries and `det⁻¹` (`IsDefinedOverQ`). In
  characteristic `0` such groups are reduced, so `G` is determined by its `Qbar`-points.
* Zariski-closed subsets of `GL_N(Qbar)` are zero sets of polynomials with coefficients in
  `Qbar` in the same coordinates. A closed subgroup is connected if it has no proper closed
  subgroup of finite index (`IsZariskiConnected`).
* `G` is absolutely almost simple if it is connected, non-commutative, and every closed normal
  subgroup of `G(Qbar)` is finite or all of `G` (`IsAbsolutelyAlmostSimple`).
* `G` is simply connected if every isogeny onto `G` is an isomorphism (`IsSimplyConnected`):
  for every connected closed subgroup `H ≤ GL_{N'}(Qbar)` and every group homomorphism
  `φ : H → G` given by polynomials in the entries and `det⁻¹`, if `φ` is onto `G` and has
  finite kernel then `φ` is injective. In characteristic `0` a bijective homomorphism of
  algebraic groups is an isomorphism, and every linear algebraic group embeds in some `GL_{N'}`,
  so this is the usual notion for semisimple groups.
* `G(ℚ) = G ∩ GL_N(ℚ)` and `G(ℤ) = G(ℚ) ∩ GL_N(ℤ)`, all viewed inside `GL_N(ℚ)`.
  `principalCong N n` is the kernel of `GL_N(ℤ) → GL_N(ℤ/n)`.
* The congruence topology on `G(ℚ)` has the subgroups `G(ℚ) ∩ principalCong N n`, `n ≥ 1`, as
  a basis at the identity. For `Λ ≤ G(ℚ)` commensurable with `G(ℤ)`, the natural map
  `Λ^ → Λ‾` is surjective, and it is injective if and only if every finite-index subgroup of
  `Λ` contains `Λ ∩ principalCong N n` for some `n ≥ 1` (`HasTrivialCongruenceKernel`).
  Finitely generated profinite groups are Hopfian, so `Λ^ ≅ Λ‾` abstractly is the same as the
  natural map being an isomorphism.
* `C` is finite if and only if some finite-index subgroup `Γ₀` of `G(ℤ)` has trivial congruence
  kernel: `C` is discrete in the profinite group `G(ℤ)^` exactly when some open subgroup, that is
  some closure of such a `Γ₀`, meets `C` trivially. This is `HasCSP`.
* Commensurable means `Λ ∩ G(ℤ)` has finite index in both `Λ` and `G(ℤ)`. As usual for
  arithmetic groups, `Λ` is taken inside `G(ℚ)`.
* The question writes `Λ' < Λ`; it is read as `Λ' ≤ Λ`, the index being at most `M`.
* The question writes `G(ℤ)`, so `G` is a group over `ℚ`. Groups `G(𝒪_K)` with `G` absolutely
  almost simple over a larger number field `K` are not covered, since the restriction of scalars
  of such a `G` to `ℚ` is not absolutely almost simple.

The statement asserts a positive answer: for every such `G` a uniform bound `M` exists. A
disproof would exhibit one such `G` for which no bound exists.
-/

namespace OMA.S_mo_28957

/-- An algebraic closure of `ℚ`. -/
abbrev Qbar : Type := AlgebraicClosure ℚ

/-- Coordinates of `g ∈ GL_N(Qbar)`: the matrix entries, and `det g⁻¹` at `none`. -/
noncomputable def coords {N : ℕ} (g : GL (Fin N) Qbar) : Option (Fin N × Fin N) → Qbar
  | none => (((Matrix.GeneralLinearGroup.det g)⁻¹ : Qbarˣ) : Qbar)
  | some ij => (g : Matrix (Fin N) (Fin N) Qbar) ij.1 ij.2

/-- The common zero set in `GL_N(Qbar)` of a family of polynomials in the entries and `det⁻¹`. -/
def zeroLocus {N : ℕ} (T : Set (MvPolynomial (Option (Fin N × Fin N)) Qbar)) :
    Set (GL (Fin N) Qbar) :=
  {g | ∀ f ∈ T, MvPolynomial.eval (coords g) f = 0}

/-- Zariski-closed subsets of `GL_N(Qbar)`. -/
def IsZariskiClosed {N : ℕ} (S : Set (GL (Fin N) Qbar)) : Prop :=
  ∃ T : Set (MvPolynomial (Option (Fin N × Fin N)) Qbar), S = zeroLocus T

/-- Zariski-closed subsets of `GL_N(Qbar)` cut out by polynomials with rational coefficients. -/
def IsDefinedOverQ {N : ℕ} (S : Set (GL (Fin N) Qbar)) : Prop :=
  ∃ T : Set (MvPolynomial (Option (Fin N × Fin N)) ℚ),
    S = zeroLocus (MvPolynomial.map (algebraMap ℚ Qbar) '' T)

/-- A subgroup is Zariski-connected if it has no proper closed subgroup of finite index. -/
def IsZariskiConnected {N : ℕ} (G : Subgroup (GL (Fin N) Qbar)) : Prop :=
  ∀ H : Subgroup (GL (Fin N) Qbar), H ≤ G → IsZariskiClosed (H : Set (GL (Fin N) Qbar)) →
    H.relIndex G ≠ 0 → H = G

/-- Absolutely almost simple: connected, non-commutative, and every closed normal subgroup of
the `Qbar`-points is finite or everything. -/
def IsAbsolutelyAlmostSimple {N : ℕ} (G : Subgroup (GL (Fin N) Qbar)) : Prop :=
  IsZariskiConnected G ∧ (∃ a ∈ G, ∃ b ∈ G, a * b ≠ b * a) ∧
    ∀ H : Subgroup (GL (Fin N) Qbar), H ≤ G → IsZariskiClosed (H : Set (GL (Fin N) Qbar)) →
      (∀ g ∈ G, ∀ h ∈ H, g * h * g⁻¹ ∈ H) →
        (H : Set (GL (Fin N) Qbar)).Finite ∨ H = G

/-- A homomorphism `H → GL_N(Qbar)` whose matrix entries are polynomials in the entries and
`det⁻¹` of the argument, that is, a morphism of algebraic groups. -/
def IsRegular {N N' : ℕ} {H : Subgroup (GL (Fin N') Qbar)} (φ : H →* GL (Fin N) Qbar) : Prop :=
  ∃ P : Fin N → Fin N → MvPolynomial (Option (Fin N' × Fin N')) Qbar,
    ∀ (h : H) (i j : Fin N),
      (φ h : Matrix (Fin N) (Fin N) Qbar) i j =
        MvPolynomial.eval (coords (h : GL (Fin N') Qbar)) (P i j)

/-- Simply connected: every isogeny from a connected linear algebraic group onto `G` is
injective, hence an isomorphism. -/
def IsSimplyConnected {N : ℕ} (G : Subgroup (GL (Fin N) Qbar)) : Prop :=
  ∀ (N' : ℕ) (H : Subgroup (GL (Fin N') Qbar)), IsZariskiClosed (H : Set (GL (Fin N') Qbar)) →
    IsZariskiConnected H → ∀ φ : H →* GL (Fin N) Qbar, IsRegular φ → φ.range = G →
      (φ.ker : Set H).Finite → Function.Injective φ

/-- The rational points `G(ℚ) = G ∩ GL_N(ℚ)`, as a subgroup of `GL_N(ℚ)`. -/
noncomputable def ratPoints {N : ℕ} (G : Subgroup (GL (Fin N) Qbar)) : Subgroup (GL (Fin N) ℚ) :=
  G.comap (Matrix.GeneralLinearGroup.map (algebraMap ℚ Qbar))

/-- `GL_N(ℤ)` as a subgroup of `GL_N(ℚ)`. -/
def intGL (N : ℕ) : Subgroup (GL (Fin N) ℚ) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ)).range

/-- The integral points `G(ℤ) = G(ℚ) ∩ GL_N(ℤ)`. -/
noncomputable def intPoints {N : ℕ} (G : Subgroup (GL (Fin N) Qbar)) : Subgroup (GL (Fin N) ℚ) :=
  ratPoints G ⊓ intGL N

/-- The principal congruence subgroup `ker (GL_N(ℤ) → GL_N(ℤ/n))`, inside `GL_N(ℚ)`. -/
def principalCong (N n : ℕ) : Subgroup (GL (Fin N) ℚ) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod n))).ker.map
    (Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ))

/-- `Λ^ = Λ‾`: every finite-index subgroup of `Λ` is a congruence subgroup, that is, contains
`Λ ∩ principalCong N n` for some `n ≥ 1`. -/
def HasTrivialCongruenceKernel {N : ℕ} (Λ : Subgroup (GL (Fin N) ℚ)) : Prop :=
  ∀ Δ : Subgroup (GL (Fin N) ℚ), Δ ≤ Λ → Δ.relIndex Λ ≠ 0 →
    ∃ n : ℕ, 0 < n ∧ Λ ⊓ principalCong N n ≤ Δ

/-- The congruence subgroup property: the congruence kernel of `G(ℤ)` is finite, equivalently
some finite-index subgroup of `G(ℤ)` has trivial congruence kernel. -/
def HasCSP {N : ℕ} (G : Subgroup (GL (Fin N) Qbar)) : Prop :=
  ∃ Γ₀ : Subgroup (GL (Fin N) ℚ), Γ₀ ≤ intPoints G ∧ Γ₀.relIndex (intPoints G) ≠ 0 ∧
    HasTrivialCongruenceKernel Γ₀

/-- `A` and `B` are commensurable: `A ∩ B` has finite index in both. -/
def Commensurable {N : ℕ} (A B : Subgroup (GL (Fin N) ℚ)) : Prop :=
  A.relIndex B ≠ 0 ∧ B.relIndex A ≠ 0

theorem main :
    ∀ (N : ℕ) (G : Subgroup (GL (Fin N) Qbar)),
      IsDefinedOverQ (G : Set (GL (Fin N) Qbar)) → IsAbsolutelyAlmostSimple G →
      IsSimplyConnected G → HasCSP G →
      ∃ M : ℕ, ∀ Λ : Subgroup (GL (Fin N) ℚ), Λ ≤ ratPoints G →
        Commensurable Λ (intPoints G) →
        ∃ Λ' : Subgroup (GL (Fin N) ℚ), Λ' ≤ Λ ∧ 0 < Λ'.relIndex Λ ∧ Λ'.relIndex Λ ≤ M ∧
          HasTrivialCongruenceKernel Λ' := by
  sorry

end OMA.S_mo_28957
