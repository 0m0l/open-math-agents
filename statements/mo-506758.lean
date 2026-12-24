import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
/-!
# MathOverflow 506758: Derived subgroups of wonderful subgroups

Let `G` be a connected reductive linear algebraic group over `ℂ`. A closed subgroup `H` of `G` is
called a wonderful subgroup if the homogeneous space `H \ G` admits a wonderful compactification
in the sense of Luna (a smooth irreducible projective algebraic variety `X` with an algebraic right
`G`-action, an open `G`-orbit isomorphic to `H \ G` whose complement is a union of `r` smooth
irreducible `G`-invariant prime divisors `D_1, ..., D_r` intersecting with normal crossings, such
that the `G`-orbits in `X` are indexed by subsets `J ⊆ {1, ..., r}` and their closures are
precisely the partial intersections `⋂_{i ∈ J} D_i`).

The question asks: if `H` is a nonabelian connected reductive wonderful subgroup of `G`, is the
derived subgroup `H^{der} = [H, H]` necessarily a spherical subgroup of `G` (i.e., does some Borel
subgroup `B` of `G` have a dense, equivalently open, right orbit on `[H, H] \ G`)?
-/

namespace OMA.S_mo_506758

/-- Polynomial coordinates `(g, g⁻¹)` embedding `GL_n(ℂ)` as a closed subvariety of `ℂ^{2n²}`. -/
def glCoords {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    (Fin n × Fin n) ⊕ (Fin n × Fin n) → ℂ :=
  Sum.elim (fun p => g.1 p.1 p.2) (fun p => g.inv p.1 p.2)

/-- A subset of `GL_n(ℂ)` is Zariski-closed if it is the common zero locus of polynomial equations
in the matrix entries of `g` and `g⁻¹`. -/
def IsZariskiClosedGL {n : ℕ} (S : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) : Prop :=
  ∃ F : Set (MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ),
    S = {g | ∀ f ∈ F, MvPolynomial.eval (glCoords g) f = 0}

/-- The Zariski closure of a subset of `GL_n(ℂ)`. -/
def zariskiClosureGL {n : ℕ} (S : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) :
    Set (Matrix.GeneralLinearGroup (Fin n) ℂ) :=
  ⋂₀ {Z | IsZariskiClosedGL Z ∧ S ⊆ Z}

/-- A subset of `GL_n(ℂ)` is Zariski-irreducible if it is nonempty and cannot be covered by two
Zariski-closed subsets without being contained in one of them. -/
def IsZariskiIrreducibleGL {n : ℕ} (S : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) : Prop :=
  S.Nonempty ∧
  ∀ Z₁ Z₂ : Set (Matrix.GeneralLinearGroup (Fin n) ℂ),
    IsZariskiClosedGL Z₁ → IsZariskiClosedGL Z₂ → S ⊆ Z₁ ∪ Z₂ → S ⊆ Z₁ ∨ S ⊆ Z₂

/-- A subgroup of `GL_n(ℂ)` is a connected linear algebraic group if it is Zariski-closed and
Zariski-irreducible (for algebraic groups, Zariski connectedness and irreducibility coincide). -/
def IsConnectedAlgGroup {n : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) : Prop :=
  IsZariskiClosedGL (G : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) ∧
  IsZariskiIrreducibleGL (G : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))

/-- An element `g ∈ GL_n(ℂ)` is unipotent if `(g - I)^n = 0`. -/
def IsUnipotentGL {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Prop :=
  (g.1 - 1) ^ n = 0

/-- A subgroup `G ≤ GL_n(ℂ)` is a connected reductive linear algebraic group if it is a connected
linear algebraic group with trivial unipotent radical (every connected normal unipotent closed
subgroup of `G` is trivial). -/
def IsConnectedReductiveGroup {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) : Prop :=
  IsConnectedAlgGroup G ∧
  ∀ N : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ),
    N ≤ G → IsConnectedAlgGroup N →
    (∀ g ∈ G, ∀ u ∈ N, g * u * g⁻¹ ∈ N) →
    (∀ u ∈ N, IsUnipotentGL u) →
    N = ⊥

/-- A subgroup `H` is nonabelian if it contains two noncommuting elements. -/
def IsNonabelianSubgroup {α : Type*} [Group α] (H : Subgroup α) : Prop :=
  ∃ a ∈ H, ∃ b ∈ H, a * b ≠ b * a

/-- A subset of projective space `ℙ(ℂ^M)` is Zariski-closed if it is cut out by homogeneous
polynomials. -/
def IsProjClosed {M : ℕ} (Z : Set (Projectivization ℂ (Fin M → ℂ))) : Prop :=
  ∃ F : Set (MvPolynomial (Fin M) ℂ),
    (∀ f ∈ F, ∃ k : ℕ, f.IsHomogeneous k) ∧
    Z = {p | ∀ f ∈ F, MvPolynomial.eval p.rep f = 0}

/-- The Zariski closure of a subset of `ℙ(ℂ^M)`. -/
def projClosure {M : ℕ} (S : Set (Projectivization ℂ (Fin M → ℂ))) :
    Set (Projectivization ℂ (Fin M → ℂ)) :=
  ⋂₀ {Z | IsProjClosed Z ∧ S ⊆ Z}

/-- A subset of `ℙ(ℂ^M)` is Zariski-irreducible if it is nonempty and not contained in the union
of two Zariski-closed sets unless contained in one of them. -/
def IsProjIrreducible {M : ℕ} (S : Set (Projectivization ℂ (Fin M → ℂ))) : Prop :=
  S.Nonempty ∧
  ∀ Z₁ Z₂ : Set (Projectivization ℂ (Fin M → ℂ)),
    IsProjClosed Z₁ → IsProjClosed Z₂ → S ⊆ Z₁ ∪ Z₂ → S ⊆ Z₁ ∨ S ⊆ Z₂

/-- A subset `V ⊆ ℂ^d` is Zariski-open if its complement is a polynomial zero locus. -/
def IsAffineOpen {d : ℕ} (V : Set (Fin d → ℂ)) : Prop :=
  ∃ F : Set (MvPolynomial (Fin d) ℂ),
    Vᶜ = {z | ∀ f ∈ F, MvPolynomial.eval z f = 0}

/-- A map `φ : V → U` is an algebraic chart isomorphism from a Zariski-open `V ⊆ ℂ^d` onto an open
subset `U` of a projective subvariety in `ℙ(ℂ^M)` if `φ` is a bijection on `V → U` defined by
regular polynomial homogeneous coordinates whose inverse is locally given by ratios of homogeneous
polynomials of equal degree with nonvanishing denominators. -/
def IsRegularChart {M d : ℕ} (V : Set (Fin d → ℂ))
    (U : Set (Projectivization ℂ (Fin M → ℂ)))
    (φ : (Fin d → ℂ) → Projectivization ℂ (Fin M → ℂ)) : Prop :=
  Set.BijOn φ V U ∧
  (∃ P : Fin M → MvPolynomial (Fin d) ℂ,
    ∀ z ∈ V, ∃ h : (fun m => MvPolynomial.eval z (P m)) ≠ 0,
      φ z = Projectivization.mk ℂ (fun m => MvPolynomial.eval z (P m)) h) ∧
  (∀ p ∈ U, ∃ (k : Fin d → ℕ) (num den : Fin d → MvPolynomial (Fin M) ℂ),
    (∀ j : Fin d, (num j).IsHomogeneous (k j) ∧ (den j).IsHomogeneous (k j)) ∧
    (∀ j : Fin d, MvPolynomial.eval p.rep (den j) ≠ 0) ∧
    ∀ z ∈ V, (∀ j : Fin d, MvPolynomial.eval (φ z).rep (den j) ≠ 0) →
      ∀ j : Fin d,
        z j = MvPolynomial.eval (φ z).rep (num j) / MvPolynomial.eval (φ z).rep (den j))

/-- A polynomial linear representation `ρ : G → GL_M(ℂ)`, defining a linearized algebraic action
of `G` on `ℙ(ℂ^M)`. -/
def IsPolynomialRep {n M : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (ρ : Matrix.GeneralLinearGroup (Fin n) ℂ → Matrix.GeneralLinearGroup (Fin M) ℂ) : Prop :=
  ρ 1 = 1 ∧
  (∀ g₁ ∈ G, ∀ g₂ ∈ G, ρ (g₁ * g₂) = ρ g₁ * ρ g₂) ∧
  ∃ R : Fin M → Fin M → MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ,
    ∀ g ∈ G, ∀ a b : Fin M, (ρ g).1 a b = MvPolynomial.eval (glCoords g) (R a b)

/-- The induced algebraic right action `(p, g) ↦ [ρ(g⁻¹) p]` on `ℙ(ℂ^M)`. -/
noncomputable def projRightAct {n M : ℕ}
    (ρ : Matrix.GeneralLinearGroup (Fin n) ℂ → Matrix.GeneralLinearGroup (Fin M) ℂ)
    (p : Projectivization ℂ (Fin M → ℂ))
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Projectivization ℂ (Fin M → ℂ) :=
  Projectivization.map (Matrix.mulVecLin (ρ g⁻¹).1)
    (fun u v h =>
      (Matrix.one_mulVec u).symm.trans
        ((congrArg (fun A => Matrix.mulVec A u) (ρ g⁻¹).inv_val).symm.trans
          ((Matrix.mulVec_mulVec u (ρ g⁻¹).inv (ρ g⁻¹).1).symm.trans
            ((congrArg (Matrix.mulVec (ρ g⁻¹).inv) h).trans
              ((Matrix.mulVec_mulVec v (ρ g⁻¹).inv (ρ g⁻¹).1).trans
                ((congrArg (fun A => Matrix.mulVec A v) (ρ g⁻¹).inv_val).trans
                  (Matrix.one_mulVec v))))))) p

/-- A closed subgroup `H ≤ G` is a wonderful subgroup of `G` if `H \ G` admits a Luna wonderful
compactification: a smooth irreducible projective right `G`-variety `X ⊆ ℙ(ℂ^M)` of dimension `d`
with `r` smooth irreducible `G`-invariant boundary divisors `D_0, ..., D_{r-1}` meeting with normal
crossings, such that `X \ ⋃_i D_i` is a single open `G`-orbit isomorphic to `H \ G` (stabilizer `H`
in characteristic zero) and for every `J ⊆ Fin r` the stratum `{p ∈ X | ∀ i, p ∈ D i ↔ i ∈ J}` is
a single nonempty `G`-orbit whose Zariski closure equals the partial intersection
`X ∩ ⋂_{i ∈ J} D_i`. -/
def IsWonderfulSubgroup {n : ℕ}
    (G H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) : Prop :=
  H ≤ G ∧
  IsZariskiClosedGL (H : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) ∧
  ∃ (M d r : ℕ)
    (ρ : Matrix.GeneralLinearGroup (Fin n) ℂ → Matrix.GeneralLinearGroup (Fin M) ℂ)
    (X : Set (Projectivization ℂ (Fin M → ℂ)))
    (D : Fin r → Set (Projectivization ℂ (Fin M → ℂ)))
    (x₀ : Projectivization ℂ (Fin M → ℂ)),
    IsPolynomialRep G ρ ∧
    IsProjClosed X ∧
    IsProjIrreducible X ∧
    (∀ g ∈ G, ∀ p ∈ X, projRightAct ρ p g ∈ X) ∧
    (∀ i : Fin r, D i ⊆ X ∧ IsProjClosed (D i) ∧ IsProjIrreducible (D i) ∧
      ∀ g ∈ G, ∀ p ∈ D i, projRightAct ρ p g ∈ D i) ∧
    (∀ p ∈ X,
      ∃ (V : Set (Fin d → ℂ)) (U : Set (Projectivization ℂ (Fin M → ℂ)))
        (φ : (Fin d → ℂ) → Projectivization ℂ (Fin M → ℂ))
        (idx : {i : Fin r | p ∈ D i} → Fin d),
        IsAffineOpen V ∧ p ∈ U ∧ U ⊆ X ∧ IsProjClosed (X \ U) ∧
        IsRegularChart V U φ ∧ Function.Injective idx ∧
        (∀ (i : Fin r) (hi : p ∈ D i), ∀ z ∈ V, φ z ∈ D i ↔ z (idx ⟨i, hi⟩) = 0) ∧
        (∀ i : Fin r, p ∉ D i → ∀ z ∈ V, φ z ∉ D i)) ∧
    x₀ ∈ X \ (⋃ i : Fin r, D i) ∧
    {g ∈ (G : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) | projRightAct ρ x₀ g = x₀} =
      (H : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) ∧
    {q | ∃ g ∈ G, q = projRightAct ρ x₀ g} = X \ (⋃ i : Fin r, D i) ∧
    (∀ J : Set (Fin r),
      {p ∈ X | ∀ i : Fin r, p ∈ D i ↔ i ∈ J}.Nonempty ∧
      (∀ p ∈ {q ∈ X | ∀ i : Fin r, q ∈ D i ↔ i ∈ J},
       ∀ p' ∈ {q ∈ X | ∀ i : Fin r, q ∈ D i ↔ i ∈ J},
        ∃ g ∈ G, projRightAct ρ p g = p') ∧
      projClosure {p ∈ X | ∀ i : Fin r, p ∈ D i ↔ i ∈ J} =
        {p ∈ X | ∀ i ∈ J, p ∈ D i})

/-- A Borel subgroup of `G` is a maximal connected solvable closed algebraic subgroup of `G`. -/
def IsBorelSubgroup {n : ℕ}
    (G B : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) : Prop :=
  B ≤ G ∧ IsConnectedAlgGroup B ∧ Group.IsSolvable B ∧
  ∀ B' : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ),
    B ≤ B' → B' ≤ G → IsConnectedAlgGroup B' → Group.IsSolvable B' → B' = B

/-- A subgroup `K ≤ G` is spherical in `G` if some Borel subgroup `B` of `G` has a Zariski-dense
(equivalently, Zariski-open) right orbit on `K \ G`, i.e., `K g₀ B` is Zariski-dense in `G` for
some `g₀ ∈ G`. -/
def IsSphericalSubgroup {n : ℕ}
    (G K : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) : Prop :=
  K ≤ G ∧
  ∃ B : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ),
    IsBorelSubgroup G B ∧
    ∃ g₀ ∈ G,
      (G : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) ⊆
        zariskiClosureGL {q | ∃ k ∈ K, ∃ b ∈ B, q = k * g₀ * b}

/-- For every connected reductive complex linear algebraic group `G` and every nonabelian connected
reductive wonderful subgroup `H` of `G`, is the derived subgroup `⁅H, H⁆` spherical in `G`? -/
theorem main :
    ∀ (n : ℕ) (G H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)),
      IsConnectedReductiveGroup G →
      H ≤ G →
      IsConnectedReductiveGroup H →
      IsNonabelianSubgroup H →
      IsWonderfulSubgroup G H →
      IsSphericalSubgroup G ⁅H, H⁆ := by
  sorry

end OMA.S_mo_506758
