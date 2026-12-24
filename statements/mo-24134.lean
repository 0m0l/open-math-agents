import Mathlib

/-!
# Connected components of the set of Hodge structures

Source: https://mathoverflow.net/questions/24134
Credit: @SirMacke

Let `𝕊` be the Deligne torus `ℂˣ` viewed as an algebraic group over `ℝ` (`𝕊 = Res_{ℂ/ℝ} 𝔾ₘ`) and let
`G` be any affine algebraic group over `ℝ`. Question: is every connected component of
`Hom(𝕊, G)` (with its natural topology) a `G(ℝ)⁺`-conjugacy class, where `G(ℝ)⁺` is the identity
component of `G(ℝ)` for the real topology?

Modelling choices (all standard, made explicit here):

* Every affine algebraic group over `ℝ` is a closed subgroup scheme of some `GL_n`, cut out by a
  set `P` of polynomials in the matrix entries. Since `𝕊` is reduced and `𝕊(ℝ) = ℂˣ` is Zariski
  dense in `𝕊`, a morphism `𝕊 → G` is the same as a group homomorphism `ρ : ℂˣ → GL_n(ℝ)` whose
  matrix entries are regular functions on `𝕊`, i.e. of the form `Q(Re z, Im z) / |z|^(2k)` with
  `Q ∈ ℝ[x, y]` (`𝒪(𝕊) = ℝ[x, y, 1/(x² + y²)]`), and whose values lie in `G(ℝ)`, the real zero set
  of `P` inside `GL_n(ℝ)`. Conversely every subgroup of `GL_n(ℝ)` that is the real zero set of a set
  of polynomials is `H(ℝ)` for an algebraic group `H` (its Zariski closure), and `Hom(𝕊, H)` is the
  set above. So quantifying over `n`, `P` and the subgroup `G` below is quantifying over all affine
  algebraic groups over `ℝ`.
* The natural topology on `Hom(𝕊, G)` (weights locally constant, weight decomposition varying in a
  product of flag varieties) is the topology of uniform convergence on compact subsets of `ℂˣ`,
  i.e. the compact-open topology on `C(ℂˣ, Mₙ(ℝ))`; we use the latter.
* `G(ℝ)⁺` is `connectedComponent 1` in `G(ℝ)` with the topology induced from `GL_n(ℝ)`, and it acts
  on `Hom(𝕊, G)` by conjugation, `(g • ρ)(z) = g ρ(z) g⁻¹`.

The question asks whether this holds for every `G`; `main` states that it does.
-/

namespace OMA.S_mo_24134

open Complex

/-- The entries of `ρ` are regular functions on the Deligne torus `𝕊`:
`ρ(z)ᵢⱼ = Qᵢⱼ(Re z, Im z) / |z|^(2k)` for real polynomials `Qᵢⱼ` and some `k`. -/
def IsAlgebraicRep {n : ℕ} (ρ : ℂˣ →* GL (Fin n) ℝ) : Prop :=
  ∃ (k : ℕ) (Q : Fin n → Fin n → MvPolynomial (Fin 2) ℝ),
    ∀ (z : ℂˣ) (i j : Fin n),
      (ρ z : Matrix (Fin n) (Fin n) ℝ) i j =
        MvPolynomial.eval ![(z : ℂ).re, (z : ℂ).im] (Q i j) / normSq (z : ℂ) ^ k

/-- `G` is the group of real points of an algebraic subgroup of `GL_n` over `ℝ`: it is the zero
set in `GL_n(ℝ)` of a set of real polynomials in the matrix entries. -/
def IsRealAlgebraicSubgroup {n : ℕ} (G : Subgroup (GL (Fin n) ℝ)) : Prop :=
  ∃ P : Set (MvPolynomial (Fin n × Fin n) ℝ), ∀ g : GL (Fin n) ℝ,
    g ∈ G ↔ ∀ p ∈ P,
      MvPolynomial.eval (fun ij : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℝ) ij.1 ij.2) p = 0

/-- `Hom(𝕊, G)`, as a subset of `C(ℂˣ, Mₙ(ℝ))` (compact-open topology): the maps `z ↦ ρ(z)` for
algebraic homomorphisms `ρ : ℂˣ → GL_n(ℝ)` with values in `G`. -/
noncomputable def homS {n : ℕ} (G : Subgroup (GL (Fin n) ℝ)) : Set C(ℂˣ, Matrix (Fin n) (Fin n) ℝ) :=
  {f | ∃ ρ : ℂˣ →* GL (Fin n) ℝ, IsAlgebraicRep ρ ∧ (∀ z, ρ z ∈ G) ∧
    ∀ z, f z = (ρ z : Matrix (Fin n) (Fin n) ℝ)}

/-- Conjugating a map `ℂˣ → Mₙ(ℝ)` by `g ∈ GL_n(ℝ)`: `z ↦ g f(z) g⁻¹`. -/
noncomputable def conj {n : ℕ} (g : GL (Fin n) ℝ) (f : C(ℂˣ, Matrix (Fin n) (Fin n) ℝ)) : ℂˣ → Matrix (Fin n) (Fin n) ℝ :=
  fun z => (g : Matrix (Fin n) (Fin n) ℝ) * f z * ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)

/-- For every affine algebraic group `G` over `ℝ`, every connected component of `Hom(𝕊, G)` is a
`G(ℝ)⁺`-conjugacy class: the component of `f` is exactly the set of conjugates of `f` by elements
of the identity component `G(ℝ)⁺`. -/
theorem main :
    ∀ (n : ℕ) (G : Subgroup (GL (Fin n) ℝ)), IsRealAlgebraicSubgroup G →
      ∀ f ∈ homS G,
        connectedComponentIn (homS G) f =
          {f' : C(ℂˣ, Matrix (Fin n) (Fin n) ℝ) | ∃ g ∈ connectedComponent (1 : G), ⇑f' = conj (g : GL (Fin n) ℝ) f} := by
  sorry

end OMA.S_mo_24134
