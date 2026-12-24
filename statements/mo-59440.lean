import Mathlib

/-!
# Connes fusion and the composition of completely positive maps: a Gram-data reformulation and some positive cases
Source: https://mathoverflow.net/questions/59440
Question (quoted): "Precisely when is $H_{\phi}\otimes_{N} H_{\psi} \cong H_{\psi \circ \phi}$?
It is true if the maps are unital *-homomorphisms, but is false when both maps are $\tau$.
Are there any other cases where the statement is true?"

Proved here: let N be a C*-algebra, τ a tracial continuous linear functional on N, and φ, ψ
continuous linear maps N → N. Let H carry a bimodule action ρ with a family u(b), b ∈ N, whose
translates ρ(a,c) u(b) span a dense subspace and with
  ⟪u(b), ρ(x,y) u(d)⟫ = τ(ψ(b* φ(x) d) y),
and let K carry a bimodule action σ with a cyclic vector η satisfying
  ⟪η, σ(x,y) η⟫ = τ(ψ(φ(x)) y).
Then (1) H and K are unitarily isomorphic as bimodules if and only if `scalarCriterion` holds:
for each b there is a sequence of finite formal sums of pairs in N whose mixed moments for ψ ∘ φ
converge, jointly in both indices, to τ(ψ(b* φ(x) d) y) for all b, d, x, y; (2) they are isomorphic
whenever ψ is multiplicative and *-preserving (not necessarily unital), with φ arbitrary; (3) they
are isomorphic whenever φ, or ψ, is x ↦ t* x t for an invertible t ∈ N, with the other map arbitrary.

Relation to the question: part (1) is not a characterization in terms of φ and ψ; it only restates
"the fusion embeds bimodularly into H_{ψ∘φ}" as scalar Gram-matching conditions (an embedding the
other way always exists), so it does not answer "precisely when". The substantive content is the
positive cases (2) and (3), which answer the follow-up "are there any other cases" only partially:
(2) extends the post's unital *-homomorphism case to any *-homomorphism ψ with φ arbitrary, and (3)
adds conjugation by an invertible element in either slot.

Not settled here: an intrinsic condition on φ and ψ (for instance in the spirit of the comments'
abelian picture: atomic disintegration / dimension at most one) that is equivalent to the
isomorphism; the full list of cases where it holds or fails.

Modelling choices: `Action` is an abstract bimodule action (a, b) ↦ (ξ ↦ a ξ b) by bounded operators
with unit, composition and adjoint laws; no normality or ultraweak continuity is imposed. The two
correspondences are not constructed: H (the Connes fusion H_φ ⊗_N H_ψ, with u(b) playing
(ξ_φ b) ⊗ ξ_ψ) and K (the Stinespring/GNS space H_{ψ∘φ}) are any Hilbert spaces with actions
satisfying the density/cyclicity hypotheses (`total`) and the Gram identities above, which are the
identities those standard models satisfy; the theorem applies to them through these identities.
N is any C*-algebra and φ, ψ any continuous linear maps (no II₁-factor, complete positivity or
normality assumed), which is more general than the post. `bimoduleIso` is a surjective linear
isometry intertwining the actions, not required to send η to u(1). `Packet` / `moment` are finite
ℂ-combinations of pairs (a₁, a₂) standing for a₁ η a₂ and their inner-product formula.

Credit: @mjkang-estrella
-/

open scoped InnerProductSpace ComplexConjugate
open Filter Topology
noncomputable section
namespace OMA.S_mo_59440

variable {N : Type*} [CStarAlgebra N]
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

structure Action (N H : Type*) [CStarAlgebra N] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  op : N → N → H →L[ℂ] H
  unit : ∀ ξ, op 1 1 ξ = ξ
  mul : ∀ a b c d ξ, op a b (op c d ξ) = op (a * c) (d * b) ξ
  adj : ∀ a b, (op a b).adjoint = op (star a) (star b)

def total (ρ : Action N H) (u : N → H) : Prop :=
  Dense (Submodule.span ℂ (Set.range fun p : N × N × N =>
    ρ.op p.1 p.2.2 (u p.2.1)) : Set H)

def bimoduleIso (ρ : Action N H) (σ : Action N K) : Prop :=
  ∃ e : H ≃ₗᵢ[ℂ] K, ∀ a b ξ, e (ρ.op a b ξ) = σ.op a b (e ξ)

abbrev Packet (N : Type*) := (N × N) →₀ ℂ

def moment (τ : N →L[ℂ] ℂ) (θ : N →L[ℂ] N)
    (p q : Packet N) (x y : N) : ℂ :=
  p.sum fun a s => q.sum fun b t =>
    conj s * (t * τ (θ (star a.1 * (x * b.1)) * ((b.2 * y) * star a.2)))

def scalarCriterion (τ : N →L[ℂ] ℂ) (φ ψ : N →L[ℂ] N) : Prop :=
  ∃ p : N → ℕ → Packet N, ∀ b d x y : N,
    Tendsto (fun ij : ℕ × ℕ => moment τ (ψ.comp φ) (p b ij.1) (p d ij.2) x y)
      atTop (𝓝 (τ (ψ (star b * φ x * d) * y)))

theorem main : ∀ {N : Type*} [CStarAlgebra N]
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (τ : N →L[ℂ] ℂ) (φ ψ : N →L[ℂ] N), (∀ a b, τ (a * b) = τ (b * a)) →
    ∀ (ρ : Action N H) (σ : Action N K) (u : N → H) (η : K),
    total ρ u → (∀ b d x y, ⟪u b, ρ.op x y (u d)⟫_ℂ = τ (ψ (star b * φ x * d) * y)) →
    total σ (fun _ => η) → (∀ x y, ⟪η, σ.op x y η⟫_ℂ = τ (ψ (φ x) * y)) →
    (bimoduleIso ρ σ ↔ scalarCriterion τ φ ψ) ∧
    ((∀ x y, ψ (x * y) = ψ x * ψ y) → (∀ x, ψ (star x) = star (ψ x)) → bimoduleIso ρ σ) ∧
    (∀ t : Nˣ, (∀ x, φ x = star (t : N) * x * (t : N)) → bimoduleIso ρ σ) ∧
    (∀ t : Nˣ, (∀ x, ψ x = star (t : N) * x * (t : N)) → bimoduleIso ρ σ) := by
  sorry

end OMA.S_mo_59440
