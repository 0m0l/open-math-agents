import OMAStatements.S_arxiv_1906_04971
import Mathlib

namespace OMA.R_arxiv_1906_04971_R1

open Filter Topology OMA.S_arxiv_1906_04971

private def kernels (G : Type) [Group G] : Prop :=
  ∀ (Q : Type) [Group Q] (π : G →* Q), Function.Surjective π →
    Group.IsVirtuallyNilpotent Q → π.ker.FG

private def family {G : Type} [Group G] (S : Finset G) (μ : G → ℝ) :=
  Submodule.span ℝ (harmonicFunctions S μ)

/-- A family with a separate unbounded ray for each function is independent
even after individually bounded perturbations. -/
def H1 : Prop :=
  ∀ (X : Type) (u v : ℕ → X → ℝ) (B : ℕ → ℝ),
    (∀ i x, dist (u i x) (v i x) ≤ B i) →
    (∀ i (r : ℝ), ∃ x, r < u i x ∧ ∀ j, j ≠ i → u j x = 0) →
    LinearIndependent ℝ v

/-- Bounded total variation along the heat iterates supplies a harmonic
function at bounded distance from the initial profile. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G) (μ : G → ℝ),
    (∀ s, 0 ≤ μ s) →
    (∀ x, Summable (fun s => μ s * (1 + (wordLength S (x*s) : ℝ)))) →
    ∀ (u : ℕ → G → ℝ) (B C : ℝ), 0 < C →
      (∀ n x, |u n x| ≤ C * (1 + (wordLength S x : ℝ))) →
      (∀ n x, HasSum (fun s => μ s * u n (x*s)) (u (n+1) x)) →
      (∀ x, Summable fun n => dist (u n x) (u (n+1) x)) →
      (∀ x, (∑' n, dist (u n x) (u (n+1) x)) ≤ B) →
      ∃ v ∈ harmonicFunctions S μ, ∀ x, dist (u 0 x) (v x) ≤ B

/-- Profiles from disconnected character half spaces, including passage
from a finite index subgroup to the ambient walk. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G),
    (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ μ : G → ℝ, admissible S μ → ¬ kernels G →
    (∀ x, Summable (fun s => μ s * (1 + (wordLength S (x*s) : ℝ)))) ∧
    ∃ (u : ℕ → ℕ → G → ℝ) (B C : ℕ → ℝ),
      (∀ i, 0 < C i) ∧
      (∀ i n x, |u i n x| ≤ C i * (1 + (wordLength S x : ℝ))) ∧
      (∀ i n x, HasSum (fun s => μ s * u i n (x*s)) (u i (n+1) x)) ∧
      (∀ i x, Summable fun n => dist (u i n x) (u i (n+1) x)) ∧
      (∀ i x, (∑' n, dist (u i n x) (u i (n+1) x)) ≤ B i) ∧
      ∀ i (r : ℝ), ∃ x, r < u i 0 x ∧ ∀ j, j ≠ i → u j 0 x = 0

/-- Polynomial growth implies finite dimension. In the converse direction
only groups with finitely generated kernels to virtually nilpotent quotients remain. -/
def H4 : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G),
    (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ μ : G → ℝ, admissible S μ →
    (polynomialGrowth S → FiniteDimensional ℝ (family S μ)) ∧
    (kernels G → FiniteDimensional ℝ (family S μ) → polynomialGrowth S)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_1906_04971.main := by
  intro independent limit profiles rest G inst S inv gen μ hm
  obtain ⟨fwd,back⟩ := rest G S inv gen μ hm
  refine ⟨fwd,fun fd => back ?_ fd⟩
  by_contra bad
  obtain ⟨hs,u,B,C,hc,growth,heat,conv,bound,rays⟩ := profiles G S inv gen μ hm bad
  choose v hv close using fun i => limit G S μ hm.1 hs (u i) (B i) (C i)
    (hc i) (growth i) (heat i) (conv i) (bound i)
  have lin := independent G (fun i => u i 0) v B close rays
  let w : ℕ → family S μ := fun i => ⟨v i,Submodule.subset_span (hv i)⟩
  let fin : FiniteDimensional ℝ (family S μ) := fd
  apply Module.Finite.not_linearIndependent_of_infinite (R := ℝ) w
  exact LinearIndependent.of_comp (family S μ).subtype lin

end OMA.R_arxiv_1906_04971_R1
