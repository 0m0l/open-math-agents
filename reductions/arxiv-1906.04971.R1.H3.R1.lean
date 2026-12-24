import OMAReductions.R_arxiv_1906_04971_R1
import Mathlib

namespace OMA.R_arxiv_1906_04971_R1_H3_R1

open Filter Topology OMA.S_arxiv_1906_04971

private def kernels (G : Type) [Group G] : Prop :=
  ∀ (Q : Type) [Group Q] (π : G →* Q), Function.Surjective π →
    Group.IsVirtuallyNilpotent Q → π.ker.FG

/-- Integrability of translated linear weights. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G),
    (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ μ : G → ℝ, admissible S μ →
    ∀ x, Summable (fun s => μ s * (1 + (wordLength S (x*s) : ℝ)))

/-- A bounded nonnegative potential paying for the one-step error gives uniform
total variation, with no bound on the support of the increment law. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (μ : G → ℝ), (∀ s, 0 ≤ μ s) → HasSum μ 1 →
    ∀ (w f W : G → ℝ) (B C : ℝ), 0 ≤ B → 0 < C →
    (∀ x, 1 ≤ w x) → (∀ x, Summable (fun s => μ s * w (x*s))) →
    (∀ x, |f x| ≤ C * w x) → (∀ x, 0 ≤ W x) → (∀ x, W x ≤ B) →
    (∀ x, |f x - (∑' s, μ s * f (x*s))| + (∑' s, μ s * W (x*s)) ≤ W x) →
    ∃ u : ℕ → G → ℝ, u 0 = f ∧ (∀ n x, |u n x| ≤ (C+B) * w x) ∧
      (∀ n x, HasSum (fun s => μ s * u n (x*s)) (u (n+1) x)) ∧
      (∀ x, Summable fun n => dist (u n x) (u (n+1) x)) ∧
      ∀ x, (∑' n, dist (u n x) (u (n+1) x)) ≤ B

/-- Component profiles and bounded occupation potentials for their boundary errors. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G),
    (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ μ : G → ℝ, admissible S μ → ¬ kernels G →
    ∃ (f W : ℕ → G → ℝ) (B C : ℕ → ℝ),
      (∀ i, 0 ≤ B i) ∧ (∀ i, 0 < C i) ∧
      (∀ i x, |f i x| ≤ C i * (1 + (wordLength S x : ℝ))) ∧
      (∀ i x, 0 ≤ W i x) ∧ (∀ i x, W i x ≤ B i) ∧
      (∀ i x, |f i x - (∑' s, μ s * f i (x*s))| +
        (∑' s, μ s * W i (x*s)) ≤ W i x) ∧
      ∀ i (r : ℝ), ∃ x, r < f i x ∧ ∀ j, j ≠ i → f j x = 0

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1906_04971_R1.H3 := by
  intro integrable iterate data G inst S inv gen μ hm bad
  have hs := integrable G S inv gen μ hm
  obtain ⟨f,W,B,C,hb,hc,grow,pos,bd,pay,rays⟩ := data G S inv gen μ hm bad
  choose u hu h1 h2 h3 h4 using fun i => iterate G μ hm.1 hm.2.1
    (fun x => 1 + (wordLength S x : ℝ)) (f i) (W i) (B i) (C i)
    (hb i) (hc i) (fun _ => by simp) hs (grow i) (pos i) (bd i) (pay i)
  refine ⟨hs,u,B,(fun i => C i + B i),fun i => add_pos_of_pos_of_nonneg (hc i) (hb i),
    h1,h2,h3,h4,?_⟩
  simp_rw [hu]
  exact rays

end OMA.R_arxiv_1906_04971_R1_H3_R1
