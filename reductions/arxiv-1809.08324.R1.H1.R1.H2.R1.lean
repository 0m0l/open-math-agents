import OMAReductions.R_arxiv_1809_08324_R1_H1_R1

/-!
# Low outdegree in the bipartite Caccetta–Häggkvist triangle case

Swapping the two parts lets the upstream four-cycle theorem handle
\(\alpha+2\beta>1\). The remaining parameters split at \(\alpha+\beta=1/2\).
The strict upper half is covered by Seymour–Spirkl, arXiv:1809.08324v2,
Theorem 7.1. In the lower half the hypothesis \(3\alpha+\beta>1\)
forces \(1/4<\alpha<1/3\) and \(0<\beta<1/4\).

Credit: @joce
-/

namespace OMA.R_arxiv_1809_08324_R1_H1_R1_H2_R1

open Finset

/-- The part of the target in the strict range of Seymour–Spirkl Theorem 7.1
that remains after applying the four-cycle theorem in both directions. -/
def H1 : Prop :=
  ∀ α β : ℝ, 1 / 5 < α → α < 1 / 3 → 0 < β → 1 < 3 * α + β →
    2 * α + β ≤ 1 → α + 2 * β ≤ 1 → 1 / 2 < α + β →
    ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
      (r : A → B → Prop) (s : B → A → Prop) [∀ a, DecidablePred (r a)]
      [∀ b, DecidablePred (s b)],
      (∀ a, β * Fintype.card B ≤ (univ.filter (r a)).card) →
      (∀ b, α * Fintype.card A ≤ (univ.filter (s b)).card) →
      ∃ j, 1 ≤ j ∧ j ≤ 3 ∧ ∃ (a : ℕ → A) (b : ℕ → B), a j = a 0 ∧
        ∀ i < j, r (a i) (b i) ∧ s (b i) (a (i + 1))

/-- The complementary asymmetric region below or on the half-sum line. -/
def H2 : Prop :=
  ∀ α β : ℝ, 1 / 4 < α → α < 1 / 3 → 0 < β → α + β ≤ 1 / 2 → 1 < 3 * α + β →
    ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
      (r : A → B → Prop) (s : B → A → Prop) [∀ a, DecidablePred (r a)]
      [∀ b, DecidablePred (s b)],
      (∀ a, β * Fintype.card B ≤ (univ.filter (r a)).card) →
      (∀ b, α * Fintype.card A ≤ (univ.filter (s b)).card) →
      ∃ j, 1 ≤ j ∧ j ≤ 3 ∧ ∃ (a : ℕ → A) (b : ℕ → B), a j = a 0 ∧
        ∀ i < j, r (a i) (b i) ∧ s (b i) (a (i + 1))

theorem main : H1 → H2 → OMA.R_arxiv_1809_08324_R1_H1_R1.H2 := by
  intro habove hbelow α β hα hαlt hβ h3 h2 A B _ _ _ _ r s _ _ hr hs
  by_cases hswap : 1 < 2 * β + α
  · obtain ⟨b₀, a₀, b₁, a₁, h₀, h₁, h₂, h₃⟩ :=
      OMA.R_arxiv_1809_08324_R1.four s r β α hβ hα hswap hs hr
    refine ⟨2, by decide, by decide, (fun i => if i = 1 then a₁ else a₀),
      (fun i => if i = 1 then b₀ else b₁), by simp, ?_⟩
    intro i hi
    interval_cases i <;> simp [h₀, h₁, h₂, h₃]
  · have h2swap : α + 2 * β ≤ 1 := by linarith [le_of_not_gt hswap]
    by_cases hhalf : 1 / 2 < α + β
    · have hfifth : 1 / 5 < α := by linarith
      exact habove α β hfifth hαlt hβ h3 h2 h2swap hhalf A B r s hr hs
    · have hhalf' : α + β ≤ 1 / 2 := le_of_not_gt hhalf
      have hquarter : 1 / 4 < α := by linarith
      exact hbelow α β hquarter hαlt hβ hhalf' h3 A B r s hr hs

end OMA.R_arxiv_1809_08324_R1_H1_R1_H2_R1
