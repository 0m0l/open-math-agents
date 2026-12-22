import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R2

-- Reduction Erdos19.erdos_19.variants.large_n.R2.H1.R1 of Erdos19.erdos_19.variants.large_n.R2.H1
-- Adapted from Apache-2.0 https://github.com/plby/lean-proofs (ErdosProblems/Erdos76)
-- Splits Pippenger-Spencer edge coloring into:
--   H1: sharp two-sided fixed-length inner marginal for exact-regular hypergraphs
--   H2: outer nibble iteration turning the sharp inner marginal into near-regular edge coloring

namespace OMA.R_Erdos19_erdos_19_variants_large_n_R2_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ ζ : ℝ, 0 < ζ → ζ < 1 →
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ L D₀ : ℕ, 0 < D₀ ∧
      ∀ (V E : Type) [DecidableEq V] [Fintype E] [DecidableEq E]
        (vs : Finset V) (supp : E → Finset V), (∀ e, supp e ⊆ vs) →
        ∀ D : ℕ, D₀ ≤ D → (∀ e, (supp e).card = k) →
        (∀ v ∈ vs, (Finset.univ.filter fun e => v ∈ supp e).card = D) →
        (∀ u ∈ vs, ∀ v ∈ vs, u ≠ v →
          ((Finset.univ.filter fun e => u ∈ supp e ∧ v ∈ supp e).card : ℝ) < η * (D : ℝ)) →
        ∃ p : E → ℝ, (∀ e, 0 ≤ p e) ∧ (∀ e, p e ≤ 1) ∧
          ∀ e,
            let m := ∑ X : Fin L → Finset E,
              (∏ j : Fin L, (∏ f ∈ X j, p f) * ∏ f ∈ Finset.univ \ X j, (1 - p f)) *
                if e ∈ (List.ofFn X).foldl (fun M S =>
                  let L' := S.filter fun a => a ∉ M ∧ ∀ b ∈ M, Disjoint (supp a) (supp b)
                  M ∪ L'.filter fun a => ∀ b ∈ L', a ≠ b → Disjoint (supp a) (supp b)) ∅
                then (1 : ℝ) else 0
            (1 - ζ) / (D : ℝ) ≤ m ∧ m ≤ (1 + ζ) / (D : ℝ)

def H2 : Prop :=
  (∀ k : ℕ, 0 < k → ∀ ζ : ℝ, 0 < ζ → ζ < 1 →
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ L D₀ : ℕ, 0 < D₀ ∧
      ∀ (V E : Type) [DecidableEq V] [Fintype E] [DecidableEq E]
        (vs : Finset V) (supp : E → Finset V), (∀ e, supp e ⊆ vs) →
        ∀ D : ℕ, D₀ ≤ D → (∀ e, (supp e).card = k) →
        (∀ v ∈ vs, (Finset.univ.filter fun e => v ∈ supp e).card = D) →
        (∀ u ∈ vs, ∀ v ∈ vs, u ≠ v →
          ((Finset.univ.filter fun e => u ∈ supp e ∧ v ∈ supp e).card : ℝ) < η * (D : ℝ)) →
        ∃ p : E → ℝ, (∀ e, 0 ≤ p e) ∧ (∀ e, p e ≤ 1) ∧
          ∀ e,
            let m := ∑ X : Fin L → Finset E,
              (∏ j : Fin L, (∏ f ∈ X j, p f) * ∏ f ∈ Finset.univ \ X j, (1 - p f)) *
                if e ∈ (List.ofFn X).foldl (fun M S =>
                  let L' := S.filter fun a => a ∉ M ∧ ∀ b ∈ M, Disjoint (supp a) (supp b)
                  M ∪ L'.filter fun a => ∀ b ∈ L', a ≠ b → Disjoint (supp a) (supp b)) ∅
                then (1 : ℝ) else 0
            (1 - ζ) / (D : ℝ) ≤ m ∧ m ≤ (1 + ζ) / (D : ℝ)) →
  ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∃ D₀ : ℕ,
      ∀ (V E : Type) [DecidableEq V] [Fintype E] [DecidableEq E]
        (vs : Finset V) (supp : E → Finset V),
        (∀ e, supp e ⊆ vs) →
        ∀ D : ℕ, D₀ ≤ D → (∀ e, (supp e).card = k) →
        (∀ v ∈ vs, (1 - δ) * (D : ℝ) ≤ ((Finset.univ.filter fun e => v ∈ supp e).card : ℝ)) →
        (∀ v ∈ vs, (Finset.univ.filter fun e => v ∈ supp e).card ≤ D) →
        (∀ u ∈ vs, ∀ v ∈ vs, u ≠ v →
          ((Finset.univ.filter fun e => u ∈ supp e ∧ v ∈ supp e).card : ℝ) < δ * (D : ℝ)) →
        ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ (1 + ε) * (D : ℝ) ∧
          ∃ c : E → Fin q, ∀ e f : E, e ≠ f → (supp e ∩ supp f).Nonempty → c e ≠ c f

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_variants_large_n_R2.H1 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos19_erdos_19_variants_large_n_R2_H1_R1
