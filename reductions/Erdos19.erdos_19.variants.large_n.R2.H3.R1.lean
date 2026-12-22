import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R2

-- Reduction Erdos19.erdos_19.variants.large_n.R2.H3.R1 of step Erdos19.erdos_19.variants.large_n.R2.H3
-- Adapted from https://github.com/plby/lean-proofs (Apache-2.0),
-- src/latest/ErdosProblems/Erdos19/SavingFullCompletion.lean.

namespace OMA.R_Erdos19_erdos_19_variants_large_n_R2_H3_R1

open Finset

def H1 : Prop :=
  (∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ D₀ : ℕ,
    ∀ (V E : Type) [DecidableEq V] [Fintype E] [DecidableEq E] (vs : Finset V) (supp : E → Finset V),
      (∀ e, supp e ⊆ vs) → ∀ D : ℕ, D₀ ≤ D → (∀ e, (supp e).card = k) →
      (∀ v ∈ vs, (1 - δ) * (D : ℝ) ≤ ((univ.filter fun e => v ∈ supp e).card : ℝ)) →
      (∀ v ∈ vs, (univ.filter fun e => v ∈ supp e).card ≤ D) →
      (∀ u ∈ vs, ∀ v ∈ vs, u ≠ v → ((univ.filter fun e => u ∈ supp e ∧ v ∈ supp e).card : ℝ) < δ * (D : ℝ)) →
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ (1 + ε) * (D : ℝ) ∧
        ∃ c : E → Fin q, ∀ e f : E, e ≠ f → (supp e ∩ supp f).Nonempty → c e ≠ c f) →
  ∀ B₀ : ℕ, ∃ b : ℕ, 655360 < b ∧ B₀ ≤ b ∧ ∀ a u ell : ℕ, 512 ≤ a → 0 < u →
    let r := 16 * a * (16 * b ^ 4) + 1
    ∃ R N : ℕ, ell * r ≤ R ∧ r < R ∧ ∀ n : ℕ, N ≤ n → ∀ H : Finset (Finset (Fin n)),
      (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) → (∀ A ∈ H, 2 ≤ A.card) →
      (∃ c : Finset (Fin n) → Fin n, ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∨
      (let J := H.filter fun A => r ≤ A.card
       ∃ c : Finset (Fin n) → Fin (n - n / (4 * b ^ 4)),
         (∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧
         ∃ P : Finset (Fin (n - n / (4 * b ^ 4))), P.card = n / (4 * b ^ 4) ∧
           (∀ A ∈ J, A.card < R → c A ∈ P) ∧
           (∀ x ∈ P, ((J.filter fun A => c A = x).biUnion id).card ≤ n / a) ∧
           (∀ x, x ∉ P → (J.filter fun A => c A = x).card ≤ 1 ∨
             ((J.filter fun A => c A = x).biUnion id).card ≤ 16 * (n / u)))

def H2 : Prop :=
  (∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ D₀ : ℕ,
    ∀ (V E : Type) [DecidableEq V] [Fintype E] [DecidableEq E] (vs : Finset V) (supp : E → Finset V),
      (∀ e, supp e ⊆ vs) → ∀ D : ℕ, D₀ ≤ D → (∀ e, (supp e).card = k) →
      (∀ v ∈ vs, (1 - δ) * (D : ℝ) ≤ ((univ.filter fun e => v ∈ supp e).card : ℝ)) →
      (∀ v ∈ vs, (univ.filter fun e => v ∈ supp e).card ≤ D) →
      (∀ u ∈ vs, ∀ v ∈ vs, u ≠ v → ((univ.filter fun e => u ∈ supp e ∧ v ∈ supp e).card : ℝ) < δ * (D : ℝ)) →
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ (1 + ε) * (D : ℝ) ∧
        ∃ c : E → Fin q, ∀ e f : E, e ≠ f → (supp e ∩ supp f).Nonempty → c e ≠ c f) →
  (∀ B₀ : ℕ, ∃ b : ℕ, 655360 < b ∧ B₀ ≤ b ∧ ∀ a u ell : ℕ, 512 ≤ a → 0 < u →
    let r := 16 * a * (16 * b ^ 4) + 1
    ∃ R N : ℕ, ell * r ≤ R ∧ r < R ∧ ∀ n : ℕ, N ≤ n → ∀ H : Finset (Finset (Fin n)),
      (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) → (∀ A ∈ H, 2 ≤ A.card) →
      (∃ c : Finset (Fin n) → Fin n, ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∨
      (let J := H.filter fun A => r ≤ A.card
       ∃ c : Finset (Fin n) → Fin (n - n / (4 * b ^ 4)),
         (∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧
         ∃ P : Finset (Fin (n - n / (4 * b ^ 4))), P.card = n / (4 * b ^ 4) ∧
           (∀ A ∈ J, A.card < R → c A ∈ P) ∧
           (∀ x ∈ P, ((J.filter fun A => c A = x).biUnion id).card ≤ n / a) ∧
           (∀ x, x ∉ P → (J.filter fun A => c A = x).card ≤ 1 ∨
             ((J.filter fun A => c A = x).biUnion id).card ≤ 16 * (n / u)))) →
  ∀ s : ℕ, 0 < s → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ H : Finset (Finset (Fin n)),
    (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) → (∀ A ∈ H, 2 ≤ A.card) →
    n ^ 2 ≤ s * ((univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset (Fin n)) ∉ H)).card →
    ∃ c : Finset (Fin n) → Fin n, ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_variants_large_n_R2.H3 :=
  fun h1 h2 hps => h2 hps (h1 hps)

end OMA.R_Erdos19_erdos_19_variants_large_n_R2_H3_R1
