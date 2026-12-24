import OMAReductions.R_Erdos647_erdos_647_variants_lim_R2

/-! Strictly increasing relay-sequence reduction for `Erdos647.erdos_647.variants.lim.R2.H3`. -/

-- Credit: @ava-huang-dev

namespace OMA.R_Erdos647_erdos_647_variants_lim_R2_H3_R1

open ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ (g a : ℕ → ℕ), StrictMono a →
    (∀ i : ℕ, a (i + 1) ≤ g (a i)) →
    ∀ n : ℕ, a 0 < n → ∃ m : ℕ, m < n ∧ n ≤ g m

def H2 : Prop :=
  ∀ M : ℕ, ∃ a : ℕ → ℕ, StrictMono a ∧
    ∀ i : ℕ, a (i + 1) + M ≤ σ 0 (a i) + a i

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_variants_lim_R2.H3 := by
  intro hcover hchain M
  obtain ⟨a, hmono, hstep⟩ := hchain M
  refine ⟨a 0 + 1, fun n hn => ?_⟩
  have hstep' : ∀ i : ℕ, a (i + 1) ≤ σ 0 (a i) + a i - M := fun i => by
    have := hstep i; omega
  obtain ⟨m, hmn, hle⟩ := hcover (fun x => σ 0 x + x - M) a hmono hstep' n (by omega)
  exact ⟨m, hmn, by omega⟩

end OMA.R_Erdos647_erdos_647_variants_lim_R2_H3_R1
