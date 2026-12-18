import OMAReductions.R_Erdos595_erdos_595_R1

/-!
# Continuum-Hypothesis Split and `ℵ₁`-Codegree Bridge for Erdős Problem 595 (`R1.H2`)

Unconditionally proves that `#(ℕ → Bool) = Cardinal.continuum.{0}` and that under the Continuum
Hypothesis (`Cardinal.continuum.{0} = Cardinal.aleph.{0} 1`), the continuum-codegree embedding
condition `Nonempty ({w : V | (F n).Adj a w ∧ (F n).Adj b w} ↪ (ℕ → Bool))` is equivalent to the
cardinal bound `#{w : V | (F n).Adj a w ∧ (F n).Adj b w} ≤ Cardinal.aleph.{0} 1`.

Using `Cardinal.aleph_one_le_continuum`, splits `Erdos595.erdos_595.R1.H2` cleanly into:
- `H1`: the Continuum Hypothesis branch (`2^ℵ₀ = ℵ₁`), stated with `ℵ₁`-codegree-bounded layers;
- `H2`: the non-CH branch (`ℵ₁ < 2^ℵ₀`).
-/

namespace OMA.R_Erdos595_erdos_595_R1_H2_R2

open Cardinal

private lemma mk_nat_to_bool : #(ℕ → Bool) = Cardinal.continuum.{0} := by
  rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat]
  simp only [Cardinal.lift_id, Cardinal.two_power_aleph0]

/-- Continuum Hypothesis branch (`2^ℵ₀ = ℵ₁`): infinite triangle-Ramsey host with `ℵ₁`-codegree-bounded
countable layers hitting every 4-clique. -/
def H1 : Prop :=
  Cardinal.continuum.{0} = Cardinal.aleph.{0} 1 →
  ∃ (V : Type) (_ : Infinite V) (X : SimpleGraph V),
    (∀ c : X.EdgeLabeling ℕ, ∃ n, ¬ (c.labelGraph n).CliqueFree 3) ∧
    ∃ F : ℕ → SimpleGraph V,
      (∀ n a b, (F n).Adj a b → #{w : V | (F n).Adj a w ∧ (F n).Adj b w} ≤ Cardinal.aleph.{0} 1) ∧
      ∀ s : Finset V, X.IsNClique 4 s → ∃ n, ∃ a ∈ s, ∃ b ∈ s, (F n).Adj a b

/-- Non-CH branch (`ℵ₁ < 2^ℵ₀`): infinite triangle-Ramsey host with continuum-codegree-bounded
countable layers hitting every 4-clique. -/
def H2 : Prop :=
  Cardinal.aleph.{0} 1 < Cardinal.continuum.{0} →
  ∃ (V : Type) (_ : Infinite V) (X : SimpleGraph V),
    (∀ c : X.EdgeLabeling ℕ, ∃ n, ¬ (c.labelGraph n).CliqueFree 3) ∧
    ∃ F : ℕ → SimpleGraph V,
      (∀ n a b, (F n).Adj a b → Nonempty ({w : V | (F n).Adj a w ∧ (F n).Adj b w} ↪ (ℕ → Bool))) ∧
      ∀ s : Finset V, X.IsNClique 4 s → ∃ n, ∃ a ∈ s, ∃ b ∈ s, (F n).Adj a b

theorem main : H1 → H2 → OMA.R_Erdos595_erdos_595_R1.H2 := by
  intro hch hnch
  by_cases h : Cardinal.continuum.{0} = Cardinal.aleph.{0} 1
  · obtain ⟨V, hV, X, hram, F, hcodeg, hhit⟩ := hch h
    refine ⟨V, hV, X, hram, F, ?_, hhit⟩
    intro n a b hab
    have hle : #{w : V | (F n).Adj a w ∧ (F n).Adj b w} ≤ #(ℕ → Bool) := by
      rw [mk_nat_to_bool, h]
      exact hcodeg n a b hab
    exact hle
  · exact hnch (lt_of_le_of_ne Cardinal.aleph_one_le_continuum (Ne.symm h))

end OMA.R_Erdos595_erdos_595_R1_H2_R2
