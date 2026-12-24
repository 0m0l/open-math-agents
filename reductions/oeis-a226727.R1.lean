import OMAStatements.S_oeis_a226727
import Mathlib

open OMA.S_oeis_a226727

namespace OMA.R_oeis_a226727_R1

/-- Caso acotado: el numero `C` de primos entre los primeros 25 terminos existe. -/
def H1 : Prop :=
  ∃ C : ℕ, C = ((Finset.range 25).filter (fun i => (a i).Prime)).card

/-- Caso general restante: los primos de la cola `i >= 25` tienen densidad uno. -/
def H2 : Prop :=
  Filter.Tendsto
    (fun N : ℕ => (((Finset.range N).filter (fun i => 25 ≤ i ∧ (a i).Prime)).card : ℝ) / N)
    Filter.atTop (nhds 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a226727.main := by
  rintro ⟨C, hC⟩ h2
  have hsplit : ∀ N : ℕ, 25 ≤ N →
      ((Finset.range N).filter (fun i => (a i).Prime)).card
        = ((Finset.range N).filter (fun i => 25 ≤ i ∧ (a i).Prime)).card + C := by
    intro N hN
    have hunion : (Finset.range N).filter (fun i => (a i).Prime)
        = (Finset.range 25).filter (fun i => (a i).Prime)
          ∪ (Finset.range N).filter (fun i => 25 ≤ i ∧ (a i).Prime) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
      constructor
      · rintro ⟨hxN, hP⟩
        rcases lt_or_ge x 25 with h | h
        · exact Or.inl ⟨h, hP⟩
        · exact Or.inr ⟨hxN, h, hP⟩
      · rintro (⟨hx, hP⟩ | ⟨hxN, h25, hP⟩)
        · exact ⟨by omega, hP⟩
        · exact ⟨hxN, hP⟩
    have hdisj : Disjoint ((Finset.range 25).filter (fun i => (a i).Prime))
        ((Finset.range N).filter (fun i => 25 ≤ i ∧ (a i).Prime)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_range] at hx1 hx2
      omega
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    omega
  have hlim : Filter.Tendsto
      (fun N : ℕ => ((((Finset.range N).filter (fun i => 25 ≤ i ∧ (a i).Prime)).card : ℝ)
        + (C : ℝ)) / N) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto
        (fun N : ℕ => (((Finset.range N).filter (fun i => 25 ≤ i ∧ (a i).Prime)).card : ℝ) / N)
        Filter.atTop (nhds 1) := h2
    have hc : Filter.Tendsto (fun N : ℕ => (C : ℝ) / N) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (C : ℝ)
    have hsum := h1.add hc
    simpa [add_div] using hsum
  have heq : (fun N : ℕ => (((Finset.range N).filter (fun i => (a i).Prime)).card : ℝ) / N)
      =ᶠ[Filter.atTop]
      (fun N : ℕ => ((((Finset.range N).filter (fun i => 25 ≤ i ∧ (a i).Prime)).card : ℝ)
        + (C : ℝ)) / N) := by
    filter_upwards [Filter.eventually_ge_atTop 25] with N hN
    rw [hsplit N hN]
    push_cast
    ring
  exact (Filter.tendsto_congr' heq).2 hlim

end OMA.R_oeis_a226727_R1
