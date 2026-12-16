import OMAReductions.R_wpc_smale_6_central_configurations_R3

namespace OMA.R_wpc_smale_6_central_configurations_R3_H2_R1

open OMA.S_wpc_smale_6_central_configurations

private lemma finite_classes_zero :
    ∃ T : Finset (Fin 0 → ℂ), ∀ q : Fin 0 → ℂ,
      ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b := by
  refine ⟨{Fin.elim0}, fun q => ⟨Fin.elim0, Finset.mem_singleton_self _, 1, 0, one_ne_zero, ?_⟩⟩
  intro i
  exact Fin.elim0 i

private lemma finite_classes_one :
    ∃ T : Finset (Fin 1 → ℂ), ∀ q : Fin 1 → ℂ,
      ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b := by
  refine ⟨{fun _ => 0}, fun q => ⟨fun _ => 0, Finset.mem_singleton_self _, 1, q 0, one_ne_zero, ?_⟩⟩
  intro i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp

private lemma finite_classes_two :
    ∃ T : Finset (Fin 2 → ℂ), ∀ q : Fin 2 → ℂ, Function.Injective q →
      ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b := by
  let p₀ : Fin 2 → ℂ := fun i => if i = 0 then 0 else 1
  refine ⟨{p₀}, fun q hq => ?_⟩
  have hne : q 1 - q 0 ≠ 0 := by
    intro hsub
    have heq : q 1 = q 0 := sub_eq_zero.mp hsub
    have h10 : (1 : Fin 2) = 0 := hq heq
    exact absurd h10 (by decide)
  refine ⟨p₀, Finset.mem_singleton_self _, q 1 - q 0, q 0, hne, ?_⟩
  intro i
  fin_cases i
  · simp [p₀]
  · simp [p₀]

/-- Collinear central configurations for `n ≥ 3` bodies admit finitely many affine similarity
classes (Euler–Moulton finiteness). -/
def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∃ T : Finset (Fin n → ℂ), ∀ q, IsCentralConfiguration m q →
      (∃ z₀ v : ℂ, v ≠ 0 ∧ ∀ i : Fin n, ∃ t : ℝ, q i = z₀ + (t : ℂ) * v) →
      ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b

/-- Non-collinear central configurations with `n ≥ 3` bodies that do not fall into the two-distance
regime for `n ≥ 4` admit finitely many affine similarity classes. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∃ T : Finset (Fin n → ℂ), ∀ q, IsCentralConfiguration m q →
      ¬ (∃ z₀ v : ℂ, v ≠ 0 ∧ ∀ i : Fin n, ∃ t : ℝ, q i = z₀ + (t : ℂ) * v) →
      (∀ h : 4 ≤ n, ¬ (∃ d : ℝ, ∀ i j, i ≠ j →
        Complex.normSq (q i - q j) = Complex.normSq (q ⟨1, by omega⟩ - q ⟨0, by omega⟩) ∨
        Complex.normSq (q i - q j) = d)) →
      ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b

theorem main : H1 → H2 → OMA.R_wpc_smale_6_central_configurations_R3.H2 := by
  classical
  intro hCol hNonCol n m hm
  match n with
  | 0 =>
    obtain ⟨T, hT⟩ := finite_classes_zero
    exact ⟨T, fun q _ _ => hT q⟩
  | 1 =>
    obtain ⟨T, hT⟩ := finite_classes_one
    exact ⟨T, fun q _ _ => hT q⟩
  | 2 =>
    obtain ⟨T, hT⟩ := finite_classes_two
    exact ⟨T, fun q hq _ => hT q hq.1⟩
  | k + 3 =>
    have hn3 : 3 ≤ k + 3 := by omega
    obtain ⟨T₁, hT₁⟩ := hCol (k + 3) hn3 m hm
    obtain ⟨T₂, hT₂⟩ := hNonCol (k + 3) hn3 m hm
    refine ⟨T₁ ∪ T₂, fun q hq hnon2 => ?_⟩
    by_cases hc : ∃ z₀ v : ℂ, v ≠ 0 ∧ ∀ i : Fin (k + 3), ∃ t : ℝ, q i = z₀ + (t : ℂ) * v
    · obtain ⟨p, hp, hsim⟩ := hT₁ q hq hc
      exact ⟨p, Finset.mem_union_left _ hp, hsim⟩
    · obtain ⟨p, hp, hsim⟩ := hT₂ q hq hc hnon2
      exact ⟨p, Finset.mem_union_right _ hp, hsim⟩

end OMA.R_wpc_smale_6_central_configurations_R3_H2_R1
