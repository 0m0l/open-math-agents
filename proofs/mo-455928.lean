import OMAStatements.S_mo_455928
import Mathlib

open OMA.S_mo_455928 in
theorem OMA.S_mo_455928.sum_deg {m k : ℕ} (s : Edges m k) :
    ∑ i, leftDeg s i = ∑ j, rightDeg s j := by
  classical
  simp only [leftDeg, rightDeg, Finset.card_filter]
  rw [Finset.sum_comm]

open OMA.S_mo_455928 in
theorem OMA.S_mo_455928.sum_eq {ι : Type} [Fintype ι] (f : ι → ℕ) (r : ℕ)
    (h : ∀ i, f i = 0 ∨ f i = r) :
    ∑ i, f i = r * (Finset.univ.filter (fun i => 0 < f i)).card := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < f i)]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => 0 < f i), f i =
      ∑ i ∈ Finset.univ.filter (fun i => 0 < f i), r := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_filter] at hi
    rcases h i with h' | h'
    · omega
    · exact h'
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 < f i), f i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter] at hi
    omega
  rw [h1, h2, Finset.sum_const, smul_eq_mul, mul_comm]
  simp

open OMA.S_mo_455928 in
theorem OMA.solution : type_of% @OMA.S_mo_455928.main := by
  intro m k r hr
  constructor
  · simp [Finset.card_univ, Fintype.card_prod]
    ring
  · intro s hl hrt
    have e := OMA.S_mo_455928.sum_deg s
    rw [OMA.S_mo_455928.sum_eq _ r hl, OMA.S_mo_455928.sum_eq _ r hrt] at e
    have e' := Nat.eq_of_mul_eq_mul_left hr e
    have hle : (Finset.univ.filter (fun i => 0 < leftDeg s i)).card ≤ m := by
      calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
        _ = m := by simp
    omega
