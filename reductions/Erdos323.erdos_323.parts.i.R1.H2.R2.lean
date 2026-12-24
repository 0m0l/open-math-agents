import OMAReductions.R_Erdos323_erdos_323_parts_i_R1

/-!
Reduce K* to a restricted first moment estimate. On the level set r ≥ t,
the incidence estimate bounds t² times the size of the set. The elementary
weak-to-strong estimate H1 costs only a subpower for polynomially bounded data.
-/

open Filter Asymptotics

namespace OMA.R_Erdos323_erdos_323_parts_i_R1_H2_R2

/-- Finite layer cake. Group positive values into [2^j, 2^(j+1)).
Each group contributes at most 4B and there are O_d(log N) groups. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ → ℕ, ∀ B : ℝ, 0 ≤ B →
      (∀ l ∈ Finset.Icc 1 N, r l ≤ N ^ d) →
      (∀ t : ℕ, 0 < t →
        ((t ^ 2 * ((Finset.Icc 1 N).filter fun l => t ≤ r l).card : ℕ) : ℝ) ≤ B) →
      ((∑ l ∈ Finset.Icc 1 N, r l ^ 2 : ℕ) : ℝ) ≤ C * (N : ℝ) ^ δ * B

/-- Restricted incidence bound for the power sum map, uniform in the
chosen set S. Only tuples with sum in S are counted, with no pair constraint. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 ≤ A ∧
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      ((((Fintype.piFinset fun _ : Fin k => Finset.Icc 1 N).filter
        (fun v => ∑ i, v i ^ k ∈ S)).card ^ 2 : ℕ) : ℝ) ≤
        A * (N : ℝ) ^ (1 + δ) * S.card

theorem main : H1 → H2 → OMA.R_Erdos323_erdos_323_parts_i_R1.H2 := by
  intro h1 h2 k hk ε he
  obtain ⟨C, hC, hc⟩ := h1 k (ε / 2) (by positivity)
  obtain ⟨A, hA, ha⟩ := h2 k hk (ε / 2) (by positivity)
  refine IsBigO.of_bound (C * A) ?_
  filter_upwards [hc, ha, eventually_ge_atTop 1] with N hcN haN hN
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)]
  let T := Fintype.piFinset fun _ : Fin k => Finset.Icc 1 N
  let g := fun v : Fin k → ℕ => ∑ i, v i ^ k
  let r := fun l : ℕ => {v : Fin k → ℕ | (∀ i, 0 < v i) ∧ ∑ i, v i ^ k = l}.ncard
  have hf (l : ℕ) (hl : l ≤ N) : r l = (T.filter fun v => g v = l).card := by
    unfold r
    rw [← OMA.R_Erdos323_erdos_323_parts_i_R1.fibre_card_eq k N l (by omega) hl]
    unfold T g
    rw [Finset.filter_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter]
    grind
  let B := A * (N : ℝ) ^ (1 + ε / 2)
  have hb : 0 ≤ B := by unfold B; positivity
  have eq : C * (N : ℝ) ^ (ε / 2) * B = C * A * (N : ℝ) ^ (1 + ε) := by
    unfold B
    rw [show 1 + ε = ε / 2 + (1 + ε / 2) by ring, Real.rpow_add hn (ε / 2) (1 + ε / 2)]
    ring
  rw [← eq]
  apply hcN r B hb
  · intro l hl
    rw [hf l (Finset.mem_Icc.mp hl).2]
    exact (Finset.card_filter_le _ _).trans (by simp [T, Fintype.card_piFinset])
  intro t _
  let S := (Finset.Icc 1 N).filter fun l => t ≤ r l
  have hs : S ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hi : t * S.card ≤ (T.filter fun v => g v ∈ S).card := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter (s := T) (t := S) (g := g)]
    have heq : t * S.card = ∑ _l ∈ S, t := by simp [mul_comm]
    rw [heq]
    apply Finset.sum_le_sum
    intro l hl
    rw [← hf l (Finset.mem_Icc.mp (hs hl)).2]
    exact (Finset.mem_filter.mp hl).2
  change ((t ^ 2 * S.card : ℕ) : ℝ) ≤ B
  by_cases hz : S.card = 0
  · simpa [hz] using hb
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < S.card by positivity)
  refine le_trans ?_ (haN S hs)
  rw [← Nat.cast_mul, mul_assoc, ← sq, ← mul_pow]
  exact Nat.cast_le.mpr (Nat.pow_le_pow_left hi 2)

end OMA.R_Erdos323_erdos_323_parts_i_R1_H2_R2
