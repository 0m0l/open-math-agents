import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R4
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R41.H3.R4.H2`

For every `p ∈ (Ioc B Y).filter Nat.Prime`, we have `(p + 1) / 2 ≤ (Y + 1) / 2`, so pulling out
the uniform factor `(Y + 1) / 2` and summing over all integers `p ∈ Ioc B Y` via the integer
telescoping inequality `(∑ j ∈ range L, (T / (B + j + 1)^2 + 1)) + T / (B + L) ≤ T / B + L`
yields `∑_{p ∈ (B, Y]} (T / p ^ 2 + 1) * ((p + 1) / 2) ≤ ((Y + 1) / 2) * (T / B + (Y - B))`.
-/

open Finset

private lemma telescoping_sq_sum (T B L : ℕ) (hB : 0 < B) :
    (∑ j ∈ range L, (T / (B + j + 1) ^ 2 + 1)) + T / (B + L) ≤ T / B + L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    let d := B + L + 1
    have hd : 0 < d := by dsimp [d]; omega
    have hc : T / d ^ 2 * d ≤ T / d := (Nat.le_div_iff_mul_le hd).2 (by
      rw [Nat.mul_assoc, ← sq]; exact Nat.div_mul_le_self _ _)
    have hp : 0 < B + L := by omega
    have ht : T / d ^ 2 + T / d ≤ T / (B + L) := (Nat.le_div_iff_mul_le hp).2 (by
      have hdiv := Nat.div_mul_le_self T d
      change T / d * d ≤ T at hdiv
      calc
        _ = T / d ^ 2 * (B + L) + T / d * (B + L) := Nat.add_mul _ _ _
        _ ≤ T / d ^ 2 * d + T / d * (B + L) := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by dsimp [d]; omega)) _
        _ ≤ T / d + T / d * (B + L) := Nat.add_le_add_right hc _
        _ = T / d * d := by dsimp [d]; ring
        _ ≤ T := hdiv)
    change (∑ j ∈ range L, (T / (B + j + 1) ^ 2 + 1)) + (T / d ^ 2 + 1) + T / d ≤
      T / B + (L + 1)
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R4.H2 := by
  intro B Y T hB
  calc ∑ p ∈ (Ioc B Y).filter Nat.Prime, (T / p ^ 2 + 1) * ((p + 1) / 2)
      ≤ ∑ p ∈ (Ioc B Y).filter Nat.Prime, (T / p ^ 2 + 1) * ((Y + 1) / 2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpY : p ≤ Y := (mem_Ioc.mp (mem_filter.mp hp).1).2
        exact Nat.mul_le_mul_left _ (Nat.div_le_div_right (by omega))
    _ = ((Y + 1) / 2) * ∑ p ∈ (Ioc B Y).filter Nat.Prime, (T / p ^ 2 + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => mul_comm _ _
    _ ≤ ((Y + 1) / 2) * ∑ p ∈ Ioc B Y, (T / p ^ 2 + 1) := by
        apply Nat.mul_le_mul_left
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ ((Y + 1) / 2) * (T / B + (Y - B)) := by
        apply Nat.mul_le_mul_left
        by_cases hBY : Y ≤ B
        · have hemp : Ioc B Y = ∅ := by
            ext x; simp only [mem_Ioc, Finset.notMem_empty, iff_false]; omega
          rw [hemp]; simp
        · let L := Y - B
          have hbij : ∑ p ∈ Ioc B Y, (T / p ^ 2 + 1) =
              ∑ j ∈ range L, (T / (B + j + 1) ^ 2 + 1) := by
            refine Finset.sum_bij (fun p _ => p - (B + 1)) ?_ ?_ ?_ ?_
            · intro p hp
              have := mem_Ioc.mp hp
              exact mem_range.mpr (by dsimp [L]; omega)
            · intro a ha b hb hab
              have ha' := mem_Ioc.mp ha
              have hb' := mem_Ioc.mp hb
              omega
            · intro j hj
              have hj' := mem_range.mp hj
              exact ⟨B + 1 + j, mem_Ioc.mpr ⟨by omega, by dsimp [L] at hj'; omega⟩, by omega⟩
            · intro p hp
              have hp' := mem_Ioc.mp hp
              have hpeq : B + (p - (B + 1)) + 1 = p := (by omega); rw [hpeq]
          rw [hbij]
          have htel := telescoping_sq_sum T B L (by omega)
          have hLY : L ≤ Y := by dsimp [L]; omega
          have hsum_le : ∑ j ∈ range L, (T / (B + j + 1) ^ 2 + 1) ≤ T / B + L :=
            (Nat.le_add_right _ _).trans htel
          exact hsum_le.trans (by omega)

