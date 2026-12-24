import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the position p of the INNERMOST unequal reflection pair (p, 237 - p) into 4 ranges, for boards
with cells 110 and 127 blue. The pairs between p and the centre are equal. A reflection makes p red. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1

private theorem rev_avoids {c : ℕ → Bool} {b : Bool} {k : ℕ}
    (h : ∀ a d : ℕ, 0 < d → a+(k-1)*d < 238 → ¬ ∀ t : Fin k, c (a+t.val*d) = b) :
    ∀ a d : ℕ, 0 < d → a+(k-1)*d < 238 → ¬ ∀ t : Fin k, c (237-(a+t.val*d)) = b := by
  intro a d hd ha mono
  apply h (237-(a+(k-1)*d)) d hd (by omega)
  intro t
  have ht : t.rev.val+t.val = k-1 := by
    have := t.isLt
    rw [Fin.val_rev]
    omega
  have hsum : a+t.rev.val*d+t.val*d = a+(k-1)*d := by
    rw [Nat.add_assoc, ← Nat.add_mul, ht]
  have eq : 237-(a+t.rev.val*d) = 237-(a+(k-1)*d)+t.val*d := by omega
  simpa only [eq] using mono t.rev

/-- No avoiding board is equal to its mirror image outside the end pair, or has its innermost
unequal reflection pair at p in [1, 98]. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, ∀ p : ℕ, 0 ≤ p → p ≤ 98 →
    (0 < p → c p = true ∧ c (237 - p) = false) →
    (∀ z : ℕ, p < z → z ≤ 118 → c (237 - z) = c z) →
    c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) → False

/-- No avoiding board has its innermost unequal reflection pair at p in [99, 101]. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, ∀ p : ℕ, 99 ≤ p → p ≤ 101 →
    c p = true → c (237 - p) = false →
    (∀ z : ℕ, p < z → z ≤ 118 → c (237 - z) = c z) →
    c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) → False

/-- No avoiding board has its innermost unequal reflection pair at p in [102, 109]. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, ∀ p : ℕ, 102 ≤ p → p ≤ 109 →
    c p = true → c (237 - p) = false →
    (∀ z : ℕ, p < z → z ≤ 118 → c (237 - z) = c z) →
    c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) → False

/-- No avoiding board has its innermost unequal reflection pair at p in [110, 118]. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, ∀ p : ℕ, 110 ≤ p → p ≤ 118 →
    c p = true → c (237 - p) = false →
    (∀ z : ℕ, p < z → z ≤ 118 → c (237 - z) = c z) →
    c 110 = false → c 127 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1.H4 := by
  intro k1 k2 k3 k4
  have key : ∀ c : ℕ → Bool, ∀ p : ℕ, p ≤ 118 →
      (0 < p → c p = true ∧ c (237 - p) = false) →
      (∀ z : ℕ, p < z → z ≤ 118 → c (237 - z) = c z) →
      c 110 = false → c 127 = false →
      (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
      (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) → False := by
    intro c p hp q1 q3 e1 e2 hr hb'
    have hs : (0 ≤ p ∧ p ≤ 98) ∨ (99 ≤ p ∧ p ≤ 101) ∨ (102 ≤ p ∧ p ≤ 109) ∨ (110 ≤ p ∧ p ≤ 118) := by omega
    rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact k1 c p ha hb q1 q3 e1 e2 hr hb'
    · exact k2 c p ha hb (q1 (by omega)).1 (q1 (by omega)).2 q3 e1 e2 hr hb'
    · exact k3 c p ha hb (q1 (by omega)).1 (q1 (by omega)).2 q3 e1 e2 hr hb'
    · exact k4 c p ha hb (q1 (by omega)).1 (q1 (by omega)).2 q3 e1 e2 hr hb'
  intro c hr hb p hm hl hrt _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have e1 : c 110 = false := hl
  have e2 : c 127 = false := hrt
  by_cases hex : ∃ m : ℕ, m < 118 ∧ c (237 - (118 - m)) ≠ c (118 - m)
  · classical
    obtain ⟨hm1, hm2⟩ := Nat.find_spec hex
    have hmin := fun m (h : m < Nat.find hex) => Nat.find_min hex h
    generalize Nat.find hex = m at hm1 hm2 hmin
    have hin (z : ℕ) (hz1 : 118 - m < z) (hz2 : z ≤ 118) : c (237 - z) = c z := by
      by_contra hz
      exact hmin (118 - z) (by omega) ⟨by omega, by rwa [show 118 - (118 - z) = z by omega]⟩
    cases hq : c (118 - m) with
    | true =>
      rw [hq] at hm2
      exact key c (118 - m) (by omega) (fun _ => ⟨hq, Bool.eq_false_iff.mpr hm2⟩) hin e1 e2 hr hb
    | false =>
      rw [hq] at hm2
      have hq' : c (237 - (118 - m)) = true := Bool.ne_false_iff.mp hm2
      have hmir (n : ℕ) (hn : n ≤ 237) : 237 - (237 - n) = n := by omega
      refine key (fun n => c (237 - n)) (118 - m) (by omega) (fun _ => ⟨hq', ?_⟩) ?_ e2 e1
        (rev_avoids (k := 3) hr) (rev_avoids (k := 16) hb)
      · change c (237 - (237 - (118 - m))) = false
        rw [hmir _ (by omega)]
        exact hq
      · intro z hz1 hz2
        change c (237 - (237 - z)) = c (237 - z)
        rw [hmir _ (by omega)]
        exact (hin z hz1 hz2).symm
  · refine key c 0 (by omega) (fun h => absurd h (Nat.lt_irrefl 0)) ?_ e1 e2 hr hb
    intro z hz1 hz2
    by_contra hz
    exact hex ⟨118 - z, by omega, by rwa [show 118 - (118 - z) = z by omega]⟩

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1
