import OMAReductions.R_Erdos396_erdos_396_R13_H2_R2

/-!
# Density of numbers omitting the digit `p - 1`

Below `p ^ d` there are at most `(p - 1) ^ d` such numbers. Taking
`d = Nat.log p N + 1` and using `d * (p - 1) ^ d ≤ p ^ (d + 1)` gives the
desired estimate for every `N ≥ p ^ (p ^ 2 * D)`.
-/

open Finset Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R13_H2_R2.H1 := by
  intro p hp D
  let S := fun N : ℕ => (range N).filter fun q => ∀ r : ℕ, q / p ^ r % p ≠ p - 1
  -- Removing the units digit leaves another admissible number.
  have count : ∀ d : ℕ, (S (p ^ d)).card ≤ (p - 1) ^ d := by
    intro d
    induction d with
    | zero =>
      simpa only [card_range, pow_zero] using
        (card_le_card (show S (p ^ 0) ⊆ range (p ^ 0) from filter_subset _ _))
    | succ d ih =>
      calc
        (S (p ^ (d + 1))).card ≤ (S (p ^ d) ×ˢ range (p - 1)).card := by
          apply card_le_card_of_injOn (fun q => (q / p, q % p))
          · intro q hq
            obtain ⟨hq', hd⟩ := mem_filter.mp hq
            refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, mem_range.mpr ?_⟩
            · apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
              simpa only [pow_succ] using mem_range.mp hq'
            · intro r
              rw [Nat.div_div_eq_div_mul, ← pow_succ']
              exact hd (r + 1)
            · change q % p < p - 1
              have hne : q % p ≠ p - 1 := by simpa using hd 0
              have hlt := Nat.mod_lt q hp.pos
              omega
          · intro q _ u _ he
            have h := congrArg (fun z : ℕ × ℕ => z.2 + p * z.1) he
            simpa only [Nat.mod_add_div] using h
        _ ≤ (p - 1) ^ (d + 1) := by
          rw [card_product, card_range, pow_succ]
          exact Nat.mul_le_mul_right _ ih
  -- An integer bound on the decay of the proportion of admissible numbers.
  have growth : ∀ d : ℕ, d * (p - 1) ^ d ≤ p ^ (d + 1) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      calc
        (d + 1) * (p - 1) ^ (d + 1) =
            d * (p - 1) ^ d * (p - 1) + (p - 1) ^ (d + 1) := by
          rw [add_mul, one_mul, mul_assoc, ← pow_succ]
        _ ≤ p ^ (d + 1) * (p - 1) + p ^ (d + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ ih)
            (Nat.pow_le_pow_left (Nat.sub_le p 1) _)
        _ = p ^ (d + 1 + 1) := by
          rw [← Nat.mul_succ, show (p - 1).succ = p from Nat.sub_add_cancel hp.pos,
            pow_succ p (d + 1)]
  filter_upwards [eventually_ge_atTop (p ^ (p ^ 2 * D))] with N hN
  let n := Nat.log p N
  have hn : p ^ 2 * D ≤ n := Nat.le_log_of_pow_le hp.one_lt hN
  have hlo : p ^ n ≤ N := Nat.pow_log_le_self p (ne_of_gt ((pow_pos hp.pos _).trans_le hN))
  have hsub : S N ⊆ S (p ^ (n + 1)) :=
    filter_subset_filter _ (range_mono (Nat.lt_pow_succ_log_self hp.one_lt N).le)
  change D * (S N).card ≤ N
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hp.pos 2)
  calc
    p ^ 2 * (D * (S N).card) = p ^ 2 * D * (S N).card := (mul_assoc _ _ _).symm
    _ ≤ (n + 1) * (p - 1) ^ (n + 1) :=
      Nat.mul_le_mul (Nat.le_succ_of_le hn) ((card_le_card hsub).trans (count (n + 1)))
    _ ≤ p ^ (n + 1 + 1) := growth (n + 1)
    _ = p ^ 2 * p ^ n := by rw [← pow_add, show n + 1 + 1 = 2 + n by omega]
    _ ≤ p ^ 2 * N := Nat.mul_le_mul_left _ hlo
