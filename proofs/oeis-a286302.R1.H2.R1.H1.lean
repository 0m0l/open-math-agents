import OMAReductions.R_oeis_a286302_R1_H2_R1

/-! Two prime complements give two distinct elements of the official counting set.
The Pell recurrence below exhibits unbounded examples with the fixed primes 5 and 13. -/

namespace OMA.A286302SquareWitnesses

open OMA.S_oeis_a286302 OMA.R_oeis_a286302_R1_H2_R1

private theorem powerful_square {x : ℕ} (hx : 0 < x) : IsPowerful (x ^ 2) := by
  refine ⟨pow_pos hx 2, ?_⟩
  intro p hp h
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2

private theorem powerful_eight_mul_square {y : ℕ} (hy : 0 < y) :
    IsPowerful (8 * y ^ 2) := by
  refine ⟨mul_pos (by decide : 0 < (8 : ℕ)) (pow_pos hy 2), ?_⟩
  intro p hp h
  rcases hp.dvd_mul.mp h with h₈ | hy₂
  · have h₂ : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ (2 : ℕ) ^ 3 from h₈)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h₂
    exact ⟨2 * y ^ 2, by ring⟩
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hy₂) 2) 8

theorem count_witnesses : H1 := by
  intro n h
  obtain ⟨x, y, p, q, hx, hy, hp, hq, hpq, hnx, hny⟩ := h
  let A : Set ℕ := {m | m < n ∧ IsPowerful m ∧ (n - m).Prime}
  have hfin : A.Finite := (Set.finite_Iio n).subset (fun _ hm => hm.1)
  have hne : x ^ 2 ≠ 8 * y ^ 2 := by omega
  have hxmem : x ^ 2 ∈ A := by
    have hp0 := hp.pos
    exact ⟨by omega, powerful_square hx, by rwa [show n - x ^ 2 = p by omega]⟩
  have hymem : 8 * y ^ 2 ∈ A := by
    have hq0 := hq.pos
    exact ⟨by omega, powerful_eight_mul_square hy,
      by rwa [show n - 8 * y ^ 2 = q by omega]⟩
  have hsub : ({x ^ 2, 8 * y ^ 2} : Set ℕ) ⊆ A := by
    intro m hm
    rcases Set.mem_insert_iff.mp hm with hm | hm
    · exact hm ▸ hxmem
    · exact (Set.mem_singleton_iff.mp hm) ▸ hymem
  change 2 ≤ A.ncard
  simpa only [Set.ncard_pair hne] using Set.ncard_le_ncard hsub hfin

private theorem pell_pairs (k : ℕ) :
    ∃ x y : ℕ, k < x ∧ 0 < y ∧ x ^ 2 = 8 * y ^ 2 + 8 := by
  induction k with
  | zero => exact ⟨4, 1, by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨x, y, hx, hy, h⟩ := ih
    exact ⟨3 * x + 8 * y, x + 3 * y, by omega, by omega, by nlinarith [h]⟩

/-- With the fixed complements 5 and 13, the covered numbers are unbounded. -/
theorem unbounded_examples (B : ℕ) :
    ∃ n > B, (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + 5 = n ∧ 8 * y ^ 2 + 13 = n) ∧
      2 ≤ a133364 n := by
  obtain ⟨x, y, hx, hy, h⟩ := pell_pairs B
  have hxpos : 0 < x := by omega
  have hxx : x ≤ x ^ 2 := by simpa [pow_two] using Nat.le_mul_of_pos_right x hxpos
  have heq : 8 * y ^ 2 + 13 = x ^ 2 + 5 := by omega
  exact ⟨x ^ 2 + 5, by omega, ⟨x, y, hxpos, hy, rfl, heq⟩,
    count_witnesses _ ⟨x, y, 5, 13, hxpos, hy, by decide, by decide, by decide, rfl, heq⟩⟩

end OMA.A286302SquareWitnesses

theorem OMA.solution : OMA.R_oeis_a286302_R1_H2_R1.H1 :=
  OMA.A286302SquareWitnesses.count_witnesses
