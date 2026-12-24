import OMAStatements.S_oeis_a227282
import Mathlib

-- Reduction oeis-a227282.R1 of OEIS A227282 (smallest difference of k primes in arithmetic progression)
-- Credit: @vmancier
namespace OMA.R_oeis_a227282_R1

def H1 : Prop :=
  ∀ k : ℕ, 7 < k → ∃ a : ℕ, ∀ i : ℕ, i < k → (a + i * primorial k).Prime

def H2 : Prop :=
  ∀ k : ℕ, 7 < k → k.Prime → ∀ d : ℕ, 0 < d → (∀ i : ℕ, i < k → (k + i * d).Prime) →
    primorial k ≤ d

section Helpers

private theorem exists_idx (q a d : ℕ) (hq : q.Prime) (hqd : ¬ q ∣ d) :
    ∃ i : ℕ, i < q ∧ q ∣ a + i * d := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hd : (d : ZMod q) ≠ 0 := fun h => hqd ((ZMod.natCast_eq_zero_iff d q).mp h)
  refine ⟨(-(a : ZMod q) * (d : ZMod q)⁻¹).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  field_simp
  ring

private theorem start_ge {k a d : ℕ} (hd : 0 < d) (ha : ∀ i : ℕ, i < k → (a + i * d).Prime) :
    k ≤ a ∨ k = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h0 := ha 0 (by omega)
  simp only [zero_mul, add_zero] at h0
  have h3 := ha a h1
  have : a + a * d = a * (1 + d) := by ring
  rw [this] at h3
  exact Nat.not_prime_mul (by have := h0.two_le; omega) (by omega) h3

private theorem small_dvd {k a d : ℕ} (hd : 0 < d) (ha : ∀ i : ℕ, i < k → (a + i * d).Prime)
    (hak : k ≤ a) {q : ℕ} (hq : q.Prime) (hqk : q < k) : q ∣ d := by
  by_contra hqd
  obtain ⟨i, hi, hdv⟩ := exists_idx q a d hq hqd
  have hp := ha i (by omega)
  rcases (Nat.Prime.eq_one_or_self_of_dvd hp q hdv) with h | h
  · exact hq.one_lt.ne' h
  · have : a ≤ a + i * d := Nat.le_add_right _ _
    omega

private theorem primorial_dvd {k d : ℕ} (hall : ∀ q : ℕ, q.Prime → q ≤ k → q ∣ d) :
    primorial k ∣ d := by
  unfold primorial
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.prime
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact hall p hp'.2 (by have := Finset.mem_range.mp hp'.1; omega)

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227282.main := by
  intro h1 h2 k hk
  refine ⟨⟨Nat.pos_of_ne_zero (by have := primorial_pos k; omega), h1 k hk⟩, ?_⟩
  rintro d ⟨hd, a, ha⟩
  have hak : k ≤ a := by
    rcases start_ge hd ha with h | h
    · exact h
    · omega
  by_cases hkp : k.Prime
  · by_cases hkd : k ∣ d
    · exact Nat.le_of_dvd hd (primorial_dvd fun q hq hqk => by
        rcases Nat.lt_or_ge q k with h | h
        · exact small_dvd hd ha hak hq h
        · have : q = k := by omega
          rw [this]; exact hkd)
    · obtain ⟨i, hi, hdv⟩ := exists_idx k a d hkp hkd
      have hp := ha i hi
      rcases (Nat.Prime.eq_one_or_self_of_dvd hp k hdv) with h | h
      · exact absurd h hkp.one_lt.ne'
      · have hi0 : i = 0 := by
          by_contra hne
          have : 0 < i * d := Nat.mul_pos (by omega) hd
          omega
        subst hi0
        have hak' : a = k := by omega
        subst hak'
        exact h2 a hk hkp d hd ha
  · exact Nat.le_of_dvd hd (primorial_dvd fun q hq hqk => by
      apply small_dvd hd ha hak hq
      rcases Nat.lt_or_ge q k with h | h
      · exact h
      · have : q = k := by omega
        rw [this] at hq; exact absurd hq hkp)

end OMA.R_oeis_a227282_R1
