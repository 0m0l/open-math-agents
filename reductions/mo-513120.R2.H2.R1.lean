import OMAReductions.R_mo_513120_R2

-- Reduction mo-513120.R2.H2.R1 of step mo-513120.R2.H2
-- Credit: @EN1AK

namespace OMA.R_mo_513120_R2_H2_R1

open OMA.S_mo_513120

/-- Every nontrivial even losing position with at most two odd prime factors
has a uniform bound. -/
def H1 : Prop := ∃ B : ℕ, ∀ w : ℕ, losing w = true →
  (w.primeFactors.erase 2).card ≤ 2 → Even w → (∀ a : ℕ, w ≠ 2 ^ a) →
  (∀ q : ℕ, q.Prime → w ≠ 2 * q ∧ w ≠ 4 * q) → w ≤ B

/-- The large-prime avoidance property holds below any prescribed finite bound. -/
def H2 : Prop := ∀ N n : ℕ, n ≤ N → Even n → 3 ≤ (n.primeFactors.erase 2).card →
  ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 7 ≤ p ∧
    ∀ s w : ℕ, s.Prime → s ∣ n - p → w + s + p = n → 29 * n ≤ 35 * w →
      (w = (p - 1) * s ∨ 58 * n ≤ 63 * w) → (w.primeFactors.erase 2).card ≤ 2 →
      Even w → (∀ a : ℕ, w ≠ 2 ^ a) → (∀ q : ℕ, q.Prime → w ≠ 2 * q ∧ w ≠ 4 * q) →
      losing w = false

theorem main : H1 → H2 → OMA.R_mo_513120_R2.H2 := by
  rintro ⟨B, hB⟩ bounded n heven hcard
  have hn : 0 < n := by
    by_contra! hn
    have : n = 0 := by omega
    subst n
    simp at hcard
  have large : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 7 ≤ p := by
    by_contra! h
    have sub : n.primeFactors.erase 2 ⊆ {3, 5} := by
      intro p hp
      have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
      have hlt : p < 7 := h p hpp hpd
      (interval_cases p <;> norm_num at hpp) <;> simp_all
    have hc := Finset.card_le_card sub
    norm_num at hc
    omega
  by_cases good : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 7 ≤ p ∧
      ∀ s w : ℕ, s.Prime → s ∣ n - p → w + s + p = n → 29 * n ≤ 35 * w →
        (w = (p - 1) * s ∨ 58 * n ≤ 63 * w) → (w.primeFactors.erase 2).card ≤ 2 →
        Even w → (∀ a : ℕ, w ≠ 2 ^ a) →
        (∀ q : ℕ, q.Prime → w ≠ 2 * q ∧ w ≠ 4 * q) → losing w = false
  · exact good
  push Not at good
  obtain ⟨p, hp, hpn, hp7⟩ := large
  obtain ⟨s, w, hs, hsn, hsum, hclose, hnarrow, hsmall, hwe, hwp, hwq, hl⟩ :=
    good p hp hpn hp7
  have hl' : losing w = true := by simpa using hl
  have hwB : w ≤ B := hB w hl' hsmall hwe hwp hwq
  have hw : 0 < w := by omega
  have pchild : p ∣ n - p := Nat.dvd_sub hpn (dvd_refl _)
  have cs : n - p = w + s := by omega
  have sdivw : s ∣ w := by simpa [cs] using hsn
  have hsw : s ≤ w := Nat.le_of_dvd hw sdivw
  have psw : p ∣ s + w := by
    rw [Nat.add_comm]
    simpa [cs] using pchild
  have hp_le : p ≤ s + w := Nat.le_of_dvd (by omega) psw
  exact bounded (4 * B) n (by omega) heven hcard

end OMA.R_mo_513120_R2_H2_R1
