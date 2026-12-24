import OMAReductions.R_Erdos288_erdos_288_R2

-- Reduction Erdos288.erdos_288.R2.H1.R1 of step Erdos288.erdos_288.R2.H1
-- Credit: @Genovia35

/- Separated blocks `[a,b] < [c,d]` with `d - c ≥ b - a` and an integer reciprocal sum.
* If `c ≤ d/2 + 1`, a Bertrand prime `q ∈ (d/2, d]` lies in `[c,d]` and is the only multiple
  of `q` in `[a,d]`, so `v_q(sum) = -1`: impossible (proved here).
* Otherwise `2k ≤ d` with `k = d - c + 1`.  When `d < 3k`, Sylvester–Schur (`syl_light` from
  the parent R2) gives a prime `p > k` dividing some `x ∈ [c,d]`; if no element of `[a,b]` is
  divisible by `p`, `v_p(sum) < 0` (proved here).  The remaining cancellation case is `H1`.
* The case `3k ≤ d` is `H2`.
The ultrametric engine and `syl_light` are reused from the parent reduction R2. -/

namespace OMA.R_Erdos288_erdos_288_R2_H1_R1

open OMA.R_Erdos288_erdos_288_R2.Bridge.Erdos288NL2

/-- Cancellation case: a prime `p > d-c+1` divides an element of each block. -/
def H1 : Prop :=
  ∀ a b c d n p : ℕ, 1 ≤ a → a ≤ b → b < c → c ≤ d → b - a ≤ d - c →
    d / 2 + 1 < c → d < 3 * (d - c + 1) → p.Prime → d - c + 1 < p →
    (∃ x ∈ Finset.Icc c d, p ∣ x) → (∃ y ∈ Finset.Icc a b, p ∣ y) →
    (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹) +
      (∑ x ∈ Finset.Icc c d, (x : ℚ)⁻¹) = (n : ℚ) → False

/-- Far case: the later block is at most a third of its right endpoint. -/
def H2 : Prop :=
  ∀ a b c d n : ℕ, 1 ≤ a → a ≤ b → b < c → c ≤ d → b - a ≤ d - c →
    3 * (d - c + 1) ≤ d →
    (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹) +
      (∑ x ∈ Finset.Icc c d, (x : ℚ)⁻¹) = (n : ℚ) → False

/-- If a prime divides exactly one element of the union of two separated blocks,
their reciprocal sums cannot add up to a natural number. -/
theorem sep_contra (a b c d n p x : ℕ) [hp : Fact p.Prime]
    (ha : 1 ≤ a) (hbc : b < c)
    (hsum : (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, (x : ℚ)⁻¹) = (n : ℚ))
    (hx : x ∈ Finset.Icc a b ∪ Finset.Icc c d) (hpx : p ∣ x)
    (huniq : ∀ y ∈ Finset.Icc a b ∪ Finset.Icc c d, y ≠ x → ¬ p ∣ y) : False := by
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc c d) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    rw [Finset.mem_Icc] at h1 h2
    omega
  rw [← Finset.sum_union hdisj] at hsum
  have hpos : ∀ y ∈ Finset.Icc a b ∪ Finset.Icc c d, 0 < ((y : ℚ))⁻¹ := by
    intro y hy
    have : 0 < y := by
      rcases Finset.mem_union.mp hy with h | h <;> rw [Finset.mem_Icc] at h <;> omega
    positivity
  have hv : ∀ y : ℕ, padicValRat p (((y : ℚ))⁻¹) = -(padicValNat p y : ℤ) := by
    intro y
    rw [padicValRat.inv, padicValRat.of_nat]
  have hx0 : x ≠ 0 := by
    rcases Finset.mem_union.mp hx with h | h <;> rw [Finset.mem_Icc] at h <;> omega
  have hvx : 1 ≤ padicValNat p x := one_le_padicValNat_of_dvd hx0 hpx
  have hval : padicValRat p (∑ y ∈ Finset.Icc a b ∪ Finset.Icc c d, ((y : ℚ))⁻¹)
      = padicValRat p (((x : ℚ))⁻¹) := padicValRat_sum_of_unique_min (p := p) (F := fun y : ℕ => ((y : ℚ))⁻¹) hx hpos
    (by
      intro y hy hyx
      simp only [hv, padicValNat.eq_zero_of_not_dvd (huniq y hy hyx), Nat.cast_zero, neg_zero]
      omega)
  rw [hsum, hv, padicValRat.of_nat] at hval
  omega

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R2.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos288_erdos_288_R2.H1
  intro a b c d n ha hab hbc hcd hsum
  by_contra hlen
  have hlen' : b - a ≤ d - c := by omega
  rcases le_or_gt c (d / 2 + 1) with hA | hB
  · -- Bertrand case
    obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (d / 2) (by omega)
    haveI := Fact.mk hq
    refine sep_contra a b c d n q q ha hbc hsum
      (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) (dvd_refl q) ?_
    intro y hy hyq hqy
    have hyd : 1 ≤ y ∧ y ≤ d := by
      rcases Finset.mem_union.mp hy with h | h <;> rw [Finset.mem_Icc] at h <;> omega
    obtain ⟨j, rfl⟩ := hqy
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j
      · simp at hyd
      · exact hyq (by ring)
    · have : q * 2 ≤ q * j := Nat.mul_le_mul_left _ hj
      omega
  · rcases lt_or_ge d (3 * (d - c + 1)) with h3 | h3
    · -- Sylvester–Schur range `2k ≤ d < 3k`
      obtain ⟨p, hp, hkp, x, hx, hpx⟩ := syl_light (d - c + 1) d (by omega) (by omega) h3
      have hx' : x ∈ Finset.Icc c d := by
        rw [Finset.mem_Icc] at hx ⊢; omega
      by_cases hy : ∃ y ∈ Finset.Icc a b, p ∣ y
      · exact h1 a b c d n p ha hab hbc hcd hlen' hB h3 hp hkp ⟨x, hx', hpx⟩ hy hsum
      · haveI := Fact.mk hp
        refine sep_contra a b c d n p x ha hbc hsum (Finset.mem_union_right _ hx') hpx ?_
        intro y hy' hyx hpy
        rcases Finset.mem_union.mp hy' with h | h
        · exact hy ⟨y, h, hpy⟩
        · exact hyx (eq_of_dvd_of_mem_Icc h hx' hp.pos (by omega) hpy hpx)
    · exact h2 a b c d n ha hab hbc hcd hlen' h3 hsum

end OMA.R_Erdos288_erdos_288_R2_H1_R1
