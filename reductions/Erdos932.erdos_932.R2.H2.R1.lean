import OMAReductions.R_Erdos932_erdos_932_R2

namespace OMA.R_Erdos932_erdos_932_R2_H2_R1

/-- A first moment bound. In some arbitrarily far out block, take all pairs
of distinct integers whose largest prime factors are at most their separation.
The mean number of primes in their closed intervals is less than one. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ L U : ℕ, B ≤ L ∧
    let I := Finset.Icc L U
    let P := (I ×ˢ I).filter (fun z : ℕ × ℕ =>
      z.1 < z.2 ∧ z.1.maxPrimeFac ≤ z.2 - z.1 ∧ z.2.maxPrimeFac ≤ z.2 - z.1)
    (∑ z ∈ P, (Nat.primeCounting z.2 - Nat.primeCounting' z.1)) < P.card

/-- Inverting the prime counting function on a plateau above the first prime. -/
def H2 : Prop :=
  ∀ a b : ℕ, 2 < a → a ≤ b → Nat.primeCounting b ≤ Nat.primeCounting' a →
    ∃ r : ℕ, Nat.nth Nat.Prime r < a ∧ b < Nat.nth Nat.Prime r.succ

theorem main : H1 → H2 → OMA.R_Erdos932_erdos_932_R2.H2 := by
  intro hmean hplateau
  unfold OMA.R_Erdos932_erdos_932_R2.H2
  intro m
  induction m with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨L, U, hL, hsum⟩ := hmean (Nat.nth Nat.Prime N + 1)
    let I := Finset.Icc L U
    let P := (I ×ˢ I).filter (fun z : ℕ × ℕ =>
      z.1 < z.2 ∧ z.1.maxPrimeFac ≤ z.2 - z.1 ∧ z.2.maxPrimeFac ≤ z.2 - z.1)
    have hex : ∃ z ∈ P, Nat.primeCounting z.2 ≤ Nat.primeCounting' z.1 := by
      by_contra! h
      apply (not_le_of_gt hsum)
      calc
        P.card = ∑ _z ∈ P, (1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun z hz => Nat.sub_pos_of_lt (h z hz)
    obtain ⟨⟨a, b⟩, hz, hc⟩ := hex
    obtain ⟨hp, hab, ha, hb⟩ := Finset.mem_filter.mp hz
    have hLa : L ≤ a := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1
    have hNa : Nat.nth Nat.Prime N < a := lt_of_lt_of_le hL hLa
    obtain ⟨r, hr, hs⟩ := hplateau a b
      (lt_of_le_of_lt (Nat.prime_nth_prime N).two_le hNa) hab.le hc
    change a < b at hab
    change a.maxPrimeFac ≤ b - a at ha
    change b.maxPrimeFac ≤ b - a at hb
    have hNr : N ≤ r := by
      by_contra! h
      have ht := Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.succ_le_of_lt h)
      exact (lt_irrefl _) (hNa.trans (hab.trans (hs.trans_le ht)))
    refine ⟨r + 1, Nat.succ_le_of_lt (lt_of_le_of_lt hN ?_)⟩
    apply Set.ncard_lt_ncard _ (Set.finite_Iio _ |>.subset Set.inter_subset_right)
    constructor
    · exact fun i hi => ⟨hi.1, lt_trans hi.2 (Nat.lt_succ_of_le hNr)⟩
    · intro h
      have hbad : r < N := (h (a := r) ⟨?_, Nat.lt_succ_self r⟩).2
      · exact hNr.not_gt hbad
      · apply Finset.one_lt_card.mpr
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hr, hab.trans hs⟩, by omega⟩,
          b, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hr.trans hab, hs⟩, by omega⟩, hab.ne⟩

end OMA.R_Erdos932_erdos_932_R2_H2_R1
