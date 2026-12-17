import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1_H2_R1_H1_R1
import Mathlib

/-!
# Step H1 of reduction Erdos101.erdos_101.R1.H2.R3.H2.R3.H4.R1.H2.R1.H1.R1

For a triple `(a, b, c)` the constraint reads `c ^ 2 + s c + K = 0` with `s = a + b` and
`K = a ^ 2 + a b + b ^ 2 - 1`, and `c < -(a + b + c)` selects the smaller root, so `c` is
determined by `(a, b)`. Grouping the triples by `c` and applying Cauchy–Schwarz gives
`T ^ 2 ≤ |X| · #{(z, z') : z.c = z'.c}`. The diagonal pairs number `T ≤ |X| ^ 2`. Off the
diagonal, two triples with the same `c` have different sums `s₁ ≠ s₂` (equal sums would force
equal pairs), and eliminating `c = k / s` from the two quadratics gives exactly the incidence
equation `k ^ 2 + s₁ s k + K₁ s ^ 2 = 0`; the map to the pair of pairs is injective.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1_H2_R1_H1_R1.H1 := by
  classical
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R1_H2_R1_H1_R1.H1
  intro pairSum constantTerm incidences triples X
  obtain ⟨T, hT⟩ : ∃ T, T = triples X := ⟨_, rfl⟩
  rw [← hT]
  have memT : ∀ z ∈ T, z.1.1 ∈ X ∧ z.1.2 ∈ X ∧ z.2 ∈ X ∧ z.1.1 < z.1.2 ∧ z.1.2 < z.2 ∧
      2 * z.2 + z.1.1 + z.1.2 < 0 ∧
      z.1.1 ^ 2 + z.1.2 ^ 2 + z.2 ^ 2 + (z.1.1 + z.1.2 + z.2) ^ 2 = 2 := by
    intro z hz
    rw [hT] at hz
    simp only [triples, Finset.mem_filter, Finset.mem_product] at hz
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5, h6, -, h8⟩ := hz
    exact ⟨h1, h2, h3, h4, h5, by linarith, h8⟩
  -- the third coordinate is determined by the first two
  have inj : ∀ z ∈ T, ∀ w ∈ T, z.1 = w.1 → z = w := by
    rintro ⟨⟨a, b⟩, c⟩ hz ⟨⟨a', b'⟩, c'⟩ hw hzw
    obtain ⟨-, -, -, -, -, hz6, hz7⟩ : a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ a < b ∧ b < c ∧
        2 * c + a + b < 0 ∧ a ^ 2 + b ^ 2 + c ^ 2 + (a + b + c) ^ 2 = 2 := memT _ hz
    obtain ⟨-, -, -, -, -, hw6, hw7⟩ : a' ∈ X ∧ b' ∈ X ∧ c' ∈ X ∧ a' < b' ∧ b' < c' ∧
        2 * c' + a' + b' < 0 ∧ a' ^ 2 + b' ^ 2 + c' ^ 2 + (a' + b' + c') ^ 2 = 2 := memT _ hw
    obtain ⟨e1, e2⟩ := Prod.mk.inj hzw
    rw [← e1, ← e2] at hw6 hw7
    have hfac : (c - c') * (c + c' + a + b) = 0 := by linear_combination (hz7 - hw7) / 2
    rcases mul_eq_zero.1 hfac with h | h
    · have : c = c' := by linarith
      rw [← e1, ← e2, this]
    · exfalso; linarith
  -- at most |X| ^ 2 triples
  have hTle : T.card ≤ X.card ^ 2 := by
    have := Finset.card_le_card_of_injOn (fun z : (ℝ × ℝ) × ℝ => z.1) (s := T) (t := X ×ˢ X)
      (by
        intro z hz
        obtain ⟨h1, h2, -⟩ := memT z (Finset.mem_coe.1 hz)
        exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨h1, h2⟩))
      (by
        intro z hz w hw h
        exact inj z (Finset.mem_coe.1 hz) w (Finset.mem_coe.1 hw) h)
    rwa [Finset.card_product, ← sq] at this
  -- pairs of triples with the same third coordinate
  obtain ⟨D, hD⟩ : ∃ D : Finset (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)),
      D = (T ×ˢ T).filter (fun p => p.1.2 = p.2.2) := ⟨_, rfl⟩
  have hfib : T.card = ∑ c ∈ X, (T.filter (fun z => z.2 = c)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro z hz
    exact Finset.mem_coe.2 (memT z (Finset.mem_coe.1 hz)).2.2.1
  have hDsum : D.card = ∑ c ∈ X, (T.filter (fun z => z.2 = c)).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) => p.1.2)
      (t := X)]
    · apply Finset.sum_congr rfl
      intro c _
      rw [sq, ← Finset.card_product]
      congr 1
      ext p
      simp only [hD, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨⟨h1, h4⟩, h2, h3.symm.trans h4⟩
      · rintro ⟨⟨h1, h4⟩, h2, h5⟩
        exact ⟨⟨⟨h1, h2⟩, h4.trans h5.symm⟩, h4⟩
    · intro p hp
      have hp' := Finset.mem_coe.1 hp
      rw [hD, Finset.mem_filter, Finset.mem_product] at hp'
      exact Finset.mem_coe.2 (memT p.1 hp'.1.1).2.2.1
  -- Cauchy–Schwarz
  have hCS : T.card ^ 2 ≤ X.card * D.card := by
    rw [hfib, hDsum]
    exact sq_sum_le_card_mul_sum_sq
  -- diagonal and off-diagonal pairs
  have hsplit : (D.filter (fun p => p.1 = p.2)).card + (D.filter (fun p => ¬ p.1 = p.2)).card =
      D.card := Finset.card_filter_add_card_filter_not _
  have hdiag : (D.filter (fun p => p.1 = p.2)).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun p => p.1)
    · intro p hp
      have hp' := Finset.mem_coe.1 hp
      rw [Finset.mem_filter, hD, Finset.mem_filter, Finset.mem_product] at hp'
      exact Finset.mem_coe.2 hp'.1.1.1
    · intro p hp q hq h
      have hp' := Finset.mem_coe.1 hp
      have hq' := Finset.mem_coe.1 hq
      rw [Finset.mem_filter] at hp' hq'
      exact Prod.ext h (by rw [← hp'.2, ← hq'.2]; exact h)
  have hoff : (D.filter (fun p => ¬ p.1 = p.2)).card ≤ (incidences X).card := by
    apply Finset.card_le_card_of_injOn (fun p => (p.1.1, p.2.1))
    · intro p hp
      have hp' := Finset.mem_coe.1 hp
      rcases p with ⟨⟨⟨a, b⟩, c⟩, ⟨⟨a', b'⟩, c'⟩⟩
      rw [Finset.mem_filter, hD, Finset.mem_filter, Finset.mem_product] at hp'
      obtain ⟨⟨⟨hz, hw⟩, hc⟩, hne⟩ := hp'
      have hc' : c = c' := hc
      rw [← hc'] at hw hne
      obtain ⟨ha, hb, -, hab, -, -, h1⟩ : a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ a < b ∧ b < c ∧
          2 * c + a + b < 0 ∧ a ^ 2 + b ^ 2 + c ^ 2 + (a + b + c) ^ 2 = 2 := memT _ hz
      obtain ⟨ha', hb', -, hab', -, -, h2⟩ : a' ∈ X ∧ b' ∈ X ∧ c ∈ X ∧ a' < b' ∧ b' < c ∧
          2 * c + a' + b' < 0 ∧ a' ^ 2 + b' ^ 2 + c ^ 2 + (a' + b' + c) ^ 2 = 2 := memT _ hw
      have hs : a + b ≠ a' + b' := by
        intro hs
        have hf : (a' - a) * (a' - b) = 0 := by
          linear_combination (-1 / 2 : ℝ) * h1 + (1 / 2 : ℝ) * h2 +
            ((a + b + a' + b' + 2 * c) + (b' + a + b - a')) / 2 * hs
        rcases mul_eq_zero.1 hf with h | h
        · apply hne
          have e1 : a' = a := by linarith
          have e2 : b' = b := by linarith
          subst e1; subst e2; rfl
        · linarith
      apply Finset.mem_coe.2
      simp only [incidences, pairSum, constantTerm, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨ha, hb⟩, ha', hb'⟩, hab, hab', hs, ?_⟩
      linear_combination
        (((a + b) - (a' + b')) ^ 2 / 2 -
          (((a' ^ 2 + a' * b' + b' ^ 2 - 1) - (a ^ 2 + a * b + b ^ 2 - 1)) +
            ((a + b) - (a' + b')) * c + (a + b) * ((a + b) - (a' + b'))) / 2) * h1 +
        ((((a' ^ 2 + a' * b' + b' ^ 2 - 1) - (a ^ 2 + a * b + b ^ 2 - 1)) +
            ((a + b) - (a' + b')) * c + (a + b) * ((a + b) - (a' + b'))) / 2) * h2
    · intro p hp q hq h
      have hp' := Finset.mem_coe.1 hp
      have hq' := Finset.mem_coe.1 hq
      rw [Finset.mem_filter, hD, Finset.mem_filter, Finset.mem_product] at hp' hq'
      have h' : (p.1.1, p.2.1) = (q.1.1, q.2.1) := h
      have h1 : p.1.1 = q.1.1 := (Prod.mk.inj h').1
      have h2 : p.2.1 = q.2.1 := (Prod.mk.inj h').2
      exact Prod.ext (inj _ hp'.1.1.1 _ hq'.1.1.1 h1) (inj _ hp'.1.1.2 _ hq'.1.1.2 h2)
  calc T.card ^ 2 ≤ X.card * D.card := hCS
    _ ≤ X.card * (X.card ^ 2 + (incidences X).card) := by
      apply Nat.mul_le_mul_left
      omega
