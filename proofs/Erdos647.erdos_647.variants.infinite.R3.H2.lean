import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R3

/-! Elementary divisor bound: `(j * p).divisors.card ≤ j + 2` for `0 < j` and prime `p`. -/

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_infinite_R3.H2 := by
  intro j p hj hp
  have hsub1 : (j * p).divisors ⊆ j.divisors ∪ j.divisors.image (· * p) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rcases hd with ⟨hdvd, hne⟩
    have hj0 : j ≠ 0 := by omega
    rw [Finset.mem_union, Finset.mem_image]
    by_cases hpd : p ∣ d
    · right
      obtain ⟨k, rfl⟩ := hpd
      refine ⟨k, Nat.mem_divisors.mpr ⟨?_, hj0⟩, mul_comm k p⟩
      exact (mul_dvd_mul_iff_right hp.ne_zero).mp (by simpa [mul_comm] using hdvd)
    · left
      exact Nat.mem_divisors.mpr ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_right hdvd, hj0⟩
  have hcard1 : (j * p).divisors.card ≤ 2 * j.divisors.card := by
    calc (j * p).divisors.card
        ≤ (j.divisors ∪ j.divisors.image (· * p)).card := Finset.card_le_card hsub1
      _ ≤ j.divisors.card + (j.divisors.image (· * p)).card := Finset.card_union_le _ _
      _ ≤ j.divisors.card + j.divisors.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * j.divisors.card := by omega
  have hsub2 : j.divisors ⊆ insert j (Finset.Icc 1 (j / 2)) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_insert, Finset.mem_Icc]
    by_cases hdj : d = j
    · exact Or.inl hdj
    · right
      obtain ⟨q, hq⟩ := hd.1
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1 hj
      have hq2 : 2 ≤ q := by
        by_contra hlt
        have : q = 0 ∨ q = 1 := by omega
        rcases this with rfl | rfl <;> omega
      have h2d : 2 * d ≤ j := by nlinarith
      exact ⟨hd1, by omega⟩
  have hcard2 : j.divisors.card ≤ j / 2 + 1 := by
    calc j.divisors.card
        ≤ (insert j (Finset.Icc 1 (j / 2))).card := Finset.card_le_card hsub2
      _ ≤ (Finset.Icc 1 (j / 2)).card + 1 := Finset.card_insert_le _ _
      _ = j / 2 + 1 := by simp [Nat.card_Icc]
  omega
