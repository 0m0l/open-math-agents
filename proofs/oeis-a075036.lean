import OMAStatements.S_oeis_a075036

open OMA.S_oeis_a075036

private def divisorCount (n : ℕ) : ℕ :=
  if n = 0 then 0 else n.primeFactors.prod (fun p => n.factorization p + 1)

private theorem divisorCount_eq (n : ℕ) : divisorCount n = d n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rfl
  · simpa [divisorCount, hn, d] using (Nat.card_divisors hn).symm

private theorem least_witness : a 6 = 735 := by
  have w : d 735 = 12 ∧ d (735 + 1) = 12 := by
    rw [← divisorCount_eq 735, ← divisorCount_eq (735 + 1)]; decide +kernel
  have b : (List.range 735).all
      (fun k => !(divisorCount k == 12 && divisorCount (k + 1) == 12)) = true := by
    decide +kernel
  refine le_antisymm (Nat.sInf_le w) ?_
  by_contra! hlt
  have m : d (a 6) = 12 ∧ d (a 6 + 1) = 12 :=
    Nat.sInf_mem (⟨735, w⟩ : {k : ℕ | d k = 12 ∧ d (k + 1) = 12}.Nonempty)
  have c := List.all_eq_true.mp b (a 6) (List.mem_range.mpr hlt)
  simp [divisorCount_eq, m.1, m.2] at c

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a075036.main) := by
  intro h
  have oc := (h 6 (by decide)).2
  rw [least_witness] at oc
  have hle := (oc (by decide)).1 7 (by decide)
  have h7 : 2 ≤ padicValNat 7 735 :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide) (by decide)).mp (by decide)
  exact (show ¬ 3 ^ 2 ∣ 735 by decide)
    ((padicValNat_dvd_iff_le_of_ne_one (by decide) (by decide)).mpr (h7.trans hle))
