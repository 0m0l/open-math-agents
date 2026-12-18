import OMAStatements.S_oeis_a048868

open Finset OMA.S_oeis_a048868

theorem OMA.solution : type_of% @OMA.S_oeis_a048868.main := by
  intro n hn majority
  by_contra notEven
  have oddN := Nat.not_even_iff_odd.mp notEven
  obtain rfl | hn' := (show 1 ≤ n by omega).eq_or_lt
  · revert majority
    decide
  let residues := reducedResidues n
  -- Pair each odd residue with its even reflection.
  have reflect : (residues.filter Odd).card ≤ (residues.filter fun k => ¬ Odd k).card := by
    apply card_le_card_of_injOn (n - ·)
    · intro k hk
      obtain ⟨⟨⟨hk1, hkn⟩, hc⟩, ho⟩ := by
        simpa only [residues, reducedResidues, mem_filter, mem_Icc, mem_coe] using hk
      have hklt : k < n := lt_of_le_of_ne hkn (by rintro rfl; simp at hc; omega)
      simp only [residues, reducedResidues, mem_filter, mem_Icc, mem_coe]
      refine ⟨⟨⟨by omega, by omega⟩, (Nat.coprime_self_sub_left hkn).mpr hc⟩, ?_⟩
      simp only [Nat.odd_iff] at oddN ho ⊢
      omega
    · intro x hx y hy hxy
      have hxle : x ≤ n := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
      have hyle : y ≤ n := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hy).1).1).2
      change n - x = n - y at hxy
      omega
  -- Every prime residue is odd except 2, which can use the unused residue 1.
  have primeBound : (residues.filter Nat.Prime).card ≤ (residues.filter Odd).card := by
    apply card_le_card_of_injOn (fun k => if k = 2 then 1 else k)
    · intro k hk
      obtain ⟨hk, hp⟩ := mem_filter.mp hk
      dsimp
      split_ifs with h₂
      · simpa [residues, reducedResidues, Nat.odd_iff] using (show 1 ≤ n from hn)
      exact mem_filter.mpr ⟨hk, Nat.not_even_iff_odd.mp fun he => h₂ (hp.even_iff.mp he)⟩
    · intro x hx y hy hxy
      have hx1 := (mem_filter.mp hx).2.ne_one
      have hy1 := (mem_filter.mp hy).2.ne_one
      dsimp at hxy
      split_ifs at hxy <;> omega
  have hparity := residues.card_filter_add_card_filter_not Odd
  have hprimes := residues.card_filter_add_card_filter_not Nat.Prime
  change (residues.filter fun k => ¬ k.Prime).card < (residues.filter Nat.Prime).card at majority
  omega
