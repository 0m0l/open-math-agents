import OMAReductions.R_mo_313507_R1

-- Transfinite splitting construction (cf. Rałowski and Żeberski, as cited in the reduction).
namespace OMA.F1MO313507
open Set Cardinal
open scoped Cardinal

theorem H1_holds : OMA.R_mo_313507_R1.H1 := by
  intro X K J _ _ hJ F T hcov hcount hT
  classical
  have hc : ℵ₀ ≤ 𝔠 := Cardinal.aleph0_le_continuum
  have b1 : ∀ (j : J) (g : Set.Iio j → K), #(Set.range g) < 𝔠 := fun j _ =>
    Cardinal.mk_range_le.trans_lt (hJ j)
  have b2 : ∀ (j : J) (x : X) (g : Set.Iio j → X),
      #(({k | x ∈ F k} ∪ ⋃ i, {k | g i ∈ F k} : Set K)) < 𝔠 := by
    intro j x g
    refine (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hc ?_ ?_)
    · exact (Cardinal.le_aleph0_iff_set_countable.2 (hcount x)).trans_lt
        Cardinal.aleph0_lt_continuum
    · refine (Cardinal.mk_iUnion_le _).trans_lt (Cardinal.mul_lt_of_lt hc (hJ j) ?_)
      refine lt_of_le_of_lt (ciSup_le' fun i => ?_) Cardinal.aleph0_lt_continuum
      exact Cardinal.le_aleph0_iff_set_countable.2 (hcount (g i))
  let step : ∀ j : J, (∀ i : J, i < j → X × X × K) → X × X × K := fun j prev =>
    let x := Classical.choose
      (hT j (Set.range fun i : Set.Iio j => (prev i.1 i.2).2.2) (b1 j _))
    let y := Classical.choose
      (hT j _ (b2 j x fun i : Set.Iio j => (prev i.1 i.2).1))
    (x, y, Classical.choose (hcov y))
  let seq : J → X × X × K := wellFounded_lt.fix step
  have hseq : ∀ j, seq j = step j (fun i _ => seq i) := fun j => wellFounded_lt.fix_eq step j
  have key : ∀ j, ((seq j).1 ∈ T j ∧ ∀ i < j, (seq j).1 ∉ F (seq i).2.2) ∧
      ((seq j).2.1 ∈ T j ∧ (seq j).2.1 ∈ F (seq j).2.2) ∧
      ((seq j).1 ∉ F (seq j).2.2) ∧ (∀ i < j, (seq i).1 ∉ F (seq j).2.2) := by
    intro j
    have hx := Classical.choose_spec
      (hT j (Set.range fun i : Set.Iio j => (seq i.1).2.2) (b1 j _))
    have hy := Classical.choose_spec (hT j _ (b2 j (Classical.choose
      (hT j (Set.range fun i : Set.Iio j => (seq i.1).2.2) (b1 j _)))
      fun i : Set.Iio j => (seq i.1).1))
    have hk := Classical.choose_spec (hcov (Classical.choose (hT j _ (b2 j (Classical.choose
      (hT j (Set.range fun i : Set.Iio j => (seq i.1).2.2) (b1 j _)))
      fun i : Set.Iio j => (seq i.1).1))))
    rw [hseq j]
    refine ⟨⟨hx.1, fun i hi hmem => hx.2 _ ⟨⟨i, hi⟩, rfl⟩ hmem⟩, ⟨hy.1, hk⟩,
      fun hmem => hy.2 _ (Or.inl hmem) hk,
      fun i hi hmem => hy.2 _ (Or.inr (Set.mem_iUnion.2 ⟨⟨i, hi⟩, hmem⟩)) hk⟩
  refine ⟨Set.range fun j => (seq j).2.2, fun j => ⟨?_, ?_⟩⟩
  · obtain ⟨_, ⟨hyT, hyF⟩, _, _⟩ := key j
    exact ⟨(seq j).2.1, hyT, Set.mem_iUnion₂.2 ⟨_, ⟨j, rfl⟩, hyF⟩⟩
  · obtain ⟨⟨hxT, hxlt⟩, _, hxself, _⟩ := key j
    refine ⟨(seq j).1, hxT, fun hmem => ?_⟩
    obtain ⟨k, ⟨i, rfl⟩, hk⟩ := Set.mem_iUnion₂.1 hmem
    rcases lt_trichotomy i j with h | rfl | h
    · exact hxlt i h hk
    · exact hxself hk
    · exact (key i).2.2.2 j h hk

end OMA.F1MO313507

theorem OMA.solution : OMA.R_mo_313507_R1.H1 := OMA.F1MO313507.H1_holds
