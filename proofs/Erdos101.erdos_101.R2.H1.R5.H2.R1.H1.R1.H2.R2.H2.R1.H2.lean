import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R2_H2_R1

open Finset

-- Maximal rainbow matching argument from the merged reduction, H2 (via LTS Wiki)
-- https://github.com/lefttosolve2/open-math-agents/blob/12c06865f994c0619a91ba522829e5e24a309cf2/reductions/Erdos101.erdos_101.R2.H1.R5.H2.R1.H1.R1.H2.R2.H2.R1.lean#L31-L42
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R2_H2_R1.H2 := by
  classical
  intro I V _ _ U e r k size bound
  let good (M : Finset I) := (∀ i ∈ M, e i ⊆ U) ∧
    (M : Set I).Pairwise (fun i j => Disjoint (e i) (e j)) ∧ (M : Set I).InjOn r
  have h0 : (univ.filter good).Nonempty := by
    exact ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [good]⟩⟩
  obtain ⟨M, hM, hmax⟩ := exists_max_image _ Finset.card h0
  obtain ⟨sub, dis, inj⟩ := (mem_filter.mp hM).2
  have hk := bound M sub dis inj
  refine ⟨M.image r, card_image_le.trans hk, ?_⟩
  intro P hp hd
  let T := M.biUnion e
  have hit (i : P) : ∃ v ∈ T, v ∈ e i := by
    obtain ⟨hi, hc⟩ := hp i i.property
    have fresh : (i : I) ∉ M := fun h => hc (mem_image_of_mem r h)
    by_contra miss
    have sep (j : I) (hj : j ∈ M) : Disjoint (e i) (e j) :=
      disjoint_left.mpr fun v hv hw => miss ⟨v, mem_biUnion.mpr ⟨j, hj, hw⟩, hv⟩
    have larger : good (insert (i : I) M) := by
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | h
        · exact hi
        · exact sub j h
      · intro a ha b hb hab
        rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
        · exact (hab rfl).elim
        · exact sep b hb
        · exact (sep a ha).symm
        · exact dis ha hb hab
      · intro a ha b hb heq
        rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
        · rfl
        · exact (hc (mem_image.mpr ⟨b, hb, heq.symm⟩)).elim
        · exact (hc (mem_image.mpr ⟨a, ha, heq⟩)).elim
        · exact inj ha hb heq
    have h := hmax _ (mem_filter.mpr ⟨mem_univ _, larger⟩)
    rw [card_insert_of_notMem fresh] at h
    exact Nat.not_succ_le_self _ h
  choose f hf he using hit
  have hcard : P.card ≤ T.card := by
    apply card_le_card_of_injective (f := fun i : P => (⟨f i, hf i⟩ : T))
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have eq : f i = f j := congrArg Subtype.val hij
    exact disjoint_left.mp (hd i.property j.property hne) (he i) (eq.symm ▸ he j)
  exact hcard.trans ((card_biUnion_le_card_mul M e 3 (fun i _ => size i)).trans
    (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hk))
