import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R3_H1_R1_H2_R1

open Set

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R3_H1_R1_H2_R1.H1 := by
  classical
  intro B T r h
  obtain ⟨N, hN⟩ := h
  let D := T.sup id
  refine ⟨N * T.card + (D + 1) * r, ?_⟩
  intro m hm
  have hf : (B ∩ Icc 1 (2*m)).Finite := (finite_Icc _ _).subset inter_subset_right
  let P := T ×ˢ hf.toFinset
  let f : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  let F := fun n => P.filter (fun p => f p = n)
  have hmap : MapsTo f (↑P) (↑(Finset.range (N + (2*m + (D+1))))) := by
    intro p hp
    obtain ⟨ht, hb⟩ := Finset.mem_product.mp hp
    have hd : p.1 ≤ D := Finset.le_sup (f := id) ht
    have hb' := (hf.mem_toFinset.mp hb).2.2
    apply Finset.mem_range.mpr
    unfold f
    omega
  -- On a fixed sum the first coordinate determines the second.
  have bound (n : ℕ) : (F n).card ≤ T.card ∧ (N ≤ n → (F n).card ≤ r) := by
    have inj : InjOn Prod.fst (↑(F n) : Set (ℕ × ℕ)) := by
      intro p hp q hq he
      have ep := (Finset.mem_filter.mp hp).2
      have eq := (Finset.mem_filter.mp hq).2
      unfold f at ep eq
      exact Prod.ext he (by omega)
    have sub : (F n).image Prod.fst ⊆ T := by
      intro u hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    rw [← Finset.card_image_of_injOn inj]
    refine ⟨Finset.card_le_card sub, fun hn => hN n hn _ sub ?_⟩
    intro u hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hpp, he⟩ := Finset.mem_filter.mp hp
    exact ⟨p.2, (hf.mem_toFinset.mp (Finset.mem_product.mp hpp).2).1, he⟩
  rw [Set.ncard_eq_toFinset_card _ hf, ← Finset.card_product,
    Finset.card_eq_sum_card_fiberwise hmap]
  change (∑ n ∈ Finset.range (N + (2*m + (D+1))), (F n).card) ≤ _
  rw [Finset.sum_range_add]
  calc
    _ ≤ (∑ _i ∈ Finset.range N, T.card) + ∑ _i ∈ Finset.range (2*m + (D+1)), r :=
      Nat.add_le_add (Finset.sum_le_sum fun i _ => (bound i).1)
        (Finset.sum_le_sum fun i _ => (bound (N+i)).2 (by omega))
    _ = 2*r*m + (N*T.card + (D+1)*r) := by simp; ring
    _ ≤ 2*r*m + m := Nat.add_le_add_left hm _
    _ = (2*r+1)*m := by ring
