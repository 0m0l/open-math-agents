import OMAReductions.R_Erdos261_erdos_261_parts_iii_R1

open scoped Cardinal

theorem OMA.solution : OMA.R_Erdos261_erdos_261_parts_iii_R1.H3 := by
  rintro ⟨A, hAinj, hA⟩
  have hr b : Set.range (Nat.nth (· ∈ A b)) = A b := Nat.range_nth_of_infinite (hA b).1
  have F b : Erdos261.Erdos261InfiniteRepresentation 1 (Nat.nth (· ∈ A b)) := by
    have hm := Nat.nth_strictMono (p := (· ∈ A b)) (hA b).1
    have hR := (hm.injective.hasSum_iff fun x hx => Set.indicator_of_notMem (by rwa [hr b] at hx) _).2 (hA b).2.2
    have hQ : HasSum (fun k => ((Nat.nth (· ∈ A b) k : ℕ) : ℚ) / 2 ^ (Nat.nth (· ∈ A b) k)) 1 := by
      rw [← (show Topology.IsInducing (Rat.castHom ℝ) from Rat.isUniformEmbedding_coe_real.isUniformInducing.isInducing).hasSum_iff]
      convert hR using 1
      · funext k; simp; exact (Set.indicator_of_mem (Nat.nth_mem_of_infinite (p := (· ∈ A b)) (hA b).1 k) (fun a : ℕ => (a:ℝ)/2^a)).symm
      · simp
    exact ⟨hm, fun n => (hA b).2.1 _ (Nat.nth_mem_of_infinite (hA b).1 n), hQ.summable, hQ.tsum_eq.symm⟩
  have := Cardinal.mk_le_of_injective (f := fun b => (⟨_, F b⟩ : {a : ℕ → ℕ | Erdos261.Erdos261InfiniteRepresentation 1 a})) fun b c h => hAinj (by rw [← hr b, ← hr c]; exact congrArg Set.range (congrArg Subtype.val h))
  rw [Cardinal.mk_arrow] at this
  simp at this
  exact this
