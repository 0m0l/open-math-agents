import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1_H1_R1


open Finset

private theorem divide_into_windows {k N M : ℕ} (hk : 4 ≤ k) (hm : 1 ≤ M) (hmn : M ≤ N)
    (S : Finset ℕ) (hs : S ⊆ Finset.range N)
    (hfree : ¬ ∃ b s : ℕ, 0 < s ∧ ∀ i < k, b + i * s ∈ S) :
    S.card * M ≤ 2 * N * Erdos142.r k M := by
  let f (j z : ℕ) := j*M + (z - 1)
  let W (j : ℕ) := (Icc 1 M).filter fun z => f j z ∈ S
  have bound (j : ℕ) : (W j).card ≤ Erdos142.r k M := by
    have free : (W j : Set ℕ).IsAPOfLengthFree k := by
      rintro U hU ⟨a,d,hcard,hset⟩
      by_cases hd : d = 0
      · rw [← hcard]
        apply (ENat.card_le_one_iff_subsingleton _).mpr
        have uniq (z : U) : z.val = a := by
          rcases z with ⟨z,hz⟩
          change z = a
          rw [hset] at hz
          obtain ⟨i,_,hi⟩ := hz
          simpa [hd] using hi.symm
        exact ⟨fun x y => Subtype.ext ((uniq x).trans (uniq y).symm)⟩
      have mem (i : ℕ) (hi : i < k) : a + i*d ∈ W j := by
        apply hU
        rw [hset]
        exact ⟨i, ENat.natCast_lt_natCast.mpr hi, by simp⟩
      have ha := (mem_Icc.mp (mem_filter.mp (mem 0 (by omega))).1).1
      simp only [zero_mul, add_zero] at ha
      exfalso
      refine hfree ⟨f j a,d, Nat.pos_of_ne_zero hd, ?_⟩
      intro i hi
      have hz := (mem_filter.mp (mem i hi)).2
      have eq : f j a + i*d = f j (a+i*d) := by unfold f; omega
      exact eq.symm ▸ hz
    unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
    refine le_csSup ?_ ⟨W j,filter_subset _ _,free,rfl⟩
    refine ⟨(Icc (1:ℕ) M).card, ?_⟩
    rintro n ⟨T,ht,_,rfl⟩
    exact Finset.card_le_card ht
  let J := range (N / M + 1)
  have covers : S ⊆ J.biUnion (fun j => (W j).image (f j)) := by
    intro x hx
    have he : f (x/M) (x%M+1) = x := by
      simp only [f, Nat.add_sub_cancel]
      exact Nat.div_add_mod' x M
    have hlt : x / M ≤ N / M := Nat.div_le_div_right (mem_range.mp (hs hx)).le
    apply mem_biUnion.mpr
    refine ⟨x/M,mem_range.mpr (by omega),mem_image.mpr ⟨x%M + 1,?_,he⟩⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_pos _,Nat.mod_lt x hm⟩,he.symm ▸ hx⟩
  have cnt : S.card ≤ (N/M+1) * Erdos142.r k M := by
    refine (card_le_card covers).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _j ∈ J, Erdos142.r k M :=
        sum_le_sum (fun j _ => card_image_le.trans (bound j))
      _ = _ := by simp [J]
  calc
    _ ≤ ((N/M+1) * Erdos142.r k M) * M := Nat.mul_le_mul_right _ cnt
    _ = (N/M*M + M) * Erdos142.r k M := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by have := Nat.div_mul_le_self N M; omega)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1_H1_R1.H1 := by
  intro k N M hk hm hmn
  exact divide_into_windows hk hm hmn
