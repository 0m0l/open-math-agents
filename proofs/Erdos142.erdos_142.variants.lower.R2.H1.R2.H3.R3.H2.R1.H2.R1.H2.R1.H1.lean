import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1_H2_R1_H2_R1


open Finset

private theorem ap_bound {S : Finset ℕ} {M : ℕ} (h : S ⊆ Icc 1 M)
    (hf : (S : Set ℕ).IsAPOfLengthFree 4) : S.card ≤ Erdos142.r 4 M := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S,h,by simpa using hf,rfl⟩
  refine ⟨(Icc (1:ℕ) M).card, ?_⟩
  rintro n ⟨T,ht,_,rfl⟩
  exact Finset.card_le_card ht

private theorem modular_window (q M : ℕ) (hm : 1 ≤ M) (hmq : M ≤ q)
    (E : Finset (ZMod q))
    (hfree : ¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E) :
    M * E.card ≤ q * Erdos142.r 4 M := by
  let : NeZero q := ⟨by omega⟩
  let W (j : ZMod q) := (Icc 1 M).filter fun z : ℕ => j + (z : ZMod q) ∈ E
  have bound (j : ZMod q) : (W j).card ≤ Erdos142.r 4 M := by
    refine ap_bound (filter_subset _ _) ?_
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
    have mem (i : ℕ) (hi : i < 4) : a + i*d ∈ W j := by
      apply hU
      rw [hset]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have ha := (mem_Icc.mp (mem_filter.mp (mem 0 (by decide))).1).1
    have hb := (mem_Icc.mp (mem_filter.mp (mem 1 (by decide))).1).2
    simp only [zero_mul, one_mul, add_zero] at ha hb
    have hdz : (d : ZMod q) ≠ 0 := by
      intro h
      have h' := ZMod.val_cast_of_lt (by omega : d < q)
      rw [h, ZMod.val_zero] at h'
      exact hd h'.symm
    exfalso
    refine hfree ⟨j + (a : ZMod q), d, hdz, ?_⟩
    intro i hi
    have hu := (mem_filter.mp (mem i hi)).2
    rw [Nat.cast_add, Nat.cast_mul, ← add_assoc] at hu
    exact hu
  have total : (∑ j, (W j).card) = M * E.card := by
    have row (z : ℕ) : (∑ j : ZMod q, if j + (z : ZMod q) ∈ E then 1 else 0) = E.card := by
      calc
        _ = ∑ j : ZMod q, if j ∈ E then 1 else 0 :=
          Equiv.sum_comp (Equiv.addRight (z : ZMod q)) (fun j => if j ∈ E then 1 else 0)
        _ = _ := by rw [← sum_filter]; simp
    calc
      _ = ∑ j : ZMod q, ∑ z ∈ Icc 1 M, if j + (z : ZMod q) ∈ E then 1 else 0 := by
        simp_rw [← sum_filter]
        simp [W]
      _ = M * E.card := by rw [sum_comm]; simp [row, Nat.card_Icc]
  rw [← total]
  have upper := sum_le_sum (s := (univ : Finset (ZMod q))) (fun j _ => bound j)
  simpa [ZMod.card] using upper

private theorem interval_window (N M : ℕ) (hm : 1 ≤ M) (hmn : M ≤ N) :
    Erdos142.r 4 N * M ≤ 2 * N * Erdos142.r 4 M := by
  apply (Nat.le_div_iff_mul_le hm).mp
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro n ⟨S,hs,hfree,rfl⟩
  apply (Nat.le_div_iff_mul_le hm).mpr
  let f (j z : ℕ) := j*M + z
  let W (j : ℕ) := (Icc 1 M).filter fun z => f j z ∈ S
  have bound (j : ℕ) : (W j).card ≤ Erdos142.r 4 M := by
    refine ap_bound (filter_subset _ _) ?_
    rintro U hU ⟨a,d,hcard,hset⟩
    have hfree' : (S : Set ℕ).IsAPOfLengthFree 4 := by simpa using hfree
    apply hfree' ((f j) '' U)
    · rintro _ ⟨z,hz,rfl⟩
      exact (mem_filter.mp (hU hz)).2
    refine ⟨f j a,d,?_,?_⟩
    · rw [← ENat.card_congr (Equiv.Set.image (f j) U (fun x y h => Nat.add_left_cancel h))]
      exact hcard
    rw [hset]
    ext z
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
      exact ⟨i,hi,add_assoc _ _ _⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨_,⟨i,hi,rfl⟩,(add_assoc _ _ _).symm⟩
  let J := range (N / M + 1)
  have covers : S ⊆ J.biUnion (fun j => (W j).image (f j)) := by
    intro x hx
    obtain ⟨hx1,hxN⟩ := mem_Icc.mp (hs hx)
    have he : f ((x-1)/M) ((x-1)%M+1) = x := by
      unfold f
      rw [← add_assoc, Nat.div_add_mod']
      omega
    have hlt : (x-1) / M ≤ N / M := Nat.div_le_div_right (by omega)
    apply mem_biUnion.mpr
    refine ⟨(x-1)/M,mem_range.mpr (by omega),mem_image.mpr ⟨(x-1)%M + 1,?_,he⟩⟩
    apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨Nat.succ_pos _,Nat.mod_lt _ hm⟩,by rw [he]; exact hx⟩
  have cnt : S.card ≤ (N/M+1) * Erdos142.r 4 M := by
    refine (card_le_card covers).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _j ∈ J, Erdos142.r 4 M :=
        sum_le_sum (fun j _ => card_image_le.trans (bound j))
      _ = _ := by simp [J]
  calc
    _ ≤ ((N/M+1) * Erdos142.r 4 M) * M := Nat.mul_le_mul_right _ cnt
    _ = (N/M*M + M) * Erdos142.r 4 M := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by have := Nat.div_mul_le_self N M; omega)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1_H2_R1_H2_R1.H1 :=
  ⟨modular_window, interval_window⟩
