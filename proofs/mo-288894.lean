import OMAStatements.S_mo_288894

open OMA.S_mo_288894 Finset

theorem OMA.solution : type_of% @OMA.S_mo_288894.main := by
  intro rate hr h
  obtain ⟨C,D,B,N,h⟩ := h
  let M := C*D*B
  let T := 2^M
  let long (out : List ℕ) := out.toFinset.filter (fun a => T ≤ a)
  have lower (out : List ℕ) : (M+1)*(long out).card ≤ bits out := by
    induction out with
    | nil => simp [bits, long]
    | cons a out ih =>
      simp only [long, List.toFinset_cons, bits, List.map_cons, List.sum_cons]
      rw [filter_insert]
      split_ifs with ha
      · have hcard := card_insert_le a (long out)
        have hda : M+1 ≤ digits a := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) ha)
        have hm := Nat.mul_le_mul_left (M+1) hcard
        rw [Nat.mul_add, mul_one] at hm
        exact hm.trans (by simpa [bits, add_comm] using Nat.add_le_add ih hda)
      · exact ih.trans (Nat.le_add_left _ _)
  have upper (out : List ℕ) : (primes out).card ≤ T + (long out).card := by
    have hs : primes out ⊆ range T ∪ long out := by
      intro a ha
      have hmem := (mem_filter.mp ha).1
      by_cases h : a < T
      · exact mem_union_left _ (mem_range.mpr h)
      · exact mem_union_right _ (mem_filter.mpr ⟨hmem, le_of_not_gt h⟩)
    exact (card_le_card hs).trans (by simpa using card_union_le (range T) (long out))
  obtain ⟨n,hn,hK⟩ := hr (D*B*(T+M*T)) N
  obtain ⟨out,hbits,hrate,hfrac⟩ := h n hn
  have hlen : out.length ≤ B*(T+(long out).card) :=
    hfrac.trans (Nat.mul_le_mul_left _ (upper out))
  have hcost : bits out ≤ M*(T+(long out).card) :=
    hbits.trans ((Nat.mul_le_mul_left C hrate).trans (by
      simpa [M, mul_assoc] using Nat.mul_le_mul_left (C*D) hlen))
  have hlong : (long out).card ≤ M*T := by
    have e := (lower out).trans hcost
    rw [Nat.add_mul, Nat.mul_add, one_mul] at e
    omega
  have ht : rate n ≤ D*B*(T+M*T) := by
    have e := hlen.trans (Nat.mul_le_mul_left B (Nat.add_le_add_left hlong T))
    simpa [mul_assoc] using hrate.trans (Nat.mul_le_mul_left D e)
  exact hK.not_ge ht
