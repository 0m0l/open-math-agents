import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1_H2_R2

/-! Remove a mark from each possible wrapped difference collision before cyclic projection. -/

private theorem residue_below_twice {a m : ℕ} (ha : a < m + m) :
    a % m = if a < m then a else a - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ a), Nat.mod_eq_of_lt (by omega : a - m < m)]

private theorem sums_congruent {s t m : ℕ} (hs : s < m + m) (ht : t < m + m)
    (he : (s : ZMod m) = (t : ZMod m)) : s = t ∨ s = t + m ∨ t = s + m := by
  have e := (ZMod.natCast_eq_natCast_iff' s t m).mp he
  rw [residue_below_twice hs, residue_below_twice ht] at e
  by_cases hs' : s < m <;> by_cases ht' : t < m <;>
    simp only [hs', ht', if_true, if_false] at e <;> omega

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R2.H1 := by
  classical
  intro M A F hbound hsidon hcover
  let T : Finset ℕ := F.image Prod.fst
  let B := A \ T
  have sub : B ⊆ A := Finset.sdiff_subset
  have bound {x : ℕ} (hx : x ∈ B) : x < M := hbound x (sub hx)
  have reject {a b : ℕ} (ha : a ∈ B) (hab : (a,b) ∈ F) : False :=
    (Finset.mem_sdiff.mp ha).2 (Finset.mem_image.mpr ⟨(a,b), hab, rfl⟩)
  have nowrap {a b c d : ℕ} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B) :
      a + c ≠ b + d + M := by
    intro he
    have ha' := bound ha
    have hc' := bound hc
    have hab : b < a := by omega
    have hcd : d < c := by omega
    by_cases hle : a-b ≤ c-d
    · exact reject ha (hcover a (sub ha) b (sub hb) c (sub hc) d (sub hd) hab hcd hle (by omega))
    · exact reject hc (hcover c (sub hc) d (sub hd) a (sub ha) b (sub hb) hcd hab (by omega) (by omega))
  let S := B.image (fun n : ℕ => (n : ZMod M))
  refine ⟨S, ?_, ?_⟩
  · rintro x hx y hy z hz w hw he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hw
    have hcast : ((a + c : ℕ) : ZMod M) = ((b + d : ℕ) : ZMod M) := by
      simpa only [Nat.cast_add] using he
    rcases sums_congruent (Nat.add_lt_add (bound ha) (bound hc))
        (Nat.add_lt_add (bound hb) (bound hd)) hcast with h | h | h
    · rcases hsidon a (sub ha) b (sub hb) c (sub hc) d (sub hd) h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim (nowrap ha hb hc hd h)
    · exact False.elim (nowrap hb ha hd hc h)
  · have hinj : Set.InjOn (fun n : ℕ => (n : ZMod M)) (B : Set ℕ) := by
      intro a ha b hb he
      have e := congrArg ZMod.val he
      simpa only [ZMod.val_natCast_of_lt (bound ha), ZMod.val_natCast_of_lt (bound hb)] using e
    have hS : S.card = B.card := Finset.card_image_of_injOn hinj
    have hT : T.card ≤ F.card := Finset.card_image_le
    have hsub : A ⊆ B ∪ T := by
      intro a ha
      by_cases h : a ∈ T
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,h⟩)
    calc
      A.card ≤ (B ∪ T).card := Finset.card_le_card hsub
      _ ≤ B.card + T.card := Finset.card_union_le B T
      _ ≤ S.card + F.card := by omega
