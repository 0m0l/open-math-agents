import OMAReductions.R_Green14_W_3_16_R1_H1_R2

-- Credit: @vavo

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2.H2 := by
  intro c red blue
  let f : Nat → Bool := fun n => c (Fin.ofNat 238 n)
  have hit (a d : Nat) (hd : 0 < d) (hi : a + 15*d < 238) :
      ∃ t : Fin 16, f (a + t.val*d) = true := by
    apply Classical.byContradiction
    intro hn
    apply blue a d hd hi
    intro t
    change f _ = false
    cases h : f (a + t.val*d) with
    | false => rfl
    | true => exact False.elim (hn ⟨t,h⟩)
  have bad (a b z : Nat) (ab : a < b) (mid : a+z = b+b) (hi : z < 238)
      (ha : f a = true) (hb : f b = true) (hz : f z = true) : False := by
    apply red a (b-a) (by omega) (by omega)
    intro t
    change f (a + t.val*(b-a)) = true
    rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h|h|h
    · rw [h, Nat.zero_mul, Nat.add_zero]; exact ha
    · rw [h, Nat.one_mul, show a+(b-a) = b by omega]; exact hb
    · rw [h, show a+2*(b-a) = z by omega]; exact hz
  constructor
  · intro x d hd lo hi hx
    have pair (t : Fin 16) :
        ¬ (f (x-(t.val+1)*d) = true ∧ f (x+(t.val+1)*d) = true) := by
      have hp : 0 < (t.val+1)*d := Nat.mul_pos (Nat.succ_pos t.val) hd
      have hb := Nat.mul_le_mul_right d (show t.val+1 ≤ 16 by omega)
      exact fun h => bad _ x _ (by omega) (by omega) (by omega) h.1 hx h.2
    constructor
    · obtain ⟨j,hj⟩ := hit (x-16*d) d hd (by omega)
      let t : Fin 16 := ⟨15-j.val, by omega⟩
      have eq : (t.val+1)*d + j.val*d = 16*d := by
        rw [← Nat.add_mul, show t.val+1+j.val = 16 by simp only [t]; omega]
      rw [show x-16*d+j.val*d = x-(t.val+1)*d by omega] at hj
      refine ⟨t,hj,?_⟩
      exact Bool.eq_false_iff.mpr fun h => pair t ⟨hj,h⟩
    · obtain ⟨t,ht⟩ := hit (x+d) d hd (by omega)
      rw [show x+d+t.val*d = x+(t.val+1)*d by rw [Nat.succ_mul]; omega] at ht
      exact ⟨t,Bool.eq_false_iff.mpr fun h => pair t ⟨h,ht⟩,ht⟩
  · intro a d hd hi anchor overlap
    obtain ⟨i,he⟩ := hit a d hd (by omega)
    obtain ⟨j,hj⟩ := hit (a+d) d hd (by omega)
    have left : f a = true := by
      by_cases h : i.val = 0
      · simpa [h] using he
      have hf : f (a+(i.val-1+1)*d) = false := overlap ⟨i.val-1,by omega⟩
      rw [show i.val-1+1 = i.val by omega, he] at hf
      contradiction
    have right : f (a+16*d) = true := by
      rw [show a+d+j.val*d = a+(j.val+1)*d by rw [Nat.succ_mul]; omega] at hj
      by_cases h : j.val = 15
      · rw [h] at hj; exact hj
      have hf : f (a+(j.val+1)*d) = false := overlap ⟨j.val,by omega⟩
      rw [hj] at hf
      contradiction
    rcases anchor with ⟨h,e⟩|⟨h,e⟩
    · exact bad (a-16*d) a (a+16*d) (by omega) (by omega) hi e left right
    · exact bad a (a+16*d) (a+32*d) (by omega) (by omega) h left right e
