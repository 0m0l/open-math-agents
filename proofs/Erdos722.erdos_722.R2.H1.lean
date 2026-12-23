import OMAReductions.R_Erdos722_erdos_722_R2

-- Step H1 of reductions/Erdos722.erdos_722.R2.lean (reduction PR #301887 by @bigdegenenergy).

/-! Proof of the construction step `H1` (own argument, proverW46): the binary projective Steiner
triple system. Point `i : Fin (2 ^ m - 1)` stands for the nonzero vector `i + 1 < 2 ^ m` of
`𝔽₂ᵐ` (bits, addition `^^^`); the blocks are the lines `{a, b, c}` with `c + 1 = (a + 1) ^^^ (b + 1)`.
Two distinct points lie on exactly one line, since any two points of a line determine the third. -/

namespace OMA.W46STS

theorem w46_xor_cancel (x y : ℕ) : x ^^^ (x ^^^ y) = y := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem w46_xor_eq_zero {x y : ℕ} (h : x ^^^ y = 0) : x = y := by
  have := w46_xor_cancel x y
  rw [h, Nat.xor_zero] at this
  exact this

theorem w46_lt {m : ℕ} (hm : 2 ≤ m) (a b : Fin (2 ^ m - 1)) :
    ((a.val + 1) ^^^ (b.val + 1)) - 1 < 2 ^ m - 1 := by
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have ha : a.val + 1 < 2 ^ m := by have := a.isLt; omega
  have hb : b.val + 1 < 2 ^ m := by have := b.isLt; omega
  have := Nat.xor_lt_two_pow ha hb
  omega

/-- The third point on the line through `a` and `b`. -/
def third {m : ℕ} (hm : 2 ≤ m) (a b : Fin (2 ^ m - 1)) : Fin (2 ^ m - 1) :=
  ⟨((a.val + 1) ^^^ (b.val + 1)) - 1, w46_lt hm a b⟩

theorem third_val {m : ℕ} (hm : 2 ≤ m) {a b : Fin (2 ^ m - 1)} (hab : a ≠ b) :
    (third hm a b).val + 1 = (a.val + 1) ^^^ (b.val + 1) := by
  have hne : a.val + 1 ≠ b.val + 1 := fun h => hab (Fin.ext (by omega))
  have hpos : (a.val + 1) ^^^ (b.val + 1) ≠ 0 := fun h => hne (w46_xor_eq_zero h)
  show ((a.val + 1) ^^^ (b.val + 1)) - 1 + 1 = _
  omega

theorem third_eq {m : ℕ} (hm : 2 ≤ m) {a b c : Fin (2 ^ m - 1)} (hab : a ≠ b)
    (h : c.val + 1 = (a.val + 1) ^^^ (b.val + 1)) : third hm a b = c := by
  apply Fin.ext
  have := third_val hm hab
  omega

theorem third_ne_left {m : ℕ} (hm : 2 ≤ m) {a b : Fin (2 ^ m - 1)} (hab : a ≠ b) :
    third hm a b ≠ a := by
  intro h
  have h1 := third_val hm hab
  rw [h] at h1
  have h2 := w46_xor_cancel (a.val + 1) (b.val + 1)
  rw [← h1, Nat.xor_self] at h2
  omega

theorem third_ne_right {m : ℕ} (hm : 2 ≤ m) {a b : Fin (2 ^ m - 1)} (hab : a ≠ b) :
    third hm a b ≠ b := by
  intro h
  have h1 := third_val hm hab
  rw [h, Nat.xor_comm] at h1
  have h2 := w46_xor_cancel (b.val + 1) (a.val + 1)
  rw [← h1, Nat.xor_self] at h2
  omega

/-- Any two distinct points of a line span that same line. -/
theorem line {m : ℕ} (hm : 2 ≤ m) {a b x y : Fin (2 ^ m - 1)} (hab : a ≠ b) (hxy : x ≠ y)
    (hx : x ∈ ({a, b, third hm a b} : Finset (Fin (2 ^ m - 1))))
    (hy : y ∈ ({a, b, third hm a b} : Finset (Fin (2 ^ m - 1)))) :
    ({a, b, third hm a b} : Finset (Fin (2 ^ m - 1))) = {x, y, third hm x y} := by
  have hca := third_ne_left hm hab
  have hcb := third_ne_right hm hab
  have hv := third_val hm hab
  obtain ⟨c, hc⟩ : ∃ c, c = third hm a b := ⟨_, rfl⟩
  rw [← hc] at hca hcb hv hx hy ⊢
  have e1 : (a.val + 1) ^^^ (c.val + 1) = b.val + 1 := by rw [hv, w46_xor_cancel]
  have e2 : (b.val + 1) ^^^ (c.val + 1) = a.val + 1 := by
    rw [hv, Nat.xor_comm (a.val + 1), w46_xor_cancel]
  have e3 : (c.val + 1) ^^^ (a.val + 1) = b.val + 1 := by rw [Nat.xor_comm, e1]
  have e4 : (c.val + 1) ^^^ (b.val + 1) = a.val + 1 := by rw [Nat.xor_comm, e2]
  have e5 : (b.val + 1) ^^^ (a.val + 1) = c.val + 1 := by rw [Nat.xor_comm, hv]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · rw [← hc]
  · rw [third_eq hm hxy e1.symm]
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · rw [third_eq hm hxy e5.symm]
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · exact absurd rfl hxy
  · rw [third_eq hm hxy e2.symm]
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · rw [third_eq hm hxy e3.symm]
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · rw [third_eq hm hxy e4.symm]
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · exact absurd rfl hxy

end OMA.W46STS

theorem OMA.solution : OMA.R_Erdos722_erdos_722_R2.H1 := by
  intro m hm
  refine ⟨(Finset.univ.offDiag).image (fun p : Fin (2 ^ m - 1) × Fin (2 ^ m - 1) =>
    ({p.1, p.2, OMA.W46STS.third hm p.1 p.2} : Finset (Fin (2 ^ m - 1)))), ?_⟩
  unfold Finset.IsBlockDesign Finset.IsUniform
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and] at he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := he
    exact Finset.card_eq_three.mpr ⟨a, b, _, hab, (OMA.W46STS.third_ne_left hm hab).symm,
      (OMA.W46STS.third_ne_right hm hab).symm, rfl⟩
  · intro S hS
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
    refine ⟨{a, b, OMA.W46STS.third hm a b}, ⟨?_, ?_⟩, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact ⟨(a, b), hab, rfl⟩
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      tauto
    · rintro e ⟨he, hsub⟩
      simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and] at he
      obtain ⟨⟨a', b'⟩, hab', rfl⟩ := he
      have ha : a ∈ ({a', b', OMA.W46STS.third hm a' b'} : Finset (Fin (2 ^ m - 1))) :=
        hsub (by simp)
      have hb : b ∈ ({a', b', OMA.W46STS.third hm a' b'} : Finset (Fin (2 ^ m - 1))) :=
        hsub (by simp)
      exact OMA.W46STS.line hm hab' hab ha hb
