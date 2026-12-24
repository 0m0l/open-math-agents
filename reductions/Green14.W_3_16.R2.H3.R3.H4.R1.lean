import OMAReductions.R_Green14_W_3_16_R2_H3_R3
import Mathlib

/-! Orient the coloring by reflection, then classify the central colors
that precede the first red agreement. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H4_R1

/-- Cases excluded by short unit propagation certificates. -/
def H1 : Prop :=
  ∀ (c : Nat → Bool) (i : Fin 6) (w : Nat),
    ((i.val = 4 ∧ w ∈ [1, 3, 5, 7, 13, 15]) ∨
      (i.val = 5 ∧ w ∈ [1, 3, 5, 7, 11, 15, 17, 21, 23, 25, 27, 29, 31])) →
    c (110+i.val) = true → c (127-i.val) = true →
    (∀ j < i.val, c (110+j) ≠ c (127-j)) →
    (∀ j < i.val, c (110+j) = w.testBit j) →
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) →
    False

/-- The two remaining cases at index four. -/
def H2 : Prop :=
  ∀ (c : Nat → Bool) (i : Fin 6) (w : Nat),
    (i.val = 4 ∧ (w = 9 ∨ w = 11)) →
    c (110+i.val) = true → c (127-i.val) = true →
    (∀ j < i.val, c (110+j) ≠ c (127-j)) →
    (∀ j < i.val, c (110+j) = w.testBit j) →
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) →
    False

/-- The case with word nine at index five. -/
def H3 : Prop :=
  ∀ (c : Nat → Bool) (i : Fin 6) (w : Nat),
    (i.val = 5 ∧ w = 9) →
    c (110+i.val) = true → c (127-i.val) = true →
    (∀ j < i.val, c (110+j) ≠ c (127-j)) →
    (∀ j < i.val, c (110+j) = w.testBit j) →
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) →
    False

/-- The two other cases at index five. -/
def H4 : Prop :=
  ∀ (c : Nat → Bool) (i : Fin 6) (w : Nat),
    (i.val = 5 ∧ (w = 13 ∨ w = 19)) →
    c (110+i.val) = true → c (127-i.val) = true →
    (∀ j < i.val, c (110+j) ≠ c (127-j)) →
    (∀ j < i.val, c (110+j) = w.testBit j) →
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) →
    False

section

private theorem reverseAvoid (c : Nat → Bool)
    (h : ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b)
    (b : Bool) (a d : Fin 238) (hd : 0 < d.val)
    (ha : a.val+(if b then 2 else 15)*d.val < 238)
    (hc : ∀ t ≤ (if b then 2 else 15), c (237-(a.val+t*d.val)) = b) :
    False := by
  let k : Nat := if b then 2 else 15
  change a.val+k*d.val < 238 at ha
  change ∀ t ≤ k, c (237-(a.val+t*d.val)) = b at hc
  let a' := 237-(a.val+k*d.val)
  have ha' : a' + (a.val+k*d.val) = 237 := by dsimp [a']; omega
  have hBound : a'+k*d.val < 238 := by omega
  apply h b ⟨a',by omega⟩ d hd hBound
  intro t ht
  change t ≤ k at ht
  have he : (k-t)*d.val + t*d.val = k*d.val := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ht]
  change c (a'+t*d.val) = b
  rw [show a'+t*d.val = 237-(a.val+(k-t)*d.val) by omega]
  exact hc (k-t) (by omega)

private theorem pack_bounds (b₀ b₁ b₂ b₃ b₄ : Bool) :
    Nat.bit b₀ (Nat.bit b₁ (Nat.bit b₂ (Nat.bit b₃ (Nat.bit b₄ 0)))) < 32 ∧
      (b₄ = false → Nat.bit b₀ (Nat.bit b₁ (Nat.bit b₂ (Nat.bit b₃ (Nat.bit b₄ 0)))) < 16) := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide

private theorem five_bits (b₀ b₁ b₂ b₃ b₄ : Bool) :
    ∀ j : Fin 5,
      (Nat.bit b₀ (Nat.bit b₁ (Nat.bit b₂ (Nat.bit b₃ (Nat.bit b₄ 0))))).testBit j.val =
        [b₀,b₁,b₂,b₃,b₄][j.val]?.getD false := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide

private theorem oriented (hSmall : H1) (hFour : H2) (hNine : H3) (hOther : H4)
    (c : Nat → Bool) (i : Fin 6) (hi : 4 ≤ i.val)
    (hZero : c 110 = true) (hl : c (110+i.val) = true) (hr : c (127-i.val) = true)
    (hne : ∀ j < i.val, c (110+j) ≠ c (127-j))
    (avoid : ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) :
    False := by
  let b₄ := decide (4 < i.val) && c 114
  let w := Nat.bit (c 110) (Nat.bit (c 111) (Nat.bit (c 112) (Nat.bit (c 113) (Nat.bit b₄ 0))))
  have hiBound := i.isLt
  have hw := pack_bounds (c 110) (c 111) (c 112) (c 113) b₄
  change w < 32 ∧ (b₄ = false → w < 16) at hw
  have hShort (he : i.val = 4) : w < 16 := hw.2 (by simp [b₄, he])
  have hOdd : w % 2 = 1 := by simp [w, Nat.bit, hZero]
  have bits (j : Nat) (hj : j < i.val) : c (110+j) = w.testBit j := by
    have hjBound : j < 5 := by omega
    rw [show w.testBit j = [c 110,c 111,c 112,c 113,b₄][j]?.getD false from
      five_bits (c 110) (c 111) (c 112) (c 113) b₄ ⟨j,hjBound⟩]
    interval_cases j
    all_goals first | rfl | simp [b₄, show 4 < i.val from by omega]
  have cases₁ :
      ((i.val = 4 ∧ w ∈ [1, 3, 5, 7, 13, 15]) ∨
       (i.val = 5 ∧ w ∈ [1, 3, 5, 7, 11, 15, 17, 21, 23, 25, 27, 29, 31])) ∨
        (i.val = 4 ∧ (w = 9 ∨ w = 11)) ∨
        (i.val = 5 ∧ w = 9) ∨
        (i.val = 5 ∧ (w = 13 ∨ w = 19)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    by_cases he : i.val = 4
    · have := hShort he
      omega
    · omega
  rcases cases₁ with h | h | h | h
  · exact hSmall c i w h hl hr hne bits avoid
  · exact hFour c i w h hl hr hne bits avoid
  · exact hNine c i w h hl hr hne bits avoid
  · exact hOther c i w h hl hr hne bits avoid

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R3.H4 := by
  intro h1 h2 h3 h4 c i hi hl hr hne avoid
  cases hz : c 110
  · have hOpposite := hne 0 (by omega)
    change c 110 ≠ c 127 at hOpposite
    have h127 : c 127 = true := by cases hc : c 127 <;> simp_all
    let reflected (x : Nat) : Bool := c (237-x)
    have hLeft : reflected (110+i.val) = true := by
      simpa [reflected, show 237-(110+i.val) = 127-i.val by omega] using hr
    have hRight : reflected (127-i.val) = true := by
      have := i.isLt
      simpa [reflected, show 237-(127-i.val) = 110+i.val by omega] using hl
    have hEarlier (j : Nat) (hj : j < i.val) : reflected (110+j) ≠ reflected (127-j) := by
      have := i.isLt
      simpa [reflected, show 237-(110+j) = 127-j by omega, show 237-(127-j) = 110+j by omega]
        using (hne j hj).symm
    exact oriented h1 h2 h3 h4 reflected i hi h127 hLeft hRight hEarlier (reverseAvoid c avoid)
  · exact oriented h1 h2 h3 h4 c i hi hz hl hr hne avoid

end

end OMA.R_Green14_W_3_16_R2_H3_R3_H4_R1
