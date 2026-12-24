import OMAReductions.R_Green14_W_3_16_R2_H3_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1

/-- The first blue agreement occurs at one of the first five pairs. -/
def H1 : Prop :=
  ∀ (c : Nat → Bool) (i : Fin 8), i.val < 5 →
    c (110+i.val) = false → c (127-i.val) = false →
    (∀ j < i.val, c (110+j) ≠ c (127-j)) → (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val+(if b then 2 else 15)*d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) → (∀ (b : Bool) (n o : Nat), n = 233 ∨ n = 238 → o+n ≤ 238 →
    ∃ a d : Fin 238, 0 < d.val ∧ 2*a.val+(if b then 2 else 15)*d.val < n ∧
      ∀ t ≤ (if b then 2 else 15),
        c (o+(a.val+t*d.val)) = b ∨ c (o+(n-1-(a.val+t*d.val))) = b) → False

/-- The first blue agreement occurs at pair five. -/
def H2 : Prop :=
  ∀ c : Nat → Bool, c 115 = false → c 122 = false → c 110 = true →
    (∀ j < 5, c (110+j) ≠ c (127-j)) → (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val+(if b then 2 else 15)*d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) → False

/-- The first blue agreement occurs at pair six. -/
def H3 : Prop :=
  ∀ c : Nat → Bool, c 116 = false → c 121 = false → c 110 = true →
    (∀ j < 6, c (110+j) ≠ c (127-j)) → (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val+(if b then 2 else 15)*d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) → False

/-- The first blue agreement occurs at pair seven. -/
def H4 : Prop :=
  ∀ c : Nat → Bool, c 117 = false → c 120 = false → c 110 = true →
    (∀ j < 7, c (110+j) ≠ c (127-j)) → (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val+(if b then 2 else 15)*d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) → False

theorem reverseAvoid {c : Nat → Bool} (h : (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val+(if b then 2 else 15)*d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b)) :
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val+(if b then 2 else 15)*d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (237-(a.val+t*d.val)) = b) := by
  intro b a d hd ha hc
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

private theorem oriented {i : Nat}
    (exclude : ∀ c : Nat → Bool, c (110+i) = false → c (127-i) = false →
      c 110 = true → (∀ j < i, c (110+j) ≠ c (127-j)) → (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val+(if b then 2 else 15)*d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) → False)
    (hi : i < 8) (hiPos : 0 < i) (c : Nat → Bool)
    (hl : c (110+i) = false) (hr : c (127-i) = false)
    (earlier : ∀ j < i, c (110+j) ≠ c (127-j)) (avoid : (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val+(if b then 2 else 15)*d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b)) : False := by
  cases hz : c 110
  · have hne := earlier 0 hiPos
    change c 110 ≠ c 127 at hne
    have h127 : c 127 = true := by cases h : c 127 <;> simp_all
    let reflected (x : Nat) : Bool := c (237-x)
    have hLeft : reflected (110+i) = false := by
      simpa [reflected, show 237-(110+i) = 127-i by omega] using hr
    have hRight : reflected (127-i) = false := by
      simpa [reflected, show 237-(127-i) = 110+i by omega] using hl
    have hEarlier (j : Nat) (hj : j < i) : reflected (110+j) ≠ reflected (127-j) := by
      simpa [reflected, show 237-(110+j) = 127-j by omega,
        show 237-(127-j) = 110+j by omega] using (earlier j hj).symm
    exact exclude reflected hLeft hRight h127 hEarlier (reverseAvoid avoid)
  · exact exclude c hl hr hz earlier avoid

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2.H2 := by
  intro h1 h2 h3 h4 c i hl hr earlier avoid windows
  by_cases early : i.val < 5
  · exact h1 c i early hl hr earlier avoid windows
  have hlt := i.isLt
  rcases show i.val = 5 ∨ i.val = 6 ∨ i.val = 7 by omega with hi | hi | hi
  · exact oriented (i := 5) h2 (by decide) (by decide) c
      (by simpa only [hi] using hl) (by simpa only [hi] using hr)
      (by simpa only [hi] using earlier) avoid
  · exact oriented (i := 6) h3 (by decide) (by decide) c
      (by simpa only [hi] using hl) (by simpa only [hi] using hr)
      (by simpa only [hi] using earlier) avoid
  · exact oriented (i := 7) h4 (by decide) (by decide) c
      (by simpa only [hi] using hl) (by simpa only [hi] using hr)
      (by simpa only [hi] using earlier) avoid

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1
