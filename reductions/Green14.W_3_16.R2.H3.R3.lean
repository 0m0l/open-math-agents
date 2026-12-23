import OMAReductions.R_Green14_W_3_16_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split the search by the first agreement among the central reflection pairs.
The local red triple constraints bound that first agreement. For each window
witness it suffices to search the progression whose start comes first among
the progression and its reflection. Red first agreements at indices four
and five can be excluded using only the progression constraints.
-/

namespace OMA.R_Green14_W_3_16_R2_H3_R3

/-- The first agreement occurs before pair eight, and a red agreement
occurs before pair six. Pair zero consists of positions 110 and 127. -/
def H1 : Prop :=
  ∀ c : Nat → Bool,
    (∀ a d : Nat, 0 < d → a+2*d < 238 → ¬ ∀ t ≤ 2, c (a+t*d) = true) →
    ∃ i : Nat, i < 8 ∧ c (110+i) = c (127-i) ∧
      (∀ j < i, c (110+j) ≠ c (127-j)) ∧ (c (110+i) = true → i < 6)

/-- Exclude each possible first blue agreement. -/
def H2 : Prop :=
  ∀ (c : Nat → Bool) (i : Fin 8), c (110+i.val) = false → c (127-i.val) = false →
    (∀ j < i.val, c (110+j) ≠ c (127-j)) →
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) →
    (∀ (b : Bool) (n o : Nat), n = 233 ∨ n = 238 → o+n ≤ 238 →
      ∃ a d : Fin 238, 0 < d.val ∧ 2*a.val+(if b then 2 else 15)*d.val < n ∧
        ∀ t ≤ (if b then 2 else 15),
          c (o+(a.val+t*d.val)) = b ∨ c (o+(n-1-(a.val+t*d.val))) = b) →
    False

/-- Exclude the first four possible red agreements with the window witnesses. -/
def H3 : Prop :=
  ∀ (c : Nat → Bool) (i : Fin 4), c (110+i.val) = true → c (127-i.val) = true →
    (∀ j < i.val, c (110+j) ≠ c (127-j)) →
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) →
    (∀ (b : Bool) (n o : Nat), n = 233 ∨ n = 238 → o+n ≤ 238 →
      ∃ a d : Fin 238, 0 < d.val ∧ 2*a.val+(if b then 2 else 15)*d.val < n ∧
        ∀ t ≤ (if b then 2 else 15),
          c (o+(a.val+t*d.val)) = b ∨ c (o+(n-1-(a.val+t*d.val))) = b) →
    False

/-- Exclude red first agreements at indices four and five using only
monochromatic progression avoidance. -/
def H4 : Prop :=
  ∀ (c : Nat → Bool) (i : Fin 6), 4 ≤ i.val →
    c (110+i.val) = true → c (127-i.val) = true →
    (∀ j < i.val, c (110+j) ≠ c (127-j)) →
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) →
    False

private theorem fold_witness {p : Nat → Prop} {n m a d : Nat}
    (he : a+m*d < n)
    (hp : ∀ t ≤ m, p (a+t*d) ∨ p (n-1-(a+t*d))) :
    ∃ a', 2*a'+m*d < n ∧ ∀ t ≤ m, p (a'+t*d) ∨ p (n-1-(a'+t*d)) := by
  by_cases h : 2*a+m*d < n
  · exact ⟨a,h,hp⟩
  · let a' := n-1-(a+m*d)
    have hb : a'+(a+m*d) = n-1 := by dsimp [a']; omega
    refine ⟨a',by omega,?_⟩
    intro t ht
    have ht' := hp (m-t) (by omega)
    have hmul : (m-t)*d+t*d = m*d := by rw [← Nat.add_mul, Nat.sub_add_cancel ht]
    have hx : n-1-(a'+t*d) = a+(m-t)*d := by omega
    have hy : n-1-(a+(m-t)*d) = a'+t*d := by omega
    rw [hy] at ht'
    rw [hx]
    exact ht'.symm

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2.H3 := by
  classical
  intro hLocal hBlue hEarlyRed hLateRed c windows
  by_contra noProgression
  have noMono (b : Bool) (a d : Nat) (hd : 0 < d) (he : a+(if b then 2 else 15)*d < 238) :
      ¬ ∀ t ≤ (if b then 2 else 15), c (a+t*d) = b :=
    fun hc => noProgression ⟨b,a,d,hd,he,hc⟩
  have noFinite (b : Bool) (a d : Fin 238) := noMono b a.val d.val
  have canonical (b : Bool) (n o : Nat) (hn : n = 233 ∨ n = 238) (ho : o+n ≤ 238) :
      ∃ a d : Fin 238, 0 < d.val ∧ 2*a.val+(if b then 2 else 15)*d.val < n ∧
        ∀ t ≤ (if b then 2 else 15),
          c (o+(a.val+t*d.val)) = b ∨ c (o+(n-1-(a.val+t*d.val))) = b := by
    have whole := windows n o hn ho
    have existsRaw :
        ∃ a d : Nat, 0 < d ∧ a+(if b then 2 else 15)*d < n ∧
          ∀ t ≤ (if b then 2 else 15), c (o+(a+t*d)) = b ∨ c (o+(n-1-(a+t*d))) = b := by
      cases b
      · exact whole.2
      · exact whole.1
    obtain ⟨a,d,hd,he,hc⟩ := existsRaw
    obtain ⟨j,hj,hmono⟩ := fold_witness (p := fun x => c (o+x) = b) he hc
    have hWidth : 1 ≤ (if b then 2 else 15 : Nat) := by cases b <;> decide
    have hd' := Nat.mul_le_mul_right d hWidth
    exact ⟨⟨j,by omega⟩,⟨d,by omega⟩,hd,hj,hmono⟩
  obtain ⟨i,hi,hsame,hearlier,hred⟩ := hLocal c (noMono true)
  cases hColor : c (110+i)
  · exact hBlue c ⟨i,hi⟩ hColor (hsame.symm.trans hColor) hearlier noFinite canonical
  · by_cases hEarly : i < 4
    · exact hEarlyRed c ⟨i,hEarly⟩ hColor (hsame.symm.trans hColor) hearlier noFinite canonical
    · exact hLateRed c ⟨i,hred hColor⟩ (by change 4 ≤ i; omega) hColor
        (hsame.symm.trans hColor) hearlier noFinite

end OMA.R_Green14_W_3_16_R2_H3_R3
