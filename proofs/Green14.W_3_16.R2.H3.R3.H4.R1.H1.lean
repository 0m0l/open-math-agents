import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H4_R1_H1
private def literal (c : Nat → Bool) (l : Nat) : Prop :=
  c (l / 2) = (l % 2 == 1)

private def flip (l : Nat) : Nat := if l % 2 = 0 then l+1 else l-1

private theorem flip_false (c : Nat → Bool) {l : Nat} (h : literal c l) :
    ¬ literal c (flip l) := by
  unfold literal at h ⊢
  unfold flip
  split <;> rename_i hParity
  · rw [show (l + 1) / 2 = l / 2 by omega, show (l+1)%2 = 1 by omega, h]
    simp [hParity]
  · rw [show (l - 1) / 2 = l / 2 by omega, show (l-1)%2 = 0 by omega, h]
    simp [show l%2=1 by omega]

private def Satisfied (c : Nat → Bool) (m : Nat) : Prop :=
  ∃ l, m.testBit l = true ∧ literal c l

private def Falsified (c : Nat → Bool) (m : Nat) : Prop :=
  ∀ l, m.testBit l = true → ¬ literal c l

private inductive Valid (c : Nat → Bool) : List Nat → Prop
  | nil : Valid c []
  | cons : Satisfied c m → Valid c ms → Valid c (m :: ms)

private def remaining (clause knownFalse : Nat) : Nat := clause ^^^ (clause &&& knownFalse)

private theorem remaining_sat {c : Nat → Bool} {clause knownFalse : Nat}
    (hs : Satisfied c clause) (hf : Falsified c knownFalse) :
    Satisfied c (remaining clause knownFalse) := by
  obtain ⟨l,hl,ht⟩ := hs
  have hm : knownFalse.testBit l = false := by
    cases h : knownFalse.testBit l
    · rfl
    · exact (hf l h ht).elim
  exact ⟨l, by simp [remaining, hl, hm], ht⟩

private theorem pow_sat {c : Nat → Bool} {l : Nat}
    (h : Satisfied c (2^l)) : literal c l := by
  obtain ⟨j,hj,ht⟩ := h
  have : l = j := by simpa [Nat.testBit_two_pow] using hj
  rwa [this]

private theorem or_false {c : Nat → Bool} {m l : Nat}
    (hm : Falsified c m) (hl : ¬ literal c l) : Falsified c (m ||| (1 <<< l)) := by
  intro j hj
  simp only [Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hj
  rcases hj with hj | rfl
  · exact hm _ hj
  · exact hl

private def rup : List Nat → Nat → Bool
  | [], _ => false
  | m :: ms, knownFalse =>
    let r := remaining m knownFalse
    if r = 0 then true
    else if r = 1 <<< r.log2 then rup ms (knownFalse ||| (1 <<< flip r.log2))
    else false

private theorem rup_false {c : Nat → Bool} {ms : List Nat} (hs : Valid c ms)
    {m : Nat} (hm : Falsified c m) (hc : rup ms m = true) : False := by
  induction hs generalizing m with
  | nil => simp [rup] at hc
  | @cons cl rest hCl hRest ih =>
    have hSat := remaining_sat hCl hm
    simp only [rup] at hc
    split at hc
    · rename_i hz
      rw [hz] at hSat
      simp [Satisfied] at hSat
    · split at hc
      · rename_i hOne
        rw [Nat.one_shiftLeft] at hOne
        have hLit : literal c ((remaining cl m).log2) :=
          pow_sat (hOne ▸ hSat)
        exact ih (or_false hm (flip_false c hLit)) hc
      · contradiction

private theorem rup_sound {c : Nat → Bool} {ms : List Nat} {m : Nat} (hs : Valid c ms)
    (hc : rup ms m = true) : Satisfied c m := by
  classical
  by_contra hn
  have hFalse : Falsified c m := fun l hb hl => hn ⟨l,hb,hl⟩
  exact rup_false hs hFalse hc

private def point (x : Nat) (b : Bool) : Nat := 2*x + if b then 1 else 0

private theorem point_literal (c : Nat → Bool) (x : Nat) (b : Bool) :
    literal c (point x b) ↔ c x = b := by
  cases b <;> simp [literal, point] <;> congr 2 <;> omega

private def pack (ls : List Nat) : Nat :=
  ls.foldr (fun l m => (1 <<< l) ||| m) 0

private theorem pack_bit {ls : List Nat} {l : Nat} (hl : l ∈ ls) :
    (pack ls).testBit l = true := by
  induction ls with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.mem_cons] at hl
    change ((1 <<< x) ||| pack xs).testBit l = true
    simp only [Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true]
    rcases hl with rfl | hl
    · exact Or.inl (by simp)
    · exact Or.inr (ih hl)

private theorem pack_sat {c : Nat → Bool} {ls : List Nat} {x : Nat} {b : Bool}
    (hl : point x b ∈ ls) (hx : c x = b) : Satisfied c (pack ls) :=
  ⟨point x b, pack_bit hl, (point_literal c x b).mpr hx⟩

private def width (b : Bool) : Nat := if b then 2 else 15

private def apMask (b : Bool) (a d : Nat) : Nat :=
  pack ((List.range (width b+1)).map (fun t => point (a+t*d) (!b)))

private structure Case (c : Nat → Bool) (i w : Nat) : Prop where
  left : c (110+i) = true
  right : c (127-i) = true
  earlier : ∀ j < i, c (110+j) ≠ c (127-j)
  bits : ∀ j < i, c (110+j) = w.testBit j
  avoid : ∀ (b : Bool) (a d : Nat), 0 < d → a+width b*d < 238 →
    ¬ ∀ t ≤ width b, c (a+t*d) = b

private theorem ap_sat {c : Nat → Bool} {i w : Nat} (h : Case c i w)
    (b : Bool) (a d : Nat) (hd : 0 < d) (he : a+width b*d < 238) :
    Satisfied c (apMask b a d) := by
  classical
  obtain ⟨t,ht,hc⟩ : ∃ t ≤ width b, c (a+t*d) ≠ b := by
    by_contra! no
    exact h.avoid b a d hd he no
  have hc' : c (a+t*d) = !b := by cases b <;> cases hColor : c (a+t*d) <;> simp_all
  exact pack_sat (List.mem_map.mpr ⟨t,List.mem_range.mpr (by omega),rfl⟩) hc'

private theorem earlier_sat {c : Nat → Bool} {i w : Nat} (h : Case c i w)
    (j : Nat) (hj : j < i) (b : Bool) :
    Satisfied c (pack [point (110+j) b, point (127-j) b]) := by
  by_cases hl : c (110+j) = b
  · exact pack_sat (by simp) hl
  · have hr : c (127-j) = b := by
      have hne := h.earlier j hj
      cases b <;> cases hL : c (110+j) <;> cases hR : c (127-j) <;> simp_all
    exact pack_sat (by simp) hr

private theorem left_sat {c : Nat → Bool} {i w : Nat} (h : Case c i w) :
    Satisfied c (pack [point (110+i) true]) :=
  pack_sat (by simp) h.left

private theorem right_sat {c : Nat → Bool} {i w : Nat} (h : Case c i w) :
    Satisfied c (pack [point (127-i) true]) :=
  pack_sat (by simp) h.right

private theorem word_sat {c : Nat → Bool} {i w : Nat} (h : Case c i w)
    (j : Nat) (hj : j < i) : Satisfied c (pack [point (110+j) (w.testBit j)]) :=
  pack_sat (by simp) (h.bits j hj)

namespace Cube4_1

variable {c : Nat → Bool} (h : Case c 4 1)
include h

private theorem p125 : Satisfied c 0x1500000000000000000000000000000000000000000000000000000000000000 := ap_sat h true 124 1 (by decide) (by decide)

private theorem p15815 : Satisfied c 0x2000000080000000000000000000000000000000000000000000000000000000 := earlier_sat h 1 (by decide) true

private theorem p15817 : Satisfied c 0x800000200000000000000000000000000000000000000000000000000000000 := earlier_sat h 2 (by decide) true

private theorem p15819 : Satisfied c 0x200000800000000000000000000000000000000000000000000000000000000 := earlier_sat h 3 (by decide) true

private theorem p15824 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000 := word_sat h 1 (by decide)

private theorem p15825 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000 := word_sat h 2 (by decide)

private theorem p15826 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000 := word_sat h 3 (by decide)

private theorem p15834 : Satisfied c 0x2000000000000000000000000000000000000000000000000000000000000000 := by
  exact rup_sound (.cons (p15824 h) (.cons (p15815 h) .nil)) (by decide +kernel)

private theorem p15835 : Satisfied c 0x800000000000000000000000000000000000000000000000000000000000000 := by
  exact rup_sound (.cons (p15825 h) (.cons (p15817 h) .nil)) (by decide +kernel)

private theorem p15836 : Satisfied c 0x200000000000000000000000000000000000000000000000000000000000000 := by
  exact rup_sound (.cons (p15826 h) (.cons (p15819 h) .nil)) (by decide +kernel)

private theorem p15843 : Satisfied c 0x0 := by
  exact rup_sound (.cons (p15836 h) (.cons (p15835 h) (.cons (p15834 h) (.cons (p125 h) .nil)))) (by decide +kernel)

theorem eliminated : False := by
  simpa [Satisfied] using p15843 h

end Cube4_1

namespace Cube4_3

variable {c : Nat → Bool} (h : Case c 4 3)
include h

private theorem p124 : Satisfied c 0x540000000000000000000000000000000000000000000000000000000000000 := ap_sat h true 123 1 (by decide) (by decide)

private theorem p15817 : Satisfied c 0x800000200000000000000000000000000000000000000000000000000000000 := earlier_sat h 2 (by decide) true

private theorem p15819 : Satisfied c 0x200000800000000000000000000000000000000000000000000000000000000 := earlier_sat h 3 (by decide) true

private theorem p15822 : Satisfied c 0x80000000000000000000000000000000000000000000000000000000000000 := right_sat h

private theorem p15825 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000 := word_sat h 2 (by decide)

private theorem p15826 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000 := word_sat h 3 (by decide)

private theorem p15840 : Satisfied c 0x800000000000000000000000000000000000000000000000000000000000000 := by
  exact rup_sound (.cons (p15825 h) (.cons (p15817 h) .nil)) (by decide +kernel)

private theorem p15841 : Satisfied c 0x200000000000000000000000000000000000000000000000000000000000000 := by
  exact rup_sound (.cons (p15826 h) (.cons (p15819 h) .nil)) (by decide +kernel)

private theorem p15845 : Satisfied c 0x0 := by
  exact rup_sound (.cons (p15841 h) (.cons (p15840 h) (.cons (p15822 h) (.cons (p124 h) .nil)))) (by decide +kernel)

theorem eliminated : False := by
  simpa [Satisfied] using p15845 h

end Cube4_3

namespace Cube4_5

variable {c : Nat → Bool} (h : Case c 4 5)
include h

private theorem p347 : Satisfied c 0x1110000000000000000000000000000000000000000000000000000000 := ap_sat h true 110 2 (by decide) (by decide)

private theorem p15821 : Satisfied c 0x2000000000000000000000000000000000000000000000000000000000 := left_sat h

private theorem p15823 : Satisfied c 0x20000000000000000000000000000000000000000000000000000000 := word_sat h 0 (by decide)

private theorem p15825 : Satisfied c 0x200000000000000000000000000000000000000000000000000000000 := word_sat h 2 (by decide)

private theorem p15830 : Satisfied c 0x0 := by
  exact rup_sound (.cons (p15823 h) (.cons (p15825 h) (.cons (p15821 h) (.cons (p347 h) .nil)))) (by decide +kernel)

theorem eliminated : False := by
  simpa [Satisfied] using p15830 h

end Cube4_5

namespace Cube4_7

variable {c : Nat → Bool} (h : Case c 4 7)
include h

private theorem p111 : Satisfied c 0x150000000000000000000000000000000000000000000000000000000 := ap_sat h true 110 1 (by decide) (by decide)

private theorem p15823 : Satisfied c 0x20000000000000000000000000000000000000000000000000000000 := word_sat h 0 (by decide)

private theorem p15824 : Satisfied c 0x80000000000000000000000000000000000000000000000000000000 := word_sat h 1 (by decide)

private theorem p15825 : Satisfied c 0x200000000000000000000000000000000000000000000000000000000 := word_sat h 2 (by decide)

private theorem p15830 : Satisfied c 0x0 := by
  exact rup_sound (.cons (p15823 h) (.cons (p15824 h) (.cons (p15825 h) (.cons (p111 h) .nil)))) (by decide +kernel)

theorem eliminated : False := by
  simpa [Satisfied] using p15830 h

end Cube4_7

namespace Cube4_13

variable {c : Nat → Bool} (h : Case c 4 13)
include h

private theorem p347 : Satisfied c 0x1110000000000000000000000000000000000000000000000000000000 := ap_sat h true 110 2 (by decide) (by decide)

private theorem p15821 : Satisfied c 0x2000000000000000000000000000000000000000000000000000000000 := left_sat h

private theorem p15823 : Satisfied c 0x20000000000000000000000000000000000000000000000000000000 := word_sat h 0 (by decide)

private theorem p15825 : Satisfied c 0x200000000000000000000000000000000000000000000000000000000 := word_sat h 2 (by decide)

private theorem p15830 : Satisfied c 0x0 := by
  exact rup_sound (.cons (p15823 h) (.cons (p15825 h) (.cons (p15821 h) (.cons (p347 h) .nil)))) (by decide +kernel)

theorem eliminated : False := by
  simpa [Satisfied] using p15830 h

end Cube4_13

namespace Cube4_15

variable {c : Nat → Bool} (h : Case c 4 15)
include h

private theorem p111 : Satisfied c 0x150000000000000000000000000000000000000000000000000000000 := ap_sat h true 110 1 (by decide) (by decide)

private theorem p15823 : Satisfied c 0x20000000000000000000000000000000000000000000000000000000 := word_sat h 0 (by decide)

private theorem p15824 : Satisfied c 0x80000000000000000000000000000000000000000000000000000000 := word_sat h 1 (by decide)

private theorem p15825 : Satisfied c 0x200000000000000000000000000000000000000000000000000000000 := word_sat h 2 (by decide)

private theorem p15830 : Satisfied c 0x0 := by
  exact rup_sound (.cons (p15823 h) (.cons (p15824 h) (.cons (p15825 h) (.cons (p111 h) .nil)))) (by decide +kernel)

theorem eliminated : False := by
  simpa [Satisfied] using p15830 h

end Cube4_15

namespace Cube5_1

variable {c : Nat → Bool} (h : Case c 5 1)
include h

private theorem p359 : Satisfied c 0x1110000000000000000000000000000000000000000000000000000000000000 := ap_sat h true 122 2 (by decide) (by decide)

private theorem p15815 : Satisfied c 0x2000000080000000000000000000000000000000000000000000000000000000 := earlier_sat h 1 (by decide) true

private theorem p15819 : Satisfied c 0x200000800000000000000000000000000000000000000000000000000000000 := earlier_sat h 3 (by decide) true

private theorem p15824 : Satisfied c 0x20000000000000000000000000000000000000000000000000000000000000 := right_sat h

private theorem p15826 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000 := word_sat h 1 (by decide)

private theorem p15828 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000 := word_sat h 3 (by decide)

private theorem p15838 : Satisfied c 0x2000000000000000000000000000000000000000000000000000000000000000 := by
  exact rup_sound (.cons (p15826 h) (.cons (p15815 h) .nil)) (by decide +kernel)

private theorem p15840 : Satisfied c 0x200000000000000000000000000000000000000000000000000000000000000 := by
  exact rup_sound (.cons (p15828 h) (.cons (p15819 h) .nil)) (by decide +kernel)

private theorem p15846 : Satisfied c 0x0 := by
  exact rup_sound (.cons (p15840 h) (.cons (p15838 h) (.cons (p15824 h) (.cons (p359 h) .nil)))) (by decide +kernel)

theorem eliminated : False := by
  simpa [Satisfied] using p15846 h

end Cube5_1

namespace Cube5_3

variable {c : Nat → Bool} (h : Case c 5 3)
include h

private theorem p124 : Satisfied c 0x540000000000000000000000000000000000000000000000000000000000000 := ap_sat h true 123 1 (by decide) (by decide)

private theorem p15817 : Satisfied c 0x800000200000000000000000000000000000000000000000000000000000000 := earlier_sat h 2 (by decide) true

private theorem p15819 : Satisfied c 0x200000800000000000000000000000000000000000000000000000000000000 := earlier_sat h 3 (by decide) true

private theorem p15821 : Satisfied c 0x80002000000000000000000000000000000000000000000000000000000000 := earlier_sat h 4 (by decide) true

private theorem p15827 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000 := word_sat h 2 (by decide)

private theorem p15828 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000 := word_sat h 3 (by decide)

private theorem p15829 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000 := word_sat h 4 (by decide)

private theorem p15844 : Satisfied c 0x800000000000000000000000000000000000000000000000000000000000000 := by
  exact rup_sound (.cons (p15827 h) (.cons (p15817 h) .nil)) (by decide +kernel)

private theorem p15845 : Satisfied c 0x200000000000000000000000000000000000000000000000000000000000000 := by
  exact rup_sound (.cons (p15828 h) (.cons (p15819 h) .nil)) (by decide +kernel)

private theorem p15846 : Satisfied c 0x80000000000000000000000000000000000000000000000000000000000000 := by
  exact rup_sound (.cons (p15829 h) (.cons (p15821 h) .nil)) (by decide +kernel)

private theorem p15854 : Satisfied c 0x0 := by
  exact rup_sound (.cons (p15846 h) (.cons (p15845 h) (.cons (p15844 h) (.cons (p124 h) .nil)))) (by decide +kernel)

theorem eliminated : False := by
  simpa [Satisfied] using p15854 h

end Cube5_3

namespace Cube5_5

variable {c : Nat → Bool} (h : Case c 5 5)
include h

private theorem p359 : Satisfied c 0x1110000000000000000000000000000000000000000000000000000000000000 := ap_sat h true 122 2 (by decide) (by decide)

private theorem p15815 : Satisfied c 0x2000000080000000000000000000000000000000000000000000000000000000 := earlier_sat h 1 (by decide) true

private theorem p15819 : Satisfied c 0x200000800000000000000000000000000000000000000000000000000000000 := earlier_sat h 3 (by decide) true

private theorem p15824 : Satisfied c 0x20000000000000000000000000000000000000000000000000000000000000 := right_sat h

private theorem p15826 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000 := word_sat h 1 (by decide)

private theorem p15828 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000 := word_sat h 3 (by decide)

private theorem p15838 : Satisfied c 0x2000000000000000000000000000000000000000000000000000000000000000 := by
  exact rup_sound (.cons (p15826 h) (.cons (p15815 h) .nil)) (by decide +kernel)

private theorem p15846 : Satisfied c 0x200000000000000000000000000000000000000000000000000000000000000 := by
  exact rup_sound (.cons (p15828 h) (.cons (p15819 h) .nil)) (by decide +kernel)

private theorem p15853 : Satisfied c 0x0 := by
  exact rup_sound (.cons (p15846 h) (.cons (p15838 h) (.cons (p15824 h) (.cons (p359 h) .nil)))) (by decide +kernel)

theorem eliminated : False := by
  simpa [Satisfied] using p15853 h

end Cube5_5

namespace Cube5_7

variable {c : Nat → Bool} (h : Case c 5 7)
include h

private theorem p111 : Satisfied c 0x150000000000000000000000000000000000000000000000000000000 := ap_sat h true 110 1 (by decide) (by decide)

private theorem p15825 : Satisfied c 0x20000000000000000000000000000000000000000000000000000000 := word_sat h 0 (by decide)

private theorem p15826 : Satisfied c 0x80000000000000000000000000000000000000000000000000000000 := word_sat h 1 (by decide)

private theorem p15827 : Satisfied c 0x200000000000000000000000000000000000000000000000000000000 := word_sat h 2 (by decide)

private theorem p15833 : Satisfied c 0x0 := by
  exact rup_sound (.cons (p15825 h) (.cons (p15826 h) (.cons (p15827 h) (.cons (p111 h) .nil)))) (by decide +kernel)

theorem eliminated : False := by
  simpa [Satisfied] using p15833 h

end Cube5_7

namespace Cube5_11

variable {c : Nat → Bool} (h : Case c 5 11)
include h

private theorem p348 : Satisfied c 0x4440000000000000000000000000000000000000000000000000000000 := ap_sat h true 111 2 (by decide) (by decide)

private theorem p15823 : Satisfied c 0x8000000000000000000000000000000000000000000000000000000000 := left_sat h

private theorem p15826 : Satisfied c 0x80000000000000000000000000000000000000000000000000000000 := word_sat h 1 (by decide)

private theorem p15828 : Satisfied c 0x800000000000000000000000000000000000000000000000000000000 := word_sat h 3 (by decide)

private theorem p15840 : Satisfied c 0x0 := by
  exact rup_sound (.cons (p15826 h) (.cons (p15828 h) (.cons (p15823 h) (.cons (p348 h) .nil)))) (by decide +kernel)

theorem eliminated : False := by
  simpa [Satisfied] using p15840 h

end Cube5_11

namespace Cube5_15

variable {c : Nat → Bool} (h : Case c 5 15)
include h

private theorem p111 : Satisfied c 0x150000000000000000000000000000000000000000000000000000000 := ap_sat h true 110 1 (by decide) (by decide)

private theorem p15825 : Satisfied c 0x20000000000000000000000000000000000000000000000000000000 := word_sat h 0 (by decide)

private theorem p15826 : Satisfied c 0x80000000000000000000000000000000000000000000000000000000 := word_sat h 1 (by decide)

private theorem p15827 : Satisfied c 0x200000000000000000000000000000000000000000000000000000000 := word_sat h 2 (by decide)

private theorem p15833 : Satisfied c 0x0 := by
  exact rup_sound (.cons (p15825 h) (.cons (p15826 h) (.cons (p15827 h) (.cons (p111 h) .nil)))) (by decide +kernel)

theorem eliminated : False := by
  simpa [Satisfied] using p15833 h

end Cube5_15

namespace Cube5_17

variable {c : Nat → Bool} (h : Case c 5 17)
include h

private theorem p359 : Satisfied c 0x1110000000000000000000000000000000000000000000000000000000000000 := ap_sat h true 122 2 (by decide) (by decide)

private theorem p15815 : Satisfied c 0x2000000080000000000000000000000000000000000000000000000000000000 := earlier_sat h 1 (by decide) true

private theorem p15819 : Satisfied c 0x200000800000000000000000000000000000000000000000000000000000000 := earlier_sat h 3 (by decide) true

private theorem p15824 : Satisfied c 0x20000000000000000000000000000000000000000000000000000000000000 := right_sat h

private theorem p15826 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000 := word_sat h 1 (by decide)

private theorem p15828 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000 := word_sat h 3 (by decide)

private theorem p15839 : Satisfied c 0x2000000000000000000000000000000000000000000000000000000000000000 := by
  exact rup_sound (.cons (p15826 h) (.cons (p15815 h) .nil)) (by decide +kernel)

private theorem p15841 : Satisfied c 0x200000000000000000000000000000000000000000000000000000000000000 := by
  exact rup_sound (.cons (p15828 h) (.cons (p15819 h) .nil)) (by decide +kernel)

private theorem p15852 : Satisfied c 0x0 := by
  exact rup_sound (.cons (p15841 h) (.cons (p15839 h) (.cons (p15824 h) (.cons (p359 h) .nil)))) (by decide +kernel)

theorem eliminated : False := by
  simpa [Satisfied] using p15852 h

end Cube5_17

namespace Cube5_21

variable {c : Nat → Bool} (h : Case c 5 21)
include h

private theorem p347 : Satisfied c 0x1110000000000000000000000000000000000000000000000000000000 := ap_sat h true 110 2 (by decide) (by decide)

private theorem p15825 : Satisfied c 0x20000000000000000000000000000000000000000000000000000000 := word_sat h 0 (by decide)

private theorem p15827 : Satisfied c 0x200000000000000000000000000000000000000000000000000000000 := word_sat h 2 (by decide)

private theorem p15829 : Satisfied c 0x2000000000000000000000000000000000000000000000000000000000 := word_sat h 4 (by decide)

private theorem p15832 : Satisfied c 0x0 := by
  exact rup_sound (.cons (p15825 h) (.cons (p15827 h) (.cons (p15829 h) (.cons (p347 h) .nil)))) (by decide +kernel)

theorem eliminated : False := by
  simpa [Satisfied] using p15832 h

end Cube5_21

namespace Cube5_23

variable {c : Nat → Bool} (h : Case c 5 23)
include h

private theorem p111 : Satisfied c 0x150000000000000000000000000000000000000000000000000000000 := ap_sat h true 110 1 (by decide) (by decide)

private theorem p15825 : Satisfied c 0x20000000000000000000000000000000000000000000000000000000 := word_sat h 0 (by decide)

private theorem p15826 : Satisfied c 0x80000000000000000000000000000000000000000000000000000000 := word_sat h 1 (by decide)

private theorem p15827 : Satisfied c 0x200000000000000000000000000000000000000000000000000000000 := word_sat h 2 (by decide)

private theorem p15833 : Satisfied c 0x0 := by
  exact rup_sound (.cons (p15825 h) (.cons (p15826 h) (.cons (p15827 h) (.cons (p111 h) .nil)))) (by decide +kernel)

theorem eliminated : False := by
  simpa [Satisfied] using p15833 h

end Cube5_23

namespace Cube5_25

variable {c : Nat → Bool} (h : Case c 5 25)
include h

private theorem p114 : Satisfied c 0x5400000000000000000000000000000000000000000000000000000000 := ap_sat h true 113 1 (by decide) (by decide)

private theorem p15823 : Satisfied c 0x8000000000000000000000000000000000000000000000000000000000 := left_sat h

private theorem p15828 : Satisfied c 0x800000000000000000000000000000000000000000000000000000000 := word_sat h 3 (by decide)

private theorem p15829 : Satisfied c 0x2000000000000000000000000000000000000000000000000000000000 := word_sat h 4 (by decide)

private theorem p15842 : Satisfied c 0x0 := by
  exact rup_sound (.cons (p15828 h) (.cons (p15829 h) (.cons (p15823 h) (.cons (p114 h) .nil)))) (by decide +kernel)

theorem eliminated : False := by
  simpa [Satisfied] using p15842 h

end Cube5_25

namespace Cube5_27

variable {c : Nat → Bool} (h : Case c 5 27)
include h

private theorem p348 : Satisfied c 0x4440000000000000000000000000000000000000000000000000000000 := ap_sat h true 111 2 (by decide) (by decide)

private theorem p15823 : Satisfied c 0x8000000000000000000000000000000000000000000000000000000000 := left_sat h

private theorem p15826 : Satisfied c 0x80000000000000000000000000000000000000000000000000000000 := word_sat h 1 (by decide)

private theorem p15828 : Satisfied c 0x800000000000000000000000000000000000000000000000000000000 := word_sat h 3 (by decide)

private theorem p15841 : Satisfied c 0x0 := by
  exact rup_sound (.cons (p15826 h) (.cons (p15828 h) (.cons (p15823 h) (.cons (p348 h) .nil)))) (by decide +kernel)

theorem eliminated : False := by
  simpa [Satisfied] using p15841 h

end Cube5_27

namespace Cube5_29

variable {c : Nat → Bool} (h : Case c 5 29)
include h

private theorem p347 : Satisfied c 0x1110000000000000000000000000000000000000000000000000000000 := ap_sat h true 110 2 (by decide) (by decide)

private theorem p15825 : Satisfied c 0x20000000000000000000000000000000000000000000000000000000 := word_sat h 0 (by decide)

private theorem p15827 : Satisfied c 0x200000000000000000000000000000000000000000000000000000000 := word_sat h 2 (by decide)

private theorem p15829 : Satisfied c 0x2000000000000000000000000000000000000000000000000000000000 := word_sat h 4 (by decide)

private theorem p15832 : Satisfied c 0x0 := by
  exact rup_sound (.cons (p15825 h) (.cons (p15827 h) (.cons (p15829 h) (.cons (p347 h) .nil)))) (by decide +kernel)

theorem eliminated : False := by
  simpa [Satisfied] using p15832 h

end Cube5_29

namespace Cube5_31

variable {c : Nat → Bool} (h : Case c 5 31)
include h

private theorem p111 : Satisfied c 0x150000000000000000000000000000000000000000000000000000000 := ap_sat h true 110 1 (by decide) (by decide)

private theorem p15825 : Satisfied c 0x20000000000000000000000000000000000000000000000000000000 := word_sat h 0 (by decide)

private theorem p15826 : Satisfied c 0x80000000000000000000000000000000000000000000000000000000 := word_sat h 1 (by decide)

private theorem p15827 : Satisfied c 0x200000000000000000000000000000000000000000000000000000000 := word_sat h 2 (by decide)

private theorem p15833 : Satisfied c 0x0 := by
  exact rup_sound (.cons (p15825 h) (.cons (p15826 h) (.cons (p15827 h) (.cons (p111 h) .nil)))) (by decide +kernel)

theorem eliminated : False := by
  simpa [Satisfied] using p15833 h

end Cube5_31


theorem small : OMA.R_Green14_W_3_16_R2_H3_R3_H4_R1.H1 := by
  intro c i w hGroup hl hr hne bits noMono
  have hCase : Case c i.val w := by
    refine ⟨hl, hr, hne, bits, ?_⟩
    intro b a d hd he
    have hw : 1 ≤ width b := by cases b <;> decide
    have hD := Nat.mul_le_mul_right d hw
    exact noMono b ⟨a, by omega⟩ ⟨d, by omega⟩ hd he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hGroup
  rcases hGroup with ⟨hi, hw⟩ | ⟨hi, hw⟩
  · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | hFalse
    · exact Cube4_1.eliminated (hi ▸ hCase)
    · exact Cube4_3.eliminated (hi ▸ hCase)
    · exact Cube4_5.eliminated (hi ▸ hCase)
    · exact Cube4_7.eliminated (hi ▸ hCase)
    · exact Cube4_13.eliminated (hi ▸ hCase)
    · exact Cube4_15.eliminated (hi ▸ hCase)
    · exact hFalse.elim
  · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hFalse
    · exact Cube5_1.eliminated (hi ▸ hCase)
    · exact Cube5_3.eliminated (hi ▸ hCase)
    · exact Cube5_5.eliminated (hi ▸ hCase)
    · exact Cube5_7.eliminated (hi ▸ hCase)
    · exact Cube5_11.eliminated (hi ▸ hCase)
    · exact Cube5_15.eliminated (hi ▸ hCase)
    · exact Cube5_17.eliminated (hi ▸ hCase)
    · exact Cube5_21.eliminated (hi ▸ hCase)
    · exact Cube5_23.eliminated (hi ▸ hCase)
    · exact Cube5_25.eliminated (hi ▸ hCase)
    · exact Cube5_27.eliminated (hi ▸ hCase)
    · exact Cube5_29.eliminated (hi ▸ hCase)
    · exact Cube5_31.eliminated (hi ▸ hCase)
    · exact hFalse.elim

end OMA.P_Green14_W_3_16_R2_H3_R3_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H4_R1_H1.small

