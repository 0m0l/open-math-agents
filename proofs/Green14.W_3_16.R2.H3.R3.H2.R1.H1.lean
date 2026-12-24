import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1
import Mathlib

/-!
Replay trimmed unit propagation traces for the excluded color words.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H1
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
  left : c (110+i) = false
  right : c (127-i) = false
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
    Satisfied c (pack [point (110+i) false]) :=
  pack_sat (by simp) h.left

private theorem right_sat {c : Nat → Bool} {i w : Nat} (h : Case c i w) :
    Satisfied c (pack [point (127-i) false]) :=
  pack_sat (by simp) h.right

private theorem word_sat {c : Nat → Bool} {i w : Nat} (h : Case c i w)
    (j : Nat) (hj : j < i) : Satisfied c (pack [point (110+j) (w.testBit j)]) :=
  pack_sat (by simp) (h.bits j hj)

open OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1

private def survivors : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 1]
  | 2 => [0, 1, 2, 3]
  | 3 => [1, 2, 3, 4, 5, 6]
  | 4 => [2, 3, 4, 5, 6, 9, 10, 11, 12, 13]
  | 5 => [4, 5, 6, 9, 11, 12, 13, 18, 19, 20, 22, 25, 26, 27]
  | 6 => [9, 11, 12, 13, 18, 19, 22, 25, 26, 27, 36, 37, 38, 41, 44, 45, 50, 51, 52, 54]
  | 7 => [19, 25, 26, 27, 37, 45, 51, 76, 82, 90, 100, 101, 102, 108]
  | _ => []

private inductive Reason
  | left | right
  | earlier (j : Nat) (b : Bool)
  | word (j : Nat)
  | ap (b : Bool) (a d : Nat)

private def Reason.valid (i : Nat) : Reason → Bool
  | .left | .right => true
  | .earlier j _ | .word j => decide (j < i)
  | .ap b a d => decide (0 < d ∧ a+width b*d < 238)

private def Reason.mask (i w : Nat) : Reason → Nat
  | .left => pack [point (110+i) false]
  | .right => pack [point (127-i) false]
  | .earlier j b => pack [point (110+j) b, point (127-j) b]
  | .word j => pack [point (110+j) (w.testBit j)]
  | .ap b a d => apMask b a d

private theorem Reason.sound {i w : Nat} {c : Nat → Bool} (h : Case c i w)
    (r : Reason) (hr : r.valid i = true) : Satisfied c (r.mask i w) := by
  cases r with
  | left => exact left_sat h
  | right => exact right_sat h
  | earlier j b => exact earlier_sat h j (of_decide_eq_true hr) b
  | word j => exact word_sat h j (of_decide_eq_true hr)
  | ap b a d =>
    have hd : 0 < d ∧ a+width b*d < 238 := of_decide_eq_true hr
    exact ap_sat h b a d hd.1 hd.2

private theorem traceSound {i w : Nat} {c : Nat → Bool} (h : Case c i w)
    (rs : List Reason) (hr : rs.all (Reason.valid i) = true) :
    Valid c (rs.map (Reason.mask i w)) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hr
    exact .cons (r.sound h hr.1) (ih hr.2)

private def trace (i w : Nat) : List Reason :=
  match i, w with
  | 3, 0 => [.word 0, .word 1, .word 2, .earlier 0 true, .earlier 1 true, .earlier 2 true, .ap true 125 1]
  | 3, 7 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 4, 0 => [.word 1, .word 2, .word 3, .earlier 1 true, .earlier 2 true, .earlier 3 true, .ap true 124 1]
  | 4, 1 => [.word 1, .word 2, .word 3, .earlier 1 true, .earlier 2 true, .earlier 3 true, .ap true 124 1]
  | 4, 7 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 4, 8 => [.word 0, .word 1, .word 2, .earlier 0 true, .earlier 1 true, .earlier 2 true, .ap true 125 1]
  | 4, 14 => [.word 1, .word 2, .word 3, .ap true 111 1]
  | 4, 15 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 5, 0 => [.word 2, .word 3, .word 4, .earlier 2 true, .earlier 3 true, .earlier 4 true, .ap true 123 1]
  | 5, 1 => [.word 2, .word 3, .word 4, .earlier 2 true, .earlier 3 true, .earlier 4 true, .ap true 123 1]
  | 5, 2 => [.word 2, .word 3, .word 4, .earlier 2 true, .earlier 3 true, .earlier 4 true, .ap true 123 1]
  | 5, 3 => [.word 2, .word 3, .word 4, .earlier 2 true, .earlier 3 true, .earlier 4 true, .ap true 123 1]
  | 5, 7 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 5, 8 => [.word 0, .word 1, .word 2, .earlier 0 true, .earlier 1 true, .earlier 2 true, .ap true 125 1]
  | 5, 10 => [.word 0, .word 2, .word 4, .earlier 0 true, .earlier 2 true, .earlier 4 true, .ap true 123 2]
  | 5, 14 => [.word 1, .word 2, .word 3, .ap true 111 1]
  | 5, 15 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 5, 16 => [.word 1, .word 2, .word 3, .earlier 1 true, .earlier 2 true, .earlier 3 true, .ap true 124 1]
  | 5, 17 => [.word 1, .word 2, .word 3, .earlier 1 true, .earlier 2 true, .earlier 3 true, .ap true 124 1]
  | 5, 21 => [.word 0, .word 2, .word 4, .ap true 110 2]
  | 5, 23 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 5, 24 => [.word 0, .word 1, .word 2, .earlier 0 true, .earlier 1 true, .earlier 2 true, .ap true 125 1]
  | 5, 28 => [.word 2, .word 3, .word 4, .ap true 112 1]
  | 5, 29 => [.word 2, .word 3, .word 4, .ap true 112 1]
  | 5, 30 => [.word 1, .word 2, .word 3, .ap true 111 1]
  | 5, 31 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 6, 0 => [.word 3, .word 4, .word 5, .earlier 3 true, .earlier 4 true, .earlier 5 true, .ap true 122 1]
  | 6, 1 => [.word 3, .word 4, .word 5, .earlier 3 true, .earlier 4 true, .earlier 5 true, .ap true 122 1]
  | 6, 2 => [.word 3, .word 4, .word 5, .earlier 3 true, .earlier 4 true, .earlier 5 true, .ap true 122 1]
  | 6, 3 => [.word 3, .word 4, .word 5, .earlier 3 true, .earlier 4 true, .earlier 5 true, .ap true 122 1]
  | 6, 4 => [.word 3, .word 4, .word 5, .earlier 3 true, .earlier 4 true, .earlier 5 true, .ap true 122 1]
  | 6, 5 => [.word 3, .word 4, .word 5, .earlier 3 true, .earlier 4 true, .earlier 5 true, .ap true 122 1]
  | 6, 6 => [.word 3, .word 4, .word 5, .earlier 3 true, .earlier 4 true, .earlier 5 true, .ap true 122 1]
  | 6, 7 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 6, 8 => [.word 0, .word 1, .word 2, .earlier 0 true, .earlier 1 true, .earlier 2 true, .ap true 125 1]
  | 6, 10 => [.word 0, .word 2, .word 4, .earlier 0 true, .earlier 2 true, .earlier 4 true, .ap true 123 2]
  | 6, 14 => [.word 1, .word 2, .word 3, .ap true 111 1]
  | 6, 15 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 6, 16 => [.word 1, .word 2, .word 3, .earlier 1 true, .earlier 2 true, .earlier 3 true, .ap true 124 1]
  | 6, 17 => [.word 1, .word 2, .word 3, .earlier 1 true, .earlier 2 true, .earlier 3 true, .ap true 124 1]
  | 6, 20 => [.word 1, .word 3, .word 5, .earlier 1 true, .earlier 3 true, .earlier 5 true, .ap true 122 2]
  | 6, 21 => [.word 0, .word 2, .word 4, .ap true 110 2]
  | 6, 23 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 6, 24 => [.word 0, .word 1, .word 2, .earlier 0 true, .earlier 1 true, .earlier 2 true, .ap true 125 1]
  | 6, 28 => [.word 2, .word 3, .word 4, .ap true 112 1]
  | 6, 29 => [.word 2, .word 3, .word 4, .ap true 112 1]
  | 6, 30 => [.word 1, .word 2, .word 3, .ap true 111 1]
  | 6, 31 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 6, 32 => [.word 2, .word 3, .word 4, .earlier 2 true, .earlier 3 true, .earlier 4 true, .ap true 123 1]
  | 6, 33 => [.word 2, .word 3, .word 4, .earlier 2 true, .earlier 3 true, .earlier 4 true, .ap true 123 1]
  | 6, 34 => [.word 2, .word 3, .word 4, .earlier 2 true, .earlier 3 true, .earlier 4 true, .ap true 123 1]
  | 6, 35 => [.word 2, .word 3, .word 4, .earlier 2 true, .earlier 3 true, .earlier 4 true, .ap true 123 1]
  | 6, 39 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 6, 40 => [.word 0, .word 1, .word 2, .earlier 0 true, .earlier 1 true, .earlier 2 true, .ap true 125 1]
  | 6, 42 => [.word 1, .word 3, .word 5, .ap true 111 2]
  | 6, 43 => [.word 1, .word 3, .word 5, .ap true 111 2]
  | 6, 46 => [.word 1, .word 2, .word 3, .ap true 111 1]
  | 6, 47 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 6, 48 => [.word 1, .word 2, .word 3, .earlier 1 true, .earlier 2 true, .earlier 3 true, .ap true 124 1]
  | 6, 49 => [.word 1, .word 2, .word 3, .earlier 1 true, .earlier 2 true, .earlier 3 true, .ap true 124 1]
  | 6, 53 => [.word 0, .word 2, .word 4, .ap true 110 2]
  | 6, 55 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 6, 56 => [.word 3, .word 4, .word 5, .ap true 113 1]
  | 6, 57 => [.word 3, .word 4, .word 5, .ap true 113 1]
  | 6, 58 => [.word 3, .word 4, .word 5, .ap true 113 1]
  | 6, 59 => [.word 3, .word 4, .word 5, .ap true 113 1]
  | 6, 60 => [.word 2, .word 3, .word 4, .ap true 112 1]
  | 6, 61 => [.word 2, .word 3, .word 4, .ap true 112 1]
  | 6, 62 => [.word 1, .word 2, .word 3, .ap true 111 1]
  | 6, 63 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 7, 0 => [.word 4, .word 5, .word 6, .earlier 4 true, .earlier 5 true, .earlier 6 true, .ap true 121 1]
  | 7, 1 => [.word 4, .word 5, .word 6, .earlier 4 true, .earlier 5 true, .earlier 6 true, .ap true 121 1]
  | 7, 2 => [.word 4, .word 5, .word 6, .earlier 4 true, .earlier 5 true, .earlier 6 true, .ap true 121 1]
  | 7, 3 => [.word 4, .word 5, .word 6, .earlier 4 true, .earlier 5 true, .earlier 6 true, .ap true 121 1]
  | 7, 4 => [.word 4, .word 5, .word 6, .earlier 4 true, .earlier 5 true, .earlier 6 true, .ap true 121 1]
  | 7, 5 => [.word 4, .word 5, .word 6, .earlier 4 true, .earlier 5 true, .earlier 6 true, .ap true 121 1]
  | 7, 6 => [.word 4, .word 5, .word 6, .earlier 4 true, .earlier 5 true, .earlier 6 true, .ap true 121 1]
  | 7, 7 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 7, 8 => [.word 4, .word 5, .word 6, .earlier 4 true, .earlier 5 true, .earlier 6 true, .ap true 121 1]
  | 7, 9 => [.word 4, .word 5, .word 6, .earlier 4 true, .earlier 5 true, .earlier 6 true, .ap true 121 1]
  | 7, 10 => [.word 4, .word 5, .word 6, .earlier 4 true, .earlier 5 true, .earlier 6 true, .ap true 121 1]
  | 7, 11 => [.word 4, .word 5, .word 6, .earlier 4 true, .earlier 5 true, .earlier 6 true, .ap true 121 1]
  | 7, 12 => [.word 4, .word 5, .word 6, .earlier 4 true, .earlier 5 true, .earlier 6 true, .ap true 121 1]
  | 7, 13 => [.word 4, .word 5, .word 6, .earlier 4 true, .earlier 5 true, .earlier 6 true, .ap true 121 1]
  | 7, 14 => [.word 1, .word 2, .word 3, .ap true 111 1]
  | 7, 15 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 7, 16 => [.word 1, .word 2, .word 3, .earlier 1 true, .earlier 2 true, .earlier 3 true, .ap true 124 1]
  | 7, 17 => [.word 1, .word 2, .word 3, .earlier 1 true, .earlier 2 true, .earlier 3 true, .ap true 124 1]
  | 7, 18 => [.word 0, .word 3, .word 6, .earlier 0 true, .earlier 3 true, .earlier 6 true, .ap true 121 3]
  | 7, 20 => [.word 1, .word 3, .word 5, .earlier 1 true, .earlier 3 true, .earlier 5 true, .ap true 122 2]
  | 7, 21 => [.word 0, .word 2, .word 4, .ap true 110 2]
  | 7, 22 => [.word 0, .word 3, .word 6, .earlier 0 true, .earlier 3 true, .earlier 6 true, .ap true 121 3]
  | 7, 23 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 7, 24 => [.word 0, .word 1, .word 2, .earlier 0 true, .earlier 1 true, .earlier 2 true, .ap true 125 1]
  | 7, 28 => [.word 2, .word 3, .word 4, .ap true 112 1]
  | 7, 29 => [.word 2, .word 3, .word 4, .ap true 112 1]
  | 7, 30 => [.word 1, .word 2, .word 3, .ap true 111 1]
  | 7, 31 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 7, 32 => [.word 2, .word 3, .word 4, .earlier 2 true, .earlier 3 true, .earlier 4 true, .ap true 123 1]
  | 7, 33 => [.word 2, .word 3, .word 4, .earlier 2 true, .earlier 3 true, .earlier 4 true, .ap true 123 1]
  | 7, 34 => [.word 2, .word 3, .word 4, .earlier 2 true, .earlier 3 true, .earlier 4 true, .ap true 123 1]
  | 7, 35 => [.word 2, .word 3, .word 4, .earlier 2 true, .earlier 3 true, .earlier 4 true, .ap true 123 1]
  | 7, 36 => [.word 0, .word 3, .word 6, .earlier 0 true, .earlier 3 true, .earlier 6 true, .ap true 121 3]
  | 7, 38 => [.word 0, .word 3, .word 6, .earlier 0 true, .earlier 3 true, .earlier 6 true, .ap true 121 3]
  | 7, 39 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 7, 40 => [.word 0, .word 1, .word 2, .earlier 0 true, .earlier 1 true, .earlier 2 true, .ap true 125 1]
  | 7, 41 => [.word 2, .word 4, .word 6, .earlier 2 true, .earlier 4 true, .earlier 6 true, .ap true 121 2]
  | 7, 42 => [.word 1, .word 3, .word 5, .ap true 111 2]
  | 7, 43 => [.word 1, .word 3, .word 5, .ap true 111 2]
  | 7, 44 => [.word 0, .word 5, .word 6, .earlier 0 true, .earlier 6 true, .ap true 115 6]
  | 7, 46 => [.word 1, .word 2, .word 3, .ap true 111 1]
  | 7, 47 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 7, 48 => [.word 1, .word 2, .word 3, .earlier 1 true, .earlier 2 true, .earlier 3 true, .ap true 124 1]
  | 7, 49 => [.word 1, .word 2, .word 3, .earlier 1 true, .earlier 2 true, .earlier 3 true, .ap true 124 1]
  | 7, 50 => [.word 0, .word 3, .word 6, .earlier 0 true, .earlier 3 true, .earlier 6 true, .ap true 121 3]
  | 7, 52 => [.word 0, .word 3, .word 6, .earlier 0 true, .earlier 3 true, .earlier 6 true, .ap true 121 3]
  | 7, 53 => [.word 0, .word 2, .word 4, .ap true 110 2]
  | 7, 54 => [.word 0, .word 3, .word 6, .earlier 0 true, .earlier 3 true, .earlier 6 true, .ap true 121 3]
  | 7, 55 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 7, 56 => [.word 3, .word 4, .word 5, .ap true 113 1]
  | 7, 57 => [.word 3, .word 4, .word 5, .ap true 113 1]
  | 7, 58 => [.word 3, .word 4, .word 5, .ap true 113 1]
  | 7, 59 => [.word 3, .word 4, .word 5, .ap true 113 1]
  | 7, 60 => [.word 2, .word 3, .word 4, .ap true 112 1]
  | 7, 61 => [.word 2, .word 3, .word 4, .ap true 112 1]
  | 7, 62 => [.word 1, .word 2, .word 3, .ap true 111 1]
  | 7, 63 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 7, 64 => [.word 3, .word 4, .word 5, .earlier 3 true, .earlier 4 true, .earlier 5 true, .ap true 122 1]
  | 7, 65 => [.word 0, .word 5, .word 6, .ap true 110 6, .earlier 5 true]
  | 7, 66 => [.word 3, .word 4, .word 5, .earlier 3 true, .earlier 4 true, .earlier 5 true, .ap true 122 1]
  | 7, 67 => [.word 0, .word 5, .word 6, .ap true 110 6, .earlier 5 true]
  | 7, 68 => [.word 3, .word 4, .word 5, .earlier 3 true, .earlier 4 true, .earlier 5 true, .ap true 122 1]
  | 7, 69 => [.word 0, .word 5, .word 6, .ap true 110 6, .earlier 5 true]
  | 7, 70 => [.word 3, .word 4, .word 5, .earlier 3 true, .earlier 4 true, .earlier 5 true, .ap true 122 1]
  | 7, 71 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 7, 72 => [.word 0, .word 1, .word 2, .earlier 0 true, .earlier 1 true, .earlier 2 true, .ap true 125 1]
  | 7, 73 => [.word 0, .word 3, .word 6, .ap true 110 3]
  | 7, 74 => [.word 0, .word 2, .word 4, .earlier 0 true, .earlier 2 true, .earlier 4 true, .ap true 123 2]
  | 7, 75 => [.word 0, .word 3, .word 6, .ap true 110 3]
  | 7, 77 => [.word 0, .word 3, .word 6, .ap true 110 3]
  | 7, 78 => [.word 1, .word 2, .word 3, .ap true 111 1]
  | 7, 79 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 7, 80 => [.word 1, .word 2, .word 3, .earlier 1 true, .earlier 2 true, .earlier 3 true, .ap true 124 1]
  | 7, 81 => [.word 0, .word 5, .word 6, .ap true 110 6, .earlier 5 true]
  | 7, 83 => [.word 0, .word 5, .word 6, .ap true 110 6, .earlier 5 true]
  | 7, 84 => [.word 2, .word 4, .word 6, .ap true 112 2]
  | 7, 85 => [.word 0, .word 2, .word 4, .ap true 110 2]
  | 7, 86 => [.word 2, .word 4, .word 6, .ap true 112 2]
  | 7, 87 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 7, 88 => [.word 0, .word 1, .word 2, .earlier 0 true, .earlier 1 true, .earlier 2 true, .ap true 125 1]
  | 7, 89 => [.word 0, .word 3, .word 6, .ap true 110 3]
  | 7, 91 => [.word 0, .word 3, .word 6, .ap true 110 3]
  | 7, 92 => [.word 2, .word 3, .word 4, .ap true 112 1]
  | 7, 93 => [.word 2, .word 3, .word 4, .ap true 112 1]
  | 7, 94 => [.word 1, .word 2, .word 3, .ap true 111 1]
  | 7, 95 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 7, 96 => [.word 2, .word 3, .word 4, .earlier 2 true, .earlier 3 true, .earlier 4 true, .ap true 123 1]
  | 7, 97 => [.word 2, .word 3, .word 4, .earlier 2 true, .earlier 3 true, .earlier 4 true, .ap true 123 1]
  | 7, 98 => [.word 2, .word 3, .word 4, .earlier 2 true, .earlier 3 true, .earlier 4 true, .ap true 123 1]
  | 7, 99 => [.word 2, .word 3, .word 4, .earlier 2 true, .earlier 3 true, .earlier 4 true, .ap true 123 1]
  | 7, 103 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 7, 104 => [.word 0, .word 1, .word 2, .earlier 0 true, .earlier 1 true, .earlier 2 true, .ap true 125 1]
  | 7, 105 => [.word 0, .word 3, .word 6, .ap true 110 3]
  | 7, 106 => [.word 1, .word 3, .word 5, .ap true 111 2]
  | 7, 107 => [.word 1, .word 3, .word 5, .ap true 111 2]
  | 7, 109 => [.word 0, .word 3, .word 6, .ap true 110 3]
  | 7, 110 => [.word 1, .word 2, .word 3, .ap true 111 1]
  | 7, 111 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 7, 112 => [.word 4, .word 5, .word 6, .ap true 114 1]
  | 7, 113 => [.word 4, .word 5, .word 6, .ap true 114 1]
  | 7, 114 => [.word 4, .word 5, .word 6, .ap true 114 1]
  | 7, 115 => [.word 4, .word 5, .word 6, .ap true 114 1]
  | 7, 116 => [.word 4, .word 5, .word 6, .ap true 114 1]
  | 7, 117 => [.word 4, .word 5, .word 6, .ap true 114 1]
  | 7, 118 => [.word 4, .word 5, .word 6, .ap true 114 1]
  | 7, 119 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | 7, 120 => [.word 3, .word 4, .word 5, .ap true 113 1]
  | 7, 121 => [.word 3, .word 4, .word 5, .ap true 113 1]
  | 7, 122 => [.word 3, .word 4, .word 5, .ap true 113 1]
  | 7, 123 => [.word 3, .word 4, .word 5, .ap true 113 1]
  | 7, 124 => [.word 2, .word 3, .word 4, .ap true 112 1]
  | 7, 125 => [.word 2, .word 3, .word 4, .ap true 112 1]
  | 7, 126 => [.word 1, .word 2, .word 3, .ap true 111 1]
  | 7, 127 => [.word 0, .word 1, .word 2, .ap true 110 1]
  | _, _ => []


private def verified (i w : Nat) : Bool :=
  (trace i w).all (Reason.valid i) && rup ((trace i w).map (Reason.mask i w)) 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem verifiedTable (i : Fin 8) :
    ∀ w : Fin 128, w.val < 2^i.val → w.val ∉ survivors i.val → verified i.val w.val = true := by
  fin_cases i <;> decide +kernel

theorem excluded : H1 := by
  intro c i w hw hm hc ha
  have hw' : w < 128 := by
    have hi : i.val ≤ 7 := by omega
    exact hw.trans_le (Nat.pow_le_pow_right (by decide) hi)
  have h : Case c i.val w := by
    refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, ?_⟩
    intro b a d hd he
    have hWidth : 1 ≤ width b := by cases b <;> decide
    have hD := Nat.mul_le_mul_right d hWidth
    exact ha b ⟨a, by omega⟩ ⟨d, by omega⟩ hd he
  have cert := verifiedTable i ⟨w, hw'⟩ hw hm
  simp only [verified, Bool.and_eq_true] at cert
  exact rup_false (traceSound h _ cert.1) (by simp [Falsified]) cert.2

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H1.excluded
