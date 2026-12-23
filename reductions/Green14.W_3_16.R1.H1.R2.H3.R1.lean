import OMAReductions.R_Green14_W_3_16_R1_H1_R2
import Mathlib

/-! Boundary words and central agreement cases for a board with two red endpoints. -/

-- Credit: @bigdegenenergy
-- The central agreement computation uses the reflected window from the earlier Green14 proof.

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1

private abbrev Boundary := Nat × Nat × Bool

private def patterns : List Boundary :=
  [⟨0, 0, false⟩, ⟨0, 0, true⟩,
   ⟨1, 0, false⟩, ⟨1, 1, false⟩,
   ⟨2, 1, false⟩, ⟨2, 1, true⟩, ⟨2, 2, false⟩, ⟨2, 2, true⟩,
   ⟨3, 1, false⟩, ⟨3, 2, false⟩, ⟨3, 5, false⟩, ⟨3, 6, false⟩,
   ⟨4, 2, false⟩, ⟨4, 6, false⟩, ⟨4, 6, true⟩, ⟨4, 9, false⟩,
   ⟨4, 9, true⟩, ⟨4, 13, false⟩,
   ⟨5, 6, false⟩, ⟨5, 9, false⟩, ⟨5, 13, false⟩, ⟨5, 18, false⟩,
   ⟨5, 22, false⟩, ⟨5, 25, false⟩,
   ⟨6, 13, false⟩, ⟨6, 22, false⟩, ⟨6, 41, false⟩, ⟨6, 50, false⟩]

private def orientedPatterns : List Boundary :=
  [⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨1, 0, false⟩,
   ⟨2, 2, false⟩, ⟨2, 2, true⟩,
   ⟨3, 2, false⟩, ⟨3, 6, false⟩,
   ⟨4, 2, false⟩, ⟨4, 6, false⟩, ⟨4, 6, true⟩,
   ⟨5, 6, false⟩, ⟨5, 18, false⟩, ⟨5, 22, false⟩,
   ⟨6, 22, false⟩, ⟨6, 50, false⟩]

private def Realizes (c : Nat → Bool) (d : Nat) (p : Boundary) : Prop :=
  (∀ j < p.1,
    c ((j+1)*d) = p.2.1.testBit j ∧
    c (237-(j+1)*d) = !(p.2.1.testBit j)) ∧
  c ((p.1+1)*d) = p.2.2 ∧ c (237-(p.1+1)*d) = p.2.2

private def NoRed (c : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a+2*d < n → ¬ ∀ t : Fin 3, c (a+t.val*d) = true

private def NoBlue (c : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → a+15*d < 238 → ¬ ∀ t : Fin 16, c (a+t.val*d) = false

private def Saturated (c : Fin 238 → Bool) : Prop :=
  ∀ i : Fin 238, c i = false →
    ¬ NoRed (fun x => Function.update c i true (Fin.ofNat 238 x)) 238

private abbrev View (c : Fin 238 → Bool) (x : Nat) : Bool := c (Fin.ofNat 238 x)

/-- A red center forces a mismatch in each direction on two adjacent arms. -/
private def Asymmetry (c : Fin 238 → Bool) : Prop :=
  ∀ x d : Nat, 0 < d → 16 * d ≤ x → x + 16 * d < 238 → View c x = true →
    (∃ t : Fin 16, View c (x - (t.val + 1) * d) = true ∧
      View c (x + (t.val + 1) * d) = false) ∧
    (∃ t : Fin 16, View c (x - (t.val + 1) * d) = false ∧
      View c (x + (t.val + 1) * d) = true)

/-- A red anchor rules out a blue 15-term overlap between two 16-term progressions. -/
private def Bridge (c : Fin 238 → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → a + 16*d < 238 →
    ((16*d ≤ a ∧ View c (a - 16*d) = true) ∨
      (a + 32*d < 238 ∧ View c (a + 32*d) = true)) →
    ¬ ∀ t : Fin 15, View c (a + (t.val + 1)*d) = false

private structure Conditions (c : Fin 238 → Bool) : Prop where
  start : View c 0 = true
  finish : View c 237 = true
  noRed : NoRed (View c) 238
  noBlue : NoBlue (View c)
  saturated : Saturated c
  asymmetric : Asymmetry c
  bridge : Bridge c

private def AllSteps (c : Nat → Bool) : Prop :=
  ∀ d : Nat, 0 < d → d ≤ 33 → ∃ p ∈ patterns, Realizes c d p

/-- The first agreement of the central reflected pairs, with its preceding word. -/
private def CentralPattern (c : Nat → Bool) (i w : Nat) (b : Bool) : Prop :=
  c (110+i) = b ∧ c (127-i) = b ∧
    ∀ j < i, c (110+j) = w.testBit j ∧ c (127-j) = !(w.testBit j)

private theorem orient_table (p : Boundary) (hp : p ∈ patterns)
    (h : 0 < p.1 → p.2.1.testBit 0 = false) : p ∈ orientedPatterns := by
  have checked : ∀ i : Fin 28,
      let q := patterns[i.val]?.getD ⟨0, 0, false⟩
      (0 < q.1 → q.2.1.testBit 0 = false) → q ∈ orientedPatterns := by
    decide +kernel
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
  have hb : i < 28 := by
    have := List.getElem?_eq_some_iff.mp hi
    exact this.choose
  have rule := checked ⟨i, hb⟩
  simp only [hi, Option.getD_some] at rule
  exact rule h

private def encoded (c : Nat → Bool) (n : Nat) : Nat :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin n => c (110+j.val)))).toNat

private theorem encoded_lt (c : Nat → Bool) (n : Nat) : encoded c n < 2^n := by
  simpa only [encoded, List.length_ofFn] using
    (BitVec.ofBoolListLE (List.ofFn (fun j : Fin n => c (110+j.val)))).isLt

private theorem encoded_bit (c : Nat → Bool) {n j : Nat} (hj : j < n) :
    (encoded c n).testBit j = c (110+j) := by
  simp only [encoded, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simpa using hj)]
  simp

private def inPair (x : Nat) : Prop := (110 ≤ x ∧ x < 118) ∨ (120 ≤ x ∧ x < 128)

private instance (x : Nat) : Decidable (inPair x) := by unfold inPair; infer_instance

private def modelColor (w x : Nat) : Bool :=
  if x < 118 then w.testBit (x-110) else !(w.testBit (127-x))

private def modelHasTriple (w : Fin 256) : Bool :=
  (List.range 18).any fun a => (List.range 8).any fun k =>
    (List.range 3).all fun t =>
      let x := 110+a+t*(k+1)
      decide (inPair x) && modelColor w.val x

set_option maxHeartbeats 12000000 in
private theorem opposite_triples : ∀ w : Fin 256, modelHasTriple w = true := by
  decide +kernel

private theorem center_agrees {c : Nat → Bool} (h : NoRed c 238) :
    ∃ i < 8, c (110+i) = c (127-i) := by
  by_contra! hn
  let w : Fin 256 := ⟨encoded c 8, encoded_lt c 8⟩
  have hmodel {x : Nat} (hx : inPair x) : modelColor w.val x = c x := by
    rcases hx with hL | hR
    · rw [modelColor, if_pos hL.2]
      change (encoded c 8).testBit (x-110) = c x
      rw [encoded_bit c (by omega), show 110+(x-110) = x by omega]
    · rw [modelColor, if_neg (by omega : ¬ x < 118)]
      change (!((encoded c 8).testBit (127-x))) = c x
      rw [encoded_bit c (by omega)]
      have hd := hn (127-x) (by omega)
      rw [show 127-(127-x) = x by omega] at hd
      revert hd
      cases c (110+(127-x)) <;> cases c x <;> decide
  have checked := opposite_triples w
  obtain ⟨a, ha, hw⟩ := List.any_eq_true.mp checked
  obtain ⟨k, hk, hr⟩ := List.any_eq_true.mp hw
  have ha' := List.mem_range.mp ha
  have hk' := List.mem_range.mp hk
  apply h (110+a) (k+1) (by omega) (by omega)
  intro t
  have ht := List.all_eq_true.mp hr t.val (List.mem_range.mpr t.isLt)
  obtain ⟨inside, red⟩ := Bool.and_eq_true_iff.mp ht
  exact (hmodel (of_decide_eq_true inside)).symm.trans red

private theorem pattern_of {c : Nat → Bool} {i : Nat}
    (hEq : c (110+i) = c (127-i)) (hNe : ∀ j < i, c (110+j) ≠ c (127-j)) :
    ∃ w < 2^i, CentralPattern c i w (c (110+i)) ∧
      (0 < i → w.testBit 0 = c 110) := by
  refine ⟨encoded c i, encoded_lt c i, ⟨rfl, hEq.symm, ?_⟩, ?_⟩
  · intro j hj
    rw [encoded_bit c hj]
    refine ⟨rfl, ?_⟩
    have hn := hNe j hj
    revert hn
    cases c (110+j) <;> cases c (127-j) <;> decide
  · intro hi
    simpa using encoded_bit c hi

private def rev (c : Nat → Bool) (x : Nat) := c (237-x)

private theorem rev_avoids {c : Nat → Bool} {b : Bool} {k : Nat}
    (h : ∀ a d : Nat, 0 < d → a+(k-1)*d < 238 →
      ¬ ∀ t : Fin k, c (a+t.val*d) = b) :
    ∀ a d : Nat, 0 < d → a+(k-1)*d < 238 →
      ¬ ∀ t : Fin k, rev c (a+t.val*d) = b := by
  intro a d hd ha mono
  apply h (237-(a+(k-1)*d)) d hd (by omega)
  intro t
  have ht : t.rev.val+t.val = k-1 := by
    have := t.isLt
    rw [Fin.val_rev]
    omega
  have hsum : a+t.rev.val*d+t.val*d = a+(k-1)*d := by
    rw [Nat.add_assoc, ← Nat.add_mul, ht]
  have eq : 237-(a+t.rev.val*d) = 237-(a+(k-1)*d)+t.val*d := by omega
  simpa only [rev, eq] using mono t.rev

private theorem eliminate_late {c : Nat → Bool} (h₀ : c 0 = true) (h₂₃₇ : c 237 = true)
    (hred : NoRed c 238) (hblue : NoBlue c) {i : Nat} {b : Bool}
    (hi : 0 < i) (left : c (110+i) = b) (right : c (127-i) = b)
    (hne : ∀ j < i, c (110+j) ≠ c (127-j))
    (rule : ∀ f : Nat → Bool, f 0 = true → f 237 = true → NoRed f 238 → NoBlue f →
      ∀ w < 2^i, w % 2 = 1 → CentralPattern f i w b → False) (hb : i < 8) : False := by
  suffices oriented : ∀ f : Nat → Bool, f 0 = true → f 237 = true → NoRed f 238 → NoBlue f →
      f 110 = true → f (110+i) = b → f (127-i) = b →
        (∀ j < i, f (110+j) ≠ f (127-j)) → False by
    by_cases hFirst : c 110 = true
    · exact oriented c h₀ h₂₃₇ hred hblue hFirst left right hne
    · have opposite : c 110 ≠ c 127 := by simpa using hne 0 hi
      have hOther : c 127 = true := by
        have hBlue : c 110 = false := Bool.eq_false_iff.mpr hFirst
        rw [hBlue] at opposite
        exact (show ∀ x : Bool, x ≠ false → x = true by decide) _ opposite.symm
      have rr : NoRed (rev c) 238 := rev_avoids (k := 3) hred
      have rb : NoBlue (rev c) := rev_avoids (k := 16) hblue
      apply oriented (rev c) h₂₃₇ h₀ rr rb hOther
      · simpa [rev, show 237-(110+i)=127-i by omega] using right
      · simpa [rev, show 237-(127-i)=110+i by omega] using left
      · intro j hj
        simpa [rev, show 237-(110+j)=127-j by omega, show 237-(127-j)=110+j by omega]
          using (hne j hj).symm
  intro f f₀ f₂₃₇ fr fb first l r hn
  obtain ⟨w, hw, pat, bit⟩ := pattern_of (l.trans r.symm) hn
  have hOdd : w % 2 = 1 := by
    have hbit : w.testBit 0 = true := (bit hi).trans first
    exact Nat.mod_two_eq_one_iff_testBit_zero.mpr hbit
  exact rule f f₀ f₂₃₇ fr fb w hw hOdd (l ▸ pat)

/-- Classify the first boundary agreement on every step through the endpoints. -/
def H1 : Prop :=
  ∀ c : Nat → Bool, c 0 = true → c 237 = true → NoRed c 238 → AllSteps c

/-- Exclude a late central red agreement, with the central word oriented. -/
def H2 : Prop :=
  ∀ c : Nat → Bool, c 0 = true → c 237 = true → NoRed c 238 → NoBlue c →
    ∀ i w : Nat, 4 ≤ i → i < 8 → w < 2^i → w % 2 = 1 →
      CentralPattern c i w true → False

/-- Exclude a late central blue agreement, with the central word oriented. -/
def H3 : Prop :=
  ∀ c : Nat → Bool, c 0 = true → c 237 = true → NoRed c 238 → NoBlue c →
    ∀ i w : Nat, 6 ≤ i → i < 8 → w < 2^i → w % 2 = 1 →
      CentralPattern c i w false → False

/-- The remaining central words, together with the boundary constraints. -/
def H4 : Prop :=
  ∀ c : Fin 238 → Bool, Conditions c → AllSteps (View c) →
    ∀ p ∈ orientedPatterns, Realizes (View c) 1 p →
      ∀ (i w : Nat) (b : Bool), i < 8 → w < 2^i →
        (if b then i < 4 else i < 6) → CentralPattern (View c) i w b → False

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R1_H1_R2.H3 := by
  classical
  intro classify lateRed lateBlue early c good maximal _ asym bridge first order
  rcases good with ⟨last, noRed, noBlue⟩
  have ctx : Conditions c := ⟨first, last, noRed, noBlue, maximal, asym, bridge⟩
  have allSteps := classify (View c) ctx.start ctx.finish ctx.noRed
  obtain ⟨p, hp, real⟩ := allSteps 1 (by decide) (by decide)
  have allowed : p ∈ orientedPatterns := by
    apply orient_table p hp
    intro h
    have values := real.1 0 h
    have l : View c 1 = p.2.1.testBit 0 := values.1
    have r : View c 236 = !(p.2.1.testBit 0) := values.2
    by_cases hb : p.2.1.testBit 0 = true
    · have ht := order (l.trans hb)
      change View c 236 = true at ht
      simp [hb, ht] at r
    · exact Bool.eq_false_iff.mpr hb
  have found := center_agrees ctx.noRed
  let i := Nat.find found
  obtain ⟨hi, he⟩ := Nat.find_spec found
  change i < 8 at hi
  change View c (110+i) = View c (127-i) at he
  have hne (j : Nat) (hj : j < i) : View c (110+j) ≠ View c (127-j) := by
    intro hEq
    exact Nat.find_min found hj ⟨by omega, hEq⟩
  have closeEarly (ht : if View c (110+i) then i < 4 else i < 6) : False := by
    obtain ⟨w, hw, pat, _⟩ := pattern_of he hne
    exact early c ctx allSteps p allowed real i w _ hi hw ht pat
  cases hb : View c (110+i)
  · by_cases ht : i < 6
    · exact closeEarly (by simpa [hb] using ht)
    · exact eliminate_late ctx.start ctx.finish ctx.noRed ctx.noBlue
        (by omega) hb (he.symm.trans hb) hne
        (fun f h₀ h₂₃₇ hr hl w hw ho => lateBlue f h₀ h₂₃₇ hr hl i w (by omega) hi hw ho) hi
  · by_cases ht : i < 4
    · exact closeEarly (by simpa [hb] using ht)
    · exact eliminate_late ctx.start ctx.finish ctx.noRed ctx.noBlue
        (by omega) hb (he.symm.trans hb) hne
        (fun f h₀ h₂₃₇ hr hl w hw ho => lateRed f h₀ h₂₃₇ hr hl i w (by omega) hi hw ho) hi

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1
