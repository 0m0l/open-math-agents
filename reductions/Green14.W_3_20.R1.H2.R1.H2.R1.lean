-- Credit: @MBimrose
import OMAReductions.R_Green14_W_3_20_R1_H2_R1

/-!
# Reduction Green14.W_3_20.R1.H2.R1.H2.R1 of step Green14.W_3_20.R1.H2.R1.H2

Further split of the j = 4 central-window step by the colour of the right
neighbour 194 + 4 = 198, in the style of Green14.W_3_19.R4.

* H1 is the case r(198) = true.  Then the red 3-APs
  (182,190,198) and (190,198,206) (common difference
  8) force the two flanking points to be blue unless a red AP is already
  produced; H1 may therefore assume r(182) = r(206) = false.
* H2 is the case r(198) = false; the central blue window is enlarged by
  one point to (190,198] (i.e. 190 < i < 199).
-/

namespace OMA.R_Green14_W_3_20_R1_H2_R1_H2_R1

private lemma ofNat_val (n : Nat) (h : n < 389) :
    Fin.ofNat 389 n = (⟨n, h⟩ : Fin 389) := by
  apply Fin.ext
  simp only [Fin.ofNat, Fin.val_mk]
  exact Nat.mod_eq_of_lt h

def H1 : Prop := ∀ r : Fin 389 → Bool,
  r (Fin.ofNat 389 (194 - 4)) = true →
  (∀ i : Fin 389, 194 - 4 < i.val → i.val < 194 + 4 → r i = false) →
  r (Fin.ofNat 389 (194 + 4)) = true →
  r (Fin.ofNat 389 182) = false →
  r (Fin.ofNat 389 206) = false →
  ∃ (b : Bool) (a d : Fin 389), 0 < d.val ∧ a.val + (if b then 2 else 19) * d.val < 389 ∧
    ∀ t : Fin 20, t.val ≤ (if b then 2 else 19) → r (Fin.ofNat 389 (a.val + t.val * d.val)) = b

def H2 : Prop := ∀ r : Fin 389 → Bool,
  r (Fin.ofNat 389 (194 - 4)) = true →
  (∀ i : Fin 389, 194 - 4 < i.val → i.val < 194 + 4 + 1 → r i = false) →
  ∃ (b : Bool) (a d : Fin 389), 0 < d.val ∧ a.val + (if b then 2 else 19) * d.val < 389 ∧
    ∀ t : Fin 20, t.val ≤ (if b then 2 else 19) → r (Fin.ofNat 389 (a.val + t.val * d.val)) = b

private lemma red_ap_consec (r : Fin 389 → Bool) {a d : Nat}
    (hpos : 0 < d) (hbound : a + 2 * d < 389)
    (h0 : r (Fin.ofNat 389 a) = true)
    (h1 : r (Fin.ofNat 389 (a + d)) = true)
    (h2 : r (Fin.ofNat 389 (a + 2 * d)) = true) :
    ∃ (b : Bool) (a' d' : Fin 389), 0 < d'.val ∧
      a'.val + (if b then 2 else 19) * d'.val < 389 ∧
      ∀ t : Fin 20, t.val ≤ (if b then 2 else 19) →
        r (Fin.ofNat 389 (a'.val + t.val * d'.val)) = b := by
  refine ⟨true, ⟨a, by omega⟩, ⟨d, by omega⟩, hpos, ?_, ?_⟩
  · simp only [if_true]
    omega
  · intro t ht
    simp only [if_true] at ht
    change r (Fin.ofNat 389 (a + t.val * d)) = true
    have ht' : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
    rcases ht' with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2

theorem main : H1 → H2 → OMA.R_Green14_W_3_20_R1_H2_R1.H2 := by
  intro h1 h2 r hr hi
  by_cases hR : r (Fin.ofNat 389 (194 + 4)) = true
  · have hL : r (Fin.ofNat 389 190) = true := by simpa using hr
    have hR' : r (Fin.ofNat 389 198) = true := by simpa using hR
    by_cases hleft3 : r (Fin.ofNat 389 182) = true
    · exact red_ap_consec r (a := 182) (d := 8) (by omega) (by omega) hleft3 hL hR'
    · have hleft3f : r (Fin.ofNat 389 182) = false := by
        cases h : r (Fin.ofNat 389 182) <;> simp_all
      by_cases hright3 : r (Fin.ofNat 389 206) = true
      · exact red_ap_consec r (a := 190) (d := 8) (by omega) (by omega) hL hR' hright3
      · have hright3f : r (Fin.ofNat 389 206) = false := by
          cases h : r (Fin.ofNat 389 206) <;> simp_all
        exact h1 r hr hi hR hleft3f hright3f
  · have hRf : r (Fin.ofNat 389 198) = false := by
      cases h : r (Fin.ofNat 389 198) <;> simp_all
    refine h2 r hr ?_
    intro i hlo hhi
    by_cases hlt : i.val < 194 + 4
    · exact hi i hlo hlt
    · have hi_eq : i.val = 194 + 4 := by omega
      have hi_fin : i = Fin.ofNat 389 198 := by
        apply Fin.ext
        rw [ofNat_val 198 (by omega)]
        exact hi_eq
      rw [hi_fin]
      exact hRf

end OMA.R_Green14_W_3_20_R1_H2_R1_H2_R1
