import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1
import Mathlib

/-!
Use reflection to orient the last two agreement indices.
Separate the words with shorter resolution certificates.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H4_R1

open OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1

private def Central (c : Nat → Bool) (i w : Nat) : Prop :=
  c (110+i) = false ∧ c (127-i) = false ∧
  (∀ j < i, c (110+j) ≠ c (127-j)) ∧
  (∀ j < i, c (110+j) = w.testBit j)

private def Avoids (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val+(if b then 2 else 15)*d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b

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

private def reflected (c : Nat → Bool) (x : Nat) : Bool := c (237-x)

private theorem reflectAvoid {c : Nat → Bool} (h : Avoids c) : Avoids (reflected c) := by
  intro b a d hd ha mono
  let k : Nat := if b then 2 else 15
  change a.val+k*d.val < 238 at ha
  change ∀ t ≤ k, reflected c (a.val+t*d.val) = b at mono
  let a' := 237-(a.val+k*d.val)
  have ha' : a' + (a.val+k*d.val) = 237 := by dsimp [a']; omega
  have hb : a'+k*d.val < 238 := by omega
  apply h b ⟨a',by omega⟩ d hd hb
  intro t ht
  change t ≤ k at ht
  have he : (k-t)*d.val+t*d.val = k*d.val := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ht]
  change c (a'+t*d.val) = b
  rw [show a'+t*d.val = 237-(a.val+(k-t)*d.val) by omega]
  exact mono (k-t) (by omega)

private theorem reflectCentral {c : Nat → Bool} {i w : Nat}
    (hi : i < 8) (hw : w < 2^i) (h : Central c i w) :
    Central (reflected c) i (2^i-(w+1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [reflected, show 237-(110+i)=127-i by omega] using h.2.1
  · simpa [reflected, show 237-(127-i)=110+i by omega] using h.1
  · intro j hj
    simpa [reflected, show 237-(110+j)=127-j by omega, show 237-(127-j)=110+j by omega]
      using (h.2.2.1 j hj).symm
  · intro j hj
    rw [Nat.testBit_two_pow_sub_succ hw, decide_eq_true hj, Bool.true_and]
    simp only [reflected, show 237-(110+j)=127-j by omega]
    have hn := h.2.2.1 j hj
    have hbit := h.2.2.2 j hj
    cases hL : c (110+j) <;> cases hR : c (127-j) <;> simp_all

private theorem orientation (i : Fin 8) (hi : 6 ≤ i.val) (w : Fin 128)
    (hw : w.val ∈ survivors i.val) :
    w.val < 2^i.val ∧ (w.val % 2 ≠ 1 →
      (2^i.val-(w.val+1)) % 2 = 1 ∧ 2^i.val-(w.val+1) ∈ survivors i.val) := by
  have checked : ∀ k : Fin 8, 6 ≤ k.val → ∀ a : Fin 128, a.val ∈ survivors k.val →
      a.val < 2^k.val ∧ (a.val % 2 ≠ 1 →
        (2^k.val-(a.val+1)) % 2 = 1 ∧ 2^k.val-(a.val+1) ∈ survivors k.val) := by
    decide +kernel
  exact checked i hi w hw

private theorem wordBound (i : Fin 8) {w : Nat} (hw : w ∈ survivors i.val) : w < 128 := by
  fin_cases i <;> simp [survivors] at hw <;> omega

/-- Two words at the sixth agreement index. -/
def H1 : Prop :=
  ∀ c w, w = 25 ∨ w = 27 → Central c 6 w → Avoids c → False

/-- Two words at the seventh agreement index. -/
def H2 : Prop :=
  ∀ c w, w = 25 ∨ w = 51 → Central c 7 w → Avoids c → False

/-- The other words with a red first bit at index six. -/
def H3 : Prop :=
  ∀ c w, w % 2 = 1 → w ∈ survivors 6 → w ≠ 25 → w ≠ 27 → Central c 6 w → Avoids c → False

/-- The other words with a red first bit at index seven. -/
def H4 : Prop :=
  ∀ c w, w % 2 = 1 → w ∈ survivors 7 → w ≠ 25 → w ≠ 51 →
    Central c 7 w → Avoids c → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1.H4 := by
  intro h1 h2 h3 h4 c i w hi hm hc ha
  have oriented (q : Nat → Bool) (v : Nat) (ho : v % 2 = 1)
      (hv : v ∈ survivors i.val) (hqc : Central q i.val v) (hqa : Avoids q) : False := by
    by_cases he : i.val = 6
    · by_cases hw : v = 25 ∨ v = 27
      · exact h1 q v hw (he ▸ hqc) hqa
      · exact h3 q v ho (he ▸ hv) (fun h => hw (.inl h)) (fun h => hw (.inr h)) (he ▸ hqc) hqa
    · have he' : i.val = 7 := by omega
      by_cases hw : v = 25 ∨ v = 51
      · exact h2 q v hw (he' ▸ hqc) hqa
      · exact h4 q v ho (he' ▸ hv) (fun h => hw (.inl h)) (fun h => hw (.inr h)) (he' ▸ hqc) hqa
  by_cases ho : w % 2 = 1
  · exact oriented c w ho hm hc ha
  · have h := orientation i hi ⟨w, wordBound i hm⟩ hm
    exact oriented (reflected c) (2^i.val-(w+1)) (h.2 ho).1 (h.2 ho).2
      (reflectCentral i.isLt h.1 hc) (reflectAvoid ha)

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H4_R1
