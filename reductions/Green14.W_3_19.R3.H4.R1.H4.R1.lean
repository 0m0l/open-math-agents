import OMAReductions.R_Green14_W_3_19_R3_H4_R1

/-! Color cases for the reflection pair in @n1stal’s class 4 certificate in PR #175617. -/

namespace OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1

def H1 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 154 = false → w 194 = false → w 134 = false → w 214 = false →
    w 144 = true →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

def H2 : Prop :=
  ∀ w : ℕ → Bool, w 0 = true → w 348 = true →
    (∀ x : ℕ, 0 < x → x < 348 → w x = true → (52286 : ℕ).testBit (x % 19) = true) →
    w 154 = false → w 194 = false → w 134 = false → w 214 = false →
    w 144 = false →
    w 204 = false →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 18) * d < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → w (a + t.val * d) = b

private def Goal (c : Nat → Bool) :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 18)*d < 349 ∧
    ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → c (a+t.val*d) = b

private lemma goal_reflect {c : Nat → Bool} (h : Goal (fun x => c (348 - x))) : Goal c := by
  obtain ⟨b, a, d, hd, hb, hm⟩ := h
  let L : Nat := if b then 2 else 18
  change a + L * d < 349 at hb
  refine ⟨b, 348 - (a + L * d), d, hd, by change 348 - (a + L * d) + L * d < 349; omega, ?_⟩
  intro t ht
  change t.val ≤ L at ht
  have hL : L ≤ 18 := by cases b <;> decide
  have ht' : L - t.val < 19 := by omega
  have hmul := Nat.mul_le_mul_right d ht
  have hsub := hm ⟨L - t.val, ht'⟩ (by change L - t.val ≤ L; omega)
  have heq : 348 - (a + (L - t.val) * d) = 348 - (a + L * d) + t.val * d := by
    rw [Nat.sub_mul]; omega
  simpa only [heq] using hsub

theorem main : H1 → H2 → OMA.R_Green14_W_3_19_R3_H4_R1.H4 := by
  intro red blue w first last support blue154 blue194 blue134 blue214
  cases h144 : w 144 with
  | true => exact red w first last support blue154 blue194 blue134 blue214 h144
  | false =>
    cases h204 : w 204 with
    | false => exact blue w first last support blue154 blue194 blue134 blue214 h144 h204
    | true =>
      let rev (x : ℕ) := w (348 - x)
      have mask : ∀ i : Fin 349,
          (52286 : ℕ).testBit ((348 - i.val) % 19) = (52286 : ℕ).testBit (i.val % 19) := by
        decide +kernel
      have suppRev : ∀ x : ℕ, 0 < x → x < 348 → rev x = true →
          (52286 : ℕ).testBit (x % 19) = true := by
        intro x hx hX hr
        rw [← mask ⟨x, by omega⟩]
        exact support (348 - x) (by omega) (by omega) hr
      apply goal_reflect
      exact red rev (by simpa [rev] using last) (by simpa [rev] using first) suppRev
        (by simpa [rev] using blue194) (by simpa [rev] using blue154)
        (by simpa [rev] using blue214) (by simpa [rev] using blue134)
        (by simpa [rev] using h204)

end OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1
