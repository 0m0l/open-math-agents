import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Local red-pair constraints and the three remaining inward agreement cases. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1

/-- With red cell 126 and the specified central colors, an inward red agreement
forces index one, red cell 128, and blue cell 137. -/
def H1 : Prop :=
  ∀ (c : Nat → Bool) (k : Nat), k < 2 → (c (128 + k) = true ∧ c (150 - k) = true ∧
      ∀ j : Nat, j < k → c (128 + j) ≠ c (150 - j)) →
    c 138 = true → c 139 = false → c 137 = c 140 → c 278 = false →
    (∀ (b : Bool) (a d : Nat), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : Nat, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    c 126 = true → k = 1 ∧ c 128 = true ∧ c 137 = false

/-- Red inward agreements with the forced midpoint and cell 126 restriction. -/
def H2 : Prop :=
  ∀ (c : Nat → Bool) (i : Fin 5) (k : Nat), k < 2 → i.val < 2 →
    (c (128 + k) = true ∧ c (150 - k) = true ∧
      ∀ j : Nat, j < k → c (128 + j) ≠ c (150 - j)) →
    (c (138 - i.val) = c (139 + i.val) ∧
      ∀ j : Nat, j < i.val → c (138 - j) ≠ c (139 + j)) → c 278 = false → c 139 = false →
    (i.val = 1 → c 126 = true → k = 1 ∧ c 128 = true ∧ c 137 = false) →
    (∀ (b : Bool) (a d : Nat), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : Nat, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    (∀ (b : Bool) (o : Nat), o + 257 ≤ 279 →
      ∃ a d : Nat, 0 < d ∧ 2 * a + (if b then 2 else 16) * d < 257 ∧
        ∀ t : Nat, t ≤ (if b then 2 else 16) →
          c (o + (a + t * d)) = b ∨ c (o + (256 - (a + t * d))) = b) →
    (∀ n h o : Nat, ((n = 257 ∧ h = 129) ∨ (n = 280 ∧ h = 140)) → o + h ≤ 279 →
      ∃ (b : Bool) (a d : Nat), 0 < d ∧ a < h ∧ h ≤ a + (if b then 2 else 16) * d ∧
        a + (if b then 2 else 16) * d < n ∧
        ∀ t : Nat, t ≤ (if b then 2 else 16) →
          c (o + min (a + t * d) (n - 1 - (a + t * d))) = b) → False

/-- Blue inward agreements at index zero or one. -/
def H3 : Prop :=
  ∀ (c : Nat → Bool) (i : Fin 5) (k : Nat), k < 2 →
    (i.val = 4 → k = 0) →
    (c (128 + k) = false ∧ c (150 - k) = false ∧
      ∀ j : Nat, j < k → c (128 + j) ≠ c (150 - j)) →
    (c (138 - i.val) = c (139 + i.val) ∧
      (∀ j : Nat, j < i.val → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - i.val) = true → i.val < 2) ∧
      (c (138 - i.val) = false → i.val = 3 → c 138 ≠ c 136) ∧
      (c (138 - i.val) = false → i.val = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) → c 278 = false →
    (∀ (b : Bool) (a d : Nat), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : Nat, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    (∀ (b : Bool) (o : Nat), o + 257 ≤ 279 →
      ∃ a d : Nat, 0 < d ∧ 2 * a + (if b then 2 else 16) * d < 257 ∧
        ∀ t : Nat, t ≤ (if b then 2 else 16) →
          c (o + (a + t * d)) = b ∨ c (o + (256 - (a + t * d))) = b) →
    (∀ n h o : Nat, ((n = 257 ∧ h = 129) ∨ (n = 280 ∧ h = 140)) → o + h ≤ 279 →
      ∃ (b : Bool) (a d : Nat), 0 < d ∧ a < h ∧ h ≤ a + (if b then 2 else 16) * d ∧
        a + (if b then 2 else 16) * d < n ∧
        ∀ t : Nat, t ≤ (if b then 2 else 16) →
          c (o + min (a + t * d) (n - 1 - (a + t * d))) = b) → False

/-- Blue inward agreements at index two or three. -/
def H4 : Prop :=
  ∀ (c : Nat → Bool) (i : Fin 5) (k : Nat), 2 ≤ k → k < 4 → i.val < 4 →
    (i.val = 3 → k = 2) →
    (c (128 + k) = false ∧ c (150 - k) = false ∧
      ∀ j : Nat, j < k → c (128 + j) ≠ c (150 - j)) →
    (c (138 - i.val) = c (139 + i.val) ∧
      (∀ j : Nat, j < i.val → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - i.val) = true → i.val < 2) ∧
      (c (138 - i.val) = false → i.val = 3 → c 138 ≠ c 136)) → c 278 = false →
    (∀ (b : Bool) (a d : Nat), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : Nat, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    (∀ (b : Bool) (o : Nat), o + 257 ≤ 279 →
      ∃ a d : Nat, 0 < d ∧ 2 * a + (if b then 2 else 16) * d < 257 ∧
        ∀ t : Nat, t ≤ (if b then 2 else 16) →
          c (o + (a + t * d)) = b ∨ c (o + (256 - (a + t * d))) = b) →
    (∀ n h o : Nat, ((n = 257 ∧ h = 129) ∨ (n = 280 ∧ h = 140)) → o + h ≤ 279 →
      ∃ (b : Bool) (a d : Nat), 0 < d ∧ a < h ∧ h ≤ a + (if b then 2 else 16) * d ∧
        a + (if b then 2 else 16) * d < n ∧
        ∀ t : Nat, t ≤ (if b then 2 else 16) →
          c (o + min (a + t * d) (n - 1 - (a + t * d))) = b) → False

private theorem midpoint_blue {c : Nat → Bool} {k : Nat} (hk : k < 2)
    (hl : c (128 + k) = true) (hr : c (150 - k) = true)
    (ha : ∀ (b : Bool) (a d : Nat), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : Nat, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : c 139 = false := by
  cases hm : c 139 with
  | false => rfl
  | true =>
    exfalso
    have he : 128 + k + (11 - k) = 139 := by omega
    have he' : 128 + k + 2 * (11 - k) = 150 - k := by omega
    apply ha true (128 + k) (11 - k) (by omega) (by simp; omega)
    intro t ht
    simp only [if_true] at ht
    interval_cases t
    · simpa using hl
    · simpa [he] using hm
    · simpa [he'] using hr

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 c i k b hk hin hc hend hr hb4 hb3 ha hw hf
  cases b with
  | true =>
    have hk' : k < 2 := hk
    have hmid := midpoint_blue hk' hin.1 hin.2.1 ha
    refine h2 c i k hk' (hr rfl) hin ⟨hc.1, hc.2.1⟩ hend hmid ?_ ha hw hf
    intro hi h126
    have he : c 138 ≠ c 139 := by
      simpa using hc.2.1 0 (by omega)
    have h138 : c 138 = true := by
      cases h : c 138 <;> simp_all
    have hc' : c 137 = c 140 := by
      have := hc.1
      simpa [hi] using this
    exact h1 c k hk' hin h138 hmid hc' hend ha h126
  | false =>
    have hk' : k < 4 := hk
    by_cases hsmall : k < 2
    · exact h3 c i k hsmall (fun hi => by have := hb4 rfl hi; omega) hin hc hend ha hw hf
    · refine h4 c i k (by omega) hk' ?_ (fun hi => by have := hb3 rfl hi; omega)
        hin ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩ hend ha hw hf
      have hi := i.isLt
      by_contra! hlarge
      have he : i.val = 4 := by omega
      have := hb4 rfl he
      omega

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
