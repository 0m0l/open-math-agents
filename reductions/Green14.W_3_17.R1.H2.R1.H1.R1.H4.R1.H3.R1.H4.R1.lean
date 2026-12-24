import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1

private def Avoid (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Nat), 0 < d → a + (if b then 2 else 16) * d < 279 →
    ¬ ∀ t : Nat, t ≤ (if b then 2 else 16) → c (a + t * d) = b

/-- Each entry gives the span of a certificate and the red positions it assumes. -/
private def patterns : List (Nat × List Nat) := [
  (48, [17, 20, 22, 29, 31, 34]),
  (62, [23, 26, 31, 34, 43, 62]),
  (48, [8, 11, 13, 20, 22, 25, 35]),
  (48, [5, 7, 16, 23, 26, 32, 34]),
  (48, [13, 16, 23, 26, 28, 34, 37]),
  (48, [8, 10, 20, 28, 29, 35, 37]),
  (48, [14, 16, 17, 22, 25, 32, 35]),
  (48, [7, 13, 16, 22, 23, 26, 32]),
  (48, [14, 16, 19, 28, 29, 32, 38]),
  (48, [19, 22, 23, 31, 34, 35, 38]),
  (194, [76, 82, 92, 98, 122, 140, 148]),
  (187, [61, 73, 83, 89, 101, 123, 131, 133])
]

/-- An affine copy of one of the red patterns, with room for its full certificate. -/
private def Obstruction (c : Nat → Bool) : Prop :=
  ∃ p ∈ patterns, ∃ s d : Nat, 0 < d ∧ s + p.1 * d < 279 ∧
    ∀ i ∈ p.2, c (s + i * d) = true

private def mirror (c : Nat → Bool) (i : Nat) : Bool := c (278 - i)

private def Clean (c : Nat → Bool) : Prop := ¬ Obstruction c ∧ ¬ Obstruction (mirror c)

private def Edge (c : Nat → Bool) (e : Nat) : Prop :=
  274 ≤ e ∧ e ≤ 277 ∧ c e = true ∧ ∀ j : Nat, e < j → j < 279 → c j = false

/-- Rule out all translated and scaled copies of the listed red patterns. -/
def H1 : Prop := ∀ c : Nat → Bool, Obstruction c → Avoid c → False

private def CenterRedPalindrome (c : Nat → Bool) : Prop :=
  c 126 = true ∧ ∀ i : Nat, i < 279 → c (278 - i) = c i

/-- The palindromic slice with both cells 126 and 128 red. -/
def H2 : Prop :=
  ∀ (c : Nat → Bool) (e : Nat), Edge c e → c 128 = true →
    CenterRedPalindrome c → Avoid c → False

/-- Agreement at the outer pair, after removing the red palindromic slice. -/
def H3 : Prop :=
  ∀ (c : Nat → Bool) (e : Nat) (b : Bool), Edge c e → c 128 = b → c 150 = b →
    (b = true → ¬ CenterRedPalindrome c) → Clean c → Avoid c → False

/-- Blue agreement at the next two pairs. -/
def H4 : Prop :=
  ∀ (c : Nat → Bool) (k e : Nat), Edge c e → 1 ≤ k → k ≤ 2 →
    c (128 + k) = false → c (150 - k) = false →
    (∀ j : Nat, j < k → c (128 + j) ≠ c (150 - j)) →
    Clean c → Avoid c → False

private theorem mirror_avoid {c : Nat → Bool} (h : Avoid c) : Avoid (mirror c) := by
  intro b a d hd ha hc
  let L : Nat := if b then 2 else 16
  change a + L * d < 279 at ha
  change ∀ t : Nat, t ≤ L → c (278 - (a + t * d)) = b at hc
  let a' : Nat := 278 - (a + L * d)
  have ha' : a' + (a + L * d) = 278 := by dsimp [a']; omega
  apply h b a' d hd (by change a' + L * d < 279; omega)
  intro t ht
  change t ≤ L at ht
  have hmul : (L - t) * d + t * d = L * d := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ht]
  rw [show a' + t * d = 278 - (a + (L - t) * d) by omega]
  exact hc (L - t) (by omega)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 c k e hlo hhi hred htail hk heq hne hav
  have edge : Edge c e := ⟨hlo, hhi, hred, htail⟩
  have clean : Clean c :=
    ⟨fun hp => h1 c hp hav, fun hp => h1 (mirror c) hp (mirror_avoid hav)⟩
  rcases hk with ⟨hcol, hk⟩ | ⟨hcol, hk⟩
  · have hk0 : k = 0 := by omega
    subst k
    by_cases hp : CenterRedPalindrome c
    · exact h2 c e edge hcol hp hav
    · exact h3 c e true edge hcol (heq.symm.trans hcol) (fun _ => hp) clean hav
  · by_cases hk0 : k = 0
    · subst k
      exact h3 c e false edge hcol (heq.symm.trans hcol) (by simp) clean hav
    · exact h4 c k e edge (by omega) (by omega) hcol (heq.symm.trans hcol) hne clean hav

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
