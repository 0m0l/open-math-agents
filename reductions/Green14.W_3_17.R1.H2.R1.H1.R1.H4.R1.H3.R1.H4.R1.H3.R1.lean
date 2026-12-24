import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1

-- Credit: @bigdegenenergy

/-!
Separate the reflection-symmetric boards from the two colors of asymmetric
outer agreement. Reflection reduces the symmetric search to 140 cells.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1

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

private def Symmetric (c : Nat → Bool) : Prop :=
  ∀ i : Nat, i < 279 → c (278 - i) = c i

/-- Reflection identifies the two halves of the board. -/
def H1 : Prop :=
  ∀ (c : Nat → Bool), Symmetric c → Avoid c → False

/-- Asymmetric boards with red outer agreement. -/
def H2 : Prop :=
  ∀ (c : Nat → Bool) (e : Nat), Edge c e → c 128 = true → c 150 = true →
    ¬ Symmetric c → Clean c → Avoid c → False

/-- Asymmetric boards with blue outer agreement. -/
def H3 : Prop :=
  ∀ (c : Nat → Bool) (e : Nat), Edge c e → c 128 = false → c 150 = false →
    ¬ Symmetric c → Clean c → Avoid c → False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2 h3 c e b he hl hr _ hclean hav
  by_cases hs : Symmetric c
  · exact h1 c hs hav
  · cases b with
    | true => exact h2 c e he hl hr hs hclean hav
    | false => exact h3 c e he hl hr hs hclean hav

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1
