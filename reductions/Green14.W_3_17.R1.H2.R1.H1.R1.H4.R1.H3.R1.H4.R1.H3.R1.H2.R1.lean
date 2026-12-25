import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1

-- Credit: @bigdegenenergy

/-!
Exclude reflection agreement on the central part of a 255-cell window
when either position 11 cells from the center is red. Apply this condition
to every translated window, then split by the parity of the last red cell.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1

private def Avoid (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Nat), 0 < d → a + (if b then 2 else 16) * d < 279 →
    ¬ ∀ t : Nat, t ≤ (if b then 2 else 16) → c (a + t * d) = b

private def NearMirror (c : Nat → Bool) : Prop :=
  ∀ i : Nat, 23 ≤ i → i ≤ 255 → c (278 - i) = c i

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

private def Obstruction (c : Nat → Bool) : Prop :=
  ∃ p ∈ patterns, ∃ s d : Nat, 0 < d ∧ s + p.1 * d < 279 ∧
    ∀ i ∈ p.2, c (s + i * d) = true

private def mirror (c : Nat → Bool) (i : Nat) : Bool := c (278 - i)

private def Clean (c : Nat → Bool) : Prop := ¬ Obstruction c ∧ ¬ Obstruction (mirror c)

private def Edge (c : Nat → Bool) (e : Nat) : Prop :=
  274 ≤ e ∧ e ≤ 277 ∧ c e = true ∧ ∀ j : Nat, e < j → j < 279 → c j = false

private def WindowAvoid (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Nat), 0 < d → 12 ≤ a → a + (if b then 2 else 16) * d ≤ 266 →
    ¬ ∀ t : Nat, t ≤ (if b then 2 else 16) → c (a + t * d) = b

private def WindowMismatch (c : Nat → Bool) : Prop :=
  ∀ s : Nat, s ≤ 24 → (c (s + 116) = true ∨ c (s + 138) = true) →
    ∃ i : Nat, 11 ≤ i ∧ i ≤ 243 ∧ c (s + (254 - i)) ≠ c (s + i)

private theorem window_mismatch (h : ∀ q : Nat → Bool, q 128 = true → q 150 = true → NearMirror q → WindowAvoid q → False)
    {c : Nat → Bool} (ha : Avoid c) :
    WindowMismatch c := by
  intro s hs hr
  by_contra! hall
  let q : Nat → Bool := fun x => c (s + (x - 12))
  have hsym : NearMirror q := by
    intro i hlow hhigh
    change c (s + (278 - i - 12)) = c (s + (i - 12))
    rw [show 278 - i - 12 = 254 - (i - 12) by omega]
    exact hall (i - 12) (by omega) (by omega)
  have hm : q 150 = q 128 := hsym 128 (by decide) (by decide)
  have hl : q 128 = true := by
    rcases hr with hr | hr
    · exact hr
    · exact hm.symm.trans hr
  have hw : WindowAvoid q := by
    intro b a d hd hlo hhi hmono
    apply ha b (s + (a - 12)) d hd (by omega)
    intro t ht
    have he := hmono t ht
    change c (s + (a + t * d - 12)) = b at he
    rwa [show a + t * d - 12 = a - 12 + t * d by omega, ← Nat.add_assoc] at he
  exact h q hl (hm.trans hl) hsym hw

def H1 : Prop :=
  ∀ c : Nat → Bool, c 128 = true → c 150 = true → NearMirror c → WindowAvoid c → False

def H2 : Prop :=
  ∀ (c : Nat → Bool) (e : Nat), Edge c e → e % 2 = 0 →
    c 128 = true → c 150 = true → WindowMismatch c → Clean c → Avoid c → False

def H3 : Prop :=
  ∀ (c : Nat → Bool) (e : Nat), Edge c e → e % 2 = 1 →
    c 128 = true → c 150 = true → WindowMismatch c → Clean c → Avoid c → False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 h3 c e hedge hl hr _ hclean hav
  have hm := window_mismatch h1 (c := c) hav
  by_cases hp : e % 2 = 0
  · exact h2 c e hedge hp hl hr hm hclean hav
  · exact h3 c e hedge (by omega) hl hr hm hclean hav

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1
