import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1

/-!
Split the two remaining oriented central words `w ∈ [2, 3]` at index `i = 4` into four
sub-hypotheses by branching `w = 3` on cell `128` and `w = 2` on cell `70`:
* `H1`: `w = 3` with `c 128 = true`
* `H2`: `w = 3` with `c 128 = false`
* `H3`: `w = 2` with `c 70 = true`
* `H4`: `w = 2` with `c 70 = false`
-/

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1

private def Central (c : Nat → Bool) (i w : Nat) : Prop :=
  c (110 + i) = false ∧ c (127 - i) = false ∧
  (∀ j < i, c (110 + j) ≠ c (127 - j)) ∧
  (∀ j < i, c (110 + j) = w.testBit j)

private def Avoids (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val + (if b then 2 else 15) * d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b

/-- Exclude `i = 4, w = 3` with `c 128 = true`. -/
def H1 : Prop :=
  ∀ c : Nat → Bool, Central c 4 3 → c 128 = true → Avoids c → False

/-- Exclude `i = 4, w = 3` with `c 128 = false`. -/
def H2 : Prop :=
  ∀ c : Nat → Bool, Central c 4 3 → c 128 = false → Avoids c → False

/-- Exclude `i = 4, w = 2` with `c 70 = true`. -/
def H3 : Prop :=
  ∀ c : Nat → Bool, Central c 4 2 → c 70 = true → Avoids c → False

/-- Exclude `i = 4, w = 2` with `c 70 = false`. -/
def H4 : Prop :=
  ∀ c : Nat → Bool, Central c 4 2 → c 70 = false → Avoids c → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 c w hw hcent havoid
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · cases hc70 : c 70 with
    | true => exact h3 c hcent hc70 havoid
    | false => exact h4 c hcent hc70 havoid
  · cases hc128 : c 128 with
    | true => exact h1 c hcent hc128 havoid
    | false => exact h2 c hcent hc128 havoid

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1
