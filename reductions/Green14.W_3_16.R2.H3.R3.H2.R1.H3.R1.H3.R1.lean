import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1

/-!
Partition the five oriented central words `[2, 3, 4, 5, 6]` at index `i = 4` into four
sub-hypotheses isolating the three medium words `6`, `4`, `5` and grouping `[2, 3]`:
* `H1`: `w = 6`
* `H2`: `w = 4`
* `H3`: `w = 5`
* `H4`: `w ∈ [2, 3]`
-/

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1

private def Central (c : Nat → Bool) (i w : Nat) : Prop :=
  c (110 + i) = false ∧ c (127 - i) = false ∧
  (∀ j < i, c (110 + j) ≠ c (127 - j)) ∧
  (∀ j < i, c (110 + j) = w.testBit j)

private def Avoids (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val + (if b then 2 else 15) * d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b

/-- Exclude oriented central word `w = 6` at index `i = 4`. -/
def H1 : Prop :=
  ∀ c : Nat → Bool, Central c 4 6 → Avoids c → False

/-- Exclude oriented central word `w = 4` at index `i = 4`. -/
def H2 : Prop :=
  ∀ c : Nat → Bool, Central c 4 4 → Avoids c → False

/-- Exclude oriented central word `w = 5` at index `i = 4`. -/
def H3 : Prop :=
  ∀ c : Nat → Bool, Central c 4 5 → Avoids c → False

/-- Exclude oriented central words `w ∈ [2, 3]` at index `i = 4`. -/
def H4 : Prop :=
  ∀ (c : Nat → Bool) (w : Nat), w ∈ ([2, 3] : List Nat) →
    Central c 4 w → Avoids c → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 c w hw hcent havoid
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact h4 c 2 (by decide) hcent havoid
  · exact h4 c 3 (by decide) hcent havoid
  · exact h2 c hcent havoid
  · exact h3 c hcent havoid
  · exact h1 c hcent havoid

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1
