import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1

/-!
Partition the three oriented central words `[1, 2, 3]` at index `i = 3` into four
sub-hypotheses, isolating `w = 1` and `w = 2` and splitting `w = 3` on cell `94`:
* `H1`: `w = 1`
* `H2`: `w = 2`
* `H3`: `w = 3` with `c 94 = true`
* `H4`: `w = 3` with `c 94 = false`
-/

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1

private def Central (c : Nat → Bool) (i w : Nat) : Prop :=
  c (110 + i) = false ∧ c (127 - i) = false ∧
  (∀ j < i, c (110 + j) ≠ c (127 - j)) ∧
  (∀ j < i, c (110 + j) = w.testBit j)

private def Avoids (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val + (if b then 2 else 15) * d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b

private def Windows (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (n o : Nat), n = 233 ∨ n = 238 → o + n ≤ 238 →
    ∃ a d : Fin 238, 0 < d.val ∧ 2 * a.val + (if b then 2 else 15) * d.val < n ∧
      ∀ t ≤ (if b then 2 else 15),
        c (o + (a.val + t * d.val)) = b ∨ c (o + (n - 1 - (a.val + t * d.val))) = b

/-- Exclude oriented central word `w = 1` at index `i = 3`. -/
def H1 : Prop :=
  ∀ c : Nat → Bool, Central c 3 1 → Avoids c → Windows c → False

/-- Exclude oriented central word `w = 2` at index `i = 3`. -/
def H2 : Prop :=
  ∀ c : Nat → Bool, Central c 3 2 → Avoids c → Windows c → False

/-- Exclude oriented central word `w = 3` at index `i = 3` with `c 94 = true`. -/
def H3 : Prop :=
  ∀ c : Nat → Bool, Central c 3 3 → c 94 = true → Avoids c → Windows c → False

/-- Exclude oriented central word `w = 3` at index `i = 3` with `c 94 = false`. -/
def H4 : Prop :=
  ∀ c : Nat → Bool, Central c 3 3 → c 94 = false → Avoids c → Windows c → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 c w hw hcent havoid hwin
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact h1 c hcent havoid hwin
  · exact h2 c hcent havoid hwin
  · cases hc94 : c 94 with
    | true => exact h3 c hcent hc94 havoid hwin
    | false => exact h4 c hcent hc94 havoid hwin

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1
