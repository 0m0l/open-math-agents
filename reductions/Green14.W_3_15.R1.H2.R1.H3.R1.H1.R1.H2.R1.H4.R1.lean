import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-!
# Four forbidden-progression certificates on the extended interval

The four obligations partition the first red site among the even cells 56
through 82, with one further profile when all these cells are blue. Cases of
comparable verified tree size are grouped. Each obligation produces a complete
red triple or blue progression of length fifteen on 218 cells. The endpoint
argument adapts @minimumnz's registered first-red proof. The immediate P110
parent reduction is by @gw2dzs2c2b-oss.
https://github.com/lefttosolve2/open-math-agents/blob/eb5087d11701505e9f505648947bec3ac412dfe2/proofs/Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H4.R1.H3.lean
-/

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1

def H1 : Prop :=
  ∀ c : Nat → Bool,
    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →
    ((c 56 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = true)) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool,
    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →
    ((c 56 = false ∧ c 58 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = true)) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def H3 : Prop :=
  ∀ c : Nat → Bool,
    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →
    ((c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = false ∧ c 72 = false ∧ c 74 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = false ∧ c 72 = false ∧ c 74 = false ∧ c 76 = false ∧ c 78 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = false ∧ c 72 = false ∧ c 74 = false ∧ c 76 = false ∧ c 78 = false ∧ c 80 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = false ∧ c 72 = false ∧ c 74 = false ∧ c 76 = false ∧ c 78 = false ∧ c 80 = false ∧ c 82 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = false ∧ c 72 = false ∧ c 74 = false ∧ c 76 = false ∧ c 78 = false ∧ c 80 = false ∧ c 82 = false)) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def H4 : Prop :=
  ∀ c : Nat → Bool,
    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →
    ((c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = false ∧ c 72 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = false ∧ c 72 = false ∧ c 74 = false ∧ c 76 = true)) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 r hr108 hrp hmid h3ap h15ap h97 h103
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else false
  have hn : ¬ (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b) := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3ap ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hct := hap ⟨2, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq217] at hct
        simp [c] at hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 14 * d < 217
      · apply h15ap ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 14 := by omega
        have hct := hap t ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 14 * d = 217 := by omega
        have hd16 : d < 16 := by omega
        apply hno
        refine ⟨⟨d, hd16⟩, hd, fun t => ?_⟩
        have ht14 : t.val < 14 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht14)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 14 * d := Nat.mul_lt_mul_of_pos_right ht14 hd
          omega
        have hsub : 217 - (14 - t.val) * d = a + t.val * d := by
          have hmul : (14 - t.val) * d = 14 * d - t.val * d := Nat.sub_mul 14 t.val d
          have htle : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  have e108 : c 108 = true := hr108
  have e110 : c 110 = true := hrp
  have e97 : c 97 = false := h97
  have e103 : c 103 = false := h103
  have e109 : c 109 = false := hmid (109 : Fin 217) (by decide) (by decide)
  have e217 : c 217 = false := rfl
  apply hn
  cases x56 : c 56 with
  | true => exact h1 c e108 e110 e97 e103 e109 e217 (Or.inl x56)
  | false =>
    cases x58 : c 58 with
    | true => exact h2 c e108 e110 e97 e103 e109 e217 (Or.inl ⟨x56, x58⟩)
    | false =>
      cases x60 : c 60 with
      | true => exact h1 c e108 e110 e97 e103 e109 e217 (Or.inr ⟨x56, x58, x60⟩)
      | false =>
        cases x62 : c 62 with
        | true => exact h2 c e108 e110 e97 e103 e109 e217 (Or.inr ⟨x56, x58, x60, x62⟩)
        | false =>
          cases x64 : c 64 with
          | true => exact h3 c e108 e110 e97 e103 e109 e217 (Or.inl ⟨x56, x58, x60, x62, x64⟩)
          | false =>
            cases x66 : c 66 with
            | true => exact h4 c e108 e110 e97 e103 e109 e217 (Or.inl ⟨x56, x58, x60, x62, x64, x66⟩)
            | false =>
              cases x68 : c 68 with
              | true => exact h3 c e108 e110 e97 e103 e109 e217 (Or.inr (Or.inl ⟨x56, x58, x60, x62, x64, x66, x68⟩))
              | false =>
                cases x70 : c 70 with
                | true => exact h4 c e108 e110 e97 e103 e109 e217 (Or.inr (Or.inl ⟨x56, x58, x60, x62, x64, x66, x68, x70⟩))
                | false =>
                  cases x72 : c 72 with
                  | true => exact h4 c e108 e110 e97 e103 e109 e217 (Or.inr (Or.inr (Or.inl ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72⟩)))
                  | false =>
                    cases x74 : c 74 with
                    | true => exact h3 c e108 e110 e97 e103 e109 e217 (Or.inr (Or.inr (Or.inl ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74⟩)))
                    | false =>
                      cases x76 : c 76 with
                      | true => exact h4 c e108 e110 e97 e103 e109 e217 (Or.inr (Or.inr (Or.inr ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74, x76⟩)))
                      | false =>
                        cases x78 : c 78 with
                        | true => exact h3 c e108 e110 e97 e103 e109 e217 (Or.inr (Or.inr (Or.inr (Or.inl ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74, x76, x78⟩))))
                        | false =>
                          cases x80 : c 80 with
                          | true => exact h3 c e108 e110 e97 e103 e109 e217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74, x76, x78, x80⟩)))))
                          | false =>
                            cases x82 : c 82 with
                            | true => exact h3 c e108 e110 e97 e103 e109 e217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74, x76, x78, x80, x82⟩))))))
                            | false =>
                              exact h3 c e108 e110 e97 e103 e109 e217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74, x76, x78, x80, x82⟩))))))

end OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
