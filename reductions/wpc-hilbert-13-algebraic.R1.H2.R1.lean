import OMAReductions.R_wpc_hilbert_13_algebraic_R1

namespace OMA.R_wpc_hilbert_13_algebraic_R1_H2_R1

open OMA.S_wpc_hilbert_13_algebraic

private lemma seven_mul_cases {d : ℕ} (hge : 7 ≤ d) (hdvd : 7 ∣ d) :
    d = 7 ∨ (14 ≤ d ∧ 7 ∣ d) := by
  obtain ⟨k, rfl⟩ := hdvd
  by_cases hk : k = 1
  · left; omega
  · right
    refine ⟨by omega, dvd_mul_right 7 k⟩

/-- No two-variable algebraic tower splitting `x^7 + a x^3 + b x^2 + c x + 1` realizes its
`7`-divisible jump in an exact septic step of relative degree `7`. -/
def H1 : Prop :=
  ¬ ∃ A B E : IntermediateField ℂ L,
      Relation.ReflTransGen TwoVariableStep (IntermediateField.adjoin ℂ (Set.range var)) A ∧
      TwoVariableStep A B ∧
      (IntermediateField.adjoin K (A : Set L)).relfinrank
        (IntermediateField.adjoin K (B : Set L)) = 7 ∧
      Relation.ReflTransGen TwoVariableStep B E ∧
      ∀ y, y ^ 7 + var 0 * y ^ 3 + var 1 * y ^ 2 + var 2 * y + 1 = 0 → y ∈ E

/-- No two-variable algebraic tower splitting `x^7 + a x^3 + b x^2 + c x + 1` realizes its
`7`-divisible jump in a proper multiple step of relative degree `14 ≤ d` with `7 ∣ d`. -/
def H2 : Prop :=
  ¬ ∃ A B E : IntermediateField ℂ L,
      Relation.ReflTransGen TwoVariableStep (IntermediateField.adjoin ℂ (Set.range var)) A ∧
      TwoVariableStep A B ∧
      (let d := (IntermediateField.adjoin K (A : Set L)).relfinrank
        (IntermediateField.adjoin K (B : Set L))
       14 ≤ d ∧ 7 ∣ d) ∧
      Relation.ReflTransGen TwoVariableStep B E ∧
      ∀ y, y ^ 7 + var 0 * y ^ 3 + var 1 * y ^ 2 + var 2 * y + 1 = 0 → y ∈ E

theorem main : H1 → H2 → OMA.R_wpc_hilbert_13_algebraic_R1.H2 := by
  intro h7 h14 hEx
  obtain ⟨A, B, E, hA, hAB, hd, hBE, hRoots⟩ := hEx
  dsimp only at hd
  rcases seven_mul_cases hd.1 hd.2 with heq | hge14
  · exact h7 ⟨A, B, E, hA, hAB, heq, hBE, hRoots⟩
  · exact h14 ⟨A, B, E, hA, hAB, hge14, hBE, hRoots⟩

end OMA.R_wpc_hilbert_13_algebraic_R1_H2_R1
