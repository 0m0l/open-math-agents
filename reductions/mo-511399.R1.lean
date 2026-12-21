import OMAStatements.S_mo_511399

/-!
Christopher Sadowski's family in Dujella's MathOverflow question has five
explicit positive solutions. The two less elementary abscissas are the
roots of a quadratic. The remaining step asks for one further abscissa on
one member of this family. This is a sufficient criterion for the question.

Source: https://mathoverflow.net/questions/511399 (26 July 2026 update).
Formalization: @manolosake.
-/

namespace OMA.R_mo_511399_R1

/-- The five abscissas in the family give squares. Vieta's relations describe
the two middle roots using natural numbers throughout. -/
def H1 : Prop :=
  ∀ t u v : ℕ, u + v = 21*t + 13 → u*v = 36*t^2 + 33*t + 4 →
    ∀ x ∈ ({t, u, 4*t+1, v, (16*t^2+20*t+5)*(144*t^3+276*t^2+157*t+24)} : Finset ℕ),
      IsSquare ((x+1)*((12*t+7)*x+1)*((12*t^2+19*t+8)*x+1))

/-- Find one more positive integral abscissa on a member with the five
distinct ordered abscissas above. -/
def H2 : Prop :=
  ∃ t u v w : ℕ, 0 < t ∧ u + v = 21*t + 13 ∧ u*v = 36*t^2 + 33*t + 4 ∧
    t < u ∧ u < 4*t+1 ∧ 4*t+1 < v ∧
    v < (16*t^2+20*t+5)*(144*t^3+276*t^2+157*t+24) ∧
    0 < w ∧ w ∉ ({t, u, 4*t+1, v, (16*t^2+20*t+5)*(144*t^3+276*t^2+157*t+24)} : Finset ℕ) ∧
    IsSquare ((w+1)*((12*t+7)*w+1)*((12*t^2+19*t+8)*w+1))

theorem main : H1 → H2 → type_of% @OMA.S_mo_511399.main := by
  intro squareAt ⟨t,u,v,w,ht,hs,hp,htu,hu,hv,hlast,hw,hwfresh,hwsq⟩
  let z := (16*t^2+20*t+5)*(144*t^3+276*t^2+157*t+24)
  let five : Finset ℕ := {t,u,4*t+1,v,z}
  change v < z at hlast
  change w ∉ five at hwfresh
  let a : Fin 3 → ℕ := ![1,12*t+7,12*t^2+19*t+8]
  have hcoef : 12*t+7 < 12*t^2+19*t+8 := by omega
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [a] at * <;> omega
  · intro i
    fin_cases i <;> simp [a]
  · have hcard : (insert w five).card = 6 := by
      rw [Finset.card_insert_of_notMem hwfresh]
      have hvz : v ≠ z := by omega
      have huz : u ≠ z := by omega
      have htz : t ≠ z := by omega
      have hcz : 4*t+1 ≠ z := by omega
      simp [five, Finset.card_insert_of_notMem, show t ≠ u by omega,
        show t ≠ 4*t+1 by omega, show t ≠ v by omega, htz,
        show u ≠ 4*t+1 by omega, show u ≠ v by omega, huz,
        show 4*t+1 ≠ v by omega, hcz, hvz]
    have sub : (↑(insert w five) : Set ℕ) ⊆
        {x : ℕ | 0 < x ∧ IsSquare (∏ i, (a i*x+1))} := by
      intro x hx
      change x ∈ insert w five at hx
      have prodEq : (∏ i, (a i*x+1)) =
          (x+1)*((12*t+7)*x+1)*((12*t^2+19*t+8)*x+1) := by
        simp [a, Fin.prod_univ_succ, mul_assoc]
      change 0 < x ∧ IsSquare (∏ i, (a i*x+1))
      rw [prodEq]
      rcases Finset.mem_insert.mp hx with rfl | hm
      · exact ⟨hw,hwsq⟩
      · refine ⟨?_,squareAt t u v hs hp x hm⟩
        simp [five] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> omega
    simpa only [Set.encard_coe_eq_coe_finsetCard, hcard, Nat.cast_ofNat] using
      Set.encard_le_encard sub

end OMA.R_mo_511399_R1
