import OMAStatements.S_mo_325014
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_325014.main := by
  intro p hp a b c d e f
  set Q : MvPolynomial (Fin 3) (ZMod p) :=
    C a * X 0 ^ 2 + C b * X 1 ^ 2 + C c * X 2 ^ 2 + C d * (X 0 * X 1) + C e * (X 0 * X 2) +
      C f * (X 1 * X 2) with hQ
  have hhom : Q.IsHomogeneous 2 := by
    have hx : ∀ i j : Fin 3, ((X i * X j : MvPolynomial (Fin 3) (ZMod p))).IsHomogeneous 2 :=
      fun i j => (isHomogeneous_X (ZMod p) i).mul (isHomogeneous_X (ZMod p) j)
    refine ((((((isHomogeneous_X_pow 0 2).C_mul a).add ((isHomogeneous_X_pow 1 2).C_mul b)).add
      ((isHomogeneous_X_pow 2 2).C_mul c)).add ((hx 0 1).C_mul d)).add ((hx 0 2).C_mul e)).add
      ((hx 1 2).C_mul f)
  have hdeg : Q.totalDegree < Fintype.card (Fin 3) := by
    have := hhom.totalDegree_le; simp; omega
  have hCW := char_dvd_card_solutions (K := ZMod p) p hdeg
  rw [Fintype.card_subtype] at hCW
  set Z := Finset.univ.filter (fun x : Fin 3 → ZMod p => eval x Q = 0) with hZ
  have h0 : (0 : Fin 3 → ZMod p) ∈ Z := by simp [hZ, hQ]
  have hpos : 0 < Z.card := Finset.card_pos.2 ⟨0, h0⟩
  have h2 : 1 < Z.card := lt_of_lt_of_le hp.out.one_lt (Nat.le_of_dvd hpos hCW)
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 h2
  have : ∃ w ∈ Z, w ≠ 0 := by
    by_cases h : u = 0
    · exact ⟨v, hv, fun hv0 => huv (h.trans hv0.symm)⟩
    · exact ⟨u, hu, h⟩
  obtain ⟨w, hw, hw0⟩ := this
  refine ⟨w 0, w 1, w 2, ?_, ?_⟩
  · by_contra hc
    push_neg at hc
    apply hw0; funext i; fin_cases i <;> simp [hc.1, hc.2.1, hc.2.2]
  · have := (Finset.mem_filter.1 hw).2
    simp [hQ] at this
    linear_combination this
