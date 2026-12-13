import OMAStatements.S_mo_428596
import Mathlib

def OMA.Q8p.Pb (x y g : QuaternionGroup 2) : Bool :=
  decide (g = 1 ∨ g = x * y ∨ g = (x * y) ^ 2 ∨ g = (x * y) ^ 3)

set_option maxRecDepth 100000 in
lemma OMA.Q8p.key : ∀ x y g h : QuaternionGroup 2, x ^ 2 ≠ 1 → y ^ 2 ≠ 1 → y ≠ x → y ≠ x⁻¹ →
    ((g ≠ h ∧ ((g⁻¹ * h = x ∨ g⁻¹ * h = x⁻¹ ∨ g⁻¹ * h = y ∨ g⁻¹ * h = y⁻¹) ∨
      (h⁻¹ * g = x ∨ h⁻¹ * g = x⁻¹ ∨ h⁻¹ * g = y ∨ h⁻¹ * g = y⁻¹))) ↔
      (OMA.Q8p.Pb x y g = true ↔ ¬ OMA.Q8p.Pb x y h = true)) := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma OMA.Q8p.card : ∀ x y : QuaternionGroup 2, x ^ 2 ≠ 1 → y ^ 2 ≠ 1 → y ≠ x → y ≠ x⁻¹ →
    (Finset.univ.filter (fun g => OMA.Q8p.Pb x y g = true)).card = 4 ∧
    (Finset.univ.filter (fun g => ¬ OMA.Q8p.Pb x y g = true)).card = 4 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_428596.main := by
  intro x y hx hy hyx hyx'
  have hx2 : x ^ 2 ≠ 1 := fun h => by
    have := orderOf_dvd_of_pow_eq_one h
    rw [hx] at this
    norm_num at this
  have hy2 : y ^ 2 ≠ 1 := fun h => by
    have := orderOf_dvd_of_pow_eq_one h
    rw [hy] at this
    norm_num at this
  have core : ∀ g h, (OMA.S_mo_428596.cayley x y).Adj g h ↔
      (OMA.Q8p.Pb x y g = true ↔ ¬ OMA.Q8p.Pb x y h = true) := by
    intro g h
    rw [OMA.S_mo_428596.cayley, SimpleGraph.fromRel_adj]
    exact OMA.Q8p.key x y g h hx2 hy2 hyx hyx'
  obtain ⟨hc1, hc2⟩ := OMA.Q8p.card x y hx2 hy2 hyx hyx'
  have e1 : {g // OMA.Q8p.Pb x y g = true} ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hc1)
  have e2 : {g // ¬ OMA.Q8p.Pb x y g = true} ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hc2)
  let e : QuaternionGroup 2 ≃ Fin 4 ⊕ Fin 4 :=
    (Equiv.sumCompl (fun g => OMA.Q8p.Pb x y g = true)).symm.trans (Equiv.sumCongr e1 e2)
  refine ⟨⟨e, ?_⟩⟩
  intro g h
  rw [core]
  by_cases hg : OMA.Q8p.Pb x y g = true <;> by_cases hh : OMA.Q8p.Pb x y h = true <;>
    simp [e, hg, hh, Equiv.sumCompl_symm_apply_of_pos, Equiv.sumCompl_symm_apply_of_neg]
