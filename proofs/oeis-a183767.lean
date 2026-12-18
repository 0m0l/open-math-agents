import OMAStatements.S_oeis_a183767

open Finset OMA.S_oeis_a183767

theorem OMA.solution : type_of% @OMA.S_oeis_a183767.main := by
  intro n _
  have h01 : ∀ x : ZMod 2, x = 0 ↔ ¬x = 1 := by decide
  have hc : ∀ D : Fin n × Fin 4 → ZMod 2, #{p | D p = 0} + #{p | D p = 1} = 4 * n := fun D => by
    simp_rw [h01]; rw [add_comm, card_filter_add_card_filter_not]; simp [mul_comm]
  let φ := fun B : Fin (n + 1) → Fin 5 → ZMod 2 => (B 0, fun i : Fin n => B i.succ 0, subblockParity n B)
  have hφ : φ.Bijective := by
    refine (Fintype.bijective_iff_injective_and_card φ).2 ⟨fun B C h => ?_, by
      simp [Fintype.card_pi, pow_succ']; rw [pow_mul', ← mul_pow]; rfl⟩
    simp only [φ, Prod.mk.injEq, funext_iff] at h
    obtain ⟨h0, h1, h2⟩ := h
    funext ⟨i, hi⟩ ⟨j, hj⟩
    induction i generalizing j with
    | zero => exact h0 ⟨j, hj⟩
    | succ i ih =>
      induction j with
      | zero => exact h1 ⟨i, by omega⟩
      | succ j ihj =>
        have := h2 (⟨i, by omega⟩, ⟨j, by omega⟩)
        simp only [subblockParity] at this
        rw [ih (by omega) j (by omega), ih (by omega) (j + 1) hj, ihj (by omega)] at this
        exact add_left_cancel this
  rw [a, rawCount, card_equiv (Equiv.ofBijective φ hφ) (t := univ ×ˢ univ ×ˢ
    univ.filter fun D : Fin n × Fin 4 → ZMod 2 => #{p | D p = 0} = #{p | D p = 1}) fun B => by simp [φ],
    card_product, card_product, card_nbij' (t := powersetCard (2 * n) univ) (fun D : Fin n × Fin 4 → ZMod 2 => ({p | D p = 1} : Finset _))
    (fun S p => if p ∈ S then 1 else 0) ?_ ?_ ?_ ?_]
  · simp [card_powersetCard, Fintype.card_pi, mul_comm n 4]
  · intro D hD; have := hc D; simp_all [mem_powersetCard]; omega
  · intro S hS; have := hc fun p => if p ∈ S then 1 else 0; simp_all [mem_powersetCard]; omega
  · intro D _; funext p; by_cases h : D p = 1 <;> simp [h]; exact ((h01 _).2 h).symm
  · intro S _; ext; simp
