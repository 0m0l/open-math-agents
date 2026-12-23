import OMAStatements.S_mo_121018

open OMA.S_mo_121018

namespace OMA.P_mo_121018

lemma all_mul_top (k E : Type) [Field k] [Field E] [Algebra k E]
    (W : Submodule k E) (hn : W ≠ ⊥)
    (h : ∀ a : E, ∀ w ∈ W, a * w ∈ W) : W = ⊤ := by
  obtain ⟨w, hw, hw0⟩ := W.ne_bot_iff.mp hn
  apply top_unique
  intro v _
  have hv := h (v / w) w hw
  rwa [div_mul_cancel₀ _ hw0] at hv

def stabilizing (k E : Type) [Field k] [Field E] [Algebra k E]
    (W : Submodule k E) : Subalgebra k E where
  carrier := {a | ∀ w ∈ W, a * w ∈ W}
  zero_mem' := by intro w hw; simpa
  one_mem' := by intro w hw; simpa
  add_mem' := by
    intro a b ha hb w hw
    rw [add_mul]
    exact W.add_mem (ha w hw) (hb w hw)
  mul_mem' := by
    intro a b ha hb w hw
    rw [mul_assoc]
    exact ha _ (hb w hw)
  algebraMap_mem' := by
    intro a w hw
    rw [← Algebra.smul_def]
    exact W.smul_mem a hw

end OMA.P_mo_121018

open OMA.P_mo_121018

theorem OMA.solution : type_of% @OMA.S_mo_121018.main := by
  classical
  intro k E _ _ _ _ n hn hn2
  haveI : FiniteDimensional k E := Module.finite_of_finrank_pos (by omega)
  haveI : Finite E := Module.finite_of_finite k
  constructor
  · intro W h
    by_cases hW : W = ⊥
    · exact Or.inl hW
    · right
      apply all_mul_top k E W hW
      intro a w hw
      by_cases ha : a = 0
      · simp [ha]
      · exact h (Units.mk0 a ha) w hw
  · constructor
    · rintro ⟨V1, V2, hc, h1, h2, x, hx, hx1, hx2⟩ hp
      haveI : IsSimpleOrder (Subalgebra k E) :=
        Subalgebra.isSimpleOrder_of_finrank_prime k E (hn ▸ hp)
      let A := stabilizing k E V1
      have ha : (x : E) ∈ A := hx1
      rcases IsSimpleOrder.eq_bot_or_eq_top A with hb | ht
      · exact hx (Algebra.mem_bot.mp (hb ▸ ha))
      · have hV : V1 = ⊤ := all_mul_top k E V1 h1 (by
          intro a w hw
          have ha' : a ∈ A := by rw [ht]; trivial
          exact ha' w hw)
        exact h2 (eq_bot_of_top_isCompl (hV ▸ hc))
    · intro hp
      obtain ⟨d, hd, hd2, hdn⟩ := (Nat.not_prime_iff_exists_dvd_lt hn2).mp hp
      obtain ⟨p, hcp⟩ := CharP.exists k
      haveI : CharP k p := hcp
      haveI : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
      haveI : NeZero d := ⟨by omega⟩
      let L := FiniteField.Extension k p d
      have hL : Module.finrank k L = d := FiniteField.finrank_extension k p d
      obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := k) (K := L) (L := E) (by rw [hL, hn]; exact hd)
      let K := f.fieldRange
      have hK : Module.finrank k K = d := f.equivFieldRange.toLinearEquiv.finrank_eq.symm.trans hL
      have hKb : K ≠ ⊥ := by
        intro he
        have := IntermediateField.finrank_eq_one_iff.mpr he
        omega
      have hx : ∃ a : E, a ∈ K ∧ a ∉ Set.range (algebraMap k E) := by
        by_contra! hh
        apply hKb
        exact le_antisymm (fun a ha => IntermediateField.mem_bot.mpr (hh a ha)) bot_le
      obtain ⟨a, ha, ha'⟩ := hx
      have ha0 : a ≠ 0 := by
        intro he
        apply ha'
        exact ⟨0, by simp [he]⟩
      let U : Submodule K E := K ∙ (1 : E)
      have hU : U ≠ ⊥ := by
        intro he
        exact one_ne_zero (Submodule.span_singleton_eq_bot.mp he)
      have hUt : U ≠ ⊤ := by
        intro he
        have hh : Module.finrank K E = 1 := by
          have hh' : Module.finrank K U = 1 := finrank_span_singleton one_ne_zero
          rw [he, finrank_top] at hh'
          exact hh'
        have hmul := Module.finrank_mul_finrank k K E
        rw [hK, hh, hn, mul_one] at hmul
        omega
      obtain ⟨V, hc⟩ := Submodule.exists_isCompl U
      have hV : V ≠ ⊥ := fun h => hUt (eq_top_of_isCompl_bot (h ▸ hc))
      refine ⟨U.restrictScalars k, V.restrictScalars k, ?_, ?_, ?_,
        Units.mk0 a ha0, ha', ?_, ?_⟩
      · exact (Submodule.isCompl_restrictScalars_iff k).mpr hc
      · exact fun he => hU ((Submodule.restrictScalars_eq_bot_iff k K E).mp he)
      · exact fun he => hV ((Submodule.restrictScalars_eq_bot_iff k K E).mp he)
      · intro v hv
        exact U.smul_mem (⟨a, ha⟩ : K) hv
      · intro v hv
        exact V.smul_mem (⟨a, ha⟩ : K) hv
