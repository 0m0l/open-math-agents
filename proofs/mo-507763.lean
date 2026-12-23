import OMAStatements.S_mo_507763
import Mathlib

open OMA.S_mo_507763 in
theorem OMA.solution : type_of% @OMA.S_mo_507763.main := by
  have inf_of : ∀ α : Type, IsInfinite α → Infinite α := by
    intro α h
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact (h (Nat.card α)).false (Finite.equivFin α)
  have ded_of : ∀ α : Type, Infinite α → IsDedekindInfinite α :=
    fun α _ => ⟨Infinite.natEmbedding α, (Infinite.natEmbedding α).injective⟩
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro α h1 h2
    by_cases hfin : Finite α
    · exfalso
      obtain ⟨β, ⟨e⟩⟩ := h1
      obtain ⟨γ, ⟨e'⟩⟩ := h2
      haveI : Finite β := Finite.of_injective (fun b => e.symm (Sum.inl b))
        (e.symm.injective.comp Sum.inl_injective)
      haveI : Finite γ := Finite.of_injective (fun c => e'.symm (Sum.inl c))
        (e'.symm.injective.comp Sum.inl_injective)
      have c1 : Nat.card α = Nat.card β + Nat.card β := by rw [Nat.card_congr e, Nat.card_sum]
      have c2 : Nat.card (Option α) = Nat.card γ + Nat.card γ := by
        rw [Nat.card_congr e', Nat.card_sum]
      have c3 : Nat.card (Option α) = Nat.card α + 1 := Finite.card_option
      omega
    · exact ded_of α (not_finite_iff_infinite.mp hfin)
  · intro hP
    refine ⟨fun α hα => ded_of α (inf_of α hα), ?_, ?_⟩
    · intro α hα
      obtain ⟨β, ⟨e⟩⟩ := hP α hα
      have hβ : IsInfinite β := fun n =>
        ⟨fun f => (hα (n + n)).false (e.trans ((Equiv.sumCongr f f).trans finSumFinEquiv))⟩
      exact ⟨β, β, hβ, hβ, ⟨e⟩⟩
    · intro α k hα
      haveI := inf_of α hα
      refine ⟨α, Cardinal.eq.mp ?_⟩
      simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_fin]
      have hk : ((2 ^ k : ℕ) : Cardinal) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k (by norm_num))
      exact (Cardinal.mul_eq_right (Cardinal.aleph0_le_mk α)
        ((Cardinal.nat_lt_aleph0 _).le.trans (Cardinal.aleph0_le_mk α)) hk).symm
  · intro n
    exact ⟨Fin n, ⟨(finCongr (two_mul n)).trans finSumFinEquiv.symm⟩⟩
  · intro n h
    obtain ⟨β, ⟨e⟩⟩ := h
    haveI : Finite β := Finite.of_injective (fun b => e.symm (Sum.inl b))
      (e.symm.injective.comp Sum.inl_injective)
    have c1 : Nat.card (Fin (2 * n + 1)) = Nat.card β + Nat.card β := by
      rw [Nat.card_congr e, Nat.card_sum]
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at c1
    omega
  · intro n
    exact ⟨fun e => Finite.false (Finite.of_equiv (Fin n) e.symm)⟩
  · exact ⟨ℕ, ⟨Equiv.natSumNatEquivNat.symm⟩⟩
  · exact ⟨id, Function.injective_id⟩
