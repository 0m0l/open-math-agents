import OMAStatements.S_mo_331644
import Mathlib

namespace OMA.X331644
open OMA.S_mo_331644 Equiv

theorem red_of_false {α : Type} (L : List (α × Bool)) (hL : ∀ p ∈ L, p.2 = false) :
    FreeGroup.IsReduced L := by
  rw [FreeGroup.isReduced_iff_not_step]
  intro L2 h
  cases h with
  | not =>
    rename_i L₁ L₂ x b
    have h1 := hL (x, b) (by simp)
    have h2 := hL (x, !b) (by simp)
    simp only at h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)

theorem word_inj {k : ℕ} (σ τ : Perm (Fin k)) (h : inverseWord σ = inverseWord τ) : σ = τ := by
  have hr : ∀ ρ : Perm (Fin k), FreeGroup.IsReduced (List.ofFn fun i => (ρ i, false)) := by
    intro ρ
    apply red_of_false
    intro p hp
    rw [List.mem_ofFn] at hp
    obtain ⟨i, rfl⟩ := hp
    rfl
  have h2 := congrArg FreeGroup.toWord h
  simp only [inverseWord, FreeGroup.toWord_mk] at h2
  rw [(hr σ).reduce_eq, (hr τ).reduce_eq] at h2
  have h3 := List.ofFn_injective h2
  ext i
  have := congrFun h3 i
  simp only [Prod.mk.injEq] at this
  rw [this.1]

theorem laurent_ne (k : ℕ) : laurent k ≠ 0 := by
  intro h
  have h1 := congrArg (fun f => f.coeff (inverseWord (1 : Perm (Fin k)))) h
  simp only [laurent, MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply,
    MonoidAlgebra.coeff_single_apply, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply] at h1
  rw [Finset.sum_eq_single (1 : Perm (Fin k))] at h1
  · simp at h1
  · intro σ _ hσ
    rw [if_neg]
    intro he
    exact hσ (word_inj _ _ he)
  · intro h; exact absurd (Finset.mem_univ _) h

theorem alt_zero (n : ℕ) (x : Degree n → Mat n) : alternatingProduct x = 0 := by
  have e : alternatingProduct x =
      MultilinearMap.alternatization (MultilinearMap.mkPiAlgebraFin ℂ (n * n + 1) (Mat n)) x := by
    rw [MultilinearMap.alternatization_apply]
    rfl
  rw [e]
  apply AlternatingMap.map_linearDependent
  intro hli
  have := hli.fintype_card_le_finrank
  rw [Module.finrank_matrix] at this
  simp at this

end OMA.X331644

theorem OMA.solution : type_of% @OMA.S_mo_331644.main := by
  intro n hn
  refine ⟨OMA.X331644.laurent_ne _, fun X Y _ => OMA.X331644.alt_zero n _, ?_⟩
  exact ⟨fun _ => 1, fun _ => 0, fun _ => by simp⟩
