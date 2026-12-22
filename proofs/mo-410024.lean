import OMAStatements.S_mo_410024
import Mathlib

namespace OMA.H2_mo_410024
open OMA.S_mo_410024

lemma not_irr {W : Type*} {n : ℕ} (χ : Fin n → W → ℂ) (U : Submodule ℂ (Fin n → ℂ)) :
    ¬ IrrSymp χ U := by
  classical
  rintro ⟨hne, hst, hirr, B, halt, hnd, -⟩
  have hP : ∃ k, ∃ x ∈ U, x ≠ 0 ∧ (Finset.univ.filter (fun j => x j ≠ 0)).card = k := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨_, x, hx, hx0, rfl⟩
  obtain ⟨x, hxU, hx0, hxk⟩ := Nat.find_spec hP
  -- eigen property
  have heig : ∀ w, ∃ c : ℂ, act χ w x = c • x := by
    intro w
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra h
      push Not at h
      exact hx0 (funext h)
    refine ⟨χ j w, ?_⟩
    by_contra hne'
    set y := act χ w x - χ j w • x with hy
    have hyU : y ∈ U := U.sub_mem (hst w x hxU) (U.smul_mem _ hxU)
    have hy0 : y ≠ 0 := sub_ne_zero.mpr hne'
    have hsub : (Finset.univ.filter (fun i => y i ≠ 0)) ⊂
        (Finset.univ.filter (fun i => x i ≠ 0)) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨j, by simp [hj], ?_⟩
        simp [hy, act]
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        intro hxi
        apply hi
        simp [hy, act, hxi]
    have hlt := Finset.card_lt_card hsub
    rw [hxk] at hlt
    exact Nat.find_min hP hlt ⟨y, hyU, hy0, rfl⟩
  set V : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ {x} with hV
  have hVst : Stable χ V := by
    intro w z hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    obtain ⟨c, hc⟩ := heig w
    have : act χ w (a • x) = a • act χ w x := by
      funext i; simp [act]; ring
    rw [this, hc, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨a * c, rfl⟩
  have hVU : V ≤ U := by
    rw [hV, Submodule.span_le]; simpa using hxU
  rcases hirr V hVU hVst with h | h
  · apply hx0
    have : x ∈ V := Submodule.mem_span_singleton_self x
    rw [h] at this
    simpa using this
  · have hx' := hnd ⟨x, hxU⟩ (by
      intro y
      have hyV : (y : Fin n → ℂ) ∈ V := by rw [h]; exact y.2
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hyV
      have : y = a • (⟨x, hxU⟩ : U) := by
        ext1; simp [ha]
      rw [this, map_smul, halt, smul_zero])
    apply hx0
    have := congrArg Subtype.val hx'
    simpa using this

end OMA.H2_mo_410024

theorem OMA.solution : type_of% @OMA.S_mo_410024.main := by
  intro W n χ I S _ _ _ h hS
  have hI : IsEmpty I := by
    constructor
    intro i
    obtain ⟨U, hU⟩ := h i
    exact OMA.H2_mo_410024.not_irr χ U hU
  rw [hS, Fintype.card_eq_zero, pow_zero]
