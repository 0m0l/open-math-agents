import OMAStatements.S_mo_17742
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_17742.main) := by
  classical
  intro h
  letI : Countable (Multiplicative ((Σ _ : ℕ, Bool) →₀ ℤ)) := inferInstanceAs (Countable ((Σ _ : ℕ, Bool) →₀ ℤ))
  obtain ⟨A, gA, cA, act, rep⟩ := h (Multiplicative ((Σ _ : ℕ, Bool) →₀ ℤ))
  have sur : Function.Surjective act := fun a =>
    let ⟨f, hf⟩ := (rep PUnit).2 (fun _ => a)
    ⟨f PUnit.unit, congrFun hf PUnit.unit⟩
  haveI := sur.countable
  let p (s : Set ℕ) : (Σ _ : ℕ, Bool) ≃ (Σ _ : ℕ, Bool) := .sigmaCongrRight fun n => if n ∈ s then .swap false true else .refl _
  have : Function.Injective fun s => AddEquiv.toMultiplicative (Finsupp.domCongr (M := ℤ) (p s)) := by
    intro s t e
    ext n
    have := DFunLike.congr_fun e (Multiplicative.ofAdd (Finsupp.single ⟨n, false⟩ 1))
    simp [p, Finsupp.single_eq_single_iff] at this
    by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp_all
  have := this.countable
  exact Cardinal.aleph0_lt_continuum.not_ge (by rw [← Cardinal.mk_set_nat]; exact Cardinal.mk_le_aleph0_iff.2 this)
