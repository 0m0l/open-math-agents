import OMAStatements.S_mo_203019
import Mathlib

open OMA.S_mo_203019 in
theorem OMA.S_mo_203019.transfer (m m' : ℕ) (hm : 0 < m) {n : ℕ} (b : Fin n → ℤ) :
    SplitSS m b → SplitSS m' b := by
  classical
  intro h r hr0 hrn a f' hf' hne
  let f : {I : Finset (Fin n) // I.card = r} → MvPolynomial (Fin m) ℂ := fun I =>
    if f' I = 0 then 0 else MvPolynomial.X ⟨0, hm⟩ ^ ((∑ i ∈ I.1, b i) - a).toNat
  apply h r hr0 hrn a f
  · intro I
    by_cases hI : f' I = 0
    · left; simp [f, hI]
    · right
      obtain ⟨d, hd, -⟩ := (hf' I).resolve_left hI
      refine ⟨((∑ i ∈ I.1, b i) - a).toNat, by omega, ?_⟩
      simp only [f, hI, if_false]
      exact MvPolynomial.isHomogeneous_X_pow _ _
  · obtain ⟨I, hI⟩ := hne
    refine ⟨I, ?_⟩
    simp only [f, hI, if_false]
    exact pow_ne_zero _ (MvPolynomial.X_ne_zero _)

theorem OMA.solution : type_of% @OMA.S_mo_203019.main := by
  intro d n hd hn b
  exact ⟨OMA.S_mo_203019.transfer _ _ (by omega) b, OMA.S_mo_203019.transfer _ _ (by omega) b⟩
