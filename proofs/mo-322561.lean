import OMAStatements.S_mo_322561
import Mathlib

open Polynomial

private lemma quartic_root (u w : Fin 4 → ℂ) (hu : ∑ i, u i ^ 4 ≠ 0) :
    ∃ s : ℂ, ∑ i, (s * u i + w i) ^ 4 = 0 := by
  set p : ℂ[X] := C (∑ i, u i ^ 4) * X ^ 4 + C (∑ i, 4 * u i ^ 3 * w i) * X ^ 3 +
    C (∑ i, 6 * u i ^ 2 * w i ^ 2) * X ^ 2 + C (∑ i, 4 * u i * w i ^ 3) * X +
    C (∑ i, w i ^ 4) with hp
  have hc : p.coeff 4 = ∑ i, u i ^ 4 := by
    simp only [hp, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hdeg : 0 < p.degree := by
    have h4 : 4 ≤ p.natDegree := le_natDegree_of_ne_zero (by rw [hc]; exact hu)
    exact natDegree_pos_iff_degree_pos.mp (by omega)
  obtain ⟨s, hs⟩ := Complex.exists_root hdeg
  refine ⟨s, ?_⟩
  have := hs.eq_zero
  simp only [hp, eval_add, eval_mul, eval_C, eval_pow, eval_X] at this
  rw [← this]
  simp only [Fin.sum_univ_four]
  ring

private lemma exists_on_quartic (E : Submodule ℂ (Fin 4 → ℂ)) (hE : 1 < Module.finrank ℂ E) :
    ∃ v ∈ E, v ≠ 0 ∧ ∑ i, v i ^ 4 = 0 := by
  have hne : E ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hE; omega
  obtain ⟨x, hxE, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_finrank hE
    (x := (⟨x, hxE⟩ : E)) (by simpa using hx0)
  rw [LinearIndependent.pair_iff] at hy
  by_cases hu : ∑ i, x i ^ 4 = 0
  · exact ⟨x, hxE, hx0, hu⟩
  · obtain ⟨s, hs⟩ := quartic_root x (y : Fin 4 → ℂ) hu
    refine ⟨s • x + (y : Fin 4 → ℂ), E.add_mem (E.smul_mem s hxE) y.2, ?_, ?_⟩
    · intro h
      have := hy s 1 (by ext1; simpa using h)
      exact one_ne_zero this.2
    · simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hs

theorem OMA.solution : type_of% @OMA.S_mo_322561.main := by
  intro A c _ hA
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_eq_mul_self c
  set f := Matrix.toLin' (A - μ • 1) with hf
  set g := Matrix.toLin' (A + μ • 1) with hg
  have hfg : ∀ v, f (g v) = 0 := by
    intro v
    have : (A - μ • 1) * (A + μ • 1) = 0 := by
      have e : (A - μ • 1) * (A + μ • 1) = A * A - (μ * μ) • 1 := by
        simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul]
        module
      rw [e, hA, hμ, sub_self]
    rw [hf, hg, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, this, map_zero,
      LinearMap.zero_apply]
  have hle : LinearMap.range g ≤ LinearMap.ker f := by
    rintro _ ⟨v, rfl⟩; exact hfg v
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have h2 := Submodule.finrank_mono hle
  rw [Module.finrank_fin_fun] at h1
  have key : 1 < Module.finrank ℂ (LinearMap.ker f) ∨ 1 < Module.finrank ℂ (LinearMap.ker g) := by
    omega
  rcases key with h | h
  · obtain ⟨v, hv, hv0, hq⟩ := exists_on_quartic _ h
    refine ⟨v, hv0, hq, μ, ?_⟩
    have : A.mulVec v - μ • v = 0 := by
      simpa [hf, Matrix.toLin'_apply] using hv
    exact sub_eq_zero.1 this
  · obtain ⟨v, hv, hv0, hq⟩ := exists_on_quartic _ h
    refine ⟨v, hv0, hq, -μ, ?_⟩
    have : A.mulVec v + μ • v = 0 := by
      simpa [hg, Matrix.toLin'_apply] using hv
    rw [add_eq_zero_iff_eq_neg] at this
    rw [this, neg_smul]
