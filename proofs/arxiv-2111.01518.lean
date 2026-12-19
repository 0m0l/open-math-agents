import OMAStatements.S_arxiv_2111_01518
import Mathlib

open Polynomial

namespace A211101518

theorem final : type_of% @OMA.S_arxiv_2111_01518.main := by
  intro P Q p hP hp hv
  by_contra hcon
  push Not at hcon
  set D := P.natDegree with hD
  set v : Fin (D + 1) → ℝ := fun i => if (i : ℕ) = 0 then (1 : ℝ) else P.coeff i with hvdef
  let j1 : Fin (D + 1) := ⟨1, by omega⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ →ₗ[ℚ] ℚ, g ∘ₗ (Submodule.span ℚ (Set.range v)).subtype =
      (Module.Basis.span hv).coord j1 := LinearMap.exists_extend ((Module.Basis.span hv).coord j1)
  have hgv : ∀ i : Fin (D + 1), g (v i) = if (i : ℕ) = 1 then 1 else 0 := by
    intro i
    have h1 : v i = ((Module.Basis.span hv i : Submodule.span ℚ (Set.range v)) : ℝ) :=
      by rw [Module.Basis.span_apply]
    calc g (v i) = (g ∘ₗ (Submodule.span ℚ (Set.range v)).subtype) (Module.Basis.span hv i) := by
            rw [h1]; rfl
      _ = (Module.Basis.span hv).coord j1 (Module.Basis.span hv i) := by rw [hg]
      _ = if (i : ℕ) = 1 then 1 else 0 := by
            rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
            by_cases h : (i : ℕ) = 1
            · rw [if_pos (Fin.ext h), if_pos h]
            · rw [if_neg (fun e => h (congrArg Fin.val e)), if_neg h]
  have g1 : g 1 = 0 := by
    have := hgv ⟨0, by omega⟩
    simpa [v] using this
  have gP : ∀ i, 1 ≤ i → g (P.coeff i) = if i = 1 then 1 else 0 := by
    intro i hi
    by_cases hiD : i ≤ D
    · have := hgv ⟨i, by omega⟩
      rw [hvdef] at this
      dsimp only at this
      rwa [if_neg (by omega)] at this
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, if_neg (by omega)]
  have gq : ∀ q : ℚ, g (q : ℝ) = 0 := by
    intro q
    have : (q : ℝ) = q • (1 : ℝ) := by rw [Rat.smul_def, mul_one]
    rw [this, map_smul, g1, smul_zero]
  set pR := p.map (Int.castRingHom ℝ) with hpR
  set pQ := p.map (Int.castRingHom ℚ) with hpQ
  set Qf : ℚ[X] := ∑ j ∈ Finset.range (Q.natDegree + 1), C (g (Q.coeff j)) * X ^ j with hQf
  have key : ∀ i, g ((Q.comp pR).coeff i) = (Qf.comp pQ).coeff i := by
    intro i
    conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
    simp only [hQf, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_pow_comp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hpR, hpQ, ← Polynomial.map_pow, ← Polynomial.map_pow, Polynomial.coeff_map,
      Polynomial.coeff_map, eq_intCast, eq_intCast, mul_comm, ← zsmul_eq_mul, map_zsmul,
      zsmul_eq_mul, mul_comm]
  have hR : ∀ i, 1 ≤ i → (Qf.comp pQ).coeff i = -(if i = 1 then 1 else 0) := by
    intro i hi
    obtain ⟨q, hq⟩ : ∃ q : ℚ, (q : ℝ) = (P + Q.comp pR).coeff i := by
      have := hcon i hi
      unfold Irrational at this
      push Not at this
      exact this
    have h2 := congrArg g hq
    rw [gq, Polynomial.coeff_add, map_add, gP i hi, key] at h2
    linarith
  have hT1 : (Qf.comp pQ).coeff 1 = -1 := by simpa using hR 1 le_rfl
  have hTdeg : (Qf.comp pQ).natDegree = 1 := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hR N (by omega), if_neg (by omega)]
      simp
    · rw [hT1]; norm_num
  rw [Polynomial.natDegree_comp, hpQ,
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ))] at hTdeg
  have := Nat.le_of_dvd one_pos (Dvd.intro_left _ hTdeg)
  omega

end A211101518

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01518.main := A211101518.final
