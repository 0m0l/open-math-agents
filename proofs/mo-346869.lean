import OMAStatements.S_mo_346869
import Mathlib

namespace OMA.W255

open MvPolynomial OMA.S_mo_346869

noncomputable def pt : Fin 3 → ℂ := ![1, 0, 0]

noncomputable def dl (j : Fin 3) : Forms 3 3 →ₗ[ℂ] ℂ where
  toFun F := eval pt (pderiv j (F : MvPolynomial (Fin 3) ℂ))
  map_add' := by intro F G; simp
  map_smul' := by intro r F; simp [smul_eval]

noncomputable def Phi : Forms 3 3 →ₗ[ℂ] ℂ × ℂ := (dl 1).prod (dl 2)

theorem dl_sub (L : Fin 2 → Fin 3 → ℂ) (c : Fin 4 → ℂ) (j : Fin 3) :
    dl j (substitute L c) =
      L 0 j * (3 * c 0 * L 0 0 ^ 2 + 2 * c 1 * L 0 0 * L 1 0 + c 2 * L 1 0 ^ 2) +
      L 1 j * (c 1 * L 0 0 ^ 2 + 2 * c 2 * L 0 0 * L 1 0 + 3 * c 3 * L 1 0 ^ 2) := by
  simp only [substitute, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  simp only [dl, substitutedTerm, LinearMap.coe_mk, AddHom.coe_mk]
  fin_cases j <;>
    simp [linForm, Fin.sum_univ_three, pt, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
      Fin.sum_univ_succ] <;> ring

theorem Phi_sub (L : Fin 2 → Fin 3 → ℂ) (c : Fin 4 → ℂ) :
    Phi (substitute L c) =
      (L 0 1 * (3 * c 0 * L 0 0 ^ 2 + 2 * c 1 * L 0 0 * L 1 0 + c 2 * L 1 0 ^ 2) +
        L 1 1 * (c 1 * L 0 0 ^ 2 + 2 * c 2 * L 0 0 * L 1 0 + 3 * c 3 * L 1 0 ^ 2),
       L 0 2 * (3 * c 0 * L 0 0 ^ 2 + 2 * c 1 * L 0 0 * L 1 0 + c 2 * L 1 0 ^ 2) +
        L 1 2 * (c 1 * L 0 0 ^ 2 + 2 * c 2 * L 0 0 * L 1 0 + 3 * c 3 * L 1 0 ^ 2)) := by
  show ((dl 1) (substitute L c), (dl 2) (substitute L c)) = _
  rw [dl_sub, dl_sub]

noncomputable def m1 : Forms 3 3 := ⟨X 0 ^ 2 * X 1, by
  rw [mem_homogeneousSubmodule]
  exact ((isHomogeneous_X ℂ (0 : Fin 3)).pow 2).mul (isHomogeneous_X ℂ (1 : Fin 3))⟩

noncomputable def m2 : Forms 3 3 := ⟨X 0 ^ 2 * X 2, by
  rw [mem_homogeneousSubmodule]
  exact ((isHomogeneous_X ℂ (0 : Fin 3)).pow 2).mul (isHomogeneous_X ℂ (2 : Fin 3))⟩

noncomputable def cube (i : Fin 3) : Forms 3 3 := ⟨X i ^ 3, by
  rw [mem_homogeneousSubmodule]
  exact isHomogeneous_X_pow i 3⟩

theorem Phi_m1 : Phi m1 = (1, 0) := by
  simp [Phi, dl, m1, pt, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Pi.single_apply]

theorem Phi_m2 : Phi m2 = (0, 1) := by
  simp [Phi, dl, m2, pt, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Pi.single_apply]

theorem Phi_cube (i : Fin 3) : Phi (cube i) = 0 := by
  fin_cases i <;>
  simp [Phi, dl, cube, pt, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Pi.single_apply]

theorem Phi_surj : Function.Surjective Phi := by
  rintro ⟨u, v⟩
  refine ⟨u • m1 + v • m2, ?_⟩
  rw [map_add, map_smul, map_smul, Phi_m1, Phi_m2]
  simp

theorem fin4_ker (Psi : (Fin 4 → ℂ) →ₗ[ℂ] ℂ × ℂ) :
    Module.finrank ℂ (LinearMap.ker Psi) = 2 ↔ Function.Surjective Psi := by
  have h := LinearMap.finrank_range_add_finrank_ker Psi
  rw [Module.finrank_fin_fun] at h
  constructor
  · intro hk
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_prod, Module.finrank_self]
    omega
  · intro hs
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_prod, Module.finrank_self] at h
    omega

theorem main_aux : type_of% @OMA.S_mo_346869.main := by
  refine ⟨3, 3, by norm_num, by norm_num, LinearMap.ker Phi, ?_, ?_, ?_, ?_⟩
  · rw [Phi.quotKerEquivRange.finrank_eq, LinearMap.range_eq_top.mpr Phi_surj, finrank_top,
      Module.finrank_prod, Module.finrank_self]
  · intro x hx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hx (funext hcon)
    refine ⟨cube i, ?_, ?_⟩
    · rw [LinearMap.mem_ker, Phi_cube]
    · simp [cube, hi]
  · refine ⟨X (0, 0) * (X (0, 1) * X (1, 2) - X (1, 1) * X (0, 2)), ⟨![![1, 1, 0], ![0, 0, 1]], ?_, ?_⟩, ?_⟩
    · rw [LinearIndependent.pair_iff]
      intro s t h
      have h0 := congrFun h 0
      have h2 := congrFun h 2
      simp at h0 h2
      exact ⟨h0, h2⟩
    · simp
    · intro L _ hq
      rw [← LinearMap.ker_comp, fin4_ker]
      simp only [map_mul, map_sub, eval_X, Function.uncurry] at hq
      have ha : L 0 0 ≠ 0 := left_ne_zero_of_mul hq
      have hD : L 0 1 * L 1 2 - L 1 1 * L 0 2 ≠ 0 := right_ne_zero_of_mul hq
      rintro ⟨u, v⟩
      obtain ⟨Di, hDi⟩ : ∃ Di, (L 0 1 * L 1 2 - L 1 1 * L 0 2) * Di = 1 := ⟨_, mul_inv_cancel₀ hD⟩
      obtain ⟨ai, hai⟩ : ∃ ai, L 0 0 * ai = 1 := ⟨_, mul_inv_cancel₀ ha⟩
      obtain ⟨P, Q, hP, hQ⟩ : ∃ P Q : ℂ, L 0 1 * P + L 1 1 * Q = u ∧ L 0 2 * P + L 1 2 * Q = v := by
        refine ⟨(L 1 2 * u - L 1 1 * v) * Di, (L 0 1 * v - L 0 2 * u) * Di, ?_, ?_⟩
        · linear_combination u * hDi
        · linear_combination v * hDi
      refine ⟨![(P - 2 * Q * L 1 0 * ai) * ai ^ 2 / 3, Q * ai ^ 2, 0, 0], ?_⟩
      rw [LinearMap.comp_apply, Phi_sub]
      refine Prod.ext ?_ ?_
      · simp
        linear_combination L 0 1 * ((P - 2 * Q * L 1 0 * ai) * (ai * L 0 0 + 1) + 2 * Q * L 1 0 * ai) * hai
          + L 1 1 * (Q * (ai * L 0 0 + 1)) * hai + hP
      · simp
        linear_combination L 0 2 * ((P - 2 * Q * L 1 0 * ai) * (ai * L 0 0 + 1) + 2 * Q * L 1 0 * ai) * hai
          + L 1 2 * (Q * (ai * L 0 0 + 1)) * hai + hQ
  · intro L _ hfin
    rw [← LinearMap.ker_comp, fin4_ker] at hfin
    obtain ⟨c1, h1⟩ := hfin (1, 0)
    obtain ⟨c2, h2⟩ := hfin (0, 1)
    rw [LinearMap.comp_apply, Phi_sub] at h1 h2
    have h1a := congrArg Prod.fst h1
    have h1b := congrArg Prod.snd h1
    have h2a := congrArg Prod.fst h2
    have h2b := congrArg Prod.snd h2
    simp only at h1a h1b h2a h2b
    have hD : L 0 1 * L 1 2 - L 1 1 * L 0 2 ≠ 0 := by
      intro hD
      obtain ⟨P1, Q1, e1, e2⟩ : ∃ P Q : ℂ, L 0 1 * P + L 1 1 * Q = 1 ∧ L 0 2 * P + L 1 2 * Q = 0 :=
        ⟨_, _, h1a, h1b⟩
      have hc1 : L 1 2 = 0 := by linear_combination -(L 1 2) * e1 + L 1 1 * e2 + P1 * hD
      have hc0 : L 0 2 = 0 := by linear_combination -(L 0 2) * e1 + L 0 1 * e2 - Q1 * hD
      rw [hc1, hc0] at h2b
      simp at h2b
    refine ⟨![L 0 0, L 1 0], ?_, ?_⟩
    · intro hz
      have z0 : L 0 0 = 0 := by simpa using congrFun hz 0
      have z1 : L 1 0 = 0 := by simpa using congrFun hz 1
      rw [z0, z1] at h1a
      simp at h1a
    · intro c hc
      rw [← LinearMap.ker_comp, LinearMap.mem_ker, LinearMap.comp_apply, Phi_sub] at hc
      have ha := congrArg Prod.fst hc
      have hb := congrArg Prod.snd hc
      simp only [Prod.fst_zero, Prod.snd_zero] at ha hb
      have hP : (L 0 1 * L 1 2 - L 1 1 * L 0 2) *
          (3 * c 0 * L 0 0 ^ 2 + 2 * c 1 * L 0 0 * L 1 0 + c 2 * L 1 0 ^ 2) = 0 := by
        linear_combination L 1 2 * ha - L 1 1 * hb
      have hQ : (L 0 1 * L 1 2 - L 1 1 * L 0 2) *
          (c 1 * L 0 0 ^ 2 + 2 * c 2 * L 0 0 * L 1 0 + 3 * c 3 * L 1 0 ^ 2) = 0 := by
        linear_combination L 0 1 * hb - L 0 2 * ha
      have hP' := (mul_eq_zero.mp hP).resolve_left hD
      have hQ' := (mul_eq_zero.mp hQ).resolve_left hD
      have : (3 : ℂ) * binaryValue c ![L 0 0, L 1 0] = 0 := by
        simp only [binaryValue, Fin.sum_univ_succ, Fin.sum_univ_zero]
        simp
        linear_combination (L 0 0 * hP' + L 1 0 * hQ') / 3
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)

end OMA.W255

theorem OMA.solution : type_of% @OMA.S_mo_346869.main := OMA.W255.main_aux
