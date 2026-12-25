import OMAStatements.S_mo_235805
import Mathlib

open OMA.S_mo_235805

private lemma stdHolSymp_skew (n : ℕ) (u v : Fin (2 * n) → ℂ) :
    stdHolSymp n v u = -stdHolSymp n u v := by
  unfold stdHolSymp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma stdHolSymp_nondeg (n : ℕ) (u : Fin (2 * n) → ℂ)
    (h : ∀ w, stdHolSymp n u w = 0) : u = 0 := by
  ext k
  have hk : k.val < 2 * n := k.isLt
  let i : Fin n := ⟨k.val / 2, by omega⟩
  by_cases hev : k.val % 2 = 0
  · let e1 : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩
    let v1 : Fin (2 * n) → ℂ := Pi.single e1 1
    have hval := h v1
    unfold stdHolSymp at hval
    simp only [LinearMap.coe_mk, AddHom.coe_mk] at hval
    have hsum : (∑ j : Fin n,
        (u ⟨2 * j.val, by omega⟩ * v1 ⟨2 * j.val + 1, by omega⟩ -
         u ⟨2 * j.val + 1, by omega⟩ * v1 ⟨2 * j.val, by omega⟩)) =
        u ⟨2 * i.val, by omega⟩ := by
      rw [Finset.sum_eq_single i]
      · simp [v1, e1, Fin.ext_iff]
      · intro j _ hji
        have h1 : (2 * j.val + 1 : ℕ) ≠ 2 * i.val + 1 := by intro h; exact hji (by ext; omega)
        have h2 : (2 * j.val : ℕ) ≠ 2 * i.val + 1 := by omega
        simp [v1, e1, Pi.single_apply, Fin.ext_iff, h2, show j.val ≠ i.val from fun hj => hji (Fin.ext hj)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum] at hval
    have hidx : (⟨2 * i.val, by omega⟩ : Fin (2 * n)) = k := by ext; dsimp [i]; omega
    rwa [hidx] at hval
  · let e0 : Fin (2 * n) := ⟨2 * i.val, by omega⟩
    let v0 : Fin (2 * n) → ℂ := Pi.single e0 1
    have hval := h v0
    unfold stdHolSymp at hval
    simp only [LinearMap.coe_mk, AddHom.coe_mk] at hval
    have hsum : (∑ j : Fin n,
        (u ⟨2 * j.val, by omega⟩ * v0 ⟨2 * j.val + 1, by omega⟩ -
         u ⟨2 * j.val + 1, by omega⟩ * v0 ⟨2 * j.val, by omega⟩)) =
        -u ⟨2 * i.val + 1, by omega⟩ := by
      rw [Finset.sum_eq_single i]
      · simp [v0, e0, Fin.ext_iff]
      · intro j _ hji
        have h1 : (2 * j.val + 1 : ℕ) ≠ 2 * i.val := by omega
        have h2 : (2 * j.val : ℕ) ≠ 2 * i.val := by intro h; exact hji (by ext; omega)
        simp [v0, e0, Fin.ext_iff, h1, h2]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum] at hval
    have hidx : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) = k := by ext; dsimp [i]; omega
    rw [hidx] at hval
    exact neg_eq_zero.mp hval

private lemma finrank_add_sympOrth (n : ℕ) (L : Submodule ℂ (Fin (2 * n) → ℂ)) :
    Module.finrank ℂ L + Module.finrank ℂ (sympOrth n L) = 2 * n := by
  let φ : (Fin (2 * n) → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin (2 * n) → ℂ) := stdHolSymp n
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    exact stdHolSymp_nondeg n u fun w => congr_arg (fun f => f w) hu
  have hfr_dual : Module.finrank ℂ (Module.Dual ℂ (Fin (2 * n) → ℂ)) =
      Module.finrank ℂ (Fin (2 * n) → ℂ) := Subspace.dual_finrank_eq
  have hφ_bij : Function.Bijective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr_dual.symm).mp hφ_inj |> fun hs =>
      ⟨hφ_inj, hs⟩
  let res : Module.Dual ℂ (Fin (2 * n) → ℂ) →ₗ[ℂ] Module.Dual ℂ L :=
    L.subtype.dualMap
  have hres_surj : Function.Surjective res := by
    intro g
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl L
    let eqT : (L × C) ≃ₗ[ℂ] (Fin (2 * n) → ℂ) := Submodule.prodEquivOfIsCompl L C hC
    let gext : Module.Dual ℂ (Fin (2 * n) → ℂ) :=
      (g.coprod 0).comp eqT.symm.toLinearMap
    refine ⟨gext, ?_⟩
    ext u
    have hs : eqT.symm u.1 = (u, 0) := eqT.symm_apply_eq.mpr (by simp [eqT])
    simp [res, gext, hs]
  let ψ : (Fin (2 * n) → ℂ) →ₗ[ℂ] Module.Dual ℂ L :=
    ((stdHolSymp n).flip.comp L.subtype |>.flip)
  have hψ_eq : ψ = res.comp φ :=
    LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  have hψ_surj : Function.Surjective ψ := by
    rw [hψ_eq]; exact hres_surj.comp hφ_bij.2
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Subspace.dual_finrank_eq,
    Module.finrank_fin_fun] at hrn
  exact hrn

theorem OMA.solution : type_of% @OMA.S_mo_235805.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Skew-symmetry, alternating, nondegeneracy
    intro n u v
    refine ⟨stdHolSymp_skew n u v, ?_, stdHolSymp_nondeg n u⟩
    unfold stdHolSymp; simp only [LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_eq_zero fun i _ => by ring
  · -- (2) Orthogonal dimension formula and Lagrangian characterization
    intro n L
    have hsum := finrank_add_sympOrth n L
    have hle_imp : L ≤ sympOrth n L → Module.finrank ℂ L ≤ n := fun hle => by
      have h1 := Submodule.finrank_mono hle
      omega
    have hiff : L = sympOrth n L ↔ L ≤ sympOrth n L ∧ Module.finrank ℂ L = n := by
      constructor
      · intro heq
        have hfr_eq : Module.finrank ℂ L = Module.finrank ℂ (sympOrth n L) :=
          congr_arg (fun S : Submodule ℂ (Fin (2 * n) → ℂ) => Module.finrank ℂ S) heq
        exact ⟨heq.le, by omega⟩
      · rintro ⟨hle, hfr⟩
        exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
    exact ⟨hsum, hle_imp, hiff⟩
  · -- (3) Linear Matsushita Lagrangian fibration theorem
    intro n b π hsurj hiso hfr
    have hsum := finrank_add_sympOrth n (LinearMap.ker π)
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrn
    exact ⟨hfr, by omega, Submodule.eq_of_le_of_finrank_eq hiso (by omega)⟩
  · -- (4) 4×4 skew-symmetric Pfaffian determinant formula
    intro a b c d e f
    dsimp only
    have hdet : (Matrix.of ![![0, a, b, c], ![-a, 0, d, e], ![-b, -d, 0, f], ![-c, -e, -f, 0]]).det =
        (a * f - b * e + c * d) ^ 2 := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue, Fin.succAbove_zero,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      have h1 : (Fin.succAbove (1 : Fin 4) 0 : Fin 4) = 0 := by decide
      have h2 : (Fin.succAbove (1 : Fin 4) 1 : Fin 4) = 2 := by decide
      have h3 : (Fin.succAbove (1 : Fin 4) 2 : Fin 4) = 3 := by decide
      have h4 : (Fin.succAbove (2 : Fin 4) 0 : Fin 4) = 0 := by decide
      have h5 : (Fin.succAbove (2 : Fin 4) 1 : Fin 4) = 1 := by decide
      have h6 : (Fin.succAbove (2 : Fin 4) 2 : Fin 4) = 3 := by decide
      have h7 : (Fin.succAbove (3 : Fin 4) 0 : Fin 4) = 0 := by decide
      have h8 : (Fin.succAbove (3 : Fin 4) 1 : Fin 4) = 1 := by decide
      have h9 : (Fin.succAbove (3 : Fin 4) 2 : Fin 4) = 2 := by decide
      have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, hv3, hs2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    exact ⟨hdet, by rw [hdet]; exact ⟨fun h hz => h (by simp [hz]), fun h hz => h (sq_eq_zero_iff.mp hz)⟩⟩
