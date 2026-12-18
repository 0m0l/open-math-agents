import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-! A strict violation can be moved to a spectrum with at least seven maximizing
permutations. The second step bounds the signed mean on spectra with these contacts.
Both steps keep the unitary, the retained rows, and the reference permutation fixed. -/
namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1

open scoped BigOperators Matrix

/-- A strict violation at finite spectral parameters reaches seven maximizing permutations. -/
def H1 : Prop :=
  ∀ (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (p : Equiv.Perm (Fin 4)),
    let w (σ : Equiv.Perm (Fin 4)) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ r, U.val r (σ r)) * (star U.val).det).re
    let h (c : Fin 4 → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (σ : Equiv.Perm (Fin 4)) :=
      let P := c (σ 0) * (1 + c (σ 1))
      f (P, P * c (σ 2))
    ∀ c f, (∀ σ, h c f σ ≤ h c f p) → h c f p < ∑ σ, w σ * h c f σ →
      ∃ d g, (∀ σ, h d g σ ≤ h d g p) ∧ h d g p < ∑ σ, w σ * h d g σ ∧
        7 ≤ (Finset.univ.filter fun σ => h d g σ = h d g p).card

/-- Seven maximizing permutations suffice for the four-row support test. -/
def H2 : Prop :=
  ∀ (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (p : Equiv.Perm (Fin 4))
    (c : Fin 4 → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ),
    let w (σ : Equiv.Perm (Fin 4)) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ r, U.val r (σ r)) * (star U.val).det).re
    let h (σ : Equiv.Perm (Fin 4)) :=
      let P := c (σ 0) * (1 + c (σ 1))
      f (P, P * c (σ 2))
    (∀ σ, h σ ≤ h p) → 7 ≤ (Finset.univ.filter fun σ => h σ = h p).card →
      (∑ σ, w σ * h σ) ≤ h p

theorem main : H1 → H2 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 := by
  classical
  intro grow bound n _ _ hn U
  let e : Fin 4 ≃ n := (Fintype.equivFinOfCardEq hn).symm
  let W : unitary (Matrix (Fin 4) (Fin 4) ℂ) := ⟨U.val.submatrix e e, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change U.val.submatrix e e * (star U.val).submatrix e e = 1
    have hU : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
    rw [Matrix.submatrix_mul_equiv, hU, Matrix.submatrix_one_equiv]⟩
  refine ⟨e 3, e 0, e 1, e 2, ?_, by simp, by simp, by simp, ?_⟩
  · ext r
    obtain ⟨q, rfl⟩ := e.surjective r
    fin_cases q <;> simp
  · intro c f s w V _ hmax _ _
    let t := e.permCongr.symm s
    let h (σ : Equiv.Perm (Fin 4)) := f (V (e.permCongr σ))
    let u (σ : Equiv.Perm (Fin 4)) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ r, W.val r (σ r)) * (star W.val).det).re
    have hu (σ : Equiv.Perm (Fin 4)) : u σ = w (e.permCongr σ) := by
      have hp : (∏ i, U.val (e i) (e (σ i))) = ∏ j, U.val j (e.permCongr σ j) := by
        simpa using Equiv.prod_comp e (fun i => U.val i (e.permCongr σ i))
      change (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val (e i) (e (σ i))) *
        ((star U.val).submatrix e e).det).re = _
      dsimp only [w]
      rw [hp, Matrix.det_submatrix_equiv_self, Equiv.Perm.sign_permCongr]
    have hs : (∑ σ, u σ * h σ) = ∑ σ, w σ * f (V σ) := by
      simp_rw [hu]
      exact Equiv.sum_comp e.permCongr (fun σ => w σ * f (V σ))
    have ht : h t = f (V s) := congrArg (fun q => f (V q)) (e.permCongr.apply_symm_apply s)
    have hm (σ) : h σ ≤ h t := ht ▸ hmax _
    let h₄ (σ : Equiv.Perm (Fin 4)) :=
      let P := (c ∘ e) (σ 0) * (1 + (c ∘ e) (σ 1))
      f (P, P * (c ∘ e) (σ 2))
    have hh : h₄ = h := by ext σ; simp [h₄, h, V]
    by_contra! fail
    have strict : h t < ∑ σ, u σ * h σ := by rwa [ht, hs]
    rw [← hh] at hm strict
    obtain ⟨d, g, hd, hex, hc⟩ := grow W t (c ∘ e) f hm strict
    exact (not_lt_of_ge (bound W t d g hd hc)) hex

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1
