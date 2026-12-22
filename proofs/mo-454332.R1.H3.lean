import OMAReductions.R_mo_454332_R1
import Mathlib

/-
MathOverflow 454332, classical homogeneous interpolation.
Following @bigdegenenergy's reduction, take the product of normalized
two-coordinate minors, one for each point to be excluded.
Proof by Astra 6.3 Medium.
-/
open OMA.S_mo_454332 MvPolynomial Finset

theorem OMA.solution : OMA.R_mo_454332_R1.H3 := by
  classical
  intro K _ n q x hx i
  have sep (j : Fin q) : ∃ f : MvPolynomial (Fin n) K, j ≠ i →
      f.IsHomogeneous 1 ∧ eval (x i) f = 1 ∧ eval (x j) f = 0 := by
    by_cases e : j = i
    · exact ⟨0,fun h => False.elim (h e)⟩
    obtain ⟨a,ha⟩ : ∃ a, x j a ≠ 0 := by
      by_contra! h
      exact hx.1 j (funext h)
    obtain ⟨b,hb⟩ : ∃ b, x j a * x i b - x j b * x i a ≠ 0 := by
      by_contra! h
      apply hx.2 i j (Ne.symm e) (x i a / x j a)
      funext b
      change x i b = x i a / x j a * x j b
      field_simp
      linear_combination h b
    let g : MvPolynomial (Fin n) K := C (x j a) * X b - C (x j b) * X a
    have hg : g.IsHomogeneous 1 :=
      ((isHomogeneous_X K b).C_mul _).sub ((isHomogeneous_X K a).C_mul _)
    have hne : eval (x i) g ≠ 0 := by simpa [g] using hb
    refine ⟨C (eval (x i) g)⁻¹ * g,fun _ => ⟨hg.C_mul _,?_,?_⟩⟩
    · rw [map_mul,eval_C,inv_mul_cancel₀ hne]
    · simp [g,mul_comm]
  choose f hf using sep
  let S := (univ : Finset (Fin q)).erase i
  have other (j : Fin q) (hj : j ∈ S) := hf j (mem_erase.mp hj).1
  have h := IsHomogeneous.prod S f (fun _ => 1) (fun j hj => (other j hj).1)
  have hc : ∑ _j ∈ S, 1 = q - 1 := by simp [S,card_erase_of_mem]
  rw [hc] at h
  refine ⟨⟨∏ j ∈ S, f j,h⟩,?_⟩
  intro j
  change eval (x j) (∏ k ∈ S, f k) = _
  rw [map_prod]
  by_cases he : j = i
  · rw [if_pos he]
    subst j
    exact prod_eq_one fun k hk => (other k hk).2.1
  · rw [if_neg he]
    exact prod_eq_zero (show j ∈ S from mem_erase.mpr ⟨he,mem_univ j⟩) (hf j he).2.2
