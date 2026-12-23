import OMAReductions.R_mo_253403_R1
import Mathlib

/-! Agent: codex
Model: gpt-6.2-astra
-/

open OMA.R_mo_253403_R1
open scoped BigOperators

private theorem cyclic_eigenvector : H2 := by
  intro K G _ _ _ _ g n hn hg z hz hgz
  classical
  let f : Fin n → K →* K := fun j =>
    (MulSemiringAction.toRingHom G K (g ^ (j : ℕ))).toMonoidHom
  have hf : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := g) (by simpa [hg] using a.isLt)
      (by simpa [hg] using b.isLt)
    apply smul_left_injective' (α := K)
    funext t
    exact DFunLike.congr_fun hab t
  have hlin : LinearIndependent K (fun j (t : K) => f j t) :=
    (linearIndependent_monoidHom K K).comp f hf
  have hnonzero : ∃ t : K, (∑ j ∈ Finset.range n, z ^ j * ((g ^ j) • t)) ≠ 0 := by
    by_contra! h
    have hsum : (∑ j : Fin n, (z ^ (j : ℕ)) • (fun t : K => f j t)) = 0 := by
      ext t
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
      change (∑ j : Fin n, z ^ (j : ℕ) * ((g ^ (j : ℕ)) • t)) = 0
      rw [Fin.sum_univ_eq_sum_range (fun j => z ^ j * ((g ^ j) • t))]
      exact h t
    have h0 := (Fintype.linearIndependent_iff.mp hlin) _ hsum (⟨0, hn⟩ : Fin n)
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using h0)
  obtain ⟨t, ht⟩ := hnonzero
  let w : ℕ → K := fun j => z ^ j * ((g ^ j) • t)
  refine ⟨∑ j ∈ Finset.range n, w j, ht, ?_⟩
  have hgn : g ^ n = 1 := hg ▸ pow_orderOf_eq_one g
  have hshift : ∀ j : ℕ, z * (g • w j) = w (j + 1) := by
    intro j
    simp only [w, smul_mul', smul_pow', hgz, pow_succ' g, mul_smul]
    rw [pow_succ' z, mul_assoc]
  have hend : w n = w 0 := by simp [w, hz, hgn]
  calc
    z * (g • ∑ j ∈ Finset.range n, w j) = ∑ j ∈ Finset.range n, w (j + 1) := by
      change z * DistribSMul.toAddMonoidHom K g (∑ j ∈ Finset.range n, w j) = _
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => hshift j)
    _ = ∑ j ∈ Finset.range n, w j := by
      have ha := (Finset.sum_range_succ w n).symm.trans (Finset.sum_range_succ' w n)
      rw [hend] at ha
      exact (add_right_cancel ha).symm


theorem OMA.solution : OMA.R_mo_253403_R1.H2 := cyclic_eigenvector
