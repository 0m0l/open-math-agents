import OMAReductions.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R1
import Mathlib

/-!
Proves the modular-to-rational kernel step of the reduction by @UCHAkerman, PR168344.
Finite dimensionality stabilizes the kernels of the row truncations. The integer
Gram determinant vanishes modulo a prime larger than its absolute value, hence
vanishes over the integers. Over the rationals a Gram matrix has the same kernel
as the original finite matrix.
-/

namespace LamLittLinear
open scoped BigOperators Matrix

private lemma finite_cutoff {ι : Type} [Fintype ι] (A : ℕ → ι → ℚ) :
    ∃ N : ℕ, ∀ c : ι → ℚ,
      (∀ r < N, ∑ j, A r j * c j = 0) → ∀ r, ∑ j, A r j * c j = 0 := by
  classical
  let V : ℕ → Submodule ℚ (ι → ℚ) := fun N =>
    { carrier := {c | ∀ r < N, ∑ j, A r j * c j = 0}
      zero_mem' := by simp
      add_mem' := by
        intro c d hc hd r hr
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hc r hr, hd r hr,
          add_zero]
      smul_mem' := by
        intro a c hc r hr
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (A r _) a,
          ← Finset.mul_sum, hc r hr, mul_zero] }
  have hanti : Antitone V := by
    intro n m hnm c hc r hr
    exact hc r (lt_of_lt_of_le hr hnm)
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes
    (⟨V, hanti⟩ : ℕ →o (Submodule ℚ (ι → ℚ))ᵒᵈ)
  refine ⟨N, ?_⟩
  intro c hc r
  have hmem : c ∈ V N := hc
  have heq : V N = V (max N (r + 1)) := hN (max N (r + 1)) (le_max_left _ _)
  rw [heq] at hmem
  exact hmem r (lt_of_lt_of_le (Nat.lt_succ_self r) (le_max_right _ _))

private lemma gram_cast {ι κ : Type} [Fintype κ] (B : Matrix κ ι ℤ)
    (R : Type) [CommRing R] :
    (B.transpose * B).map (fun z : ℤ => (z : R)) =
      (B.map (fun z : ℤ => (z : R))).transpose * B.map (fun z : ℤ => (z : R)) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]

private lemma modular_to_rational {ι : Type} [Fintype ι] (A : ℕ → ι → ℤ)
    (h : ∀ K : ℕ, ∃ p : ℕ, K < p ∧ p.Prime ∧
      ∃ v : ι → ZMod p, v ≠ 0 ∧ ∀ r < K, ∑ j, (A r j : ZMod p) * v j = 0) :
    ∃ c : ι → ℚ, c ≠ 0 ∧ ∀ r, ∑ j, (A r j : ℚ) * c j = 0 := by
  classical
  obtain ⟨N, hN⟩ := finite_cutoff (fun r j => (A r j : ℚ))
  let B : Matrix (Fin N) ι ℤ := fun r j => A r j
  let G : Matrix ι ι ℤ := B.transpose * B
  obtain ⟨p, hpK, hp, v, hv, hAv⟩ := h (max N G.det.natAbs)
  letI : Fact p.Prime := ⟨hp⟩
  have hBv : (B.map (fun z : ℤ => (z : ZMod p))) *ᵥ v = 0 := by
    ext r
    exact hAv r (lt_of_lt_of_le r.isLt (le_max_left _ _))
  have hGv : (G.map (fun z : ℤ => (z : ZMod p))) *ᵥ v = 0 := by
    rw [show G = B.transpose * B from rfl, gram_cast, ← Matrix.mulVec_mulVec,
      hBv, Matrix.mulVec_zero]
  have hdetp : (G.det : ZMod p) = 0 := by
    rw [Int.cast_det]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hGv⟩
  have hdet : G.det = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd G.det p).mp hdetp)
    simpa using lt_of_le_of_lt (le_max_right N G.det.natAbs) hpK
  have hdetQ : (G.map (fun z : ℤ => (z : ℚ))).det = 0 := by
    rw [← Int.cast_det, hdet, Int.cast_zero]
  obtain ⟨c, hc, hGc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
  refine ⟨c, hc, hN c ?_⟩
  have hmem : c ∈ LinearMap.ker
      ((B.map (fun z : ℤ => (z : ℚ))).transpose *
        B.map (fun z : ℤ => (z : ℚ))).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← gram_cast]
    exact hGc
  rw [Matrix.ker_mulVecLin_transpose_mul_self] at hmem
  intro r hr
  exact congr_fun hmem (⟨r, hr⟩ : Fin N)

end LamLittLinear

open LamLittLinear in
theorem OMA.solution : OMA.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R1.H2 := by
  intro ι _ A h
  exact modular_to_rational A h
