import OMAReductions.R_arxiv_2305_00279_R1_H2_R1
import Mathlib

/-!
# Rigidity of a coordinatewise truncation

If B = dI − A has integral spectrum, then B² − B is positive semidefinite.
When Bf agrees with f on its support, its quadratic form vanishes on f.
Thus B²f = Bf.
-/
-- Credit: @pankajarm

open scoped Matrix ComplexOrder
open Matrix

private theorem integral_gap (d k : ℤ) :
    0 ≤ ((d : ℂ) - k) * ((d : ℂ) - k) - ((d : ℂ) - k) := by
  have h : 0 ≤ (d - k) * (d - k) - (d - k) := by
    have hm : d - k ≤ 0 ∨ 1 ≤ d - k := by omega
    rcases hm with h | h
    · nlinarith
    · nlinarith
  simpa only [Int.cast_sub, Int.cast_mul] using (Int.cast_nonneg (R := ℂ) h)

private theorem gap_psd {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ha : A.IsHermitian)
    (hs : ∀ z : ℂ, A.charpoly.IsRoot z → ∃ k : ℤ, z = (k : ℂ)) (d : ℕ) :
    let B := (d : ℂ) • (1 : Matrix ι ι ℂ) - A
    (B * B - B).PosSemidef := by
  intro B
  let E : ι → ℂ := RCLike.ofReal ∘ ha.eigenvalues
  let D : ι → ℂ := fun i => (d : ℂ) - E i
  have hD : (diagonal D * diagonal D - diagonal D).PosSemidef := by
    rw [diagonal_mul_diagonal', diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    have hi : E i ∈ A.charpoly.roots := by
      rw [ha.roots_charpoly_eq_eigenvalues]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    obtain ⟨k, hk⟩ := hs (E i) (Polynomial.isRoot_of_mem_roots hi)
    change 0 ≤ D i * D i - D i
    unfold D
    rw [hk]
    simpa only [Int.cast_natCast] using integral_gap d k
  let U := Unitary.conjStarAlgAut ℂ _ ha.eigenvectorUnitary
  have hB : B = U (diagonal D) := by
    have hdiag : diagonal D = (d : ℂ) • (1 : Matrix ι ι ℂ) - diagonal E := by
      rw [← diagonal_one, ← diagonal_smul, diagonal_sub]
      simp [D]
    rw [hdiag, map_sub, map_smul, map_one]
    exact congrArg ((d : ℂ) • (1 : Matrix ι ι ℂ) - ·) ha.spectral_theorem
  rw [hB, ← map_mul, ← map_sub]
  unfold U
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  exact hD.mul_mul_conjTranspose_same _

theorem OMA.solution : OMA.R_arxiv_2305_00279_R1_H2_R1.H1 := by
  intro ι _ _ A ha hs d f t ht
  let B := (d : ℂ) • (1 : Matrix ι ι ℂ) - A
  have hB : B.IsHermitian := by
    exact (isHermitian_one.smul (show IsSelfAdjoint (d : ℂ) by simp [IsSelfAdjoint])).sub ha
  have hb : B *ᵥ f = t := by simp only [B, t, sub_mulVec, smul_mulVec, one_mulVec]
  have hft : star t ⬝ᵥ t = star f ⬝ᵥ t := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.star_apply]
    rcases ht i with h | h <;> simp [h]
  have hq : (B * B - B) *ᵥ f = 0 := by
    apply ((gap_psd A ha hs d).dotProduct_mulVec_zero_iff f).mp
    change star f ⬝ᵥ (B * B - B) *ᵥ f = 0
    rw [sub_mulVec, ← mulVec_mulVec, hb, dotProduct_sub, dotProduct_mulVec,
      ← hB.eq, ← star_mulVec, hb, hft, sub_self]
  rw [sub_mulVec, ← mulVec_mulVec, hb, sub_eq_zero] at hq
  simpa only [B, sub_mulVec, smul_mulVec, one_mulVec] using hq
