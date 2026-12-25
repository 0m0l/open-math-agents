import OMAStatements.S_mo_374471
import Mathlib

open OMA.S_mo_374471

private lemma dimBaseGL_eq (g n : ℕ) (hg : 2 ≤ g) (hn : 1 ≤ n) :
    dimBaseGL g n = n ^ 2 * (g - 1) + 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      unfold dimBaseGL h0Ki
      rw [show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]
      simp; omega
    · have hk1 : 1 ≤ k := by omega
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      unfold dimBaseGL
      rw [hIcc, Finset.sum_insert hnot]
      change h0Ki g (k + 1) + dimBaseGL g k = (k + 1) ^ 2 * (g - 1) + 1
      rw [ih hk1]
      unfold h0Ki
      rw [if_neg (by omega)]
      zify [hg, show 1 ≤ 2 * (k + 1) by omega]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_374471.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g i hg hi
    have h2g : 2 ≤ 2 * g - 2 := by omega
    have hmul : 2 * (2 * g - 2) ≤ i * (2 * g - 2) := Nat.mul_le_mul_right _ hi
    constructor
    · omega
    · have hle : g ≤ i * (2 * g - 2) + 1 := by omega
      zify [hg, show 1 ≤ 2 * i by omega, hle, show 2 ≤ 2 * g by omega, show 1 ≤ g by omega]
      ring
  · exact dimBaseGL_eq
  · intro g n hg hn
    have hGL := dimBaseGL_eq g n hg (by omega)
    have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
    unfold dimBaseGL at hGL
    rw [hIcc, Finset.sum_insert hnot] at hGL
    change h0Ki g 1 + dimBaseSL g n = n ^ 2 * (g - 1) + 1 at hGL
    unfold h0Ki at hGL
    rw [if_pos rfl] at hGL
    zify [show 1 ≤ n ^ 2 by nlinarith] at hGL ⊢
    have hgz : (g : ℤ) = (g - 1 : ℕ) + 1 := by omega
    rw [hgz] at hGL
    linarith
  · intro g n _ _
    exact ⟨by omega, by omega⟩
  · intro g n r1 r2 hg hr1 hr2 hrsum
    rw [dimBaseGL_eq g n hg (by omega), dimBaseGL_eq g r1 hg hr1, dimBaseGL_eq g r2 hg hr2]
    have hsq : n ^ 2 = r1 ^ 2 + r2 ^ 2 + 2 * r1 * r2 := by rw [← hrsum]; ring
    rw [hsq]
    have hprod : 1 ≤ r1 * r2 := Nat.mul_pos hr1 hr2
    have h4 : 4 ≤ 4 * r1 * r2 * (g - 1) := by
      have : 1 ≤ r1 * r2 * (g - 1) := Nat.mul_pos hprod (by omega)
      nlinarith
    refine ⟨?_, by omega, fun hg3 => ?_⟩
    · have heq : 2 * ((r1 ^ 2 + r2 ^ 2 + 2 * r1 * r2) * (g - 1) + 1) =
          (2 * (r1 ^ 2 * (g - 1) + 1) + 2 * (r2 ^ 2 * (g - 1) + 1)) +
            (4 * r1 * r2 * (g - 1) - 2) := by
        zify [show 2 ≤ 4 * r1 * r2 * (g - 1) by omega]
        ring
      omega
    · have h2 : 2 ≤ r1 * r2 * (g - 1) := by
        have := Nat.mul_le_mul hprod (show 2 ≤ g - 1 by omega)
        linarith
      rw [show 4 * r1 * r2 * (g - 1) = 4 * (r1 * r2 * (g - 1)) by ring]
      omega
  · intro g hg; omega
  · intro g n r1 r2 hg hr1 hr2 hrsum
    rw [dimBaseGL_eq g n hg (by omega), dimBaseGL_eq g r1 hg hr1, dimBaseGL_eq g r2 hg hr2]
    have hsq : n ^ 2 = r1 ^ 2 + r2 ^ 2 + 2 * r1 * r2 := by rw [← hrsum]; ring
    rw [hsq]
    have hprod : 1 ≤ r1 * r2 := Nat.mul_pos hr1 hr2
    have h2 : 2 ≤ 2 * r1 * r2 * (g - 1) := by
      have : 1 ≤ r1 * r2 * (g - 1) := Nat.mul_pos hprod (by omega)
      nlinarith
    refine ⟨?_, fun hg3 => ?_, by norm_num⟩
    · have heq : (r1 ^ 2 + r2 ^ 2 + 2 * r1 * r2) * (g - 1) + 1 =
          (r1 ^ 2 * (g - 1) + 1 + (r2 ^ 2 * (g - 1) + 1)) +
            (2 * r1 * r2 * (g - 1) - 1) := by
        zify [show 1 ≤ 2 * r1 * r2 * (g - 1) by omega]
        ring
      omega
    · have h2' : 2 ≤ r1 * r2 * (g - 1) := by
        have := Nat.mul_le_mul hprod (show 2 ≤ g - 1 by omega)
        linarith
      rw [show 2 * r1 * r2 * (g - 1) = 2 * (r1 * r2 * (g - 1)) by ring]
      omega
