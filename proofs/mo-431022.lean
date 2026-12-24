import OMAStatements.S_mo_431022
import Mathlib
-- Credit: @pankajarm
open scoped ComplexOrder

open Matrix in
theorem OMA.r87w8_proj {n : ℕ} (x : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (hm : 1 ≤ m)
    (h : (x * xᴴ) ^ (2 * m) = (x * xᴴ) ^ m) : (x * xᴴ) * (x * xᴴ) = x * xᴴ := by
  have hP := posSemidef_self_mul_conjTranspose x
  have hA := hP.1
  have e := hA.spectral_theorem
  set φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) hA.eigenvectorUnitary
  have hnn := hP.eigenvalues_nonneg
  set ev := hA.eigenvalues
  rw [e, ← map_pow, ← map_pow] at h
  have hD := φ.injective h
  rw [diagonal_pow, diagonal_pow] at hD
  have hi : ∀ i, ev i ^ (2 * m) = ev i ^ m := by
    intro i
    have := congrFun (diagonal_injective hD) i
    simp only [Pi.pow_apply, Function.comp_apply] at this
    exact_mod_cast this
  have hi2 : ∀ i, ev i * ev i = ev i := by
    intro i
    by_cases h0 : ev i = 0
    · rw [h0]; ring
    · have h1 : ev i ^ m * (ev i ^ m - 1) = 0 := by
        have := hi i
        rw [mul_comm 2 m, pow_mul] at this
        linear_combination this
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd (pow_eq_zero_iff (by omega) |>.mp h2) h0
      · have : ev i ^ m = 1 := by linarith
        rw [(pow_eq_one_iff_of_nonneg (hnn i) (by omega)).mp this]; ring
  rw [e, ← map_mul, diagonal_mul_diagonal]
  congr 2
  funext i
  simp only [Function.comp_apply]
  exact_mod_cast hi2 i

open Matrix in
theorem OMA.r87w8_fix {n : ℕ} (x : Matrix (Fin n) (Fin n) ℂ)
    (hPP : (x * xᴴ) * (x * xᴴ) = x * xᴴ) : x * xᴴ * x = x := by
  set P := x * xᴴ with hPdef
  have hPh : Pᴴ = P := by simp [P, conjTranspose_mul]
  have expand : (P * x - x) * (P * x - x)ᴴ = P * (x * xᴴ) * P - P * (x * xᴴ) - (x * xᴴ) * P + x * xᴴ := by
    rw [conjTranspose_sub, conjTranspose_mul, hPh]; noncomm_ring
  rw [← hPdef, hPP, hPP] at expand
  have : (P * x - x) * (P * x - x)ᴴ = 0 := by rw [expand]; abel
  exact sub_eq_zero.mp (self_mul_conjTranspose_eq_zero.mp this)

open Matrix in
theorem OMA.r87w8_comm {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ) (hPh : Pᴴ = P) (hQh : Qᴴ = Q)
    (hPP : P * P = P) (hQQ : Q * Q = Q)
    (hZ : (P * Q * Q * P) * (P * Q * Q * P) = P * Q * Q * P) : P * Q = Q * P := by
  rw [Matrix.mul_assoc P Q Q, hQQ] at hZ
  have k1 : P * Q * P * (Q * P) = P * Q * P * (P * Q * P) := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P P (Q * P), hPP]
  have k2 : P * Q * (P * Q * P) = P * Q * P * (P * Q * P) := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P P (Q * P), hPP]
  rw [hZ] at k1 k2
  have expand : (Q * P - P * Q * P)ᴴ * (Q * P - P * Q * P) =
      P * (Q * Q) * P - (P * Q * P) * (Q * P) - (P * Q) * (P * Q * P) + (P * Q * P) * (P * Q * P) := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hPh, hQh]
    noncomm_ring
  rw [hQQ, hZ, k1, k2] at expand
  have h0 : (Q * P - P * Q * P)ᴴ * (Q * P - P * Q * P) = 0 := by
    rw [expand]; abel
  have h1 : Q * P = P * Q * P := sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp h0)
  have h2 := congrArg conjTranspose h1
  simp only [conjTranspose_mul, hPh, hQh] at h2
  calc P * Q = P * (Q * P) := h2
    _ = P * Q * P := (Matrix.mul_assoc _ _ _).symm
    _ = Q * P := h1.symm

theorem OMA.solution : type_of% @OMA.S_mo_431022.main := by
  intro n S hmul hstar hper x hx y hy
  have proj : ∀ z ∈ S, z * z.conjTranspose * (z * z.conjTranspose) = z * z.conjTranspose := by
    intro z hz
    obtain ⟨m, hm, h⟩ := hper _ (hmul z hz _ (hstar z hz))
    exact OMA.r87w8_proj z m hm h
  refine ⟨OMA.r87w8_fix x (proj x hx), ?_⟩
  have hz : x * x.conjTranspose * (y * y.conjTranspose) ∈ S :=
    hmul _ (hmul x hx _ (hstar x hx)) _ (hmul y hy _ (hstar y hy))
  have := proj _ hz
  apply OMA.r87w8_comm _ _ (by simp [Matrix.conjTranspose_mul]) (by simp [Matrix.conjTranspose_mul])
    (proj x hx) (proj y hy)
  simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using this
