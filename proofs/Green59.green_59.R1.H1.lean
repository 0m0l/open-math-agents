import OMAReductions.R_Green59_green_59_R1
import Mathlib

open Filter

theorem OMA.green59_key {N p j : ℕ} {ε : ℝ} (hj : 0 < j) (hjε : ((j : ℝ))⁻¹ ≤ ε) (hN : 1 ≤ N)
    (h : p ^ j ≤ N) : (p : ℝ) ≤ (N : ℝ) ^ ε := by
  have h1 : ((p : ℝ) ^ j) ≤ N := by exact_mod_cast h
  calc (p : ℝ) = ((p : ℝ) ^ j) ^ ((j : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hj.ne').symm
    _ ≤ (N : ℝ) ^ ((j : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ ≤ (N : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hjε

theorem OMA.solution : OMA.R_Green59_green_59_R1.H1 := by
  intro h ε hε
  set j : ℕ := ⌈1 / ε⌉₊ + 1 with hjdef
  have hj : 0 < j := by omega
  have hjε : ((j : ℝ))⁻¹ ≤ ε := by
    have h0 := Nat.le_ceil (1 / ε)
    have hjr : ε⁻¹ < (j : ℝ) := by rw [hjdef]; push_cast; rw [← one_div]; linarith
    rw [inv_le_comm₀ (by positivity) hε]
    exact hjr.le
  filter_upwards [h j hj] with N hN n hn
  obtain ⟨a, b, ha, hb, hab, hpa, hpb⟩ := hN n hn
  have hN1 : 1 ≤ N := by have := Finset.mem_Icc.mp hn; omega
  exact ⟨a, b, ha, hb, hab, fun p hp => OMA.green59_key hj hjε hN1 (hpa p hp),
    fun p hp => OMA.green59_key hj hjε hN1 (hpb p hp)⟩
