import OMAStatements.S_mo_26692
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_26692

lemma phi_mul (p n : ℕ) (X : ℂ) (hn : 1 ≤ n) :
    (X ^ (p ^ (n - 1)) - 1) * phiPow p n X = X ^ (p ^ n) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := mul_geom_sum (X ^ (p ^ m)) p
  rw [← pow_mul, ← pow_succ] at h
  rw [← h]
  simp only [phiPow, Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_mul, mul_comm]

lemma phi_one (p n : ℕ) : phiPow p n 1 = (p : ℂ) := by
  simp [phiPow]

lemma phi_zero (p n : ℕ) (z : ℂ) (hn : 1 ≤ n) (h1 : z ^ (p ^ n) = 1)
    (h2 : z ^ (p ^ (n - 1)) ≠ 1) : phiPow p n z = 0 := by
  have h := phi_mul p n z hn
  rw [h1, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h2)

lemma factor (p N : ℕ) (T : ℂ) (hp : (p : ℂ) ≠ 0) :
    T * (p : ℂ) ^ (2 * N) * (pollackPlus p N T * pollackMinus p N T) =
        (1 + T) ^ (p ^ (2 * N)) - 1 := by
  induction N with
  | zero => simp [pollackPlus, pollackMinus]
  | succ N ih =>
    have h1 := phi_mul p (2 * N + 1) (1 + T) (by omega)
    have h2 := phi_mul p (2 * (N + 1)) (1 + T) (by omega)
    have e : 2 * (N + 1) - 1 = 2 * N + 1 := by omega
    rw [e] at h2
    rw [Nat.add_sub_cancel] at h1
    rw [← h2, ← h1, ← ih]
    unfold pollackPlus pollackMinus
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have e2 : (p : ℂ) ^ (2 * (N + 1)) = (p : ℂ) ^ (2 * N) * p * p := by ring
    rw [e2]
    field_simp

end OMA_Helpers

open OMA_Helpers OMA.S_mo_26692 in
theorem OMA.solution : type_of% @OMA.S_mo_26692.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r₁ r₂ hr G L c g hg h1 h2
    have key : Filter.Tendsto L (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have h3 : Filter.Tendsto (fun s : ℂ => s ^ (r₁ + r₂ - 1)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have : Filter.Tendsto (fun s : ℂ => s ^ (r₁ + r₂ - 1)) (nhds 0)
            (nhds ((0 : ℂ) ^ (r₁ + r₂ - 1))) := (continuous_pow _).tendsto 0
        rw [zero_pow (by omega)] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h4 := (h3.mul h1).div h2 hg
      rw [zero_mul, zero_div] at h4
      refine h4.congr' ?_
      filter_upwards [h2.eventually_ne hg, self_mem_nhdsWithin] with s hs _
      obtain ⟨m, hm⟩ : ∃ m, r₁ + r₂ = m + 1 := ⟨r₁ + r₂ - 1, by omega⟩
      simp only [Pi.div_apply]
      rw [div_eq_iff hs, hm, Nat.add_sub_cancel]
      ring
    exact ⟨key, fun hc => tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) key⟩
  · intro r₁ r₂ h
    omega
  · intro p n X hn
    exact ⟨phi_mul p n X hn, phi_one p n⟩
  · intro p N T hp
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    refine ⟨?_, ?_, factor p N T hp'⟩
    · simp [pollackPlus, phi_one, hp']
    · simp [pollackMinus, phi_one, hp']
  · intro p N n z hp hn h1 h2
    have h0 := phi_zero p n z hn h1 h2
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk⟩ hN
      refine Finset.prod_eq_zero (i := k - 1) (Finset.mem_range.mpr (by omega)) ?_
      rw [show 2 * (k - 1 + 1) = n by omega, add_sub_cancel, h0, zero_div]
    · rintro ⟨k, hk⟩ hN
      refine Finset.prod_eq_zero (i := k) (Finset.mem_range.mpr (by omega)) ?_
      rw [← hk, add_sub_cancel, h0, zero_div]
