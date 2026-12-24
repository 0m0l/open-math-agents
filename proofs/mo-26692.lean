import OMAStatements.S_mo_26692
import Mathlib

open Finset BigOperators Filter Topology
open OMA.S_mo_26692

private lemma phiPow_mul (p n : ℕ) (X : ℂ) (hn : 1 ≤ n) :
    (X ^ (p ^ (n - 1)) - 1) * phiPow p n X = X ^ (p ^ n) - 1 := by
  unfold phiPow
  set y : ℂ := X ^ (p ^ (n - 1))
  have hsum : ∑ j ∈ range p, X ^ (j * p ^ (n - 1)) = ∑ j ∈ range p, y ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm]
  have hgeom : ∀ k : ℕ, (y - 1) * ∑ j ∈ range k, y ^ j = y ^ k - 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [hsum, hgeom p]
  congr 1
  rw [← pow_mul, show p ^ (n - 1) * p = p ^ n by rw [← pow_succ, show n - 1 + 1 = n by omega]]

theorem OMA.solution : type_of% @OMA.S_mo_26692.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Forced vanishing at s = 0 when r₁ + r₂ > 1
    intro r₁ r₂ hgt G L c g hg hLam hG
    set m : ℕ := r₁ + r₂
    have hdiv : Tendsto (fun s : ℂ ↦ (s * (G s * L s)) / (s ^ m * G s)) (nhdsWithin 0 {0}ᶜ) (nhds (c / g)) :=
      hLam.div hG hg
    have hpow : Tendsto (fun s : ℂ ↦ s ^ (m - 1)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hc : Tendsto (fun s : ℂ ↦ s ^ (m - 1)) (nhds 0) (nhds ((0 : ℂ) ^ (m - 1))) :=
        (continuous_pow (m - 1)).continuousAt.tendsto
      rw [zero_pow (by omega : m - 1 ≠ 0)] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have hprod := hpow.mul hdiv
    rw [zero_mul] at hprod
    have hev_G : ∀ᶠ s : ℂ in nhdsWithin 0 {0}ᶜ, s ^ m * G s ≠ 0 :=
      hG.eventually_ne hg
    have hlimL : Tendsto L (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hev_G] with s hs hsmG
      have hs0 : s ≠ 0 := hs
      have hG0 : G s ≠ 0 := fun h0 ↦ hsmG (by rw [h0, mul_zero])
      have hsplit : s ^ m = s ^ (m - 1) * s := by rw [← pow_succ, show m - 1 + 1 = m by omega]
      rw [hsplit]
      field_simp [hs0, hG0]
    refine ⟨hlimL, fun hcont ↦ ?_⟩
    have hlim_c : Tendsto L (nhdsWithin 0 {0}ᶜ) (nhds (L 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique hlim_c hlimL
  · -- 2. Signature characterization
    intro r₁ r₂ hdeg
    constructor
    · constructor
      · intro h; omega
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
    · intro h1 h2; omega
  · -- 3. Cyclotomic identity and value at 1
    intro p n X hn
    exact ⟨phiPow_mul p n X hn, by unfold phiPow; simp⟩
  · -- 4. Pollack plus/minus value at 0 and factorization
    intro p N T hp
    have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have hplus0 : pollackPlus p N 0 = 1 := by
      unfold pollackPlus
      refine Finset.prod_eq_one fun k _ ↦ ?_
      rw [add_zero, show phiPow p (2 * (k + 1)) 1 = (p : ℂ) by unfold phiPow; simp, div_self hp_ne]
    have hminus0 : pollackMinus p N 0 = 1 := by
      unfold pollackMinus
      refine Finset.prod_eq_one fun k _ ↦ ?_
      rw [add_zero, show phiPow p (2 * k + 1) 1 = (p : ℂ) by unfold phiPow; simp, div_self hp_ne]
    refine ⟨hplus0, hminus0, ?_⟩
    clear hplus0 hminus0
    induction N with
    | zero => simp [pollackPlus, pollackMinus]
    | succ N ih =>
      unfold pollackPlus pollackMinus at ih ⊢
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have h1 : ((1 + T) ^ (p ^ (2 * N)) - 1) * phiPow p (2 * N + 1) (1 + T) =
          (1 + T) ^ (p ^ (2 * N + 1)) - 1 := by
        simpa using phiPow_mul p (2 * N + 1) (1 + T) (by omega)
      have h2 : ((1 + T) ^ (p ^ (2 * N + 1)) - 1) * phiPow p (2 * (N + 1)) (1 + T) =
          (1 + T) ^ (p ^ (2 * (N + 1))) - 1 := by
        have hs : 2 * (N + 1) - 1 = 2 * N + 1 := by omega
        simpa [hs] using phiPow_mul p (2 * (N + 1)) (1 + T) (by omega)
      calc T * (p : ℂ) ^ (2 * (N + 1)) *
            ((∏ k ∈ range N, phiPow p (2 * (k + 1)) (1 + T) / (p : ℂ)) *
              (phiPow p (2 * (N + 1)) (1 + T) / (p : ℂ)) *
             ((∏ k ∈ range N, phiPow p (2 * k + 1) (1 + T) / (p : ℂ)) *
              (phiPow p (2 * N + 1) (1 + T) / (p : ℂ))))
          = (T * (p : ℂ) ^ (2 * N) *
              ((∏ k ∈ range N, phiPow p (2 * (k + 1)) (1 + T) / (p : ℂ)) *
               (∏ k ∈ range N, phiPow p (2 * k + 1) (1 + T) / (p : ℂ)))) *
            phiPow p (2 * N + 1) (1 + T) * phiPow p (2 * (N + 1)) (1 + T) := by
              rw [show 2 * (N + 1) = 2 * N + 2 by omega, pow_add]; field_simp [hp_ne]
        _ = ((1 + T) ^ (p ^ (2 * N)) - 1) * phiPow p (2 * N + 1) (1 + T) *
            phiPow p (2 * (N + 1)) (1 + T) := by rw [ih]
        _ = ((1 + T) ^ (p ^ (2 * N + 1)) - 1) * phiPow p (2 * (N + 1)) (1 + T) := by rw [h1]
        _ = (1 + T) ^ (p ^ (2 * (N + 1))) - 1 := h2
  · -- 5. Root-of-unity vanishing of pollackPlus / pollackMinus
    intro p N n ζ hp hn hpn hprev
    have hphi_zero : phiPow p n ζ = 0 := by
      have hm := phiPow_mul p n ζ hn
      rw [hpn, sub_self] at hm
      exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hprev)
    constructor
    · rintro ⟨k, rfl⟩ hle
      have hk1 : 1 ≤ k := by omega
      have hkm : k - 1 ∈ range N := mem_range.mpr (by omega)
      unfold pollackPlus
      refine Finset.prod_eq_zero hkm ?_
      rw [show 1 + (ζ - 1) = ζ by ring, show 2 * (k - 1 + 1) = k + k by omega, hphi_zero, zero_div]
    · rintro ⟨k, rfl⟩ hle
      have hkm : k ∈ range N := mem_range.mpr (by omega)
      unfold pollackMinus
      refine Finset.prod_eq_zero hkm ?_
      rw [show 1 + (ζ - 1) = ζ by ring, hphi_zero, zero_div]
