import OMAStatements.S_mo_346180
import Mathlib

open Set MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_346180.main := by
  refine ⟨fun {R} _ I Q f hQ hprim g => ⟨?_, ?_⟩, fun {k σ} _ _ _ I f => ?_⟩
  · rintro ⟨n, hn⟩ J hJ hf
    have hIJ : I ≤ J := hQ ▸ Finset.inf_le hJ
    have h1 : g * f ^ n ∈ J := by rw [mul_comm]; exact hIJ hn
    rcases (Ideal.isPrimary_iff.1 (hprim J hJ)).2 h1 with h | h
    · exact h
    · exfalso; apply hf
      obtain ⟨m, hm⟩ := h
      exact ⟨n * m, by rw [pow_mul]; exact hm⟩
  · intro h
    have hex : ∀ J ∈ Q, ∃ n : ℕ, ∀ m, n ≤ m → f ^ m * g ∈ J := by
      intro J hJ
      by_cases hf : f ∈ J.radical
      · obtain ⟨n, hn⟩ := hf
        refine ⟨n, fun m hm => ?_⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
        rw [pow_add, mul_assoc]
        exact J.mul_mem_right _ hn
      · exact ⟨0, fun m _ => J.mul_mem_left _ (h J hJ hf)⟩
    choose! N hN using hex
    refine ⟨Q.sup N, ?_⟩
    rw [← hQ, ← Ideal.span_singleton_le_iff_mem]
    refine Finset.le_inf fun J hJ => ?_
    rw [id, Ideal.span_singleton_le_iff_mem]
    exact hN J hJ _ (Finset.le_sup hJ)
  · ext x
    constructor
    · intro hx g ⟨n, hn⟩
      apply hx
      rw [mem_vanishingIdeal_iff]
      intro y ⟨hyZ, hyf⟩
      have h1 := hyZ _ hn
      rw [map_mul, map_pow] at h1
      exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hyf)
    · intro hx g hg
      rw [mem_vanishingIdeal_iff] at hg
      have h1 : g * f ∈ vanishingIdeal k (zeroLocus k I) := by
        rw [mem_vanishingIdeal_iff]
        intro y hy
        rw [map_mul]
        by_cases hfy : aeval y f = 0
        · rw [hfy, mul_zero]
        · rw [hg y ⟨hy, hfy⟩, zero_mul]
      rw [vanishingIdeal_zeroLocus_eq_radical] at h1
      obtain ⟨m, hm⟩ := h1
      have h2 := hx (g ^ m) ⟨m, by rw [mul_comm, ← mul_pow]; exact hm⟩
      rw [map_pow] at h2
      first
        | exact pow_eq_zero h2
        | exact eq_zero_of_pow_eq_zero h2
        | exact pow_eq_zero_iff'.1 h2 |>.1
