import OMAStatements.S_mo_346180
import Mathlib

/-!
Part 1: if f^n g ∈ I ⊆ J with J primary and f ∉ rad J, primality of J gives g ∈ J. Conversely
each J ∈ Q contains some f^(n J) g, and with N the sum of the n J, f^N g lies in every J, hence in
the infimum I.
Part 2: a point of the closure kills every g of the saturation, since such a g vanishes off
V(f) on V(I). Conversely if h vanishes on V(I) minus V(f), then f h vanishes on V(I), so by the
Nullstellensatz (f h)^m = f^m h^m ∈ I, and h^m (hence h) vanishes at the point.
-/

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_346180.main := by
  refine ⟨fun {R} _ I Q f hQ hprim g => ?_, fun {k σ} _ _ _ I f => ?_⟩
  · constructor
    · rintro ⟨n, hn⟩ J hJ hfJ
      have hIJ : Q.inf id ≤ id J := Finset.inf_le hJ
      rw [hQ] at hIJ
      have hmem : g * f ^ n ∈ J := by
        rw [mul_comm]
        exact hIJ hn
      rcases (Ideal.isPrimary_iff.mp (hprim J hJ)).2 hmem with h | h
      · exact h
      · exact absurd ((Ideal.isPrime_radical (hprim J hJ)).mem_of_pow_mem n h) hfJ
    · intro h
      classical
      have hJ' : ∀ J : Ideal R, ∃ n : ℕ, J ∈ Q → f ^ n * g ∈ J := by
        intro J
        by_cases hJ : J ∈ Q
        · by_cases hfJ : f ∈ J.radical
          · obtain ⟨n, hn⟩ := hfJ
            exact ⟨n, fun _ => J.mul_mem_right g hn⟩
          · exact ⟨0, fun _ => J.mul_mem_left _ (h J hJ hfJ)⟩
        · exact ⟨0, fun h' => absurd h' hJ⟩
      choose n hn using hJ'
      refine ⟨∑ J ∈ Q, n J, ?_⟩
      rw [← hQ]
      refine Submodule.mem_finsetInf.2 fun J hJ => ?_
      show _ ∈ J
      have hle : n J ≤ ∑ J ∈ Q, n J := Finset.single_le_sum (fun i _ => Nat.zero_le (n i)) hJ
      rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
      exact J.mul_mem_left _ (hn J hJ)
  · ext x
    constructor
    · intro hx
      show ∀ g : MvPolynomial σ k, (∃ n : ℕ, f ^ n * g ∈ I) → aeval x g = 0
      rintro g ⟨n, hn⟩
      refine MvPolynomial.mem_zeroLocus_iff.1 hx g
        (MvPolynomial.mem_vanishingIdeal_iff.2 fun y hy => ?_)
      obtain ⟨hyI, hyf⟩ := hy
      have := MvPolynomial.mem_zeroLocus_iff.1 hyI _ hn
      rw [map_mul, map_pow] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hyf)
    · intro hx
      have hx' : ∀ g : MvPolynomial σ k, (∃ n : ℕ, f ^ n * g ∈ I) → aeval x g = 0 := hx
      refine MvPolynomial.mem_zeroLocus_iff.2 fun h hh => ?_
      have hfh : f * h ∈ vanishingIdeal k (zeroLocus k I) :=
        MvPolynomial.mem_vanishingIdeal_iff.2 fun y hy => by
          rw [map_mul]
          by_cases hyf : aeval y f = 0
          · rw [hyf, zero_mul]
          · rw [MvPolynomial.mem_vanishingIdeal_iff.1 hh y ⟨hy, hyf⟩, mul_zero]
      rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hfh
      obtain ⟨m, hm⟩ := hfh
      have := hx' (h ^ m) ⟨m, by rw [← mul_pow]; exact hm⟩
      rw [map_pow] at this
      exact eq_zero_of_pow_eq_zero this
