import OMAStatements.S_mo_409925

open OMA.S_mo_409925

namespace OMA.P_mo_409925
end OMA.P_mo_409925

theorem OMA.solution : type_of% @OMA.S_mo_409925.main := by
  intro R k _ _ q π hπ
  intro P I
  have hC : PowerSeries.map q (PowerSeries.C π) = 0 := by
    rw [PowerSeries.map_C, hπ, map_zero]
  have hP : P ≤ RingHom.ker (PowerSeries.map q) := by
    rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hC
  refine ⟨?_, ?_⟩
  · intro n hn
    have hmem : (PowerSeries.X : PowerSeries R) ^ n ∈ I ^ n :=
      Ideal.pow_mem_pow (Ideal.subset_span (by simp)) n
    have h2 := hP (hn hmem)
    rw [RingHom.mem_ker, map_pow, PowerSeries.map_X] at h2
    have h3 := congrArg (PowerSeries.coeff n) h2
    rw [PowerSeries.coeff_X_pow_self, map_zero] at h3
    exact one_ne_zero h3
  · intro hred
    let J : Ideal (PowerSeries R) :=
      Ideal.comap (PowerSeries.map q) (Ideal.span {(PowerSeries.X : PowerSeries k) ^ 2})
    have hPJ : P ≤ J := by
      intro x hx
      have := hP hx
      rw [RingHom.mem_ker] at this
      rw [Ideal.mem_comap, this]
      exact Ideal.zero_mem _
    have hX2 : (PowerSeries.X : PowerSeries R) ^ 2 ∈ P ⊔ I ^ 2 :=
      Ideal.mem_sup_right (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) 2)
    have hI2J : I ^ 2 ≤ J := by
      have hIK : I ≤ Ideal.comap (PowerSeries.map q)
          (Ideal.span {(PowerSeries.X : PowerSeries k)}) := by
        rw [Ideal.span_le]
        intro x hx
        rcases hx with hx | hx
        · subst hx
          rw [SetLike.mem_coe, Ideal.mem_comap, hC]
          exact Ideal.zero_mem _
        · rw [Set.mem_singleton_iff] at hx
          subst hx
          rw [SetLike.mem_coe, Ideal.mem_comap, PowerSeries.map_X]
          exact Ideal.subset_span rfl
      have h1 := (Ideal.pow_right_mono hIK 2).trans (Ideal.le_comap_pow _ 2)
      rw [Ideal.span_singleton_pow] at h1
      exact h1
    have hnil : IsNilpotent (Ideal.Quotient.mk (P ⊔ I ^ 2) PowerSeries.X) := by
      refine ⟨2, ?_⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact hX2
    have h0 := hred.eq_zero _ hnil
    rw [Ideal.Quotient.eq_zero_iff_mem] at h0
    have hXJ : (PowerSeries.X : PowerSeries R) ∈ J := sup_le hPJ hI2J h0
    have h4 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ PowerSeries.X := by
      have : PowerSeries.map q PowerSeries.X ∈ Ideal.span {(PowerSeries.X : PowerSeries k) ^ 2} := hXJ
      rw [PowerSeries.map_X, Ideal.mem_span_singleton] at this
      exact this
    rw [PowerSeries.X_pow_dvd_iff] at h4
    have h5 := h4 1 (by norm_num)
    rw [PowerSeries.coeff_one_X] at h5
    exact one_ne_zero h5
