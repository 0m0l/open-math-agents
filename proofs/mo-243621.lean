import OMAStatements.S_mo_243621
import Mathlib

open IsLocalRing Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_243621.main := by
  intro A B _ _ _ _ _ _ _ _ _ _ hcB hfin p l _ hl _ _ hinj hrank hmax
  classical
  have : Module.IsTorsionFree A B := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have : Module.Free A B := inferInstance
  have hIm : ((maximalIdeal A).map (algebraMap A B)).IsMaximal := by
    rw [hmax]; exact maximalIdeal.isMaximal B
  have : IsAdicComplete ((maximalIdeal A).map (algebraMap A B)) B := by
    rw [hmax]; exact hcB
  let : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  let : Field (B ⧸ (maximalIdeal A).map (algebraMap A B)) := Ideal.Quotient.field _
  have hfr : Module.finrank (A ⧸ maximalIdeal A)
      (B ⧸ (maximalIdeal A).map (algebraMap A B)) = l := by
    rw [IsLocalRing.finrank_quotient_map, hrank]
  have : Module.Finite (A ⧸ maximalIdeal A) (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    Module.Finite.of_restrictScalars_finite A _ _
  have hker : LinearMap.ker (Algebra.trace (A ⧸ maximalIdeal A)
      (B ⧸ (maximalIdeal A).map (algebraMap A B))) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_self, hfr]
    exact hl.one_lt
  obtain ⟨xb, hxb, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have : Finite (A ⧸ maximalIdeal A) := hfin
  have : Finite (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    Module.finite_of_finite (A ⧸ maximalIdeal A)
  have := Fintype.ofFinite (B ⧸ (maximalIdeal A).map (algebraMap A B))
  have hpow := FiniteField.pow_card_sub_one_eq_one xb hx0
  have hcard : 1 < Fintype.card (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    Fintype.one_lt_card
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xb
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card (B ⧸ (maximalIdeal A).map (algebraMap A B)) - 1 :=
    ⟨_, rfl⟩
  rw [← hN] at hpow
  have hNpos : 0 < N := by omega
  have hNk : ((N : ℕ) : B ⧸ (maximalIdeal A).map (algebraMap A B)) = -1 := by
    have h0 := FiniteField.cast_card_eq_zero (B ⧸ (maximalIdeal A).map (algebraMap A B))
    rw [hN, Nat.cast_sub hcard.le, h0]
    simp
  have hmonic : (X ^ N - C (1 : B)).Monic := monic_X_pow_sub_C 1 hNpos.ne'
  have h1 : (X ^ N - C (1 : B)).eval x ∈ (maximalIdeal A).map (algebraMap A B) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp [hpow]
  have h2 : IsUnit (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B))
      ((derivative (X ^ N - C (1 : B))).eval x)) := by
    rw [isUnit_iff_ne_zero]
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul,
      eval_pow, eval_X, eval_natCast, map_mul, map_pow, map_natCast]
    exact mul_ne_zero (by rw [hNk]; simp) (pow_ne_zero _ hx0)
  obtain ⟨ζ, hroot, hζ⟩ := HenselianRing.is_henselian (R := B)
    (I := (maximalIdeal A).map (algebraMap A B)) _ hmonic x h1 h2
  refine ⟨ζ, N, hNpos, ?_, ?_⟩
  · have : ζ ^ N - 1 = 0 := by simpa [IsRoot.def] using hroot
    exact sub_eq_zero.mp this
  · have hq := Algebra.trace_quotient_mk (R := A) (S := B) ζ
    rw [Ideal.Quotient.eq.mpr hζ, LinearMap.mem_ker.mp hxb] at hq
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq.symm
