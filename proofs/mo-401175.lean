import OMAStatements.S_mo_401175
import Mathlib

open Polynomial

lemma OMA.P401175.odd (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ x : ℚ_[p], x ^ 2 = 1 - (p : ℚ_[p]) := by
  have hpp : p.Prime := Fact.out
  set F : Polynomial ℤ_[p] := X ^ 2 - C (1 - (p : ℤ_[p])) with hF
  have h1 : F.aeval (1 : ℤ_[p]) = (p : ℤ_[p]) := by simp [hF]
  have h2 : F.derivative.aeval (1 : ℤ_[p]) = 2 := by
    simp [hF]; exact one_add_one_eq_two
  have hn2 : ‖(2 : ℤ_[p])‖ = 1 := by
    have : ((2 : ℕ) : ℤ_[p]) = 2 := by norm_num
    rw [← this, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes hpp Nat.prime_two).mpr hp
  have hnorm : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    rw [h1, h2, hn2, PadicInt.norm_p]
    have : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    simpa using inv_lt_one_of_one_lt₀ this
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  refine ⟨(z : ℚ_[p]), ?_⟩
  have hz' : z ^ 2 - (1 - (p : ℤ_[p])) = 0 := by simpa [hF] using hz
  have : z ^ 2 = 1 - (p : ℤ_[p]) := sub_eq_zero.mp hz'
  have := congrArg (fun w : ℤ_[p] => (w : ℚ_[p])) this
  simpa using this

lemma OMA.P401175.two : ∃ x : ℚ_[2], x ^ 2 = -7 := by
  set F : Polynomial ℤ_[2] := X ^ 2 + C ((7 : ℕ) : ℤ_[2]) with hF
  have h1 : F.aeval (1 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 3 := by
    rw [hF]; simp only [map_add, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    push_cast; norm_num
  have h2 : F.derivative.aeval (1 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := by
    simp [hF]; norm_num
  have hnorm : ‖F.aeval (1 : ℤ_[2])‖ < ‖F.derivative.aeval (1 : ℤ_[2])‖ ^ 2 := by
    rw [h1, h2, PadicInt.norm_p_pow, PadicInt.norm_p]
    norm_num
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  refine ⟨(z : ℚ_[2]), ?_⟩
  have hz' : z ^ 2 + ((7 : ℕ) : ℤ_[2]) = 0 := by simpa only [hF, map_add, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] using hz
  have : z ^ 2 = -((7 : ℕ) : ℤ_[2]) := eq_neg_of_add_eq_zero_left hz'
  have := congrArg (fun w : ℤ_[2] => (w : ℚ_[2])) this
  simp only [PadicInt.coe_pow, PadicInt.coe_neg, PadicInt.coe_natCast] at this
  rw [this]; norm_num

theorem OMA.solution : type_of% @OMA.S_mo_401175.main := by
  refine ⟨fun p _ hp => OMA.P401175.odd p hp, OMA.P401175.two, ?_⟩
  intro p _ K _ _ _ f
  have hpp : p.Prime := Fact.out
  by_cases hp : p = 2
  · subst hp
    obtain ⟨x, hx⟩ := OMA.P401175.two
    have := congrArg f hx
    rw [map_pow, map_neg] at this
    have h7 : f 7 = 7 := map_ofNat f 7
    rw [h7] at this
    have : (0 : K) ≤ -7 := this ▸ sq_nonneg _
    linarith
  · obtain ⟨x, hx⟩ := OMA.P401175.odd p hp
    have := congrArg f hx
    rw [map_pow, map_sub, map_one, map_natCast] at this
    have hp1 : (1 : K) < p := by exact_mod_cast hpp.one_lt
    have : (0 : K) ≤ 1 - p := this ▸ sq_nonneg _
    linarith
