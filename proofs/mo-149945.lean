import OMAStatements.S_mo_149945
import Mathlib

open Polynomial

open OMA.S_mo_149945 in
theorem OMA.solution : type_of% @OMA.S_mo_149945.main := by
  intro R _ _ _ _ π hπ hπ2 q f
  have hq2 : 2 ≤ q := by
    have := Finite.one_lt_card (α := IsLocalRing.ResidueField R)
    exact this
  have hc0 : ∀ (P : R[X]) (k : ℕ), (P ^ k).coeff 0 = (P.coeff 0) ^ k := by
    intro P k; simp [coeff_zero_eq_eval_zero, eval_pow]
  have hres : IsLocalRing.residue R π = 0 := (IsLocalRing.residue_eq_zero_iff π).mpr hπ
  have hstep : ∀ n, iterate f (n+1) = C π * iterate f n + iterate f n ^ q := by
    intro n
    show f.comp (iterate f n) = _
    simp [f, add_comp, mul_comp, pow_comp]
  have hzero : ∀ n, (iterate f n).coeff 0 = 0 := by
    intro n
    induction n with
    | zero => simp [iterate]
    | succ n ih =>
      rw [hstep, coeff_add, coeff_C_mul, hc0, ih, mul_zero, zero_pow (by omega),
        add_zero]
  have part3 : ∀ n : ℕ, (iterate f n).Monic ∧ (iterate f n).natDegree = q^n ∧
      (iterate f n).map (IsLocalRing.residue R) = X^(q^n) := by
    intro n
    induction n with
    | zero => simp [iterate]
    | succ n ih =>
      obtain ⟨hm, hd, hmap⟩ := ih
      have hqpos : 0 < q ^ n := pow_pos (by omega) n
      have hlt : (C π * iterate f n).natDegree < (iterate f n ^ q).natDegree := by
        rw [hm.natDegree_pow, hd]
        calc (C π * iterate f n).natDegree ≤ (iterate f n).natDegree := natDegree_C_mul_le _ _
          _ = q ^ n := hd
          _ < q * q ^ n := by nlinarith
      rw [hstep]
      refine ⟨(hm.pow q).add_of_right (degree_lt_degree hlt), ?_, ?_⟩
      · rw [natDegree_add_eq_right_of_natDegree_lt hlt, hm.natDegree_pow, hd, pow_succ, mul_comm]
      · rw [Polynomial.map_add, Polynomial.map_mul, map_C, hres, C_0, zero_mul, zero_add,
          Polynomial.map_pow, hmap, ← pow_mul, pow_succ]
  refine ⟨?_, ?_, part3, ?_⟩
  · have : f - C π * X = X ^ q := by simp [f]
    rw [this]
    exact pow_dvd_pow X hq2
  · simp [f, Polynomial.map_add, hres]
  · intro n
    obtain ⟨hm, hd, hmap⟩ := part3 n
    set P := iterate f n with hP
    let g : R[X] := C π + P ^ (q - 1)
    have hqpos : 0 < q ^ n := pow_pos (by omega) n
    have hdeg : (P ^ (q - 1)).natDegree = (q - 1) * q ^ n := by
      rw [hm.natDegree_pow, hd]
    have hdpos : 0 < (q - 1) * q ^ n := Nat.mul_pos (by omega) hqpos
    have hlt : (C π).natDegree < (P ^ (q - 1)).natDegree := by
      rw [natDegree_C, hdeg]; exact hdpos
    have hgm : g.Monic := (hm.pow (q - 1)).add_of_right (degree_lt_degree hlt)
    have hgd : g.natDegree = (q - 1) * q ^ n := by
      show (C π + P ^ (q - 1)).natDegree = _
      rw [natDegree_add_eq_right_of_natDegree_lt hlt, hdeg]
    have hgmap : g.map (IsLocalRing.residue R) = X ^ ((q - 1) * q ^ n) := by
      show (C π + P ^ (q - 1)).map _ = _
      rw [Polynomial.map_add, map_C, hres, C_0, zero_add, Polynomial.map_pow, hmap, ← pow_mul,
        mul_comm]
    refine ⟨g, ?_, hgm, by rw [hgd, mul_comm], ?_, ?_⟩
    · rw [hstep]
      show C π * P + P ^ q = P * (C π + P ^ (q - 1))
      have : q = (q - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    · have hE : g.IsEisensteinAt (IsLocalRing.maximalIdeal R) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hgm.leadingCoeff]
          exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ∘ (Ideal.eq_top_of_isUnit_mem _ · isUnit_one)
        · intro i hi
          rw [← IsLocalRing.residue_eq_zero_iff, ← coeff_map, hgmap, coeff_X_pow]
          rw [hgd] at hi
          simp [hi.ne]
        · show (C π + P ^ (q - 1)).coeff 0 ∉ _
          rw [coeff_add, coeff_C_zero, hc0, hP, hzero, zero_pow (by omega), add_zero]
          exact hπ2
      exact hE
    · have hE : g.IsEisensteinAt (IsLocalRing.maximalIdeal R) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hgm.leadingCoeff]
          exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ∘ (Ideal.eq_top_of_isUnit_mem _ · isUnit_one)
        · intro i hi
          rw [← IsLocalRing.residue_eq_zero_iff, ← coeff_map, hgmap, coeff_X_pow]
          rw [hgd] at hi
          simp [hi.ne]
        · show (C π + P ^ (q - 1)).coeff 0 ∉ _
          rw [coeff_add, coeff_C_zero, hc0, hP, hzero, zero_pow (by omega), add_zero]
          exact hπ2
      exact hE.irreducible (IsLocalRing.maximalIdeal.isMaximal R).isPrime hgm.isPrimitive
        (by rw [hgd]; exact hdpos)
