import OMAStatements.S_mo_295406
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace OMA.P_mo_295406

open OMA.S_mo_295406

private theorem frobenius_disc_neg :
    ∀ (p : ℕ) (a : ℤ), Nat.Prime p → a ^ 2 ≤ 4 * (p : ℤ) → a ^ 2 < 4 * (p : ℤ) := by
  intro p a hp hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hnat : a.natAbs * a.natAbs = 4 * p := by
      have h1 : ((a.natAbs : ℤ) ^ 2) = 4 * (p : ℤ) := by
        rw [Int.natAbs_sq]
        exact heq
      have h2 : a.natAbs ^ 2 = 4 * p := by exact_mod_cast h1
      simpa [sq] using h2
    have heven : 2 ∣ a.natAbs := by
      by_contra hodd
      have hmod : a.natAbs % 2 = 1 := by omega
      have hsq : (a.natAbs * a.natAbs) % 2 = 1 := by
        rw [Nat.mul_mod, hmod]
      omega
    rcases heven with ⟨k, hk⟩
    have hkp : k * k = p := by
      rw [hk] at hnat
      nlinarith
    have hdvd : k ∣ p := ⟨k, hkp.symm⟩
    rcases hp.eq_one_or_self_of_dvd k hdvd with hk1 | hkp'
    · subst hk1
      have hp1 : p = 1 := by omega
      exact hp.ne_one hp1
    · subst hkp'
      have h2 : 2 ≤ k := hp.two_le
      nlinarith

private theorem frobenius_indep :
    ∀ {R : Type} [Ring R] [CharZero R] (p : ℕ) (a : ℤ) (π : R),
      Nat.Prime p → a ^ 2 ≤ 4 * (p : ℤ) →
      π * π - (a : R) * π + (p : R) = 0 →
      (∀ m n : ℤ, (m : R) + (n : R) * π = 0 → m = 0 ∧ n = 0) ∧
      ZLinearIndep4 (nsFrobClasses π) := by
  intro R _ _ p a π hp hle hchar
  have hlt : a ^ 2 < 4 * (p : ℤ) := frobenius_disc_neg p a hp hle
  have hpair : ∀ m n : ℤ, (m : R) + (n : R) * π = 0 → m = 0 ∧ n = 0 := by
    intro m n hlin
    have hnp : (n : R) * π = -(m : R) := eq_neg_of_add_eq_zero_right hlin
    have hcomm : π * (n : R) = (n : R) * π := (Int.cast_commute n π).symm.eq
    have hquad_R : ((m ^ 2 + a * m * n + (p : ℤ) * n ^ 2 : ℤ) : R) = 0 := by
      have h0 : (n : R) * (n : R) * (π * π - (a : R) * π + (p : R)) = 0 := by
        rw [hchar, mul_zero]
      have h1 : (n : R) * (n : R) * (π * π - (a : R) * π + (p : R)) =
          ((n : R) * π) * ((n : R) * π) - (a : R) * (n : R) * ((n : R) * π) +
            (p : R) * ((n : R) * (n : R)) := by
        have hpa : (n : R) * (n : R) * (π * π) = ((n : R) * π) * ((n : R) * π) := by
          calc (n : R) * (n : R) * (π * π)
              = (n : R) * ((n : R) * π) * π := by simp only [mul_assoc]
            _ = (n : R) * (π * (n : R)) * π := by rw [← hcomm]
            _ = ((n : R) * π) * ((n : R) * π) := by simp only [mul_assoc]
        have hpb : (n : R) * (n : R) * ((a : R) * π) = (a : R) * (n : R) * ((n : R) * π) := by
          have ha : (n : R) * (a : R) = (a : R) * (n : R) := by
            rw [← Int.cast_mul, ← Int.cast_mul, mul_comm]
          calc (n : R) * (n : R) * ((a : R) * π)
              = (n : R) * ((n : R) * (a : R)) * π := by simp only [mul_assoc]
            _ = (n : R) * ((a : R) * (n : R)) * π := by rw [ha]
            _ = ((n : R) * (a : R)) * ((n : R) * π) := by simp only [mul_assoc]
            _ = (a : R) * (n : R) * ((n : R) * π) := by rw [ha]
        have hpc : (n : R) * (n : R) * (p : R) = (p : R) * ((n : R) * (n : R)) := by
          rw [← Int.cast_mul, ← Int.cast_natCast, ← Int.cast_mul, ← Int.cast_mul, mul_comm]
        rw [mul_add, mul_sub, hpa, hpb, hpc]
      rw [h1, hnp] at h0
      have h2 : (-(m : R)) * (-(m : R)) - (a : R) * (n : R) * (-(m : R)) +
          (p : R) * ((n : R) * (n : R)) = ((m ^ 2 + a * m * n + (p : ℤ) * n ^ 2 : ℤ) : R) := by
        simp only [neg_mul, mul_neg, neg_neg, sub_neg_eq_add]
        push_cast
        have hmn : (a : R) * (n : R) * (m : R) = (a : R) * (m : R) * (n : R) := by
          rw [mul_assoc, ← Int.cast_mul, mul_comm n m, Int.cast_mul, ← mul_assoc]
        rw [hmn, sq, sq]
      rw [← h2]
      exact h0
    have hquad_Z : m ^ 2 + a * m * n + (p : ℤ) * n ^ 2 = 0 := Int.cast_eq_zero.mp hquad_R
    have hcomp : (2 * m + a * n) ^ 2 + (4 * (p : ℤ) - a ^ 2) * n ^ 2 = 0 := by
      nlinarith
    have hn0 : n = 0 := by
      by_contra hn
      have hn2 : 0 < n ^ 2 := by positivity
      have hterm1 : 0 ≤ (2 * m + a * n) ^ 2 := sq_nonneg _
      have hterm2 : 0 < (4 * (p : ℤ) - a ^ 2) * n ^ 2 := by nlinarith
      linarith
    subst hn0
    have hmR : (m : R) = 0 := by
      simpa using hlin
    exact ⟨Int.cast_eq_zero.mp hmR, rfl⟩
  refine ⟨hpair, ?_⟩
  intro c hsum
  rw [Fin.sum_univ_four] at hsum
  simp only [nsFrobClasses, Prod.smul_mk, Prod.mk_add_mk, zsmul_eq_mul,
    mul_zero, mul_one, add_zero, zero_add, Int.cast_id, Prod.mk_eq_zero] at hsum
  rcases hsum with ⟨hc0, hc1, hc23⟩
  have h23 : c 2 = 0 ∧ c 3 = 0 := hpair (c 2) (c 3) hc23
  intro i
  fin_cases i
  · exact hc0
  · exact hc1
  · exact h23.1
  · exact h23.2

private def det3 (u v w : Fin 3 → ℤ) : ℤ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
  u 1 * (v 0 * w 2 - v 2 * w 0) +
  u 2 * (v 0 * w 1 - v 1 * w 0)

private theorem exists_nontrivial_relation_z3 (v : Fin 4 → (Fin 3 → ℤ)) :
    ∃ c : Fin 4 → ℤ, (∃ i : Fin 4, c i ≠ 0) ∧ (∑ i : Fin 4, c i • v i) = 0 := by
  let M0 := det3 (v 1) (v 2) (v 3)
  let M1 := -det3 (v 0) (v 2) (v 3)
  let M2 := det3 (v 0) (v 1) (v 3)
  let M3 := -det3 (v 0) (v 1) (v 2)
  by_cases hM : M0 ≠ 0 ∨ M1 ≠ 0 ∨ M2 ≠ 0 ∨ M3 ≠ 0
  · refine ⟨![M0, M1, M2, M3], ?_, ?_⟩
    · rcases hM with h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
    · ext j
      rw [Fin.sum_univ_four]
      fin_cases j <;> simp [M0, M1, M2, M3, det3] <;> ring
  · push Not at hM
    have hdet012 : det3 (v 0) (v 1) (v 2) = 0 := by linarith [hM.2.2.2]
    let d01 := v 0 0 * v 1 1 - v 0 1 * v 1 0
    let d02 := v 0 0 * v 1 2 - v 0 2 * v 1 0
    let d12 := v 0 1 * v 1 2 - v 0 2 * v 1 1
    by_cases hd01 : d01 ≠ 0
    · refine ⟨![v 1 0 * v 2 1 - v 1 1 * v 2 0, -(v 0 0 * v 2 1 - v 0 1 * v 2 0), d01, 0],
        ⟨2, hd01⟩, ?_⟩
      ext j
      rw [Fin.sum_univ_four]
      fin_cases j <;> simp [d01]
      · ring
      · ring
      · dsimp only [det3] at hdet012; linarith
    · by_cases hd02 : d02 ≠ 0
      · refine ⟨![v 1 0 * v 2 2 - v 1 2 * v 2 0, -(v 0 0 * v 2 2 - v 0 2 * v 2 0), d02, 0],
          ⟨2, hd02⟩, ?_⟩
        ext j
        rw [Fin.sum_univ_four]
        fin_cases j <;> simp [d02]
        · ring
        · dsimp only [det3] at hdet012; linarith
        · ring
      · by_cases hd12 : d12 ≠ 0
        · refine ⟨![v 1 1 * v 2 2 - v 1 2 * v 2 1, -(v 0 1 * v 2 2 - v 0 2 * v 2 1), d12, 0],
            ⟨2, hd12⟩, ?_⟩
          ext j
          rw [Fin.sum_univ_four]
          fin_cases j <;> simp [d12]
          · dsimp only [det3] at hdet012; linarith
          · ring
          · ring
        · push Not at hd01 hd02 hd12
          by_cases hv0 : v 0 0 ≠ 0
          · refine ⟨![v 1 0, -v 0 0, 0, 0], ⟨1, neg_ne_zero.mpr hv0⟩, ?_⟩
            ext j
            rw [Fin.sum_univ_four]
            fin_cases j <;> simp <;> dsimp only [d01, d02] at hd01 hd02 <;> linarith
          · by_cases hv1 : v 0 1 ≠ 0
            · refine ⟨![v 1 1, -v 0 1, 0, 0], ⟨1, neg_ne_zero.mpr hv1⟩, ?_⟩
              ext j
              rw [Fin.sum_univ_four]
              fin_cases j <;> simp <;> dsimp only [d01, d12] at hd01 hd12 <;> linarith
            · by_cases hv2 : v 0 2 ≠ 0
              · refine ⟨![v 1 2, -v 0 2, 0, 0], ⟨1, neg_ne_zero.mpr hv2⟩, ?_⟩
                ext j
                rw [Fin.sum_univ_four]
                fin_cases j <;> simp <;> dsimp only [d02, d12] at hd02 hd12 <;> linarith
              · push Not at hv0 hv1 hv2
                refine ⟨![1, 0, 0, 0], ⟨0, one_ne_zero⟩, ?_⟩
                ext j
                rw [Fin.sum_univ_four]
                fin_cases j <;> simp [hv0, hv1, hv2]

private theorem no_surjection_z3_to_indep4 :
    ∀ {M : Type} [AddCommGroup M] (w : Fin 4 → M),
      ZLinearIndep4 w →
      ¬ ∃ φ : (Fin 3 → ℤ) →+ M, Function.Surjective φ := by
  intro M _ w hindep ⟨φ, hsurj⟩
  let v : Fin 4 → (Fin 3 → ℤ) := fun i => Classical.choose (hsurj (w i))
  have hv : ∀ i : Fin 4, φ (v i) = w i := fun i => Classical.choose_spec (hsurj (w i))
  obtain ⟨c, ⟨i₀, hi₀⟩, hrel⟩ := exists_nontrivial_relation_z3 v
  have hmap : (∑ i : Fin 4, c i • w i) = 0 := by
    calc (∑ i : Fin 4, c i • w i)
        = ∑ i : Fin 4, φ (c i • v i) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [map_zsmul, hv i]
      _ = φ (∑ i : Fin 4, c i • v i) := (map_sum φ _ _).symm
      _ = φ 0 := by rw [hrel]
      _ = 0 := map_zero φ
  exact hi₀ (hindep c hmap i₀)

private theorem ns_specialization_never_surjective :
    ∀ {R : Type} [Ring R] [CharZero R] (p : ℕ) (a : ℤ) (π : R),
      Nat.Prime p → a ^ 2 ≤ 4 * (p : ℤ) →
      π * π - (a : R) * π + (p : R) = 0 →
      ¬ ∃ φ : (Fin 3 → ℤ) →+ (ℤ × ℤ × R), Function.Surjective φ := by
  intro R _ _ p a π hp hle hchar
  exact no_surjection_z3_to_indep4 (nsFrobClasses π) (frobenius_indep p a π hp hle hchar).2

private theorem e11_verification :
    (¬ ∃ z : ℤ, (-4096 : ℚ) / 11 = (z : ℚ)) ∧
    traceE11 2 = -2 ∧ traceE11 3 = -1 ∧ traceE11 5 = 1 ∧ traceE11 7 = -2 ∧
    traceE11 2 ^ 2 < 4 * 2 ∧ traceE11 3 ^ 2 < 4 * 3 ∧
    traceE11 5 ^ 2 < 4 * 5 ∧ traceE11 7 ^ 2 < 4 * 7 := by
  refine ⟨?_, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩
  rintro ⟨z, hz⟩
  have h1 : ((-4096 : ℤ) : ℚ) = ((11 * z : ℤ) : ℚ) := by
    push_cast
    linarith
  have h2 : (-4096 : ℤ) = 11 * z := Int.cast_inj.mp h1
  omega

private theorem k3_parity_obstruction :
    ∀ (d m_plus m_minus r_cyc r_noncyc : ℕ),
      m_plus + m_minus + 2 * r_cyc + 2 * r_noncyc = 2 * d →
      Even (m_plus + m_minus + 2 * r_cyc) ∧
      ∀ (ρ_odd : ℕ), Odd ρ_odd → m_plus + m_minus + 2 * r_cyc ≠ ρ_odd := by
  intro d m_plus m_minus r_cyc r_noncyc hsum
  have heven : Even (m_plus + m_minus + 2 * r_cyc) := ⟨d - r_noncyc, by omega⟩
  refine ⟨heven, ?_⟩
  rintro ρ_odd ⟨k, hk⟩ heq
  omega

end OMA.P_mo_295406

theorem OMA.solution : type_of% @OMA.S_mo_295406.main :=
  ⟨OMA.P_mo_295406.frobenius_disc_neg,
   OMA.P_mo_295406.frobenius_indep,
   OMA.P_mo_295406.no_surjection_z3_to_indep4,
   OMA.P_mo_295406.ns_specialization_never_surjective,
   OMA.P_mo_295406.e11_verification,
   OMA.P_mo_295406.k3_parity_obstruction⟩
