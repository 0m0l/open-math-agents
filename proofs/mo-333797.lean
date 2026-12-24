import OMAStatements.S_mo_333797
import Mathlib

open Finset BigOperators

private lemma geom_root_orthog {R : Type} [CommRing R] {M : ℕ} {ζ : R}
    (hM : 1 ≤ M) (hζM : ζ ^ M = 1)
    (hprim : ∀ d : ℕ, 0 < d → d < M → IsUnit (ζ ^ d - 1))
    (m n : Fin M) :
    ∑ k : Fin M, ζ ^ (k.1 * n.1) * (ζ ^ (M - m.1)) ^ k.1 = if n = m then (M : R) else 0 := by
  have hterm : ∀ k : Fin M, ζ ^ (k.1 * n.1) * (ζ ^ (M - m.1)) ^ k.1 = (ζ ^ (n.1 + (M - m.1))) ^ k.1 := by
    intro k; rw [← pow_mul, ← pow_add, ← pow_mul, show k.1 * n.1 + (M - m.1) * k.1 = (n.1 + (M - m.1)) * k.1 by ring]
  simp_rw [hterm]
  by_cases heq : n = m
  · subst heq
    simp only [↓reduceIte]
    simp [Nat.add_sub_cancel' n.2.le, hζM]
  · simp only [if_neg heq]
    set u : R := ζ ^ (n.1 + (M - m.1))
    have huM : u ^ M = 1 := by
      dsimp only [u]; rw [← pow_mul, mul_comm, pow_mul, hζM, one_pow]
    have hu_unit : IsUnit (u - 1) := by
      by_cases hlt : m.1 < n.1
      · have he : u = ζ ^ (n.1 - m.1) := by
          dsimp only [u]
          rw [show n.1 + (M - m.1) = M + (n.1 - m.1) by omega, pow_add, hζM, one_mul]
        rw [he]; exact hprim (n.1 - m.1) (by omega) (by omega)
      · have hgt : n.1 < m.1 := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h ↦ heq (Fin.ext h))
        have he : u = ζ ^ (n.1 + (M - m.1)) := rfl
        rw [he]; exact hprim (n.1 + (M - m.1)) (by omega) (by omega)
    have hgeom : ∀ t : ℕ, (u - 1) * ∑ k ∈ range t, u ^ k = u ^ t - 1 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    have hsum_eq : ∑ k : Fin M, u ^ k.1 = ∑ k ∈ range M, u ^ k :=
      Fin.sum_univ_eq_sum_range (fun k ↦ u ^ k) M
    rw [hsum_eq]
    have h0 : (u - 1) * ∑ k ∈ range M, u ^ k = 0 := by rw [hgeom M, huM, sub_self]
    exact hu_unit.mul_left_cancel (by rw [mul_zero]; exact h0)

theorem OMA.solution : type_of% @OMA.S_mo_333797.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Vatsal congruence preservation
    intro R _ I ι S w χ a b hmod
    rw [← Finset.sum_sub_distrib]
    refine I.sum_mem fun n hn ↦ ?_
    rw [show w n * χ n * a n - w n * χ n * b n = (w n * χ n) * (a n - b n) by ring]
    exact I.mul_mem_left _ (hmod n hn)
  · -- 2. Untwisted converse fails
    intro p r hp hr
    refine ⟨![0, 1, 1, -1], ![0, 1, 0, 0], rfl, rfl, rfl, rfl, by decide, ?_⟩
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, sub_zero]
    intro hdvd
    have h1 : (p ^ r : ℕ) ∣ 1 := by exact_mod_cast hdvd
    have hgt : 1 < p ^ r := one_lt_pow₀ hp.one_lt (by omega)
    have hle := Nat.le_of_dvd one_pos h1
    omega
  · -- 3. Converse with all additive character twists over ℂ
    intro M hM a b htw
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
    have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have hζM : ζ ^ M = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]
      rw [show (M : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) = 2 * Real.pi * Complex.I by field_simp [hM_ne],
        Complex.exp_two_pi_mul_I]
    have hprim : ∀ d : ℕ, 0 < d → d < M → IsUnit (ζ ^ d - 1) := by
      intro d hd0 hdM
      refine IsUnit.mk0 _ (sub_ne_zero.mpr fun h1 ↦ ?_)
      dsimp only [ζ] at h1
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hratio : (d : ℂ) = (k : ℂ) * (M : ℂ) := by
        have h2pi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
        have heq : (d : ℂ) / (M : ℂ) * (2 * Real.pi * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hk
        have := mul_right_cancel₀ h2pi heq
        field_simp [hM_ne] at this ⊢; exact this
      have hkZ : (d : ℤ) = k * (M : ℤ) := by exact_mod_cast hratio
      have h1' : (M : ℤ) ∣ (d : ℤ) := ⟨k, by linarith⟩
      have h2' : M ∣ d := by exact_mod_cast h1'
      have := Nat.le_of_dvd hd0 h2'; omega
    have htw' : ∀ k : Fin M, ∑ n : Fin M, ζ ^ (k.1 * n.1) * (a n - b n) = 0 := by
      intro k
      have hk := htw k
      have hpow : ∀ n : Fin M,
          Complex.exp (2 * Real.pi * Complex.I * ((k.1 * n.1 : ℕ) : ℂ) / (M : ℂ)) = ζ ^ (k.1 * n.1) := fun n ↦ by
        dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
      simp_rw [hpow] at hk
      simp_rw [mul_sub, Finset.sum_sub_distrib, hk, sub_self]
    funext m
    have hinv : (M : ℂ) * (a m - b m) = 0 := by
      have h0 : ∑ k : Fin M, (ζ ^ (M - m.1)) ^ k.1 * ∑ n : Fin M, ζ ^ (k.1 * n.1) * (a n - b n) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [htw' k, mul_zero]
      have hswap : ∑ k : Fin M, (ζ ^ (M - m.1)) ^ k.1 * ∑ n : Fin M, ζ ^ (k.1 * n.1) * (a n - b n) =
          ∑ n : Fin M, (∑ k : Fin M, ζ ^ (k.1 * n.1) * (ζ ^ (M - m.1)) ^ k.1) * (a n - b n) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hswap] at h0
      simp_rw [geom_root_orthog hM hζM hprim m] at h0
      simpa using h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hinv).resolve_left hM_ne)
  · -- 4. Converse modulo p^r via primitive M-th root of unity
    intro R _ M ζ hM hMu hζM hprim a b htw
    have htw' : ∀ k : Fin M, ∑ n : Fin M, ζ ^ (k.1 * n.1) * (a n - b n) = 0 := fun k ↦ by
      simp_rw [mul_sub, Finset.sum_sub_distrib, htw k, sub_self]
    funext m
    have hinv : (M : R) * (a m - b m) = 0 := by
      have h0 : ∑ k : Fin M, (ζ ^ (M - m.1)) ^ k.1 * ∑ n : Fin M, ζ ^ (k.1 * n.1) * (a n - b n) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [htw' k, mul_zero]
      have hswap : ∑ k : Fin M, (ζ ^ (M - m.1)) ^ k.1 * ∑ n : Fin M, ζ ^ (k.1 * n.1) * (a n - b n) =
          ∑ n : Fin M, (∑ k : Fin M, ζ ^ (k.1 * n.1) * (ζ ^ (M - m.1)) ^ k.1) * (a n - b n) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hswap] at h0
      simp_rw [geom_root_orthog hM hζM hprim m] at h0
      simpa using h0
    exact sub_eq_zero.mp (hMu.mul_left_cancel (by rw [mul_zero]; exact hinv))
