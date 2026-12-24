import OMAStatements.S_mo_333797
import Mathlib

namespace OMA_H_S

theorem key (R : Type) [CommRing R] (M : ℕ) (ζ : R)
    (hu : IsUnit (M : R)) (h1 : ζ ^ M = 1)
    (hd : ∀ d : ℕ, 0 < d → d < M → IsUnit (ζ ^ d - 1))
    (a b : Fin M → R)
    (h : ∀ k : Fin M, ∑ n : Fin M, ζ ^ (k.1 * n.1) * a n = ∑ n : Fin M, ζ ^ (k.1 * n.1) * b n) :
    a = b := by
  funext m
  have horth : ∀ n : Fin M, ∑ k : Fin M, (ζ ^ (M - m.1 + n.1)) ^ k.1 = if n = m then (M:R) else 0 := by
    intro n
    have hm := m.2
    have hn := n.2
    split_ifs with e
    · subst e
      have : M - n.1 + n.1 = M := by omega
      simp [this, h1]
    · have hne : n.1 ≠ m.1 := fun c => e (Fin.ext c)
      obtain ⟨d, d0, dM, hx⟩ : ∃ d, 0 < d ∧ d < M ∧ ζ ^ (M - m.1 + n.1) = ζ ^ d := by
        rcases Nat.lt_or_ge n.1 m.1 with c | c
        · exact ⟨M - m.1 + n.1, by omega, by omega, rfl⟩
        · refine ⟨n.1 - m.1, by omega, by omega, ?_⟩
          have : M - m.1 + n.1 = M + (n.1 - m.1) := by omega
          rw [this, pow_add, h1, one_mul]
      rw [hx, Fin.sum_univ_eq_sum_range (fun k => (ζ ^ d) ^ k)]
      have g := geom_sum_mul (ζ ^ d) M
      rw [← pow_mul, mul_comm d, pow_mul, h1, one_pow, sub_self] at g
      exact (hd d d0 dM).mul_left_eq_zero.1 g
  have hsum : ∀ c : Fin M → R, ∑ k : Fin M, ζ ^ (k.1 * (M - m.1)) * (∑ n : Fin M, ζ ^ (k.1 * n.1) * c n) = (M:R) * c m := by
    intro c
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ n : Fin M, ∑ k : Fin M, ζ ^ (k.1 * (M - m.1)) * (ζ ^ (k.1 * n.1) * c n)
        = (if n = m then (M:R) else 0) * c n := by
      intro n
      rw [← horth n, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← mul_assoc, ← pow_add, ← pow_mul]
      congr 2
      ring
    simp_rw [this]
    simp [ite_mul]
  have := hsum a
  simp_rw [h] at this
  rw [hsum b] at this
  exact (hu.mul_left_cancel this).symm

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_333797.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ I ι S w χ a b h
    rw [← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ (fun n hn => ?_)
    rw [← mul_sub]
    exact I.mul_mem_left _ (h n hn)
  · intro p r hp hr
    refine ⟨![0,1,1,0], ![0,1,0,1], rfl, rfl, rfl, rfl, by simp [Fin.sum_univ_four], ?_⟩
    have e : (![0,1,1,0] : Fin 4 → ℤ) 2 - (![0,1,0,1] : Fin 4 → ℤ) 2 = 1 := by decide
    rw [e]
    intro c
    have c' : p ^ r ∣ 1 := by exact_mod_cast c
    have := Nat.dvd_one.1 c'
    have := Nat.one_lt_pow (by omega : r ≠ 0) hp.one_lt
    omega
  · intro M hM a b h
    have hM0 : M ≠ 0 := by omega
    have hz := Complex.isPrimitiveRoot_exp M hM0
    refine OMA_H_S.key ℂ M (Complex.exp (2 * Real.pi * Complex.I / M))
      (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hM0)) hz.pow_eq_one ?_ a b ?_
    · intro d d0 dM
      exact isUnit_iff_ne_zero.2 (sub_ne_zero.2 (hz.pow_ne_one_of_pos_of_lt d0.ne' dM))
    · intro k
      have e : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I / M) ^ j
          = Complex.exp (2 * Real.pi * Complex.I * (j:ℂ) / M) := by
        intro j
        rw [← Complex.exp_nat_mul]
        congr 1
        ring
      simp_rw [e]
      exact h k
  · intro R _ M ζ _ hu h1 hd a b h
    exact OMA_H_S.key R M ζ hu h1 hd a b h
