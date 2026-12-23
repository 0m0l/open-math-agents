import OMAStatements.S_mo_410531
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

theorem OMA.solution : type_of% @OMA.S_mo_410531.main := by
  have h1 : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ),
      OMA.S_mo_410531.twistedDivisor χ n = χ n * ((Nat.divisors n).card : ℂ) := by
    intro q χ n
    unfold OMA.S_mo_410531.twistedDivisor
    have hterm : ∀ d ∈ Nat.divisors n, χ d * χ (n / d) = χ n := by
      intro d hd
      rw [← map_mul]
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      have hcast : ((d : ZMod q) * ((n / d : ℕ) : ZMod q)) = (n : ZMod q) := by
        rw [← Nat.cast_mul, hmul]
      rw [hcast]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine ⟨h1, ?_⟩
  intro q hq a ha N h
  have hphi_pos : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hphi_ne : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hphi_pos.ne'
  simp_rw [h1 q]
  have hswap :
      ∑ χ : DirichletCharacter ℂ q,
        χ a⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          χ n * ((Nat.divisors n).card : ℂ) * ((Nat.divisors (n + h)).card : ℂ) =
      ∑ n ∈ Finset.Icc 1 N,
        (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ n) *
          (((Nat.divisors n).card * (Nat.divisors (n + h)).card : ℕ) : ℂ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun χ _ => ?_
    push_cast
    ring
  rw [hswap]
  have horth : ∀ n : ℕ,
      ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ (n : ZMod q) =
        if a = (n : ZMod q) then (q.totient : ℂ) else 0 := fun n =>
    DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) ha (n : ZMod q)
  simp_rw [horth]
  have hfilt :
      ∑ n ∈ Finset.Icc 1 N,
        (if a = (n : ZMod q) then (q.totient : ℂ) else 0) *
          (((Nat.divisors n).card * (Nat.divisors (n + h)).card : ℕ) : ℂ) =
      (q.totient : ℂ) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ZMod q) = a),
          (((Nat.divisors n).card * (Nat.divisors (n + h)).card : ℕ) : ℂ) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases heq : (n : ZMod q) = a
    · simp [heq]
    · have hne : a ≠ (n : ZMod q) := Ne.symm heq
      simp [heq, hne]
  rw [hfilt, ← mul_assoc, inv_mul_cancel₀ hphi_ne, one_mul]
