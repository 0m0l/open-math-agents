import OMAStatements.S_mo_378007
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.SpecialFunctions.Complex.Log

-- Problem: Discrete Plancherel / Parseval and Fourier inversion on Z/NZ (MathOverflow 378007)
-- Upstream: statements/mo-378007.lean (declaration OMA.S_mo_378007.main)
-- Credit: @yhay81

namespace OMA.P_mo_378007

open OMA.S_mo_378007

private lemma char_orth (N : ℕ) (hN : 0 < N) (a b : Fin N) :
    ∑ k : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℂ) - (b.val : ℂ)) * (k.val : ℂ) / (N : ℂ)) =
      if a = b then (N : ℂ) else 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℂ) - (b.val : ℂ)) / (N : ℂ))
  have hterm : ∀ k : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℂ) - (b.val : ℂ)) * (k : ℂ) / (N : ℂ)) =
      ζ ^ k := by
    intro k
    change _ = (Complex.exp _) ^ k
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hsum : (∑ k : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℂ) - (b.val : ℂ)) * (k.val : ℂ) / (N : ℂ))) =
      ∑ k ∈ Finset.range N, ζ ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℂ) - (b.val : ℂ)) * (k : ℂ) / (N : ℂ)))]
    exact Finset.sum_congr rfl fun k _ => hterm k
  rw [hsum]
  split_ifs with hab
  · subst hab
    have hζ : ζ = 1 := by simp [ζ]
    simp [hζ]
  · have hpow : ζ ^ N = 1 := by
      change (Complex.exp _) ^ N = 1
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * ((a.val : ℂ) - (b.val : ℂ)) / (N : ℂ)) =
          (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hN0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I _
    have hne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
      have hmul : 2 * Real.pi * Complex.I * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) =
          2 * Real.pi * Complex.I * ((m * (N : ℤ) : ℤ) : ℂ) := by
        have hm' := congrArg (fun z => z * (N : ℂ)) hm
        rw [div_mul_cancel₀ _ hN0] at hm'
        push_cast at hm' ⊢
        linear_combination hm'
      have heqC : (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) = ((m * (N : ℤ) : ℤ) : ℂ) :=
        mul_left_cancel₀ h2piI hmul
      have heqZ : (a.val : ℤ) - (b.val : ℤ) = m * (N : ℤ) := Int.cast_injective heqC
      have ha : (a.val : ℤ) < N := Int.ofNat_lt.2 a.isLt
      have hb : (b.val : ℤ) < N := Int.ofNat_lt.2 b.isLt
      have hm0 : m = 0 := by
        by_contra hm_ne
        rcases lt_or_gt_of_ne hm_ne with hlt | hgt
        · nlinarith
        · nlinarith
      subst hm0
      have hval : a.val = b.val := by omega
      exact hab (Fin.ext hval)
    have hgeom : (∑ k ∈ Finset.range N, ζ ^ k) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hpow, sub_self]
    exact (mul_eq_zero.1 hgeom).resolve_right (sub_ne_zero.2 hne)

end OMA.P_mo_378007

open OMA.S_mo_378007 OMA.P_mo_378007 in
theorem OMA.solution : type_of% @OMA.S_mo_378007.main := by
  intro N hN f
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  constructor
  · apply Complex.ofReal_injective
    have hsq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * star z := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    push_cast
    simp_rw [hsq]
    have hlhs : (∑ k : Fin N, dft N f k * star (dft N f k)) =
        ∑ a : Fin N, ∑ b : Fin N, f a * star (f b) *
          ∑ k : Fin N, Complex.exp
            (2 * Real.pi * Complex.I * ((b.val : ℂ) - (a.val : ℂ)) * (k.val : ℂ) / (N : ℂ)) := by
      calc ∑ k : Fin N, dft N f k * star (dft N f k)
          = ∑ k : Fin N, ∑ a : Fin N, ∑ b : Fin N,
              (f a * Complex.exp (-2 * Real.pi * Complex.I * (a.val : ℂ) * (k.val : ℂ) / (N : ℂ))) *
              star (f b * Complex.exp (-2 * Real.pi * Complex.I * (b.val : ℂ) * (k.val : ℂ) / (N : ℂ))) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [dft, star_sum, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
        _ = ∑ a : Fin N, ∑ b : Fin N, ∑ k : Fin N,
              f a * star (f b) *
                Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℂ) - (a.val : ℂ)) * (k.val : ℂ) / (N : ℂ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [star_mul', Complex.star_def, ← Complex.exp_conj]
            have hconj : (starRingEnd ℂ) (-2 * Real.pi * Complex.I * (b.val : ℂ) * (k.val : ℂ) / (N : ℂ)) =
                2 * Real.pi * Complex.I * (b.val : ℂ) * (k.val : ℂ) / (N : ℂ) := by
              simp [map_ofNat, Complex.conj_ofReal, Complex.conj_I]
            rw [hconj]
            have hexp : Complex.exp (-2 * Real.pi * Complex.I * (a.val : ℂ) * (k.val : ℂ) / (N : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * (b.val : ℂ) * (k.val : ℂ) / (N : ℂ)) =
                Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℂ) - (a.val : ℂ)) * (k.val : ℂ) / (N : ℂ)) := by
              rw [← Complex.exp_add]
              congr 1
              ring
            rw [← hexp]
            ring
        _ = _ := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
    rw [hlhs]
    simp_rw [char_orth N hN]
    simp [Finset.mul_sum, mul_comm]
  · intro j
    have hsum : (∑ k : Fin N,
        dft N f k * Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (N : ℂ))) =
        (N : ℂ) * f j := by
      calc ∑ k : Fin N,
            dft N f k * Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (N : ℂ))
          = ∑ k : Fin N, ∑ a : Fin N,
              f a * Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) - (a.val : ℂ)) * (k.val : ℂ) / (N : ℂ)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [dft, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [mul_assoc, ← Complex.exp_add]
            congr 2
            ring
        _ = ∑ a : Fin N, f a * ∑ k : Fin N,
              Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) - (a.val : ℂ)) * (k.val : ℂ) / (N : ℂ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
        _ = ∑ a : Fin N, f a * (if j = a then (N : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [char_orth N hN j a]
        _ = (N : ℂ) * f j := by
            simp [mul_comm]
    rw [hsum, inv_mul_cancel_left₀ hN0]
