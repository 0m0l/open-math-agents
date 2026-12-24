import OMAStatements.S_mo_477069
import Mathlib

namespace OMA_H_S

open Complex DirichletCharacter ArithmeticFunction
open scoped ComplexOrder

lemma pp {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (p r : ℕ) (hp : p.Prime) :
    χ.zetaMul (p ^ r) = ∑ i ∈ Finset.range (r+1), (χ p)^i := by
  unfold DirichletCharacter.zetaMul
  rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [toArithmeticFunction, hp.ne_zero]

lemma ev (r : ℕ) : ∑ i ∈ Finset.range (r+1), (-1 : ℂ)^i = if Even r then 1 else 0 := by
  rw [neg_one_geom_sum]
  by_cases h : Even r
  · simp [h, Nat.even_add_one]
  · simp [h, Nat.even_add_one]

lemma tri {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (h : χ^2 = 1) (p : ℕ) :
    χ p = 1 ∨ χ p = -1 ∨ χ p = 0 := by
  have := MulChar.isQuadratic_iff_sq_eq_one.mpr h (p : ZMod N)
  tauto

lemma natv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (h : χ^2 = 1) (n : ℕ) :
    ∃ m : ℕ, χ.zetaMul n = (m : ℂ) := by
  by_cases hn : n = 0
  · exact ⟨0, by simp [hn]⟩
  rw [χ.isMultiplicative_zetaMul.multiplicative_factorization _ hn]
  unfold Finsupp.prod
  refine Finset.prod_induction _ (fun z : ℂ => ∃ m : ℕ, z = m) ?_ ⟨1, by simp⟩ ?_
  · rintro a b ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x*y, by simp⟩
  · intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
    beta_reduce
    rw [pp χ p _ hp']
    rcases tri χ h p with h1 | h1 | h1
    · exact ⟨n.factorization p + 1, by simp [h1]⟩
    · rw [h1, ev]
      split_ifs
      exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
    · exact ⟨1, by rw [h1, Finset.sum_range_succ']; simp⟩

lemma sqv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (h : χ^2 = 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ c : ℕ, 1 ≤ c ∧ χ.zetaMul (m ^ 2) = (c : ℂ) := by
  have hn : m^2 ≠ 0 := pow_ne_zero _ (by omega)
  rw [χ.isMultiplicative_zetaMul.multiplicative_factorization _ hn]
  unfold Finsupp.prod
  refine Finset.prod_induction _ (fun z : ℂ => ∃ c : ℕ, 1 ≤ c ∧ z = c) ?_ ⟨1, le_rfl, by simp⟩ ?_
  · rintro a b ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x*y, Nat.mul_pos hx hy, by simp⟩
  · intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
    have he : Even ((m^2).factorization p) := by
      rw [Nat.factorization_pow]; simp
    beta_reduce
    rw [pp χ p _ hp']
    rcases tri χ h p with h1 | h1 | h1
    · exact ⟨(m^2).factorization p + 1, by omega, by simp [h1]⟩
    · exact ⟨1, le_rfl, by rw [h1, ev, if_pos he]; simp⟩
    · exact ⟨1, le_rfl, by rw [h1, Finset.sum_range_succ']; simp⟩

lemma fac {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable χ.zetaMul s ∧ LSeries χ.zetaMul s = riemannZeta s * LFunction χ s := by
  have h1 : LSeriesSummable (fun n => (ArithmeticFunction.zeta n : ℂ)) s :=
    LSeriesSummable_zeta_iff.mpr hs
  have h2 : LSeriesSummable (fun n => toArithmeticFunction (χ ·) n) s := by
    refine (LSeriesSummable_congr s fun {n} hn => ?_).mpr
      (ZMod.LSeriesSummable_of_one_lt_re χ hs)
    simp [toArithmeticFunction, hn]
  have h1' : LSeriesSummable (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s := by
    simpa only [natCoe_apply] using h1
  refine ⟨ArithmeticFunction.LSeriesSummable_mul h1' h2, ?_⟩
  unfold DirichletCharacter.zetaMul
  rw [ArithmeticFunction.LSeries_mul' h1' h2]
  congr 1
  · simp only [natCoe_apply]
    exact LSeries_zeta_eq_riemannZeta hs
  · rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    refine LSeries_congr (fun {n} hn => ?_) s
    simp [toArithmeticFunction, hn]

lemma ineq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (h : χ^2 = 1) (σ : ℝ) (hσ : 1 < σ) :
    (riemannZeta ((2 * σ : ℝ) : ℂ)).re ≤
            (riemannZeta (σ : ℂ) * LFunction χ (σ : ℂ)).re := by
  have hs : 1 < (σ:ℂ).re := by simpa
  have h2 : 1 < 2*σ := by linarith
  obtain ⟨hsum, heq⟩ := fac χ σ hs
  rw [← heq, ← LSeries_one_eq_riemannZeta (by rw [Complex.ofReal_re]; exact h2)]
  have hsum2 : LSeriesSummable 1 ((2*σ : ℝ) : ℂ) :=
    LSeriesSummable_one_iff.mpr (by rw [Complex.ofReal_re]; exact h2)
  unfold LSeries
  rw [Complex.re_tsum hsum2, Complex.re_tsum hsum]
  have hinj : Function.Injective (fun m : ℕ => m^2) := Nat.pow_left_injective two_ne_zero
  have A := (Complex.hasSum_re hsum.hasSum).summable
  have B := (Complex.hasSum_re hsum2.hasSum).summable
  have nonneg : ∀ n, 0 ≤ (LSeries.term χ.zetaMul (σ:ℂ) n).re := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    obtain ⟨c, hc⟩ := natv χ h n
    rw [LSeries.term_of_ne_zero hn, hc, ← Complex.ofReal_natCast n,
      ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_natCast c,
      ← Complex.ofReal_div, Complex.ofReal_re]
    positivity
  refine B.tsum_le_tsum_of_inj (fun m : ℕ => m^2) hinj (fun c _ => nonneg c) (fun m => ?_) A
  by_cases hm : m = 0
  · simp [hm]
  obtain ⟨c, hc1, hc⟩ := sqv χ h m (Nat.one_le_iff_ne_zero.mpr hm)
  have hm2 : m^2 ≠ 0 := pow_ne_zero _ hm
  have e : (((m^2 : ℕ)) : ℂ) ^ (σ:ℂ) = (m:ℂ) ^ ((2*σ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast m,
      ← Complex.ofReal_cpow (Nat.cast_nonneg _), ← Complex.ofReal_cpow (Nat.cast_nonneg _),
      Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [LSeries.term_of_ne_zero hm, LSeries.term_of_ne_zero hm2, hc, e,
    ← Complex.ofReal_natCast m, ← Complex.ofReal_cpow (Nat.cast_nonneg m),
    ← Complex.ofReal_natCast c, Pi.one_apply, ← Complex.ofReal_one,
    ← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_re]
  have : (1:ℝ) ≤ c := by exact_mod_cast hc1
  gcongr

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_477069.main := by
  refine ⟨?_, ?_⟩
  · have v24 : padicValNat 2 24 = 3 := by
      rw [show 24 = 2^3 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]
    have v5 : padicValNat 2 5 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
    have sq6 : Squarefree 6 := by
      rw [show 6 = 2*3 by norm_num, Nat.squarefree_mul (by norm_num)]
      exact ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
    refine ⟨Or.inr ⟨by norm_num, sq6, Or.inr (by norm_num)⟩, ?_, ?_, ?_⟩
    · rintro ⟨_, _, _, h⟩
      rw [v24] at h
      have := h (by norm_num)
      norm_num at this
    · refine ⟨by norm_num, ?_, Or.inl v5, ?_⟩
      · intro p hp _ hd
        have h1 := Nat.le_of_dvd (by norm_num) hd
        have h2 := hp.two_le
        have : p ≤ 2 := by nlinarith
        obtain rfl : p = 2 := by omega
        norm_num at hd
      · rw [v5]; simp
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · norm_num at h
      · norm_num at h
  · intro N _ χ
    refine ⟨χ.isMultiplicative_zetaMul, OMA_H_S.fac χ, fun h => ⟨?_, OMA_H_S.natv χ h,
      OMA_H_S.sqv χ h, OMA_H_S.ineq χ h⟩, fun h => χ.LFunction_apply_one_ne_zero h⟩
    intro p r hp
    refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
    · rw [OMA_H_S.pp χ p r hp, h1]; simp
    · rw [OMA_H_S.pp χ p r hp, h1, OMA_H_S.ev]
    · rw [OMA_H_S.pp χ p r hp, h1, Finset.sum_range_succ']; simp
