import OMAStatements.S_mo_402825
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_402825.main := by
  intro a n hn
  let G (b : ℤ) (i : ℕ) : ℤ := ∑ j ∈ range i, b ^ j
  have hGs (b : ℤ) (i : ℕ) : G b i * (b - 1) = b ^ i - 1 := geom_sum_mul b i
  have hGm (b : ℤ) (N m : ℕ) : G b (N * m) = G b N * G (b ^ N) m := by
    by_cases hb : b = 1
    · subst hb; simp [G]
    · apply mul_right_cancel₀ (sub_ne_zero.2 hb)
      have e3 := hGs (b ^ N) m; rw [← pow_mul] at e3
      linear_combination hGs b (N * m) - e3 - G (b ^ N) m * hGs b N
  have hpk (p : ℕ) (ha : (p : ℤ) ∣ a - 1) : ∀ k m : ℕ, (p : ℤ) ^ k ∣ G a (p ^ k * m) := fun k => by
    induction k with
    | zero => intro; simp
    | succ k ih =>
      intro m; rw [show p ^ (k + 1) * m = (p ^ k * m) * p by ring, hGm, pow_succ]
      refine mul_dvd_mul (ih m) ?_
      have h1 : (p : ℤ) ∣ a ^ (p ^ k * m) - 1 := ha.trans (by simpa using sub_dvd_pow_sub_pow a 1 (p ^ k * m))
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 ⊢
      have hb1 : ((a ^ (p ^ k * m) : ℤ) : ZMod p) = 1 := sub_eq_zero.1 (by simpa using h1)
      simp [G, hb1]
  have hprod : ∏ i ∈ Icc 1 n, (a ^ i - 1) = (∏ i ∈ Icc 1 n, G a i) * (a - 1) ^ n := by
    rw [← prod_congr rfl fun i _ => hGs a i, prod_mul_distrib, prod_const, Nat.card_Icc, show n + 1 - 1 = n by omega]
  rw [hprod, show a ^ (n - 1) * ((∏ i ∈ Icc 1 n, G a i) * (a - 1) ^ n) =
    (a - 1) ^ n * (a ^ (n - 1) * ∏ i ∈ Icc 1 n, G a i) by ring]
  apply mul_dvd_mul_left
  by_cases hM0 : a ^ (n - 1) * ∏ i ∈ Icc 1 n, G a i = 0
  · exact hM0 ▸ dvd_zero _
  have hM0' := Int.natAbs_ne_zero.2 hM0
  rw [Int.natCast_dvd, ← Nat.factorization_prime_le_iff_dvd (Nat.factorial_ne_zero n) hM0']
  intro p hp
  rw [← hp.pow_dvd_iff_le_factorization hM0', ← Int.natCast_dvd, Nat.cast_pow]
  have := Fact.mk hp
  by_cases hA : (p : ℤ) ∣ a
  · have := padicValNat_factorial_lt_of_ne_zero p (by omega : n ≠ 0)
    rw [← Nat.factorization_def _ hp] at this
    exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans (pow_dvd_pow_of_dvd hA _)) _
  by_cases hB : (p : ℤ) ∣ a - 1
  · apply dvd_mul_of_dvd_right
    have hv : (n.factorial).factorization p = ∑ i ∈ Icc 1 n, i.factorization p := by
      rw [← prod_Ico_id_eq_factorial, Nat.factorization_prod fun i hi => by simp at hi; omega,
        Finsupp.finsetSum_apply, show Ico 1 (n + 1) = Icc 1 n by ext x; simp only [mem_Ico, mem_Icc]; omega]
    rw [hv, ← prod_pow_eq_pow_sum]
    exact prod_dvd_prod_of_dvd _ _ fun i _ => by
      have := hpk p hB (i.factorization p) (i / p ^ i.factorization p)
      rwa [Nat.ordProj_mul_ordCompl_eq_self] at this
  · apply dvd_mul_of_dvd_right
    refine (pow_dvd_pow (p : ℤ) (Nat.factorization_factorial_le_div_pred hp n)).trans ?_
    have hIcc : Icc 1 n = Ioc 0 n := by ext; simp; omega
    rw [hIcc, show (p : ℤ) ^ (n / (p - 1)) = ∏ _ ∈ (Ioc 0 n).filter ((p - 1) ∣ ·), (p : ℤ) by
      rw [prod_const, Nat.Ioc_filter_dvd_card_eq_div]]
    refine (prod_dvd_prod_of_dvd _ _ fun i hi => ?_).trans (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
    obtain ⟨j, hj⟩ := (mem_filter.1 hi).2
    have hferm : (p : ℤ) ∣ a ^ i - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have ha0 : ((a : ℤ) : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [hj, pow_mul, ZMod.pow_card_sub_one_eq_one ha0, one_pow, sub_self]
    exact ((Nat.prime_iff_prime_int.1 hp).dvd_or_dvd (hGs a i ▸ hferm)).resolve_right hB
