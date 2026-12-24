import OMAStatements.S_oeis_a144953
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

-- Credit: @kellykeegan575-code
namespace OMA.R_oeis_a144953_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction

/-- Small-divisor estimate along n = 3 mod 72, with X = 2^(4k). -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ k : ℕ, B ≤ k ∧
    (∑ n ∈ (Ico k (2^(4*k))).filter (fun n : ℕ => n % 72 = 3),
      ∑ d ∈ (n^3+2).divisors.filter (fun d => d ≤ 2^k),
        (moebius d : ℝ) * Real.log (d : ℕ)) < -(2:ℝ)^(4*k) / 1000

/-- Large-divisor cancellation with a margin for the powers of exponent ≥ 4.
The margin is O(X^(3/4) log² X). Both estimates are conjectural. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, B ≤ k →
    (∑ n ∈ (Ico k (2^(4*k))).filter (fun n : ℕ => n % 72 = 3),
      ∑ d ∈ (n^3+2).divisors.filter (fun d => ¬ d ≤ 2^k),
        (moebius d : ℝ) * Real.log (d : ℕ)) ≤ (2:ℝ)^(4*k) / 1000 -
          ((2:ℝ)^(3*k)+1) * (12*k+1) * Real.log (2^(12*k) : ℕ)

lemma high {n p e : ℕ} (hn : n % 72 = 3)
    (hp : p.Prime) (he : 0 < e) (eq : p ^ e = n^3+2)
    (bad : ¬ (n^3+2).Prime) : 4 ≤ e := by
  by_contra! h
  interval_cases e
  · rw [pow_one] at eq
    exact bad (eq ▸ hp)
  · have h8 : n % 8 = 3 := by omega
    have t := congrArg (fun x : ℕ => x % 8) eq
    have aux : ∀ i : Fin 8, i.val ^ 2 % 8 ≠ 5 := by decide
    apply aux ⟨p%8, by omega⟩
    change (p%8)^2%8 = 5
    rw [← Nat.pow_mod, show p^2%8 = (n^3+2)%8 from t, Nat.add_mod, Nat.pow_mod, h8]
  · have h9 : n % 9 = 3 := by omega
    have aux : ∀ i : Fin 9, i.val ^ 3 % 9 ≠ 2 := by decide
    apply aux ⟨p%9, by omega⟩
    change (p%9)^3%9 = 2
    rw [← Nat.pow_mod, eq, Nat.add_mod, Nat.pow_mod, h9]

lemma count (k : ℕ) (T : Finset ℕ)
    (ht : ∀ n ∈ T, n < 2^(4*k) ∧ n%72 = 3 ∧ IsPrimePow (n^3+2) ∧ ¬ (n^3+2).Prime) :
    T.card ≤ (2^(3*k)+1)*(12*k+1) := by
  let U := range (2^(3*k)+1) ×ˢ range (12*k+1)
  have sub : T.image (fun n => n^3+2) ⊆ U.image (fun z => z.1 ^ z.2) := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    obtain ⟨small, rem, pp, bad⟩ := ht n hn
    obtain ⟨p,e,hp,he,eq⟩ := (isPrimePow_nat_iff _).mp pp
    have big := high rem hp he eq bad
    have lim : n^3+2 ≤ 2^(12*k) := by
      rw [show 12*k = 4*k*3 by omega, pow_mul]
      have hn3 : 3 ≤ n := by omega
      exact le_trans (by nlinarith : n^3+2 ≤ (n+1)^3) (Nat.pow_le_pow_left small 3)
    have pe := eq.le.trans lim
    have l : p ≤ 2^(3*k) := by
      by_contra! w
      have t := (Nat.pow_lt_pow_left w (by decide : 4 ≠ 0)).trans_le
        (Nat.pow_le_pow_right hp.pos big)
      rw [← pow_mul, show 3*k*4 = 12*k by omega] at t
      exact (not_lt_of_ge pe) t
    have r : e ≤ 12*k := by
      by_contra! w
      exact (not_lt_of_ge pe) ((Nat.pow_lt_pow_right (by decide : 1 < 2) w).trans_le
        (Nat.pow_le_pow_left hp.two_le e))
    exact mem_image.mpr ⟨(p,e), mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le l),
      mem_range.mpr (Nat.lt_succ_of_le r)⟩, eq⟩
  have inj : Function.Injective (fun n : ℕ => n^3+2) := by
    intro x y h
    exact Nat.pow_left_injective (by decide : 3 ≠ 0) (Nat.add_right_cancel h)
  exact le_trans (card_image_of_injective T inj).symm.le
    ((card_le_card sub).trans (card_image_le.trans (by simp [U])))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a144953.main := by
  intro small large
  obtain ⟨B, upper⟩ := large
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨k, hk, lower⟩ := small (B+b+1)
  have gap := add_lt_add_of_lt_of_le lower (upper k (by omega))
  rw [← sum_add_distrib] at gap
  let S := (Ico k (2^(4*k))).filter (fun n : ℕ => n % 72 = 3)
  have identity (n : ℕ) :
      (∑ d ∈ (n^3+2).divisors.filter (fun d => d ≤ 2^k),
        (moebius d : ℝ) * Real.log (d : ℕ)) +
      (∑ d ∈ (n^3+2).divisors.filter (fun d => ¬ d ≤ 2^k),
        (moebius d : ℝ) * Real.log (d : ℕ)) = -vonMangoldt (n^3+2) := by
    rw [sum_filter_add_sum_filter_not]
    exact sum_moebius_mul_log_eq
  simp_rw [identity, sum_neg_distrib] at gap
  by_contra no
  let T := S.filter (fun n => IsPrimePow (n^3+2))
  have info : ∀ n ∈ T, n < 2^(4*k) ∧ n%72 = 3 ∧ IsPrimePow (n^3+2) ∧ ¬ (n^3+2).Prime := by
    intro n hn
    obtain ⟨hs, pp⟩ := mem_filter.mp hn
    obtain ⟨hi, rem⟩ := mem_filter.mp hs
    obtain ⟨l,u⟩ := mem_Ico.mp hi
    refine ⟨u, rem, pp, fun prime => no ⟨n^3+2, ⟨prime,n,rfl⟩, ?_⟩⟩
    have := Nat.le_self_pow (by decide : 3 ≠ 0) n
    omega
  have size : (T.card : ℝ) ≤ ((2:ℝ)^(3*k)+1) * (12*k+1) := by
    exact_mod_cast count k T info
  have bound : ∑ n ∈ S, vonMangoldt (n^3+2) ≤
      ((2:ℝ)^(3*k)+1) * (12*k+1) * Real.log (2^(12*k) : ℕ) := by
    calc
      _ = ∑ n ∈ T, vonMangoldt (n^3+2) := by
        symm
        apply sum_subset (filter_subset _ _)
        intro n hs hn
        exact vonMangoldt_eq_zero_iff.mpr (fun pp => hn (mem_filter.mpr ⟨hs,pp⟩))
      _ ≤ ∑ _n ∈ T, Real.log (2^(12*k) : ℕ) := by
        apply sum_le_sum
        intro n hn
        apply vonMangoldt_le_log.trans
        apply Real.log_le_log (by positivity)
        have h := info n hn
        have hn3 : 3 ≤ n := by omega
        exact_mod_cast (show n^3+2 ≤ 2^(12*k) by
          rw [show 12*k = 4*k*3 by omega, pow_mul]
          exact le_trans (by nlinarith : n^3+2 ≤ (n+1)^3) (Nat.pow_le_pow_left h.1 3))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right size
        apply Real.log_nonneg
        exact_mod_cast (show 1 ≤ (2:ℕ)^(12*k) from Nat.succ_le_of_lt (by positivity))
  unfold S at bound
  linarith only [gap,bound]

end OMA.R_oeis_a144953_R1
