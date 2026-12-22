import OMAStatements.S_oeis_a250209
import Mathlib

-- Reduction oeis-a250209.R2 of A250209: a(n) = least k such that k * n is in A072226, or 0 if no such k exists.
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a250209_R2

open Polynomial Finset ArithmeticFunction OMA.S_oeis_a250209
open scoped ArithmeticFunction.Moebius

/-- Dividing out the leading power before Möbius inversion gives small
multiplicative errors, indexed by divisors. -/
lemma normalized {m : ℕ} (hm : 0 < m) :
    eval (2 : ℝ) (cyclotomic m ℝ) / 2 ^ m.totient =
      ∏ d ∈ m.divisors, (1 - (1 / 2 : ℝ)^d) ^ μ (m / d) := by
  let f (n : ℕ) := eval (2 : ℝ) (cyclotomic n ℝ) / 2 ^ n.totient
  let g (n : ℕ) := 1 - (1 / 2 : ℝ)^n
  have hf (n : ℕ) (hn : 0 < n) : f n ≠ 0 := by
    apply div_ne_zero _ (by positivity)
    by_cases h1 : n = 1
    · norm_num [h1, cyclotomic_one]
    exact ne_of_gt (lt_trans (by positivity)
      (sub_one_pow_totient_lt_cyclotomic_eval (by omega : 2 ≤ n) (by norm_num : (1 : ℝ) < 2)))
  have hg (n : ℕ) (hn : 0 < n) : g n ≠ 0 :=
    ne_of_gt (sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'))
  have hp (n : ℕ) (hn : 0 < n) : ∏ d ∈ n.divisors, f d = g n := by
    have he := congrArg (eval (2 : ℝ)) (prod_cyclotomic_eq_X_pow_sub_one hn ℝ)
    simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at he
    unfold f g
    rw [prod_div_distrib, prod_pow_eq_pow_sum, Nat.sum_totient,
      he, div_pow, one_pow]
    field_simp
  exact ((prod_eq_iff_prod_pow_moebius_eq_of_nonzero hf hg).mp hp m hm).symm.trans
    (Nat.prod_divisorsAntidiagonal' (fun j d => g d ^ μ j))

lemma error_product (D : Finset ℕ) (hD : ∀ d ∈ D, 4 ≤ d) :
    1 - ∑ d ∈ D, (1 / 2 : ℝ)^d ≤ ∏ d ∈ D, (1 - (1 / 2 : ℝ)^d) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert d s hd ih =>
    have h := hD d (mem_insert_self d s)
    have hd' : (1 / 2 : ℝ)^d < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hs : 0 ≤ ∑ i ∈ s, (1 / 2 : ℝ)^i := by positivity
    rw [sum_insert hd, prod_insert hd]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (ih (fun i hi => hD i (mem_insert_of_mem hi))) (sub_nonneg.mpr hd'.le))
    nlinarith [mul_nonneg (show 0 ≤ (1 / 2 : ℝ)^d by positivity) hs]

lemma bound_both {m : ℕ} (hm : 0 < m) (h8 : 8 ∣ m) :
    let r := eval (2 : ℝ) (cyclotomic m ℝ) / 2 ^ m.totient
    7 / 8 ≤ r ∧ 7 / 8 ≤ r⁻¹ := by
  let D := m.divisors.filter (fun d => 4 ≤ d)
  let F (d : ℕ) := (1 - (1 / 2 : ℝ)^d) ^ μ (m / d)
  have hD (d : ℕ) (hd : d ∈ D) := (mem_filter.mp hd).2
  have hr : eval (2 : ℝ) (cyclotomic m ℝ) / 2 ^ m.totient = ∏ d ∈ D, F d := by
    rw [normalized hm]
    symm
    apply prod_filter_of_ne
    intro d hd h
    by_contra hsmall
    have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hz : 4 ∣ m / d := by
      interval_cases d <;> omega
    have hμ := moebius_eq_zero_of_not_squarefree (n := m / d) fun hs =>
      (by decide : ¬ IsUnit (2 : ℕ)) (hs 2 hz)
    exact h (by simp [F, hμ])
  have hl : (7 / 8 : ℝ) ≤ ∏ d ∈ D, (1 - (1 / 2 : ℝ)^d) := by
    have hs : D ⊆ Ico 4 (m+1) := by
      intro d hd
      exact mem_Ico.mpr ⟨hD d hd, Nat.lt_succ_of_le
        (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1))⟩
    have hu : ∑ i ∈ D, (1 / 2 : ℝ)^i ≤ (1 / 2 : ℝ)^4 / (1 - 1/2) :=
      (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)).trans
        (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num))
    exact le_trans (by linarith) (error_product D hD)
  have hp (d : ℕ) (hd : d ∈ D) :
      1 - (1 / 2 : ℝ)^d ≤ F d ∧ 1 - (1 / 2 : ℝ)^d ≤ (F d)⁻¹ := by
    have h := hD d hd
    have hp : 0 < 1 - (1 / 2 : ℝ)^d := sub_pos.mpr
      (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
    have h1 : 1 - (1 / 2 : ℝ)^d ≤ 1 := sub_le_self _ (by positivity)
    have h2 := h1.trans (one_le_inv₀ hp |>.mpr h1)
    rcases moebius_eq_or (m / d) with hz | hz | hz
    · simpa only [F, hz, zpow_zero, inv_one] using And.intro h1 h1
    · simpa only [F, hz, zpow_one] using And.intro (le_refl (1 - (1 / 2 : ℝ)^d)) h2
    · simpa only [F, hz, zpow_neg, zpow_one, inv_inv] using And.intro h2 (le_refl (1 - (1 / 2 : ℝ)^d))
  have hn (d : ℕ) (hd : d ∈ D) : 0 ≤ 1 - (1 / 2 : ℝ)^d :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  dsimp only
  rw [hr, ← prod_inv_distrib]
  exact ⟨hl.trans (prod_le_prod hn fun d hd => (hp d hd).1),
    hl.trans (prod_le_prod hn fun d hd => (hp d hd).2)⟩


lemma nat_bounds {m : ℕ} (hm : 0 < m) (h8 : 8 ∣ m) :
    let b := (eval (2 : ℤ) (cyclotomic m ℤ)).natAbs
    7 * 2 ^ m.totient ≤ 8 * b ∧ 7 * b ≤ 8 * 2 ^ m.totient := by
  let z := eval (2 : ℤ) (cyclotomic m ℤ)
  have he : eval (2 : ℝ) (cyclotomic m ℝ) = (z : ℝ) := by
    simpa [z] using cyclotomic.eval_apply (2 : ℤ) m (Int.castRingHom ℝ)
  have hb := bound_both hm h8
  dsimp only at hb
  rw [he] at hb
  have h₁ := (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ m.totient)).mp hb.1
  have hz : 0 < (z : ℝ) := lt_of_lt_of_le (by positivity) h₁
  have h₂ := (le_div_iff₀ hz).mp (show 7 / 8 ≤ (2 : ℝ) ^ m.totient / z by
    simpa only [inv_div] using hb.2)
  have ha : (z.natAbs : ℝ) = z := by
    have hz' : 0 < z := by exact_mod_cast hz
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hz'.le]
  change 7 * 2 ^ m.totient ≤ 8 * z.natAbs ∧ 7 * z.natAbs ≤ 8 * 2 ^ m.totient
  have H : (7 : ℝ) * 2 ^ m.totient ≤ 8 * (z.natAbs : ℝ) ∧
      7 * (z.natAbs : ℝ) ≤ 8 * 2 ^ m.totient := by
    rw [ha]
    constructor <;> linarith
  exact_mod_cast H

lemma modulus_ok {m p : ℕ} (hm : 0 < m) (h8 : 8 ∣ m) (hp : p.Prime)
    (h : 2 * 2 ^ m.totient < 3 * p) : ¬ p ∣ m := by
  intro hpm
  have hd := Nat.totient_dvd_of_dvd hpm
  rw [Nat.totient_prime hp] at hd
  have hu := Nat.le_of_dvd (Nat.totient_pos.mpr hm) hd
  have ht := Nat.le_of_dvd (Nat.totient_pos.mpr hm) (Nat.totient_dvd_of_dvd h8)
  have ht' : 4 ≤ m.totient := by rwa [show Nat.totient 8 = 4 by decide] at ht
  have grow (t : ℕ) (ht : 4 ≤ t) : 3 * (t+1) ≤ 2 * 2 ^ t := by
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ t _ ih => rw [pow_succ]; omega
  have := grow m.totient ht'
  omega

lemma order_iff {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) :
    orderOf (2 : ZMod p) = m ↔ p ∣ (eval (2 : ℤ) (cyclotomic m ℤ)).natAbs := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (m : ZMod p) := ⟨fun h => hpm ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have he : eval (2 : ZMod p) (cyclotomic m (ZMod p)) =
      ((eval (2 : ℤ) (cyclotomic m ℤ) : ℤ) : ZMod p) := by
    simpa using cyclotomic.eval_apply (2 : ℤ) m (Int.castRingHom (ZMod p))
  rw [← IsPrimitiveRoot.iff_orderOf, ← isRoot_cyclotomic_iff, IsRoot.def, he,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natCast_dvd_natCast, Int.natCast_natAbs,
    dvd_abs]

/-- Near-maximal primes of an exact order certify primality, and every
prime value here supplies such a certificate. No primality of a
cyclotomic value has to be assumed in the order conditions. -/
lemma near_maximal {m : ℕ} (hm : 0 < m) (h8 : 8 ∣ m) :
    InA072226 m ↔ ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = m ∧
      2 * 2 ^ m.totient < 3 * p := by
  let b := (eval (2 : ℤ) (cyclotomic m ℤ)).natAbs
  have hb : 7 * 2 ^ m.totient ≤ 8 * b ∧ 7 * b ≤ 8 * 2 ^ m.totient := nat_bounds hm h8
  have ht : 0 < 2 ^ m.totient := by positivity
  change 1 ≤ m ∧ b.Prime ↔ _
  constructor
  · rintro ⟨_, hp⟩
    have h : 2 * 2 ^ m.totient < 3 * b := by omega
    exact ⟨b, hp, (order_iff hp (modulus_ok hm h8 hp h)).mpr (dvd_refl b), h⟩
  · rintro ⟨p, hp, ho, h⟩
    have hd : p ∣ b := (order_iff hp (modulus_ok hm h8 hp h)).mp ho
    have he : b = p := by
      obtain ⟨c, hc⟩ := hd
      have h1 : 0 < c := by
        by_contra! h0
        rw [show c = 0 by omega, mul_zero] at hc
        omega
      have h2 : c < 2 := by
        by_contra! h2
        have := Nat.mul_le_mul_left p h2
        omega
      rw [hc, show c = 1 by omega, mul_one]
    exact ⟨hm, he.symm ▸ hp⟩


/-- Local unboundedness. Every prime power divides an order of 2
with a prime modulus above the indicated size threshold. -/
def H1 : Prop :=
  ∀ q r : ℕ, q.Prime → ∃ m : ℕ, 0 < m ∧ 8 ∣ m ∧ q ^ r ∣ m ∧
    ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = m ∧ 2 * 2 ^ m.totient < 3 * p

/-- Directedness. Two orders meeting the threshold have a common
multiple which also occurs as such an order. -/
def H2 : Prop :=
  let S := {m : ℕ | 0 < m ∧ 8 ∣ m ∧
    ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = m ∧ 2 * 2 ^ m.totient < 3 * p}
  ∀ a ∈ S, ∀ b ∈ S, ∃ c ∈ S, a ∣ c ∧ b ∣ c

lemma all_orders (hl : H1) (hd : H2) (n : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ 8 ∣ m ∧ n ∣ m ∧
      ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = m ∧ 2 * 2 ^ m.totient < 3 * p := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p r hp => exact hl p r hp
  | coprime a b ha hb hc ia ib =>
    obtain ⟨u, hu, h8u, hau, wu⟩ := ia (by omega)
    obtain ⟨v, hv, h8v, hbv, wv⟩ := ib (by omega)
    obtain ⟨c, ⟨hc', h8c, wc⟩, huc, hvc⟩ := hd u ⟨hu, h8u, wu⟩ v ⟨hv, h8v, wv⟩
    exact ⟨c, hc', h8c, hc.mul_dvd_of_dvd_of_dvd (hau.trans huc) (hbv.trans hvc), wc⟩

/-- Both conditions are necessary as well. -/
lemma necessary_orders (h : ∀ n : ℕ, 0 < n → 0 < a n) : H1 ∧ H2 := by
  have cover (d : ℕ) (hd : 0 < d) :
      ∃ m : ℕ, 0 < m ∧ 8 ∣ m ∧ d ∣ m ∧
        ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = m ∧ 2 * 2 ^ m.totient < 3 * p := by
    have he : {k : ℕ | 0 < k ∧ InA072226 (k * (8*d))}.Nonempty := by
      by_contra hf
      have ht := h (8*d) (by positivity)
      rw [a, Set.not_nonempty_iff_eq_empty.mp hf, Nat.sInf_empty] at ht
      omega
    obtain ⟨k, hk, hm⟩ := he
    have h8 : 8 ∣ k * (8*d) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    exact ⟨_, hm.1, h8, dvd_mul_of_dvd_right (dvd_mul_left _ _) _,
      (near_maximal hm.1 h8).mp hm⟩
  refine ⟨fun q r hq => cover (q^r) (pow_pos hq.pos _), ?_⟩
  intro u hu v hv
  obtain ⟨m, hm, h8, hd, hw⟩ := cover (u*v) (Nat.mul_pos hu.1 hv.1)
  exact ⟨m, ⟨hm, h8, hw⟩, (dvd_mul_right u v).trans hd, (dvd_mul_left v u).trans hd⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a250209.main := by
  intro hl hd n hn
  obtain ⟨m, hm, h8, hnm, hw⟩ := all_orders hl hd n hn
  have he := (near_maximal hm h8).mpr hw
  obtain ⟨k, rfl⟩ := hnm
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hm
  have hex : {j : ℕ | 0 < j ∧ InA072226 (j * n)}.Nonempty := by
    exact ⟨k, hk, by rwa [mul_comm]⟩
  exact (Nat.sInf_mem hex).1

end OMA.R_oeis_a250209_R2
