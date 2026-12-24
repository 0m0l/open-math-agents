import FormalConjectures.ErdosProblems.«731»
import Mathlib

/-!
# An asymptotic formula for Erdős 731 by a truncated digit moment

Write L for the number of octal digits of n, and s_p for base-p digit sum.
Use the reciprocal L²-norm of
   p^(-1) · p^((s_p(2n) - 2 s_p(n))/(p-1))
over primes up to 4^L. Thus one needs only digit statistics, with bases
O(n^(2/3)). The formula involves neither binomial coefficients nor a search
for a non-divisor. We interpret "reasonable" as allowing an explicit
arithmetic function. No regularity on dyadic intervals is asserted.

The error in the ratio is at most 4^(1/L) - 1 except on an exceptional set
whose proportion through 8^k is O((27/32)^k). The key to the sublinear
cutoff is that the exponential moment of the binary digit sum through
8^k equals 27^k. Legendre's formula and a finite norm comparison do the rest.
-/

open Finset Filter
open scoped Topology

namespace DigitMoment

def length8 (n : ℕ) := Nat.log 8 n + 1

def weight (n p : ℕ) : ℕ :=
  p ^ ((2 * (p.digits n).sum - (p.digits (2*n)).sum) / (p-1) + 1)

noncomputable def moment (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE (4 ^ length8 n), ((weight n p : ℝ)⁻¹) ^ (length8 n ^ 2)

noncomputable def formula (n : ℕ) : ℝ :=
  ((moment n) ^ ((↑(length8 n ^ 2 : ℕ) : ℝ)⁻¹))⁻¹


theorem weight_eq (n p : ℕ) (hp : p.Prime) :
    weight n p = p ^ (n.centralBinom.factorization p + 1) := by
  have hid : n.centralBinom * n.factorial * n.factorial = (2*n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    simpa [two_mul] using (Nat.choose_mul_factorial_mul_factorial (n := 2*n) (k := n) (by omega))
  have hv := congrArg (fun a : ℕ => a.factorization p) hid
  simp only [Nat.factorization_mul (mul_ne_zero n.centralBinom_pos.ne' (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _), Nat.factorization_mul n.centralBinom_pos.ne' (Nat.factorial_ne_zero _),
    Finsupp.add_apply] at hv
  have hh := congrArg (fun j => (p-1) * j) hv
  simp only [mul_add, Nat.sub_one_mul_factorization_factorial hp] at hh
  have he : 2 * (p.digits n).sum - (p.digits (2*n)).sum =
      n.centralBinom.factorization p * (p-1) := by
    rw [mul_comm]
    have ht := Nat.digit_sum_le p n
    have ht' := Nat.digit_sum_le p (2*n)
    rw [mul_comm (n.centralBinom.factorization p)]
    omega
  rw [weight, Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) he]

theorem least_le_weight (n p : ℕ) (hp : p.Prime) :
    Erdos731.leastNonDivisor n ≤ weight n p := by
  rw [weight_eq n p hp]
  apply Nat.sInf_le
  exact ⟨pow_pos hp.pos _, fun h =>
    Nat.not_succ_le_self _ ((hp.pow_dvd_iff_le_factorization n.centralBinom_pos.ne').mp h)⟩

theorem hit (n : ℕ) : ∃ p : ℕ, p.Prime ∧ p ≤ Erdos731.leastNonDivisor n ∧
    weight n p = Erdos731.leastNonDivisor n := by
  obtain ⟨ha, hb⟩ := Erdos731.leastNonDivisor_spec n
  rw [← Nat.factorization_le_iff_dvd ha.ne' n.centralBinom_pos.ne', Finsupp.le_def] at hb
  push Not at hb
  obtain ⟨p, hp⟩ := hb
  have hp' : p.Prime := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_prime (Erdos731.leastNonDivisor n) h] at hp
    exact Nat.not_lt_zero _ hp
  have hdiv : weight n p ∣ Erdos731.leastNonDivisor n := by
    rw [weight_eq n p hp', hp'.pow_dvd_iff_le_factorization ha.ne']
    exact hp
  have he := le_antisymm (Nat.le_of_dvd ha hdiv) (least_le_weight n p hp')
  refine ⟨p, hp', ?_, he⟩
  rw [← he, weight_eq n p hp']
  exact Nat.le_self_pow (by omega) _

theorem digit2 (n : ℕ) : (Nat.digits 2 (2*n)).sum = (Nat.digits 2 n).sum := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [Nat.digits_base_mul (by decide : 1 < 2) hn]

theorem binary_bound (n : ℕ) : Erdos731.leastNonDivisor n ≤ 2 * 2 ^ (Nat.digits 2 n).sum := by
  apply (least_le_weight n _ Nat.prime_two).trans
  rw [weight, digit2, two_mul, Nat.add_sub_cancel, show 2 - 1 = (1:ℕ) by rfl,
    Nat.div_one, pow_succ']

def mass (n : ℕ) : ℝ := 2 ^ (Nat.digits 2 n).sum

theorem mass_doubling (N : ℕ) :
    ∑ n ∈ range (2*N), mass n = 3 * ∑ n ∈ range N, mass n := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hodd : mass (2*N+1) = 2 * mass N := by
      rw [mass, add_comm (2*N), Nat.digits_add 2 (by decide) 1 N (by decide) (.inl (by decide)),
        List.sum_cons, pow_add, pow_one, mass]
    have heven : mass (2*N) = mass N := by rw [mass, digit2, mass]
    rw [mul_add, mul_one, sum_range_succ, sum_range_succ, sum_range_succ, ih, hodd, heven]
    ring

theorem mass_total (k : ℕ) :
    ∑ n ∈ range (8^k), mass n = 27^k := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [pow_succ' (8 : ℕ), show 8 * 8^k = 2 * (2 * (2 * 8^k)) by ring,
      mass_doubling, mass_doubling, mass_doubling, ih]
    ring

def Bad (n : ℕ) : Prop := 4 ^ length8 n < Erdos731.leastNonDivisor n

noncomputable def exceptions (n : ℕ) : Finset ℕ := by
  classical
  exact (range n).filter Bad

theorem mem_exceptions (n x : ℕ) :
    x ∈ exceptions n ↔ x < n ∧ Bad x := by
  classical
  simp [exceptions]

theorem exc_mono {m n : ℕ} (h : m ≤ n) : exceptions m ⊆ exceptions n := by
  intro x hx
  rw [mem_exceptions] at hx ⊢
  exact ⟨hx.1.trans_le h, hx.2⟩

theorem exc_bound (k : ℕ) :
    ((exceptions (8^k)).card : ℝ) ≤ 3 * (27/4 : ℝ)^k := by
  induction k with
  | zero =>
    have h : exceptions (8^0) ⊆ range 1 := by
      intro x hx
      exact mem_range.mpr ((mem_exceptions _ _).mp hx).1
    have hc := card_le_card h
    norm_num at hc ⊢
    exact_mod_cast hc.trans (by decide : 1 ≤ 3)
  | succ k ih =>
    let T := exceptions (8^(k+1)) \ exceptions (8^k)
    have ht : T ⊆ range (8^(k+1)) := by
      intro x hx
      exact mem_range.mpr ((mem_exceptions _ _).mp (mem_sdiff.mp hx).1).1
    have hlow (x : ℕ) (hx : x ∈ T) : (4:ℝ)^(k+1) ≤ 2 * mass x := by
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
      obtain ⟨_,hbad⟩ := (mem_exceptions _ _).mp ha
      have hge : 8^k ≤ x := le_of_not_gt fun hl => hb ((mem_exceptions _ _).mpr ⟨hl,hbad⟩)
      have hlog := Nat.log_mono_right (b := 8) hge
      rw [Nat.log_pow (by decide)] at hlog
      have hpow : 4 ^ (k+1) ≤ 4 ^ length8 x :=
        Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hlog)
      unfold Bad at hbad
      unfold mass
      exact_mod_cast (hpow.trans hbad.le).trans (binary_bound x)
    have hsum : (T.card : ℝ) * 4^(k+1) ≤ 2 * 27^(k+1) := calc
      _ = ∑ _x ∈ T, (4:ℝ)^(k+1) := by simp
      _ ≤ ∑ x ∈ T, 2 * mass x := sum_le_sum hlow
      _ = 2 * ∑ x ∈ T, mass x := (mul_sum _ _ _).symm
      _ ≤ 2 * ∑ x ∈ range (8^(k+1)), mass x := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum_of_subset_of_nonneg (f := mass) ht (by intros; unfold mass; positivity)
      _ = _ := by rw [mass_total]
    have hT : (T.card : ℝ) ≤ 2 * (27/4 : ℝ)^(k+1) := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      exact hsum
    have hcard := card_sdiff_add_card_eq_card
      (exc_mono (Nat.pow_le_pow_right (by decide : 0 < 8) (Nat.le_succ k)))
    change T.card + _ = _ at hcard
    rw [← hcard, Nat.cast_add]
    apply le_trans (add_le_add hT ih)
    rw [pow_succ]
    linarith [show 0 < (27/4 : ℝ)^k by positivity]

theorem log_grows : Tendsto (Nat.log 8) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (8^k)] with n hn
  have h := Nat.log_mono_right (b := 8) hn
  rwa [Nat.log_pow (by decide)] at h

theorem exc_small : Tendsto (fun n => ((exceptions n).card : ℝ) / n) atTop (𝓝 0) := by
  have h : Tendsto (fun n => 3 * (27/4 : ℝ) * (27/32 : ℝ)^(Nat.log 8 n)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 27/32) (by norm_num)).comp log_grows).const_mul (3 * (27/4 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let k := Nat.log 8 n
  have hlo : 8^k ≤ n := Nat.pow_log_le_self _ (by omega)
  have hhi : n ≤ 8^(k+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 8) n).le
  have hcard : ((exceptions n).card : ℝ) ≤ 3 * (27/4 : ℝ)^(k+1) :=
    le_trans (Nat.cast_le.mpr (card_le_card (exc_mono hhi))) (exc_bound _)
  calc
    _ ≤ 3 * (27/4 : ℝ)^(k+1) / 8^k :=
      div_le_div₀ (by positivity) hcard (by positivity) (by exact_mod_cast hlo)
    _ = 3 * (27/4 : ℝ) * (27/32 : ℝ)^k := by
      rw [pow_succ, show (27/32 : ℝ) = 27/4 / 8 by norm_num, div_pow (27/4 : ℝ)]
      ring

theorem full_density (S : Set ℕ) (hs : ∀ᶠ n in atTop, ¬ Bad n → n ∈ S) :
    S.HasDensity 1 := by
  classical
  obtain ⟨m, hm⟩ := eventually_atTop.mp hs
  have ht : Tendsto (fun n : ℕ => 1 - ((m : ℝ) / n + ((exceptions n).card : ℝ) / n))
      atTop (𝓝 1) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)).add exc_small).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_
    (Eventually.of_forall (Set.partialDensity_le_one S Set.univ))
  filter_upwards [eventually_ge_atTop 1] with n hn
  let T := (range n).filter fun x => x ∈ S
  have hsub : range n ⊆ T ∪ (range m ∪ exceptions n) := by
    intro x hx
    by_cases hxm : x < m
    · exact mem_union.mpr (.inr (mem_union.mpr (.inl (mem_range.mpr hxm))))
    by_cases hb : Bad x
    · exact mem_union.mpr (.inr (mem_union.mpr (.inr
        ((mem_exceptions _ _).mpr ⟨mem_range.mp hx, hb⟩))))
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨hx, hm x (le_of_not_gt hxm) hb⟩))
  have hnat := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  rw [card_range, card_range] at hnat
  have hr : (n : ℝ) ≤ (T.card : ℝ) + ((m : ℝ) + (exceptions n).card) := by exact_mod_cast hnat
  have he : S ∩ Set.Iio n = (T : Set ℕ) := by ext x; simp [T, and_comm]
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, he, Set.ncard_coe_finset,
    Nat.ncard_Iio]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sub_le_iff_le_add, ← add_div, ← add_div, le_div_iff₀ hn', one_mul]
  exact hr

theorem ratio_bounds (n : ℕ) (hn : ¬ Bad n) :
    1 ≤ (Erdos731.leastNonDivisor n : ℝ) / formula n ∧
    (Erdos731.leastNonDivisor n : ℝ) / formula n ≤ (4:ℝ) ^ ((length8 n : ℝ)⁻¹) := by
  let L := length8 n
  have hL : 0 < L := Nat.succ_pos _
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  let s := L ^ 2
  have hs : s ≠ 0 := by unfold s; positivity
  let P := Nat.primesLE (4^L)
  let a := (Erdos731.leastNonDivisor n : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr (Erdos731.leastNonDivisor_spec n).1
  let u := fun p => (a / (weight n p : ℝ)) ^ s
  have hq (p : ℕ) : 0 ≤ u p := by unfold u; positivity
  have he : (Erdos731.leastNonDivisor n : ℝ) / formula n =
      (∑ p ∈ P, u p) ^ ((s : ℝ)⁻¹) := by
    have hm : 0 ≤ moment n := Finset.sum_nonneg fun _ _ => by positivity
    have hsum : ∑ p ∈ P, u p = a^s * moment n := by
      unfold moment
      rw [mul_sum]
      exact sum_congr (rfl : P = P) fun p _ => by unfold u; rw [div_eq_mul_inv, mul_pow]
    rw [hsum, Real.mul_rpow (by positivity) hm, Real.pow_rpow_inv_natCast ha.le hs,
      formula, div_inv_eq_mul]
  have h1 : 1 ≤ ∑ p ∈ P, u p := by
    obtain ⟨p, hp, hpa, heq⟩ := hit n
    have hmem : p ∈ P := Nat.mem_primesLE.mpr ⟨hpa.trans (le_of_not_gt hn), hp⟩
    have hu : u p = 1 := by
      unfold u
      rw [heq, div_self ha.ne', one_pow]
    exact hu.ge.trans (single_le_sum (fun j _ => hq j) hmem)
  have h2 : ∑ p ∈ P, u p ≤ (4:ℝ)^L := calc
    _ ≤ ∑ _p ∈ P, (1:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have hwt : a ≤ (weight n p : ℝ) :=
        Nat.cast_le.mpr (least_le_weight n p (Nat.prime_of_mem_primesLE hp))
      exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ hwt (by positivity))
    _ = (P.card : ℝ) := by simp
    _ ≤ (4:ℝ)^L := by
      have hsub : P ⊆ Icc 1 (4^L) := by
        intro p hp
        exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, (Nat.mem_primesLE.mp hp).1⟩
      have hh := card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hh
      exact_mod_cast hh
  rw [he]
  constructor
  · exact Real.one_rpow ((s : ℝ)⁻¹) ▸ Real.rpow_le_rpow (by norm_num) h1 (by positivity)
  · refine (Real.rpow_le_rpow (by positivity) h2 (by positivity : 0 ≤ (s : ℝ)⁻¹)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4)]
    congr 1
    change (L : ℝ) * (↑(L^2 : ℕ) : ℝ)⁻¹ = (L : ℝ)⁻¹
    rw [Nat.cast_pow]
    field_simp

theorem error_tends : Tendsto (fun n => (4:ℝ)^((length8 n : ℝ)⁻¹) - 1) atTop (𝓝 0) := by
  have hL : Tendsto length8 atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ _) log_grows
  have hr : Tendsto (fun n => (length8 n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hL
  have h := (Real.continuousAt_const_rpow (a := (4:ℝ)) (b := 0)
    (by norm_num)).tendsto.comp hr.inv_tendsto_atTop
  simpa [Function.comp_def] using h.sub_const 1

end DigitMoment

noncomputable def OMA.answer : ℕ → ℝ := DigitMoment.formula

theorem OMA.solution : Erdos731.erdos_731.answer = OMA.answer → type_of% @Erdos731.erdos_731 := by
  intro h ε hε
  rw [h]
  apply DigitMoment.full_density
  filter_upwards [DigitMoment.error_tends.eventually (gt_mem_nhds hε)] with n hn
  intro hb
  obtain ⟨hl,hu⟩ := DigitMoment.ratio_bounds n hb
  change |(Erdos731.leastNonDivisor n : ℝ) / DigitMoment.formula n - 1| < ε
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  exact lt_of_le_of_lt (sub_le_sub hu le_rfl) hn
