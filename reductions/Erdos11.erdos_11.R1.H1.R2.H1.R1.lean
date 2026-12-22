import OMAReductions.R_Erdos11_erdos_11_R1_H1_R2
import Mathlib

-- Credit: @pRizz

/-!
# Reciprocal-order budget for the squarefree sieve

Factor the ordinary prime order through reduction modulo the prime, bound
ordinary tails by grouping short and long orders, and use a separate
hypothesis for the tail of the Wieferich primes.
-/

namespace OMA.R_Erdos11_erdos_11_R1_H1_R2_H1_R1

open Nat Finset
open scoped BigOperators

private theorem coprime_sq {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) :
    Nat.Coprime 2 (p * p) := by
  rw [← pow_two]
  exact (Nat.coprime_two_left.mpr (hp.eq_two_or_odd'.resolve_left h₂)).pow_right 2

private theorem ord_pos {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) :
    0 < orderOf (2 : ZMod (p * p)) := by
  let : NeZero (p * p) := ⟨Nat.mul_ne_zero hp.ne_zero hp.ne_zero⟩
  exact orderOf_pos_iff.mpr (((ZMod.isUnit_iff_coprime 2 (p * p)).mpr (coprime_sq hp h₂)).isOfFinOrder)

private theorem ord_prime_pos {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) :
    0 < orderOf (2 : ZMod p) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hcop : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (hp.eq_two_or_odd'.resolve_left h₂)
  exact orderOf_pos_iff.mpr (((ZMod.isUnit_iff_coprime 2 p).mpr hcop).isOfFinOrder)

/-- For an ordinary prime the order modulo the square is divisible by p times
the order modulo p. -/
theorem ordinary_order_dvd {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (hW : ¬ p * p ∣ 2 ^ (p - 1) - 1) :
    p * orderOf (2 : ZMod p) ∣ orderOf (2 : ZMod (p * p)) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p * p) := ⟨Nat.mul_ne_zero hp.ne_zero hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  let u := ZMod.unitOfCoprime 2 (coprime_sq hp h₂)
  let r := orderOf (2 : ZMod (p * p))
  let d := orderOf (2 : ZMod p)
  have hr : r ∣ p * (p - 1) := by
    have h := orderOf_dvd_card (x := u)
    have hφ : (p * p).totient = p * (p - 1) := by
      simpa only [pow_succ, pow_zero, one_mul, pow_one] using Nat.totient_prime_pow_succ hp 1
    rw [ZMod.card_units_eq_totient, hφ, ← orderOf_units, ZMod.coe_unitOfCoprime] at h
    exact h
  have hpr : p ∣ r := by
    by_contra hn
    have hr' : r ∣ p - 1 := ((hp.coprime_iff_not_dvd.mpr hn).symm.dvd_mul_left).mp hr
    have hpow := (orderOf_dvd_iff_pow_eq_one (x := (2 : ZMod (p * p)))).mp hr'
    apply hW
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 2))).mp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa [Nat.cast_pow] using hpow.symm
  have hdr : d ∣ r := by
    let f := ZMod.castHom (dvd_mul_right p p) (ZMod p)
    have h := congrArg f (pow_orderOf_eq_one (2 : ZMod (p * p)))
    apply orderOf_dvd_of_pow_eq_one
    simpa only [map_pow, map_ofNat, map_one] using h
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    exact h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have hd' : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one htwo
  have hpd : ¬ p ∣ d := fun h =>
    (not_le_of_gt (Nat.sub_lt hp.pos (by decide))) (Nat.le_of_dvd (by have := hp.two_le; omega) (h.trans hd'))
  exact (hp.coprime_iff_not_dvd.mpr hpd).mul_dvd_of_dvd_of_dvd hpr hdr

private theorem card_prime_factors_pow_sub (d : ℕ) (hd : 0 < d) :
    (2 ^ d - 1).primeFactors.card ≤ d := by
  let s := (2 ^ d - 1).primeFactors
  have hgt : 1 < (2 : ℕ) ^ d := by
    simpa only [pow_zero] using Nat.pow_lt_pow_right (by decide : 1 < 2) hd
  have hprod : (∏ p ∈ s, p) ≤ 2 ^ d - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) (Nat.prod_primeFactors_dvd _)
  have hpow : 2 ^ s.card ≤ ∏ p ∈ s, p :=
    Finset.pow_card_le_prod s id 2 fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  by_contra! h
  have h' : (2 : ℕ) ^ d < 2 ^ s.card := Nat.pow_lt_pow_right (by decide) h
  exact (not_le_of_gt h') ((hpow.trans hprod).trans (Nat.sub_le _ _))

private theorem order_fiber_card {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (d : ℕ) (hd : 0 < d) :
    (S.filter (fun p => orderOf (2 : ZMod p) = d)).card ≤ d := by
  apply le_trans (Finset.card_le_card (t := (2 ^ d - 1).primeFactors) ?_)
    (card_prime_factors_pow_sub d hd)
  intro p hp
  obtain ⟨hIn, he⟩ := Finset.mem_filter.mp hp
  have hdvd : p ∣ 2 ^ d - 1 := by
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 2))).mp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hh := pow_orderOf_eq_one (2 : ZMod p)
    rw [he] at hh
    simpa [Nat.cast_pow] using hh.symm
  have hgt : 1 < (2 : ℕ) ^ d := by
    simpa only [pow_zero] using Nat.pow_lt_pow_right (by decide : 1 < 2) hd
  have hnz : 2 ^ d - 1 ≠ 0 := (Nat.sub_pos_of_lt hgt).ne'
  exact Nat.mem_primeFactors.mpr ⟨hS p hIn, hdvd, hnz⟩

/-- A finite block (m², (2m)²] contributes at most 4/m from ordinary primes. -/
theorem ordinary_block (m : ℕ) (hm : 0 < m) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ m ^ 2 < p ∧ p ≤ (2 * m) ^ 2 ∧
      ¬ p * p ∣ 2 ^ (p - 1) - 1) :
    ∑ p ∈ S, (1 : ℝ) / (orderOf (2 : ZMod (p * p)) : ℝ) ≤ 4 / (m : ℝ) := by
  let d := fun p : ℕ => orderOf (2 : ZMod p)
  let w := fun p : ℕ => (1 : ℝ) / (orderOf (2 : ZMod (p * p)) : ℝ)
  let A := S.filter fun p => d p ≤ m
  let B := S.filter fun p => ¬ d p ≤ m
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hw (p : ℕ) (hp : p ∈ S) : w p ≤ 1 / ((m : ℝ) ^ 2 * d p) := by
    obtain ⟨prime, odd, low, _, noW⟩ := hs p hp
    have hdiv := Nat.le_of_dvd (ord_pos prime odd) (ordinary_order_dvd prime odd noW)
    have hd : (0 : ℝ) < d p := by exact_mod_cast ord_prime_pos prime odd
    have hl : (m : ℝ) ^ 2 ≤ p := by exact_mod_cast low.le
    have hbound := (mul_le_mul_of_nonneg_right hl hd.le).trans
      (show (p : ℝ) * d p ≤ (orderOf (2 : ZMod (p * p)) : ℝ) by exact_mod_cast hdiv)
    exact one_div_le_one_div_of_le (by positivity) hbound
  have hA : ∑ p ∈ A, w p ≤ 1 / (m : ℝ) := by
    have hmapped : ∀ p ∈ A, d p ∈ Icc 1 m := by
      intro p hp
      obtain ⟨hIn, hle⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨ord_prime_pos (hs p hIn).1 (hs p hIn).2.1, hle⟩
    have heq : ∑ a ∈ Icc 1 m, ∑ p ∈ A.filter (fun p => d p = a), w p = ∑ p ∈ A, w p :=
      sum_fiberwise_of_maps_to hmapped _
    rw [← heq]
    calc
      _ ≤ ∑ _a ∈ Icc 1 m, (1 : ℝ) / (m : ℝ)^2 := by
        apply sum_le_sum
        intro a ha
        have ha0 : 0 < (a : ℝ) := by exact_mod_cast (mem_Icc.mp ha).1
        have hc := order_fiber_card (S := A)
          (fun p hp => (hs p (mem_filter.mp hp).1).1) a (mem_Icc.mp ha).1
        calc
          _ ≤ ((A.filter (fun p => d p = a)).card : ℝ) *
              ((1 : ℝ) / ((m : ℝ)^2 * a)) := by
                rw [← nsmul_eq_mul]
                apply Finset.sum_le_card_nsmul
                intro p hp
                have ⟨hmem, he⟩ := mem_filter.mp hp
                have h := hw p (mem_filter.mp hmem).1
                rwa [he] at h
          _ ≤ (a : ℝ) * (1 / ((m : ℝ)^2 * a)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
          _ = _ := by field_simp
      _ = _ := by simp [Nat.card_Icc]; field_simp
  have hBcard : B.card ≤ 3 * m ^ 2 := by
    have hsub : B ⊆ Ioc (m ^ 2) ((2 * m) ^ 2) := by
      intro p hp
      have h := (hs p (mem_filter.mp hp).1).2.2
      exact mem_Ioc.mpr ⟨h.1, h.2.1⟩
    refine (card_le_card hsub).trans ?_
    rw [Nat.card_Ioc]
    have he : (2 * m)^2 = 4 * m^2 := by ring
    omega
  have hB : ∑ p ∈ B, w p ≤ 3 / (m : ℝ) := by
    calc
      _ ≤ (B.card : ℝ) * (1 / (m : ℝ)^3) := by
        simpa only [nsmul_eq_mul] using (sum_le_card_nsmul _ w (1 / (m : ℝ)^3) fun p hp => by
          obtain ⟨hIn, hbig⟩ := mem_filter.mp hp
          have hd : (m : ℝ) ≤ d p := by exact_mod_cast (le_of_lt (not_le.mp hbig))
          have hh : (m : ℝ)^3 ≤ (m : ℝ)^2 * d p := by
            rw [pow_succ]
            exact mul_le_mul_of_nonneg_left hd (by positivity)
          exact (hw p hIn).trans (one_div_le_one_div_of_le (by positivity) hh))
      _ ≤ (3 * (m : ℝ)^2) * (1 / (m : ℝ)^3) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hBcard) (by positivity)
      _ = _ := by field_simp
  change ∑ p ∈ S, w p ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun p => d p ≤ m) w]
  change (∑ p ∈ A, w p) + (∑ p ∈ B, w p) ≤ _
  calc
    _ ≤ 1 / (m : ℝ) + 3 / m := add_le_add hA hB
    _ = _ := by ring

/-- Iterating the block estimate gives an upper bound for every finite
ordinary-prime tail above m². -/
theorem ordinary_tail (k m : ℕ) (hm : 0 < m) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ m ^ 2 < p ∧ p ≤ (m * 2 ^ k) ^ 2 ∧
      ¬ p * p ∣ 2 ^ (p - 1) - 1) :
    ∑ p ∈ S, (1 : ℝ) / (orderOf (2 : ZMod (p * p)) : ℝ) ≤ 8 / (m : ℝ) := by
  induction k generalizing m S with
  | zero =>
    have hempty : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨_, _, hl, hu, _⟩ := hs p hp
      simp only [pow_zero, mul_one] at hu
      exact (not_le_of_gt hl) hu
    rw [hempty, sum_empty]
    positivity
  | succ k ih =>
    let A := S.filter fun p => p ≤ (2 * m) ^ 2
    let B := S.filter fun p => ¬ p ≤ (2 * m) ^ 2
    have hl := ordinary_block m hm A (fun p hp => by
      obtain ⟨hIn, hle⟩ := mem_filter.mp hp
      obtain ⟨prime, odd, low, _, noW⟩ := hs p hIn
      exact ⟨prime, odd, low, hle, noW⟩)
    have hcalc : (m * 2 ^ (k + 1)) ^ 2 = (2 * m * 2 ^ k) ^ 2 := by
      rw [pow_succ 2 k]
      ring
    have hu := ih (2 * m) (by omega) B (fun p hp => by
      obtain ⟨hIn, hlt⟩ := mem_filter.mp hp
      obtain ⟨prime, odd, _, high, noW⟩ := hs p hIn
      exact ⟨prime, odd, lt_of_not_ge hlt, hcalc ▸ high, noW⟩)
    rw [← sum_filter_add_sum_filter_not S (fun p => p ≤ (2 * m) ^ 2)]
    calc
      _ ≤ 4 / (m : ℝ) + 8 / ((2 * m : ℕ) : ℝ) := add_le_add hl hu
      _ = _ := by push_cast; ring

/-- The finite initial budget, separately checked using exact orders. -/
def H1 : Prop :=
  ∀ L : ℕ, 8 ≤ L → L < 16384 →
    5 * (∑ p ∈ (range (L.sqrt + 1)).filter (fun p => p.Prime ∧ p ≠ 2),
      ((L - 1) / orderOf (2 : ZMod (p * p)) + 1)) ≤ 2 * L

/-- A bound for the computed reciprocal-order prefix. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≤ 1048576) →
    ∑ p ∈ S, (1 : ℝ) / (orderOf (2 : ZMod (p * p)) : ℝ) ≤ 321 / 1000

/-- The remaining arithmetic condition involves only the Wieferich primes
strictly beyond the computed prefix. -/
def H3 : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 1048576 < p ∧ p * p ∣ 2 ^ (p - 1) - 1) →
    ∑ p ∈ S, (1 : ℝ) / (orderOf (2 : ZMod (p * p)) : ℝ) ≤ 1 / 16

theorem main : H1 → H2 → H3 → OMA.R_Erdos11_erdos_11_R1_H1_R2.H1 := by
  intro finite initialBudget wieferich L hL
  let S := (range (L.sqrt + 1)).filter fun p => p.Prime ∧ p ≠ 2
  change 5 * (∑ p ∈ S, ((L - 1) / orderOf (2 : ZMod (p * p)) + 1)) ≤ 2 * L
  by_cases hcut : L < 16384
  · exact finite L hL hcut
  have hL' : 16384 ≤ L := le_of_not_gt hcut
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 ∧ p ≤ L.sqrt := by
    obtain ⟨hp, hprime, hodd⟩ := mem_filter.mp hp
    exact ⟨hprime, hodd, Nat.lt_succ_iff.mp (mem_range.mp hp)⟩
  let w := fun p : ℕ => (1 : ℝ) / (orderOf (2 : ZMod (p * p)) : ℝ)
  let A := S.filter fun p => p ≤ 1048576
  let T := S.filter fun p => ¬ p ≤ 1048576
  let B := T.filter fun p => p * p ∣ 2 ^ (p - 1) - 1
  let C := T.filter fun p => ¬ p * p ∣ 2 ^ (p - 1) - 1
  have hA : ∑ p ∈ A, w p ≤ 321 / 1000 := initialBudget A (fun p hp => by
    obtain ⟨hIn, hle⟩ := mem_filter.mp hp
    exact ⟨(hS p hIn).1, (hS p hIn).2.1, hle⟩)
  have hB : ∑ p ∈ B, w p ≤ 1 / 16 := wieferich B (fun p hp => by
    obtain ⟨hpT, hd⟩ := mem_filter.mp hp
    obtain ⟨hIn, hgt⟩ := mem_filter.mp hpT
    exact ⟨(hS p hIn).1, lt_of_not_ge hgt, hd⟩)
  have hC : ∑ p ∈ C, w p ≤ 1 / 128 := by
    have ht := ordinary_tail L 1024 (by decide) C (fun p hp => by
      obtain ⟨hpT, hOrd⟩ := mem_filter.mp hp
      obtain ⟨hIn, hgt⟩ := mem_filter.mp hpT
      obtain ⟨hprime, hodd, hle⟩ := hS p hIn
      have hupper : p ≤ (1024 * 2 ^ L) ^ 2 := calc
        p ≤ L := hle.trans (Nat.sqrt_le_self L)
        _ ≤ 2 ^ L := (Nat.lt_two_pow_self).le
        _ ≤ 1024 * 2 ^ L := Nat.le_mul_of_pos_left _ (by decide)
        _ ≤ _ := Nat.le_self_pow (by decide) _
      exact ⟨hprime, hodd, lt_of_not_ge hgt, hupper, hOrd⟩)
    norm_num at ht
    simpa only [w, one_div] using ht
  have hW : ∑ p ∈ S, w p ≤ (321 / 1000 : ℝ) + 1 / 16 + 1 / 128 := by
    calc
      _ = (∑ p ∈ A, w p) + (∑ p ∈ T, w p) :=
        (sum_filter_add_sum_filter_not S (fun p => p ≤ 1048576) w).symm
      _ = (∑ p ∈ A, w p) + ((∑ p ∈ B, w p) + (∑ p ∈ C, w p)) := by
        rw [← sum_filter_add_sum_filter_not T (fun p => p * p ∣ 2 ^ (p - 1) - 1) w]
      _ ≤ _ := by linarith [add_le_add hA (add_le_add hB hC)]
  have hcard : S.card ≤ L.sqrt := by
    have hsub : S ⊆ Ioc 0 L.sqrt := fun p hp =>
      mem_Ioc.mpr ⟨(hS p hp).1.pos, (hS p hp).2.2⟩
    simpa using card_le_card hsub
  have hcount : S.card * 128 ≤ L := calc
    _ ≤ L.sqrt * 128 := Nat.mul_le_mul_right _ hcard
    _ ≤ L.sqrt * L.sqrt := Nat.mul_le_mul_left _
      (Nat.le_sqrt.mpr (show 128 * 128 ≤ L from hL'))
    _ ≤ L := Nat.sqrt_le L
  have hcountR : (S.card : ℝ) ≤ (L : ℝ) / 128 :=
    (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast hcount)
  have hstep (p : ℕ) (hp : p ∈ S) :
      (((L - 1) / orderOf (2 : ZMod (p * p)) + 1 : ℕ) : ℝ) ≤ (L : ℝ) * w p + 1 := by
    let r := orderOf (2 : ZMod (p * p))
    have hrN := ord_pos (hS p hp).1 (hS p hp).2.1
    have hr : (0 : ℝ) < r := by exact_mod_cast hrN
    have h := (Nat.div_mul_le_self (L - 1) r).trans (Nat.sub_le _ _)
    have hk : (↑((L - 1) / r) : ℝ) ≤ (L : ℝ) / r :=
      (le_div_iff₀ hr).mpr (by exact_mod_cast h)
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (by simpa [w, r, div_eq_mul_inv] using hk) le_rfl
  have htotal :
      ((∑ p ∈ S, ((L - 1) / orderOf (2 : ZMod (p * p)) + 1) : ℕ) : ℝ) ≤
        (L : ℝ) * (321 / 1000 + 1 / 16 + 1 / 128) + (L : ℝ) / 128 := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ p ∈ S, ((L : ℝ) * w p + 1) := sum_le_sum hstep
      _ = (L : ℝ) * (∑ p ∈ S, w p) + S.card := by
        rw [sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hW (by positivity)) hcountR
  have hd : (5 : ℝ) * ((∑ p ∈ S, ((L - 1) / orderOf (2 : ZMod (p * p)) + 1) : ℕ) : ℝ) ≤
      2 * (L : ℝ) := by
    linarith only [htotal, show (0 : ℝ) ≤ L by positivity]
  exact_mod_cast hd

end OMA.R_Erdos11_erdos_11_R1_H1_R2_H1_R1
