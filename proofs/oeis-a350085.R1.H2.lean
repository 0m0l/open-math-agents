import OMAReductions.R_oeis_a350085_R1
import Mathlib

/-!
# Step `oeis-a350085.R1.H2` (Song's A350086 Conjecture 1, even case)

Target (merged reduction `reductions/oeis-a350085.R1.lean`):

```
def H2 : Prop :=
  ∀ m : ℕ, 14 ≤ m → m % 2 = 0 → ¬ IsTotient m →
    ∃ k : ℕ, 1 < k ∧ IsTotient k ∧ ¬ IsTotient (m * k)
```

The body below (namespace `A350085H2`) is the merged, complete proof of the sibling
step `proofs/oeis-a350085.R2.H2.lean` (lefttosolve main, step `oeis-a350085.R2.H2`),
carried over here unchanged except for the import line and the final theorem:

* Ported by path from `proofs/oeis-a350085.R2.H2.lean` (lefttosolve main).
* That proof's reduction states the conjecture from https://oeis.org/A350085 and uses the
  classification of totients `= 2 mod 4` merged as PR #164888.

Observation that makes the port carry the whole even case: the analytic input
`A350085H2.shell_recips_summable` is stated for *every* nontotient `m > 0`
(`(hm : 0 < m) (hmn : ¬ IsTotient m) (hall : ∀ p, p.Prime → p % 4 = 3 → IsTotient (m*(p-1)))`),
with no divisibility hypothesis on `m`; the `4 ∣ m` hypothesis of the sibling step is
never used by its proof (its `intro m hm _ _` discards it). Hence the same argument
settles every even nontotient `m`, which is exactly `R1.H2`.
-/

-- Step oeis-a350085.R2.H2
-- Statement: https://oeis.org/A350085 ; reduction root of this step.

open Finset
open scoped BigOperators

namespace A350085H2

-- The upper sieve uses even truncation of inclusion-exclusion.
private theorem truncated_inclusion_exclusion (s : Finset ℕ) (k : ℕ) :
    (if s = ∅ then 1 else 0 : ℤ) ≤
      ∑ t ∈ s.powerset with t.card ≤ 2*k, (-1 : ℤ) ^ t.card := by
  by_cases hs : s = ∅
  · subst s
    simp [sum_filter]
  rw [if_neg hs, sum_filter,
    sum_powerset_apply_card (fun n => if n ≤ 2*k then (-1:ℤ)^n else 0)]
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := by
    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    exact ⟨s.card - 1, by omega⟩
  rw [hn]
  have hsum :
      (∑ x ∈ range (n + 1 + 1), (n + 1).choose x •
        (if x ≤ 2*k then (-1 : ℤ)^x else 0)) =
      ∑ x ∈ range (2*k+1), (-1 : ℤ)^x * ((n+1).choose x : ℤ) := by
    by_cases h : n+1 ≤ 2*k
    · rw [← sum_subset (s₁ := range (n+1+1)) (s₂ := range (2*k+1))]
      · apply sum_congr rfl
        intro x hx
        have hx' := mem_range.mp hx
        rw [if_pos (show x ≤ 2*k by omega), nsmul_eq_mul', mul_comm]
      · exact range_mono (by omega)
      · intro x _ hx
        rw [mem_range, not_lt] at hx
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
    · rw [← sum_subset (s₁ := range (2*k+1)) (s₂ := range (n+1+1))]
      · apply sum_congr rfl
        intro x hx
        have hx' := mem_range.mp hx
        rw [if_pos (show x ≤ 2*k by omega), nsmul_eq_mul', mul_comm]
      · exact range_mono (by omega)
      · intro x _ hx
        rw [mem_range, not_lt] at hx
        simp [show ¬ x ≤ 2*k by omega]
  rw [hsum, Int.alternating_sum_range_choose_eq_choose, pow_mul]
  norm_num

end A350085H2

namespace A350085H2

private theorem count_modEq_error (Y d v : ℕ) (hd : 0 < d) :
    |((Nat.count (· ≡ v [MOD d]) Y : ℕ) : ℝ) - (Y : ℝ) / d| ≤ 1 := by
  rw [Nat.count_modEq_card _ hd, Nat.cast_add]
  have h₁ : ((Y / d : ℕ) : ℝ) ≤ (Y : ℝ) / d := Nat.cast_div_le
  have h₂ : (Y : ℝ) / d < ((Y / d : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ (by positivity)).2
    exact_mod_cast (Nat.lt_mul_div_succ Y hd |> fun h => by simpa [mul_comm] using h : Y < (Y / d + 1) * d)
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

private theorem finite_sieve {P : Finset ℕ} {K Y : ℕ} {ν : ℕ → ℝ}
    (hf : ∀ p ∈ P, 0 ≤ ν p)
    (bad : ℕ → ℕ → Prop) [DecidableRel bad]
    (he : ∀ t ∈ P.powerset,
      |((#((range Y).filter fun x => ∀ p ∈ t, bad p x) : ℕ) : ℝ) -
        (Y : ℝ) * ∏ p ∈ t, ν p| ≤ (2 : ℝ)^t.card) :
    ((#((range Y).filter fun x => ∀ p ∈ P, ¬bad p x) : ℕ) : ℝ) ≤
      (Y : ℝ) * ((∏ p ∈ P, (1 - ν p)) +
        (2 : ℝ)⁻¹ ^ (2*K) * ∏ p ∈ P, (1 + 2*ν p)) +
      ∑ t ∈ P.powerset with t.card ≤ 2*K, (2 : ℝ)^t.card := by
  classical
  let S := P.powerset.filter fun t => t.card ≤ 2*K
  let v : Finset ℕ → ℝ := fun t => ∏ p ∈ t, ν p
  let w : Finset ℕ → ℝ := fun t => (-1)^t.card
  let f : Finset ℕ → ℝ := fun t =>
    #((range Y).filter fun x => ∀ p ∈ t, bad p x)
  have step (x : ℕ) :
      (if (∀ p ∈ P, ¬bad p x) then 1 else 0 : ℝ) ≤
      ∑ t ∈ S, if (∀ p ∈ t, bad p x) then w t else 0 := by
    let B := P.filter (bad · x)
    have hB : B = ∅ ↔ ∀ p ∈ P, ¬bad p x := by
      simp [B, Finset.filter_eq_empty_iff]
    have heq : B.powerset.filter (fun t => t.card ≤ 2*K) =
        S.filter (fun t => ∀ p ∈ t, bad p x) := by
      ext t
      simp [S, B, Finset.subset_iff]
      constructor
      · rintro ⟨h, hk⟩
        exact ⟨⟨fun p hp => (h hp).1, hk⟩, fun p hp => (h hp).2⟩
      · rintro ⟨⟨h, hk⟩, h'⟩
        exact ⟨fun p hp => ⟨h hp, h' p hp⟩, hk⟩
    rw [← sum_filter, ← heq]
    have h := truncated_inclusion_exclusion B K
    by_cases hb : B = ∅
    · simp only [if_pos (hB.mp hb), if_pos hb] at *
      dsimp [w]
      exact_mod_cast h
    · simp only [if_neg (mt hB.mpr hb), if_neg hb] at *
      dsimp [w]
      exact_mod_cast h
  calc
    _ = ∑ x ∈ range Y, if (∀ p ∈ P, ¬bad p x) then (1:ℝ) else 0 := by simp
    _ ≤ ∑ x ∈ range Y, ∑ t ∈ S, if (∀ p ∈ t, bad p x) then w t else 0 :=
      sum_le_sum fun x _ => step x
    _ = ∑ t ∈ S, w t * f t := by
      rw [sum_comm]
      simp [f, ← sum_filter, mul_comm]
    _ ≤ ∑ t ∈ S, ((Y : ℝ) * (w t * v t) + (2 : ℝ)^t.card) := by
      apply sum_le_sum
      intro t ht
      have h := he t (mem_filter.mp ht).1
      have h' : w t * (f t - (Y : ℝ) * v t) ≤ (2 : ℝ)^t.card := by
        apply (le_abs_self _).trans
        simpa [w, abs_mul, f, v] using h
      linarith only [h']
    _ = (Y : ℝ) * (∑ t ∈ S, w t * v t) + ∑ t ∈ S, (2 : ℝ)^t.card := by
      rw [sum_add_distrib, mul_sum]
    _ ≤ _ := by
      gcongr
      have hprod : (∏ p ∈ P, (1 - ν p)) = ∑ t ∈ P.powerset, w t * v t := by
        simp [Finset.prod_sub, w, v]
      have htail : -(∑ t ∈ P.powerset \ S, w t * v t) ≤
          (2 : ℝ)⁻¹ ^ (2*K) * ∏ p ∈ P, (1 + 2*ν p) := by
        rw [← sum_neg_distrib, show (∏ p ∈ P, (1 + 2*ν p)) =
            ∑ t ∈ P.powerset, (2 : ℝ)^t.card * v t by
          simp [add_comm (1:ℝ), Finset.prod_add, prod_mul_distrib, v], mul_sum]
        refine (sum_le_sum fun t ht => ?_).trans (sum_le_sum_of_subset_of_nonneg
          (sdiff_subset : P.powerset \ S ⊆ P.powerset) fun t ht _ => ?_)
        · have htv : 0 ≤ v t := prod_nonneg fun p hp => hf p (mem_powerset.mp
            (mem_sdiff.mp ht).1 hp)
          have htK : 2*K ≤ t.card := by
            have := (mem_sdiff.mp ht).2
            have := (mem_sdiff.mp ht).1
            simp only [S, mem_filter, this, true_and] at *
            omega
          calc
            _ ≤ |-(w t * v t)| := le_abs_self _
            _ = v t := by simp [w, abs_mul, abs_of_nonneg htv]
            _ ≤ (2 : ℝ)⁻¹ ^ (2*K) * (2^t.card * v t) := by
              rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
              simpa [mul_comm] using mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) htK) htv
        · have hv : 0 ≤ v t := prod_nonneg fun p hp => hf p (mem_powerset.mp ht hp)
          positivity
      have hsum := sum_sdiff (f := fun t => w t * v t)
        (show S ⊆ P.powerset from filter_subset _ _)
      linarith

end A350085H2

namespace A350085H2

-- For primes away from the discriminant, the two linear forms have distinct roots.
private def vanishes (a b : ℕ) {n : ℕ} (x : ZMod n) : Prop :=
  ((a : ZMod n) * x + 1) * ((b : ZMod n) * x + 1) = 0

private theorem vanishes_at_prime (a b p : ℕ) (hp : p.Prime)
    (ha : ¬ p ∣ a) (hb : ¬ p ∣ b)
    (hne : (a : ZMod p) ≠ b) :
    Nat.card {x : ZMod p // vanishes a b x} = 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  have ha' : (a : ZMod p) ≠ 0 := by
    exact mt ((CharP.cast_eq_zero_iff (ZMod p) p a).mp) ha
  have hb' : (b : ZMod p) ≠ 0 := by
    exact mt ((CharP.cast_eq_zero_iff (ZMod p) p b).mp) hb
  let u : ZMod p := -(a : ZMod p)⁻¹
  let v : ZMod p := -(b : ZMod p)⁻¹
  have huv : u ≠ v := by
    intro h
    exact hne (inv_injective (neg_injective h))
  have hf : ∀ x : ZMod p, vanishes a b x ↔ x = u ∨ x = v := by
    intro x
    rw [vanishes, mul_eq_zero, ← eq_neg_iff_add_eq_zero, ← eq_neg_iff_add_eq_zero]
    constructor
    · rintro (h | h)
      · left
        apply (mul_right_inj' ha').mp
        simpa [u, ha'] using h
      · right
        apply (mul_right_inj' hb').mp
        simpa [v, hb'] using h
    · rintro (rfl | rfl)
      · exact Or.inl (by simp [u, ha'])
      · exact Or.inr (by simp [v, hb'])
  let e : {x : ZMod p // vanishes a b x} ≃ {x // x ∈ ({u,v} : Finset (ZMod p))} :=
    Equiv.subtypeEquivRight fun x => by simpa only [mem_insert, mem_singleton] using hf x
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp [huv]

private theorem vanishes_crt (a b : ℕ) {n m : ℕ} (hc : n.Coprime m) :
    Nat.card {x : ZMod (n*m) // vanishes a b x} =
      Nat.card {x : ZMod n // vanishes a b x} * Nat.card {x : ZMod m // vanishes a b x} := by
  let e := ZMod.chineseRemainder hc
  have he (x : ZMod (n*m)) :
      vanishes a b x ↔ vanishes a b (e x).1 ∧ vanishes a b (e x).2 := by
    rw [vanishes, ← e.map_eq_zero_iff, map_mul, map_add, map_add, map_mul, map_mul]
    simp only [map_one, map_natCast, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, Prod.fst_add,
      Prod.snd_add, Prod.fst_natCast, Prod.snd_natCast, Prod.fst_one, Prod.snd_one,
      Prod.fst_zero, Prod.snd_zero, vanishes]
  let e' : {x : ZMod (n*m) // vanishes a b x} ≃
      {x : ZMod n × ZMod m // vanishes a b x.1 ∧ vanishes a b x.2} :=
    Equiv.subtypeEquiv e.toEquiv he
  rw [Nat.card_congr e', Nat.card_congr Equiv.subtypeProdEquivProd, Nat.card_prod]

private theorem vanishes_count (a b : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ ¬p ∣ a ∧ ¬p ∣ b ∧ (a : ZMod p) ≠ b) :
    Nat.card {x : ZMod (∏ p ∈ s, p) // vanishes a b x} = 2 ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, card_empty, pow_zero]
    have h : Unique {x : ZMod 1 // vanishes a b x} :=
      uniqueOfSubsingleton ⟨0, Subsingleton.elim _ _⟩
    exact Nat.card_unique
  | @insert p s hp ih =>
    rw [prod_insert hp, card_insert_of_notMem hp, pow_succ']
    have hc : p.Coprime (∏ q ∈ s, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes (hs p (mem_insert_self _ _)).1
        (hs q (mem_insert_of_mem hq)).1).mpr (ne_of_mem_of_not_mem hq hp).symm
    obtain ⟨hpr, ha, hb, hab⟩ := hs p (mem_insert_self _ _)
    rw [vanishes_crt a b hc, vanishes_at_prime a b p hpr ha hb hab,
      ih (fun q hq => hs q (mem_insert_of_mem hq))]

end A350085H2

namespace A350085H2

private theorem prod_dvd_iff_forall_prime (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (z : ℕ) : (∏ p ∈ s, p) ∣ z ↔ ∀ p ∈ s, p ∣ z := by
  constructor
  · intro h p hp
    exact (Finset.dvd_prod_of_mem id hp).trans h
  · intro h
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      have hc : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        exact (Nat.coprime_primes (hs p (mem_insert_self _ _))
          (hs q (mem_insert_of_mem hq))).mpr (ne_of_mem_of_not_mem hq hp).symm
      rw [prod_insert hp]
      exact hc.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self _ _))
        (ih (fun q hq => hs q (mem_insert_of_mem hq))
          (fun q hq => h q (mem_insert_of_mem hq)))

set_option maxHeartbeats 250000 in
private theorem residue_count_error (a b Y : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ ¬p ∣ a ∧ ¬p ∣ b ∧ (a : ZMod p) ≠ b) :
    |((#((range Y).filter fun x => ∀ p ∈ s, p ∣ (a*x+1)*(b*x+1)) : ℕ) : ℝ) -
      (Y : ℝ) * ∏ p ∈ s, (2 : ℝ) / p| ≤ (2 : ℝ)^s.card := by
  let T := (range Y).filter fun x => ∀ p ∈ s, p ∣ (a*x+1)*(b*x+1)
  classical
  let d := ∏ p ∈ s, p
  have hd : 0 < d := Finset.prod_pos fun p hp => (hs p hp).1.pos
  letI : NeZero d := ⟨hd.ne'⟩
  let U := (univ : Finset (ZMod d)).filter (vanishes a b)
  have hU : U.card = 2 ^ s.card := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [U])).trans
      (vanishes_count a b s hs)
  have hT (x : ℕ) : x ∈ T ↔ x ∈ range Y ∧ (x : ZMod d) ∈ U := by
    unfold T U
    simp only [mem_filter, mem_univ, true_and]
    have hz : vanishes a b (x : ZMod d) ↔ d ∣ (a*x+1)*(b*x+1) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, vanishes] using
        (CharP.cast_eq_zero_iff (ZMod d) d ((a*x+1)*(b*x+1)))
    rw [hz]
    have H : (∀ p ∈ s, p ∣ (a*x+1)*(b*x+1)) ↔ d ∣ (a*x+1)*(b*x+1) := by
      exact (prod_dvd_iff_forall_prime s (fun p hp => (hs p hp).1)
        ((a*x+1)*(b*x+1))).symm
    rw [H]
  have hsumNat : T.card = ∑ v ∈ U, Nat.count (· ≡ v.val [MOD d]) Y := by
    rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to (s := T) (t := U)
      (g := fun x : ℕ => (x : ZMod d)) (fun x hx => (hT x).mp hx |>.2) (fun _ => (1:ℕ))]
    apply sum_congr rfl
    intro v hv
    rw [Nat.count_eq_card_filter_range, sum_const, nsmul_eq_mul, mul_one]
    apply congrArg Finset.card
    ext x
    simp only [mem_filter, hT]
    have hmod : (x ≡ v.val [MOD d]) ↔ (x : ZMod d) = v := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    rw [hmod]
    constructor
    · rintro ⟨⟨hx, _⟩, rfl⟩
      exact ⟨hx, rfl⟩
    · rintro ⟨hx, h⟩
      exact ⟨⟨hx, h.symm ▸ hv⟩, h⟩
  have hsum : (T.card : ℝ) = ∑ v ∈ U, (Nat.count (· ≡ v.val [MOD d]) Y : ℝ) := by
    exact_mod_cast hsumNat
  have hmain : (Y : ℝ) * (∏ p ∈ s, (2 : ℝ) / p) = ∑ v ∈ U, (Y : ℝ) / d := by
    rw [Finset.prod_div_distrib, prod_const, sum_const, nsmul_eq_mul, hU, Nat.cast_pow,
      Nat.cast_two]
    simp only [d, Nat.cast_prod]
    ring
  change |(T.card : ℝ) - _| ≤ _
  rw [hsum, hmain, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa [hU] using sum_le_sum (s := U) (fun v _ => count_modEq_error Y d v.val hd)

end A350085H2

namespace A350085H2

private theorem sieve_remainder_bound {P : Finset ℕ} {z : ℕ} (hz : 1 ≤ z)
    (hP : P.card ≤ z) (K : ℕ) :
    (∑ t ∈ P.powerset with t.card ≤ 2*K, (2 : ℝ)^t.card) ≤
      (2*(K:ℝ)+1) * (2*(z:ℝ))^(2*K) := by
  rw [sum_filter, sum_powerset_apply_card (fun n => if n ≤ 2*K then (2:ℝ)^n else 0)]
  let B := (2*(z:ℝ))^(2*K)
  calc
    _ ≤ ∑ i ∈ range (P.card+1), if i ≤ 2*K then B else 0 := by
      refine sum_le_sum fun i hi => ?_
      split_ifs with h
      · calc
          _ = ((P.card.choose i : ℕ) : ℝ) * (2:ℝ)^i := by simp [nsmul_eq_mul']
          _ ≤ (z:ℝ)^i * (2:ℝ)^i := by
            gcongr
            exact_mod_cast (Nat.choose_le_pow _ _).trans
              (Nat.pow_le_pow_left hP _)
          _ ≤ _ := by
            rw [← mul_pow, mul_comm (z:ℝ)]
            exact pow_le_pow_right₀ (by
              have : (1:ℝ) ≤ z := by exact_mod_cast hz
              linarith) h
      · simp
    _ ≤ (2*(K:ℝ)+1) * (2*(z:ℝ))^(2*K) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have h : #((range (P.card+1)).filter fun i => i ≤ 2*K) ≤ 2*K+1 := by
        simpa using card_le_card (show (range (P.card+1)).filter (fun i => i ≤ 2*K) ⊆
         range (2*K+1) from fun i hi => mem_range.mpr (by have := (mem_filter.mp hi).2; omega))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by dsimp [B]; positivity)

private def primePairCount (a b Y z : ℕ) : ℕ :=
  ((range Y).filter fun t => z ≤ a*t+1 ∧ z ≤ b*t+1 ∧
    (a*t+1).Prime ∧ (b*t+1).Prime).card

private def sieveGood (a b z : ℕ) : Finset ℕ :=
  z.primesBelow.filter fun p => ¬p ∣ 2*a*b*(max a b-min a b)

private theorem primePairCount_bound (a b Y z K : ℕ) (hz : 1 ≤ z) :
    (primePairCount a b Y z : ℝ) ≤
      (Y : ℝ) * ((∏ p ∈ sieveGood a b z, (1 - (2 : ℝ)/p)) +
        (2 : ℝ)⁻¹ ^ (2*K) * ∏ p ∈ sieveGood a b z, (1 + 2*(2 : ℝ)/p)) +
      (2*(K:ℝ)+1) * (2*(z:ℝ))^(2*K) := by
  let P := sieveGood a b z
  have hP (p : ℕ) (hp : p ∈ P) :
      p.Prime ∧ p < z ∧ ¬p ∣ 2*a*b*(max a b-min a b) := by
    have h := mem_filter.mp hp
    exact ⟨(Nat.mem_primesBelow.mp h.1).2, (Nat.mem_primesBelow.mp h.1).1, h.2⟩
  let bad (p x : ℕ) := p ∣ (a*x+1)*(b*x+1)
  have hC :
      primePairCount a b Y z ≤ #((range Y).filter fun x => ∀ p ∈ P, ¬bad p x) := by
    apply card_le_card
    intro x hx
    obtain ⟨hxR, h₁, h₂, h₃, h₄⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hxR, fun p hp h => ?_⟩
    rcases (hP p hp).1.dvd_mul.mp h with hd | hd
    · have h' := (h₃.eq_one_or_self_of_dvd _ hd).resolve_left (hP p hp).1.ne_one
      exact (not_lt_of_ge (h'.symm ▸ h₁)) (hP p hp).2.1
    · have h' := (h₄.eq_one_or_self_of_dvd _ hd).resolve_left (hP p hp).1.ne_one
      exact (not_lt_of_ge (h'.symm ▸ h₂)) (hP p hp).2.1
  have hgood : ∀ p ∈ P, p.Prime ∧ ¬p ∣ a ∧ ¬p ∣ b ∧ (a : ZMod p) ≠ b := by
    intro p hp
    obtain ⟨hpp, _, hd⟩ := hP p hp
    refine ⟨hpp, fun h => hd ⟨2 * (a/p) * b * (max a b - min a b), ?_⟩,
      fun h => hd ⟨2*a*(b/p)*(max a b - min a b), ?_⟩, fun h => hd ?_⟩
    · nth_rw 1 [← Nat.div_mul_cancel h]
      ring
    · nth_rw 1 [← Nat.div_mul_cancel h]
      ring
    · have he := (ZMod.natCast_eq_natCast_iff a b p).mp h
      have hf : p ∣ max a b - min a b := by
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab, min_eq_left hab]
          exact (Nat.modEq_iff_dvd' hab).mp he
        · rw [max_eq_left hba, min_eq_right hba]
          exact (Nat.modEq_iff_dvd' hba).mp he.symm
      exact dvd_mul_of_dvd_right hf _
  have hCard : P.card ≤ z := by
    exact (card_le_card (filter_subset _ _)).trans
      ((card_filter_le _ _).trans_eq (card_range _))
  have hf := finite_sieve (P := P) (K := K) (Y := Y) (ν := fun p : ℕ => 2/(p:ℝ))
      (by intro p hp; positivity) bad
      (fun t ht => residue_count_error a b Y t (fun p hp => hgood p (mem_powerset.mp ht hp)))
  exact (Nat.cast_le.mpr hC).trans (hf.trans (by
    simp only [mul_div_assoc]
    exact add_le_add_right (sieve_remainder_bound hz hCard K) _))

end A350085H2

namespace A350085H2

open Nat Finset Real Filter
open scoped BigOperators

-- Chebyshev bounds the harmonic mass of primes in each dyadic interval.
private theorem dyadic_primeCounting :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ((2 ^ (n + 1) : ℕ).primesBelow.card : ℝ) ≤ C * (2 : ℝ)^n / (n+1) := by
  have ht : Tendsto (fun n : ℕ => (2:ℝ)^(n+1)) atTop atTop := by
    apply (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).comp
    simpa using tendsto_add_atTop_nat 1
  have he := ht.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let c := 2*(Real.log 4+1)/Real.log 2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨max c (2*(N+1)), lt_of_lt_of_le hc (le_max_left ..), fun n => ?_⟩
  have hcut : (0 : ℝ) < (n:ℝ)+1 := by positivity
  have hpow : 0 < (2:ℝ)^n := by positivity
  by_cases h : N ≤ n
  · have H := hN n h
    rw [show (2:ℝ)^(n+1) = ((2^(n+1):ℕ):ℝ) by norm_cast, Nat.floor_natCast] at H
    rw [Nat.cast_pow, Nat.cast_two, Real.log_pow, pow_succ, Nat.cast_add, Nat.cast_one] at H
    have H' : ((2^(n+1):ℕ).primesBelow.card : ℝ) ≤ c * (2 : ℝ)^n / (n+1) := by
      calc
        _ ≤ ((2^(n+1):ℕ).primeCounting : ℝ) := by
          exact_mod_cast (Nat.primesBelow_card_eq_primeCounting' _).trans_le
            (Nat.monotone_primeCounting' (Nat.le_succ _))
        _ ≤ _ := H.trans_eq (by unfold c; rw [pow_succ]; field_simp)
    exact H'.trans (by gcongr; exact le_max_left ..)
  · calc
      _ ≤ (2 : ℝ)^(n+1) := by
        have H := card_filter_le (range (2^(n+1))) Nat.Prime
        simp only [← Nat.primesBelow_eq_filter_range, card_range] at H
        exact_mod_cast H
      _ ≤ 2*(N+1) * (2:ℝ)^n / (n+1) := by
        rw [le_div_iff₀ hcut, pow_succ]
        have hn : (n:ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge h))
        nlinarith [mul_nonneg hpow.le (sub_nonneg.mpr hn)]
      _ ≤ _ := by gcongr; exact le_max_right ..

private theorem sum_recip_primes_dyadic :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∑ p ∈ (2 ^ n : ℕ).primesBelow, (p : ℝ)⁻¹) ≤ C * (harmonic n : ℝ) := by
  obtain ⟨C, hC, h⟩ := dyadic_primeCounting
  refine ⟨C, hC, ?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    let S := (2 ^ n : ℕ).primesBelow
    let T := (2 ^ (n+1) : ℕ).primesBelow
    have hSub : S ⊆ T := Nat.primesBelow_mono (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    have hDiff : ∑ p ∈ T \ S, (p : ℝ)⁻¹ ≤ C * ((n:ℝ)+1)⁻¹ := by
      calc
        _ ≤ ∑ _ ∈ T \ S, ((2:ℝ)^n)⁻¹ := by
          apply sum_le_sum
          intro p hp
          have H : 2^n ≤ p := by
            have hpt := Nat.mem_primesBelow.mp (mem_sdiff.mp hp).1
            by_contra! hh
            exact (mem_sdiff.mp hp).2 (Nat.mem_primesBelow.mpr ⟨hh, hpt.2⟩)
          exact inv_anti₀ (by positivity) (by exact_mod_cast H)
        _ ≤ (T.card : ℝ) * ((2:ℝ)^n)⁻¹ := by
          rw [sum_const, nsmul_eq_mul]
          gcongr
          exact sdiff_subset
        _ ≤ _ := by
          calc
            _ ≤ (C * (2:ℝ)^n / (n+1)) * ((2:ℝ)^n)⁻¹ :=
              mul_le_mul_of_nonneg_right (h n) (by positivity)
            _ = _ := by
              have hn : ((n : ℝ)+1) ≠ 0 := by positivity
              field_simp
    rw [← sum_sdiff hSub]
    exact (add_le_add hDiff ih).trans_eq (by push_cast [harmonic_succ]; ring)

private noncomputable def recipHom : ℕ →* ℝ where
  toFun n := (n:ℝ)⁻¹
  map_one' := by simp
  map_mul' m n := by simp [Nat.cast_mul, mul_comm]

private theorem harmonic_le_prime_product (z : ℕ) :
    (harmonic z : ℝ) ≤ ∏ p ∈ (z+1).primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hf {p : ℕ} (hp : p.Prime) : ‖recipHom p‖ < 1 := by
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := recipHom) hf (z+1)).2
  let f : Fin z → (z+1).smoothNumbers := fun n =>
    ⟨(n:ℕ)+1, Nat.mem_smoothNumbers_of_lt (by omega) (by omega)⟩
  have hinj : Function.Injective f := by
    intro x y he
    have hxy := congrArg Subtype.val he
    exact Fin.ext (Nat.add_right_cancel hxy)
  calc
    _ = ∑ n : Fin z, recipHom ((f n).val) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      refine sum_bij (fun n hn => ⟨n-1, by have := mem_Icc.mp hn; omega⟩) ?_ ?_ ?_ ?_
      · simp
      · intro a ha b hb h
        have he : a-1=b-1 := congrArg Fin.val h
        simp only [mem_Icc] at ha hb
        omega
      · intro n _
        exact ⟨n+1, by simp only [mem_Icc]; have := n.isLt; omega, by ext; simp⟩
      · intro n hn
        simp only [f, recipHom, MonoidHom.coe_mk, OneHom.coe_mk]
        congr 2
        simp only [mem_Icc] at hn
        omega
    _ ≤ _ := by
      change _ ≤ ∏ p ∈ (z+1).primesBelow, (1 - recipHom p)⁻¹
      rw [← h.tsum_eq]
      rw [← sum_image (f := fun b : (z+1).smoothNumbers => recipHom b.val) (g := f) hinj.injOn]
      exact h.summable.sum_le_tsum (univ.image f) (by intro i hi; change 0 ≤ (i.val:ℝ)⁻¹; positivity)

end A350085H2
namespace A350085H2

open Nat Finset Real Filter
open scoped BigOperators

private theorem recip_primeFactors_le {C : ℝ}
    (hC : ∀ j : ℕ, (∑ p ∈ (2^j:ℕ).primesBelow, (p:ℝ)⁻¹) ≤ C * (harmonic j : ℝ))
    {D W : ℕ} (hD : 0 < D) (hDW : D ≤ 2^W) (j : ℕ) :
    (∑ p ∈ D.primeFactors, (p:ℝ)⁻¹) ≤ C * (harmonic j : ℝ) + (W:ℝ)/(2:ℝ)^j := by
  let S := (2^j:ℕ).primesBelow
  let T := D.primeFactors
  have hc : T.card ≤ W := by
    apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
    calc
      2^T.card = ∏ _ ∈ T, 2 := (prod_const _).symm
      _ ≤ ∏ p ∈ T, p := prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ D := Nat.le_of_dvd hD (Nat.prod_primeFactors_dvd D)
      _ ≤ 2^W := hDW
  rw [← sum_filter_add_sum_filter_not (s := T) (p := fun p => p ∈ S)]
  apply _root_.add_le_add
  · refine (sum_le_sum_of_subset_of_nonneg (s := T.filter (· ∈ S)) (t := S) ?_
      (fun _ _ _ => by positivity)).trans (hC j)
    exact fun p hp => (mem_filter.mp hp).2
  · calc
      _ ≤ ∑ _ ∈ T.filter (· ∉ S), ((2:ℝ)^j)⁻¹ := by
        apply sum_le_sum
        intro p hp
        have hd : 2^j ≤ p := by
          rcases mem_filter.mp hp with ⟨ht, hs⟩
          by_contra! h
          exact hs (Nat.mem_primesBelow.mpr ⟨h, Nat.prime_of_mem_primeFactors ht⟩)
        exact inv_anti₀ (by positivity) (by exact_mod_cast hd)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by
          exact_mod_cast (card_filter_le T _).trans hc) (by positivity)

private theorem reciprocal_product_bound (T : Finset ℕ)
    (hT : ∀ p ∈ T, 2 ≤ p) :
    (∏ p ∈ T, (1 - (p:ℝ)⁻¹)⁻¹) ≤ exp (2 * ∑ p ∈ T, (p:ℝ)⁻¹) := by
  rw [mul_sum, exp_sum]
  apply prod_le_prod (fun p hp => by
    have h : (1:ℝ) < p := by exact_mod_cast (show 1 < p from (hT p hp))
    exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ h.le)))
  intro p hp
  have h : (2:ℝ) ≤ p := by exact_mod_cast hT p hp
  have h₁ : (0:ℝ) < 1 - (p:ℝ)⁻¹ := by
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have h₂ : (p:ℝ)⁻¹ ≤ 1/2 := by
    simpa using inv_anti₀ (show (0:ℝ) < 2 by norm_num) h
  have h₃ : 0 ≤ (p:ℝ)⁻¹ := by positivity
  refine le_trans ?_ (by simpa [add_comm] using add_one_le_exp (2*(p:ℝ)⁻¹))
  rw [inv_eq_one_div, div_le_iff₀ h₁]
  nlinarith [mul_nonneg h₃ (sub_nonneg.mpr h₂)]

private theorem main_product_bound (a b z : ℕ) (hz : 1 < z)
    (hD : 0 < 2*a*b*(max a b-min a b)) :
    (∏ p ∈ sieveGood a b z, (1 - (2:ℝ)/p)) ≤
      exp (4 * ∑ p ∈ (2*a*b*(max a b-min a b)).primeFactors, (p:ℝ)⁻¹) / (Real.log z)^2 := by
  let D := 2*a*b*(max a b-min a b)
  let S := z.primesBelow
  let P := sieveGood a b z
  let T := S.filter (· ∣ D)
  let F : ℕ → ℝ := fun p => 1 - (p:ℝ)⁻¹
  have hT : T ⊆ D.primeFactors := by
    intro p hp
    have ⟨hm, hd⟩ := mem_filter.mp hp
    exact (Nat.mem_primeFactors_of_ne_zero hD.ne').mpr ⟨(Nat.mem_primesBelow.mp hm).2, hd⟩
  have hf (p) (hp : p ∈ S) : 0 < F p := by
    have h : (1:ℝ) < p := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_lt
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
  have hp : P ⊆ S := filter_subset _ _
  have ht : T ⊆ S := filter_subset _ _
  have hall : (∏ p ∈ P, F p) * ∏ p ∈ T, F p = ∏ p ∈ S, F p := by
    simpa [P, T, sieveGood, S, D, not_not] using
      prod_filter_mul_prod_filter_not (s := S) (p := fun p => ¬p ∣ D) (f := F)
  have hl : (0:ℝ) < Real.log z := log_pos (by exact_mod_cast hz)
  have hi : ∏ p ∈ S, F p ≤ (Real.log z)⁻¹ := by
    have h := harmonic_le_prime_product (z-1)
    rw [show z-1+1 = z by omega] at h
    have hl' := log_add_one_le_harmonic (z-1)
    rw [show z-1+1 = z by omega] at hl'
    have hle := hl'.trans h
    rw [Finset.prod_inv_distrib] at hle
    exact (le_inv_comm₀ hl (prod_pos hf)).mp hle
  have hb : ∏ p ∈ T, (F p)⁻¹ ≤ exp (2 * ∑ p ∈ D.primeFactors, (p:ℝ)⁻¹) := by
    refine (reciprocal_product_bound T (fun p hp =>
      (Nat.prime_of_mem_primeFactors (hT hp)).two_le)).trans ?_
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => by positivity)) (by norm_num)
  calc
    _ ≤ ∏ p ∈ P, F p ^ 2 := by
      apply prod_le_prod (fun p hm => ?_) (fun p _ => ?_)
      · have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesBelow.mp (hp hm)).2.two_le
        rw [sub_nonneg, div_le_one (by positivity)]
        exact h
      · simp [F, div_eq_mul_inv]
        nlinarith [sq_nonneg ((p:ℝ)⁻¹)]
    _ = (∏ p ∈ P, F p)^2 := by rw [prod_pow]
    _ ≤ _ := by
      have hsplit : (∏ p ∈ P, F p) = (∏ p ∈ S, F p) * (∏ p ∈ T, (F p)⁻¹) := by
        rw [prod_inv_distrib, ← hall, mul_assoc, mul_inv_cancel₀
          ((prod_pos fun p hm => hf p (ht hm)).ne'), mul_one]
      rw [hsplit, mul_pow]
      calc
        _ ≤ (Real.log z)⁻¹^2 * (exp (2 * ∑ p ∈ D.primeFactors, (p:ℝ)⁻¹))^2 := by
          have h₁ : 0 ≤ ∏ p ∈ S, F p := (prod_pos hf).le
          have h₂ : 0 ≤ ∏ p ∈ T, (F p)⁻¹ :=
            prod_nonneg fun p hm => inv_nonneg.mpr (hf p (ht hm)).le
          exact mul_le_mul
            (pow_le_pow_left₀ h₁ hi _) (pow_le_pow_left₀ h₂ hb _)
            (by positivity) (by positivity)
        _ = _ := by
          rw [← exp_nat_mul, inv_pow]
          dsimp [D]
          ring

end A350085H2

namespace A350085H2

open Nat Finset
open scoped BigOperators

-- Euler totients split into contributions from the prime powers of a preimage.
private theorem totient_prod {x : ℕ} (hx : x ≠ 0) :
    x.totient = ∏ q ∈ x.primeFactors, (q ^ x.factorization q).totient := by
  rw [Nat.totient_eq_prod_factorization hx, Nat.prod_factorization_eq_prod_primeFactors]
  refine prod_congr rfl fun q hq => ?_
  have hpos : 0 < x.factorization q := by
    rw [← Nat.support_factorization] at hq
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
  exact (Nat.totient_prime_pow (Nat.prime_of_mem_primeFactors hq) hpos).symm

private theorem primeFactors_card_le {x : ℕ} (hx : x ≠ 0) :
    x.primeFactors.card ≤ x.totient.factorization 2 + 1 := by
  let s := x.primeFactors.erase 2
  have hle : x.primeFactors.card ≤ s.card + 1 := by
    by_cases h : 2 ∈ x.primeFactors
    · rw [← Finset.card_erase_add_one h]
    · simp [s, Finset.erase_eq_of_notMem h]
  have hd : 2 ^ s.card ∣ x.totient := by
    rw [totient_prod hx]
    calc
      2 ^ s.card = ∏ _ ∈ s, 2 := (prod_const 2).symm
      _ ∣ ∏ q ∈ s, (q ^ x.factorization q).totient := by
        refine prod_dvd_prod_of_dvd _ _ fun q hq => ?_
        obtain ⟨hne, hm⟩ := mem_erase.mp hq
        have hp := Nat.prime_of_mem_primeFactors hm
        have hpos : 0 < x.factorization q := by
          rw [← Nat.support_factorization] at hm
          exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
        have hgt : 2 < q ^ x.factorization q := by
          have := Nat.le_self_pow hpos.ne' q
          have := hp.two_le
          omega
        exact even_iff_two_dvd.mp (Nat.totient_even hgt)
      _ ∣ _ := prod_dvd_prod_of_subset _ _ _ (erase_subset _ _)
  exact hle.trans (Nat.add_le_add_right ((Nat.prime_two.pow_dvd_iff_le_factorization
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hx)).ne').mp hd) _)

private theorem split_shifted_preimage {m p x B : ℕ} (hm : 0 < m) (hp : p % 4 = 3)
    (hB : 1 ≤ B) (hx : x.totient = m * (p - 1))
    (hbig : B ^ (m.factorization 2 + 2) < m * (p - 1)) :
    ∃ q e y : ℕ, q.Prime ∧ 0 < e ∧ 0 < y ∧
      y.primeFactors.card ≤ m.factorization 2 + 2 ∧
      B < (q ^ e).totient ∧ y.totient * (q ^ e).totient = m * (p - 1) := by
  have hp1 : p - 1 ≠ 0 := by omega
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [hm.ne', hp1] at hx
  have htwo : (p - 1).factorization 2 = 1 := by
    have hd₁ : 2 ^ 1 ∣ p - 1 := by omega
    have hd₂ : ¬ 2 ^ 2 ∣ p - 1 := by omega
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hp1] at hd₁ hd₂
    omega
  have hc := primeFactors_card_le hx0
  rw [hx, Nat.factorization_mul hm.ne' hp1, Finsupp.add_apply, htwo] at hc
  have he : ∃ q ∈ x.primeFactors, B < (q ^ x.factorization q).totient := by
    by_contra! h
    have hh := Finset.prod_le_pow_card x.primeFactors
      (fun q => (q ^ x.factorization q).totient) B h
    rw [← totient_prod hx0, hx] at hh
    exact (not_lt_of_ge (hh.trans (Nat.pow_le_pow_right hB hc))) hbig
  obtain ⟨q, hq, hqB⟩ := he
  let e := x.factorization q
  have hep : 0 < e := by
    have h := hq
    rw [← Nat.support_factorization] at h
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
  let y := ∏ r ∈ x.primeFactors.erase q, r ^ x.factorization r
  have hprod : y * q ^ e = x := by
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hx0]
    exact prod_erase_mul _ _ hq
  have hy : 0 < y := by
    by_contra! h
    have : y = 0 := Nat.eq_zero_of_le_zero h
    exact hx0 (by simpa [this] using hprod.symm)
  have hcp : (q ^ e).Coprime y := by
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    obtain ⟨hneq, hr⟩ := mem_erase.mp hr
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq)
      (Nat.prime_of_mem_primeFactors hr)).mpr hneq.symm).pow_right _
  refine ⟨q, e, y, Nat.prime_of_mem_primeFactors hq, hep, hy, ?_, hqB, ?_⟩
  · have hyd : y ∣ x := ⟨q^e, hprod.symm⟩
    exact (card_le_card (Nat.primeFactors_mono hyd hx0)).trans hc
  · rw [← Nat.totient_mul hcp.symm, hprod, hx]

end A350085H2

namespace A350085H2

open Finset
open scoped BigOperators

-- Bound the harmonic mass of the products of a bounded number of contributions.
private def compSet (X : ℕ) : Finset ℕ :=
  insert 1 (((X+2).primesBelow ×ˢ range X).image fun pe =>
    (pe.1^(pe.2+1)).totient)

private def products (S : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | l+1 => (S ×ˢ products S l).image fun ab => ab.1 * ab.2

private theorem totient_mem_products {n X L : ℕ} (hn : 0 < n)
    (hX : n.totient ≤ X) (hL : n.primeFactors.card ≤ L) :
    n.totient ∈ products (compSet X) L := by
  have hu : 1 ∈ compSet X := mem_insert_self _ _
  rw [totient_prod hn.ne']
  let f := fun p => (p ^ n.factorization p).totient
  have hm : ∀ p ∈ n.primeFactors, f p ∈ compSet X := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpos : 0 < n.factorization p := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff, ← Nat.pos_iff_ne_zero] at hp
    have hpdiv : f p ∣ n.totient := by
      rw [totient_prod hn.ne']
      exact dvd_prod_of_mem f hp
    have hpBound := (Nat.le_of_dvd (Nat.totient_pos.mpr hn) hpdiv).trans hX
    have hf : f p = p^(n.factorization p - 1)*(p-1) :=
      Nat.totient_prime_pow hpp hpos
    have hd : 1 ≤ p-1 := by have := hpp.two_le; omega
    have he : n.factorization p ≤ p ^ (n.factorization p - 1) := by
      have h (j : ℕ) : j+1 ≤ p^j := by
        induction j with
        | zero => simp
        | succ j ih =>
          have hp2 := hpp.two_le
          rw [pow_succ]
          nlinarith [Nat.mul_le_mul ih hp2]
      have hh := h (n.factorization p-1)
      omega
    have hp' : p - 1 ≤ f p := by
      rw [hf]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hpp.pos)
    have hq : n.factorization p ≤ X := by
      rw [hf] at hpBound
      exact he.trans ((Nat.le_mul_of_pos_right _ (by omega)).trans hpBound)
    apply mem_insert_of_mem
    apply mem_image.mpr
    refine ⟨(p, n.factorization p-1), mem_product.mpr ⟨?_, mem_range.mpr (by omega)⟩, ?_⟩
    · exact Nat.mem_primesBelow.mpr ⟨by omega, hpp⟩
    · simp [show n.factorization p-1+1 = n.factorization p by omega, f]
  generalize n.primeFactors = P at hm hL ⊢
  induction L generalizing P with
  | zero => simp [card_eq_zero.mp (Nat.le_zero.mp hL), products]
  | succ L ih =>
    by_cases h : P.Nonempty
    · obtain ⟨p, hp⟩ := h
      rw [← prod_erase_mul P f hp, mul_comm]
      apply mem_image.mpr
      have hsub := erase_subset p P
      refine ⟨(f p, ∏ q ∈ P.erase p, f q), mem_product.mpr ⟨hm p hp, ih (P.erase p) (fun q hq => hm q (hsub hq)) ?_⟩, rfl⟩
      have hc := card_erase_add_one hp
      omega
    · have q : 1 ∈ products (compSet X) L := by
        simpa using ih ∅ (by simp) (by simp)
      rw [not_nonempty_iff_eq_empty.mp h, prod_empty]
      exact mem_image.mpr ⟨(1,1), mem_product.mpr ⟨hu, q⟩, by simp⟩

private theorem sum_products_recip (S : Finset ℕ) (L : ℕ) :
    (∑ p ∈ products S L, (p : ℝ)⁻¹) ≤ (∑ p ∈ S, (p : ℝ)⁻¹)^L := by
  induction L with
  | zero => simp [products]
  | succ L ih =>
    calc
      _ ≤ ∑ ab ∈ S ×ˢ products S L, ((ab.1 * ab.2 : ℕ) : ℝ)⁻¹ := by
        exact sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = (∑ p ∈ S, (p : ℝ)⁻¹) * (∑ p ∈ products S L, (p : ℝ)⁻¹) := by
        rw [sum_mul]
        rw [sum_product]
        apply sum_congr rfl
        intro a ha
        rw [mul_sum]
        apply sum_congr rfl
        intro b hb
        simp [Nat.cast_mul, mul_comm]
      _ ≤ _ := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left ih (by positivity)

private theorem compSet_sum_recip (X : ℕ) :
    (∑ p ∈ compSet X, (p:ℝ)⁻¹) ≤ 1 + 4 * ∑ p ∈ (X+2).primesBelow, (p:ℝ)⁻¹ := by
  unfold compSet
  let S := (X+2).primesBelow
  let f := fun pe : ℕ × ℕ => (pe.1^(pe.2+1)).totient
  have H : (∑ p ∈ (S ×ˢ range X).image f, (p:ℝ)⁻¹) ≤
      4 * ∑ p ∈ S, (p:ℝ)⁻¹ := by
    refine (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans ?_
    rw [sum_product, mul_sum]
    apply sum_le_sum
    intro p hp
    have hp' := (Nat.mem_primesBelow.mp hp).2
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp'.two_le
    have h1 : (1:ℝ) < p := by linarith
    have hpNN : 0 < (p:ℝ) := by positivity
    have hge : (∑ j ∈ range X, ((p:ℝ)⁻¹)^j) ≤ 2 := by
      have hx : (0:ℝ) ≤ (p:ℝ)⁻¹ := by positivity
      have hy : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
      calc
        _ ≤ ∑' j : ℕ, ((p:ℝ)⁻¹)^j :=
          (summable_geometric_of_lt_one hx hy).sum_le_tsum _ (fun _ _ => by positivity)
        _ = (1-(p:ℝ)⁻¹)⁻¹ := tsum_geometric_of_lt_one hx hy
        _ ≤ (1-1/2:ℝ)⁻¹ := by
          have hp2 := inv_anti₀ (show (0:ℝ)<2 by norm_num) h2
          exact inv_anti₀ (by norm_num) (by linarith)
        _ = 2 := by norm_num
    have hg : ((p:ℝ)-1)⁻¹ ≤ 2*(p:ℝ)⁻¹ := by
      rw [inv_eq_one_div ((p:ℝ)-1), inv_eq_one_div (p:ℝ), mul_one_div]
      rw [div_le_div_iff₀ (by linarith) hpNN]
      linarith
    calc
      _ = ((p:ℝ)-1)⁻¹ * ∑ j ∈ range X, ((p:ℝ)⁻¹)^j := by
        unfold f
        simp only [Nat.totient_prime_pow_succ hp', Nat.cast_mul, Nat.cast_pow,
          Nat.cast_sub hp'.one_lt.le, Nat.cast_one, mul_inv_rev, inv_pow, mul_sum]
      _ ≤ (2*(p:ℝ)⁻¹)*2 := mul_le_mul hg hge (by positivity) (by positivity)
      _ = _ := by ring
  by_cases h : 1 ∈ (S ×ˢ range X).image f
  · rw [insert_eq_of_mem h]
    linarith
  · rw [sum_insert h]
    norm_num
    linarith

end A350085H2

namespace A350085H2

open Finset Filter Real
open scoped BigOperators Asymptotics

private theorem eventually_log_powers_le (A : ℝ) (d : ℕ) :
    ∀ᶠ r : ℕ in atTop, A * (1 + Real.log (r+1))^d ≤ (r:ℝ) := by
  by_cases hA : A ≤ 0
  · exact Filter.Eventually.of_forall fun r => by
      have hh : 0 ≤ 1 + Real.log ((r:ℝ)+1) :=
        add_nonneg zero_le_one (Real.log_nonneg (by have h := Nat.cast_nonneg (α := ℝ) r; linarith))
      have hh := mul_nonpos_of_nonpos_of_nonneg hA (pow_nonneg hh d)
      exact hh.trans (Nat.cast_nonneg r)
  have H : (fun x : ℝ => (A*3^d) * Real.log x ^ d) =o[atTop] (fun x : ℝ => x) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (s := 1) (d:ℝ) (by norm_num)).const_mul_left (A*3^d)
  have hl : ∀ᶠ r : ℕ in atTop, 1 ≤ Real.log (r:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hl, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (H.bound (show (0:ℝ) < 1 by norm_num)), eventually_ge_atTop 1] with r hr h₁ hr1
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr1
  have hlog : 1 + Real.log ((r:ℝ)+1) ≤ 3 * Real.log r := by
    have htwo : Real.log 2 ≤ 1 := by have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num); linarith
    have h := Real.log_le_log (by positivity : 0 < (r:ℝ)+1)
      (show (r:ℝ)+1 ≤ 2*r by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at h
    linarith
  have hh : 0 ≤ 1 + Real.log ((r:ℝ)+1) := by
    exact add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  have hnon : 0 ≤ A*3^d*(Real.log (r:ℝ))^d :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) (pow_nonneg (by linarith) _)
  change ‖A * 3^d * Real.log (r:ℝ)^d‖ ≤ 1 * ‖(r:ℝ)‖ at h₁
  rw [Real.norm_of_nonneg hnon, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ r), one_mul] at h₁
  calc
    _ ≤ A * (3 * Real.log r)^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hlog _) (by linarith)
    _ ≤ _ := by simpa [mul_pow, ← mul_assoc] using h₁

private theorem natLog_linear (r : ℕ) (hr : 0 < r) :
    (Nat.log 2 r : ℝ) ≤ Real.log r / Real.log 2 := by
  rw [le_div_iff₀ (by positivity)]
  have hle : (2:ℝ)^Nat.log 2 r ≤ r := by exact_mod_cast (Nat.pow_log_le_self 2 hr.ne')
  have h := Real.log_le_log (show 0 < (2:ℝ)^Nat.log 2 r by positivity) hle
  rwa [Real.log_pow] at h

private theorem eventually_exp_beats_poly (A : ℝ) (k : ℕ) :
    ∀ᶠ r : ℕ in atTop, A * (r:ℝ)^k ≤ (2:ℝ)^r := by
  have h := (isLittleO_pow_exp_pos_mul_atTop k (b := Real.log 2) (by positivity))
    |>.const_mul_left A
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (h.bound (show (0:ℝ)<1 by norm_num))] with r hr
  have hp : exp (Real.log 2 * r) = (2:ℝ)^r := by
    rw [← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast]
  change ‖A * (r:ℝ)^k‖ ≤ 1 * ‖exp (Real.log 2 * r)‖ at hr
  exact (le_norm_self _).trans (by simpa [Real.norm_of_nonneg (exp_pos _).le, hp] using hr)

set_option maxHeartbeats 800000 in
private theorem uniform_pair_bound (M : ℕ) (hM : 0 < M) :
    ∀ᶠ r : ℕ in atTop, ∀ (a b Y : ℕ), 0 < 2*a*b*(max a b-min a b) →
      2*a*b*(max a b-min a b) ≤ 2^(6*(r+1)^8) →
      2^(4*r^7) ≤ M*Y →
      (primePairCount a b Y (2^(r^6)) : ℝ) ≤ 3*(Y:ℝ)/(r:ℝ)^11 := by
  obtain ⟨C, hC, hsum⟩ := sum_recip_primes_dyadic
  obtain ⟨c, hc⟩ := exists_nat_ge (4*C)
  let A := exp (4*C+24) * (32 + 32 / Real.log 2)^c / (Real.log 2)^2
  filter_upwards [eventually_ge_atTop (2:ℕ), eventually_log_powers_le A c,
    eventually_exp_beats_poly (exp (4*C)) (6*c+11),
    eventually_exp_beats_poly M 11] with r hr hmain htail herr a b Y hD hW hY
  let D := 2*a*b*(max a b-min a b)
  let j := 16*(Nat.log 2 (r+1)+1)
  let z := 2^(r^6)
  let y := (Y:ℝ)
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < (r:ℝ) := by positivity
  have hz : 1 < z := Nat.one_lt_pow ((Nat.pow_pos (by omega : 0 < r)).ne') (by decide)
  have hj : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by dsimp [j]; omega)
  have hlogz : Real.log z = (r:ℝ)^6 * Real.log 2 := by
    dsimp [z]
    push_cast
    rw [Real.log_pow, Nat.cast_pow]
  have hW' : ((6*(r+1)^8 : ℕ) : ℝ) / (2:ℝ)^j ≤ 6 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h : ((r:ℝ)+1)^16 ≤ (2:ℝ)^j := by
      have H := (Nat.lt_pow_succ_log_self (b := 2) (by decide) (r+1)).le
      have hjj : j=(Nat.log 2 (r+1)+1)*16 := by dsimp [j]; omega
      have hnat : (r+1)^16 ≤ 2^j := by
        rw [hjj,pow_mul]
        exact Nat.pow_le_pow_left H _
      exact_mod_cast hnat
    push_cast
    have H : ((r:ℝ)+1)^8 ≤ ((r:ℝ)+1)^16 := pow_le_pow_right₀ (by linarith) (by decide)
    exact mul_le_mul_of_nonneg_left (H.trans h) (by norm_num)
  have hdisc : (∑ p ∈ D.primeFactors, (p:ℝ)⁻¹) ≤ C*(1+Real.log j)+6 :=
    (recip_primeFactors_le hsum hD hW j).trans (_root_.add_le_add
      (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) hC.le) hW')
  have jupper : (j:ℝ) ≤ (32 + 32/Real.log 2) * (1+Real.log (r+1)) := by
    have e := natLog_linear (r+1) (by omega)
    change ((16*(Nat.log 2 (r+1)+1):ℕ):ℝ) ≤ (_:ℝ)
    push_cast at e ⊢
    have h₀ : 0 ≤ Real.log ((r:ℝ)+1) := Real.log_nonneg (by linarith)
    have h₁ : 0 < Real.log 2 := by positivity
    field_simp at e ⊢
    nlinarith
  have hm₀ : exp (4 * ∑ p ∈ D.primeFactors, (p:ℝ)⁻¹) ≤
      exp (4*C+24) * ((32+32/Real.log 2) * (1+Real.log (r+1)))^c := by
    refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdisc (by norm_num))).trans ?_
    rw [show 4*(C*(1+Real.log j)+6) = 4*C+24 + Real.log j*(4*C) by ring,
      Real.exp_add, ← Real.rpow_def_of_pos (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le hj hc).trans
      (Real.rpow_le_rpow (by positivity) jupper (by positivity))
  have hmB : (∏ p ∈ sieveGood a b z, (1-(2:ℝ)/p)) ≤ (r:ℝ)⁻¹^11 := by
    refine (main_product_bound a b z hz hD).trans ?_
    rw [hlogz, mul_pow, ← pow_mul]
    have h := div_le_div_of_nonneg_right hm₀ (by positivity : 0 ≤ (r:ℝ)^12 * (Real.log 2)^2)
    refine h.trans ?_
    let U := exp (4*C+24) * ((32+32/Real.log 2) * (1+Real.log (r+1)))^c
    have H : U/(Real.log 2)^2 ≤ (r:ℝ) := by
      dsimp [U, A] at *
      rw [mul_pow]
      rw [div_mul_eq_mul_div, mul_assoc] at hmain
      exact hmain
    calc
      _ = (U/(Real.log 2)^2)/(r:ℝ)^12 := by
        rw [div_div, mul_comm ((r:ℝ)^12)]
      _ ≤ (r:ℝ)/(r:ℝ)^12 := div_le_div_of_nonneg_right H (by positivity)
      _ = _ := by
        rw [inv_pow, inv_eq_one_div]
        rw [pow_succ (r:ℝ) 11]
        field_simp
  have ht₀ : (∏ p ∈ sieveGood a b z, (1+2*(2:ℝ)/p)) ≤
      exp (4*C) * (r:ℝ)^(6*c) := by
    calc
      _ ≤ exp (∑ p ∈ sieveGood a b z, 4*(p:ℝ)⁻¹) := by
        simp_rw [show ∀ p:ℕ, (1:ℝ)+2*(2:ℝ)/p = 1+4*(p:ℝ)⁻¹ by
          intro p
          rw [div_eq_mul_inv]
          ring]
        exact (Real.prod_one_add_le_exp_sum (sieveGood a b z)
            (f := fun p => 4*(p:ℝ)⁻¹) fun _ => by positivity)
      _ ≤ exp (4*C*(1+Real.log ((r:ℝ)^6))) := by
        rw [← mul_sum]
        apply exp_le_exp.mpr
        have hu : sieveGood a b z ⊆ z.primesBelow := filter_subset _ _
        have h : (∑ p ∈ sieveGood a b z, (p:ℝ)⁻¹) ≤ C*(harmonic (r^6):ℝ) :=
          (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)).trans (hsum (r^6))
        have h' := harmonic_le_one_add_log (r^6)
        push_cast at h'
        exact (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left h' hC.le))
          (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)
      _ ≤ _ := by
        rw [show 4*C*(1+Real.log ((r:ℝ)^6)) = 4*C + Real.log ((r:ℝ)^6)*(4*C) by ring,
          exp_add, ← Real.rpow_def_of_pos (by positivity), pow_mul, ← Real.rpow_natCast ((r:ℝ)^6)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by linarith)) hc) (by positivity)
  have htB : (2:ℝ)⁻¹^(2*r) * (∏ p ∈ sieveGood a b z, (1+2*(2:ℝ)/p)) ≤ (r:ℝ)⁻¹^11 := by
    refine (mul_le_mul_of_nonneg_left ht₀ (by positivity)).trans ?_
    rw [inv_pow, inv_mul_eq_div, inv_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_assoc, ← pow_add]
    have h : r ≤ 2*r := by omega
    simpa only [one_mul] using
      htail.trans (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) h)
  have heB : (2*(r:ℝ)+1) * (2*(z:ℝ))^(2*r) ≤ y * (r:ℝ)⁻¹^11 := by
    have hbound : (2*(r:ℝ)+1) * (2*(z:ℝ))^(2*r) ≤ (2:ℝ)^(3*r^7) := by
      have hsmall : (2*r+1:ℕ) ≤ 2^(r+1) := by
        have h1 : r+1 ≤ 2^r := Nat.lt_two_pow_self
        rw [pow_succ]
        omega
      have he : (r+1)+(r^6+1)*(2*r) ≤ 3*r^7 := by
        have hh : 2 ≤ r^5 := (show 2 ≤ r from hr).trans (Nat.le_self_pow (by decide) r)
        have hf : r^2*2 ≤ r^7 := by
          rw [show r^7 = r^2 * r^5 by rw [← pow_add]]
          exact Nat.mul_le_mul_left _ hh
        have hr2 : r*r ≥ 2*r := Nat.mul_le_mul_right r hr
        have hr3 : 2*(r*r) ≥ 3*r+1 := by nlinarith only [hr, hr2]
        rw [show r^7 = r^6*r by rw [← pow_succ]] at hf ⊢
        nlinarith only [hf,hr3]
      exact_mod_cast (show (2*r+1)*(2*z)^(2*r) ≤ 2^(3*r^7) from
        (Nat.mul_le_mul_right _ hsmall).trans (by
          dsimp [z]
          rw [← pow_succ', ← pow_mul, ← pow_add]
          exact Nat.pow_le_pow_right (by decide) he))
    refine hbound.trans ?_
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hYY : (2:ℝ)^(4*r^7) ≤ (M:ℝ)*y := by dsimp [y]; exact_mod_cast hY
    have hr7 : r ≤ r^7 := Nat.le_self_pow (by decide) r
    have H := herr.trans (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hr7)
    have heq : (2:ℝ)^(4*r^7) = (2:ℝ)^(3*r^7) * (2:ℝ)^(r^7) := by
      rw [← pow_add]; congr 1 <;> omega
    rw [← mul_le_mul_iff_right₀ (show (0:ℝ)<M by exact_mod_cast hM)]
    calc
      _ = (2:ℝ)^(3*r^7) * ((M:ℝ)*(r:ℝ)^11) := by ring
      _ ≤ (2:ℝ)^(4*r^7) := by rw [heq]; gcongr
      _ ≤ _ := by simpa [mul_comm] using hYY
  refine (primePairCount_bound a b Y z r hz.le).trans ?_
  rw [div_eq_mul_inv, ← inv_pow]
  dsimp [y] at heB
  linarith only [heB, mul_le_mul_of_nonneg_left (_root_.add_le_add hmB htB) (Nat.cast_nonneg Y)]

end A350085H2

namespace A350085H2

open Finset Real Filter
open scoped BigOperators Asymptotics

private theorem cover_card_le_sum {α β : Type*} (S : Finset α) (T : Finset β)
    (F : β → Finset α) (h : ∀ p ∈ S, ∃ a ∈ T, p ∈ F a) :
    S.card ≤ ∑ a ∈ T, (F a).card := by
  classical
  exact (card_le_card (show S ⊆ T.biUnion F from fun p hp => mem_biUnion.mpr (h p hp))).trans
    (card_biUnion_le)

private def divisibleShift (m X d : ℕ) : Finset ℕ :=
  (range X).filter fun p => d ∣ m*(p-1) ∧ 1 ≤ p

private theorem divisibleShift_card_le (m X d : ℕ) (hm : 0 < m) (hd : 0 < d)
    (hX : d ≤ m*X) :
    ((divisibleShift m X d).card : ℝ) ≤ 2*(m*X:ℕ)/(d:ℝ) := by
  let f := fun p : ℕ => m*(p-1)/d
  have hmap : ∀ p ∈ divisibleShift m X d, f p ∈ range (m*X/d+1) := by
    intro p hp
    have h := mem_range.mp (mem_filter.mp hp).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.mul_le_mul_left m (by omega))))
  have hinj : Set.InjOn f (divisibleShift m X d) := by
    intro a ha b hb he
    rcases (mem_filter.mp ha).2 with ⟨ha', ha₁⟩
    rcases (mem_filter.mp hb).2 with ⟨hb', hb₁⟩
    have e := congrArg (· * d) he
    change (m*(a-1)/d)*d = (m*(b-1)/d)*d at e
    rw [Nat.div_mul_cancel ha', Nat.div_mul_cancel hb'] at e
    have he := Nat.eq_of_mul_eq_mul_left hm e
    omega
  have H := card_le_card_of_injOn f hmap hinj
  simp only [card_range] at H
  have H₁ : ((m*X/d:ℕ):ℝ) ≤ (m*X:ℕ)/(d:ℝ) := Nat.cast_div_le
  have H₂ : (1:ℝ) ≤ (m*X:ℕ)/(d:ℝ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa using (show (d:ℝ) ≤ (m*X:ℕ) by exact_mod_cast hX)
  have H₃ : ((divisibleShift m X d).card:ℝ) ≤ ((m*X/d:ℕ):ℝ)+1 := by exact_mod_cast H
  rw [mul_div_assoc]
  linarith

private def largePowerValues (U B : ℕ) : Finset ℕ :=
  (((U+2).primesBelow ×ˢ Icc 2 (U+1)).image fun qe => (qe.1^qe.2).totient).filter
    fun d => B < d ∧ d ≤ U

set_option maxHeartbeats 500000 in
private theorem largePowerValues_sum_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ (U J : ℕ), 0 < J →
      (∑ d ∈ largePowerValues U (J^4), (d:ℝ)⁻¹) ≤ A/(J:ℝ) := by
  let b : ℝ := (2:ℝ)^(-(3/4):ℝ)
  have hb₀ : 0 ≤ b := by dsimp [b]; positivity
  have hb₁ : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hs : Summable fun p : ℕ => (1:ℝ)/(p:ℝ)^(3/2:ℝ) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  let A := 2 * (∑' p : ℕ, (1:ℝ)/(p:ℝ)^(3/2:ℝ)) * (1-b)⁻¹
  refine ⟨A, ?_, fun U J hJ => ?_⟩
  · have h := hs.le_tsum (1:ℕ) (fun _ _ => by positivity)
    simp [one_div] at h
    dsimp [A]
    simp only [one_div]
    exact mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le h)) (inv_pos.mpr (sub_pos.mpr hb₁))
  let S := (U+2).primesBelow
  let T := S ×ˢ Icc 2 (U+1)
  let f := fun qe : ℕ × ℕ => (qe.1 ^ qe.2).totient
  let v : ℕ → ℝ := fun d => if J^4 < d ∧ d ≤ U then (d:ℝ)⁻¹ else 0
  unfold largePowerValues
  rw [sum_filter]
  refine (sum_image_le_of_nonneg (s := T) (f := v) (g := f) (fun _ _ => by dsimp [v]; split_ifs <;> positivity)).trans ?_
  have hz : (0:ℝ) < J := by exact_mod_cast hJ
  calc
    _ ≤ ∑ qe ∈ T, 2 / (J:ℝ) * ((1:ℝ)/(qe.1:ℝ)^(3/2:ℝ) * b^(qe.2-2)) := by
      apply sum_le_sum
      rintro ⟨q,e⟩ hqe
      obtain ⟨hq, he⟩ := mem_product.mp hqe
      have hqP := (Nat.mem_primesBelow.mp hq).2
      have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hqP.two_le
      have he2 := (mem_Icc.mp he).1
      have hd : 0 < f (q,e) := Nat.totient_pos.mpr (by positivity [hqP.pos])
      have hd' : (0:ℝ) < f (q,e) := by exact_mod_cast hd
      dsimp [v]
      split_ifs with h
      · have hD : (J:ℝ) ≤ (f (q,e):ℝ)^(1/4:ℝ) := by
          have H : ((J:ℝ)^4) ≤ f (q,e) := by exact_mod_cast h.1.le
          have h' := Real.rpow_le_rpow (by positivity) H (show (0:ℝ)≤1/4 by norm_num)
          rwa [← Real.rpow_natCast, ← Real.rpow_mul hz.le, Nat.cast_ofNat, show (4:ℝ)*(1/4)=1 by norm_num,
            Real.rpow_one] at h'
        have hqpow : (q:ℝ)^e / 2 ≤ f (q,e) := by
          have hq' := hqP.one_lt
          change _ ≤ (((q^e).totient : ℕ):ℝ)
          rw [Nat.totient_prime_pow hqP (by omega), Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq'.le,
            Nat.cast_one]
          conv_lhs => rw [show e=e-1+1 by omega, pow_succ]
          ring_nf
          nlinarith [mul_nonneg (show (0:ℝ) ≤ (q:ℝ)^(e-1) by positivity)
            (show (0:ℝ) ≤ (q:ℝ)-2 by linarith)]
        have hl : ((f (q,e):ℝ) ^ (3/4:ℝ))⁻¹ ≤ 2 * (((q:ℝ)^e)^(3/4:ℝ))⁻¹ := by
          have hE : (((q:ℝ)^e)/2)^(3/4:ℝ) ≤ ((f (q,e):ℝ)^(3/4:ℝ)) :=
            Real.rpow_le_rpow (by positivity) hqpow (by norm_num)
          have hE' := inv_anti₀ (by positivity : 0 < (((q:ℝ)^e)/2)^(3/4:ℝ)) hE
          rw [Real.div_rpow (by positivity) (by norm_num), inv_div] at hE'
          have h₂ : (2:ℝ)^(3/4:ℝ) ≤ 2 := by
            have h := Real.rpow_le_rpow_of_exponent_le
              (show (1:ℝ) ≤ 2 by norm_num) (show (3/4:ℝ) ≤ 1 by norm_num)
            simpa only [Real.rpow_one] using h
          exact hE'.trans (by rw [div_eq_mul_inv]; gcongr)
        have hh : (((q:ℝ)^e)^(3/4:ℝ))⁻¹ ≤ (1 / (q:ℝ)^(3/2:ℝ)) * b^(e-2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
          rw [show -((e:ℝ)*(3/4)) = -(3/2) + -(3/4)*((e-2:ℕ):ℝ) by
            rw [Nat.cast_sub he2]
            push_cast
            ring]
          have hqpos : (0:ℝ) < q := by linarith
          have hh := Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<2 by norm_num) hq2
            (show -(3/4:ℝ) ≤ 0 by norm_num)
          have hPow := pow_le_pow_left₀ (Real.rpow_nonneg hqpos.le _) hh (e-2)
          rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le] at hPow
          rw [Real.rpow_add hqpos, Real.rpow_neg hqpos.le, one_div]
          exact mul_le_mul_of_nonneg_left hPow (by positivity)
        calc
          _ = (((f (q,e):ℝ)^(1/4:ℝ))⁻¹) * (((f (q,e):ℝ)^(3/4:ℝ))⁻¹) := by
            rw [← mul_inv, ← Real.rpow_add hd', show (1/4:ℝ)+3/4=1 by norm_num, Real.rpow_one]
          _ ≤ (J:ℝ)⁻¹ * (2 * ((1 / (q:ℝ)^(3/2:ℝ))*b^(e-2))) :=
            mul_le_mul (inv_anti₀ hz hD) (hl.trans (by gcongr)) (by positivity) (by positivity)
          _ = _ := by ring
      · positivity
    _ ≤ _ := by
      dsimp [T, A]
      rw [sum_product]
      simp only [Prod.fst,Prod.snd]
      have he : (∑ k ∈ Icc 2 (U+1), b^(k-2)) ≤ (1-b)⁻¹ := by
        have heq : (∑ k ∈ Icc 2 (U+1), b^(k-2)) = ∑ k ∈ range U, b^k := by
          refine sum_bij (fun k _ => k-2) ?_ ?_ ?_ (by simp)
          · intro k hk
            have := mem_Icc.mp hk
            exact mem_range.mpr (by omega)
          · intro k hk l hl h
            have := mem_Icc.mp hk
            have := mem_Icc.mp hl
            omega
          · intro k hk
            have := mem_range.mp hk
            exact ⟨k+2, by simp only [mem_Icc]; omega, by omega⟩
        rw [heq, ← tsum_geometric_of_lt_one hb₀ hb₁]
        exact (summable_geometric_of_lt_one hb₀ hb₁).sum_le_tsum _ (fun _ _ => by positivity)
      simp_rw [← mul_assoc, ← mul_sum]
      have hqs := hs.sum_le_tsum S (fun _ _ => by positivity)
      calc
        _ ≤ ∑ p ∈ S, (2 / (J:ℝ) * (1 / (p:ℝ)^(3/2:ℝ))) * (1-b)⁻¹ := by
          apply sum_le_sum
          intro p hp
          nlinarith [mul_le_mul_of_nonneg_left he (show
            0 ≤ 2 / (J:ℝ) * (1 / (p:ℝ)^(3/2:ℝ)) by positivity)]
        _ = (2 / (J:ℝ)) * (∑ p ∈ S, 1 / (p:ℝ)^(3/2:ℝ)) * (1-b)⁻¹ := by
          simp only [← sum_mul, ← mul_sum]
        _ ≤ _ := by
          have hf := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqs (by positivity :
            0 ≤ 2/(J:ℝ))) (by positivity : 0 ≤ (1-b)⁻¹)
          exact hf.trans_eq (by ring)

end A350085H2

namespace A350085H2

open Finset Filter Real OMA.S_oeis_a350085
open scoped BigOperators

private def shell (N : ℕ) : Finset ℕ :=
  (Ico (2^N) (2^(N+1))).filter fun p => p.Prime ∧ p % 4 = 3

set_option maxHeartbeats 500000 in
-- In a dyadic interval either a large repeated prime contributes, or a large prime of exponent one gives a pair of linear forms.
private theorem countShell {m : ℕ} (hm : 0 < m) (hmn : ¬ IsTotient m)
    (hall : ∀ p : ℕ, p.Prime → p % 4 = 3 → IsTotient (m*(p-1))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ N, r^8 ≤ N → N < (r+1)^8 →
      ((shell N).card:ℝ) ≤ C*(2:ℝ)^(N+1)/(r:ℝ)^10 := by
  let L := m.factorization 2+2
  obtain ⟨A, hA, hsumPower⟩ := largePowerValues_sum_bound
  obtain ⟨D, hD, hsum⟩ := sum_recip_primes_dyadic
  let F := 1 + 4*D*(1+Real.log (m+3:ℝ) + 8)
  refine ⟨2*m*A+6*m, by positivity, ?_⟩
  filter_upwards [uniform_pair_bound m hm, eventually_exp_beats_poly 1 10,
    eventually_log_powers_le (F^L) L, eventually_ge_atTop (m+4*L+3)] with r hsieve hpower hlog
    hr N hrN hNr
  have hr₁ : 2 ≤ r := by omega
  have hr' : (0:ℝ) < r := by positivity
  let X := 2^(N+1)
  let U := m*X
  let J := 2^(r^7)
  let B := J^4
  let z := 2^(r^6)
  let V := largePowerValues U B
  let T := (products (compSet U) L).filter (fun d => 0 < d ∧ d ≤ U ∧ d ≠ m ∧
    B ≤ m*(U/d+1))
  have hB : B = 2^(4*r^7) := by dsimp [B,J]; rw [← pow_mul, Nat.mul_comm]
  have hBz : z ≤ B := by
    rw [hB]
    apply Nat.pow_le_pow_right (by decide)
    apply (Nat.pow_le_pow_right (n := r) (by omega) (show 6≤7 by decide)).trans
    omega
  have hBN : B^L ≤ 2^(N-1) := by
    rw [hB, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have h : 4*L < r := by omega
    have hh := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by omega : 0<r) (n := 7))
    rw [← pow_succ'] at hh
    have h' : 4*r^7*L < r^8 := by simpa [mul_right_comm] using hh
    omega
  have hU : U ≤ 2^(2*(r+1)^8-1) := by
    have hm₂ : m ≤ 2^(r^8) := by
      exact (show m ≤ r by omega).trans ((Nat.le_self_pow (by decide) r).trans (Nat.lt_two_pow_self (n := r^8)).le)
    have hb : r^8 + 1 ≤ (r+1)^8 :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self r) (by decide)
    refine (Nat.mul_le_mul_right X hm₂).trans ?_
    dsimp [X]
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let Pairs (d : ℕ) : Finset ℕ :=
    let a := d/(d.gcd m)
    let b := m/(d.gcd m)
    ((range (U/d+1)).filter fun t =>
      z ≤ a*t+1 ∧ z ≤ b*t+1 ∧ (a*t+1).Prime ∧ (b*t+1).Prime).image fun t => a*t+1
  have hcover : (shell N).card ≤
      ∑ d ∈ V, (divisibleShift m X d).card + ∑ d ∈ T, (Pairs d).card := by
    classical
    have h : shell N ⊆ (V.biUnion (divisibleShift m X)) ∪ (T.biUnion Pairs) := by
      intro p hp
      obtain ⟨hh,hpp,hp₃⟩ := mem_filter.mp hp
      obtain ⟨hp₁,hp₂⟩ := mem_Ico.mp hh
      obtain ⟨x,hx⟩ := hall p hpp hp₃
      have hbig : B^L < m*(p-1) := by
        refine hBN.trans_lt ?_
        have hNr' : 2 ≤ N := by
          exact (show 2 ≤ r from hr₁).trans ((Nat.le_self_pow (by decide) r).trans hrN)
        have he : 2^N = 2^(N-1)*2 := by
          conv_lhs => rw [show N=N-1+1 by omega, pow_succ]
        have hh : 2^(N-1) ≥ 2 :=
          (Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ N-1 by omega))
        exact (show 2^(N-1) < p-1 by omega).trans_le (Nat.le_mul_of_pos_left _ hm)
      obtain ⟨q,e,y,hq,he,hy,hyL,hlarge,hprod⟩ :=
        split_shifted_preimage hm hp₃ (Nat.pow_pos (Nat.pow_pos (by decide))) hx hbig
      have hmpp : 0 < m*(p-1) := by exact Nat.mul_pos hm (by omega)
      have hU' : m*(p-1) ≤ U := Nat.mul_le_mul_left m (by dsimp [X]; omega)
      by_cases hE : e=1
      · subst e
        simp only [pow_one, Nat.totient_prime hq] at hlarge hprod
        let d := y.totient
        have hd : 0 < d := Nat.totient_pos.mpr hy
        have hdM : d ≠ m := fun e => hmn ⟨y,e⟩
        have hdU : d ≤ U := (Nat.le_mul_of_pos_right d (by have := hq.two_le; omega)).trans
          (hprod.trans_le hU')
        have hyB : B ≤ m*(U/d+1) := by
          have hdiv : q-1 ≤ U/d := (Nat.le_div_iff_mul_le hd).mpr
            (by simpa [mul_comm] using hprod.trans_le hU')
          exact (hlarge.le.trans hdiv).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hm))
        have hdT : d ∈ T := mem_filter.mpr ⟨totient_mem_products hy hdU hyL, hd, hdU, hdM, hyB⟩
        apply mem_union_right
        apply mem_biUnion.mpr
        refine ⟨d,hdT,?_⟩
        let g := d.gcd m
        let a := d/g
        let b := m/g
        have hg : 0 < g := Nat.gcd_pos_of_pos_left m hd
        have hgd : a*g=d := Nat.div_mul_cancel (Nat.gcd_dvd_left d m)
        have hgm : b*g=m := Nat.div_mul_cancel (Nat.gcd_dvd_right d m)
        have hc : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
        have hEq : a*(q-1)=b*(p-1) := by
          apply Nat.eq_of_mul_eq_mul_right hg
          calc
            _ = d*(q-1) := by rw [mul_right_comm, hgd]
            _ = _ := by simpa [← hgm, mul_right_comm] using hprod
        have hdiv : a ∣ p-1 := hc.dvd_of_dvd_mul_left ⟨q-1,hEq.symm⟩
        let t := (p-1)/a
        have ht : a*t=p-1 := by rw [mul_comm]; exact Nat.div_mul_cancel hdiv
        have ha : 0 < a := Nat.div_pos (Nat.gcd_le_left m hd) hg
        have hqt : b*t=q-1 := by
          apply Nat.eq_of_mul_eq_mul_left ha
          rw [mul_left_comm, ht, ← hEq]
        have htR : t ∈ range (U/d+1) := by
          apply mem_range.mpr
          apply Nat.lt_succ_of_le
          apply (Nat.le_div_iff_mul_le hd).mpr
          calc
            t*d = (p-1)*g := by rw [← hgd, ← mul_assoc, mul_comm t a, ht]
            _ ≤ U := by
              dsimp [U]
              rw [mul_comm m]
              exact Nat.mul_le_mul (by omega) (Nat.gcd_le_right d hm)
        have hp' : a*t+1=p := by rw [ht]; omega
        have hq' : b*t+1=q := by rw [hqt]; have := hq.two_le; omega
        exact mem_image.mpr ⟨t,mem_filter.mpr ⟨htR,
          by rw [hp',hq']; exact ⟨hBz.trans (by
              have : B ≤ 2^N := (Nat.le_self_pow (by dsimp [L]; omega) B).trans
                (hBN.trans (Nat.pow_le_pow_right (by decide) (by omega)))
              exact this.trans hp₁), hBz.trans (hlarge.le.trans (Nat.sub_le _ _)), hpp,hq⟩⟩,hp'⟩
      · let d := (q^e).totient
        have hd : 0 < d := Nat.totient_pos.mpr (Nat.pow_pos hq.pos)
        have hdU : d ≤ U := (Nat.le_mul_of_pos_left d (Nat.totient_pos.mpr hy)).trans
          (hprod.trans_le hU')
        have hf : d = q^(e-1)*(q-1) := Nat.totient_prime_pow hq he
        have hA : q-1 ≤ d := by rw [hf]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hq.pos)
        have hE' : e ≤ U+1 := by
          have h (j : ℕ) : j+1 ≤ q^j := by
            induction j with
            | zero => simp
            | succ j ih =>
              rw [pow_succ]
              nlinarith [Nat.mul_le_mul ih hq.two_le]
          have h' := h (e-1)
          have h'' : q^(e-1) ≤ d := by
            rw [hf]
            exact Nat.le_mul_of_pos_right _ (by have := hq.two_le; omega)
          omega
        have hdV : d ∈ V := mem_filter.mpr
          ⟨mem_image.mpr ⟨(q,e), mem_product.mpr ⟨Nat.mem_primesBelow.mpr ⟨by omega, hq⟩,
            mem_Icc.mpr ⟨by omega, hE'⟩⟩, rfl⟩, hlarge,hdU⟩
        exact mem_union_left _ (mem_biUnion.mpr ⟨d,hdV,
          mem_filter.mpr ⟨mem_range.mpr hp₂, ⟨y.totient, by simpa only [d, mul_comm (y.totient)] using hprod.symm⟩, by omega⟩⟩)
    exact (card_le_card h).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_biUnion_le card_biUnion_le))
  have hV : (∑ d ∈ V, ((divisibleShift m X d).card:ℝ)) ≤ 2*(m:ℝ)*X*A/(r:ℝ)^10 := by
    have hJ : (r:ℝ)^10 ≤ J := by
      have h := pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) (Nat.le_self_pow (by decide) r : r≤r^7)
      exact (by simpa using hpower : (r:ℝ)^10 ≤ (2:ℝ)^r).trans (by exact_mod_cast h)
    calc
      _ ≤ 2*(U:ℝ)*∑ d ∈ V, (d:ℝ)⁻¹ := by
        rw [mul_sum]
        apply sum_le_sum
        intro d hd
        have h := (mem_filter.mp hd).2
        simpa only [div_eq_mul_inv] using divisibleShift_card_le m X d hm (by omega) h.2
      _ ≤ 2*(U:ℝ)*(A/(J:ℝ)) :=
        mul_le_mul_of_nonneg_left (hsumPower U J (by positivity [J])) (by positivity)
      _ ≤ _ := by
        have hq := div_le_div_of_nonneg_left hA.le (by positivity : (0:ℝ)<(r:ℝ)^10) hJ
        have HH := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2*(U:ℝ) by positivity)
        simpa only [U,Nat.cast_mul, ← mul_assoc, mul_div_assoc] using HH
  have hTSum : (∑ d ∈ T, (d:ℝ)⁻¹) ≤ r := by
    have hU2 : U+2 ≤ 2^(N+m+3) := by
      have hN := (Nat.lt_two_pow_self (n := N+1)).le
      have ha : m ≤ 2^m := Nat.lt_two_pow_self.le
      dsimp [U,X]
      have he : 2^(N+m+3) = (2^m*2^(N+1))*4 := by
        rw [show N+m+3 = m+(N+1)+2 by omega, pow_add, pow_add 2 m (N+1)]
        rfl
      rw [he]
      have HH := Nat.mul_le_mul_right (2^(N+1)) ha
      have hpos : 1 ≤ 2^m*2^(N+1) := Nat.mul_pos (by positivity) (by positivity)
      change m*2^(N+1)+2 ≤ (2^m*2^(N+1))*4
      omega
    have h := sum_le_sum_of_subset_of_nonneg (Nat.primesBelow_mono hU2)
      (f := fun p : ℕ => (p:ℝ)⁻¹) (fun _ _ _ => by positivity)
    have he : Real.log (N+m+3:ℝ) ≤ Real.log (m+3:ℝ)+8*Real.log (r+1) := by
      have hh : (N+m+3:ℝ) ≤ (m+3:ℝ)*(r+1)^8 := by
        have h : (N:ℝ) < ((r:ℝ)+1)^8 := by exact_mod_cast hNr
        have H : 2 ≤ ((r:ℝ)+1)^8 := (show (2:ℝ) ≤ (r:ℝ)+1 by
          have hr : (2:ℝ) ≤ r := by exact_mod_cast hr₁
          linarith).trans (le_self_pow₀ (by linarith) (by norm_num))
        have HH := mul_le_mul_of_nonneg_left H (show 0 ≤ (m:ℝ)+2 by positivity)
        nlinarith only [h,HH,show (0:ℝ) ≤ m by positivity]
      simpa [Real.log_mul (by positivity : (m+3:ℝ) ≠ 0)
        (by positivity : (((r:ℝ)+1)^8) ≠ 0), Real.log_pow] using
          Real.log_le_log (show 0 < (N+m+3:ℝ) by positivity) hh
    have H : (∑ p ∈ (U+2).primesBelow, (p:ℝ)⁻¹) ≤
      D*(1+Real.log (m+3:ℝ)+8*Real.log (r+1)) :=
      h.trans ((hsum _).trans (mul_le_mul_of_nonneg_left
        ((harmonic_le_one_add_log _).trans (by push_cast; linarith)) hD.le))
    calc
      _ ≤ (∑ d ∈ compSet U, (d:ℝ)⁻¹)^L :=
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
          (sum_products_recip _ _)
      _ ≤ (F*(1+Real.log (r+1)))^L := by
        apply pow_le_pow_left₀ (by positivity) _ _
        have hg := compSet_sum_recip U
        dsimp [F]
        have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
        have h₁ : 0 ≤ Real.log (m+3:ℝ) := Real.log_nonneg (by linarith only [hm0])
        have h₂ : 0 ≤ Real.log (r+1:ℝ) := Real.log_nonneg (by linarith)
        nlinarith [mul_nonneg hD.le (mul_nonneg h₁ h₂)]
      _ ≤ _ := by simpa only [mul_pow] using hlog
  have hP : (∑ d ∈ T, ((Pairs d).card:ℝ)) ≤ 6*(m:ℝ)*X/(r:ℝ)^10 := by
    calc
      _ ≤ ∑ d ∈ T, (6*(U:ℝ)/(r:ℝ)^11)*(d:ℝ)⁻¹ := by
        apply sum_le_sum
        intro d hd
        obtain ⟨_, hd₁,hdU,hdm,hyB⟩ := mem_filter.mp hd
        let a := d/(d.gcd m)
        let b := m/(d.gcd m)
        have ha : 0 < a := Nat.div_pos (Nat.gcd_le_left m hd₁) (Nat.gcd_pos_of_pos_left m hd₁)
        have hb : 0 < b := Nat.div_pos (Nat.gcd_le_right d hm) (Nat.gcd_pos_of_pos_left m hd₁)
        have hab : a ≠ b := by
          intro h
          have eq := congrArg (· * d.gcd m) h
          exact hdm (by simpa [a,b,Nat.div_mul_cancel (Nat.gcd_dvd_left d m),
            Nat.div_mul_cancel (Nat.gcd_dvd_right d m)] using eq)
        have hw : 0 < 2*a*b*(max a b-min a b) := by
          have : min a b < max a b := by omega
          exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ha) hb) (by omega)
        have h₁ : a ≤ U := (Nat.div_le_self _ _).trans hdU
        have h₂ : b ≤ U := (Nat.div_le_self _ _).trans (Nat.le_mul_of_pos_right m (show 0 < X from Nat.pow_pos (by decide)))
        have h₃ : max a b-min a b ≤ U := le_trans (Nat.sub_le _ _) (max_le h₁ h₂)
        have hbound : 2*a*b*(max a b-min a b) ≤ 2^(6*(r+1)^8) := by
          have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2
            (h₁.trans hU)) (h₂.trans hU)) (h₃.trans hU)
          simp only [← pow_succ', ← pow_add] at h
          exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
        have H := hsieve a b (U/d+1) hw hbound (hB ▸ hyB)
        have hcard : (Pairs d).card ≤ primePairCount a b (U/d+1) z := card_image_le
        refine ((Nat.cast_le.mpr hcard).trans H).trans ?_
        have H₁ : ((U/d+1:ℕ):ℝ) ≤ 2*(U:ℝ)/(d:ℝ) := by
          have hupper : ((U/d:ℕ):ℝ) ≤ (U:ℝ)/(d:ℝ) := Nat.cast_div_le
          have hlow : (1:ℝ) ≤ (U:ℝ)/(d:ℝ) :=
            (le_div_iff₀ (by positivity)).mpr (by simpa using (show (d:ℝ) ≤ U by exact_mod_cast hdU))
          push_cast
          rw [mul_div_assoc]
          linarith
        rw [show 6*(U:ℝ)/(r:ℝ)^11*(d:ℝ)⁻¹ = 3*(2*(U:ℝ)/(d:ℝ))/(r:ℝ)^11 by ring]
        gcongr
      _ ≤ _ := by
        rw [← mul_sum]
        refine (mul_le_mul_of_nonneg_left hTSum (by positivity)).trans ?_
        dsimp [U]
        push_cast
        rw [pow_succ]
        have hne : (r:ℝ) ≠ 0 := hr'.ne'
        field_simp
        exact le_rfl
  have hc : ((shell N).card:ℝ) ≤ _ := (Nat.cast_le.mpr hcover)
  push_cast at hc
  dsimp [X] at hV hP
  push_cast at hV hP
  exact hc.trans ((_root_.add_le_add hV hP).trans_eq (by ring))

end A350085H2

namespace A350085H2

open Finset Filter Real OMA.S_oeis_a350085
open scoped BigOperators Topology

private noncomputable def recipPrime3 (n : ℕ) : ℝ :=
  if n.Prime ∧ n % 4 = 3 then (n:ℝ)⁻¹ else 0

private theorem recipPrime3_nonneg (n : ℕ) : 0 ≤ recipPrime3 n := by
  unfold recipPrime3
  split_ifs <;> positivity

open ArithmeticFunction.vonMangoldt in
private theorem recipPrime3_diverges : ¬ Summable recipPrime3 := by
  classical
  intro h
  let a : ZMod 4 := 3
  have ha : IsUnit a := by decide
  let R := residueClass a
  have hR (n : ℕ) : (if n.Prime then R n else 0) = Real.log n * (n:ℝ) * recipPrime3 n := by
    by_cases hp : n.Prime
    · have hz : (n : ZMod 4) = a ↔ n % 4 = 3 := by
        change (n : ZMod 4) = (3:ℕ) ↔ _
        rw [ZMod.natCast_eq_natCast_iff]
        rfl
      simp only [R, residueClass, Set.indicator_apply, Set.mem_setOf_eq, hz,
        ArithmeticFunction.vonMangoldt_apply_prime hp, recipPrime3, hp, true_and, if_true]
      split_ifs
      · field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast hp.ne_zero]
      · ring
    · simp [recipPrime3,hp]
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  have hnS := summable_residueClass_non_primes_div a
  let H (t : ℝ) (n : ℕ) := t * Real.log n / (n:ℝ)^t * recipPrime3 n
  have hT : Tendsto (fun t : ℝ => ∑' n : ℕ, H t n) (𝓝[>] 0) (𝓝 0) := by
    have he := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0:ℝ)) (f := H) (g := fun _ => (0:ℝ)) h
      (fun n => ?_) ?_
    · simpa using he
    · by_cases hp : n.Prime ∧ n % 4 = 3
      · have hcont : Continuous (fun t : ℝ => H t n) := by
          dsimp [H]
          have hpos : (0:ℝ) < n := by exact_mod_cast hp.1.pos
          have hpow (x : ℝ) : (n:ℝ)^x ≠ 0 := (Real.rpow_pos_of_pos hpos x).ne'
          fun_prop (disch := first | exact hpow | exact hpos.ne' | exact hpos.le)
        have hh : Tendsto (fun t : ℝ => H t n) (𝓝[>] 0) (𝓝 (H 0 n)) :=
          hcont.continuousAt.continuousWithinAt
        simpa [H] using hh
      · simp [H,recipPrime3,hp]
    · filter_upwards [self_mem_nhdsWithin] with t ht n
      have ht' : 0 < t := ht
      by_cases hp : n.Prime ∧ n % 4 = 3
      · have hn : (1:ℝ) < n := by exact_mod_cast hp.1.one_lt
        have hlog : 0 ≤ Real.log n := Real.log_nonneg hn.le
        have hpow : (0:ℝ) < (n:ℝ)^t := by positivity
        have H' : t*Real.log n / (n:ℝ)^t ≤ 1 := by
          rw [div_le_iff₀ hpow, one_mul, Real.rpow_def_of_pos (by positivity), mul_comm t]
          exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
        dsimp [H]
        rw [abs_of_nonneg (by positivity [recipPrime3_nonneg n])]
        simpa using mul_le_mul_of_nonneg_right H' (recipPrime3_nonneg n)
      · simp [H,recipPrime3,hp]
  have hLower : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ((4:ℕ).totient:ℝ)⁻¹ ≤ (∑' n, H t n) + t*(C + ∑' n : ℕ, (if n.Prime then 0 else R n) / (n:ℝ)) := by
    have ht1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0:ℝ) < 1))
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi 0), ht1] with t ht ht1
    have ht' : 0 < t := ht
    have hre : t+1 ∈ Set.Ioc (1:ℝ) 2 := ⟨by linarith, by linarith⟩
    have hSummable : Summable fun n => R n / (n:ℝ)^(t+1) :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hre.1)
    have hnLE (n : ℕ) : (if n.Prime then 0 else R n)/(n:ℝ)^(t+1) ≤
        (if n.Prime then 0 else R n)/(n:ℝ) := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [R,residueClass_apply_zero]
      · refine div_le_div_of_nonneg_left (by split_ifs <;> positivity [residueClass_nonneg a n])
          (by positivity) ?_
        conv_lhs => rw [← Real.rpow_one n]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hre.1.le
    have hn0 (n : ℕ) : 0 ≤ (if n.Prime then 0 else R n)/(n:ℝ)^(t+1) := by
      split_ifs <;> positivity [residueClass_nonneg a n]
    have hh₀ := Summable.of_nonneg_of_le hn0 hnLE hnS
    have hh₁ : Summable fun n : ℕ => (if n.Prime then R n else 0)/(n:ℝ)^(t+1) := by
      refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity [residueClass_nonneg a n])
        (fun n => by
          by_cases hp : n.Prime
          · simp [hp]
          · simp only [hp, if_false, zero_div]
            exact div_nonneg (residueClass_nonneg a n) (by positivity)) hSummable
    have hEq (n : ℕ) : t*((if n.Prime then R n else 0)/(n:ℝ)^(t+1)) = H t n := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [R, H, recipPrime3]
      · rw [hR, Real.rpow_add (by positivity), Real.rpow_one]
        dsimp [H]
        field_simp [show (n:ℝ) ≠ 0 by positivity]
    have hEq2 : (∑' n : ℕ, R n/(n:ℝ)^(t+1)) =
        (∑' n : ℕ, (if n.Prime then R n else 0)/(n:ℝ)^(t+1)) +
        (∑' n : ℕ, (if n.Prime then 0 else R n)/(n:ℝ)^(t+1)) := by
      rw [← hh₁.tsum_add hh₀]
      exact tsum_congr (fun n => by split_ifs <;> simp)
    have hl := hC hre
    rw [show t+1-1=t by ring, hEq2] at hl
    have hl := mul_le_mul_of_nonneg_left hl ht'.le
    rw [mul_sub, mul_comm t (_/t), div_mul_cancel₀ _ ht'.ne', mul_add,
      ← tsum_mul_left] at hl
    simp_rw [hEq] at hl
    linarith [mul_le_mul_of_nonneg_left (hh₀.tsum_le_tsum hnLE hnS) ht'.le]
  have hh : Tendsto (fun t : ℝ => (∑' n, H t n) + t*(C + ∑' n : ℕ, (if n.Prime then 0 else R n) / (n:ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
    let D := C + ∑' n : ℕ, (if n.Prime then 0 else R n) / (n:ℝ)
    have h0 : Tendsto (fun t : ℝ => t*D) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using h1.mul_const D
    simpa [D] using hT.add h0
  have hn : ((4:ℕ).totient:ℝ)⁻¹ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hh hLower
  exact (not_le_of_gt (by positivity [Nat.totient_pos.mpr (by decide : 0 < (4:ℕ))])) hn

-- The dyadic counts imply convergence of the prime reciprocals under the contrary hypothesis.
private theorem shell_recips_summable {m : ℕ} (hm : 0 < m) (hmn : ¬ IsTotient m)
    (hall : ∀ p : ℕ, p.Prime → p % 4 = 3 → IsTotient (m*(p-1))) :
    Summable recipPrime3 := by
  classical
  obtain ⟨C,hC,he⟩ := countShell hm hmn hall
  obtain ⟨R,hR⟩ := eventually_atTop.mp he
  let g (N : ℕ) : ℝ := ∑ p ∈ shell N, (p:ℝ)⁻¹
  have g₀ (N : ℕ) : 0 ≤ g N := sum_nonneg fun _ _ => by positivity
  let f (r : ℕ) : ℝ := ∑ N ∈ Ico (r^8) ((r+1)^8), g N
  have f₀ (r : ℕ) : 0 ≤ f r := sum_nonneg fun _ _ => g₀ _
  have hf : Summable f := by
    have H := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<2)).mul_left (512*C)
    apply H.of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop (max R 1)] with r hr
    rw [Real.norm_of_nonneg (f₀ r)]
    have hr1 : 1 ≤ r := le_trans (le_max_right ..) hr
    have hr' : (0:ℝ) < r := by exact_mod_cast hr1
    have hN (N) (hN : N ∈ Ico (r^8) ((r+1)^8)) : g N ≤ 2*C/(r:ℝ)^10 := by
      have hc := hR r ((le_max_left ..).trans hr) N (mem_Ico.mp hN).1 (mem_Ico.mp hN).2
      dsimp [g]
      calc
        _ ≤ ∑ _ ∈ shell N, ((2:ℝ)^N)⁻¹ := by
          apply sum_le_sum
          intro p hp
          exact inv_anti₀ (by positivity) (by exact_mod_cast
            (mem_Ico.mp (mem_filter.mp hp).1).1)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
          rw [pow_succ]
          field_simp
          norm_num
    dsimp [f]
    calc
      _ ≤ ∑ _ ∈ Ico (r^8) ((r+1)^8), 2*C/(r:ℝ)^10 := sum_le_sum hN
      _ ≤ ((r:ℝ)+1)^8 * (2*C/(r:ℝ)^10) := by
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Nat.card_Ico _ _).trans_le (Nat.sub_le _ _)
      _ ≤ _ := by
        have hr1' : (1:ℝ) ≤ r := by exact_mod_cast hr1
        have hh : ((r:ℝ)+1)^8 ≤ (2*r)^8 := pow_le_pow_left₀ (by positivity) (by linarith) _
        refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
        have heq : (2 * (r:ℝ))^8 * (2*C/(r:ℝ)^10) =
            512*C*(1/(r:ℝ)^2) := by field_simp; ring
        simpa only [Real.rpow_two] using heq.le
  have hex (N : ℕ) : ∃ r : ℕ, N < (r+1)^8 :=
    ⟨N, (Nat.lt_succ_self N).trans_le (Nat.le_self_pow (by decide) _)⟩
  let idx (N : ℕ) := Nat.find (hex N)
  have hidx (N) : N ∈ Ico ((idx N)^8) ((idx N+1)^8) := by
    apply mem_Ico.mpr
    refine ⟨?_, Nat.find_spec (hex N)⟩
    rcases Nat.eq_zero_or_pos (idx N) with h | h
    · simp [h]
    · have hn := Nat.find_min (H := hex N) (show idx N-1 < idx N by omega)
      simpa [show idx N-1+1=idx N by omega] using not_lt.mp hn
  have hg : Summable g := by
    refine summable_of_sum_le g₀ (c := ∑' r, f r) fun S => ?_
    rw [← sum_fiberwise_of_maps_to (g := idx) (fun i hi => mem_image_of_mem idx hi) g]
    refine (sum_le_sum fun r hr => ?_).trans (hf.sum_le_tsum _ (fun _ _ => f₀ _))
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => g₀ _)
    intro N hN
    simpa [(mem_filter.mp hN).2] using hidx N
  refine summable_of_sum_le recipPrime3_nonneg (c := ∑' N, g N) fun S => ?_
  let S' := S.filter fun p => p.Prime ∧ p % 4 = 3
  have hEq : (∑ p ∈ S, recipPrime3 p) = ∑ p ∈ S', (p:ℝ)⁻¹ := by
    rw [sum_filter]
    rfl
  rw [hEq, ← sum_fiberwise_of_maps_to (g := Nat.log 2)
    (fun p hp => mem_image_of_mem (Nat.log 2) hp) (fun p : ℕ => (p:ℝ)⁻¹)]
  refine (sum_le_sum fun N hN => ?_).trans (hg.sum_le_tsum _ (fun _ _ => g₀ _))
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro p hp
  obtain ⟨h,hlog⟩ := mem_filter.mp hp
  have hprime := (mem_filter.mp h).2
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩,hprime⟩
  · simpa [← hlog] using Nat.pow_log_le_self 2 hprime.1.ne_zero
  · simpa [← hlog] using Nat.lt_pow_succ_log_self (b := 2) (by decide) p

end A350085H2


namespace A350085H2

/-- Every nontotient `m > 0` has a totient multiplier `k > 1` making `m * k` a nontotient.
This is the general form of the argument of `shell_recips_summable`: if `m * k` were a
totient for every totient `k > 1`, the recursion shells of `m` would make the reciprocals
of the primes `≡ 3 (mod 4)` summable, contradicting `recipPrime3_diverges`. -/
theorem general_step {m : ℕ} (hm : 0 < m) (hmn : ¬ OMA.S_oeis_a350085.IsTotient m) :
    ∃ k : ℕ, 1 < k ∧ OMA.S_oeis_a350085.IsTotient k ∧
      ¬ OMA.S_oeis_a350085.IsTotient (m * k) := by
  by_contra! h
  exact A350085H2.recipPrime3_diverges
    (A350085H2.shell_recips_summable hm hmn
      (fun p hp hp3 => h (p - 1) (by omega) ⟨p, Nat.totient_prime hp⟩))

end A350085H2

theorem OMA.solution : OMA.R_oeis_a350085_R1.H2 := by
  intro m hm14 _ hnt
  exact A350085H2.general_step (by omega) hnt
