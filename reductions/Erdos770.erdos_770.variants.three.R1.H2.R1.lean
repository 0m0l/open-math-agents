import OMAReductions.R_Erdos770_erdos_770_variants_three_R1
import Mathlib

-- Credit: @joshwhiteley
/-! Split the count on dyadic prime-exponent blocks [P,2P).
In the moderate range the prime support of one gcd per block suffices:
different odd prime orders p,r would imply 2pr divides q-1, impossible
for q at most 2P². Count exponents, not moduli, since several moduli can
give the same exponent. The second estimate concerns only the quadratic tail.
Neither density estimate is asserted unconditionally. -/

namespace OMA.R_Erdos770_erdos_770_variants_three_R1_H2_R1

open Finset
open OMA.R_Erdos770_erdos_770_variants_three_R1 (dvd_pow_sub_one_iff)

def H1 : Prop :=
  ∃ N : ℕ, ∀ X ≥ N,
    4 * {p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ X ∧
      let P := 2 ^ Nat.log 2 p
      let S := (Ico P (2 * P)).filter fun r => r.Prime ∧ 2 < r
      ∃ q : ℕ, q.Prime ∧ 3 < q ∧ p * Nat.sqrt (Nat.log 2 X) < q ∧ q ≤ 2 * P * P ∧
        orderOf (2 : ZMod q) = p ∧
        q ∣ Nat.gcd (∏ s ∈ S, (2 ^ s - 1)) (∏ s ∈ S, (3 ^ s - 1))}.ncard
    ≤ {p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ X}.ncard

def H2 : Prop :=
  ∀ M : ℕ, ∃ X ≥ M,
    12 * {p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ X ∧
      let P := 2 ^ Nat.log 2 p
      ∃ q : ℕ, q.Prime ∧ 2 * P * P < q ∧ q ∣ Nat.gcd (2 ^ p - 1) (3 ^ p - 1)}.ncard
    ≤ {p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ X}.ncard

lemma prime_order {a p q : ℕ} (hp : p.Prime) (ha : 1 < a)
    (haq : a < q) (hd : q ∣ a ^ p - 1) : orderOf (a : ZMod q) = p := by
  have hpow := (dvd_pow_sub_one_iff (by omega : 1 ≤ a)).mp hd
  have hne : (a : ZMod q) ≠ 1 := by
    intro h
    have := (ZMod.natCast_eq_natCast_iff' a 1 q).1 (by simpa using h)
    simp [Nat.mod_eq_of_lt haq, Nat.mod_eq_of_lt (show 1 < q by omega)] at this
    omega
  exact (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
    (fun h => hne (orderOf_eq_one_iff.mp h))

lemma block_test (S : Finset ℕ) {P p q : ℕ} (hpS : p ∈ S)
    (hs : ∀ r ∈ S, r.Prime ∧ 2 < r ∧ P ≤ r)
    (hq : q.Prime) (hq3 : 3 < q) (cut : q ≤ 2 * P * P) :
    q ∣ 2 ^ p - 1 ∧ q ∣ 3 ^ p - 1 ↔ orderOf (2 : ZMod q) = p ∧
      q ∣ Nat.gcd (∏ s ∈ S, (2 ^ s - 1)) (∏ s ∈ S, (3 ^ s - 1)) := by
  obtain ⟨pp, p2, Pp⟩ := hs p hpS
  rw [Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨h₂, h₃⟩
    exact ⟨prime_order (a := 2) pp (by decide) (by omega) h₂,
      h₂.trans (dvd_prod_of_mem _ hpS), h₃.trans (dvd_prod_of_mem _ hpS)⟩
  · rintro ⟨ord, _, h₃⟩
    obtain ⟨r, hr, hd⟩ := ((Nat.prime_iff.mp hq).dvd_finsetProd_iff _).1 h₃
    obtain ⟨pr, r2, Pr⟩ := hs r hr
    let : Fact q.Prime := ⟨hq⟩
    have dvdOrder (a : ℕ) (ha : 0 < a) (haq : a < q) : orderOf (a : ZMod q) ∣ q - 1 := by
      apply orderOf_dvd_of_pow_eq_one
      apply ZMod.pow_card_sub_one_eq_one
      intro zero
      exact (Nat.not_le_of_gt haq) (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff _ _).1 zero))
    have eq : p = r := by
      by_contra ne
      have two : 2 ∣ q - 1 := by have := hq.eq_two_or_odd; omega
      have cp := (Nat.coprime_primes Nat.prime_two pp).2 (by omega)
      have ord₃ := prime_order pr (by decide) hq3 hd
      have d₂ : p ∣ q - 1 := ord ▸ dvdOrder 2 (by decide) (by omega)
      have d₃ : r ∣ q - 1 := ord₃ ▸ dvdOrder 3 (by decide) hq3
      have cr : Nat.Coprime (2 * p) r := Nat.coprime_mul_iff_left.mpr
        ⟨(Nat.coprime_primes Nat.prime_two pr).2 (by omega), (Nat.coprime_primes pp pr).2 ne⟩
      have low := Nat.le_of_dvd (show 0 < q - 1 by omega)
        (cr.mul_dvd_of_dvd_of_dvd (cp.mul_dvd_of_dvd_of_dvd two d₂) d₃)
      have size := Nat.mul_le_mul (Nat.mul_le_mul_left 2 Pp) Pr
      omega
    subst r
    exact ⟨(dvd_pow_sub_one_iff (by decide : 1 ≤ 2)).2
      (by simpa only [Nat.cast_ofNat, ← ord] using pow_orderOf_eq_one (2 : ZMod q)), hd⟩

lemma count_split {A B C D : Set ℕ} (X : ℕ) (a : 4 * A.ncard ≤ D.ncard)
    (b : 12 * B.ncard ≤ D.ncard) (ha : A ⊆ Set.Iic X) (hb : B ⊆ Set.Iic X)
    (cover : C ⊆ A ∪ B) : 3 * C.ncard ≤ D.ncard := by
  have fin := ((Set.finite_Iic X).subset ha).union ((Set.finite_Iic X).subset hb)
  have h := (Set.ncard_le_ncard cover fin).trans (Set.ncard_union_le A B)
  omega

theorem main : H1 → H2 → OMA.R_Erdos770_erdos_770_variants_three_R1.H2 := by
  classical
  rintro ⟨N, small⟩ tail M
  obtain ⟨X, hX, big⟩ := tail (max M N)
  refine ⟨X, le_trans (le_max_left ..) hX, ?_⟩
  apply count_split X (small X (le_trans (le_max_right ..) hX)) big
  · exact fun p hp => hp.2.2.1
  · exact fun p hp => hp.2.2.1
  rintro p ⟨pp, p2, px, q, pq, _, residues, h₂, h₃, lower⟩
  have hq3 : 3 < q := by
    have := pq.two_le
    rcases residues with h | h <;> omega
  let P := 2 ^ Nat.log 2 p
  by_cases cut : q ≤ 2 * P * P
  · left
    refine ⟨pp, p2, px, q, pq, hq3, lower, cut, ?_⟩
    let S := (Ico P (2 * P)).filter fun r => r.Prime ∧ 2 < r
    have hs : p ∈ S := by
      have lo := Nat.pow_log_le_self 2 (show p ≠ 0 by omega)
      have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
      rw [pow_succ, mul_comm] at hi
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨lo, hi⟩, pp, p2⟩
    apply (block_test S hs ?_ pq hq3 cut).mp ⟨h₂, h₃⟩
    intro r hr
    obtain ⟨bounds, pr, r2⟩ := mem_filter.mp hr
    exact ⟨pr, r2, (mem_Ico.mp bounds).1⟩
  · right
    exact ⟨pp, p2, px, q, pq, Nat.lt_of_not_ge cut, Nat.dvd_gcd h₂ h₃⟩

end OMA.R_Erdos770_erdos_770_variants_three_R1_H2_R1
