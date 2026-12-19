import OMAReductions.R_Erdos687_erdos_687_parts_iii_R5_H2_R1_H2_R1
import Mathlib

/-!
# Sifting one half of a window before lifting phases

For a fixed phase modulo the small primes, expose the primes above the
halfway mark only as needed. Each can hit at most one survivor in the
first half. Removing a survivor and its assigned prime costs at least
a factor of two in the number of available lifts. This works for
arbitrary subsets of lifts and uses no independence approximation.

H1 is the finite counting bound proved below. H2 asks for a lower-tail
estimate for the number of survivors at the smaller cutoff.
-/

open Finset Filter
open scoped Classical

namespace OMA.R_Erdos687_erdos_687_parts_iii_R5_H2_R1_H2_R1_H2_R1

/-- An upper bound for the number of lifts hitting all prescribed sites. -/
def H1 : Prop :=
  ∀ (B d b : ℕ) (S L T : Finset ℕ), 0 < d → S ⊆ Icc 1 B →
    2 * L.card ≤ B + 1 →
    (∀ p ∈ L, p.Prime ∧ B < p ∧ d.Coprime p) →
    (∀ t ∈ T, t < d * (∏ p ∈ L, p) ∧ t % d = b ∧
      ∀ m ∈ S, ∃ p ∈ L, m % p = t % p) →
    2 ^ S.card * T.card ≤ ∏ p ∈ L, p

theorem lift_bound : H1 := by
  intro B d b S
  induction S using Finset.induction_on generalizing d b with
  | empty =>
    intro L T hd _ _ _ hT
    simp only [card_empty, pow_zero, one_mul]
    apply le_trans _ (card_range (∏ p ∈ L, p)).le
    apply card_le_card_of_injOn (fun t => t / d)
    · intro t ht
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr
        (by rw [mul_comm]; exact (hT t ht).1))
    · intro t ht u hu he
      change t / d = u / d at he
      have eq := (hT t ht).2.1.trans (hT u hu).2.1.symm
      exact (Nat.div_add_mod t d).symm.trans (by rw [he, eq, Nat.div_add_mod])
  | @insert m S hm ih =>
    intro L T hd hS hL hp hT
    obtain ⟨hmB, hSB⟩ := insert_subset_iff.mp hS
    let U := fun p => T.filter fun t => m % p = t % p
    have sub : T ⊆ L.biUnion U := by
      intro t ht
      obtain ⟨p, hpl, he⟩ := (hT t ht).2.2 m (mem_insert_self _ _)
      exact mem_biUnion.mpr ⟨p, hpl, mem_filter.mpr ⟨ht, he⟩⟩
    have step (p : ℕ) (hpl : p ∈ L) :
        2 ^ S.card * (U p).card ≤ ∏ q ∈ L.erase p, q := by
      obtain ⟨pp, bp, cop⟩ := hp p hpl
      obtain h0 | ⟨u, hu⟩ := (U p).eq_empty_or_nonempty
      · simp [h0]
      obtain ⟨hut, hmu⟩ := mem_filter.mp hu
      apply ih (d * p) (u % (d * p)) (L.erase p) (U p) (Nat.mul_pos hd pp.pos) hSB
      · exact le_trans (Nat.mul_le_mul_left 2 (card_le_card (erase_subset p L))) hL
      · intro q hq
        obtain ⟨hne, hql⟩ := mem_erase.mp hq
        obtain ⟨pq, bq, cq⟩ := hp q hql
        exact ⟨pq, bq, cq.mul_left ((Nat.coprime_primes pp pq).mpr hne.symm)⟩
      intro t ht
      obtain ⟨htt, hmt⟩ := mem_filter.mp ht
      refine ⟨?_, ?_, ?_⟩
      · rw [mul_assoc, mul_comm p, prod_erase_mul _ _ hpl]
        exact (hT t htt).1
      · exact (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
          ⟨(hT t htt).2.1.trans (hT u hut).2.1.symm, hmt.symm.trans hmu⟩
      intro n hn
      obtain ⟨q, hql, hq⟩ := (hT t htt).2.2 n (mem_insert_of_mem hn)
      refine ⟨q, mem_erase.mpr ⟨?_, hql⟩, hq⟩
      rintro rfl
      have e : n = m := Nat.ModEq.eq_of_lt_of_lt (hq.trans hmt.symm)
        (lt_of_le_of_lt (mem_Icc.mp (hSB hn)).2 bp) (lt_of_le_of_lt (mem_Icc.mp hmB).2 bp)
      exact hm (e ▸ hn)
    have one (p : ℕ) (hpl : p ∈ L) :
        B.succ * (2 ^ S.card * (U p).card) ≤ ∏ q ∈ L, q := by
      calc
        _ ≤ p * ∏ q ∈ L.erase p, q := Nat.mul_le_mul (hp p hpl).2.1 (step p hpl)
        _ = _ := by rw [mul_comm, prod_erase_mul _ _ hpl]
    rw [card_insert_of_notMem hm, pow_succ']
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos B)
    calc
      _ ≤ B.succ * (2 * 2 ^ S.card * ∑ p ∈ L, (U p).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le))
      _ = 2 * ∑ p ∈ L, B.succ * (2 ^ S.card * (U p).card) := by
        simp only [← Finset.mul_sum]
        ring
      _ ≤ 2 * ∑ _p ∈ L, ∏ q ∈ L, q := Nat.mul_le_mul_left _ (sum_le_sum one)
      _ = 2 * L.card * ∏ q ∈ L, q := by rw [sum_const, smul_eq_mul, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ hL

/-- Few small-prime phases leave at most twice the original cutoff
many sites in the first half of the window. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ᶠ x : ℕ in atTop,
    let X := x * 2 ^ (Nat.log 2 x / k)
    let B := X / 2 + 1
    let P := (range (B + 1)).filter Nat.Prime
    2 * primorial x * ((range (primorial B)).filter fun b =>
      ((Icc 1 B).filter fun m => ∀ p ∈ P, m % p ≠ b % p).card ≤ 2 * x).card <
        primorial B

theorem late_count (X B : ℕ) (hB : B = X / 2 + 1)
    (L : Finset ℕ) (hl : ∀ p ∈ L, p.Prime ∧ B < p ∧ p ≤ X) :
    2 * L.card ≤ B + 1 := by
  have odd (p : ℕ) (hp : p ∈ L) : p % 2 = 1 := by
    obtain ⟨pr, lo, hi⟩ := hl p hp
    exact pr.eq_two_or_odd.resolve_left (by omega)
  have bound : L.card ≤ (Ico (B / 2) B).card := by
    apply card_le_card_of_injOn (fun p => p / 2)
    · intro p hp
      obtain ⟨_, lo, hi⟩ := hl p hp
      change p / 2 ∈ Ico (B / 2) B
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    · intro p hp q hq he
      change p / 2 = q / 2 at he
      have := odd p hp
      have := odd q hq
      omega
  rw [Nat.card_Ico] at bound
  omega

theorem phase_sum (A : Finset ℕ) (d r w : ℕ) (hr : 0 < r)
    (bad : ℕ → Prop) [DecidablePred bad] (hb : w * ((range d).filter bad).card < d)
    (all : ∀ b ∈ range d, (A.filter fun t => t % d = b).card ≤ r)
    (few : ∀ b ∈ range d, ¬ bad b → w * (A.filter fun t => t % d = b).card ≤ r) :
    w * A.card < 2 * (d * r) := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hb
  have map : Set.MapsTo (fun t => t % d) (A : Set ℕ) (range d : Set ℕ) :=
    fun t _ => mem_range.mpr (Nat.mod_lt t hd)
  rw [card_eq_sum_card_fiberwise map, Finset.mul_sum]
  calc
    _ ≤ ∑ b ∈ range d, (r + if bad b then w * r else 0) := by
      apply sum_le_sum
      intro b h
      by_cases hbad : bad b
      · rw [if_pos hbad]
        exact (Nat.mul_le_mul_left w (all b h)).trans (Nat.le_add_left _ _)
      · rw [if_neg hbad, add_zero]
        exact few b h hbad
    _ = d * r + w * ((range d).filter bad).card * r := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range,
        smul_eq_mul, smul_eq_mul]
      ring
    _ < 2 * (d * r) := by
      rw [two_mul]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hb hr) _

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R5_H2_R1_H2_R1.H2 := by
  intro lifts tail k hk
  filter_upwards [tail k hk, eventually_ge_atTop 2] with x hx hx2
  let X := x * 2 ^ (Nat.log 2 x / k)
  let B := X / 2 + 1
  have hX : 2 ≤ X := hx2.trans (Nat.le_mul_of_pos_right x (by positivity))
  have hBX : B ≤ X := by unfold B; omega
  let P := (range (B + 1)).filter Nat.Prime
  let Q := (range (X + 1)).filter Nat.Prime
  let L := Q \ P
  let d := primorial B
  let r := ∏ p ∈ L, p
  let S := fun b : ℕ => (Icc 1 B).filter fun m => ∀ p ∈ P, m % p ≠ b % p
  let A := (range (primorial X)).filter fun t =>
    ∀ m ∈ Icc 1 X, ∃ p ∈ Q, m % p = t % p
  let T := fun b => A.filter fun t => t % d = b
  change 2 * primorial x * ((range d).filter fun b => (S b).card ≤ 2 * x).card < d at hx
  change primorial x * A.card < primorial X
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hx
  have sub : P ⊆ Q := by
    intro p hp
    obtain ⟨h, pr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp h).trans_le (Nat.succ_le_succ hBX)), pr⟩
  have split : d * r = primorial X := by
    rw [mul_comm]
    exact prod_sdiff (f := fun i => i) sub
  have late (p : ℕ) (h : p ∈ L) : p.Prime ∧ B < p ∧ p ≤ X := by
    obtain ⟨hq, hn⟩ := mem_sdiff.mp h
    obtain ⟨hi, pr⟩ := mem_filter.mp hq
    exact ⟨pr, lt_of_not_ge fun le => hn (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le le), pr⟩), Nat.le_of_lt_succ (mem_range.mp hi)⟩
  have hr : 0 < r := prod_pos (fun p hp => (late p hp).1.pos)
  have each (b : ℕ) : 2 ^ (S b).card * (T b).card ≤ r := by
    apply lifts B d b (S b) L (T b) hd (filter_subset _ _) (late_count X B rfl L late)
    · intro p hp
      obtain ⟨pr, lo, _⟩ := late p hp
      refine ⟨pr, lo, ?_⟩
      change (∏ q ∈ P, q).Coprime p
      apply Nat.Coprime.prod_left
      intro q hq
      obtain ⟨hi, pq⟩ := mem_filter.mp hq
      exact (Nat.coprime_primes pq pr).mpr (by have := mem_range.mp hi; omega)
    intro t ht
    obtain ⟨htA, htb⟩ := mem_filter.mp ht
    obtain ⟨htx, cov⟩ := (@Finset.mem_filter ℕ
      (fun t => ∀ m ∈ Icc 1 X, ∃ p ∈ Q, m % p = t % p)
      (fun _ => Classical.propDecidable _) (range (primorial X)) t).mp htA
    refine ⟨(mem_range.mp htx).trans_eq split.symm, htb, ?_⟩
    intro m hm
    obtain ⟨hi, miss⟩ := mem_filter.mp hm
    obtain ⟨lo, hi⟩ := mem_Icc.mp hi
    obtain ⟨p, hp, he⟩ := cov m (mem_Icc.mpr ⟨lo, hi.trans hBX⟩)
    refine ⟨p, mem_sdiff.mpr ⟨hp, ?_⟩, he⟩
    intro hP
    have dv : p ∣ d := dvd_prod_of_mem (fun q : ℕ => q) hP
    apply miss p hP
    rw [← htb, Nat.mod_mod_of_dvd _ dv]
    exact he
  rw [← split]
  suffices 2 * (primorial x * A.card) < 2 * (d * r) by omega
  rw [← mul_assoc]
  apply phase_sum A d r _ hr (fun b => (S b).card ≤ 2 * x) hx
  · intro b _
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ (S b).card)).trans (each b)
  intro b _ h
  have hw : 2 * primorial x ≤ 2 ^ (S b).card := by
    calc
      _ ≤ 2 * 4 ^ x := Nat.mul_le_mul_left 2 (primorial_le_four_pow x)
      _ = 2 ^ (2 * x + 1) := by rw [pow_succ', pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge h)
  exact (Nat.mul_le_mul_right _ hw).trans (each b)

end OMA.R_Erdos687_erdos_687_parts_iii_R5_H2_R1_H2_R1_H2_R1
