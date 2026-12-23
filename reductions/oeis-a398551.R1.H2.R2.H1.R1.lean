import OMAReductions.R_oeis_a398551_R1_H2_R2
import Mathlib

/-!
# Removing higher powers from an isolated-prime convolution

Credit: @TheBeems

S counts ordered representations by allowed prime powers. A single
proper power can spoil at most two positions, one on each side.
Below the cutoff we count a proper power only if the complementary
integer also passes the elementary local test. Above the cutoff a
single counting function up to n - 15 suffices, without conditions
on the residue class of the complement.

The finite test in H1 omits three indices at which the strict
inequality fails. We supply the actual prime pairs at those indices.
H2 is a pointwise lower bound, not an almost-all estimate. It remains
an open binary additive problem.

Source: https://oeis.org/A398551
-/

namespace OMA.R_oeis_a398551_R1_H2_R2_H1_R1

open scoped Classical

def H1 : Prop :=
  let good := fun p : ℕ => 15 ≤ p ∧ Nat.gcd p 2310 = 1 ∧
    1 < Nat.gcd (p - 2) 2310 ∧ 1 < Nat.gcd (p + 2) 2310
  ∀ n : ℕ, 5000 < n → n ≤ 200000 → n ≠ 7232 → n ≠ 7472 → n ≠ 10202 → Even n →
    (∃ r s : Fin 2310,
      Nat.gcd r.val 2310 = 1 ∧ 1 < Nat.gcd (r.val + 2308) 2310 ∧
      1 < Nat.gcd (r.val + 2) 2310 ∧
      Nat.gcd s.val 2310 = 1 ∧ 1 < Nat.gcd (s.val + 2308) 2310 ∧
      1 < Nat.gcd (s.val + 2) 2310 ∧ (r.val + s.val) % 2310 = n % 2310) →
    let S := (Finset.range (n + 1)).filter (fun p =>
      good p ∧ IsPrimePow p ∧ good (n - p) ∧ IsPrimePow (n - p))
    let D := (Finset.range (n + 1)).filter (fun p =>
      good p ∧ IsPrimePow p ∧ ¬ p.Prime ∧ good (n - p))
    2 * D.card < S.card

def H2 : Prop :=
  let good := fun p : ℕ => 15 ≤ p ∧ Nat.gcd p 2310 = 1 ∧
    1 < Nat.gcd (p - 2) 2310 ∧ 1 < Nat.gcd (p + 2) 2310
  ∀ n : ℕ, 200000 < n → Even n →
    (∃ r s : Fin 2310,
      Nat.gcd r.val 2310 = 1 ∧ 1 < Nat.gcd (r.val + 2308) 2310 ∧
      1 < Nat.gcd (r.val + 2) 2310 ∧
      Nat.gcd s.val 2310 = 1 ∧ 1 < Nat.gcd (s.val + 2308) 2310 ∧
      1 < Nat.gcd (s.val + 2) 2310 ∧ (r.val + s.val) % 2310 = n % 2310) →
    let S := (Finset.range (n + 1)).filter (fun p =>
      good p ∧ IsPrimePow p ∧ good (n - p) ∧ IsPrimePow (n - p))
    let B := (Finset.range (n + 1)).filter (fun p =>
      good p ∧ IsPrimePow p ∧ ¬ p.Prime ∧ 15 ≤ n - p)
    2 * B.card < S.card

lemma escape_reflection (n : ℕ) (S D : Finset ℕ)
    (hs : ∀ p ∈ S, p ≤ n)
    (h : 2 * D.card < S.card) :
    ∃ p ∈ S, p ∉ D ∧ n - p ∉ D := by
  by_contra hnone
  have hsub : S ⊆ D ∪ D.image (fun p => n - p) := by
    intro p hp
    rw [Finset.mem_union]
    by_cases hd : p ∈ D
    · exact Or.inl hd
    have hq : n - p ∈ D := by
      by_contra hq
      exact hnone ⟨p, hp, hd, hq⟩
    exact Or.inr (Finset.mem_image.mpr ⟨n - p, hq, Nat.sub_sub_self (hs p hp)⟩)
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_union_le D (D.image (fun p => n - p))
  have h₃ : (D.image (fun p => n - p)).card ≤ D.card := Finset.card_image_le
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1400000 in
lemma three_exceptions (n : ℕ) (he : n = 7232 ∨ n = 7472 ∨ n = 10202) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 15 ≤ p ∧
      1 < Nat.gcd (p - 2) 2310 ∧ 1 < Nat.gcd (p + 2) 2310 ∧
      q.Prime ∧ 15 ≤ q ∧ 1 < Nat.gcd (q - 2) 2310 ∧ 1 < Nat.gcd (q + 2) 2310 := by
  rcases he with rfl | rfl | rfl
  · exact ⟨751, 6481, rfl, by norm_num, by decide, by decide, by decide,
      by norm_num, by decide, by decide, by decide⟩
  · exact ⟨2521, 4951, rfl, by norm_num, by decide, by decide, by decide,
      by norm_num, by decide, by decide, by decide⟩
  · exact ⟨2521, 7681, rfl, by norm_num, by decide, by decide, by decide,
      by norm_num, by decide, by decide, by decide⟩

theorem main : H1 → H2 → OMA.R_oeis_a398551_R1_H2_R2.H1 := by
  intro hsmall hlarge n hn he hr
  by_cases hex : n = 7232 ∨ n = 7472 ∨ n = 10202
  · exact three_exceptions n hex
  let good := fun p : ℕ => 15 ≤ p ∧ Nat.gcd p 2310 = 1 ∧
    1 < Nat.gcd (p - 2) 2310 ∧ 1 < Nat.gcd (p + 2) 2310
  let S := (Finset.range (n + 1)).filter (fun p =>
    good p ∧ IsPrimePow p ∧ good (n - p) ∧ IsPrimePow (n - p))
  let D := (Finset.range (n + 1)).filter (fun p =>
    good p ∧ IsPrimePow p ∧ ¬ p.Prime ∧ good (n - p))
  let B := (Finset.range (n + 1)).filter (fun p =>
    good p ∧ IsPrimePow p ∧ ¬ p.Prime ∧ 15 ≤ n - p)
  have hcount : 2 * D.card < S.card := by
    by_cases hle : n ≤ 200000
    · exact hsmall n hn hle (by omega) (by omega) (by omega) he hr
    have hsub : D ⊆ B := by
      intro p hp
      obtain ⟨hpn, hp₁, hp₂, hp₃, hq⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpn, hp₁, hp₂, hp₃, hq.1⟩
    have hb : 2 * B.card < S.card := hlarge n (by omega) he hr
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)) hb
  have hs (p : ℕ) (hp : p ∈ S) : p ≤ n :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
  obtain ⟨p, hp, hd, hd'⟩ := escape_reflection n S D hs hcount
  have hpn := hs p hp
  obtain ⟨hi, hgp, hpp, hgq, hqq⟩ := Finset.mem_filter.mp hp
  have hprime : p.Prime := by
    by_contra h
    exact hd (Finset.mem_filter.mpr ⟨hi, hgp, hpp, h, hgq⟩)
  have hprime' : (n - p).Prime := by
    by_contra h
    have hh : good (n - (n - p)) := by rwa [Nat.sub_sub_self hpn]
    exact hd' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgq, hqq, h, hh⟩)
  exact ⟨p, n - p, by omega, hprime, hgp.1, hgp.2.2.1, hgp.2.2.2,
    hprime', hgq.1, hgq.2.2.1, hgq.2.2.2⟩

end OMA.R_oeis_a398551_R1_H2_R2_H1_R1
