import OMAReductions.R_oeis_a337143_R1

/-!
# A337143: a fourth base in the twice-prime branch
Problem: oeis-a337143.R1.H2
Credit: @kimihiro64
-/

namespace OMA.R_oeis_a337143_R1_H2_R1

open Finset
open OMA.R_oeis_a337143_R1

private lemma fourth {k p b : ℕ} (hp : 5 ≤ p) (hn : k+1=2*p)
    (hb : 2 < b) (hbp : b < p) (hd : b-1 ∈ Nat.digits b k) :
    (k+1).divisors.card + ((Icc 2 (k.sqrt+1)).filter fun d =>
      ¬ d ∣ k+1 ∧ d-1 ∈ Nat.digits d k).card ≠ 4 := by
  let B := (k+1).divisors.erase 1 ∪ ((Icc 2 (k.sqrt+1)).filter fun d =>
      ¬ d ∣ k+1 ∧ d-1 ∈ Nat.digits d k)
  have fromDvd (m : ℕ) (hm : 1 < m) (h : m ∣ k+1) : m ∈ B :=
    mem_union_left _ (mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨h, by omega⟩⟩)
  have sub : ({2,b,p,k+1} : Finset ℕ) ⊆ B := by
    intro d h
    simp only [mem_insert, mem_singleton] at h
    rcases h with h | h | h | h
    · subst d
      exact fromDvd 2 (by decide) ⟨p, hn⟩
    · subst d
      exact (mem_bases (by omega : 0 < k)).mpr ⟨by omega, hd⟩
    · subst d
      exact fromDvd p (by omega) ⟨2, by omega⟩
    · subst d
      exact fromDvd (k+1) (by omega) dvd_rfl
  have hcard := card_le_card sub
  simp [show 2 ≠ b by omega, show 2 ≠ p by omega, show 2 ≠ k+1 by omega,
    show b ≠ p by omega, show b ≠ k+1 by omega, show p ≠ k+1 by omega] at hcard
  have hsum := count (k:=k)
  change B.card + 1 = _ at hsum
  omega

/-- An unbounded family excluded by a moving leading-digit base. -/
lemma upper {k p : ℕ} (hp : 5 ≤ p) (hn : k+1 = 2*p)
    (ht : k.sqrt * (k.sqrt+1) ≤ k) :
    (k+1).divisors.card + ((Icc 2 (k.sqrt+1)).filter fun b =>
      ¬ b ∣ k+1 ∧ b-1 ∈ Nat.digits b k).card ≠ 4 := by
  let r := k.sqrt
  change r * (r+1) ≤ k at ht
  have hlow : 2 ≤ r := Nat.le_sqrt.mpr (by omega)
  have hhigh : k < (r+1)*(r+1) := Nat.sqrt_lt.mp (by omega : k.sqrt < r+1)
  have hsub : p-1+1=p := by omega
  have hmul := Nat.mul_le_mul_left (p-1) (show 4 ≤ p-1 by omega)
  have hlt : k < (p-1)*(p-1) := by nlinarith
  have hrp : r < p-1 := Nat.sqrt_lt.mpr hlt
  have hq : k/(r+1)=r := by
    apply le_antisymm
    · have h := (Nat.div_lt_iff_lt_mul (show 0 < r+1 by omega)).2 hhigh
      omega
    · exact (Nat.le_div_iff_mul_le (show 0 < r+1 by omega)).2 ht
  apply fourth hp hn (b:=r+1) (by omega) (by omega)
  rw [show r+1-1=r by omega, Nat.digits_def' (show 2 ≤ r+1 by omega) (show 0 < k by omega),
    hq, Nat.digits_of_lt _ _ (by omega : r ≠ 0) (by omega : r < r+1)]
  simp

private lemma residue {k p : ℕ} (hp : 5 ≤ p) (hn : k+1 = 2*p) (h : p % 8 = 7) :
    (k+1).divisors.card + ((Icc 2 (k.sqrt+1)).filter fun b =>
      ¬ b ∣ k+1 ∧ b-1 ∈ Nat.digits b k).card ≠ 4 := by
  apply fourth hp hn (b:=4) (by decide) (by omega)
  rw [Nat.digits_def' (by decide : 2 ≤ 4) (by omega : 0 < k), List.mem_cons]
  right
  rw [Nat.digits_def' (by decide : 2 ≤ 4) (by omega : 0 < k/4), List.mem_cons]
  left
  omega

/-- Prime, square and small cases outside the twice-large-prime family. -/
def H1 : Prop := ∀ k : ℕ, 0 < k →
    ((k+1).Prime ∨ (∃ p, Nat.Prime p ∧ ((k+1)=p*p ∨ (k+1)=2*p)) ∨ (k+1)=8) →
    k ∉ ({5,6,8,9,12,16,18,28,37,81,85,88,130,150,262,810,1030,1032,4132,
      9828,9832,10662,10666,562576,562578} : Finset ℕ) →
    (¬ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ k+1 = 2*p) →
    (k+1).divisors.card + ((Icc 2 (k.sqrt+1)).filter fun b =>
      ¬ b ∣ k+1 ∧ b-1 ∈ Nat.digits b k).card ≠ 4

/-- The twice-prime family only in the lower part between squares, excluding one class mod 8. -/
def H2 : Prop := ∀ k p : ℕ, p.Prime → 5 ≤ p → k+1 = 2*p →
    k ∉ ({5,6,8,9,12,16,18,28,37,81,85,88,130,150,262,810,1030,1032,4132,
      9828,9832,10662,10666,562576,562578} : Finset ℕ) →
    k < k.sqrt * (k.sqrt+1) → p % 8 ≠ 7 →
    (k+1).divisors.card + ((Icc 2 (k.sqrt+1)).filter fun b =>
      ¬ b ∣ k+1 ∧ b-1 ∈ Nat.digits b k).card ≠ 4

theorem main : H1 → H2 → OMA.R_oeis_a337143_R1.H2 := by
  intro h1 h2 k hk hs hl
  by_cases ht : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ k+1 = 2*p
  · obtain ⟨p,hp,h5,he⟩ := ht
    by_cases hu : k < k.sqrt*(k.sqrt+1)
    · by_cases hm : p % 8 = 7
      · exact residue h5 he hm
      · exact h2 k p hp h5 he hl hu hm
    · exact upper h5 he (by omega)
  · exact h1 k hk hs hl ht

end OMA.R_oeis_a337143_R1_H2_R1

