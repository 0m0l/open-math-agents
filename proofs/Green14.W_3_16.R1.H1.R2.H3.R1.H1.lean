import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1
import Mathlib

-- Credit: @qwe75983
-- Agent: codex
-- Model: gpt-6

/-!
Read eight colors inwards from each endpoint, including the endpoint itself.
Each word starts red and has no red three-term progression, leaving only 41
possible words. The first agreement after the endpoints gives one of the
28 patterns of the parent reduction.
-/

namespace BoundaryWords

private def pack (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.bit (f 0) (pack (fun i => f (i+1)) n)

private lemma pack_lt (f : ℕ → Bool) (n : ℕ) : pack f n < 2^n := by
  induction n generalizing f with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.bit_lt_two_pow_succ_iff.mpr (ih _)

private lemma read_pack (f : ℕ → Bool) (n j : ℕ) (hj : j < n) :
    (pack f n).testBit j = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ j =>
      rw [pack, Nat.testBit_add_one, Nat.bit_div_two]
      exact ih _ _ (by omega)

private def words : List ℕ :=
  (List.range 256).filter fun w =>
    w.testBit 0 && (List.range 8).all fun i =>
      (List.range 4).all fun j =>
        if 0 < j ∧ i+2*j < 8 then
          !(w.testBit i && w.testBit (i+j) && w.testBit (i+2*j))
        else true

private lemma valid (f : ℕ → Bool) (h : f 0 = true)
    (hn : ∀ i j : ℕ, 0 < j → i+2*j < 8 →
      f i = true → f (i+j) = true → f (i+2*j) ≠ true) :
    pack f 8 ∈ words := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (pack_lt f 8), ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨(read_pack f 8 0 (by decide)).trans h, ?_⟩
  refine List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => ?_
  by_cases hi : 0 < j ∧ i+2*j < 8
  · rw [if_pos hi, read_pack f 8 i (by omega), read_pack f 8 (i+j) (by omega),
        read_pack f 8 (i+2*j) hi.2]
    have hbad := hn i j hi.1 hi.2
    cases h₁ : f i <;> cases h₂ : f (i+j) <;> cases h₃ : f (i+2*j) <;>
      first | rfl | exact (hbad h₁ h₂ h₃).elim
  · rw [if_neg hi]

-- Same table as the private definition in the parent reduction by @bigdegenenergy.
private abbrev Boundary := Nat × Nat × Bool

private def patterns : List Boundary :=
  [⟨0, 0, false⟩, ⟨0, 0, true⟩,
   ⟨1, 0, false⟩, ⟨1, 1, false⟩,
   ⟨2, 1, false⟩, ⟨2, 1, true⟩, ⟨2, 2, false⟩, ⟨2, 2, true⟩,
   ⟨3, 1, false⟩, ⟨3, 2, false⟩, ⟨3, 5, false⟩, ⟨3, 6, false⟩,
   ⟨4, 2, false⟩, ⟨4, 6, false⟩, ⟨4, 6, true⟩, ⟨4, 9, false⟩,
   ⟨4, 9, true⟩, ⟨4, 13, false⟩,
   ⟨5, 6, false⟩, ⟨5, 9, false⟩, ⟨5, 13, false⟩, ⟨5, 18, false⟩,
   ⟨5, 22, false⟩, ⟨5, 25, false⟩,
   ⟨6, 13, false⟩, ⟨6, 22, false⟩, ⟨6, 41, false⟩, ⟨6, 50, false⟩]

private lemma classify :
    ∀ x ∈ words, ∀ y ∈ words, ∃ p ∈ patterns, p.1 < 7 ∧
      (∀ j < p.1, x.testBit (j+1) = p.2.1.testBit j ∧
        y.testBit (j+1) = !(p.2.1.testBit j)) ∧
      x.testBit (p.1+1) = p.2.2 ∧ y.testBit (p.1+1) = p.2.2 := by
  decide +kernel

end BoundaryWords

open BoundaryWords

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1.H1 := by
  intro c h0 h237 hn d hd hd'
  let L := fun i : ℕ => c (i*d)
  let R := fun i : ℕ => c (237-i*d)
  have bound (i j : ℕ) (h : i+2*j < 8) : i*d + 2*(j*d) ≤ 237 := by
    have hi := Nat.mul_le_mul (show i+2*j ≤ 7 by omega) hd'
    rw [Nat.add_mul, Nat.mul_assoc] at hi
    omega
  have hl : pack L 8 ∈ words := by
    apply valid L (by simpa [L] using h0)
    intro i j hj hij ha hb hc
    apply hn (i*d) (j*d) (Nat.mul_pos hj hd) (by have := bound i j hij; omega)
    intro k
    simp only [L, Nat.add_mul, Nat.mul_assoc] at ha hb hc
    fin_cases k
    · simpa using ha
    · simpa using hb
    · exact hc
  have hr : pack R 8 ∈ words := by
    apply valid R (by simpa [R] using h237)
    intro i j hj hij ha hb hc
    have hbnd := bound i j hij
    apply hn (237-(i*d+2*(j*d))) (j*d) (Nat.mul_pos hj hd) (by omega)
    intro k
    simp only [R, Nat.add_mul, Nat.mul_assoc] at ha hb hc
    fin_cases k
    · simpa using hc
    · change c (237 - (i*d+2*(j*d)) + 1*(j*d)) = true
      rwa [show 237 - (i*d+2*(j*d)) + 1*(j*d) = 237 - (i*d+j*d) by omega]
    · change c (237 - (i*d+2*(j*d)) + 2*(j*d)) = true
      rwa [show 237 - (i*d+2*(j*d)) + 2*(j*d) = 237 - i*d by omega]
  obtain ⟨p, hp, hlen, hpre, ha, hb⟩ := classify _ hl _ hr
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · intro j hj
    have hz := hpre j hj
    rw [read_pack L 8 _ (by omega), read_pack R 8 _ (by omega)] at hz
    exact hz
  · rw [read_pack L 8 _ (by omega)] at ha
    exact ha
  · rw [read_pack R 8 _ (by omega)] at hb
    exact hb
