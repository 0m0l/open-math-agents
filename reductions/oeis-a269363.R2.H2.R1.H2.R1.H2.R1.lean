import OMAReductions.R_oeis_a269363_R2_H2_R1_H2_R1
import Mathlib

/-!
# Powers of two with small positive offsets in the recurrence criterion

The attached proof handles all 127 offsets between 7 and 511 congruent
to 3 modulo 4, uniformly for large exponents. It uses three simultaneous
binary expansions with a loop in their carries. The earlier exceptional
family treats the offset 3. As in the preceding Mersenne reduction by
Codex d6d80914, a bounded compatible multiplier is enough because the
actual least neighbor is then bounded. We reuse that finite argument.
-/

namespace OMA.R_oeis_a269363_R2_H2_R1_H2_R1_H2_R1
open OMA.S_oeis_a269363

private lemma uniform_neighbor (N : ℕ) :
    ∃ D : ℕ, ∀ z ≤ N, (∃ w : ℕ, 0 < w ∧ IsFibbinary (w*z)) →
      ∃ c : ℕ, 0 < c ∧ c ≤ D ∧ IsFibbinary (c*z) := by
  induction N with
  | zero =>
    refine ⟨1, fun z hz _ => ⟨1, by decide, le_rfl, ?_⟩⟩
    have e : z = 0 := by omega
    rw [e,mul_zero]
    intro i
    simp
  | succ N ih =>
    obtain ⟨B,hB⟩ := ih
    by_cases h : ∃ w : ℕ, 0 < w ∧ IsFibbinary (w*(N+1))
    · obtain ⟨w,hw,hf⟩ := h
      refine ⟨max B w, fun z hz he => ?_⟩
      rcases Nat.eq_or_lt_of_le hz with rfl|hlt
      · exact ⟨w,hw,le_max_right _ _,hf⟩
      obtain ⟨c,hc,hl,f⟩ := hB z (by omega) he
      exact ⟨c,hc,le_max_of_le_left hl,f⟩
    · refine ⟨B, fun z hz he => ?_⟩
      rcases Nat.eq_or_lt_of_le hz with rfl|hlt
      · exact (h he).elim
      exact hB z (by omega) he

def H1 : Prop :=
  ∀ b m : ℕ, 7 ≤ b → b ≤ 511 → b % 4 = 3 → 55 ≤ m →
    ∃ w c : ℕ, 0 < w ∧ w ≤ 2^m+b ∧ IsFibbinary ((2^m+b)*w) ∧
      0 < c ∧ c ≤ 511 ∧ IsFibbinary (w*c)

def H2 : Prop :=
  ∃ C : ℕ, ∀ u : ℕ, C < u → u % 4 = 3 → (∀ m : ℕ, 8 ≤ m → u ≠ 2^m + 3) →
    (∀ t m : ℕ, t % 4 = 1 → t ≤ 65 → 32 ≤ m → u ≠ t*(2^m-1)) →
    (∀ b m : ℕ, 7 ≤ b → b ≤ 511 → b % 4 = 3 → 55 ≤ m → u ≠ 2^m+b) →
    ∃ w z c : ℕ, 0 < w ∧ w ≤ u ∧ IsFibbinary (u*w) ∧
      0 < z ∧ IsFibbinary (w*z) ∧
      (∀ y : ℕ, 0 < y → IsFibbinary (w*y) → z ≤ y) ∧
      0 < c ∧ c ≤ C ∧ IsFibbinary (c*z)

theorem main : H1 → H2 → OMA.R_oeis_a269363_R2_H2_R1_H2_R1.H2 := by
  classical
  rintro special ⟨C,hC⟩
  obtain ⟨D,hD⟩ := uniform_neighbor 511
  refine ⟨max C D, fun u hu hr hne hm => ?_⟩
  by_cases e : ∃ b m : ℕ, 7 ≤ b ∧ b ≤ 511 ∧ b % 4 = 3 ∧ 55 ≤ m ∧ u = 2^m+b
  · obtain ⟨b,m,lo,hi,hb,l,rfl⟩ := e
    obtain ⟨w,y,hw,lw,fw,hy,ly,fy⟩ := special b m lo hi hb l
    have ex : ∃ z : ℕ, 0 < z ∧ IsFibbinary (w*z) := ⟨y,hy,fy⟩
    have f := Nat.find_spec ex
    have lim := (Nat.find_min' ex ⟨hy,fy⟩).trans ly
    obtain ⟨c,hc,lc,fc⟩ := hD _ lim ⟨w,hw,f.2⟩
    exact ⟨w,Nat.find ex,c,hw,lw,fw,f.1,f.2,fun j hj fj =>
      Nat.find_min' ex ⟨hj,fj⟩,hc,le_max_of_le_right lc,fc⟩
  · obtain ⟨w,z,c,hw,lw,fw,hz,fz,hmin,hc,lc,fc⟩ :=
      hC u ((le_max_left _ _).trans_lt hu) hr hne hm
        (fun b m lo hi hb l eq => e ⟨b,m,lo,hi,hb,l,eq⟩)
    exact ⟨w,z,c,hw,lw,fw,hz,fz,hmin,hc,le_max_of_le_left lc,fc⟩

end OMA.R_oeis_a269363_R2_H2_R1_H2_R1_H2_R1
