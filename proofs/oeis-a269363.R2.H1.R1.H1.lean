import OMAReductions.R_oeis_a269363_R2_H1_R1
import Mathlib

/-!
# A spaced repunit as a common neighbor

Use the construction in the parent reduction, which credits desk
note 512491. Taking the block length to be a sufficiently large
multiple of φ(u) allows the same construction to handle any odd
fibbinary factor. A spare zero at the top of each block prevents
adjacent set bits across boundaries.
-/

namespace Spaced
open OMA.S_oeis_a269363

private lemma join {a b k : ℕ} (ha : IsFibbinary a) (hb : IsFibbinary b)
    (small : a < 2 ^ k) : IsFibbinary (a + 2 ^ (k+1) * b) := by
  have sm : a < 2 ^ (k+1) := small.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have low (j : ℕ) (hj : j < k+1) :
      (a + 2^(k+1)*b).testBit j = a.testBit j := by
    have e := Nat.testBit_mod_two_pow (a + 2^(k+1)*b) (k+1) j
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt sm, hj] using e.symm
  have high (j : ℕ) :
      (a + 2^(k+1)*b).testBit (j+(k+1)) = b.testBit j := by
    rw [Nat.testBit_add, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt sm, zero_add]
  intro i
  rcases lt_trichotomy i k with h|rfl|h
  · rw [low i (by omega),low (i+1) (by omega)]
    exact ha i
  · rw [low i (by omega),Nat.testBit_lt_two_pow small]
    simp
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ i by omega)
    rw [add_comm (k+1) j,show j+(k+1)+1=(j+1)+(k+1) by omega,high,high]
    exact hb j

private def rep (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + B * rep B n

private lemma repeat_blocks {a k : ℕ} (ha : IsFibbinary a)
    (small : a < 2^k) (n : ℕ) : IsFibbinary (a * rep (2^(k+1)) n) := by
  induction n with
  | zero =>
    simp [rep,IsFibbinary]
  | succ n ih =>
    rw [rep, mul_add, mul_one, mul_left_comm a]
    exact join ha ih small

private lemma divides {u B : ℕ} (e : B ≡ 1 [MOD u]) : u ∣ rep B u := by
  have h (n : ℕ) : rep B n ≡ n [MOD u] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [rep, Nat.add_comm n 1]
      simpa only [one_mul] using (Nat.ModEq.refl 1).add (e.mul ih)
  exact ((h u).dvd_iff (dvd_refl _)).mpr (dvd_refl _)

theorem common (u a : ℕ) (hu : u % 4 = 3) (ha : a % 4 = 1) (hf : IsFibbinary a) :
    ∃ z : ℕ, z % 4 = 3 ∧ IsFibbinary (u*z) ∧ IsFibbinary (u*a*z) := by
  have up : u > 0 := by omega
  have co : Nat.Coprime 2 u := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have tp := Nat.totient_pos.mpr up
  obtain ⟨k, hk⟩ : ∃ k, u.totient*(a+2) = k+1 := by
    have h : 0 < u.totient*(a+2) := by positivity
    exact ⟨u.totient*(a+2)-1,by omega⟩
  have ak : a+2 ≤ k+1 := by
    rw [← hk]
    exact Nat.le_mul_of_pos_left _ tp
  have al : a < 2^k := lt_of_le_of_lt (by omega : a ≤ k) Nat.lt_two_pow_self
  have ol : 1 < 2^k := by omega
  have mo : 2^(k+1) ≡ 1 [MOD u] := by
    rw [← hk,pow_mul]
    simpa using Nat.ModEq.pow (a+2) (Nat.ModEq.pow_totient co)
  obtain ⟨z,hz⟩ := divides mo
  have h4 : 4 ∣ 2^(k+1) := by
    exact pow_dvd_pow 2 (by omega : 2 ≤ k+1)
  have last : rep (2^(k+1)) u % 4 = 1 := by
    cases u with
    | zero => omega
    | succ m =>
      rw [rep,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h4 _)]
  rw [hz,Nat.mul_mod,hu] at last
  refine ⟨z,by omega,?_,?_⟩
  · have one : IsFibbinary 1 := by
      intro i
      rw [Nat.testBit_lt_two_pow (show 1 < 2^(i+1) by
        exact lt_of_le_of_lt (by omega : 1 ≤ i+1) Nat.lt_two_pow_self)]
      simp
    rw [← hz]
    simpa using repeat_blocks one ol u
  · rw [mul_comm u a,mul_assoc,← hz]
    exact repeat_blocks hf al u

end Spaced

theorem OMA.solution : OMA.R_oeis_a269363_R2_H1_R1.H1 := Spaced.common
