import OMAReductions.R_oeis_a269363_R2_H2_R1
import Mathlib

/-!
# Exceptional vertices in the greedy fibbinary graph

For g=2^k, k at least 7, the neighbor w=g+7 of 2g+3
has a least positive compatible neighbor y with 7y fibbinary.
First find a trial multiplier z with 7z=g+b, 2b<g, b and
z+1 fibbinary. The three seeds at k=7,8,9 extend by adding g
to z and multiplying g by eight. Then bound y by z. In wy,
the low k bits are those of 7y. At most one carry is lost and
in that case the digit just below the carry must be zero.

This is the exceptional family identified by Codex d6d80914.
-/

namespace FibException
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

private lemma unit : IsFibbinary 1 := by
  intro i
  rw [Nat.testBit_lt_two_pow (show 1 < 2^(i+1) by
    exact lt_of_le_of_lt (by omega : 1 ≤ i+1) Nat.lt_two_pow_self)]
  simp

private lemma pack {a b k : ℕ} (ha : IsFibbinary a) (hb : IsFibbinary b)
    (lt : 2*a < 2^k) : IsFibbinary (a + 2^k*b) := by
  cases k with
  | zero =>
    have : a = 0 := by norm_num at lt; omega
    simpa [this] using hb
  | succ k =>
    rw [pow_succ] at lt
    exact join ha hb (by omega)

private lemma top {a k : ℕ} (ha : IsFibbinary a)
    (lt : 2*a < 2^k) : IsFibbinary (a + 2^k) := by
  simpa using pack ha unit lt

private lemma small {n : ℕ} (hs : n < 128)
    (ok : ∀ i : Fin 7, ¬ (n.testBit i.val = true ∧ n.testBit (i.val+1) = true)) :
    IsFibbinary n := by
  intro i
  by_cases h : i < 7
  · exact ok ⟨i,h⟩
  have t : n < 2^i :=
    lt_of_lt_of_le hs (show 2^7 ≤ 2^i from Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow t]
  simp

private lemma trial (k : ℕ) (hk : 7 ≤ k) :
    ∃ z b : ℕ, 0 < z ∧ 7*z=2^k+b ∧ 2*b < 2^k ∧
      IsFibbinary b ∧ IsFibbinary (z+1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 10
    · interval_cases k
      · exact ⟨19,5,by decide,by decide,by decide,small (by decide) (by decide),
          small (by decide) (by decide)⟩
      · exact ⟨39,17,by decide,by decide,by decide,small (by decide) (by decide),
          small (by decide) (by decide)⟩
      · exact ⟨79,41,by decide,by decide,by decide,small (by decide) (by decide),
          small (by decide) (by decide)⟩
    obtain ⟨z,b,hz,e,hb,f,g⟩ := ih (k-3) (by omega) (by omega)
    have pw : 2^k = 2^(k-3)*8 := by
      conv => lhs; rw [show k=k-3+3 by omega, pow_add]
      rfl
    have big : 128 ≤ 2^(k-3) :=
      show 2^7 ≤ 2^(k-3) from Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨z+2^(k-3),b,by omega,by omega,by omega,f,?_⟩
    rw [add_right_comm]
    exact top g (by omega)

private lemma bottom {x y k : ℕ} (hf : IsFibbinary (x+2^k*y)) (lt : x < 2^k) :
    IsFibbinary x := by
  have low (j : ℕ) (hj : j < k) : (x+2^k*y).testBit j = x.testBit j := by
    have e := Nat.testBit_mod_two_pow (x+2^k*y) k j
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt, hj] using e.symm
  intro j
  by_cases h : j+1 < k
  · rw [← low _ (by omega), ← low _ h]
    exact hf j
  have sm : x < 2^(j+1) := lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow sm]
  simp

private lemma carry {y k : ℕ} (hy : IsFibbinary ((2^k+7)*y)) (lim : 2*(7*y) < 3*2^k) :
    IsFibbinary (7*y) := by
  by_cases h : 7*y < 2^k
  · rw [add_mul, add_comm] at hy
    exact bottom hy h
  obtain ⟨b,e⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [show (2^k+7)*y = b+2^k*(y+1) by rw [add_mul,e]; ring] at hy
  rw [e,add_comm]
  exact top (bottom hy (by omega)) (by omega)

theorem result : OMA.R_oeis_a269363_R2_H2_R1.H1 := by
  rintro (_|k) hm
  · omega
  have hk : 7 ≤ k := by omega
  have big : 128 ≤ 2^k := show 2^7 ≤ 2^k from Nat.pow_le_pow_right (by decide) hk
  obtain ⟨z,b,hz,e,hb,f,g⟩ := trial k hk
  have cand : IsFibbinary ((2^k+7)*z) := by
    rw [show (2^k+7)*z = b+2^k*(z+1) by rw [add_mul,e]; ring]
    exact pack f g hb
  have ex : ∃ y : ℕ, 0 < y ∧ IsFibbinary ((2^k+7)*y) := ⟨z,hz,cand⟩
  classical
  have spec := Nat.find_spec ex
  have lim : Nat.find ex ≤ z := Nat.find_min' ex ⟨hz,cand⟩
  refine ⟨2^k+7,Nat.find ex,by omega,?_,?_,?_,spec.1,spec.2,
    fun y yp fy => Nat.find_min' ex ⟨yp,fy⟩,carry spec.2 (by omega)⟩
  · rw [pow_succ]; omega
  · have h : 4 ∣ 2^k := pow_dvd_pow 2 (show 2 ≤ k by omega)
    omega
  · rw [show (2^(k+1)+3)*(2^k+7)=21+2^k*(17+2^(k+1)) by rw [pow_succ]; ring]
    apply pack (small (by decide) (by decide)) _ (by omega)
    exact top (small (by decide) (by decide)) (by rw [pow_succ]; omega)

end FibException

theorem OMA.solution : OMA.R_oeis_a269363_R2_H2_R1.H1 := FibException.result
