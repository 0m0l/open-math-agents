import OMAReductions.R_oeis_a243891_R1
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Data.Nat.Prime.Factorial

-- Step oeis-a243891.R1.H1: remaining inputs in the interval [1,100].
-- Credit: @mikkolaaks0
open OMA.S_oeis_a243891
namespace SmallExponents

/- Only eighteen possible exponents survive the hypotheses. This bound
uses the side conditions and coprimality with 162! for primes above 162. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private theorem remaining (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 100) :
    n % 3 ≠ 1 → n % 7 ≠ 2 → n ≠ 3 → n ≠ 11 → n ≠ 20 → n ≠ 21 →
    (f n).gcd (Nat.factorial 162) = 1 → f n ≠ 4253 →
    f n = 389 ∨ f n = 653 ∨ f n = 1061 ∨ f n = 1289 ∨
    f n = 1409 ∨ f n = 4649 ∨ f n = 5273 ∨ f n = 6869 ∨
    f n = 8933 ∨ f n = 9209 ∨ f n = 10061 ∨ f n = 10949 ∨
    f n = 13829 ∨ f n = 15569 ∨ f n = 16661 ∨ f n = 17033 ∨
    f n = 17789 ∨ f n = 24413 := by
  interval_cases n <;> decide +kernel

-- Each nonzero residue contradicts a necessary condition for primality.

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue24413 : ¬ LucasLehmerTest 24413 :=
  LucasLehmer.norm_num_ext.testFalseHelper 24413 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue17789 : ¬ LucasLehmerTest 17789 :=
  LucasLehmer.norm_num_ext.testFalseHelper 17789 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue17033 : ¬ LucasLehmerTest 17033 :=
  LucasLehmer.norm_num_ext.testFalseHelper 17033 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue16661 : ¬ LucasLehmerTest 16661 :=
  LucasLehmer.norm_num_ext.testFalseHelper 16661 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue15569 : ¬ LucasLehmerTest 15569 :=
  LucasLehmer.norm_num_ext.testFalseHelper 15569 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue13829 : ¬ LucasLehmerTest 13829 :=
  LucasLehmer.norm_num_ext.testFalseHelper 13829 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue10949 : ¬ LucasLehmerTest 10949 :=
  LucasLehmer.norm_num_ext.testFalseHelper 10949 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue10061 : ¬ LucasLehmerTest 10061 :=
  LucasLehmer.norm_num_ext.testFalseHelper 10061 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue9209 : ¬ LucasLehmerTest 9209 :=
  LucasLehmer.norm_num_ext.testFalseHelper 9209 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue8933 : ¬ LucasLehmerTest 8933 :=
  LucasLehmer.norm_num_ext.testFalseHelper 8933 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue6869 : ¬ LucasLehmerTest 6869 :=
  LucasLehmer.norm_num_ext.testFalseHelper 6869 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue5273 : ¬ LucasLehmerTest 5273 :=
  LucasLehmer.norm_num_ext.testFalseHelper 5273 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue4649 : ¬ LucasLehmerTest 4649 :=
  LucasLehmer.norm_num_ext.testFalseHelper 4649 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue1409 : ¬ LucasLehmerTest 1409 :=
  LucasLehmer.norm_num_ext.testFalseHelper 1409 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue1289 : ¬ LucasLehmerTest 1289 :=
  LucasLehmer.norm_num_ext.testFalseHelper 1289 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue1061 : ¬ LucasLehmerTest 1061 :=
  LucasLehmer.norm_num_ext.testFalseHelper 1061 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue653 : ¬ LucasLehmerTest 653 :=
  LucasLehmer.norm_num_ext.testFalseHelper 653 rfl (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue389 : ¬ LucasLehmerTest 389 :=
  LucasLehmer.norm_num_ext.testFalseHelper 389 rfl (by decide +kernel)

end SmallExponents

open SmallExponents in
theorem OMA.solution : OMA.R_oeis_a243891_R1.H1 := by
  intro n lo hi h3 h7 h₁ h₂ h₃ h₄ hp hn hm
  have t := lucas_lehmer_necessity (f n) (by unfold f; omega) hm
  have hsize : 162 < f n := by
    have : 3 ≤ n := by omega
    unfold f
    omega
  rcases remaining n lo hi h3 h7 h₁ h₂ h₃ h₄ (hp.coprime_factorial_of_lt hsize) hn with
    e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] at t
  · exact residue389 t
  · exact residue653 t
  · exact residue1061 t
  · exact residue1289 t
  · exact residue1409 t
  · exact residue4649 t
  · exact residue5273 t
  · exact residue6869 t
  · exact residue8933 t
  · exact residue9209 t
  · exact residue10061 t
  · exact residue10949 t
  · exact residue13829 t
  · exact residue15569 t
  · exact residue16661 t
  · exact residue17033 t
  · exact residue17789 t
  · exact residue24413 t
