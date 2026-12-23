import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
Split the vertices into the two ends of the heavy edge, their punctured
neighborhoods, and the remaining vertices. The fractional half-set tests
for these five blocks exceed the edge budget in every allowed order.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

/- The cuts are constant on the two roots, their punctured neighborhoods, and the remainder. -/
set_option maxHeartbeats 5000000 in
private lemma finiteCuts (n a b r : ℕ) (p q t s : ℚ)
    (hn : 12 ≤ n) (hN : n ≤ 25) (hab : a ≤ b) (hheavy : n < 2*(a+b))
    (hmin : 93*n < 500*a) (hmax : 200*b < 69*n) (hupper : 8*(a+b) < 5*n)
    (hr : a+b+r = n) (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (he : p + q + t + s + a + b - 1 ≤ ((n^2/9 : ℕ) : ℚ))
    (cut : ∀ (u v X Y Z : ℚ),
      0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ X → X ≤ 1 → 0 ≤ Y → Y ≤ 1 →
      0 ≤ Z → Z ≤ 1 →
      ((n/2 : ℕ) : ℚ) ≤ u+v+X*(a-1)+Y*(b-1)+Z*r →
      (n : ℚ)^2 < 50*(u*v+u*X*(a-1)+v*Y*(b-1)+X*Y*p+X*Z*q+Y*Z*t+Z^2*s)) :
    False := by
  interval_cases n
  · have hcases : (a = 3 ∧ b = 4) := by
      omega
    rcases hcases with ⟨rfl,rfl⟩
    · have er : r = 5 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 (1/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (3/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (4/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
  · have hcases : (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 4) := by
      omega
    rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have er : r = 6 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 1 1 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 1 0 0 1 (1/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (2/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 5 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (4/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
  · have hcases : (a = 4 ∧ b = 4) := by
      omega
    rcases hcases with ⟨rfl,rfl⟩
    · have er : r = 6 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 (1/6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (5/6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
  · have hcases : (a = 3 ∧ b = 5) ∨ (a = 4 ∧ b = 4) ∨ (a = 4 ∧ b = 5) := by
      omega
    rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have er : r = 7 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 1 1 0 (4/7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 1 0 0 1 (2/7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (5/7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 7 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 (1/7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (3/7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (3/7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (5/7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 6 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (1/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (5/6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
  · have hcases : (a = 4 ∧ b = 5) := by
      omega
    rcases hcases with ⟨rfl,rfl⟩
    · have er : r = 7 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 (1/7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (4/7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (3/7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (6/7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
  · have hcases : (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 5) := by
      omega
    rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have er : r = 8 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 (1/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (3/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (3/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 7 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (3/7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (3/7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (6/7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
  · have hcases : (a = 4 ∧ b = 6) ∨ (a = 5 ∧ b = 5) ∨ (a = 5 ∧ b = 6) := by
      omega
    rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have er : r = 8 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 (1/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (5/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (3/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (7/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 8 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 (1/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (7/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 7 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (4/7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (3/7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      linarith only [he, hp, hq, ht, hs, c0, c1, c2]
  · have hcases : (a = 4 ∧ b = 6) ∨ (a = 5 ∧ b = 5) ∨ (a = 5 ∧ b = 6) := by
      omega
    rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have er : r = 9 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 (1/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (5/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (1/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (7/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 9 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 (1/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (4/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (4/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (7/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 8 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (3/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (7/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
  · have hcases : (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 6) := by
      omega
    rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have er : r = 9 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 (1/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (5/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (4/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (8/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 8 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      linarith only [he, hp, hq, ht, hs, c0, c1, c2]
  · have hcases : (a = 4 ∧ b = 7) ∨ (a = 5 ∧ b = 6) ∨ (a = 5 ∧ b = 7) ∨ (a = 6 ∧ b = 6) ∨ (a = 6 ∧ b = 7) := by
      omega
    rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have er : r = 10 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 1 1 0 (3/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 1 0 0 1 (3/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (4/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 10 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 (1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (4/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 9 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (5/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (1/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (8/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 9 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (4/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (4/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (8/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 8 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 (4/5) 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (3/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
  · have hcases : (a = 5 ∧ b = 7) ∨ (a = 6 ∧ b = 6) ∨ (a = 6 ∧ b = 7) := by
      omega
    rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have er : r = 10 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 (1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (3/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (9/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 10 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 (1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (9/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 9 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (5/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (4/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      linarith only [he, hp, hq, ht, hs, c0, c1, c2]
  · have hcases : (a = 5 ∧ b = 7) ∨ (a = 6 ∧ b = 6) ∨ (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 7) := by
      omega
    rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have er : r = 11 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 (1/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (6/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (4/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (9/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 11 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 (1/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (5/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (5/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (9/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 10 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (9/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 9 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 (5/6) 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (4/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (4/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
  · have hcases : (a = 5 ∧ b = 8) ∨ (a = 6 ∧ b = 7) ∨ (a = 6 ∧ b = 8) ∨ (a = 7 ∧ b = 7) := by
      omega
    rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have er : r = 11 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 (1/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (7/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (4/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (10/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 11 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 (1/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (6/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (5/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (10/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 10 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (3/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      linarith only [he, hp, hq, ht, hs, c0, c1, c2]
    · have er : r = 10 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      linarith only [he, hp, hq, ht, hs, c0, c1, c2]
  · have hcases : (a = 5 ∧ b = 8) ∨ (a = 6 ∧ b = 7) ∨ (a = 6 ∧ b = 8) ∨ (a = 7 ∧ b = 7) ∨ (a = 7 ∧ b = 8) := by
      omega
    rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have er : r = 12 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 (1/12) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (7/12) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (1/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (5/6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 12 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 (1/12) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (5/12) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (5/6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 11 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (6/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (4/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (10/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 11 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (5/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (5/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 (10/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
    · have er : r = 10 := by omega
      subst r
      norm_num at he
      have c0 := cut 0 0 (5/6) 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c0
      have c1 := cut 0 1 1 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c1
      have c2 := cut 1 0 0 1 (2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c2
      have c3 := cut 1 1 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at c3
      linarith only [he, hp, hq, ht, hs, c0, c1, c2, c3]
private def block {V : Type} [Fintype V] (c : V → Fin 5) (i : Fin 5) : Finset V :=
  univ.filter fun x => c x = i

private def across {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℚ :=
  ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0

private lemma across_comm {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : across G A B = across G B A := by
  unfold across
  rw [Finset.sum_comm]
  simp only [G.adj_comm]

private lemma across_zero {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (h : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) : across G A B = 0 := by
  exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => if_neg (h x hx y hy)

private lemma block_sum {V : Type} [Fintype V] (c : V → Fin 5) (w : Fin 5 → ℚ) :
    (∑ x, w (c x)) = ∑ i, (block c i).card * w i := by
  rw [← sum_fiberwise univ c (fun x => w (c x))]
  apply sum_congr rfl
  intro i _
  change ∑ x ∈ block c i, w (c x) = _
  calc
    _ = ∑ _ ∈ block c i, w i := by
      refine sum_congr rfl fun x hx => ?_
      rw [(mem_filter.mp hx).2]
    _ = _ := by simp

private lemma block_score {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Fin 5) (w : Fin 5 → ℚ) :
    (∑ x, ∑ y, if G.Adj x y then w (c x) * w (c y) else 0) =
      ∑ i, ∑ j, w i * w j * across G (block c i) (block c j) := by
  rw [← sum_fiberwise univ c (fun x => ∑ y, if G.Adj x y then w (c x)*w (c y) else 0)]
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ x ∈ block c i, ∑ j, ∑ y ∈ block c j,
        if G.Adj x y then w i*w j else 0 := by
      apply sum_congr rfl
      intro x hx
      change x ∈ block c i at hx
      rw [(mem_filter.mp hx).2]
      rw [← sum_fiberwise univ c (fun y => if G.Adj x y then w i*w (c y) else 0)]
      apply sum_congr rfl
      intro j _
      refine sum_congr rfl fun y hy => ?_
      change y ∈ block c j at hy
      rw [(mem_filter.mp hy).2]
    _ = _ := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro j _
      simp only [across, mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      split <;> simp_all

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro V _ G _ u v n e N d E R hTF hn hN _ he _ _ _ _ _ _ _ _ hmax _ hupper
    huv hab hheavy hmin _ _ _ _ _ _ _ f _ _ _ _ _ _ _ hcut
  classical
  let c (x : V) : Fin 5 :=
    if x = u then 0 else if x = v then 1 else if G.Adj u x then 2 else
    if G.Adj v x then 3 else 4
  have hdisj {x : V} (hx : G.Adj u x) (hy : G.Adj v x) : False :=
    not_adj_of_cliqueFree_three hTF huv hy hx
  have c0 (x : V) : c x = 0 ↔ x = u := by
    unfold c
    split_ifs <;> simp_all
  have c1 (x : V) : c x = 1 ↔ x = v := by
    unfold c
    split_ifs <;> simp_all [huv.ne, huv.ne.symm]
  have c2 (x : V) : c x = 2 ↔ G.Adj u x ∧ x ≠ v := by
    unfold c
    split_ifs <;> simp_all [huv.ne, huv.ne.symm]
  have c3 (x : V) : c x = 3 ↔ G.Adj v x ∧ x ≠ u := by
    unfold c
    split_ifs <;> simp_all [huv.ne, huv.ne.symm, hdisj]
  have c4u (x : V) (hx : x ∈ block c 4) : ¬ G.Adj u x := by
    have hh := (mem_filter.mp hx).2
    dsimp [c] at hh
    split_ifs at hh <;> simp_all
  have c4v (x : V) (hx : x ∈ block c 4) : ¬ G.Adj v x := by
    have hh := (mem_filter.mp hx).2
    dsimp [c] at hh
    split_ifs at hh <;> simp_all
  have b0 : block c 0 = {u} := by ext x; simp [block, c0]
  have b1 : block c 1 = {v} := by ext x; simp [block, c1]
  have b2 : block c 2 = ((G.neighborSet u).toFinset).erase v := by
    ext x
    simp [block, c2, and_comm]
  have b3 : block c 3 = ((G.neighborSet v).toFinset).erase u := by
    ext x
    simp [block, c3, and_comm]
  have ha2 : (block c 2).card + 1 = d u := by
    rw [b2, card_erase_add_one (show v ∈ (G.neighborSet u).toFinset by simpa using huv)]
    exact (Set.ncard_eq_toFinset_card' (G.neighborSet u)).symm
  have hb3 : (block c 3).card + 1 = d v := by
    rw [b3, card_erase_add_one (show u ∈ (G.neighborSet v).toFinset by simpa using huv.symm)]
    exact (Set.ncard_eq_toFinset_card' (G.neighborSet v)).symm
  let r := (block c 4).card
  have hr : d u + d v + r = n := by
    have h := sum_fiberwise (univ : Finset V) c (fun _ => (1 : ℕ))
    change (∑ i, ∑ _ ∈ block c i, (1 : ℕ)) = _ at h
    simp [Fin.sum_univ_five, b0, b1] at h
    change d u + d v + (block c 4).card = Fintype.card V
    omega
  have h02 (x : V) (hx : x ∈ block c 2) : G.Adj u x :=
    ((c2 x).mp (mem_filter.mp hx).2).1
  have h13 (x : V) (hx : x ∈ block c 3) : G.Adj v x :=
    ((c3 x).mp (mem_filter.mp hx).2).1
  have z00 : across G (block c 0) (block c 0) = 0 := by simp [b0, across]
  have z11 : across G (block c 1) (block c 1) = 0 := by simp [b1, across]
  have z12 : across G (block c 1) (block c 2) = 0 := by
    rw [b1]
    apply across_zero
    intro x hx y hy
    rw [mem_singleton.mp hx]
    exact fun h => not_adj_of_cliqueFree_three hTF huv h (h02 y hy)
  have z03 : across G (block c 0) (block c 3) = 0 := by
    rw [b0]
    apply across_zero
    intro x hx y hy
    rw [mem_singleton.mp hx]
    exact fun h => not_adj_of_cliqueFree_three hTF huv.symm h (h13 y hy)
  have z04 : across G (block c 0) (block c 4) = 0 := by
    rw [b0]
    apply across_zero
    intro x hx y hy
    rw [mem_singleton.mp hx]
    exact c4u y hy
  have z14 : across G (block c 1) (block c 4) = 0 := by
    rw [b1]
    apply across_zero
    intro x hx y hy
    rw [mem_singleton.mp hx]
    exact c4v y hy
  have z22 : across G (block c 2) (block c 2) = 0 :=
    across_zero G _ _ fun x hx y hy h => not_adj_of_cliqueFree_three hTF (h02 x hx) h (h02 y hy)
  have z33 : across G (block c 3) (block c 3) = 0 :=
    across_zero G _ _ fun x hx y hy h => not_adj_of_cliqueFree_three hTF (h13 x hx) h (h13 y hy)
  have a01 : across G (block c 0) (block c 1) = 1 := by simp only [b0, b1, across, sum_singleton, if_pos huv]
  have a02 : across G (block c 0) (block c 2) = (d u : ℚ) - 1 := by
    rw [b0, across, sum_singleton]
    have eq : (∑ x ∈ block c 2, if G.Adj u x then (1 : ℚ) else 0) =
        (block c 2).card := by
      calc
        _ = ∑ _ ∈ block c 2, (1 : ℚ) := sum_congr rfl fun x hx => if_pos (h02 x hx)
        _ = _ := by simp
    rw [eq]
    exact eq_sub_of_add_eq (by exact_mod_cast ha2)
  have a13 : across G (block c 1) (block c 3) = (d v : ℚ) - 1 := by
    rw [b1, across, sum_singleton]
    have eq : (∑ x ∈ block c 3, if G.Adj v x then (1 : ℚ) else 0) =
        (block c 3).card := by
      calc
        _ = ∑ _ ∈ block c 3, (1 : ℚ) := sum_congr rfl fun x hx => if_pos (h13 x hx)
        _ = _ := by simp
    rw [eq]
    exact eq_sub_of_add_eq (by exact_mod_cast hb3)
  let p := across G (block c 2) (block c 3)
  let q := across G (block c 2) (block c 4)
  let t := across G (block c 3) (block c 4)
  let s := across G (block c 4) (block c 4) / 2
  have hscore (w : Fin 5 → ℚ) :
      (∑ x, ∑ y, if G.Adj x y then w (c x)*w (c y) else 0) =
        2 * (w 0*w 1 + w 0*w 2*(d u-1) + w 1*w 3*(d v-1) +
             w 2*w 3*p + w 2*w 4*q + w 3*w 4*t + (w 4)^2*s) := by
    rw [block_score]
    simp only [Fin.sum_univ_five]
    rw [across_comm G (block c 1) (block c 0), across_comm G (block c 2) (block c 0),
      across_comm G (block c 3) (block c 0), across_comm G (block c 4) (block c 0),
      across_comm G (block c 2) (block c 1), across_comm G (block c 3) (block c 1),
      across_comm G (block c 4) (block c 1), across_comm G (block c 3) (block c 2),
      across_comm G (block c 4) (block c 2), across_comm G (block c 4) (block c 3)]
    simp only [z00,z11,z12,z03,z04,z14,z22,z33,a01,a02,a13,p,q,t,s]
    ring
  have heq : p+q+t+s+(d u : ℚ)+(d v : ℚ)-1 = (e : ℚ) := by
    have ht := hscore (fun _ => 1)
    have hh : (∑ x, ∑ y, if G.Adj x y then (1 : ℚ) else 0) = 2*(e : ℚ) := by
      have h (x : V) : (∑ y, if G.Adj x y then (1 : ℚ) else 0) = (d x : ℚ) := by
        exact_mod_cast (show (∑ y, if G.Adj x y then (1 : ℕ) else 0) = d x by
          rw [← Finset.card_filter]
          exact (ncard_neighborSet_eq_card_filter G x).symm)
      simp_rw [h]
      exact_mod_cast (two_mul_edgeSet_ncard G).symm
    simp only [one_mul, mul_one, one_pow] at ht
    rw [hh] at ht
    linarith only [ht]
  have nonneg (A B : Finset V) : 0 ≤ across G A B := by
    apply sum_nonneg
    intro x _
    apply sum_nonneg
    intro y _
    split <;> norm_num
  refine finiteCuts n (d u) (d v) r p q t s hn hN hab hheavy hmin (hmax v)
    (hupper u v huv) hr (nonneg _ _) (nonneg _ _) (nonneg _ _)
    (div_nonneg (nonneg _ _) (by norm_num)) ?_ ?_
  · rw [heq]
    exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 9)).mpr (by simpa [mul_comm] using he)
  · intro U W X Y Z hU hU' hW hW' hX hX' hY hY' hZ hZ' hm
    let w : Fin 5 → ℚ := ![U,W,X,Y,Z]
    have hw0 : w 0 = U := rfl
    have hw1 : w 1 = W := rfl
    have hw2 : w 2 = X := rfl
    have hw3 : w 3 = Y := rfl
    have hw4 : w 4 = Z := rfl
    have hw (i : Fin 5) : 0 ≤ w i ∧ w i ≤ 1 := by
      fin_cases i
      · exact ⟨hU,hU'⟩
      · exact ⟨hW,hW'⟩
      · exact ⟨hX,hX'⟩
      · exact ⟨hY,hY'⟩
      · exact ⟨hZ,hZ'⟩
    have hmass : ((n/2 : ℕ) : ℚ) ≤ ∑ x, w (c x) := by
      rw [block_sum, Fin.sum_univ_five]
      simp only [hw0,hw1,hw2,hw3,hw4,b0,b1,card_singleton,Nat.cast_one,one_mul]
      have ha : ((block c 2).card : ℚ) = (d u : ℚ) - 1 :=
        eq_sub_of_add_eq (by exact_mod_cast ha2)
      have hb : ((block c 3).card : ℚ) = (d v : ℚ) - 1 :=
        eq_sub_of_add_eq (by exact_mod_cast hb3)
      rw [ha,hb,show (block c 4).card = r from rfl]
      convert hm using 1 <;> ring
    have hh := hcut (fun x => w (c x)) (fun x => hw (c x)) hmass
    rw [hscore] at hh
    simp only [hw0,hw1,hw2,hw3,hw4] at hh
    linarith only [hh]
