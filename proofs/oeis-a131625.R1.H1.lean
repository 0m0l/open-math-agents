import OMAReductions.R_oeis_a131625_R1
import Mathlib

-- Step oeis-a131625.R1.H1: 3^59 has no digit 2 (full kernel digit walk); for 59 < k <= 50000 a digit 2 occurs among the last 200 decimal digits of 3^k (structural digit walk, in chunks) (26 kernel chunks).

namespace OMAHelp_dg

/-- Scan the low-order base-`b` digits of `x` (at most `f` of them), erasing each digit seen
from the list `t`; succeed once `t` is empty. -/
def scanL (b : ℕ) (t : List ℕ) (x : ℕ) : ℕ → Bool
  | 0 => t.isEmpty
  | f + 1 => if t.isEmpty then true else if x = 0 then false else scanL b (t.erase (x % b)) (x / b) f

lemma scanL_spec (b : ℕ) (hb : 1 < b) : ∀ f t x, scanL b t x f = true → ∀ d ∈ t, d ∈ Nat.digits b x := by
  intro f
  induction f with
  | zero =>
    intro t x h d hd
    simp only [scanL, List.isEmpty_iff] at h
    subst h
    simp at hd
  | succ f ih =>
    intro t x h d hd
    simp only [scanL] at h
    split_ifs at h with h1 h2
    · rw [List.isEmpty_iff] at h1
      subst h1
      simp at hd
    · rw [Nat.digits_def' hb (Nat.pos_of_ne_zero h2)]
      by_cases hdx : d = x % b
      · subst hdx
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ h d ((List.mem_erase_of_ne hdx).2 hd))

lemma ext_range (Q : ℕ → Prop) (a C : ℕ) (h1 : ∀ n < a, Q n) (h2 : ∀ i < C, Q (a + i)) :
    ∀ n < a + C, Q n := by
  intro n hn
  by_cases h : n < a
  · exact h1 n h
  · have := h2 (n - a) (by omega)
    rwa [show a + (n - a) = n by omega] at this

/-- Check that no base-`b` digit of `x` equals `d`, walking at most `f` digits. -/
def noD (b d x : ℕ) : ℕ → Bool
  | 0 => decide (x = 0)
  | f + 1 => if x = 0 then true else decide (x % b ≠ d) && noD b d (x / b) f

lemma noD_spec (b d : ℕ) (hb : 1 < b) : ∀ f x, noD b d x f = true → d ∉ Nat.digits b x := by
  intro f
  induction f with
  | zero =>
    intro x h
    simp only [noD, decide_eq_true_eq] at h
    subst h
    simp
  | succ f ih =>
    intro x h
    simp only [noD] at h
    split_ifs at h with h1
    · subst h1
      simp
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [Nat.digits_def' hb (Nat.pos_of_ne_zero h1)]
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => h.1 e.symm, ih _ h.2⟩

end OMAHelp_dg

namespace OMAHelp_ck

open OMAHelp_dg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck1 : ∀ i < 60, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (0 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck2 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (60 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck3 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (2060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck4 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (4060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck5 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (6060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck6 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (8060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck7 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (10060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck8 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (12060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck9 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (14060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck10 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (16060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck11 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (18060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck12 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (20060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck13 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (22060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck14 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (24060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck15 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (26060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck16 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (28060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck17 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (30060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck18 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (32060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck19 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (34060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck20 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (36060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck21 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (38060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck22 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (40060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck23 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (42060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck24 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (44060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck25 : ∀ i < 2000, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (46060 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck26 : ∀ i < 1941, ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) (48060 + i) := by decide +kernel

end OMAHelp_ck

open OMAHelp_dg in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem OMA.solution : OMA.R_oeis_a131625_R1.H1 := by
  have r0 : ∀ n < 0, (fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true) n := fun n h => absurd h (by omega)
  have r1 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 0 60 r0 OMAHelp_ck.ck1
  have r2 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 60 2000 r1 OMAHelp_ck.ck2
  have r3 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 2060 2000 r2 OMAHelp_ck.ck3
  have r4 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 4060 2000 r3 OMAHelp_ck.ck4
  have r5 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 6060 2000 r4 OMAHelp_ck.ck5
  have r6 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 8060 2000 r5 OMAHelp_ck.ck6
  have r7 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 10060 2000 r6 OMAHelp_ck.ck7
  have r8 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 12060 2000 r7 OMAHelp_ck.ck8
  have r9 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 14060 2000 r8 OMAHelp_ck.ck9
  have r10 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 16060 2000 r9 OMAHelp_ck.ck10
  have r11 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 18060 2000 r10 OMAHelp_ck.ck11
  have r12 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 20060 2000 r11 OMAHelp_ck.ck12
  have r13 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 22060 2000 r12 OMAHelp_ck.ck13
  have r14 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 24060 2000 r13 OMAHelp_ck.ck14
  have r15 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 26060 2000 r14 OMAHelp_ck.ck15
  have r16 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 28060 2000 r15 OMAHelp_ck.ck16
  have r17 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 30060 2000 r16 OMAHelp_ck.ck17
  have r18 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 32060 2000 r17 OMAHelp_ck.ck18
  have r19 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 34060 2000 r18 OMAHelp_ck.ck19
  have r20 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 36060 2000 r19 OMAHelp_ck.ck20
  have r21 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 38060 2000 r20 OMAHelp_ck.ck21
  have r22 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 40060 2000 r21 OMAHelp_ck.ck22
  have r23 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 42060 2000 r22 OMAHelp_ck.ck23
  have r24 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 44060 2000 r23 OMAHelp_ck.ck24
  have r25 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 46060 2000 r24 OMAHelp_ck.ck25
  have r26 := ext_range ((fun k => 59 < k → scanL 10 [2] (3 ^ k) 200 = true)) 48060 1941 r25 OMAHelp_ck.ck26
  have key : ∀ k < 50001, 59 < k → scanL 10 [2] (3 ^ k) 200 = true := fun n hn => r26 n (by omega)
  refine ⟨noD_spec 10 2 (by norm_num) 100 _ (by decide +kernel), fun k h1 h2 => ?_⟩
  exact scanL_spec 10 (by norm_num) 200 [2] _ (key k (by omega) h1) 2 List.mem_cons_self
