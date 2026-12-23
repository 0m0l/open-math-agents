import OMAReductions.R_oeis_a208884_R1_H2_R1
import Mathlib

/-!
# Seven certified visits of the odd-part sequence A208884

Credit: @William7743 with OpenAI Codex.
Source: https://oeis.org/A208884 by Paul D. Hanna. The conjecture is due
to Ya-Ping Lu and the formal statement to Sudharsan Rajendiran.
This completes H1 of @kimihiro64's PR 325242, after @gblacher2's R1.

The numerical visits are consistent with much earlier computations.
See the OEIS comments, @TheBeems (discussion notes 2554945 and 2555093)
and @billylubanski (2408519) for related recurrences and experiments.
Here we certify only the seven equations required by this step.

Write b(i) = a(2*i+1). The intervening even index adds 2*i+2 to an odd
integer, so it requires no division. At the next index take the odd part
of b(i)+4*i+5. For x>0 the denominator is x - (x AND (x-1)). The proof
low_power identifies it with the full power of two in the definition.

Each check below is a closed natural-number equality verified by the
kernel. The endpoint is the next starting value. In all there are
512857 paired steps, with shared initial segments and a maximum of
32768 steps per check. The general assertion above 601 remains open.
-/

/-!
# Extract the odd part by clearing the last nonzero bit
-/

namespace OddJump

def peel (x : ℕ) : ℕ := x / (x - (x &&& (x-1)))

lemma odd_clear {x : ℕ} (h : x%2=1) : x &&& (x-1) = x-1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases i with
  | zero =>
    have even : (x-1)%2 ≠ 1 := by omega
    simp [Nat.testBit_zero,even]
  | succ i =>
    rw [Nat.testBit_succ,Nat.testBit_succ,show x/2=(x-1)/2 by omega]
    simp

lemma twice_clear (a : ℕ) :
    2*a &&& (2*a-1) = 2*(a &&& (a-1)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,
      show 2*a/2=a by omega,show (2*a-1)/2=a-1 by omega,
      show 2*(a &&& (a-1))/2=(a &&& (a-1)) by omega,Nat.testBit_and]

lemma low_power {x : ℕ} (pos : 0 < x) :
    x - (x &&& (x-1)) = 2^padicValNat 2 x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases dv : 2 ∣ x
    · obtain ⟨y,rfl⟩ := dv
      have yp : 0 < y := by omega
      let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [twice_clear,← Nat.mul_sub,ih y (by omega) yp,
        padicValNat.mul (by decide : (2:ℕ) ≠ 0) yp.ne',padicValNat_self,
        pow_add,pow_one]
    rw [odd_clear (by omega),padicValNat.eq_zero_of_not_dvd dv,pow_zero]
    omega

theorem peel_eq (x : ℕ) : peel x = x / 2^padicValNat 2 x := by
  by_cases pos : 0 < x
  · rw [peel,low_power pos]
  simp [show x=0 by omega,peel]

lemma odd_kept {x : ℕ} (h : x%2=1) : peel x=x := by
  rw [peel_eq,padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ x),pow_zero,Nat.div_one]

lemma peel_odd {x : ℕ} (pos : 0 < x) : peel x % 2=1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases dv : 2 ∣ x
    · obtain ⟨y,rfl⟩ := dv
      have yp : 0 < y := by omega
      have e : peel (2*y)=peel y := by
        rw [peel,peel,twice_clear,← Nat.mul_sub,Nat.mul_div_mul_left _ _ (by decide)]
      rw [e]
      exact ih y (by omega) yp
    rw [odd_kept (by omega)]
    omega

end OddJump

/-!
# Two consecutive odd-part additions give one jump
-/

namespace OddJump

def run (i x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => peel (run i x k + (4*(i+k)+5))

theorem run_correct (b : ℕ → ℕ)
    (h : ∀ i : ℕ, b (i+1)=peel (b i+(4*i+5)))
    (i x k : ℕ) (hi : b i=x) : b (i+k)=run i x k := by
  induction k with
  | zero => exact hi
  | succ k ih => rw [← Nat.add_assoc,h,ih,run]

theorem all_odd (a : ℕ → ℕ)
    (one : a 1=1)
    (step : ∀ n : ℕ, 1 ≤ n → a (n+1)=peel (a n+(n+1))) (i : ℕ) :
    a (i+1)%2=1 := by
  cases i with
  | zero => rw [one]
  | succ i =>
    rw [step (i+1) (by omega)]
    exact peel_odd (by omega)

theorem compressed (a : ℕ → ℕ)
    (one : a 1=1)
    (step : ∀ n : ℕ, 1 ≤ n → a (n+1)=peel (a n+(n+1))) (i : ℕ) :
    a (2*(i+1)+1)=peel (a (2*i+1)+(4*i+5)) := by
  have oi := all_odd a one step (2*i)
  have e : (a (2*i+1)+(2*i+1+1))%2=1 := by omega
  rw [show 2*(i+1)+1=2*i+1+1+1 by omega,step _ (by omega),step _ (by omega),
    odd_kept e,show a (2*i+1)+(2*i+1+1)+(2*i+1+1+1)=a (2*i+1)+(4*i+5) by omega]

end OddJump

/-!
# Checked intervals ending at the seven requested odd positions
-/

namespace OddJump

theorem check_10127 : run 0 1 10127 = 407 := by decide +kernel

theorem check_10340 : run 10127 407 213 = 325 := by decide +kernel

theorem check_34805 : run 10340 325 24465 = 569 := by decide +kernel

theorem check_67573 : run 34805 569 32768 = 56455 := by decide +kernel

theorem check_76979 : run 67573 56455 9406 = 511 := by decide +kernel

theorem check_109747 : run 76979 511 32768 = 348225 := by decide +kernel

theorem check_142515 : run 109747 348225 32768 = 226431 := by decide +kernel

theorem check_162029 : run 142515 226431 19514 = 363 := by decide +kernel

theorem check_194797 : run 162029 363 32768 = 757015 := by decide +kernel

theorem check_197234 : run 194797 757015 2437 = 593 := by decide +kernel

theorem check_230002 : run 197234 593 32768 = 8077 := by decide +kernel

theorem check_262770 : run 230002 8077 32768 = 761177 := by decide +kernel

theorem check_295538 : run 262770 761177 32768 = 309595 := by decide +kernel

theorem check_328306 : run 295538 309595 32768 = 216553 := by decide +kernel

theorem check_361074 : run 328306 216553 32768 = 1291137 := by decide +kernel

theorem check_393842 : run 361074 1291137 32768 = 1411607 := by decide +kernel

theorem check_426610 : run 393842 1411607 32768 = 547705 := by decide +kernel

theorem check_459378 : run 426610 547705 32768 = 821783 := by decide +kernel

theorem check_492146 : run 459378 821783 32768 = 60551 := by decide +kernel

theorem check_512857 : run 492146 60551 20711 = 305 := by decide +kernel

theorem visited (b : ℕ → ℕ) (h0 : b 0=1)
    (step : ∀ i : ℕ, b (i+1)=peel (b i+(4*i+5))) :
    b 10127=407 ∧
    b 10340=325 ∧
    b 34805=569 ∧
    b 76979=511 ∧
    b 162029=363 ∧
    b 197234=593 ∧
    b 512857=305 := by
  have h10127 : b 10127 = 407 :=
    (run_correct b step 0 1 10127 h0).trans check_10127
  have h10340 : b 10340 = 325 :=
    (run_correct b step 10127 407 213 h10127).trans check_10340
  have h34805 : b 34805 = 569 :=
    (run_correct b step 10340 325 24465 h10340).trans check_34805
  have h67573 : b 67573 = 56455 :=
    (run_correct b step 34805 569 32768 h34805).trans check_67573
  have h76979 : b 76979 = 511 :=
    (run_correct b step 67573 56455 9406 h67573).trans check_76979
  have h109747 : b 109747 = 348225 :=
    (run_correct b step 76979 511 32768 h76979).trans check_109747
  have h142515 : b 142515 = 226431 :=
    (run_correct b step 109747 348225 32768 h109747).trans check_142515
  have h162029 : b 162029 = 363 :=
    (run_correct b step 142515 226431 19514 h142515).trans check_162029
  have h194797 : b 194797 = 757015 :=
    (run_correct b step 162029 363 32768 h162029).trans check_194797
  have h197234 : b 197234 = 593 :=
    (run_correct b step 194797 757015 2437 h194797).trans check_197234
  have h230002 : b 230002 = 8077 :=
    (run_correct b step 197234 593 32768 h197234).trans check_230002
  have h262770 : b 262770 = 761177 :=
    (run_correct b step 230002 8077 32768 h230002).trans check_262770
  have h295538 : b 295538 = 309595 :=
    (run_correct b step 262770 761177 32768 h262770).trans check_295538
  have h328306 : b 328306 = 216553 :=
    (run_correct b step 295538 309595 32768 h295538).trans check_328306
  have h361074 : b 361074 = 1291137 :=
    (run_correct b step 328306 216553 32768 h328306).trans check_361074
  have h393842 : b 393842 = 1411607 :=
    (run_correct b step 361074 1291137 32768 h361074).trans check_393842
  have h426610 : b 426610 = 547705 :=
    (run_correct b step 393842 1411607 32768 h393842).trans check_426610
  have h459378 : b 459378 = 821783 :=
    (run_correct b step 426610 547705 32768 h426610).trans check_459378
  have h492146 : b 492146 = 60551 :=
    (run_correct b step 459378 821783 32768 h459378).trans check_492146
  have h512857 : b 512857 = 305 :=
    (run_correct b step 492146 60551 20711 h492146).trans check_512857
  exact ⟨h10127,h10340,h34805,h76979,h162029,h197234,h512857⟩

end OddJump

namespace OddJump

open OMA.S_oeis_a208884

lemma sequence_rule (n : ℕ) (h : 1 ≤ n) :
    a (n+1)=peel (a n+(n+1)) := by
  rw [peel_eq]
  cases n with
  | zero => omega
  | succ n => rfl

theorem paired_rule (i : ℕ) :
    a (2*(i+1)+1)=peel (a (2*i+1)+(4*i+5)) :=
  compressed a rfl sequence_rule i

end OddJump

open OMA.S_oeis_a208884 OddJump

theorem OMA.solution : OMA.R_oeis_a208884_R1_H2_R1.H1 := by
  intro m hm
  obtain ⟨h407,h325,h569,h511,h363,h593,h305⟩ :=
    visited (fun i => a (2*i+1)) rfl paired_rule
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1025715,by decide,h305⟩
  · exact ⟨20681,by decide,h325⟩
  · exact ⟨324059,by decide,h363⟩
  · exact ⟨20255,by decide,h407⟩
  · exact ⟨153959,by decide,h511⟩
  · exact ⟨69611,by decide,h569⟩
  exact ⟨394469,by decide,h593⟩
