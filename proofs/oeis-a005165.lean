import OMAStatements.S_oeis_a005165
import Mathlib

/-!
Four-step modular Horner certificate for McGarvey's alternating-factorial conjecture.
Original arithmetic bridge: @Genbox (#17661); prior shorter proofs: @eltociear
(#46832) and @FAZuH (#69673). Statement: @Dugongue; conjecture: Gerald McGarvey.
Four-update affine fusion: @follperson with OpenAI Codex.
Two updates compose to k(k−1)v+2−k. Compose two such positive representatives,
then reduce just once modulo3612703, replacing four separate modular updates.
-/

namespace AlternatingResidues

def modulus : ℕ := 3612703

def step (k v : ℕ) : ℕ := (modulus + 1 - (k * v) % modulus) % modulus

def evaluate (v base : ℕ) : (fuel : ℕ) → ℕ
  | 0 => v
  | fuel + 1 =>
    match step (base + fuel + 2) v with
    | 0 => evaluate 0 base fuel
    | w + 1 => evaluate (w + 1) base fuel


open OMA.S_oeis_a005165

lemma step_cast (k v : ℕ) :
    (step k v : ZMod modulus) = 1 - (k : ZMod modulus) * v := by
  have hlt := Nat.mod_lt (k * v) (by decide : 0 < modulus)
  unfold step
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega)]
  push_cast
  rw [ZMod.natCast_mod, ZMod.natCast_self, Nat.cast_mul, zero_add]

lemma evaluate_succ (v base f : ℕ) :
    evaluate v base (f + 1) = evaluate (step (base + f + 2) v) base f := by
  rw [evaluate]
  cases step (base + f + 2) v <;> rfl

lemma evaluate_split (v base m n : ℕ) :
    evaluate v base (m + n) = evaluate (evaluate v (base + n) m) base n := by
  induction m generalizing v with
  | zero => rw [Nat.zero_add, evaluate]
  | succ m ih =>
    rw [show m + 1 + n = m + n + 1 by omega, evaluate_succ, evaluate_succ, ih]
    rw [show base + (m + n) + 2 = base + n + m + 2 by omega]

lemma a_le_factorial (j : ℕ) : a j ≤ j.factorial := by
  cases j with
  | zero => simp [a]
  | succ j => exact Nat.sub_le _ _

lemma a_succ_cast (j : ℕ) :
    (a (j + 1) : ZMod modulus) = ((j + 1).factorial : ZMod modulus) - a j := by
  change (↑((j + 1).factorial - a j) : ZMod modulus) = _
  exact Nat.cast_sub ((a_le_factorial j).trans (Nat.factorial_le (by omega)))

def invariant (k v : ℕ) : ZMod modulus :=
  (-1) ^ k * ((a (k - 1) : ZMod modulus) - (k.factorial : ZMod modulus) * v)

lemma evaluate_cast (v f : ℕ) :
    (evaluate v 0 f : ZMod modulus) = invariant (f + 1) v := by
  induction f generalizing v with
  | zero => simp [evaluate, invariant, a]
  | succ f ih =>
    rw [evaluate_succ, ih]
    simp only [invariant, Nat.add_sub_cancel, Nat.zero_add]
    rw [step_cast, a_succ_cast f, Nat.factorial_succ (f + 1), Nat.cast_mul,
      pow_succ (-1 : ZMod modulus) (f + 1)]
    ring

lemma from_residue (ev : (evaluate 1 0 (modulus - 1) : ZMod modulus) = 0) :
    (a modulus : ZMod modulus) = 0 := by
  have h := evaluate_cast 1 (modulus - 1)
  rw [ev, show modulus - 1 + 1 = modulus by decide] at h
  have hodd : Odd modulus := ⟨1806351, by decide⟩
  simp only [invariant, hodd.neg_one_pow, Nat.cast_one, mul_one] at h
  have ha := a_succ_cast (modulus - 1)
  rw [show modulus - 1 + 1 = modulus by decide] at ha
  calc
    (a modulus : ZMod modulus) = (modulus.factorial : ZMod modulus) - a (modulus - 1) := ha
    _ = (-1 : ZMod modulus) * ((a (modulus - 1) : ZMod modulus) - modulus.factorial) := by ring
    _ = 0 := h.symm

lemma refute (ev : (evaluate 1 0 (modulus - 1) : ZMod modulus) = 0) :
    ¬ (type_of% @OMA.S_oeis_a005165.main) := by
  intro h
  have hd : modulus ∣ a modulus := (ZMod.natCast_eq_zero_iff _ _).mp (from_residue ev)
  exact (not_lt_of_ge (Nat.minFac_le_of_dvd (by decide) hd)) (h modulus (by decide))


def pairStep (k v : ℕ) : ℕ := k*(k-1)*v+(modulus+2-k)

def fused (k v : ℕ) : ℕ := (pairStep (k-2) (pairStep k v)) % modulus

lemma pairStep_cast (k v : ℕ) (hlo : 1≤k) (hhi : k≤ modulus+2) :
    (pairStep k v : ZMod modulus) =
      (k : ZMod modulus)*((k : ZMod modulus)-1)*v+2-k := by
  simp only [pairStep, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hlo,
    Nat.cast_sub hhi, Nat.cast_ofNat, ZMod.natCast_self, zero_add]
  ring

lemma fused_cast (k v : ℕ) (hlo : 3≤k) (hhi : k≤ modulus+2) :
    (fused k v : ZMod modulus) =
      (step (k-3) (step (k-2) (step (k-1) (step k v))) : ZMod modulus) := by
  simp only [fused, ZMod.natCast_mod, step_cast]
  rw [pairStep_cast (k-2) _ (by omega) (by omega), pairStep_cast k v (by omega) hhi]
  rw [Nat.cast_sub (by omega : 1≤k), Nat.cast_sub (by omega : 2≤k),
    Nat.cast_sub (by omega : 3≤k)]
  push_cast
  ring

def evaluate4 (v base : ℕ) : ℕ → ℕ
  | 0 => v
  | f+1 =>
    match fused (base+4*f+5) v with
    | 0 => evaluate4 0 base f
    | w+1 => evaluate4 (w+1) base f

lemma evaluate4_succ (v base f : ℕ) :
    evaluate4 v base (f+1) = evaluate4 (fused (base+4*f+5) v) base f := by
  rw [evaluate4]
  cases fused (base+4*f+5) v <;> rfl

lemma evaluate4_split (v base m n : ℕ) :
    evaluate4 v base (m+n) = evaluate4 (evaluate4 v (base+4*n) m) base n := by
  induction m generalizing v with
  | zero => rw [Nat.zero_add, evaluate4]
  | succ m ih =>
    rw [show m+1+n=m+n+1 by omega, evaluate4_succ, evaluate4_succ, ih]
    rw [show base+4*(m+n)+5=base+4*n+4*m+5 by omega]

lemma evaluate_congr (v w base f : ℕ) (h : (v : ZMod modulus) = w) :
    (evaluate v base f : ZMod modulus) = evaluate w base f := by
  induction f generalizing v w with
  | zero => exact h
  | succ f ih =>
    rw [evaluate_succ, evaluate_succ]
    apply ih
    rw [step_cast, step_cast, h]

lemma evaluate_four (v base f : ℕ) :
    evaluate v base (f+4) =
      evaluate (step (base+f+2) (step (base+f+3) (step (base+f+4) (step (base+f+5) v)))) base f := by
  rw [evaluate_succ, evaluate_succ, evaluate_succ, evaluate_succ]
  simp only [Nat.add_assoc]

lemma evaluate4_cast (v base f : ℕ) (hb : base+4*f+1≤ modulus+2) :
    (evaluate4 v base f : ZMod modulus) = evaluate v base (4*f) := by
  induction f generalizing v with
  | zero => rfl
  | succ f ih =>
    rw [evaluate4_succ, show 4*(f+1)=4*f+4 by omega, evaluate_four, ih _ (by omega)]
    apply evaluate_congr
    have he := fused_cast (base+4*f+5) v (by omega) (by omega)
    simpa only [show base+4*f+5-3=base+4*f+2 by omega,
      show base+4*f+5-2=base+4*f+3 by omega,
      show base+4*f+5-1=base+4*f+4 by omega] using he

lemma compose4 {input output base count tail : ℕ}
    (h : evaluate4 input (base+4*tail) count = output)
    (hr : evaluate4 output base tail = 3010586) :
    evaluate4 input base (count+tail) = 3010586 :=
  (evaluate4_split input base count tail).trans
    ((congrArg (fun v => evaluate4 v base tail) h).trans hr)

lemma remainder_0 : evaluate4 3010586 2 0 = 3010586 := rfl

lemma block_3175 : evaluate4 602332 2 3175 = 3010586 := by decide +kernel

lemma remainder_3175 : evaluate4 602332 2 3175 = 3010586 :=
  compose4 (base := 2) (tail := 0) block_3175 remainder_0

lemma block_28175 : evaluate4 3158315 12702 25000 = 602332 := by decide +kernel

lemma remainder_28175 : evaluate4 3158315 2 28175 = 3010586 :=
  compose4 (base := 2) (tail := 3175) block_28175 remainder_3175

lemma block_53175 : evaluate4 1108578 112702 25000 = 3158315 := by decide +kernel

lemma remainder_53175 : evaluate4 1108578 2 53175 = 3010586 :=
  compose4 (base := 2) (tail := 28175) block_53175 remainder_28175

lemma block_78175 : evaluate4 2912578 212702 25000 = 1108578 := by decide +kernel

lemma remainder_78175 : evaluate4 2912578 2 78175 = 3010586 :=
  compose4 (base := 2) (tail := 53175) block_78175 remainder_53175

lemma block_103175 : evaluate4 1881747 312702 25000 = 2912578 := by decide +kernel

lemma remainder_103175 : evaluate4 1881747 2 103175 = 3010586 :=
  compose4 (base := 2) (tail := 78175) block_103175 remainder_78175

lemma block_128175 : evaluate4 1807051 412702 25000 = 1881747 := by decide +kernel

lemma remainder_128175 : evaluate4 1807051 2 128175 = 3010586 :=
  compose4 (base := 2) (tail := 103175) block_128175 remainder_103175

lemma block_153175 : evaluate4 926012 512702 25000 = 1807051 := by decide +kernel

lemma remainder_153175 : evaluate4 926012 2 153175 = 3010586 :=
  compose4 (base := 2) (tail := 128175) block_153175 remainder_128175

lemma block_178175 : evaluate4 3507888 612702 25000 = 926012 := by decide +kernel

lemma remainder_178175 : evaluate4 3507888 2 178175 = 3010586 :=
  compose4 (base := 2) (tail := 153175) block_178175 remainder_153175

lemma block_203175 : evaluate4 811174 712702 25000 = 3507888 := by decide +kernel

lemma remainder_203175 : evaluate4 811174 2 203175 = 3010586 :=
  compose4 (base := 2) (tail := 178175) block_203175 remainder_178175

lemma block_228175 : evaluate4 1597096 812702 25000 = 811174 := by decide +kernel

lemma remainder_228175 : evaluate4 1597096 2 228175 = 3010586 :=
  compose4 (base := 2) (tail := 203175) block_228175 remainder_203175

lemma block_253175 : evaluate4 1662583 912702 25000 = 1597096 := by decide +kernel

lemma remainder_253175 : evaluate4 1662583 2 253175 = 3010586 :=
  compose4 (base := 2) (tail := 228175) block_253175 remainder_228175

lemma block_278175 : evaluate4 2576823 1012702 25000 = 1662583 := by decide +kernel

lemma remainder_278175 : evaluate4 2576823 2 278175 = 3010586 :=
  compose4 (base := 2) (tail := 253175) block_278175 remainder_253175

lemma block_303175 : evaluate4 2338223 1112702 25000 = 2576823 := by decide +kernel

lemma remainder_303175 : evaluate4 2338223 2 303175 = 3010586 :=
  compose4 (base := 2) (tail := 278175) block_303175 remainder_278175

lemma block_328175 : evaluate4 2591483 1212702 25000 = 2338223 := by decide +kernel

lemma remainder_328175 : evaluate4 2591483 2 328175 = 3010586 :=
  compose4 (base := 2) (tail := 303175) block_328175 remainder_303175

lemma block_353175 : evaluate4 740722 1312702 25000 = 2591483 := by decide +kernel

lemma remainder_353175 : evaluate4 740722 2 353175 = 3010586 :=
  compose4 (base := 2) (tail := 328175) block_353175 remainder_328175

lemma block_378175 : evaluate4 3260106 1412702 25000 = 740722 := by decide +kernel

lemma remainder_378175 : evaluate4 3260106 2 378175 = 3010586 :=
  compose4 (base := 2) (tail := 353175) block_378175 remainder_353175

lemma block_403175 : evaluate4 2697019 1512702 25000 = 3260106 := by decide +kernel

lemma remainder_403175 : evaluate4 2697019 2 403175 = 3010586 :=
  compose4 (base := 2) (tail := 378175) block_403175 remainder_378175

lemma block_428175 : evaluate4 2341968 1612702 25000 = 2697019 := by decide +kernel

lemma remainder_428175 : evaluate4 2341968 2 428175 = 3010586 :=
  compose4 (base := 2) (tail := 403175) block_428175 remainder_403175

lemma block_453175 : evaluate4 809558 1712702 25000 = 2341968 := by decide +kernel

lemma remainder_453175 : evaluate4 809558 2 453175 = 3010586 :=
  compose4 (base := 2) (tail := 428175) block_453175 remainder_428175

lemma block_478175 : evaluate4 1853625 1812702 25000 = 809558 := by decide +kernel

lemma remainder_478175 : evaluate4 1853625 2 478175 = 3010586 :=
  compose4 (base := 2) (tail := 453175) block_478175 remainder_453175

lemma block_503175 : evaluate4 2170859 1912702 25000 = 1853625 := by decide +kernel

lemma remainder_503175 : evaluate4 2170859 2 503175 = 3010586 :=
  compose4 (base := 2) (tail := 478175) block_503175 remainder_478175

lemma block_528175 : evaluate4 1811066 2012702 25000 = 2170859 := by decide +kernel

lemma remainder_528175 : evaluate4 1811066 2 528175 = 3010586 :=
  compose4 (base := 2) (tail := 503175) block_528175 remainder_503175

lemma block_553175 : evaluate4 2387298 2112702 25000 = 1811066 := by decide +kernel

lemma remainder_553175 : evaluate4 2387298 2 553175 = 3010586 :=
  compose4 (base := 2) (tail := 528175) block_553175 remainder_528175

lemma block_578175 : evaluate4 2386054 2212702 25000 = 2387298 := by decide +kernel

lemma remainder_578175 : evaluate4 2386054 2 578175 = 3010586 :=
  compose4 (base := 2) (tail := 553175) block_578175 remainder_553175

lemma block_603175 : evaluate4 972864 2312702 25000 = 2386054 := by decide +kernel

lemma remainder_603175 : evaluate4 972864 2 603175 = 3010586 :=
  compose4 (base := 2) (tail := 578175) block_603175 remainder_578175

lemma block_628175 : evaluate4 3192777 2412702 25000 = 972864 := by decide +kernel

lemma remainder_628175 : evaluate4 3192777 2 628175 = 3010586 :=
  compose4 (base := 2) (tail := 603175) block_628175 remainder_603175

lemma block_653175 : evaluate4 2236892 2512702 25000 = 3192777 := by decide +kernel

lemma remainder_653175 : evaluate4 2236892 2 653175 = 3010586 :=
  compose4 (base := 2) (tail := 628175) block_653175 remainder_628175

lemma block_678175 : evaluate4 2689206 2612702 25000 = 2236892 := by decide +kernel

lemma remainder_678175 : evaluate4 2689206 2 678175 = 3010586 :=
  compose4 (base := 2) (tail := 653175) block_678175 remainder_653175

lemma block_703175 : evaluate4 3081987 2712702 25000 = 2689206 := by decide +kernel

lemma remainder_703175 : evaluate4 3081987 2 703175 = 3010586 :=
  compose4 (base := 2) (tail := 678175) block_703175 remainder_678175

lemma block_728175 : evaluate4 901423 2812702 25000 = 3081987 := by decide +kernel

lemma remainder_728175 : evaluate4 901423 2 728175 = 3010586 :=
  compose4 (base := 2) (tail := 703175) block_728175 remainder_703175

lemma block_753175 : evaluate4 972626 2912702 25000 = 901423 := by decide +kernel

lemma remainder_753175 : evaluate4 972626 2 753175 = 3010586 :=
  compose4 (base := 2) (tail := 728175) block_753175 remainder_728175

lemma block_778175 : evaluate4 3031386 3012702 25000 = 972626 := by decide +kernel

lemma remainder_778175 : evaluate4 3031386 2 778175 = 3010586 :=
  compose4 (base := 2) (tail := 753175) block_778175 remainder_753175

lemma block_803175 : evaluate4 2235859 3112702 25000 = 3031386 := by decide +kernel

lemma remainder_803175 : evaluate4 2235859 2 803175 = 3010586 :=
  compose4 (base := 2) (tail := 778175) block_803175 remainder_778175

lemma block_828175 : evaluate4 1692390 3212702 25000 = 2235859 := by decide +kernel

lemma remainder_828175 : evaluate4 1692390 2 828175 = 3010586 :=
  compose4 (base := 2) (tail := 803175) block_828175 remainder_803175

lemma block_853175 : evaluate4 435762 3312702 25000 = 1692390 := by decide +kernel

lemma remainder_853175 : evaluate4 435762 2 853175 = 3010586 :=
  compose4 (base := 2) (tail := 828175) block_853175 remainder_828175

lemma block_878175 : evaluate4 3562654 3412702 25000 = 435762 := by decide +kernel

lemma remainder_878175 : evaluate4 3562654 2 878175 = 3010586 :=
  compose4 (base := 2) (tail := 853175) block_878175 remainder_853175

lemma block_903175 : evaluate4 1 3512702 25000 = 3562654 := by decide +kernel

lemma remainder_903175 : evaluate4 1 2 903175 = 3010586 :=
  compose4 (base := 2) (tail := 878175) block_903175 remainder_878175

lemma residue : (evaluate 1 0 (modulus-1) : ZMod modulus) = 0 := by
  have hlink : (evaluate 1 2 3612700 : ZMod modulus) = 3010586 := by
    have he := evaluate4_cast 1 2 903175 (by decide)
    rw [remainder_903175] at he
    exact he.symm
  have hc := evaluate_congr (evaluate 1 2 3612700) 3010586 0 2 hlink
  change (evaluate 1 0 (3612700+2) : ZMod modulus) = 0
  rw [evaluate_split]
  exact hc.trans (by decide +kernel)

end AlternatingResidues

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a005165.main) :=
  AlternatingResidues.refute AlternatingResidues.residue
