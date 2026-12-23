import OMAReductions.R_oeis_a257534_R2_H1_R1

/-!
# Six-digit prefixes for the 746 branch of A257534

A candidate and its square must both have decimal digits between four and
seven. For the 5 excluded six-digit prefixes, successive digit extensions
leave 5, 2, 1, 0 compatible prefixes. Shorter words are checked directly.
The remaining 4 prefixes form the two hypotheses below.

The quotient and square interval tests follow `classify_or_leading` by
@Deldor14, building on the digit-place lemma of @diptobiswas and the original
statement by Sudharsan Rajendiran. Source: https://oeis.org/A257534
https://github.com/lefttosolve2/open-math-agents/blob/bfedf1476d29bebd37e14527175f32bed464ce8b/reductions/oeis-a257534.R2.H1.R1.lean
-/
namespace OMA.R_oeis_a257534_R2_H1_R1_H2_R1
open OMA.S_oeis_a257534 OMA.R_oeis_a257534_R2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem excluded (n k : ℕ) (initial : n / 10^k ∈ ([746644, 746755, 746757, 746765, 746775] : List ℕ))
    (hr : P1 n) (hs : P1 (n^2)) : False := by
  let blocked : List ℕ := [746644, 746755, 746757, 746765, 746775]
  change n / 10^k ∈ blocked at initial
  let allowed (n : ℕ) := ∀ d ∈ Nat.digits 10 n, 4≤d ∧ d≤7
  let (n : ℕ) : Decidable (allowed n) := by unfold allowed; infer_instance
  have keep_quotient {n : ℕ} (h : allowed n) (k : ℕ) : allowed (n/10^k) := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [pow_succ,←Nat.div_div_eq_div_mul]
      by_cases zero : n/10^k=0
      · simp [zero,allowed]
      · intro d hd
        apply ih d
        rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) zero]
        exact List.mem_cons_of_mem _ hd

  let possible (a h : ℕ) :=
    let low := a^2/10^h
    let high := ((a+1)^2-1)/10^h
    (List.range (high+1-low)).any fun i => decide (allowed (low+i))

  have square_possible (n k h : ℕ) (g : allowed (n^2)) : possible (n/10^k) h = true := by
    let T := 10^k
    let a := n/T
    let X := n^2/T^2
    have tpos : 0<T := by positivity
    have lo : a*T ≤ n := Nat.div_mul_le_self n T
    have hi : n < (a+1)*T := by simpa [a,Nat.mul_comm] using Nat.lt_mul_div_succ n tpos
    have xl : a^2≤X := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa only [←mul_pow] using Nat.pow_le_pow_left lo 2)
    have xh : X<(a+1)^2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa only [←mul_pow] using Nat.pow_lt_pow_left hi (by decide : (2:ℕ)≠0))
    have lower : a^2/10^h ≤ X/10^h := Nat.div_le_div_right xl
    have upper : X/10^h ≤ ((a+1)^2-1)/10^h := Nat.div_le_div_right (show X≤(a+1)^2-1 by omega)
    have good : allowed (X/10^h) := by
      have H := keep_quotient (keep_quotient g (k*2)) h
      simpa only [X,T,pow_mul] using H
    change (List.range (_+1-_)).any _ = true
    apply List.any_eq_true.mpr
    refine ⟨X/10^h - a^2/10^h, List.mem_range.mpr (by dsimp only [a,T] at *; omega),?_⟩
    apply decide_eq_true
    change allowed (a^2/10^h+(X/10^h-a^2/10^h))
    rwa [Nat.add_sub_of_le lower]

  let prefixes : ℕ → List ℕ := Nat.rec blocked (fun j parents =>
    parents.flatMap fun a => ([4,5,6,7].map fun d => 10*a+d).filter fun b => possible b (j+7))
  have cover (j k : ℕ) (start : n/10^(k+j) ∈ blocked) : n/10^k ∈ prefixes j := by
    induction j generalizing k with
    | zero => simpa [prefixes] using start
    | succ j ih =>
      have parent := ih (k+1) (by simpa only [show k+1+j=k+(j+1) by omega] using start)
      have good : 1 ≤ n/10^(k+(j+1)) := by
        apply Nat.one_le_iff_ne_zero.mpr
        intro hz
        rw [hz] at start
        simp [blocked] at start
      have bound : 10^(k+(j+1)) ≤ n := by
        simpa only [one_mul] using (Nat.le_div_iff_mul_le (by positivity : 0<10^(k+(j+1)))).mp (show 1≤n/10^(k+(j+1)) from good)
      have small : 10^k ≤ n := (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k (j+1))).trans bound
      have digit := hr.1 _ (at_place small)
      have mem : n/10^k%10∈[4,5,6,7] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
      apply List.mem_flatMap.mpr
      refine ⟨n/10^(k+1),parent,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,mem,?_⟩,square_possible _ _ _ hs.1⟩⟩
      rw [pow_succ,←Nat.div_div_eq_div_mul]
      omega

  by_cases hk : 3 ≤ k
  · have exhausted : prefixes 3 = [] := by decide +kernel
    have eqn : k-3+3=k := by omega
    have word := cover 3 (k-3) (by simpa only [eqn] using initial)
    simp only [exhausted, List.not_mem_nil] at word
  · have short : ∀ j : Fin 3, (prefixes j.val).all (fun w =>
          (Nat.digits 10 (w^2)).any (fun d => decide (d < 4 ∨ 7 < d))) = true := by
        dsimp only [prefixes, possible, allowed, blocked]
        decide +kernel
    have word := cover k 0 (by simpa using initial)
    simp only [pow_zero, Nat.div_one] at word
    have fails := List.all_eq_true.mp (short ⟨k, by omega⟩) n word
    obtain ⟨d, hd, bad⟩ := List.any_eq_true.mp fails
    have bounds := hs.1 d hd
    simp only [decide_eq_true_eq] at bad
    omega

/-- The lower surviving prefixes in the 746 group. -/
def H1 : Prop := ∀ n k : ℕ, 10^20 ≤ n →
  n/10^k ∈ ([746756, 746764] : List ℕ) → P1 n → P1 (n^2) → False

/-- The upper surviving prefixes in the 746 group. -/
def H2 : Prop := ∀ n k : ℕ, 10^20 ≤ n →
  n/10^k ∈ ([746776, 746777] : List ℕ) → P1 n → P1 (n^2) → False

theorem main : H1 → H2 → OMA.R_oeis_a257534_R2_H1_R1.H2 := by
  intro lower upper n k size prior hr hs
  have noBad := fun h => excluded n k h hr hs
  have noLower := fun h => lower n k size h hr hs
  have noUpper := fun h => upper n k size h hr hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at prior
  rcases prior with h | h | h | h | h | h | h | h | h <;>
    rw [h] at noBad noLower noUpper <;> norm_num at *

end OMA.R_oeis_a257534_R2_H1_R1_H2_R1
