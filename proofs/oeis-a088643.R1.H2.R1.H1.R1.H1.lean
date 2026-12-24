import OMAReductions.R_oeis_a088643_R1_H2_R1_H1_R1

-- Credit: @vavo
-- Reduction: https://github.com/lefttosolve2/open-math-agents/pull/337357
-- The available labels occupy the set bits of a. Intersect them with
-- the prime table shifted by the current endpoint, then take the top bit.
open OMA.S_oeis_a088643 (build)
namespace MarkedWalk
private def primes : Nat := 1360396709629698212581594767974700056400491703929229463506337903156318350359851358603629722219335255553890917179062524696240929870330986382455983385020642768587347051845355496420307685719391598740463239251581515774735157478399074962378414221254602604809196179277244169127525629985231081713895503177900
private def run (m : Nat) : Nat → Nat → Nat → Bool
  | 0, _, x => primes.testBit (m+x)
  | k+1, a, x =>
    let b := a &&& (primes >>> x)
    if b = 0 then primes.testBit (m+x)
    else run m k (a ^^^ (1 <<< b.log2)) b.log2

private def checkRow (n m : Nat) := run m n ((((1 <<< n) - 1) ^^^ 1) ^^^ (1 <<< m)) n

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ i ∈ List.range 1001, primes.testBit i = true ↔ i.Prime := by
  decide +kernel

private theorem sound {n m : ℕ} (hn : n ≤ 500) (hm : m ≤ 2)
    (fuel a x : ℕ) (r : List ℕ) (hx : x ≤ n) (last : r.getLast! = x)
    (bits : ∀ i, a.testBit i = true ↔ 1 ≤ i ∧ i < n ∧ i ∉ r)
    (ok : run m fuel a x = true) : (m + (build n fuel r).getLast!).Prime := by
  induction fuel generalizing a x r with
  | zero =>
    rw [build, last]
    exact (table _ (List.mem_range.mpr (show m+x < 1001 by omega))).mp ok
  | succ k ih =>
    let b := a &&& (primes >>> x)
    have good (i : ℕ) :
        b.testBit i = true ↔ 1 ≤ i ∧ i < n ∧ i ∉ r ∧ (i + r.getLast!).Prime := by
      unfold b
      rw [Nat.testBit_and,
        Bool.and_eq_true, bits, Nat.testBit_shiftRight, last]
      by_cases hi : i < n
      · rw [table (x+i) (List.mem_range.mpr (by omega)), Nat.add_comm x i]
        tauto
      · simp [hi]
    rw [build]
    cases step : OMA.S_oeis_a088643.next n r with
    | none =>
      have zero : b = 0 := by
        by_contra ne
        obtain ⟨hp, hu, unused, pr⟩ := (good _).mp (Nat.testBit_log2 ne)
        exact unused (PrimeRows.next_none step hp hu pr)
      rw [run, if_pos zero] at ok
      simp only [last]
      exact (table _ (List.mem_range.mpr (show m+x < 1001 by omega))).mp ok
    | some y =>
      obtain ⟨yp, yn, yu, pr, largest⟩ := PrimeRows.next_some step
      have bit := (good y).mpr ⟨yp, yn, yu, pr⟩
      have ne : b ≠ 0 := by intro h; simp [h] at bit
      have top : b.log2 = y := by
        obtain ⟨hp, hu, unused, p⟩ := (good _).mp (Nat.testBit_log2 ne)
        refine le_antisymm (largest _ hp hu unused p) ((Nat.le_log2 ne).mpr ?_)
        by_contra! lt
        rw [Nat.testBit_lt_two_pow lt] at bit
        contradiction
      rw [run, if_neg ne, top] at ok
      apply ih _ y (r ++ [y]) yn.le (by simp) _ ok
      intro i
      rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases e : y = i
      · subst i
        simp [bits, yp, yn, yu]
      · simp [bits, e, Ne.symm e]

private theorem pair (n m : ℕ) (hn : n ≤ 500) (hm : m ≤ 2) (mp : 1 ≤ m) (small : m < n)
    (ok : checkRow n m = true) : (m + (build n n [m,n]).getLast!).Prime := by
  refine sound hn hm n ((((1 <<< n) - 1) ^^^ 1) ^^^ (1 <<< m)) n [m,n]
    le_rfl (by simp) ?_ ok
  intro i
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    one_mul, one_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  have bit1 : (1 : ℕ).testBit i = decide (0 = i) := by
    simpa using (Nat.testBit_two_pow (n := 0) (m := i))
  rw [bit1]
  by_cases hi : i = 0
  · subst i
    simp [show 0 < n by omega, show m ≠ 0 by omega]
  by_cases eq : i = m
  · subst i
    simp [small, Ne.symm hi]
  simp [Ne.symm hi, eq, Ne.symm eq]
  omega

private theorem finish
    (checks : ∀ i ∈ List.range 237, (checkRow (27+2*i) 1 && checkRow (27+2*i) 2) = true) :
    OMA.R_oeis_a088643_R1_H2_R1_H1_R1.H1 := by
  intro n low high _ odd r _ m mp mq mn
  obtain ⟨u, hu⟩ := odd
  have e : n + 1 = 27 + 2*(u-13) := by omega
  have idx : u - 13 ∈ List.range 237 := List.mem_range.mpr (by omega)
  have h := checks (u-13) idx
  rw [Bool.and_eq_true, ← e] at h
  refine pair (n+1) m (by omega) mq mp mn ?_
  rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
  · exact h.1
  · exact h.2

-- Each certificate covers a short interval so the kernel can discard
-- intermediate computations before starting on the next interval.
private def block (lo count : ℕ) : Prop :=
  ∀ j ∈ List.range count,
    (checkRow (27+2*(lo+j)) 1 && checkRow (27+2*(lo+j)) 2) = true

private theorem join {lo a b : ℕ} (left : block lo a) (right : block (lo+a) b) :
    block lo (a+b) := by
  intro i hi
  have := List.mem_range.mp hi
  by_cases h : i < a
  · exact left i (List.mem_range.mpr h)
  · have hr := right (i-a) (List.mem_range.mpr (by omega))
    rw [show lo + a + (i-a) = lo + i by omega] at hr
    exact hr

private theorem part0 : block 0 8 := by unfold block; decide +kernel
private theorem part8 : block 8 8 := by unfold block; decide +kernel
private theorem part16 : block 16 8 := by unfold block; decide +kernel
private theorem part24 : block 24 8 := by unfold block; decide +kernel
private theorem part32 : block 32 8 := by unfold block; decide +kernel
private theorem part40 : block 40 8 := by unfold block; decide +kernel
private theorem part48 : block 48 8 := by unfold block; decide +kernel
private theorem part56 : block 56 8 := by unfold block; decide +kernel
private theorem part64 : block 64 8 := by unfold block; decide +kernel
private theorem part72 : block 72 8 := by unfold block; decide +kernel
private theorem part80 : block 80 8 := by unfold block; decide +kernel
private theorem part88 : block 88 8 := by unfold block; decide +kernel
private theorem part96 : block 96 8 := by unfold block; decide +kernel
private theorem part104 : block 104 8 := by unfold block; decide +kernel
private theorem part112 : block 112 8 := by unfold block; decide +kernel
private theorem part120 : block 120 8 := by unfold block; decide +kernel
private theorem part128 : block 128 8 := by unfold block; decide +kernel
private theorem part136 : block 136 8 := by unfold block; decide +kernel
private theorem part144 : block 144 8 := by unfold block; decide +kernel
private theorem part152 : block 152 8 := by unfold block; decide +kernel
private theorem part160 : block 160 8 := by unfold block; decide +kernel
private theorem part168 : block 168 8 := by unfold block; decide +kernel
private theorem part176 : block 176 8 := by unfold block; decide +kernel
private theorem part184 : block 184 8 := by unfold block; decide +kernel
private theorem part192 : block 192 8 := by unfold block; decide +kernel
private theorem part200 : block 200 8 := by unfold block; decide +kernel
private theorem part208 : block 208 8 := by unfold block; decide +kernel
private theorem part216 : block 216 8 := by unfold block; decide +kernel
private theorem part224 : block 224 8 := by unfold block; decide +kernel
private theorem part232 : block 232 5 := by unfold block; decide +kernel

private theorem checked : block 0 237 :=
  (join (lo := 0) (a := 120) (b := 117) (join (lo := 0) (a := 56) (b := 64) (join (lo := 0) (a := 24) (b := 32) (join (lo := 0) (a := 8) (b := 16) part0
      (join (lo := 8) (a := 8) (b := 8) part8
      part16))
      (join (lo := 24) (a := 16) (b := 16) (join (lo := 24) (a := 8) (b := 8) part24
      part32)
      (join (lo := 40) (a := 8) (b := 8) part40
      part48)))
      (join (lo := 56) (a := 32) (b := 32) (join (lo := 56) (a := 16) (b := 16) (join (lo := 56) (a := 8) (b := 8) part56
      part64)
      (join (lo := 72) (a := 8) (b := 8) part72
      part80))
      (join (lo := 88) (a := 16) (b := 16) (join (lo := 88) (a := 8) (b := 8) part88
      part96)
      (join (lo := 104) (a := 8) (b := 8) part104
      part112))))
      (join (lo := 120) (a := 56) (b := 61) (join (lo := 120) (a := 24) (b := 32) (join (lo := 120) (a := 8) (b := 16) part120
      (join (lo := 128) (a := 8) (b := 8) part128
      part136))
      (join (lo := 144) (a := 16) (b := 16) (join (lo := 144) (a := 8) (b := 8) part144
      part152)
      (join (lo := 160) (a := 8) (b := 8) part160
      part168)))
      (join (lo := 176) (a := 32) (b := 29) (join (lo := 176) (a := 16) (b := 16) (join (lo := 176) (a := 8) (b := 8) part176
      part184)
      (join (lo := 192) (a := 8) (b := 8) part192
      part200))
      (join (lo := 208) (a := 16) (b := 13) (join (lo := 208) (a := 8) (b := 8) part208
      part216)
      (join (lo := 224) (a := 8) (b := 5) part224
      part232)))))

end MarkedWalk

open MarkedWalk
theorem OMA.solution : OMA.R_oeis_a088643_R1_H2_R1_H1_R1.H1 := by
  apply finish
  intro i hi
  simpa only [Nat.zero_add] using checked i hi
