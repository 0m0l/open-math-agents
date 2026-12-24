import OMAStatements.S_oeis_a282342

/-!
# Decimal prime digit sums through 128
Credit: @kimihiro64
The fixed Lucas certificate checker is adapted from @i-kacba (A253176.R1).
The result checks explicit witnesses, not minimality of OEIS entries.
-/

namespace OMA.R_oeis_a282342_R1

open OMA.S_oeis_a282342 (digitSum hasPrimeDigitSum)



private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : ∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)





private theorem primePacked (N b : ℕ) (fs : List ℕ) (hN : 1<N)
    (hprod : fs.prod=N-1) (hprime : ∀ q ∈ fs, q.Prime)
    (hfirst : modPower b (N-1) N=1)
    (hrest : fs.all (fun q => decide (modPower b ((N-1)/q) N ≠ 1)) = true) : N.Prime := by
  apply prime_from_factors N b fs hN hprod hprime hfirst
  intro q hq
  exact of_decide_eq_true ((List.all_eq_true.mp hrest) q hq)

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p13 : Nat.Prime 13 := by norm_num

private theorem p41 : Nat.Prime 41 := by norm_num

private theorem p43 : Nat.Prime 43 := by norm_num

private theorem p17 : Nat.Prime 17 := by norm_num

private theorem p109 : Nat.Prime 109 := by norm_num

private theorem p317 : Nat.Prime 317 := by norm_num

private theorem p463 : Nat.Prime 463 := by norm_num

private theorem p419 : Nat.Prime 419 := by norm_num

private theorem p457 : Nat.Prime 457 := by norm_num

private theorem p971 : Nat.Prime 971 := by norm_num

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p5 : Nat.Prime 5 := by norm_num

set_option maxRecDepth 4096 in
private theorem p3691 : Nat.Prime 3691 := by
  apply primePacked 3691 2 [2, 3, 3, 5, 41] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p41
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p6761 : Nat.Prime 6761 := by
  apply primePacked 6761 3 [2, 2, 2, 5, 13, 13] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p13
  · decide
  · decide

private theorem p11 : Nat.Prime 11 := by norm_num

private theorem p73 : Nat.Prime 73 := by norm_num

set_option maxRecDepth 4096 in
private theorem p1607 : Nat.Prime 1607 := by
  apply primePacked 1607 5 [2, 11, 73] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p11 | exact p73
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p9643 : Nat.Prime 9643 := by
  apply primePacked 9643 2 [2, 3, 1607] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p1607
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p9491 : Nat.Prime 9491 := by
  apply primePacked 9491 2 [2, 5, 13, 73] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p13 | exact p73
  · decide
  · decide

private theorem p163 : Nat.Prime 163 := by norm_num

set_option maxRecDepth 4096 in
private theorem p9781 : Nat.Prime 9781 := by
  apply primePacked 9781 6 [2, 2, 3, 5, 163] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p163
  · decide
  · decide

private theorem p89 : Nat.Prime 89 := by norm_num

set_option maxRecDepth 4096 in
private theorem p9791 : Nat.Prime 9791 := by
  apply primePacked 9791 11 [2, 5, 11, 89] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p11 | exact p89
  · decide
  · decide

private theorem p7 : Nat.Prime 7 := by norm_num

set_option maxRecDepth 4096 in
private theorem p27847 : Nat.Prime 27847 := by
  apply primePacked 27847 6 [2, 3, 3, 7, 13, 17] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p13 | exact p17
  · decide
  · decide

private theorem p67 : Nat.Prime 67 := by norm_num

set_option maxRecDepth 4096 in
private theorem p8443 : Nat.Prime 8443 := by
  apply primePacked 8443 2 [2, 3, 3, 7, 67] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p67
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p33773 : Nat.Prime 33773 := by
  apply primePacked 33773 2 [2, 2, 8443] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p8443
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p67547 : Nat.Prime 67547 := by
  apply primePacked 67547 2 [2, 33773] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> first | exact p2 | exact p33773
  · decide
  · decide

private theorem p113 : Nat.Prime 113 := by norm_num

set_option maxRecDepth 4096 in
private theorem p75937 : Nat.Prime 75937 := by
  apply primePacked 75937 10 [2, 2, 2, 2, 2, 3, 7, 113] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p113
  · decide
  · decide

private theorem p101 : Nat.Prime 101 := by norm_num

set_option maxRecDepth 4096 in
private theorem p7879 : Nat.Prime 7879 := by
  apply primePacked 7879 3 [2, 3, 13, 101] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p13 | exact p101
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p78791 : Nat.Prime 78791 := by
  apply primePacked 78791 11 [2, 5, 7879] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p7879
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p99961 : Nat.Prime 99961 := by
  apply primePacked 99961 31 [2, 2, 2, 3, 5, 7, 7, 17] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p7 | exact p17
  · decide
  · decide

private theorem p19 : Nat.Prime 19 := by norm_num

private theorem p31 : Nat.Prime 31 := by norm_num

set_option maxRecDepth 4096 in
private theorem p2357 : Nat.Prime 2357 := by
  apply primePacked 2357 2 [2, 2, 19, 31] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p19 | exact p31
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p89567 : Nat.Prime 89567 := by
  apply primePacked 89567 5 [2, 19, 2357] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p19 | exact p2357
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p1051 : Nat.Prime 1051 := by
  apply primePacked 1051 7 [2, 3, 5, 5, 7] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p7
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p926983 : Nat.Prime 926983 := by
  apply primePacked 926983 3 [2, 3, 3, 7, 7, 1051] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p1051
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p2521 : Nat.Prime 2521 := by
  apply primePacked 2521 17 [2, 2, 2, 3, 3, 5, 7] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p7
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p569747 : Nat.Prime 569747 := by
  apply primePacked 569747 2 [2, 113, 2521] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p113 | exact p2521
  · decide
  · decide

private theorem p331 : Nat.Prime 331 := by norm_num

set_option maxRecDepth 4096 in
private theorem p1987 : Nat.Prime 1987 := by
  apply primePacked 1987 2 [2, 3, 331] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p331
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p79481 : Nat.Prime 79481 := by
  apply primePacked 79481 6 [2, 2, 2, 5, 1987] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p1987
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p476887 : Nat.Prime 476887 := by
  apply primePacked 476887 3 [2, 3, 79481] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p79481
  · decide
  · decide

private theorem p577 : Nat.Prime 577 := by norm_num

set_option maxRecDepth 4096 in
private theorem p2309 : Nat.Prime 2309 := by
  apply primePacked 2309 2 [2, 2, 577] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p577
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p96979 : Nat.Prime 96979 := by
  apply primePacked 96979 3 [2, 3, 7, 2309] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p2309
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p969791 : Nat.Prime 969791 := by
  apply primePacked 969791 7 [2, 5, 96979] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p96979
  · decide
  · decide

private theorem p47 : Nat.Prime 47 := by norm_num

set_option maxRecDepth 4096 in
private theorem p2539 : Nat.Prime 2539 := by
  apply primePacked 2539 2 [2, 3, 3, 3, 47] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p47
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p974977 : Nat.Prime 974977 := by
  apply primePacked 974977 7 [2, 2, 2, 2, 2, 2, 2, 3, 2539] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p2539
  · decide
  · decide

private theorem p23 : Nat.Prime 23 := by norm_num

private theorem p269 : Nat.Prime 269 := by norm_num

set_option maxRecDepth 4096 in
private theorem p24749 : Nat.Prime 24749 := by
  apply primePacked 24749 2 [2, 2, 23, 269] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p23 | exact p269
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p49499 : Nat.Prime 49499 := by
  apply primePacked 49499 2 [2, 24749] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> first | exact p2 | exact p24749
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p989981 : Nat.Prime 989981 := by
  apply primePacked 989981 2 [2, 2, 5, 49499] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p49499
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p22541 : Nat.Prime 22541 := by
  apply primePacked 22541 3 [2, 2, 5, 7, 7, 23] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p7 | exact p23
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p6897547 : Nat.Prime 6897547 := by
  apply primePacked 6897547 3 [2, 3, 3, 17, 22541] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p17 | exact p22541
  · decide
  · decide

private theorem p53 : Nat.Prime 53 := by norm_num

set_option maxRecDepth 4096 in
private theorem p18127 : Nat.Prime 18127 := by
  apply primePacked 18127 3 [2, 3, 3, 19, 53] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p19 | exact p53
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p7685849 : Nat.Prime 7685849 := by
  apply primePacked 7685849 3 [2, 2, 2, 53, 18127] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p53 | exact p18127
  · decide
  · decide

private theorem p103 : Nat.Prime 103 := by norm_num

set_option maxRecDepth 4096 in
private theorem p574741 : Nat.Prime 574741 := by
  apply primePacked 574741 6 [2, 2, 3, 3, 5, 31, 103] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p31 | exact p103
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p6896893 : Nat.Prime 6896893 := by
  apply primePacked 6896893 2 [2, 2, 3, 574741] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p574741
  · decide
  · decide

private theorem p449 : Nat.Prime 449 := by norm_num

set_option maxRecDepth 4096 in
private theorem p3593 : Nat.Prime 3593 := by
  apply primePacked 3593 3 [2, 2, 2, 449] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p449
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p7187 : Nat.Prime 7187 := by
  apply primePacked 7187 2 [2, 3593] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> first | exact p2 | exact p3593
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p474343 : Nat.Prime 474343 := by
  apply primePacked 474343 3 [2, 3, 11, 7187] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p11 | exact p7187
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p7589489 : Nat.Prime 7589489 := by
  apply primePacked 7589489 3 [2, 2, 2, 2, 474343] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p474343
  · decide
  · decide

private theorem p127 : Nat.Prime 127 := by norm_num

set_option maxRecDepth 4096 in
private theorem p1091 : Nat.Prime 1091 := by
  apply primePacked 1091 2 [2, 5, 109] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p109
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p13093 : Nat.Prime 13093 := by
  apply primePacked 13093 6 [2, 2, 3, 1091] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p1091
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p9976867 : Nat.Prime 9976867 := by
  apply primePacked 9976867 3 [2, 3, 127, 13093] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p127 | exact p13093
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p9431 : Nat.Prime 9431 := by
  apply primePacked 9431 7 [2, 5, 23, 41] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p23 | exact p41
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p7997489 : Nat.Prime 7997489 := by
  apply primePacked 7997489 3 [2, 2, 2, 2, 53, 9431] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p53 | exact p9431
  · decide
  · decide

private theorem p79 : Nat.Prime 79 := by norm_num

private theorem p151 : Nat.Prime 151 := by norm_num

private theorem p461 : Nat.Prime 461 := by norm_num

set_option maxRecDepth 4096 in
private theorem p98986843 : Nat.Prime 98986843 := by
  apply primePacked 98986843 2 [2, 3, 3, 79, 151, 461] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p79 | exact p151 | exact p461
  · decide
  · decide

private theorem p919 : Nat.Prime 919 := by norm_num

set_option maxRecDepth 4096 in
private theorem p3677 : Nat.Prime 3677 := by
  apply primePacked 3677 2 [2, 2, 919] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p919
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p87769991 : Nat.Prime 87769991 := by
  apply primePacked 87769991 7 [2, 5, 7, 11, 31, 3677] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p7 | exact p11 | exact p31 | exact p3677
  · decide
  · decide

private theorem p607 : Nat.Prime 607 := by norm_num

set_option maxRecDepth 4096 in
private theorem p5419 : Nat.Prime 5419 := by
  apply primePacked 5419 3 [2, 3, 3, 7, 43] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p43
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p98679991 : Nat.Prime 98679991 := by
  apply primePacked 98679991 3 [2, 3, 5, 607, 5419] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p607 | exact p5419
  · decide
  · decide

private theorem p563 : Nat.Prime 563 := by norm_num

set_option maxRecDepth 4096 in
private theorem p3943 : Nat.Prime 3943 := by
  apply primePacked 3943 3 [2, 3, 3, 3, 73] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p73
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p97675997 : Nat.Prime 97675997 := by
  apply primePacked 97675997 3 [2, 2, 11, 563, 3943] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p11 | exact p563 | exact p3943
  · decide
  · decide

private theorem p277 : Nat.Prime 277 := by norm_num

set_option maxRecDepth 4096 in
private theorem p1663 : Nat.Prime 1663 := by
  apply primePacked 1663 3 [2, 3, 277] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p277
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p475619 : Nat.Prime 475619 := by
  apply primePacked 475619 2 [2, 11, 13, 1663] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p11 | exact p13 | exact p1663
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p99879991 : Nat.Prime 99879991 := by
  apply primePacked 99879991 3 [2, 3, 5, 7, 475619] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p7 | exact p475619
  · decide
  · decide

private theorem p131 : Nat.Prime 131 := by norm_num

set_option maxRecDepth 4096 in
private theorem p1151 : Nat.Prime 1151 := by
  apply primePacked 1151 17 [2, 5, 5, 23] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p23
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p366019 : Nat.Prime 366019 := by
  apply primePacked 366019 10 [2, 3, 53, 1151] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p53 | exact p1151
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p95896979 : Nat.Prime 95896979 := by
  apply primePacked 95896979 6 [2, 131, 366019] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p131 | exact p366019
  · decide
  · decide

private theorem p353 : Nat.Prime 353 := by norm_num

private theorem p661 : Nat.Prime 661 := by norm_num

set_option maxRecDepth 4096 in
private theorem p986998591 : Nat.Prime 986998591 := by
  apply primePacked 986998591 3 [2, 3, 3, 5, 47, 353, 661] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p47 | exact p353 | exact p661
  · decide
  · decide

private theorem p281 : Nat.Prime 281 := by norm_num

set_option maxRecDepth 4096 in
private theorem p188833 : Nat.Prime 188833 := by
  apply primePacked 188833 5 [2, 2, 2, 2, 2, 3, 7, 281] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p281
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p25681289 : Nat.Prime 25681289 := by
  apply primePacked 25681289 3 [2, 2, 2, 17, 188833] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p17 | exact p188833
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p975888983 : Nat.Prime 975888983 := by
  apply primePacked 975888983 5 [2, 19, 25681289] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p19 | exact p25681289
  · decide
  · decide

private theorem p29 : Nat.Prime 29 := by norm_num

private theorem p71 : Nat.Prime 71 := by norm_num

private theorem p313 : Nat.Prime 313 := by norm_num

set_option maxRecDepth 4096 in
private theorem p1879 : Nat.Prime 1879 := by
  apply primePacked 1879 6 [2, 3, 313] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p313
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p1867727 : Nat.Prime 1867727 := by
  apply primePacked 1867727 5 [2, 7, 71, 1879] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p71 | exact p1879
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p649968997 : Nat.Prime 649968997 := by
  apply primePacked 649968997 2 [2, 2, 3, 29, 1867727] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p29 | exact p1867727
  · decide
  · decide

private theorem p193 : Nat.Prime 193 := by norm_num

private theorem p181 : Nat.Prime 181 := by norm_num

set_option maxRecDepth 4096 in
private theorem p73849 : Nat.Prime 73849 := by
  apply primePacked 73849 7 [2, 2, 2, 3, 17, 181] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p17 | exact p181
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p997699991 : Nat.Prime 997699991 := by
  apply primePacked 997699991 7 [2, 5, 7, 193, 73849] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p7 | exact p193 | exact p73849
  · decide
  · decide

private theorem p433 : Nat.Prime 433 := by norm_num

set_option maxRecDepth 4096 in
private theorem p1733 : Nat.Prime 1733 := by
  apply primePacked 1733 2 [2, 2, 433] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p433
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p3467 : Nat.Prime 3467 := by
  apply primePacked 3467 2 [2, 1733] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> first | exact p2 | exact p1733
  · decide
  · decide

private theorem p61 : Nat.Prime 61 := by norm_num

set_option maxRecDepth 4096 in
private theorem p4759 : Nat.Prime 4759 := by
  apply primePacked 4759 3 [2, 3, 13, 61] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p13 | exact p61
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p47591 : Nat.Prime 47591 := by
  apply primePacked 47591 11 [2, 5, 4759] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p4759
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p989987983 : Nat.Prime 989987983 := by
  apply primePacked 989987983 3 [2, 3, 3467, 47591] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p3467 | exact p47591
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p1511 : Nat.Prime 1511 := by
  apply primePacked 1511 11 [2, 5, 151] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p151
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p6053 : Nat.Prime 6053 := by
  apply primePacked 6053 2 [2, 2, 17, 89] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p17 | exact p89
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p326863 : Nat.Prime 326863 := by
  apply primePacked 326863 11 [2, 3, 3, 3, 6053] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p6053
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p987779987 : Nat.Prime 987779987 := by
  apply primePacked 987779987 2 [2, 1511, 326863] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p1511 | exact p326863
  · decide
  · decide

private theorem p167 : Nat.Prime 167 := by norm_num

private theorem p197 : Nat.Prime 197 := by norm_num

private theorem p107 : Nat.Prime 107 := by norm_num

set_option maxRecDepth 4096 in
private theorem p1499 : Nat.Prime 1499 := by
  apply primePacked 1499 2 [2, 7, 107] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p107
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p9764488999 : Nat.Prime 9764488999 := by
  apply primePacked 9764488999 11 [2, 3, 3, 11, 167, 197, 1499] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p11 | exact p167 | exact p197 | exact p1499
  · decide
  · decide

private theorem p997 : Nat.Prime 997 := by norm_num

set_option maxRecDepth 4096 in
private theorem p3989 : Nat.Prime 3989 := by
  apply primePacked 3989 2 [2, 2, 997] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p997
  · decide
  · decide

private theorem p373 : Nat.Prime 373 := by norm_num

set_option maxRecDepth 4096 in
private theorem p31333 : Nat.Prime 31333 := by
  apply primePacked 31333 5 [2, 2, 3, 7, 373] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p373
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p9998986961 : Nat.Prime 9998986961 := by
  apply primePacked 9998986961 6 [2, 2, 2, 2, 5, 3989, 31333] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p3989 | exact p31333
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p19489 : Nat.Prime 19489 := by
  apply primePacked 19489 19 [2, 2, 2, 2, 2, 3, 7, 29] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p29
  · decide
  · decide

private theorem p383 : Nat.Prime 383 := by norm_num

set_option maxRecDepth 4096 in
private theorem p81197 : Nat.Prime 81197 := by
  apply primePacked 81197 2 [2, 2, 53, 383] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p53 | exact p383
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p9494689999 : Nat.Prime 9494689999 := by
  apply primePacked 9494689999 3 [2, 3, 19489, 81197] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p19489 | exact p81197
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p37057 : Nat.Prime 37057 := by
  apply primePacked 37057 5 [2, 2, 2, 2, 2, 2, 3, 193] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p193
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p49921 : Nat.Prime 49921 := by
  apply primePacked 49921 23 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 13] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p13
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p7399689989 : Nat.Prime 7399689989 := by
  apply primePacked 7399689989 2 [2, 2, 37057, 49921] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p37057 | exact p49921
  · decide
  · decide

private theorem p587 : Nat.Prime 587 := by norm_num

private theorem p211 : Nat.Prime 211 := by norm_num

set_option maxRecDepth 4096 in
private theorem p2111 : Nat.Prime 2111 := by
  apply primePacked 2111 7 [2, 5, 211] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p211
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p9999996991 : Nat.Prime 9999996991 := by
  apply primePacked 9999996991 3 [2, 3, 5, 269, 587, 2111] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p269 | exact p587 | exact p2111
  · decide
  · decide

private theorem p233 : Nat.Prime 233 := by norm_num

set_option maxRecDepth 4096 in
private theorem p650071 : Nat.Prime 650071 := by
  apply primePacked 650071 6 [2, 3, 3, 5, 31, 233] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p31 | exact p233
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p9979889993 : Nat.Prime 9979889993 := by
  apply primePacked 9979889993 3 [2, 2, 2, 19, 101, 650071] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p19 | exact p101 | exact p650071
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p10753 : Nat.Prime 10753 := by
  apply primePacked 10753 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p98999967691 : Nat.Prime 98999967691 := by
  apply primePacked 98999967691 7 [2, 3, 3, 3, 5, 13, 43, 61, 10753] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p13 | exact p43 | exact p61 | exact p10753
  · decide
  · decide

private theorem p479 : Nat.Prime 479 := by norm_num

set_option maxRecDepth 4096 in
private theorem p733829 : Nat.Prime 733829 := by
  apply primePacked 733829 2 [2, 2, 383, 479] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p383 | exact p479
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p5870633 : Nat.Prime 5870633 := by
  apply primePacked 5870633 3 [2, 2, 2, 733829] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p733829
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p99976879991 : Nat.Prime 99976879991 := by
  apply primePacked 99976879991 7 [2, 5, 13, 131, 5870633] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p13 | exact p131 | exact p5870633
  · decide
  · decide

private theorem p97 : Nat.Prime 97 := by norm_num

private theorem p311 : Nat.Prime 311 := by norm_num

set_option maxRecDepth 4096 in
private theorem p3333332833 : Nat.Prime 3333332833 := by
  apply primePacked 3333332833 5 [2, 2, 2, 2, 2, 3, 97, 311, 1151] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p97 | exact p311 | exact p1151
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p99999984991 : Nat.Prime 99999984991 := by
  apply primePacked 99999984991 3 [2, 3, 5, 3333332833] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p3333332833
  · decide
  · decide

private theorem p967 : Nat.Prime 967 := by norm_num

set_option maxRecDepth 4096 in
private theorem p2971 : Nat.Prime 2971 := by
  apply primePacked 2971 10 [2, 3, 3, 3, 5, 11] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p11
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p99886968977 : Nat.Prime 99886968977 := by
  apply primePacked 99886968977 3 [2, 2, 2, 2, 41, 53, 967, 2971] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p41 | exact p53 | exact p967 | exact p2971
  · decide
  · decide

private theorem p37 : Nat.Prime 37 := by norm_num

private theorem p137 : Nat.Prime 137 := by norm_num

set_option maxRecDepth 4096 in
private theorem p2741 : Nat.Prime 2741 := by
  apply primePacked 2741 2 [2, 2, 5, 137] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p137
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p16447 : Nat.Prime 16447 := by
  apply primePacked 16447 3 [2, 3, 2741] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p2741
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p99999996793 : Nat.Prime 99999996793 := by
  apply primePacked 99999996793 13 [2, 2, 2, 3, 37, 41, 167, 16447] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p37 | exact p41 | exact p167 | exact p16447
  · decide
  · decide

private theorem p743 : Nat.Prime 743 := by norm_num

set_option maxRecDepth 4096 in
private theorem p19319 : Nat.Prime 19319 := by
  apply primePacked 19319 11 [2, 13, 743] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p13 | exact p743
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p99996959987 : Nat.Prime 99996959987 := by
  apply primePacked 99996959987 2 [2, 7, 11, 19, 29, 61, 19319] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p11 | exact p19 | exact p29 | exact p61 | exact p19319
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p92233 : Nat.Prime 92233 := by
  apply primePacked 92233 5 [2, 2, 2, 3, 3, 3, 7, 61] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p61
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p284999971 : Nat.Prime 284999971 := by
  apply primePacked 284999971 3 [2, 3, 5, 103, 92233] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p103 | exact p92233
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p13679998609 : Nat.Prime 13679998609 := by
  apply primePacked 13679998609 11 [2, 2, 2, 2, 3, 284999971] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p284999971
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p984959899849 : Nat.Prime 984959899849 := by
  apply primePacked 984959899849 11 [2, 2, 2, 3, 3, 13679998609] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p13679998609
  · decide
  · decide

private theorem p199 : Nat.Prime 199 := by norm_num

private theorem p601 : Nat.Prime 601 := by norm_num

set_option maxRecDepth 4096 in
private theorem p999489799793 : Nat.Prime 999489799793 := by
  apply primePacked 999489799793 3 [2, 2, 2, 2, 11, 103, 199, 461, 601] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p11 | exact p103 | exact p199 | exact p461 | exact p601
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p3083 : Nat.Prime 3083 := by
  apply primePacked 3083 2 [2, 23, 67] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p23 | exact p67
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p161663332661 : Nat.Prime 161663332661 := by
  apply primePacked 161663332661 2 [2, 2, 5, 89, 89, 331, 3083] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p89 | exact p331 | exact p3083
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p969979995967 : Nat.Prime 969979995967 := by
  apply primePacked 969979995967 3 [2, 3, 161663332661] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p161663332661
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p1279 : Nat.Prime 1279 := by
  apply primePacked 1279 3 [2, 3, 3, 71] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p71
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p3757703 : Nat.Prime 3757703 := by
  apply primePacked 3757703 5 [2, 13, 113, 1279] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p13 | exact p113 | exact p1279
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p7515407 : Nat.Prime 7515407 := by
  apply primePacked 7515407 5 [2, 3757703] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> first | exact p2 | exact p3757703
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p360739537 : Nat.Prime 360739537 := by
  apply primePacked 360739537 5 [2, 2, 2, 2, 3, 7515407] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7515407
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p45453181663 : Nat.Prime 45453181663 := by
  apply primePacked 45453181663 5 [2, 3, 3, 7, 360739537] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p360739537
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p999969996587 : Nat.Prime 999969996587 := by
  apply primePacked 999969996587 5 [2, 11, 45453181663] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p11 | exact p45453181663
  · decide
  · decide

private theorem p59 : Nat.Prime 59 := by norm_num

set_option maxRecDepth 4096 in
private theorem p1931 : Nat.Prime 1931 := by
  apply primePacked 1931 2 [2, 5, 193] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p193
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p3863 : Nat.Prime 3863 := by
  apply primePacked 3863 5 [2, 1931] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> first | exact p2 | exact p1931
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p146249 : Nat.Prime 146249 := by
  apply primePacked 146249 3 [2, 2, 2, 101, 181] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p101 | exact p181
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p999978999991 : Nat.Prime 999978999991 := by
  apply primePacked 999978999991 11 [2, 3, 5, 59, 3863, 146249] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p59 | exact p3863 | exact p146249
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p1559 : Nat.Prime 1559 := by
  apply primePacked 1559 19 [2, 19, 41] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p19 | exact p41
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p975157 : Nat.Prime 975157 := by
  apply primePacked 975157 2 [2, 2, 3, 7, 13, 19, 47] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p13 | exact p19 | exact p47
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p3040539527 : Nat.Prime 3040539527 := by
  apply primePacked 3040539527 5 [2, 1559, 975157] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p1559 | exact p975157
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p899999699993 : Nat.Prime 899999699993 := by
  apply primePacked 899999699993 3 [2, 2, 2, 37, 3040539527] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p37 | exact p3040539527
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p1123 : Nat.Prime 1123 := by
  apply primePacked 1123 2 [2, 3, 11, 17] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p11 | exact p17
  · decide
  · decide

private theorem p83 : Nat.Prime 83 := by norm_num

set_option maxRecDepth 4096 in
private theorem p135623 : Nat.Prime 135623 := by
  apply primePacked 135623 10 [2, 19, 43, 83] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p19 | exact p43 | exact p83
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p14104793 : Nat.Prime 14104793 := by
  apply primePacked 14104793 3 [2, 2, 2, 13, 135623] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p13 | exact p135623
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p9978999999571 : Nat.Prime 9978999999571 := by
  apply primePacked 9978999999571 10 [2, 3, 3, 5, 7, 1123, 14104793] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p7 | exact p1123 | exact p14104793
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p17921 : Nat.Prime 17921 := by
  apply primePacked 17921 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p7
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p73961 : Nat.Prime 73961 := by
  apply primePacked 73961 3 [2, 2, 2, 5, 43, 43] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p43
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p8999839999991 : Nat.Prime 8999839999991 := by
  apply primePacked 8999839999991 11 [2, 5, 7, 97, 17921, 73961] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p7 | exact p97 | exact p17921 | exact p73961
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p215689 : Nat.Prime 215689 := by
  apply primePacked 215689 7 [2, 2, 2, 3, 11, 19, 43] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p11 | exact p19 | exact p43
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p8627561 : Nat.Prime 8627561 := by
  apply primePacked 8627561 3 [2, 2, 2, 5, 215689] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p215689
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p9649995998989 : Nat.Prime 9649995998989 := by
  apply primePacked 9649995998989 6 [2, 2, 3, 83, 1123, 8627561] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p83 | exact p1123 | exact p8627561
  · decide
  · decide

private theorem p503 : Nat.Prime 503 := by norm_num

set_option maxRecDepth 4096 in
private theorem p108649 : Nat.Prime 108649 := by
  apply primePacked 108649 11 [2, 2, 2, 3, 3, 3, 503] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p503
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p434597 : Nat.Prime 434597 := by
  apply primePacked 434597 2 [2, 2, 108649] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p108649
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p11311 : Nat.Prime 11311 := by
  apply primePacked 11311 3 [2, 3, 5, 13, 29] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p13 | exact p29
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p2013359 : Nat.Prime 2013359 := by
  apply primePacked 2013359 19 [2, 89, 11311] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p89 | exact p11311
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p4026719 : Nat.Prime 4026719 := by
  apply primePacked 4026719 7 [2, 2013359] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> first | exact p2 | exact p2013359
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p6999999988973 : Nat.Prime 6999999988973 := by
  apply primePacked 6999999988973 2 [2, 2, 434597, 4026719] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p434597 | exact p4026719
  · decide
  · decide

private theorem p271 : Nat.Prime 271 := by norm_num

set_option maxRecDepth 4096 in
private theorem p1210639 : Nat.Prime 1210639 := by
  apply primePacked 1210639 6 [2, 3, 11, 13, 17, 83] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p11 | exact p13 | exact p17 | exact p83
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p1312332677 : Nat.Prime 1312332677 := by
  apply primePacked 1312332677 2 [2, 2, 271, 1210639] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p271 | exact p1210639
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p7999979998993 : Nat.Prime 7999979998993 := by
  apply primePacked 7999979998993 7 [2, 2, 2, 2, 3, 127, 1312332677] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p127 | exact p1312332677
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p2467 : Nat.Prime 2467 := by
  apply primePacked 2467 2 [2, 3, 3, 137] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p137
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p29470783 : Nat.Prime 29470783 := by
  apply primePacked 29470783 5 [2, 3, 11, 181, 2467] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p11 | exact p181 | exact p2467
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p1945071679 : Nat.Prime 1945071679 := by
  apply primePacked 1945071679 3 [2, 3, 11, 29470783] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p11 | exact p29470783
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p9985997999987 : Nat.Prime 9985997999987 := by
  apply primePacked 9985997999987 2 [2, 17, 151, 1945071679] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p17 | exact p151 | exact p1945071679
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p10627 : Nat.Prime 10627 := by
  apply primePacked 10627 5 [2, 3, 7, 11, 23] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p11 | exact p23
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p42509 : Nat.Prime 42509 := by
  apply primePacked 42509 2 [2, 2, 10627] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p10627
  · decide
  · decide

private theorem p643 : Nat.Prime 643 := by norm_num

set_option maxRecDepth 4096 in
private theorem p73303 : Nat.Prime 73303 := by
  apply primePacked 73303 5 [2, 3, 19, 643] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p19 | exact p643
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p293213 : Nat.Prime 293213 := by
  apply primePacked 293213 2 [2, 2, 73303] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p73303
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p69998898997873 : Nat.Prime 69998898997873 := by
  apply primePacked 69998898997873 7 [2, 2, 2, 2, 3, 3, 3, 13, 42509, 293213] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p13 | exact p42509 | exact p293213
  · decide
  · decide

private theorem p883 : Nat.Prime 883 := by norm_num

set_option maxRecDepth 4096 in
private theorem p37087 : Nat.Prime 37087 := by
  apply primePacked 37087 3 [2, 3, 7, 883] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p883
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p1890193 : Nat.Prime 1890193 := by
  apply primePacked 1890193 5 [2, 2, 2, 2, 3, 53, 743] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p53 | exact p743
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p96599987975999 : Nat.Prime 96599987975999 := by
  apply primePacked 96599987975999 7 [2, 13, 53, 37087, 1890193] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p13 | exact p53 | exact p37087 | exact p1890193
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p16811 : Nat.Prime 16811 := by
  apply primePacked 16811 7 [2, 5, 41, 41] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p41
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p6354559 : Nat.Prime 6354559 := by
  apply primePacked 6354559 3 [2, 3, 3, 3, 7, 16811] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p16811
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p4829464841 : Nat.Prime 4829464841 := by
  apply primePacked 4829464841 3 [2, 2, 2, 5, 19, 6354559] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p19 | exact p6354559
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p99998898997747 : Nat.Prime 99998898997747 := by
  apply primePacked 99998898997747 3 [2, 3, 7, 17, 29, 4829464841] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p17 | exact p29 | exact p4829464841
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p1031267 : Nat.Prime 1031267 := by
  apply primePacked 1031267 2 [2, 61, 79, 107] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p61 | exact p79 | exact p107
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p525946171 : Nat.Prime 525946171 := by
  apply primePacked 525946171 2 [2, 3, 5, 17, 1031267] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p17 | exact p1031267
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p798386287579 : Nat.Prime 798386287579 := by
  apply primePacked 798386287579 2 [2, 3, 11, 23, 525946171] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p11 | exact p23 | exact p525946171
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p98999899659797 : Nat.Prime 98999899659797 := by
  apply primePacked 98999899659797 2 [2, 2, 31, 798386287579] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p31 | exact p798386287579
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p343732693 : Nat.Prime 343732693 := by
  apply primePacked 343732693 2 [2, 2, 3, 97, 197, 1499] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p97 | exact p197 | exact p1499
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p28186080827 : Nat.Prime 28186080827 := by
  apply primePacked 28186080827 2 [2, 41, 343732693] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p41 | exact p343732693
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p7497497499983 : Nat.Prime 7497497499983 := by
  apply primePacked 7497497499983 5 [2, 7, 19, 28186080827] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p19 | exact p28186080827
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p89969969999797 : Nat.Prime 89969969999797 := by
  apply primePacked 89969969999797 2 [2, 2, 3, 7497497499983] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7497497499983
  · decide
  · decide

private theorem p241 : Nat.Prime 241 := by norm_num

set_option maxRecDepth 4096 in
private theorem p17713 : Nat.Prime 17713 := by
  apply primePacked 17713 7 [2, 2, 2, 2, 3, 3, 3, 41] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p41
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p3896861 : Nat.Prime 3896861 := by
  apply primePacked 3896861 2 [2, 2, 5, 11, 17713] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p11 | exact p17713
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p7513148009 : Nat.Prime 7513148009 := by
  apply primePacked 7513148009 3 [2, 2, 2, 241, 3896861] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p241 | exact p3896861
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p99999999999791 : Nat.Prime 99999999999791 := by
  apply primePacked 99999999999791 11 [2, 5, 11, 11, 11, 7513148009] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p11 | exact p7513148009
  · decide
  · decide

private theorem p139 : Nat.Prime 139 := by norm_num

set_option maxRecDepth 4096 in
private theorem p23561 : Nat.Prime 23561 := by
  apply primePacked 23561 3 [2, 2, 2, 5, 19, 31] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p19 | exact p31
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p47123 : Nat.Prime 47123 := by
  apply primePacked 47123 2 [2, 23561] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> first | exact p2 | exact p23561
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p5197 : Nat.Prime 5197 := by
  apply primePacked 5197 7 [2, 2, 3, 433] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p433
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p176699 : Nat.Prime 176699 := by
  apply primePacked 176699 2 [2, 17, 5197] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p17 | exact p5197
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p999989789589793 : Nat.Prime 999989789589793 := by
  apply primePacked 999989789589793 5 [2, 2, 2, 2, 2, 3, 3, 3, 139, 47123, 176699] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p139 | exact p47123 | exact p176699
  · decide
  · decide

private theorem p349 : Nat.Prime 349 := by norm_num

set_option maxRecDepth 4096 in
private theorem p2531 : Nat.Prime 2531 := by
  apply primePacked 2531 2 [2, 5, 11, 23] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p11 | exact p23
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p4409 : Nat.Prime 4409 := by
  apply primePacked 4409 3 [2, 2, 2, 19, 29] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p19 | exact p29
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p44725989433 : Nat.Prime 44725989433 := by
  apply primePacked 44725989433 5 [2, 2, 2, 3, 167, 2531, 4409] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p167 | exact p2531 | exact p4409
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p998999699975489 : Nat.Prime 998999699975489 := by
  apply primePacked 998999699975489 3 [2, 2, 2, 2, 2, 2, 349, 44725989433] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p349 | exact p44725989433
  · decide
  · decide

private theorem p571 : Nat.Prime 571 := by norm_num

set_option maxRecDepth 4096 in
private theorem p104551 : Nat.Prime 104551 := by
  apply primePacked 104551 3 [2, 3, 5, 5, 17, 41] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p17 | exact p41
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p3136531 : Nat.Prime 3136531 := by
  apply primePacked 3136531 15 [2, 3, 5, 104551] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p104551
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p56457559 : Nat.Prime 56457559 := by
  apply primePacked 56457559 3 [2, 3, 3, 3136531] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p3136531
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p1242066299 : Nat.Prime 1242066299 := by
  apply primePacked 1242066299 2 [2, 11, 56457559] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p11 | exact p56457559
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p999999997987891 : Nat.Prime 999999997987891 := by
  apply primePacked 999999997987891 2 [2, 3, 5, 47, 571, 1242066299] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p47 | exact p571 | exact p1242066299
  · decide
  · decide

private theorem p149 : Nat.Prime 149 := by norm_num

set_option maxRecDepth 4096 in
private theorem p1193 : Nat.Prime 1193 := by
  apply primePacked 1193 3 [2, 2, 2, 149] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p149
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p16703 : Nat.Prime 16703 := by
  apply primePacked 16703 5 [2, 7, 1193] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p1193
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p8418313 : Nat.Prime 8418313 := by
  apply primePacked 8418313 5 [2, 2, 2, 3, 3, 7, 16703] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p16703
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p2778043291 : Nat.Prime 2778043291 := by
  apply primePacked 2778043291 2 [2, 3, 5, 11, 8418313] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p11 | exact p8418313
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p999789999997991 : Nat.Prime 999789999997991 := by
  apply primePacked 999789999997991 11 [2, 5, 17, 29, 73, 2778043291] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p17 | exact p29 | exact p73 | exact p2778043291
  · decide
  · decide

private theorem p641 : Nat.Prime 641 := by norm_num

set_option maxRecDepth 4096 in
private theorem p1283 : Nat.Prime 1283 := by
  apply primePacked 1283 2 [2, 641] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> first | exact p2 | exact p641
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p92377 : Nat.Prime 92377 := by
  apply primePacked 92377 7 [2, 2, 2, 3, 3, 1283] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p1283
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p2733091 : Nat.Prime 2733091 := by
  apply primePacked 2733091 3 [2, 3, 5, 17, 23, 233] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p17 | exact p23 | exact p233
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p1803840061 : Nat.Prime 1803840061 := by
  apply primePacked 1803840061 6 [2, 2, 3, 5, 11, 2733091] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p11 | exact p2733091
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p999799999889983 : Nat.Prime 999799999889983 := by
  apply primePacked 999799999889983 6 [2, 3, 92377, 1803840061] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p92377 | exact p1803840061
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p366211 : Nat.Prime 366211 := by
  apply primePacked 366211 2 [2, 3, 3, 5, 13, 313] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p13 | exact p313
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p2124023801 : Nat.Prime 2124023801 := by
  apply primePacked 2124023801 3 [2, 2, 2, 5, 5, 29, 366211] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p29 | exact p366211
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p249249944999749 : Nat.Prime 249249944999749 := by
  apply primePacked 249249944999749 6 [2, 2, 3, 7, 11, 127, 2124023801] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p11 | exact p127 | exact p2124023801
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p996999779998997 : Nat.Prime 996999779998997 := by
  apply primePacked 996999779998997 2 [2, 2, 249249944999749] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p249249944999749
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p10531 : Nat.Prime 10531 := by
  apply primePacked 10531 3 [2, 3, 3, 3, 3, 5, 13] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p13
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p1979 : Nat.Prime 1979 := by
  apply primePacked 1979 2 [2, 23, 43] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p23 | exact p43
  · decide
  · decide

private theorem p337 : Nat.Prime 337 := by norm_num

set_option maxRecDepth 4096 in
private theorem p76163 : Nat.Prime 76163 := by
  apply primePacked 76163 2 [2, 113, 337] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p113 | exact p337
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p10550860391 : Nat.Prime 10550860391 := by
  apply primePacked 10550860391 7 [2, 5, 7, 1979, 76163] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p7 | exact p1979 | exact p76163
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p9999999969985891 : Nat.Prime 9999999969985891 := by
  apply primePacked 9999999969985891 2 [2, 3, 3, 5, 10531, 10550860391] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p10531 | exact p10550860391
  · decide
  · decide

private theorem p251 : Nat.Prime 251 := by norm_num

private theorem p547 : Nat.Prime 547 := by norm_num

set_option maxRecDepth 4096 in
private theorem p8753 : Nat.Prime 8753 := by
  apply primePacked 8753 3 [2, 2, 2, 2, 547] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p547
  · decide
  · decide

private theorem p379 : Nat.Prime 379 := by norm_num

set_option maxRecDepth 4096 in
private theorem p316087 : Nat.Prime 316087 := by
  apply primePacked 316087 5 [2, 3, 139, 379] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p139 | exact p379
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p9482611 : Nat.Prime 9482611 := by
  apply primePacked 9482611 2 [2, 3, 5, 316087] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p316087
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p113791333 : Nat.Prime 113791333 := by
  apply primePacked 113791333 5 [2, 2, 3, 9482611] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p9482611
  · decide
  · decide

set_option maxRecDepth 4096 in
private theorem p9999995998999961 : Nat.Prime 9999995998999961 := by
  apply primePacked 9999995998999961 6 [2, 2, 2, 5, 251, 8753, 113791333] (by decide) (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p251 | exact p8753 | exact p113791333
  · decide
  · decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- All 85 permitted sums from 2 through 128 have explicit prime witnesses. -/
theorem checkedThrough128 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 128)
    (hmod : n % 3 ≠ 0) : hasPrimeDigitSum n := by
  interval_cases n
  · exact ⟨2, p2, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨13, p13, by decide⟩
  · exact ⟨41, p41, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨43, p43, by decide⟩
  · exact ⟨17, p17, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨109, p109, by decide⟩
  · exact ⟨317, p317, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨463, p463, by decide⟩
  · exact ⟨419, p419, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨457, p457, by decide⟩
  · exact ⟨971, p971, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨3691, p3691, by decide⟩
  · exact ⟨6761, p6761, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨9643, p9643, by decide⟩
  · exact ⟨9491, p9491, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨9781, p9781, by decide⟩
  · exact ⟨9791, p9791, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨27847, p27847, by decide⟩
  · exact ⟨67547, p67547, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨75937, p75937, by decide⟩
  · exact ⟨78791, p78791, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨99961, p99961, by decide⟩
  · exact ⟨89567, p89567, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨926983, p926983, by decide⟩
  · exact ⟨569747, p569747, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨476887, p476887, by decide⟩
  · exact ⟨969791, p969791, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨974977, p974977, by decide⟩
  · exact ⟨989981, p989981, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨6897547, p6897547, by decide⟩
  · exact ⟨7685849, p7685849, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨6896893, p6896893, by decide⟩
  · exact ⟨7589489, p7589489, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨9976867, p9976867, by decide⟩
  · exact ⟨7997489, p7997489, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨98986843, p98986843, by decide⟩
  · exact ⟨87769991, p87769991, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨98679991, p98679991, by decide⟩
  · exact ⟨97675997, p97675997, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨99879991, p99879991, by decide⟩
  · exact ⟨95896979, p95896979, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨986998591, p986998591, by decide⟩
  · exact ⟨975888983, p975888983, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨649968997, p649968997, by decide⟩
  · exact ⟨997699991, p997699991, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨989987983, p989987983, by decide⟩
  · exact ⟨987779987, p987779987, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨9764488999, p9764488999, by decide⟩
  · exact ⟨9998986961, p9998986961, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨9494689999, p9494689999, by decide⟩
  · exact ⟨7399689989, p7399689989, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨9999996991, p9999996991, by decide⟩
  · exact ⟨9979889993, p9979889993, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨98999967691, p98999967691, by decide⟩
  · exact ⟨99976879991, p99976879991, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨99999984991, p99999984991, by decide⟩
  · exact ⟨99886968977, p99886968977, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨99999996793, p99999996793, by decide⟩
  · exact ⟨99996959987, p99996959987, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨984959899849, p984959899849, by decide⟩
  · exact ⟨999489799793, p999489799793, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨969979995967, p969979995967, by decide⟩
  · exact ⟨999969996587, p999969996587, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨999978999991, p999978999991, by decide⟩
  · exact ⟨899999699993, p899999699993, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨9978999999571, p9978999999571, by decide⟩
  · exact ⟨8999839999991, p8999839999991, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨9649995998989, p9649995998989, by decide⟩
  · exact ⟨6999999988973, p6999999988973, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨7999979998993, p7999979998993, by decide⟩
  · exact ⟨9985997999987, p9985997999987, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨69998898997873, p69998898997873, by decide⟩
  · exact ⟨96599987975999, p96599987975999, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨99998898997747, p99998898997747, by decide⟩
  · exact ⟨98999899659797, p98999899659797, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨89969969999797, p89969969999797, by decide⟩
  · exact ⟨99999999999791, p99999999999791, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨999989789589793, p999989789589793, by decide⟩
  · exact ⟨998999699975489, p998999699975489, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨999999997987891, p999999997987891, by decide⟩
  · exact ⟨999789999997991, p999789999997991, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨999799999889983, p999799999889983, by decide⟩
  · exact ⟨996999779998997, p996999779998997, by decide⟩
  · exact (hmod (by decide)).elim
  · exact ⟨9999999969985891, p9999999969985891, by decide⟩
  · exact ⟨9999995998999961, p9999995998999961, by decide⟩

/-- The remaining tail in residue class 1 modulo 3. -/
def H1 : Prop := ∀ n : ℕ, 128 < n → n % 3 = 1 → hasPrimeDigitSum n

/-- The remaining tail in residue class 2 modulo 3. -/
def H2 : Prop := ∀ n : ℕ, 128 < n → n % 3 = 2 → hasPrimeDigitSum n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282342.main := by
  intro h1 h2 n hn hm
  by_cases h : n ≤ 128
  · exact checkedThrough128 n hn h hm
  · have hlt : 128 < n := by omega
    have hbound : n % 3 < 3 := Nat.mod_lt _ (by decide)
    by_cases hr : n % 3 = 1
    · exact h1 n hlt hr
    · exact h2 n hlt (by omega)

end OMA.R_oeis_a282342_R1
