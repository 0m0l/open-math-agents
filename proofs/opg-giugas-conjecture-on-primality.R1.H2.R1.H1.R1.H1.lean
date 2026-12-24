import OMAReductions.R_opg_giugas_conjecture_on_primality_R1_H2_R1_H1_R1

-- Step opg-giugas-conjecture-on-primality.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction opg-giugas-conjecture-on-primality.R1.H2.R1.H1.R1
-- Credit: @Smart-turtle

/-!
Assign each prime q the integer demand ceil(99700/q) - 100.
Each row pays equal amounts at two incompatible primes, or pays a
single prime. The kernel checks the divisibility of all pairs, total
cost, and coverage of each candidate. Summing the payments over any
admissible set uses each row at most once.
-/


open Finset

private abbrev Row26 := ℕ × ℕ × ℕ

-- A row (p,r,w) pays w for either endpoint. A zero second endpoint
-- encodes a single payment, since zero cannot belong to the prime set.
private def rows26 : List Row26 :=
  [(5,991,1), (491,983,2), (61,977,3), (5,971,3), (7,967,4), (7,953,5),
    (11,947,6), (5,941,6), (13,937,7), (29,929,8), (17,919,9), (5,911,10),
    (151,907,10), (443,887,13), (7,883,13), (5,881,14), (73,877,14), (431,863,16),
    (11,859,17), (107,857,17), (71,853,17), (419,839,19), (23,829,21), (7,827,21),
    (137,823,22), (5,821,22), (5,811,23), (101,809,24), (199,797,26), (131,787,27),
    (193,773,29), (5,761,32), (7,757,32), (5,751,33), (7,743,35), (41,739,35),
    (61,733,37), (11,727,38), (359,719,39), (59,709,41), (5,701,43), (5,691,45),
    (11,683,46), (13,677,48), (7,673,49), (5,661,51), (7,659,52), (163,653,53),
    (17,647,55), (107,643,56), (5,641,56), (5,631,59), (103,619,62), (7,617,62),
    (17,613,63), (101,607,65), (5,601,66), (13,599,67), (37,593,69), (293,587,70),
    (5,571,75), (71,569,76), (281,563,78), (139,557,79), (7,547,83), (5,541,85),
    (29,523,91), (5,521,92), (127,509,96), (251,503,99), (83,499,100), (5,491,102),
    (239,479,109), (233,467,114), (7,463,116), (5,461,117), (19,457,119), (7,449,123),
    (13,443,113), (73,439,128), (5,431,116), (5,421,137), (11,419,119), (17,409,144),
    (5,401,149), (11,397,152), (97,389,157), (191,383,161), (7,379,164), (31,373,168),
    (61,367,172), (179,359,139), (11,353,183), (29,349,186), (173,347,188), (7,337,196),
    (5,331,202), (79,317,215), (13,313,219), (5,311,221), (17,307,225), (73,293,171),
    (47,283,253), (5,281,177), (23,277,260), (5,271,268), (67,269,271), (131,263,280),
    (5,251,199), (5,241,314), (7,239,209), (29,233,214), (19,229,336), (113,227,340),
    (37,223,348), (5,211,373), (11,199,376), (7,197,407), (5,191,261), (5,181,451),
    (89,179,318), (43,173,289), (83,167,498), (13,157,536), (5,151,551), (37,149,570),
    (23,139,539), (17,137,606), (5,131,355), (7,127,590), (7,113,443), (53,107,759),
    (17,103,806), (5,101,799), (11,89,703), (41,83,504), (13,79,948), (5,71,1212),
    (11,67,1118), (5,61,1323), (29,59,1549), (13,53,1023), (23,47,1769), (7,43,1930),
    (5,41,1793), (5,31,2949), (7,29,1290), (11,23,1646), (5,11,4560), (5,0,2495),
    (7,0,8319), (13,0,4609), (17,0,3857), (19,0,4693), (37,0,1608), (73,0,953),
    (97,0,771), (109,0,815), (163,0,459), (193,0,388), (257,0,288), (433,0,131),
    (487,0,105), (577,0,73), (769,0,30)]

private def charge26 (L : List Row26) (q : ℕ) : ℕ :=
  (L.map fun t => (if q = t.1 then t.2.2 else 0) +
    (if q = t.2.1 then t.2.2 else 0)).sum

private def cost26 (L : List Row26) : ℕ :=
  (L.map fun t => t.2.2).sum

private theorem budget26 (S : Finset ℕ)
    (hi : ∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1)
    (L : List Row26) (he : ∀ t ∈ L, t.1 ∣ t.2.1 - 1) :
    (∑ q ∈ S, charge26 L q) ≤ cost26 L := by
  induction L with
  | nil => simp [charge26, cost26]
  | cons t L ih =>
    have tail := ih (fun r hr => he r (List.mem_cons_of_mem _ hr))
    have step : ∀ q, charge26 (t :: L) q =
        ((if q = t.1 then t.2.2 else 0) + (if q = t.2.1 then t.2.2 else 0)) +
        charge26 L q := by
      intro q
      simp [charge26]
    have cost : cost26 (t :: L) = t.2.2 + cost26 L := by simp [cost26]
    simp only [step, Finset.sum_add_distrib, Finset.sum_ite_eq', cost]
    apply Nat.add_le_add _ tail
    by_cases h : t.1 ∈ S
    · have hr : t.2.1 ∉ S := fun hr => hi _ h _ hr (he t (by simp))
      simp [h, hr]
    · by_cases hr : t.2.1 ∈ S <;> simp [h, hr]

set_option maxRecDepth 4096 in
private theorem rows26_valid : ∀ t ∈ rows26, t.1 ∣ t.2.1 - 1 := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem rows26_cost : cost26 rows26 = 74574 := by
  decide +kernel

private def check26 (q : ℕ) : Bool :=
  if 5 ≤ q ∧ q.Prime then decide ((99700 + q - 1) / q - 100 ≤ charge26 rows26 q)
  else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_0 : (List.range' 0 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_32 : (List.range' 32 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_64 : (List.range' 64 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_96 : (List.range' 96 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_128 : (List.range' 128 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_160 : (List.range' 160 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_192 : (List.range' 192 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_224 : (List.range' 224 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_256 : (List.range' 256 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_288 : (List.range' 288 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_320 : (List.range' 320 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_352 : (List.range' 352 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_384 : (List.range' 384 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_416 : (List.range' 416 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_448 : (List.range' 448 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_480 : (List.range' 480 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_512 : (List.range' 512 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_544 : (List.range' 544 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_576 : (List.range' 576 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_608 : (List.range' 608 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_640 : (List.range' 640 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_672 : (List.range' 672 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_704 : (List.range' 704 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_736 : (List.range' 736 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_768 : (List.range' 768 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_800 : (List.range' 800 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_832 : (List.range' 832 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_864 : (List.range' 864 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_896 : (List.range' 896 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_928 : (List.range' 928 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_960 : (List.range' 960 32).all check26 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem block26_992 : (List.range' 992 5).all check26 = true := by
  decide +kernel

private theorem cover26 (q : ℕ) (hp : q.Prime) (hl : 5 ≤ q) (hu : q < 997) :
    (99700 + q - 1) / q - 100 ≤ charge26 rows26 q := by
  have h : check26 q = true := by
    by_cases h0 : q < 32
    · exact List.all_eq_true.mp block26_0 q (List.mem_range'_1.mpr (by omega))
    by_cases h32 : q < 64
    · exact List.all_eq_true.mp block26_32 q (List.mem_range'_1.mpr (by omega))
    by_cases h64 : q < 96
    · exact List.all_eq_true.mp block26_64 q (List.mem_range'_1.mpr (by omega))
    by_cases h96 : q < 128
    · exact List.all_eq_true.mp block26_96 q (List.mem_range'_1.mpr (by omega))
    by_cases h128 : q < 160
    · exact List.all_eq_true.mp block26_128 q (List.mem_range'_1.mpr (by omega))
    by_cases h160 : q < 192
    · exact List.all_eq_true.mp block26_160 q (List.mem_range'_1.mpr (by omega))
    by_cases h192 : q < 224
    · exact List.all_eq_true.mp block26_192 q (List.mem_range'_1.mpr (by omega))
    by_cases h224 : q < 256
    · exact List.all_eq_true.mp block26_224 q (List.mem_range'_1.mpr (by omega))
    by_cases h256 : q < 288
    · exact List.all_eq_true.mp block26_256 q (List.mem_range'_1.mpr (by omega))
    by_cases h288 : q < 320
    · exact List.all_eq_true.mp block26_288 q (List.mem_range'_1.mpr (by omega))
    by_cases h320 : q < 352
    · exact List.all_eq_true.mp block26_320 q (List.mem_range'_1.mpr (by omega))
    by_cases h352 : q < 384
    · exact List.all_eq_true.mp block26_352 q (List.mem_range'_1.mpr (by omega))
    by_cases h384 : q < 416
    · exact List.all_eq_true.mp block26_384 q (List.mem_range'_1.mpr (by omega))
    by_cases h416 : q < 448
    · exact List.all_eq_true.mp block26_416 q (List.mem_range'_1.mpr (by omega))
    by_cases h448 : q < 480
    · exact List.all_eq_true.mp block26_448 q (List.mem_range'_1.mpr (by omega))
    by_cases h480 : q < 512
    · exact List.all_eq_true.mp block26_480 q (List.mem_range'_1.mpr (by omega))
    by_cases h512 : q < 544
    · exact List.all_eq_true.mp block26_512 q (List.mem_range'_1.mpr (by omega))
    by_cases h544 : q < 576
    · exact List.all_eq_true.mp block26_544 q (List.mem_range'_1.mpr (by omega))
    by_cases h576 : q < 608
    · exact List.all_eq_true.mp block26_576 q (List.mem_range'_1.mpr (by omega))
    by_cases h608 : q < 640
    · exact List.all_eq_true.mp block26_608 q (List.mem_range'_1.mpr (by omega))
    by_cases h640 : q < 672
    · exact List.all_eq_true.mp block26_640 q (List.mem_range'_1.mpr (by omega))
    by_cases h672 : q < 704
    · exact List.all_eq_true.mp block26_672 q (List.mem_range'_1.mpr (by omega))
    by_cases h704 : q < 736
    · exact List.all_eq_true.mp block26_704 q (List.mem_range'_1.mpr (by omega))
    by_cases h736 : q < 768
    · exact List.all_eq_true.mp block26_736 q (List.mem_range'_1.mpr (by omega))
    by_cases h768 : q < 800
    · exact List.all_eq_true.mp block26_768 q (List.mem_range'_1.mpr (by omega))
    by_cases h800 : q < 832
    · exact List.all_eq_true.mp block26_800 q (List.mem_range'_1.mpr (by omega))
    by_cases h832 : q < 864
    · exact List.all_eq_true.mp block26_832 q (List.mem_range'_1.mpr (by omega))
    by_cases h864 : q < 896
    · exact List.all_eq_true.mp block26_864 q (List.mem_range'_1.mpr (by omega))
    by_cases h896 : q < 928
    · exact List.all_eq_true.mp block26_896 q (List.mem_range'_1.mpr (by omega))
    by_cases h928 : q < 960
    · exact List.all_eq_true.mp block26_928 q (List.mem_range'_1.mpr (by omega))
    by_cases h960 : q < 992
    · exact List.all_eq_true.mp block26_960 q (List.mem_range'_1.mpr (by omega))
    exact List.all_eq_true.mp block26_992 q (List.mem_range'_1.mpr (by omega))
  simpa [check26, hp, hl] using h

private theorem entire26 (S : Finset ℕ)
    (hp : ∀ q ∈ S, q.Prime ∧ 5 ≤ q ∧ q < 997)
    (hi : ∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1) :
    (∑ q ∈ S, ((99700 + q - 1) / q - 100)) ≤ 79700 := by
  refine le_trans (b := ∑ q ∈ S, charge26 rows26 q) (Finset.sum_le_sum ?_) ?_
  · intro q hq
    exact cover26 q (hp q hq).1 (hp q hq).2.1 (hp q hq).2.2
  · exact (budget26 S hi rows26 rows26_valid).trans (by rw [rows26_cost]; decide)

private theorem lift26 (S : Finset ℕ) (hp : ∀ q ∈ S, q.Prime ∧ 5 ≤ q ∧ q < 997)
    (h : ∑ q ∈ S, ((99700 + q - 1) / q - 100) ≤ 79700) :
    (∑ q ∈ S, ((997 : ℚ) / q - 1)) ≤ 797 := by
  have hsum : 100 * (∑ q ∈ S, ((997 : ℚ) / q - 1)) ≤
      ((∑ q ∈ S, ((99700 + q - 1) / q - 100) : ℕ) : ℚ) := by
    rw [mul_sum, Nat.cast_sum]
    refine sum_le_sum fun q hq => ?_
    have hpos : 0 < q := (hp q hq).1.pos
    have hqpos : (0 : ℚ) < q := by exact_mod_cast hpos
    let d := (99700 + q - 1) / q
    have hd : 99700 ≤ q * d := by
      have hdm := Nat.div_add_mod (99700 + q - 1) q
      have hm := Nat.mod_lt (99700 + q - 1) hpos
      unfold d
      omega
    have hbound : (99700 : ℚ) / q ≤ (d : ℚ) := by
      apply (div_le_iff₀ hqpos).mpr
      rw [mul_comm]
      exact_mod_cast hd
    have hsub : (d : ℚ) ≤ ((d - 100 : ℕ) : ℚ) + 100 := by
      exact_mod_cast (show d ≤ d - 100 + 100 by omega)
    change 100 * (997 / (q : ℚ) - 1) ≤ ((d - 100 : ℕ) : ℚ)
    rw [mul_sub, ← mul_div_assoc, mul_one]
    norm_num
    linarith
  have h' : ((∑ q ∈ S, ((99700 + q - 1) / q - 100) : ℕ) : ℚ) ≤ 79700 := by
    exact_mod_cast h
  linarith

theorem OMA.solution : OMA.R_opg_giugas_conjecture_on_primality_R1_H2_R1_H1_R1.H1 := by
  intro S hp hi
  exact lift26 S hp (entire26 S hp hi)
