import OMAReductions.R_oeis_a069003_R1

-- Reduction oeis-a069003.R1.H2.R1 of step oeis-a069003.R1.H2.
-- Credit: @kimihiro64
-- The standard Lucas helper is adapted from @i-kacba (A253176.R1),
-- as in the fixed prime-certificate proof for A359199.

namespace OMA.R_oeis_a069003_R1_H2_R1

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





open OMA.S_oeis_a069003 (a)

private def witness (n : ℕ) : Prop :=
  ∃ d : ℕ, (n^2+d^2).Prime ∧ d^2 ≤ 3*(n+1)

private theorem primePacked (N b : ℕ) (fs : List ℕ) (hN : 1<N)
    (hprod : fs.prod=N-1) (hprime : ∀ q ∈ fs, q.Prime)
    (hfirst : modPower b (N-1) N=1)
    (hrest : fs.all (fun q => decide (modPower b ((N-1)/q) N ≠ 1)) = true) : N.Prime := by
  apply prime_from_factors N b fs hN hprod hprime hfirst
  intro q hq
  exact of_decide_eq_true ((List.all_eq_true.mp hrest) q hq)

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p5 : Nat.Prime 5 := by norm_num

private theorem p7 : Nat.Prime 7 := by norm_num

private theorem p11 : Nat.Prime 11 := by norm_num

private theorem p13 : Nat.Prime 13 := by norm_num

private theorem p17 : Nat.Prime 17 := by norm_num

private theorem p19 : Nat.Prime 19 := by norm_num

private theorem p23 : Nat.Prime 23 := by norm_num

private theorem p29 : Nat.Prime 29 := by norm_num

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p37 : Nat.Prime 37 := by norm_num

private theorem p41 : Nat.Prime 41 := by norm_num

private theorem p43 : Nat.Prime 43 := by norm_num

private theorem p47 : Nat.Prime 47 := by norm_num

private theorem p53 : Nat.Prime 53 := by norm_num

private theorem p59 : Nat.Prime 59 := by norm_num

private theorem p61 : Nat.Prime 61 := by norm_num

private theorem p67 : Nat.Prime 67 := by norm_num

private theorem p71 : Nat.Prime 71 := by norm_num

private theorem p73 : Nat.Prime 73 := by norm_num

private theorem p79 : Nat.Prime 79 := by norm_num

private theorem p83 : Nat.Prime 83 := by norm_num

private theorem p89 : Nat.Prime 89 := by norm_num

private theorem p97 : Nat.Prime 97 := by norm_num

private theorem p101 : Nat.Prime 101 := by norm_num

private theorem p103 : Nat.Prime 103 := by norm_num

private theorem p107 : Nat.Prime 107 := by norm_num

private theorem p113 : Nat.Prime 113 := by norm_num

private theorem p127 : Nat.Prime 127 := by norm_num

private theorem p131 : Nat.Prime 131 := by norm_num

private theorem p137 : Nat.Prime 137 := by norm_num

private theorem p139 : Nat.Prime 139 := by norm_num

private theorem p149 : Nat.Prime 149 := by norm_num

private theorem p151 : Nat.Prime 151 := by norm_num

private theorem p157 : Nat.Prime 157 := by norm_num

private theorem p163 : Nat.Prime 163 := by norm_num

private theorem p167 : Nat.Prime 167 := by norm_num

private theorem p173 : Nat.Prime 173 := by norm_num

private theorem p179 : Nat.Prime 179 := by norm_num

private theorem p181 : Nat.Prime 181 := by norm_num

private theorem p191 : Nat.Prime 191 := by norm_num

private theorem p193 : Nat.Prime 193 := by norm_num

private theorem p197 : Nat.Prime 197 := by norm_num

private theorem p199 : Nat.Prime 199 := by norm_num

private theorem p211 : Nat.Prime 211 := by norm_num

private theorem p223 : Nat.Prime 223 := by norm_num

private theorem p229 : Nat.Prime 229 := by norm_num

private theorem p239 : Nat.Prime 239 := by norm_num

private theorem p241 : Nat.Prime 241 := by norm_num

private theorem p251 : Nat.Prime 251 := by norm_num

private theorem p257 : Nat.Prime 257 := by norm_num

private theorem p263 : Nat.Prime 263 := by norm_num

private theorem p269 : Nat.Prime 269 := by norm_num

private theorem p277 : Nat.Prime 277 := by norm_num

private theorem p281 : Nat.Prime 281 := by norm_num

private theorem p293 : Nat.Prime 293 := by norm_num

private theorem p307 : Nat.Prime 307 := by norm_num

private theorem p311 : Nat.Prime 311 := by norm_num

private theorem p313 : Nat.Prime 313 := by norm_num

private theorem p317 : Nat.Prime 317 := by norm_num

private theorem p337 : Nat.Prime 337 := by norm_num

private theorem p347 : Nat.Prime 347 := by norm_num

private theorem p349 : Nat.Prime 349 := by norm_num

private theorem p353 : Nat.Prime 353 := by norm_num

private theorem p367 : Nat.Prime 367 := by norm_num

private theorem p379 : Nat.Prime 379 := by norm_num

private theorem p383 : Nat.Prime 383 := by norm_num

private theorem p397 : Nat.Prime 397 := by norm_num

private theorem p401 : Nat.Prime 401 := by norm_num

private theorem p409 : Nat.Prime 409 := by norm_num

private theorem p421 : Nat.Prime 421 := by norm_num

private theorem p433 : Nat.Prime 433 := by norm_num

private theorem p439 : Nat.Prime 439 := by norm_num

private theorem p443 : Nat.Prime 443 := by norm_num

private theorem p457 : Nat.Prime 457 := by norm_num

private theorem p461 : Nat.Prime 461 := by norm_num

private theorem p463 : Nat.Prime 463 := by norm_num

private theorem p467 : Nat.Prime 467 := by norm_num

private theorem p479 : Nat.Prime 479 := by norm_num

private theorem p491 : Nat.Prime 491 := by norm_num

private theorem p499 : Nat.Prime 499 := by norm_num

private theorem p509 : Nat.Prime 509 := by norm_num

private theorem p521 : Nat.Prime 521 := by norm_num

private theorem p523 : Nat.Prime 523 := by norm_num

private theorem p541 : Nat.Prime 541 := by norm_num

private theorem p593 : Nat.Prime 593 := by norm_num

private theorem p599 : Nat.Prime 599 := by norm_num

private theorem p601 : Nat.Prime 601 := by norm_num

private theorem p607 : Nat.Prime 607 := by norm_num

private theorem p613 : Nat.Prime 613 := by norm_num

private theorem p617 : Nat.Prime 617 := by norm_num

private theorem p647 : Nat.Prime 647 := by norm_num

private theorem p677 : Nat.Prime 677 := by norm_num

private theorem p691 : Nat.Prime 691 := by norm_num

private theorem p739 : Nat.Prime 739 := by norm_num

private theorem p751 : Nat.Prime 751 := by norm_num

private theorem p773 : Nat.Prime 773 := by norm_num

private theorem p809 : Nat.Prime 809 := by norm_num

private theorem p829 : Nat.Prime 829 := by norm_num

private theorem p859 : Nat.Prime 859 := by norm_num

private theorem p863 : Nat.Prime 863 := by norm_num

private theorem p877 : Nat.Prime 877 := by norm_num

private theorem p887 : Nat.Prime 887 := by norm_num

private theorem p937 : Nat.Prime 937 := by norm_num

private theorem p947 : Nat.Prime 947 := by norm_num

private theorem p983 : Nat.Prime 983 := by norm_num

private theorem p1013 : Nat.Prime 1013 := by norm_num

private theorem p1021 : Nat.Prime 1021 := by norm_num

private theorem p1039 : Nat.Prime 1039 := by norm_num

private theorem p1061 : Nat.Prime 1061 := by norm_num

private theorem p1091 : Nat.Prime 1091 := by norm_num

private theorem p1097 : Nat.Prime 1097 := by norm_num

private theorem p1109 : Nat.Prime 1109 := by norm_num

private theorem p1117 : Nat.Prime 1117 := by norm_num

private theorem p1129 : Nat.Prime 1129 := by norm_num

private theorem p1151 : Nat.Prime 1151 := by norm_num

private theorem p1193 : Nat.Prime 1193 := by norm_num

private theorem p1201 : Nat.Prime 1201 := by norm_num

private theorem p1213 : Nat.Prime 1213 := by norm_num

private theorem p1217 : Nat.Prime 1217 := by norm_num

private theorem p1229 : Nat.Prime 1229 := by norm_num

private theorem p1291 : Nat.Prime 1291 := by norm_num

private theorem p1321 : Nat.Prime 1321 := by norm_num

private theorem p1327 : Nat.Prime 1327 := by norm_num

private theorem p1429 : Nat.Prime 1429 := by norm_num

private theorem p1453 : Nat.Prime 1453 := by norm_num

private theorem p1483 : Nat.Prime 1483 := by norm_num

private theorem p1511 : Nat.Prime 1511 := by norm_num

private theorem p1523 : Nat.Prime 1523 := by norm_num

private theorem p1531 : Nat.Prime 1531 := by norm_num

private theorem p1549 : Nat.Prime 1549 := by norm_num

private theorem p1553 : Nat.Prime 1553 := by norm_num

private theorem p1559 : Nat.Prime 1559 := by norm_num

private theorem p1567 : Nat.Prime 1567 := by norm_num

private theorem p1607 : Nat.Prime 1607 := by norm_num

private theorem p1609 : Nat.Prime 1609 := by norm_num

private theorem p1627 : Nat.Prime 1627 := by norm_num

private theorem p1693 : Nat.Prime 1693 := by norm_num

private theorem p1697 : Nat.Prime 1697 := by norm_num

private theorem p1699 : Nat.Prime 1699 := by norm_num

private theorem p1709 : Nat.Prime 1709 := by norm_num

private theorem p1721 : Nat.Prime 1721 := by norm_num

private theorem p1811 : Nat.Prime 1811 := by norm_num

private theorem p1889 : Nat.Prime 1889 := by norm_num

private theorem p1973 : Nat.Prime 1973 := by norm_num

private theorem p1993 : Nat.Prime 1993 := by norm_num

private theorem p2069 : Nat.Prime 2069 := by norm_num

private theorem p2081 : Nat.Prime 2081 := by norm_num

private theorem p2083 : Nat.Prime 2083 := by norm_num

private theorem p2207 : Nat.Prime 2207 := by norm_num

private theorem p2237 : Nat.Prime 2237 := by norm_num

private theorem p2467 : Nat.Prime 2467 := by norm_num

private theorem p2477 : Nat.Prime 2477 := by norm_num

private theorem p2609 : Nat.Prime 2609 := by norm_num

private theorem p2617 : Nat.Prime 2617 := by norm_num

private theorem p2711 : Nat.Prime 2711 := by norm_num

private theorem p2713 : Nat.Prime 2713 := by norm_num

private theorem p2749 : Nat.Prime 2749 := by norm_num

private theorem p2797 : Nat.Prime 2797 := by norm_num

private theorem p3049 : Nat.Prime 3049 := by
  apply primePacked 3049 11 [2,2,2,3,127] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p127

private theorem p3137 : Nat.Prime 3137 := by
  apply primePacked 3137 3 [2,2,2,2,2,2,7,7] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7

private theorem p3169 : Nat.Prime 3169 := by
  apply primePacked 3169 7 [2,2,2,2,2,3,3,11] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p11

private theorem p3319 : Nat.Prime 3319 := by
  apply primePacked 3319 6 [2,3,7,79] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p79

private theorem p3347 : Nat.Prime 3347 := by
  apply primePacked 3347 2 [2,7,239] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p239

private theorem p3527 : Nat.Prime 3527 := by
  apply primePacked 3527 5 [2,41,43] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p41 | exact p43

private theorem p3557 : Nat.Prime 3557 := by
  apply primePacked 3557 2 [2,2,7,127] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p127

private theorem p3643 : Nat.Prime 3643 := by
  apply primePacked 3643 2 [2,3,607] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p607

private theorem p3673 : Nat.Prime 3673 := by
  apply primePacked 3673 5 [2,2,2,3,3,3,17] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p17

private theorem p3709 : Nat.Prime 3709 := by
  apply primePacked 3709 2 [2,2,3,3,103] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p103

private theorem p3833 : Nat.Prime 3833 := by
  apply primePacked 3833 3 [2,2,2,479] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p479

private theorem p3853 : Nat.Prime 3853 := by
  apply primePacked 3853 2 [2,2,3,3,107] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p107

private theorem p4019 : Nat.Prime 4019 := by
  apply primePacked 4019 2 [2,7,7,41] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p41

private theorem p4639 : Nat.Prime 4639 := by
  apply primePacked 4639 3 [2,3,773] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p773

private theorem p4673 : Nat.Prime 4673 := by
  apply primePacked 4673 3 [2,2,2,2,2,2,73] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p73

private theorem p4877 : Nat.Prime 4877 := by
  apply primePacked 4877 2 [2,2,23,53] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p23 | exact p53

private theorem p4889 : Nat.Prime 4889 := by
  apply primePacked 4889 3 [2,2,2,13,47] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p13 | exact p47

private theorem p4937 : Nat.Prime 4937 := by
  apply primePacked 4937 3 [2,2,2,617] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p617

private theorem p4943 : Nat.Prime 4943 := by
  apply primePacked 4943 7 [2,7,353] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p353

private theorem p4967 : Nat.Prime 4967 := by
  apply primePacked 4967 5 [2,13,191] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p13 | exact p191

private theorem p5021 : Nat.Prime 5021 := by
  apply primePacked 5021 3 [2,2,5,251] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p251

private theorem p5051 : Nat.Prime 5051 := by
  apply primePacked 5051 2 [2,5,5,101] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p101

private theorem p5081 : Nat.Prime 5081 := by
  apply primePacked 5081 3 [2,2,2,5,127] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p127

private theorem p5179 : Nat.Prime 5179 := by
  apply primePacked 5179 2 [2,3,863] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p863

private theorem p5309 : Nat.Prime 5309 := by
  apply primePacked 5309 2 [2,2,1327] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p1327

private theorem p5407 : Nat.Prime 5407 := by
  apply primePacked 5407 3 [2,3,17,53] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p17 | exact p53

private theorem p5417 : Nat.Prime 5417 := by
  apply primePacked 5417 3 [2,2,2,677] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p677

private theorem p5501 : Nat.Prime 5501 := by
  apply primePacked 5501 2 [2,2,5,5,5,11] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p11

private theorem p5519 : Nat.Prime 5519 := by
  apply primePacked 5519 13 [2,31,89] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p31 | exact p89

private theorem p5623 : Nat.Prime 5623 := by
  apply primePacked 5623 5 [2,3,937] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p937

private theorem p5737 : Nat.Prime 5737 := by
  apply primePacked 5737 5 [2,2,2,3,239] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p239

private theorem p5783 : Nat.Prime 5783 := by
  apply primePacked 5783 7 [2,7,7,59] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p59

private theorem p5791 : Nat.Prime 5791 := by
  apply primePacked 5791 6 [2,3,5,193] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p193

private theorem p5801 : Nat.Prime 5801 := by
  apply primePacked 5801 3 [2,2,2,5,5,29] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p29

private theorem p5849 : Nat.Prime 5849 := by
  apply primePacked 5849 3 [2,2,2,17,43] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p17 | exact p43

private theorem p5869 : Nat.Prime 5869 := by
  apply primePacked 5869 2 [2,2,3,3,163] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p163

private theorem p6079 : Nat.Prime 6079 := by
  apply primePacked 6079 17 [2,3,1013] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p1013

private theorem p6163 : Nat.Prime 6163 := by
  apply primePacked 6163 3 [2,3,13,79] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p13 | exact p79

private theorem p6203 : Nat.Prime 6203 := by
  apply primePacked 6203 2 [2,7,443] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p443

private theorem p6421 : Nat.Prime 6421 := by
  apply primePacked 6421 6 [2,2,3,5,107] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p107

private theorem p6607 : Nat.Prime 6607 := by
  apply primePacked 6607 3 [2,3,3,367] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p367

private theorem p6967 : Nat.Prime 6967 := by
  apply primePacked 6967 5 [2,3,3,3,3,43] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p43

private theorem p6971 : Nat.Prime 6971 := by
  apply primePacked 6971 2 [2,5,17,41] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p17 | exact p41

private theorem p7121 : Nat.Prime 7121 := by
  apply primePacked 7121 3 [2,2,2,2,5,89] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p89

private theorem p7207 : Nat.Prime 7207 := by
  apply primePacked 7207 3 [2,3,1201] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p1201

private theorem p7549 : Nat.Prime 7549 := by
  apply primePacked 7549 2 [2,2,3,17,37] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p17 | exact p37

private theorem p7681 : Nat.Prime 7681 := by
  apply primePacked 7681 17 [2,2,2,2,2,2,2,2,2,3,5] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5

private theorem p8263 : Nat.Prime 8263 := by
  apply primePacked 8263 3 [2,3,3,3,3,3,17] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p17

private theorem p8521 : Nat.Prime 8521 := by
  apply primePacked 8521 13 [2,2,2,3,5,71] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p71

private theorem p9001 : Nat.Prime 9001 := by
  apply primePacked 9001 7 [2,2,2,3,3,5,5,5] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5

private theorem p9187 : Nat.Prime 9187 := by
  apply primePacked 9187 3 [2,3,1531] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p1531

private theorem p9199 : Nat.Prime 9199 := by
  apply primePacked 9199 3 [2,3,3,7,73] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p73

private theorem p9371 : Nat.Prime 9371 := by
  apply primePacked 9371 2 [2,5,937] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p937

private theorem p9479 : Nat.Prime 9479 := by
  apply primePacked 9479 7 [2,7,677] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p677

private theorem p9629 : Nat.Prime 9629 := by
  apply primePacked 9629 2 [2,2,29,83] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p29 | exact p83

private theorem p9857 : Nat.Prime 9857 := by
  apply primePacked 9857 5 [2,2,2,2,2,2,2,7,11] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p11

private theorem p10039 : Nat.Prime 10039 := by
  apply primePacked 10039 3 [2,3,7,239] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p239

private theorem p10159 : Nat.Prime 10159 := by
  apply primePacked 10159 3 [2,3,1693] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p1693

private theorem p10973 : Nat.Prime 10973 := by
  apply primePacked 10973 2 [2,2,13,211] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p13 | exact p211

private theorem p11467 : Nat.Prime 11467 := by
  apply primePacked 11467 5 [2,3,3,7,7,13] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p13

private theorem p11699 : Nat.Prime 11699 := by
  apply primePacked 11699 2 [2,5849] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> first | exact p2 | exact p5849

private theorem p11777 : Nat.Prime 11777 := by
  apply primePacked 11777 3 [2,2,2,2,2,2,2,2,2,23] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p23

private theorem p11839 : Nat.Prime 11839 := by
  apply primePacked 11839 3 [2,3,1973] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p1973

private theorem p12253 : Nat.Prime 12253 := by
  apply primePacked 12253 2 [2,2,3,1021] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p1021

private theorem p12323 : Nat.Prime 12323 := by
  apply primePacked 12323 2 [2,61,101] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p61 | exact p101

private theorem p12457 : Nat.Prime 12457 := by
  apply primePacked 12457 10 [2,2,2,3,3,173] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p173

private theorem p12487 : Nat.Prime 12487 := by
  apply primePacked 12487 3 [2,3,2081] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p2081

private theorem p13591 : Nat.Prime 13591 := by
  apply primePacked 13591 3 [2,3,3,5,151] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p151

private theorem p13613 : Nat.Prime 13613 := by
  apply primePacked 13613 2 [2,2,41,83] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p41 | exact p83

private theorem p14051 : Nat.Prime 14051 := by
  apply primePacked 14051 2 [2,5,5,281] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p281

private theorem p14243 : Nat.Prime 14243 := by
  apply primePacked 14243 2 [2,7121] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> first | exact p2 | exact p7121

private theorem p14327 : Nat.Prime 14327 := by
  apply primePacked 14327 5 [2,13,19,29] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p13 | exact p19 | exact p29

private theorem p14551 : Nat.Prime 14551 := by
  apply primePacked 14551 3 [2,3,5,5,97] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p97

private theorem p14563 : Nat.Prime 14563 := by
  apply primePacked 14563 3 [2,3,3,809] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p809

private theorem p16823 : Nat.Prime 16823 := by
  apply primePacked 16823 5 [2,13,647] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p13 | exact p647

private theorem p16901 : Nat.Prime 16901 := by
  apply primePacked 16901 2 [2,2,5,5,13,13] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p13

private theorem p16937 : Nat.Prime 16937 := by
  apply primePacked 16937 3 [2,2,2,29,73] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p29 | exact p73

private theorem p18959 : Nat.Prime 18959 := by
  apply primePacked 18959 13 [2,9479] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> first | exact p2 | exact p9479

private theorem p19001 : Nat.Prime 19001 := by
  apply primePacked 19001 3 [2,2,2,5,5,5,19] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p19

private theorem p19009 : Nat.Prime 19009 := by
  apply primePacked 19009 23 [2,2,2,2,2,2,3,3,3,11] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p11

private theorem p19181 : Nat.Prime 19181 := by
  apply primePacked 19181 2 [2,2,5,7,137] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p7 | exact p137

private theorem p19309 : Nat.Prime 19309 := by
  apply primePacked 19309 6 [2,2,3,1609] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p1609

private theorem p19661 : Nat.Prime 19661 := by
  apply primePacked 19661 2 [2,2,5,983] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p983

private theorem p19759 : Nat.Prime 19759 := by
  apply primePacked 19759 3 [2,3,37,89] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p37 | exact p89

private theorem p20107 : Nat.Prime 20107 := by
  apply primePacked 20107 2 [2,3,3,1117] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p1117

private theorem p20593 : Nat.Prime 20593 := by
  apply primePacked 20593 5 [2,2,2,2,3,3,11,13] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p11 | exact p13

private theorem p20749 : Nat.Prime 20749 := by
  apply primePacked 20749 2 [2,2,3,7,13,19] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p13 | exact p19

private theorem p21001 : Nat.Prime 21001 := by
  apply primePacked 21001 11 [2,2,2,3,5,5,5,7] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p7

private theorem p21061 : Nat.Prime 21061 := by
  apply primePacked 21061 7 [2,2,3,3,3,3,5,13] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p13

private theorem p22067 : Nat.Prime 22067 := by
  apply primePacked 22067 2 [2,11,17,59] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p11 | exact p17 | exact p59

private theorem p22073 : Nat.Prime 22073 := by
  apply primePacked 22073 3 [2,2,2,31,89] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p31 | exact p89

private theorem p23029 : Nat.Prime 23029 := by
  apply primePacked 23029 2 [2,2,3,19,101] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p19 | exact p101

private theorem p23251 : Nat.Prime 23251 := by
  apply primePacked 23251 2 [2,3,5,5,5,31] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p31

private theorem p23563 : Nat.Prime 23563 := by
  apply primePacked 23563 2 [2,3,3,7,11,17] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p11 | exact p17

private theorem p24551 : Nat.Prime 24551 := by
  apply primePacked 24551 7 [2,5,5,491] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p491

private theorem p25229 : Nat.Prime 25229 := by
  apply primePacked 25229 2 [2,2,7,17,53] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p17 | exact p53

private theorem p25841 : Nat.Prime 25841 := by
  apply primePacked 25841 3 [2,2,2,2,5,17,19] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p17 | exact p19

private theorem p26317 : Nat.Prime 26317 := by
  apply primePacked 26317 6 [2,2,3,3,17,43] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p17 | exact p43

private theorem p26777 : Nat.Prime 26777 := by
  apply primePacked 26777 3 [2,2,2,3347] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3347

private theorem p27751 : Nat.Prime 27751 := by
  apply primePacked 27751 3 [2,3,5,5,5,37] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p37

private theorem p27941 : Nat.Prime 27941 := by
  apply primePacked 27941 2 [2,2,5,11,127] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p11 | exact p127

private theorem p29401 : Nat.Prime 29401 := by
  apply primePacked 29401 13 [2,2,2,3,5,5,7,7] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p7

private theorem p29833 : Nat.Prime 29833 := by
  apply primePacked 29833 5 [2,2,2,3,11,113] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p11 | exact p113

private theorem p33739 : Nat.Prime 33739 := by
  apply primePacked 33739 2 [2,3,5623] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5623

private theorem p34763 : Nat.Prime 34763 := by
  apply primePacked 34763 2 [2,7,13,191] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p13 | exact p191

private theorem p40637 : Nat.Prime 40637 := by
  apply primePacked 40637 2 [2,2,10159] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p10159

private theorem p44221 : Nat.Prime 44221 := by
  apply primePacked 44221 2 [2,2,3,5,11,67] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p11 | exact p67

private theorem p46489 : Nat.Prime 46489 := by
  apply primePacked 46489 29 [2,2,2,3,13,149] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p13 | exact p149

private theorem p49121 : Nat.Prime 49121 := by
  apply primePacked 49121 3 [2,2,2,2,2,5,307] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p307

private theorem p51683 : Nat.Prime 51683 := by
  apply primePacked 51683 2 [2,25841] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> first | exact p2 | exact p25841

private theorem p54979 : Nat.Prime 54979 := by
  apply primePacked 54979 3 [2,3,7,7,11,17] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p11 | exact p17

private theorem p58757 : Nat.Prime 58757 := by
  apply primePacked 58757 2 [2,2,37,397] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p37 | exact p397

private theorem p67741 : Nat.Prime 67741 := by
  apply primePacked 67741 6 [2,2,3,5,1129] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p1129

private theorem p70181 : Nat.Prime 70181 := by
  apply primePacked 70181 7 [2,2,5,11,11,29] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p11 | exact p29

private theorem p70663 : Nat.Prime 70663 := by
  apply primePacked 70663 3 [2,3,11777] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p11777

private theorem p75389 : Nat.Prime 75389 := by
  apply primePacked 75389 2 [2,2,47,401] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p47 | exact p401

private theorem p76603 : Nat.Prime 76603 := by
  apply primePacked 76603 2 [2,3,17,751] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p17 | exact p751

private theorem p77267 : Nat.Prime 77267 := by
  apply primePacked 77267 2 [2,7,5519] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p5519

private theorem p77479 : Nat.Prime 77479 := by
  apply primePacked 77479 6 [2,3,37,349] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p37 | exact p349

private theorem p82373 : Nat.Prime 82373 := by
  apply primePacked 82373 2 [2,2,20593] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p20593

private theorem p86353 : Nat.Prime 86353 := by
  apply primePacked 86353 10 [2,2,2,2,3,7,257] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p257

private theorem p92051 : Nat.Prime 92051 := by
  apply primePacked 92051 6 [2,5,5,7,263] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p7 | exact p263

private theorem p94253 : Nat.Prime 94253 := by
  apply primePacked 94253 2 [2,2,23563] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p23563

private theorem p96601 : Nat.Prime 96601 := by
  apply primePacked 96601 11 [2,2,2,3,5,5,7,23] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p7 | exact p23

private theorem p102547 : Nat.Prime 102547 := by
  apply primePacked 102547 2 [2,3,3,3,3,3,211] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p211

private theorem p103951 : Nat.Prime 103951 := by
  apply primePacked 103951 6 [2,3,3,3,5,5,7,11] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p7 | exact p11

private theorem p108217 : Nat.Prime 108217 := by
  apply primePacked 108217 5 [2,2,2,3,3,3,3,167] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p167

private theorem p127681 : Nat.Prime 127681 := by
  apply primePacked 127681 13 [2,2,2,2,2,2,3,5,7,19] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p7 | exact p19

private theorem p132103 : Nat.Prime 132103 := by
  apply primePacked 132103 3 [2,3,3,41,179] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p41 | exact p179

private theorem p150779 : Nat.Prime 150779 := by
  apply primePacked 150779 2 [2,75389] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> first | exact p2 | exact p75389

private theorem p153763 : Nat.Prime 153763 := by
  apply primePacked 153763 2 [2,3,7,7,523] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p523

private theorem p168083 : Nat.Prime 168083 := by
  apply primePacked 168083 2 [2,31,2711] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p31 | exact p2711

private theorem p185957 : Nat.Prime 185957 := by
  apply primePacked 185957 2 [2,2,46489] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p46489

private theorem p199313 : Nat.Prime 199313 := by
  apply primePacked 199313 3 [2,2,2,2,12457] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p12457

private theorem p210421 : Nat.Prime 210421 := by
  apply primePacked 210421 6 [2,2,3,3,5,7,167] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p7 | exact p167

private theorem p212281 : Nat.Prime 212281 := by
  apply primePacked 212281 7 [2,2,2,3,5,29,61] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p29 | exact p61

private theorem p213467 : Nat.Prime 213467 := by
  apply primePacked 213467 2 [2,11,31,313] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p11 | exact p31 | exact p313

private theorem p219917 : Nat.Prime 219917 := by
  apply primePacked 219917 2 [2,2,54979] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p54979

private theorem p225751 : Nat.Prime 225751 := by
  apply primePacked 225751 6 [2,3,5,5,5,7,43] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p7 | exact p43

private theorem p228013 : Nat.Prime 228013 := by
  apply primePacked 228013 2 [2,2,3,19001] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p19001

private theorem p271981 : Nat.Prime 271981 := by
  apply primePacked 271981 2 [2,2,3,3,5,1511] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p1511

private theorem p288191 : Nat.Prime 288191 := by
  apply primePacked 288191 7 [2,5,7,23,179] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p7 | exact p23 | exact p179

private theorem p306349 : Nat.Prime 306349 := by
  apply primePacked 306349 2 [2,2,3,7,7,521] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p521

private theorem p310283 : Nat.Prime 310283 := by
  apply primePacked 310283 6 [2,7,37,599] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p37 | exact p599

private theorem p321611 : Nat.Prime 321611 := by
  apply primePacked 321611 6 [2,5,29,1109] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p29 | exact p1109

private theorem p355501 : Nat.Prime 355501 := by
  apply primePacked 355501 6 [2,2,3,3,5,5,5,79] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p79

private theorem p357997 : Nat.Prime 357997 := by
  apply primePacked 357997 2 [2,2,3,29833] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p29833

private theorem p369841 : Nat.Prime 369841 := by
  apply primePacked 369841 11 [2,2,2,2,3,5,23,67] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p23 | exact p67

private theorem p394501 : Nat.Prime 394501 := by
  apply primePacked 394501 10 [2,2,3,5,5,5,263] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p263

private theorem p396043 : Nat.Prime 396043 := by
  apply primePacked 396043 3 [2,3,149,443] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p149 | exact p443

private theorem p398627 : Nat.Prime 398627 := by
  apply primePacked 398627 2 [2,199313] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> first | exact p2 | exact p199313

private theorem p402769 : Nat.Prime 402769 := by
  apply primePacked 402769 14 [2,2,2,2,3,3,2797] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p2797

private theorem p406447 : Nat.Prime 406447 := by
  apply primePacked 406447 3 [2,3,67741] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p67741

private theorem p421639 : Nat.Prime 421639 := by
  apply primePacked 421639 7 [2,3,7,10039] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p10039

private theorem p434167 : Nat.Prime 434167 := by
  apply primePacked 434167 3 [2,3,269,269] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p269

private theorem p436607 : Nat.Prime 436607 := by
  apply primePacked 436607 5 [2,199,1097] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p199 | exact p1097

private theorem p513923 : Nat.Prime 513923 := by
  apply primePacked 513923 2 [2,293,877] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p293 | exact p877

private theorem p591421 : Nat.Prime 591421 := by
  apply primePacked 591421 2 [2,2,3,5,9857] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p9857

private theorem p608011 : Nat.Prime 608011 := by
  apply primePacked 608011 3 [2,3,5,13,1559] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p13 | exact p1559

private theorem p620947 : Nat.Prime 620947 := by
  apply primePacked 620947 2 [2,3,3,3,3,3833] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p3833

private theorem p639601 : Nat.Prime 639601 := by
  apply primePacked 639601 11 [2,2,2,2,3,5,5,13,41] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p13 | exact p41

private theorem p751001 : Nat.Prime 751001 := by
  apply primePacked 751001 3 [2,2,2,5,5,5,751] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p751

private theorem p755009 : Nat.Prime 755009 := by
  apply primePacked 755009 3 [2,2,2,2,2,2,47,251] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p47 | exact p251

private theorem p774703 : Nat.Prime 774703 := by
  apply primePacked 774703 3 [2,3,3,193,223] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p193 | exact p223

private theorem p789511 : Nat.Prime 789511 := by
  apply primePacked 789511 7 [2,3,5,26317] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p26317

private theorem p796193 : Nat.Prime 796193 := by
  apply primePacked 796193 3 [2,2,2,2,2,139,179] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p139 | exact p179

private theorem p799801 : Nat.Prime 799801 := by
  apply primePacked 799801 11 [2,2,2,3,5,5,31,43] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p31 | exact p43

private theorem p806543 : Nat.Prime 806543 := by
  apply primePacked 806543 10 [2,11,61,601] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p11 | exact p61 | exact p601

private theorem p823231 : Nat.Prime 823231 := by
  apply primePacked 823231 3 [2,3,3,3,5,3049] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p3049

private theorem p833201 : Nat.Prime 833201 := by
  apply primePacked 833201 3 [2,2,2,2,5,5,2083] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p2083

private theorem p842173 : Nat.Prime 842173 := by
  apply primePacked 842173 2 [2,2,3,70181] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p70181

private theorem p865121 : Nat.Prime 865121 := by
  apply primePacked 865121 3 [2,2,2,2,2,5,5407] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p5407

private theorem p873781 : Nat.Prime 873781 := by
  apply primePacked 873781 6 [2,2,3,5,14563] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p14563

private theorem p1202057 : Nat.Prime 1202057 := by
  apply primePacked 1202057 3 [2,2,2,31,37,131] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p31 | exact p37 | exact p131

private theorem p1225397 : Nat.Prime 1225397 := by
  apply primePacked 1225397 2 [2,2,306349] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p306349

private theorem p1238759 : Nat.Prime 1238759 := by
  apply primePacked 1238759 7 [2,127,4877] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p127 | exact p4877

private theorem p1260887 : Nat.Prime 1260887 := by
  apply primePacked 1260887 5 [2,11,37,1549] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p11 | exact p37 | exact p1549

private theorem p1308977 : Nat.Prime 1308977 := by
  apply primePacked 1308977 3 [2,2,2,2,23,3557] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p23 | exact p3557

private theorem p2337913 : Nat.Prime 2337913 := by
  apply primePacked 2337913 5 [2,2,2,3,3,19,1709] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p19 | exact p1709

private theorem p2357809 : Nat.Prime 2357809 := by
  apply primePacked 2357809 7 [2,2,2,2,3,49121] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p49121

private theorem p2360833 : Nat.Prime 2360833 := by
  apply primePacked 2360833 5 [2,2,2,2,2,2,2,2,2,3,29,53] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p29 | exact p53

private theorem p2367007 : Nat.Prime 2367007 := by
  apply primePacked 2367007 3 [2,3,394501] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p394501

private theorem p2407177 : Nat.Prime 2407177 := by
  apply primePacked 2407177 5 [2,2,2,3,3,67,499] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p67 | exact p499

private theorem p2441407 : Nat.Prime 2441407 := by
  apply primePacked 2441407 3 [2,3,11,71,521] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p11 | exact p71 | exact p521

private theorem p2501143 : Nat.Prime 2501143 := by
  apply primePacked 2501143 3 [2,3,7,17,31,113] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p17 | exact p31 | exact p113

private theorem p2525053 : Nat.Prime 2525053 := by
  apply primePacked 2525053 2 [2,2,3,210421] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p210421

private theorem p9006197 : Nat.Prime 9006197 := by
  apply primePacked 9006197 2 [2,2,613,3673] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p613 | exact p3673

private theorem p9012013 : Nat.Prime 9012013 := by
  apply primePacked 9012013 2 [2,2,3,751001] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p751001

private theorem p9018013 : Nat.Prime 9018013 := by
  apply primePacked 9018013 2 [2,2,3,277,2713] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p277 | exact p2713

private theorem p9024137 : Nat.Prime 9024137 := by
  apply primePacked 9024137 3 [2,2,2,11,102547] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p11 | exact p102547

private theorem p9030041 : Nat.Prime 9030041 := by
  apply primePacked 9030041 3 [2,2,2,5,225751] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p225751

private theorem p9036997 : Nat.Prime 9036997 := by
  apply primePacked 9036997 2 [2,2,3,17,31,1429] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p17 | exact p31 | exact p1429

private theorem p9042053 : Nat.Prime 9042053 := by
  apply primePacked 9042053 2 [2,2,67,33739] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p67 | exact p33739

private theorem p9048289 : Nat.Prime 9048289 := by
  apply primePacked 9048289 11 [2,2,2,2,2,3,94253] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p94253

private theorem p9054277 : Nat.Prime 9054277 := by
  apply primePacked 9054277 2 [2,2,3,7,11,41,239] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p11 | exact p41 | exact p239

private theorem p9060109 : Nat.Prime 9060109 := by
  apply primePacked 9060109 2 [2,2,3,755009] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p755009

private theorem p9067021 : Nat.Prime 9067021 := by
  apply primePacked 9067021 2 [2,2,3,5,349,433] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p349 | exact p433

private theorem p9072433 : Nat.Prime 9072433 := by
  apply primePacked 9072433 5 [2,2,2,2,3,3,3,21001] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p21001

private theorem p9078233 : Nat.Prime 9078233 := by
  apply primePacked 9078233 3 [2,2,2,67,16937] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p67 | exact p16937

private theorem p9084421 : Nat.Prime 9084421 := by
  apply primePacked 9084421 6 [2,2,3,3,3,5,16823] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p16823

private theorem p9090229 : Nat.Prime 9090229 := by
  apply primePacked 9090229 2 [2,2,3,7,108217] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p108217

private theorem p9096257 : Nat.Prime 9096257 := by
  apply primePacked 9096257 3 [2,2,2,2,2,2,13,13,29,29] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p13 | exact p29

private theorem p9102689 : Nat.Prime 9102689 := by
  apply primePacked 9102689 3 [2,2,2,2,2,7,40637] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p40637

private theorem p9108493 : Nat.Prime 9108493 := by
  apply primePacked 9108493 2 [2,2,3,197,3853] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p197 | exact p3853

private theorem p9114377 : Nat.Prime 9114377 := by
  apply primePacked 9114377 3 [2,2,2,19,61,983] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p19 | exact p61 | exact p983

private theorem p9120521 : Nat.Prime 9120521 := by
  apply primePacked 9120521 3 [2,2,2,5,228013] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p228013

private theorem p9126541 : Nat.Prime 9126541 := by
  apply primePacked 9126541 6 [2,2,3,3,3,5,16901] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p16901

private theorem p9132653 : Nat.Prime 9132653 := by
  apply primePacked 9132653 2 [2,2,467,4889] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p467 | exact p4889

private theorem p9138533 : Nat.Prime 9138533 := by
  apply primePacked 9138533 2 [2,2,13,43,61,67] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p13 | exact p43 | exact p61 | exact p67

private theorem p9144697 : Nat.Prime 9144697 := by
  apply primePacked 9144697 35 [2,2,2,3,11,11,47,67] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p11 | exact p47 | exact p67

private theorem p9151201 : Nat.Prime 9151201 := by
  apply primePacked 9151201 14 [2,2,2,2,2,3,3,5,5,31,41] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p31 | exact p41

private theorem p9156677 : Nat.Prime 9156677 := by
  apply primePacked 9156677 3 [2,2,17,17,89,89] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p17 | exact p89

private theorem p9166093 : Nat.Prime 9166093 := by
  apply primePacked 9166093 7 [2,2,3,13,58757] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p13 | exact p58757

private theorem p9168793 : Nat.Prime 9168793 := by
  apply primePacked 9168793 10 [2,2,2,3,19,20107] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p19 | exact p20107

private theorem p9175037 : Nat.Prime 9175037 := by
  apply primePacked 9175037 2 [2,2,13,17,97,107] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p13 | exact p17 | exact p97 | exact p107

private theorem p9181021 : Nat.Prime 9181021 := by
  apply primePacked 9181021 10 [2,2,3,5,17,9001] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p17 | exact p9001

private theorem p9187537 : Nat.Prime 9187537 := by
  apply primePacked 9187537 5 [2,2,2,2,3,277,691] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p277 | exact p691

private theorem p9193033 : Nat.Prime 9193033 := by
  apply primePacked 9193033 5 [2,2,2,3,3,127681] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p127681

private theorem p9199093 : Nat.Prime 9199093 := by
  apply primePacked 9199093 6 [2,2,3,7,97,1129] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p97 | exact p1129

private theorem p9205237 : Nat.Prime 9205237 := by
  apply primePacked 9205237 2 [2,2,3,3,241,1061] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p241 | exact p1061

private theorem p9211289 : Nat.Prime 9211289 := by
  apply primePacked 9211289 3 [2,2,2,43,26777] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p43 | exact p26777

private theorem p9217321 : Nat.Prime 9217321 := by
  apply primePacked 9217321 17 [2,2,2,3,5,7,10973] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p7 | exact p10973

private theorem p9223373 : Nat.Prime 9223373 := by
  apply primePacked 9223373 2 [2,2,349,6607] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p349 | exact p6607

private theorem p9229669 : Nat.Prime 9229669 := by
  apply primePacked 9229669 10 [2,2,3,7,19,5783] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p19 | exact p5783

private theorem p9235921 : Nat.Prime 9235921 := by
  apply primePacked 9235921 11 [2,2,2,2,3,5,29,1327] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p29 | exact p1327

private theorem p9241681 : Nat.Prime 9241681 := by
  apply primePacked 9241681 17 [2,2,2,2,3,5,7,5501] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p7 | exact p5501

private theorem p9247877 : Nat.Prime 9247877 := by
  apply primePacked 9247877 5 [2,2,11,67,3137] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p11 | exact p67 | exact p3137

private theorem p9253789 : Nat.Prime 9253789 := by
  apply primePacked 9253789 10 [2,2,3,107,7207] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p107 | exact p7207

private theorem p9259853 : Nat.Prime 9259853 := by
  apply primePacked 9259853 2 [2,2,7,223,1483] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p223 | exact p1483

private theorem p9266897 : Nat.Prime 9266897 := by
  apply primePacked 9266897 3 [2,2,2,2,47,12323] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p47 | exact p12323

private theorem p9272041 : Nat.Prime 9272041 := by
  apply primePacked 9272041 17 [2,2,2,3,5,77267] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p77267

private theorem p9278117 : Nat.Prime 9278117 := by
  apply primePacked 9278117 2 [2,2,1523,1523] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p1523

private theorem p9284273 : Nat.Prime 9284273 := by
  apply primePacked 9284273 3 [2,2,2,2,23,25229] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p23 | exact p25229

private theorem p9290329 : Nat.Prime 9290329 := by
  apply primePacked 9290329 14 [2,2,2,3,31,12487] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p31 | exact p12487

private theorem p9296437 : Nat.Prime 9296437 := by
  apply primePacked 9296437 2 [2,2,3,774703] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p774703

private theorem p9302549 : Nat.Prime 9302549 := by
  apply primePacked 9302549 2 [2,2,67,103,337] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p67 | exact p103 | exact p337

private theorem p9308617 : Nat.Prime 9308617 := by
  apply primePacked 9308617 5 [2,2,2,3,83,4673] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p83 | exact p4673

private theorem p9314729 : Nat.Prime 9314729 := by
  apply primePacked 9314729 3 [2,2,2,317,3673] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p317 | exact p3673

private theorem p9320873 : Nat.Prime 9320873 := by
  apply primePacked 9320873 3 [2,2,2,11,11,9629] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p11 | exact p9629

private theorem p9326917 : Nat.Prime 9326917 := by
  apply primePacked 9326917 6 [2,2,3,3,509,509] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p509

private theorem p9333029 : Nat.Prime 9333029 := by
  apply primePacked 9333029 2 [2,2,19,37,3319] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p19 | exact p37 | exact p3319

private theorem p9339217 : Nat.Prime 9339217 := by
  apply primePacked 9339217 7 [2,2,2,2,3,103,1889] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p103 | exact p1889

private theorem p9345313 : Nat.Prime 9345313 := by
  apply primePacked 9345313 5 [2,2,2,2,2,3,3,37,877] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p37 | exact p877

private theorem p9351653 : Nat.Prime 9351653 := by
  apply primePacked 9351653 2 [2,2,2337913] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p2337913

private theorem p9358637 : Nat.Prime 9358637 := by
  apply primePacked 9358637 2 [2,2,7,17,19661] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p17 | exact p19661

private theorem p9363649 : Nat.Prime 9363649 := by
  apply primePacked 9363649 19 [2,2,2,2,2,2,3,7,6967] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p6967

private theorem p9369757 : Nat.Prime 9369757 := by
  apply primePacked 9369757 2 [2,2,3,3,3,3,11,11,239] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p11 | exact p239

private theorem p9375893 : Nat.Prime 9375893 := by
  apply primePacked 9375893 2 [2,2,19,19,43,151] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p19 | exact p43 | exact p151

private theorem p9384469 : Nat.Prime 9384469 := by
  apply primePacked 9384469 2 [2,2,3,317,2467] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p317 | exact p2467

private theorem p9388177 : Nat.Prime 9388177 := by
  apply primePacked 9388177 5 [2,2,2,2,3,7,27941] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p27941

private theorem p9394241 : Nat.Prime 9394241 := by
  apply primePacked 9394241 3 [2,2,2,2,2,2,5,31,947] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p31 | exact p947

private theorem p9400381 : Nat.Prime 9400381 := by
  apply primePacked 9400381 6 [2,2,3,5,11,14243] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p11 | exact p14243

private theorem p9406889 : Nat.Prime 9406889 := by
  apply primePacked 9406889 3 [2,2,2,31,83,457] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p31 | exact p83 | exact p457

private theorem p9412649 : Nat.Prime 9412649 := by
  apply primePacked 9412649 3 [2,2,2,7,168083] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p168083

private theorem p9418777 : Nat.Prime 9418777 := by
  apply primePacked 9418777 5 [2,2,2,3,23,113,151] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p23 | exact p113 | exact p151

private theorem p9424949 : Nat.Prime 9424949 := by
  apply primePacked 9424949 2 [2,2,13,211,859] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p13 | exact p211 | exact p859

private theorem p9431237 : Nat.Prime 9431237 := by
  apply primePacked 9431237 2 [2,2,2357809] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p2357809

private theorem p9437353 : Nat.Prime 9437353 := by
  apply primePacked 9437353 5 [2,2,2,3,67,5869] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p67 | exact p5869

private theorem p9443333 : Nat.Prime 9443333 := by
  apply primePacked 9443333 2 [2,2,2360833] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p2360833

private theorem p9449477 : Nat.Prime 9449477 := by
  apply primePacked 9449477 2 [2,2,29,29,53,53] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p29 | exact p53

private theorem p9455821 : Nat.Prime 9455821 := by
  apply primePacked 9455821 6 [2,2,3,5,11,14327] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p11 | exact p14327

private theorem p9462737 : Nat.Prime 9462737 := by
  apply primePacked 9462737 3 [2,2,2,2,591421] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p591421

private theorem p9468029 : Nat.Prime 9468029 := by
  apply primePacked 9468029 2 [2,2,2367007] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p2367007

private theorem p9474133 : Nat.Prime 9474133 := by
  apply primePacked 9474133 2 [2,2,3,789511] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p789511

private theorem p9480257 : Nat.Prime 9480257 := by
  apply primePacked 9480257 3 [2,2,2,2,2,2,167,887] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p167 | exact p887

private theorem p9486409 : Nat.Prime 9486409 := by
  apply primePacked 9486409 31 [2,2,2,3,17,23251] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p17 | exact p23251

private theorem p9493717 : Nat.Prime 9493717 := by
  apply primePacked 9493717 5 [2,2,3,103,7681] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p103 | exact p7681

private theorem p9498773 : Nat.Prime 9498773 := by
  apply primePacked 9498773 2 [2,2,31,76603] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p31 | exact p76603

private theorem p9505033 : Nat.Prime 9505033 := by
  apply primePacked 9505033 7 [2,2,2,3,396043] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p396043

private theorem p9511417 : Nat.Prime 9511417 := by
  apply primePacked 9511417 5 [2,2,2,3,3,132103] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p132103

private theorem p9517241 : Nat.Prime 9517241 := by
  apply primePacked 9517241 3 [2,2,2,5,229,1039] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p229 | exact p1039

private theorem p9523421 : Nat.Prime 9523421 := by
  apply primePacked 9523421 2 [2,2,5,83,5737] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p83 | exact p5737

private theorem p9529573 : Nat.Prime 9529573 := by
  apply primePacked 9529573 5 [2,2,3,13,13,37,127] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p13 | exact p37 | exact p127

private theorem p9535753 : Nat.Prime 9535753 := by
  apply primePacked 9535753 5 [2,2,2,3,3,3,131,337] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p131 | exact p337

private theorem p9541937 : Nat.Prime 9541937 := by
  apply primePacked 9541937 3 [2,2,2,2,79,7549] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p79 | exact p7549

private theorem p9549469 : Nat.Prime 9549469 := by
  apply primePacked 9549469 2 [2,2,3,3,3,29,3049] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p29 | exact p3049

private theorem p9554317 : Nat.Prime 9554317 := by
  apply primePacked 9554317 2 [2,2,3,796193] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p796193

private theorem p9560753 : Nat.Prime 9560753 := by
  apply primePacked 9560753 3 [2,2,2,2,491,1217] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p491 | exact p1217

private theorem p9567049 : Nat.Prime 9567049 := by
  apply primePacked 9567049 22 [2,2,2,3,398627] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p398627

private theorem p9572837 : Nat.Prime 9572837 := by
  apply primePacked 9572837 3 [2,2,7,7,13,13,17,17] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p13 | exact p17

private theorem p9579221 : Nat.Prime 9579221 := by
  apply primePacked 9579221 10 [2,2,5,7,53,1291] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p7 | exact p53 | exact p1291

private theorem p9585577 : Nat.Prime 9585577 := by
  apply primePacked 9585577 10 [2,2,2,3,3,7,7,11,13,19] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p11 | exact p13 | exact p19

private theorem p9591509 : Nat.Prime 9591509 := by
  apply primePacked 9591509 2 [2,2,463,5179] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p463 | exact p5179

private theorem p9597613 : Nat.Prime 9597613 := by
  apply primePacked 9597613 2 [2,2,3,799801] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p799801

private theorem p9603817 : Nat.Prime 9603817 := by
  apply primePacked 9603817 5 [2,2,2,3,19,21061] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p19 | exact p21061

private theorem p9610169 : Nat.Prime 9610169 := by
  apply primePacked 9610169 3 [2,2,2,17,70663] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p17 | exact p70663

private theorem p9616457 : Nat.Prime 9616457 := by
  apply primePacked 9616457 3 [2,2,2,1202057] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p1202057

private theorem p9622429 : Nat.Prime 9622429 := by
  apply primePacked 9622429 6 [2,2,3,59,13591] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p59 | exact p13591

private theorem p9628709 : Nat.Prime 9628709 := by
  apply primePacked 9628709 2 [2,2,2407177] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p2407177

private theorem p9634841 : Nat.Prime 9634841 := by
  apply primePacked 9634841 6 [2,2,2,5,79,3049] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p79 | exact p3049

private theorem p9641029 : Nat.Prime 9641029 := by
  apply primePacked 9641029 6 [2,2,3,307,2617] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p307 | exact p2617

private theorem p9647237 : Nat.Prime 9647237 := by
  apply primePacked 9647237 2 [2,2,1553,1553] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p1553

private theorem p9653453 : Nat.Prime 9653453 := by
  apply primePacked 9653453 2 [2,2,397,6079] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p397 | exact p6079

private theorem p9659953 : Nat.Prime 9659953 := by
  apply primePacked 9659953 5 [2,2,2,2,3,3,3,59,379] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p59 | exact p379

private theorem p9666457 : Nat.Prime 9666457 := by
  apply primePacked 9666457 7 [2,2,2,3,402769] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p402769

private theorem p9672101 : Nat.Prime 9672101 := by
  apply primePacked 9672101 2 [2,2,5,5,311,311] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p311

private theorem p9678517 : Nat.Prime 9678517 := by
  apply primePacked 9678517 2 [2,2,3,806543] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p806543

private theorem p9684593 : Nat.Prime 9684593 := by
  apply primePacked 9684593 3 [2,2,2,2,499,1213] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p499 | exact p1213

private theorem p9690773 : Nat.Prime 9690773 := by
  apply primePacked 9690773 2 [2,2,7,13,79,337] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p13 | exact p79 | exact p337

private theorem p9697957 : Nat.Prime 9697957 := by
  apply primePacked 9697957 2 [2,2,3,17,137,347] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p17 | exact p137 | exact p347

private theorem p9703261 : Nat.Prime 9703261 := by
  apply primePacked 9703261 2 [2,2,3,3,3,5,7,17,151] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p7 | exact p17 | exact p151

private theorem p9709481 : Nat.Prime 9709481 := by
  apply primePacked 9709481 3 [2,2,2,5,11,22067] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p11 | exact p22067

private theorem p9717289 : Nat.Prime 9717289 := by
  apply primePacked 9717289 11 [2,2,2,3,7,7,8263] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p8263

private theorem p9722549 : Nat.Prime 9722549 := by
  apply primePacked 9722549 2 [2,2,11,149,1483] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p11 | exact p149 | exact p1483

private theorem p9728177 : Nat.Prime 9728177 := by
  apply primePacked 9728177 3 [2,2,2,2,608011] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p608011

private theorem p9734521 : Nat.Prime 9734521 := by
  apply primePacked 9734521 21 [2,2,2,3,5,23,3527] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p23 | exact p3527

private theorem p9740741 : Nat.Prime 9740741 := by
  apply primePacked 9740741 2 [2,2,5,97,5021] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p97 | exact p5021

private theorem p9746909 : Nat.Prime 9746909 := by
  apply primePacked 9746909 2 [2,2,179,13613] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p179 | exact p13613

private theorem p9754729 : Nat.Prime 9754729 := by
  apply primePacked 9754729 7 [2,2,2,3,406447] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p406447

private theorem p9759401 : Nat.Prime 9759401 := by
  apply primePacked 9759401 6 [2,2,2,5,5,7,6971] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p7 | exact p6971

private theorem p9765629 : Nat.Prime 9765629 := by
  apply primePacked 9765629 2 [2,2,2441407] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p2441407

private theorem p9771997 : Nat.Prime 9771997 := by
  apply primePacked 9771997 2 [2,2,3,13,37,1693] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p13 | exact p37 | exact p1693

private theorem p9778273 : Nat.Prime 9778273 := by
  apply primePacked 9778273 5 [2,2,2,2,2,3,7,14551] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p14551

private theorem p9784433 : Nat.Prime 9784433 := by
  apply primePacked 9784433 3 [2,2,2,2,7,199,439] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p199 | exact p439

private theorem p9791317 : Nat.Prime 9791317 := by
  apply primePacked 9791317 2 [2,2,3,3,271981] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p271981

private theorem p9796949 : Nat.Prime 9796949 := by
  apply primePacked 9796949 10 [2,2,7,43,79,103] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p43 | exact p79 | exact p103

private theorem p9803177 : Nat.Prime 9803177 := by
  apply primePacked 9803177 3 [2,2,2,1225397] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p1225397

private theorem p9810049 : Nat.Prime 9810049 := by
  apply primePacked 9810049 11 [2,2,2,2,2,2,2,3,59,433] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p59 | exact p433

private theorem p9815753 : Nat.Prime 9815753 := by
  apply primePacked 9815753 3 [2,2,2,107,11467] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p107 | exact p11467

private theorem p9821957 : Nat.Prime 9821957 := by
  apply primePacked 9821957 2 [2,2,1567,1567] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p1567

private theorem p9828241 : Nat.Prime 9828241 := by
  apply primePacked 9828241 43 [2,2,2,2,3,5,31,1321] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p31 | exact p1321

private theorem p9834497 : Nat.Prime 9834497 := by
  apply primePacked 9834497 3 [2,2,2,2,2,2,2,2,2,2,2,2,7,7,7,7] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7

private theorem p9840833 : Nat.Prime 9840833 := by
  apply primePacked 9840833 3 [2,2,2,2,2,2,153763] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p153763

private theorem p9847213 : Nat.Prime 9847213 := by
  apply primePacked 9847213 7 [2,2,3,31,103,257] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p31 | exact p103 | exact p257

private theorem p9853517 : Nat.Prime 9853517 := by
  apply primePacked 9853517 2 [2,2,1531,1609] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p1531 | exact p1609

private theorem p9859601 : Nat.Prime 9859601 := by
  apply primePacked 9859601 6 [2,2,2,2,5,5,157,157] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p157

private theorem p9866557 : Nat.Prime 9866557 := by
  apply primePacked 9866557 2 [2,2,3,3,3,7,31,421] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p7 | exact p31 | exact p421

private theorem p9872693 : Nat.Prime 9872693 := by
  apply primePacked 9872693 2 [2,2,71,34763] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p71 | exact p34763

private theorem p9878773 : Nat.Prime 9878773 := by
  apply primePacked 9878773 2 [2,2,3,823231] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p823231

private theorem p9884761 : Nat.Prime 9884761 := by
  apply primePacked 9884761 11 [2,2,2,3,5,82373] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p82373

private theorem p9891029 : Nat.Prime 9891029 := by
  apply primePacked 9891029 2 [2,2,7,61,5791] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p61 | exact p5791

private theorem p9897397 : Nat.Prime 9897397 := by
  apply primePacked 9897397 5 [2,2,3,43,19181] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p43 | exact p19181

private theorem p9903709 : Nat.Prime 9903709 := by
  apply primePacked 9903709 6 [2,2,3,3,3,3,3,23,443] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p23 | exact p443

private theorem p9910073 : Nat.Prime 9910073 := by
  apply primePacked 9910073 3 [2,2,2,1238759] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p1238759

private theorem p9916217 : Nat.Prime 9916217 := by
  apply primePacked 9916217 3 [2,2,2,1039,1193] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p1039 | exact p1193

private theorem p9923029 : Nat.Prime 9923029 := by
  apply primePacked 9923029 6 [2,2,3,23,157,229] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p23 | exact p157 | exact p229

private theorem p9929057 : Nat.Prime 9929057 := by
  apply primePacked 9929057 3 [2,2,2,2,2,310283] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p310283

private theorem p9935153 : Nat.Prime 9935153 := by
  apply primePacked 9935153 3 [2,2,2,2,620947] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p620947

private theorem p9941509 : Nat.Prime 9941509 := by
  apply primePacked 9941509 6 [2,2,3,3,3,92051] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p92051

private theorem p9947741 : Nat.Prime 9947741 := by
  apply primePacked 9947741 2 [2,2,5,11,103,439] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p11 | exact p103 | exact p439

private theorem p9954029 : Nat.Prime 9954029 := by
  apply primePacked 9954029 3 [2,2,7,355501] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p355501

private theorem p9960337 : Nat.Prime 9960337 := by
  apply primePacked 9960337 5 [2,2,2,2,3,3,263,263] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p263

private theorem p9967549 : Nat.Prime 9967549 := by
  apply primePacked 9967549 2 [2,2,3,71,11699] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p71 | exact p11699

private theorem p9972973 : Nat.Prime 9972973 := by
  apply primePacked 9972973 2 [2,2,3,3,139,1993] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p139 | exact p1993

private theorem p9979297 : Nat.Prime 9979297 := by
  apply primePacked 9979297 5 [2,2,2,2,2,3,103951] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p103951

private theorem p9985601 : Nat.Prime 9985601 := by
  apply primePacked 9985601 3 [2,2,2,2,2,2,5,5,79,79] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p79

private theorem p9992117 : Nat.Prime 9992117 := by
  apply primePacked 9992117 2 [2,2,211,11839] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p211 | exact p11839

private theorem p9998413 : Nat.Prime 9998413 := by
  apply primePacked 9998413 2 [2,2,3,833201] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p833201

private theorem p10004573 : Nat.Prime 10004573 := by
  apply primePacked 10004573 2 [2,2,2501143] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p2501143

private theorem p10011017 : Nat.Prime 10011017 := by
  apply primePacked 10011017 3 [2,2,2,31,37,1091] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p31 | exact p37 | exact p1091

private theorem p10017229 : Nat.Prime 10017229 := by
  apply primePacked 10017229 10 [2,2,3,13,157,409] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p13 | exact p157 | exact p409

private theorem p10023917 : Nat.Prime 10023917 := by
  apply primePacked 10023917 2 [2,2,7,357997] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p357997

private theorem p10029989 : Nat.Prime 10029989 := by
  apply primePacked 10029989 2 [2,2,31,47,1721] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p31 | exact p47 | exact p1721

private theorem p10036753 : Nat.Prime 10036753 := by
  apply primePacked 10036753 5 [2,2,2,2,3,11,19009] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p11 | exact p19009

private theorem p10042757 : Nat.Prime 10042757 := by
  apply primePacked 10042757 2 [2,2,73,163,211] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p73 | exact p163 | exact p211

private theorem p10048949 : Nat.Prime 10048949 := by
  apply primePacked 10048949 2 [2,2,7,13,19,1453] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p13 | exact p19 | exact p1453

private theorem p10055341 : Nat.Prime 10055341 := by
  apply primePacked 10055341 2 [2,2,3,3,3,3,3,5,2069] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p2069

private theorem p10061593 : Nat.Prime 10061593 := by
  apply primePacked 10061593 7 [2,2,2,3,83,5051] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p83 | exact p5051

private theorem p10068953 : Nat.Prime 10068953 := by
  apply primePacked 10068953 3 [2,2,2,137,9187] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p137 | exact p9187

private theorem p10074277 : Nat.Prime 10074277 := by
  apply primePacked 10074277 2 [2,2,3,3,23,23,23,23] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p23

private theorem p10080641 : Nat.Prime 10080641 := by
  apply primePacked 10080641 3 [2,2,2,2,2,2,2,5,19,829] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p19 | exact p829

private theorem p10087097 : Nat.Prime 10087097 := by
  apply primePacked 10087097 3 [2,2,2,1260887] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p1260887

private theorem p10093813 : Nat.Prime 10093813 := by
  apply primePacked 10093813 2 [2,2,3,131,6421] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p131 | exact p6421

private theorem p10100213 : Nat.Prime 10100213 := by
  apply primePacked 10100213 2 [2,2,2525053] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact p2 | exact p2525053

private theorem p10106077 : Nat.Prime 10106077 := by
  apply primePacked 10106077 2 [2,2,3,842173] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p842173

private theorem p10112449 : Nat.Prime 10112449 := by
  apply primePacked 10112449 33 [2,2,2,2,2,2,3,31,1699] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p31 | exact p1699

private theorem p10119337 : Nat.Prime 10119337 := by
  apply primePacked 10119337 5 [2,2,2,3,421639] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p421639

private theorem p10125293 : Nat.Prime 10125293 := by
  apply primePacked 10125293 2 [2,2,29,191,457] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p29 | exact p191 | exact p457

private theorem p10131973 : Nat.Prime 10131973 := by
  apply primePacked 10131973 2 [2,2,3,137,6163] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p137 | exact p6163

private theorem p10137857 : Nat.Prime 10137857 := by
  apply primePacked 10137857 3 [2,2,2,2,2,2,2,2,199,199] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p199

private theorem p10144289 : Nat.Prime 10144289 := by
  apply primePacked 10144289 3 [2,2,2,2,2,7,11,23,179] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p11 | exact p23 | exact p179

private theorem p10151821 : Nat.Prime 10151821 := by
  apply primePacked 10151821 10 [2,2,3,3,5,7,7,1151] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p7 | exact p1151

private theorem p10157033 : Nat.Prime 10157033 := by
  apply primePacked 10157033 3 [2,2,2,149,8521] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p149 | exact p8521

private theorem p10163353 : Nat.Prime 10163353 := by
  apply primePacked 10163353 5 [2,2,2,3,73,5801] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p73 | exact p5801

private theorem p10169821 : Nat.Prime 10169821 := by
  apply primePacked 10169821 2 [2,2,3,3,3,5,37,509] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p37 | exact p509

private theorem p10176109 : Nat.Prime 10176109 := by
  apply primePacked 10176109 7 [2,2,3,211,4019] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p211 | exact p4019

private theorem p10182581 : Nat.Prime 10182581 := by
  apply primePacked 10182581 3 [2,2,5,103,4943] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p103 | exact p4943

private theorem p10189489 : Nat.Prime 10189489 := by
  apply primePacked 10189489 11 [2,2,2,2,3,212281] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p212281

private theorem p10195649 : Nat.Prime 10195649 := by
  apply primePacked 10195649 3 [2,2,2,2,2,2,17,9371] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p17 | exact p9371

private theorem p10201861 : Nat.Prime 10201861 := by
  apply primePacked 10201861 2 [2,2,3,3,5,19,19,157] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p19 | exact p157

private theorem p10208509 : Nat.Prime 10208509 := by
  apply primePacked 10208509 7 [2,2,3,41,20749] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p41 | exact p20749

private theorem p10214417 : Nat.Prime 10214417 := by
  apply primePacked 10214417 3 [2,2,2,2,17,17,47,47] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p17 | exact p47

private theorem p10221293 : Nat.Prime 10221293 := by
  apply primePacked 10221293 2 [2,2,23,241,461] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p23 | exact p241 | exact p461

private theorem p10227229 : Nat.Prime 10227229 := by
  apply primePacked 10227229 2 [2,2,3,11,77479] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p11 | exact p77479

private theorem p10233617 : Nat.Prime 10233617 := by
  apply primePacked 10233617 3 [2,2,2,2,639601] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p639601

private theorem p10240049 : Nat.Prime 10240049 := by
  apply primePacked 10240049 3 [2,2,2,2,7,13,13,541] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p13 | exact p541

private theorem p10246417 : Nat.Prime 10246417 := by
  apply primePacked 10246417 5 [2,2,2,2,3,213467] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p213467

private theorem p10252973 : Nat.Prime 10252973 := by
  apply primePacked 10252973 3 [2,2,17,150779] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p17 | exact p150779

private theorem p10259273 : Nat.Prime 10259273 := by
  apply primePacked 10259273 3 [2,2,2,29,44221] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p29 | exact p44221

private theorem p10265617 : Nat.Prime 10265617 := by
  apply primePacked 10265617 11 [2,2,2,2,3,3,3,3,89,89] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p89

private theorem p10272169 : Nat.Prime 10272169 := by
  apply primePacked 10272169 13 [2,2,2,3,3,23,6203] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p23 | exact p6203

private theorem p10278461 : Nat.Prime 10278461 := by
  apply primePacked 10278461 2 [2,2,5,513923] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p513923

private theorem p10285333 : Nat.Prime 10285333 := by
  apply primePacked 10285333 2 [2,2,3,61,14051] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p61 | exact p14051

private theorem p10291553 : Nat.Prime 10291553 := by
  apply primePacked 10291553 3 [2,2,2,2,2,321611] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p321611

private theorem p10298581 : Nat.Prime 10298581 := by
  apply primePacked 10298581 2 [2,2,3,5,37,4639] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p37 | exact p4639

private theorem p10304269 : Nat.Prime 10304269 := by
  apply primePacked 10304269 2 [2,2,3,13,13,5081] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p13 | exact p5081

private theorem p10311421 : Nat.Prime 10311421 := by
  apply primePacked 10311421 6 [2,2,3,5,7,24551] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p7 | exact p24551

private theorem p10316993 : Nat.Prime 10316993 := by
  apply primePacked 10316993 3 [2,2,2,2,2,2,7,23029] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p23029

private theorem p10323373 : Nat.Prime 10323373 := by
  apply primePacked 10323373 2 [2,2,3,31,27751] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p31 | exact p27751

private theorem p10329797 : Nat.Prime 10329797 := by
  apply primePacked 10329797 2 [2,2,1607,1607] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p1607

private theorem p10336241 : Nat.Prime 10336241 := by
  apply primePacked 10336241 3 [2,2,2,2,5,47,2749] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p47 | exact p2749

private theorem p10343617 : Nat.Prime 10343617 := by
  apply primePacked 10343617 5 [2,2,2,2,2,2,3,17,3169] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p17 | exact p3169

private theorem p10349153 : Nat.Prime 10349153 := by
  apply primePacked 10349153 3 [2,2,2,2,2,11,29401] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p11 | exact p29401

private theorem p10355549 : Nat.Prime 10355549 := by
  apply primePacked 10355549 2 [2,2,7,369841] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p369841

private theorem p10362361 : Nat.Prime 10362361 := by
  apply primePacked 10362361 17 [2,2,2,3,5,86353] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p86353

private theorem p10368401 : Nat.Prime 10368401 := by
  apply primePacked 10368401 6 [2,2,2,2,5,5,7,7,23,23] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p7 | exact p23

private theorem p10374877 : Nat.Prime 10374877 := by
  apply primePacked 10374877 2 [2,2,3,3,288191] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p288191

private theorem p10381453 : Nat.Prime 10381453 := by
  apply primePacked 10381453 5 [2,2,3,865121] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p865121

private theorem p10388629 : Nat.Prime 10388629 := by
  apply primePacked 10388629 6 [2,2,3,3,3,43,2237] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p43 | exact p2237

private theorem p10394257 : Nat.Prime 10394257 := by
  apply primePacked 10394257 5 [2,2,2,2,3,83,2609] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p83 | exact p2609

private theorem p10400641 : Nat.Prime 10400641 := by
  apply primePacked 10400641 7 [2,2,2,2,2,2,2,3,5,5417] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p5417

private theorem p10407197 : Nat.Prime 10407197 := by
  apply primePacked 10407197 2 [2,2,17,31,4937] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p17 | exact p31 | exact p4937

private theorem p10413593 : Nat.Prime 10413593 := by
  apply primePacked 10413593 3 [2,2,2,7,185957] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p185957

private theorem p10420009 : Nat.Prime 10420009 := by
  apply primePacked 10420009 13 [2,2,2,3,434167] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p434167

private theorem p10426541 : Nat.Prime 10426541 := by
  apply primePacked 10426541 2 [2,2,5,31,67,251] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p31 | exact p67 | exact p251

private theorem p10432909 : Nat.Prime 10432909 := by
  apply primePacked 10432909 10 [2,2,3,3,3,96601] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p96601

private theorem p10439557 : Nat.Prime 10439557 := by
  apply primePacked 10439557 2 [2,2,3,71,12253] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p71 | exact p12253

private theorem p10445849 : Nat.Prime 10445849 := by
  apply primePacked 10445849 3 [2,2,2,7,103,1811] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p103 | exact p1811

private theorem p10452353 : Nat.Prime 10452353 := by
  apply primePacked 10452353 3 [2,2,2,2,2,2,2,37,2207] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p37 | exact p2207

private theorem p10459381 : Nat.Prime 10459381 := by
  apply primePacked 10459381 6 [2,2,3,5,47,3709] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p47 | exact p3709

private theorem p10465369 : Nat.Prime 10465369 := by
  apply primePacked 10465369 11 [2,2,2,3,23,18959] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p23 | exact p18959

private theorem p10471817 : Nat.Prime 10471817 := by
  apply primePacked 10471817 3 [2,2,2,1308977] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p1308977

private theorem p10478569 : Nat.Prime 10478569 := by
  apply primePacked 10478569 7 [2,2,2,3,436607] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p436607

private theorem p10485373 : Nat.Prime 10485373 := by
  apply primePacked 10485373 2 [2,2,3,873781] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p873781

private theorem p10491137 : Nat.Prime 10491137 := by
  apply primePacked 10491137 3 [2,2,2,2,2,2,2,2,107,383] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p107 | exact p383

private theorem p10497601 : Nat.Prime 10497601 := by
  apply primePacked 10497601 37 [2,2,2,2,2,2,3,3,3,3,3,3,3,3,5,5] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5

private theorem p10504097 : Nat.Prime 10504097 := by
  apply primePacked 10504097 3 [2,2,2,2,2,17,19309] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p17 | exact p19309

private theorem p10511789 : Nat.Prime 10511789 := by
  apply primePacked 10511789 2 [2,2,7,19,19759] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p7 | exact p19 | exact p19759

private theorem p10517449 : Nat.Prime 10517449 := by
  apply primePacked 10517449 7 [2,2,2,3,593,739] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p593 | exact p739

private theorem p10523657 : Nat.Prime 10523657 := by
  apply primePacked 10523657 5 [2,2,2,11,13,9199] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p11 | exact p13 | exact p9199

private theorem p10530041 : Nat.Prime 10530041 := by
  apply primePacked 10530041 3 [2,2,2,5,53,4967] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p53 | exact p4967

private theorem p10536517 : Nat.Prime 10536517 := by
  apply primePacked 10536517 2 [2,2,3,3,541,541] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p541

private theorem p10543333 : Nat.Prime 10543333 := by
  apply primePacked 10543333 2 [2,2,3,17,51683] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p17 | exact p51683

private theorem p10550129 : Nat.Prime 10550129 := by
  apply primePacked 10550129 3 [2,2,2,2,181,3643] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p181 | exact p3643

private theorem p10556017 : Nat.Prime 10556017 := by
  apply primePacked 10556017 5 [2,2,2,2,3,219917] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p219917

private theorem p10562581 : Nat.Prime 10562581 := by
  apply primePacked 10562581 6 [2,2,3,3,5,7,83,101] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p7 | exact p83 | exact p101

private theorem p10569401 : Nat.Prime 10569401 := by
  apply primePacked 10569401 3 [2,2,2,5,5,43,1229] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p43 | exact p1229

private theorem p10575529 : Nat.Prime 10575529 := by
  apply primePacked 10575529 11 [2,2,2,3,83,5309] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p83 | exact p5309

private theorem p10582493 : Nat.Prime 10582493 := by
  apply primePacked 10582493 2 [2,2,1559,1697] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p1559 | exact p1697

private theorem p10588517 : Nat.Prime 10588517 := by
  apply primePacked 10588517 2 [2,2,1627,1627] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact p2 | exact p1627

private theorem p10595041 : Nat.Prime 10595041 := by
  apply primePacked 10595041 11 [2,2,2,2,2,3,5,22073] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p3 | exact p5 | exact p22073

private theorem p10601561 : Nat.Prime 10601561 := by
  apply primePacked 10601561 6 [2,2,2,5,107,2477] (by decide) (by decide) ?_ (by decide) (by decide)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact p2 | exact p5 | exact p107 | exact p2477

private theorem band3001 (n : ℕ) (h₁ : 3001≤n) (h₂ : n≤3016) : witness n := by
  interval_cases n
  · exact ⟨14, p9006197, by decide⟩
  · exact ⟨3, p9012013, by decide⟩
  · exact ⟨2, p9018013, by decide⟩
  · exact ⟨11, p9024137, by decide⟩
  · exact ⟨4, p9030041, by decide⟩
  · exact ⟨31, p9036997, by decide⟩
  · exact ⟨2, p9042053, by decide⟩
  · exact ⟨15, p9048289, by decide⟩
  · exact ⟨14, p9054277, by decide⟩
  · exact ⟨3, p9060109, by decide⟩
  · exact ⟨30, p9067021, by decide⟩
  · exact ⟨17, p9072433, by decide⟩
  · exact ⟨8, p9078233, by decide⟩
  · exact ⟨15, p9084421, by decide⟩
  · exact ⟨2, p9090229, by decide⟩
  · exact ⟨1, p9096257, by decide⟩

private theorem band3017 (n : ℕ) (h₁ : 3017≤n) (h₂ : n≤3032) : witness n := by
  interval_cases n
  · exact ⟨20, p9102689, by decide⟩
  · exact ⟨13, p9108493, by decide⟩
  · exact ⟨4, p9114377, by decide⟩
  · exact ⟨11, p9120521, by decide⟩
  · exact ⟨10, p9126541, by decide⟩
  · exact ⟨13, p9132653, by decide⟩
  · exact ⟨2, p9138533, by decide⟩
  · exact ⟨11, p9144697, by decide⟩
  · exact ⟨24, p9151201, by decide⟩
  · exact ⟨1, p9156677, by decide⟩
  · exact ⟨58, p9166093, by decide⟩
  · exact ⟨3, p9168793, by decide⟩
  · exact ⟨14, p9175037, by decide⟩
  · exact ⟨11, p9181021, by decide⟩
  · exact ⟨24, p9187537, by decide⟩
  · exact ⟨3, p9193033, by decide⟩

private theorem band3033 (n : ℕ) (h₁ : 3033≤n) (h₂ : n≤3048) : witness n := by
  interval_cases n
  · exact ⟨2, p9199093, by decide⟩
  · exact ⟨9, p9205237, by decide⟩
  · exact ⟨8, p9211289, by decide⟩
  · exact ⟨5, p9217321, by decide⟩
  · exact ⟨2, p9223373, by decide⟩
  · exact ⟨15, p9229669, by decide⟩
  · exact ⟨20, p9235921, by decide⟩
  · exact ⟨9, p9241681, by decide⟩
  · exact ⟨14, p9247877, by decide⟩
  · exact ⟨5, p9253789, by decide⟩
  · exact ⟨2, p9259853, by decide⟩
  · exact ⟨31, p9266897, by decide⟩
  · exact ⟨4, p9272041, by decide⟩
  · exact ⟨1, p9278117, by decide⟩
  · exact ⟨8, p9284273, by decide⟩
  · exact ⟨5, p9290329, by decide⟩

private theorem band3049 (n : ℕ) (h₁ : 3049≤n) (h₂ : n≤3064) : witness n := by
  interval_cases n
  · exact ⟨6, p9296437, by decide⟩
  · exact ⟨7, p9302549, by decide⟩
  · exact ⟨4, p9308617, by decide⟩
  · exact ⟨5, p9314729, by decide⟩
  · exact ⟨8, p9320873, by decide⟩
  · exact ⟨1, p9326917, by decide⟩
  · exact ⟨2, p9333029, by decide⟩
  · exact ⟨9, p9339217, by decide⟩
  · exact ⟨8, p9345313, by decide⟩
  · exact ⟨17, p9351653, by decide⟩
  · exact ⟨34, p9358637, by decide⟩
  · exact ⟨7, p9363649, by decide⟩
  · exact ⟨6, p9369757, by decide⟩
  · exact ⟨7, p9375893, by decide⟩
  · exact ⟨50, p9384469, by decide⟩
  · exact ⟨9, p9388177, by decide⟩

private theorem band3065 (n : ℕ) (h₁ : 3065≤n) (h₂ : n≤3080) : witness n := by
  interval_cases n
  · exact ⟨4, p9394241, by decide⟩
  · exact ⟨5, p9400381, by decide⟩
  · exact ⟨20, p9406889, by decide⟩
  · exact ⟨5, p9412649, by decide⟩
  · exact ⟨4, p9418777, by decide⟩
  · exact ⟨7, p9424949, by decide⟩
  · exact ⟨14, p9431237, by decide⟩
  · exact ⟨13, p9437353, by decide⟩
  · exact ⟨2, p9443333, by decide⟩
  · exact ⟨1, p9449477, by decide⟩
  · exact ⟨14, p9455821, by decide⟩
  · exact ⟨31, p9462737, by decide⟩
  · exact ⟨10, p9468029, by decide⟩
  · exact ⟨7, p9474133, by decide⟩
  · exact ⟨4, p9480257, by decide⟩
  · exact ⟨3, p9486409, by decide⟩

private theorem band3081 (n : ℕ) (h₁ : 3081≤n) (h₂ : n≤3096) : witness n := by
  interval_cases n
  · exact ⟨34, p9493717, by decide⟩
  · exact ⟨7, p9498773, by decide⟩
  · exact ⟨12, p9505033, by decide⟩
  · exact ⟨19, p9511417, by decide⟩
  · exact ⟨4, p9517241, by decide⟩
  · exact ⟨5, p9523421, by decide⟩
  · exact ⟨2, p9529573, by decide⟩
  · exact ⟨3, p9535753, by decide⟩
  · exact ⟨4, p9541937, by decide⟩
  · exact ⟨37, p9549469, by decide⟩
  · exact ⟨6, p9554317, by decide⟩
  · exact ⟨17, p9560753, by decide⟩
  · exact ⟨20, p9567049, by decide⟩
  · exact ⟨1, p9572837, by decide⟩
  · exact ⟨14, p9579221, by decide⟩
  · exact ⟨19, p9585577, by decide⟩

private theorem band3097 (n : ℕ) (h₁ : 3097≤n) (h₂ : n≤3112) : witness n := by
  interval_cases n
  · exact ⟨10, p9591509, by decide⟩
  · exact ⟨3, p9597613, by decide⟩
  · exact ⟨4, p9603817, by decide⟩
  · exact ⟨13, p9610169, by decide⟩
  · exact ⟨16, p9616457, by decide⟩
  · exact ⟨5, p9622429, by decide⟩
  · exact ⟨10, p9628709, by decide⟩
  · exact ⟨5, p9634841, by decide⟩
  · exact ⟨2, p9641029, by decide⟩
  · exact ⟨1, p9647237, by decide⟩
  · exact ⟨2, p9653453, by decide⟩
  · exact ⟨17, p9659953, by decide⟩
  · exact ⟨24, p9666457, by decide⟩
  · exact ⟨1, p9672101, by decide⟩
  · exact ⟨14, p9678517, by decide⟩
  · exact ⟨7, p9684593, by decide⟩

private theorem band3113 (n : ℕ) (h₁ : 3113≤n) (h₂ : n≤3128) : witness n := by
  interval_cases n
  · exact ⟨2, p9690773, by decide⟩
  · exact ⟨31, p9697957, by decide⟩
  · exact ⟨6, p9703261, by decide⟩
  · exact ⟨5, p9709481, by decide⟩
  · exact ⟨40, p9717289, by decide⟩
  · exact ⟨25, p9722549, by decide⟩
  · exact ⟨4, p9728177, by decide⟩
  · exact ⟨11, p9734521, by decide⟩
  · exact ⟨10, p9740741, by decide⟩
  · exact ⟨5, p9746909, by decide⟩
  · exact ⟨40, p9754729, by decide⟩
  · exact ⟨5, p9759401, by decide⟩
  · exact ⟨2, p9765629, by decide⟩
  · exact ⟨11, p9771997, by decide⟩
  · exact ⟨12, p9778273, by decide⟩
  · exact ⟨7, p9784433, by decide⟩

private theorem band3129 (n : ℕ) (h₁ : 3129≤n) (h₂ : n≤3144) : witness n := by
  interval_cases n
  · exact ⟨26, p9791317, by decide⟩
  · exact ⟨7, p9796949, by decide⟩
  · exact ⟨4, p9803177, by decide⟩
  · exact ⟨25, p9810049, by decide⟩
  · exact ⟨8, p9815753, by decide⟩
  · exact ⟨1, p9821957, by decide⟩
  · exact ⟨4, p9828241, by decide⟩
  · exact ⟨1, p9834497, by decide⟩
  · exact ⟨8, p9840833, by decide⟩
  · exact ⟨13, p9847213, by decide⟩
  · exact ⟨14, p9853517, by decide⟩
  · exact ⟨1, p9859601, by decide⟩
  · exact ⟨26, p9866557, by decide⟩
  · exact ⟨23, p9872693, by decide⟩
  · exact ⟨18, p9878773, by decide⟩
  · exact ⟨5, p9884761, by decide⟩

private theorem band3145 (n : ℕ) (h₁ : 3145≤n) (h₂ : n≤3160) : witness n := by
  interval_cases n
  · exact ⟨2, p9891029, by decide⟩
  · exact ⟨9, p9897397, by decide⟩
  · exact ⟨10, p9903709, by decide⟩
  · exact ⟨13, p9910073, by decide⟩
  · exact ⟨4, p9916217, by decide⟩
  · exact ⟨23, p9923029, by decide⟩
  · exact ⟨16, p9929057, by decide⟩
  · exact ⟨7, p9935153, by decide⟩
  · exact ⟨10, p9941509, by decide⟩
  · exact ⟨5, p9947741, by decide⟩
  · exact ⟨2, p9954029, by decide⟩
  · exact ⟨1, p9960337, by decide⟩
  · exact ⟨30, p9967549, by decide⟩
  · exact ⟨3, p9972973, by decide⟩
  · exact ⟨4, p9979297, by decide⟩
  · exact ⟨1, p9985601, by decide⟩

private theorem band3161 (n : ℕ) (h₁ : 3161≤n) (h₂ : n≤3176) : witness n := by
  interval_cases n
  · exact ⟨14, p9992117, by decide⟩
  · exact ⟨13, p9998413, by decide⟩
  · exact ⟨2, p10004573, by decide⟩
  · exact ⟨11, p10011017, by decide⟩
  · exact ⟨2, p10017229, by decide⟩
  · exact ⟨19, p10023917, by decide⟩
  · exact ⟨10, p10029989, by decide⟩
  · exact ⟨23, p10036753, by decide⟩
  · exact ⟨14, p10042757, by decide⟩
  · exact ⟨7, p10048949, by decide⟩
  · exact ⟨10, p10055341, by decide⟩
  · exact ⟨3, p10061593, by decide⟩
  · exact ⟨32, p10068953, by decide⟩
  · exact ⟨1, p10074277, by decide⟩
  · exact ⟨4, p10080641, by decide⟩
  · exact ⟨11, p10087097, by decide⟩

private theorem band3177 (n : ℕ) (h₁ : 3177≤n) (h₂ : n≤3192) : witness n := by
  interval_cases n
  · exact ⟨22, p10093813, by decide⟩
  · exact ⟨23, p10100213, by decide⟩
  · exact ⟨6, p10106077, by decide⟩
  · exact ⟨7, p10112449, by decide⟩
  · exact ⟨24, p10119337, by decide⟩
  · exact ⟨13, p10125293, by decide⟩
  · exact ⟨22, p10131973, by decide⟩
  · exact ⟨1, p10137857, by decide⟩
  · exact ⟨8, p10144289, by decide⟩
  · exact ⟨35, p10151821, by decide⟩
  · exact ⟨8, p10157033, by decide⟩
  · exact ⟨3, p10163353, by decide⟩
  · exact ⟨10, p10169821, by decide⟩
  · exact ⟨3, p10176109, by decide⟩
  · exact ⟨10, p10182581, by decide⟩
  · exact ⟨25, p10189489, by decide⟩

private theorem band3193 (n : ℕ) (h₁ : 3193≤n) (h₂ : n≤3208) : witness n := by
  interval_cases n
  · exact ⟨20, p10195649, by decide⟩
  · exact ⟨15, p10201861, by decide⟩
  · exact ⟨22, p10208509, by decide⟩
  · exact ⟨1, p10214417, by decide⟩
  · exact ⟨22, p10221293, by decide⟩
  · exact ⟨5, p10227229, by decide⟩
  · exact ⟨4, p10233617, by decide⟩
  · exact ⟨7, p10240049, by decide⟩
  · exact ⟨4, p10246417, by decide⟩
  · exact ⟨13, p10252973, by decide⟩
  · exact ⟨8, p10259273, by decide⟩
  · exact ⟨1, p10265617, by decide⟩
  · exact ⟨12, p10272169, by decide⟩
  · exact ⟨5, p10278461, by decide⟩
  · exact ⟨22, p10285333, by decide⟩
  · exact ⟨17, p10291553, by decide⟩

private theorem band3209 (n : ℕ) (h₁ : 3209≤n) (h₂ : n≤3224) : witness n := by
  interval_cases n
  · exact ⟨30, p10298581, by decide⟩
  · exact ⟨13, p10304269, by decide⟩
  · exact ⟨30, p10311421, by decide⟩
  · exact ⟨7, p10316993, by decide⟩
  · exact ⟨2, p10323373, by decide⟩
  · exact ⟨1, p10329797, by decide⟩
  · exact ⟨4, p10336241, by decide⟩
  · exact ⟨31, p10343617, by decide⟩
  · exact ⟨8, p10349153, by decide⟩
  · exact ⟨5, p10355549, by decide⟩
  · exact ⟨20, p10362361, by decide⟩
  · exact ⟨1, p10368401, by decide⟩
  · exact ⟨6, p10374877, by decide⟩
  · exact ⟨13, p10381453, by decide⟩
  · exact ⟨30, p10388629, by decide⟩
  · exact ⟨9, p10394257, by decide⟩

private theorem band3225 (n : ℕ) (h₁ : 3225≤n) (h₂ : n≤3240) : witness n := by
  interval_cases n
  · exact ⟨4, p10400641, by decide⟩
  · exact ⟨11, p10407197, by decide⟩
  · exact ⟨8, p10413593, by decide⟩
  · exact ⟨5, p10420009, by decide⟩
  · exact ⟨10, p10426541, by decide⟩
  · exact ⟨3, p10432909, by decide⟩
  · exact ⟨14, p10439557, by decide⟩
  · exact ⟨5, p10445849, by decide⟩
  · exact ⟨8, p10452353, by decide⟩
  · exact ⟨25, p10459381, by decide⟩
  · exact ⟨12, p10465369, by decide⟩
  · exact ⟨11, p10471817, by decide⟩
  · exact ⟨20, p10478569, by decide⟩
  · exact ⟨27, p10485373, by decide⟩
  · exact ⟨4, p10491137, by decide⟩
  · exact ⟨1, p10497601, by decide⟩

private theorem band3241 (n : ℕ) (h₁ : 3241≤n) (h₂ : n≤3256) : witness n := by
  interval_cases n
  · exact ⟨4, p10504097, by decide⟩
  · exact ⟨35, p10511789, by decide⟩
  · exact ⟨20, p10517449, by decide⟩
  · exact ⟨11, p10523657, by decide⟩
  · exact ⟨4, p10530041, by decide⟩
  · exact ⟨1, p10536517, by decide⟩
  · exact ⟨18, p10543333, by decide⟩
  · exact ⟨25, p10550129, by decide⟩
  · exact ⟨4, p10556017, by decide⟩
  · exact ⟨9, p10562581, by decide⟩
  · exact ⟨20, p10569401, by decide⟩
  · exact ⟨5, p10575529, by decide⟩
  · exact ⟨22, p10582493, by decide⟩
  · exact ⟨1, p10588517, by decide⟩
  · exact ⟨4, p10595041, by decide⟩
  · exact ⟨5, p10601561, by decide⟩

set_option maxHeartbeats 2000000 in
theorem checkedRange (n : ℕ) (hl : 3000<n) (hu : n≤3256) : witness n := by
  by_cases h3001 : n≤3016
  · exact band3001 n (by omega) h3001
  by_cases h3017 : n≤3032
  · exact band3017 n (by omega) h3017
  by_cases h3033 : n≤3048
  · exact band3033 n (by omega) h3033
  by_cases h3049 : n≤3064
  · exact band3049 n (by omega) h3049
  by_cases h3065 : n≤3080
  · exact band3065 n (by omega) h3065
  by_cases h3081 : n≤3096
  · exact band3081 n (by omega) h3081
  by_cases h3097 : n≤3112
  · exact band3097 n (by omega) h3097
  by_cases h3113 : n≤3128
  · exact band3113 n (by omega) h3113
  by_cases h3129 : n≤3144
  · exact band3129 n (by omega) h3129
  by_cases h3145 : n≤3160
  · exact band3145 n (by omega) h3145
  by_cases h3161 : n≤3176
  · exact band3161 n (by omega) h3161
  by_cases h3177 : n≤3192
  · exact band3177 n (by omega) h3177
  by_cases h3193 : n≤3208
  · exact band3193 n (by omega) h3193
  by_cases h3209 : n≤3224
  · exact band3209 n (by omega) h3209
  by_cases h3225 : n≤3240
  · exact band3225 n (by omega) h3225
  exact band3241 n (by omega) hu

private def target (n : ℕ) : Prop :=
  (∃ d : ℕ, Nat.Prime (n^2+d^2)) ∧ (a n : ℝ) ≤ 4*Real.sqrt ((n+1:ℝ))

private theorem witness_target {n : ℕ} (h : witness n) : target n := by
  obtain ⟨d,hp,hs⟩ := h
  refine ⟨⟨d,hp⟩,?_⟩
  have hd : a n ≤ d := Nat.sInf_le hp
  have hs' : (d:ℝ)^2 ≤ 3*((n:ℝ)+1) := by exact_mod_cast hs
  have hsq : (Real.sqrt ((n:ℝ)+1))^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hnon : 0 ≤ Real.sqrt ((n:ℝ)+1) := Real.sqrt_nonneg _
  have hd' : (d:ℝ) ≤ 4*Real.sqrt ((n:ℝ)+1) := by
    by_contra! he
    have hpos : 0 < (d:ℝ) + 4*Real.sqrt ((n:ℝ)+1) := by linarith
    nlinarith [mul_pos (sub_pos.mpr he) hpos]
  exact (by exact_mod_cast hd : (a n:ℝ) ≤ (d:ℝ)).trans hd'

/-- Remaining even indices. -/
def H1 : Prop := ∀ n : ℕ, 3256<n → Even n → target n

/-- Remaining odd indices. -/
def H2 : Prop := ∀ n : ℕ, 3256<n → Odd n → target n

theorem main : H1 → H2 → OMA.R_oeis_a069003_R1.H2 := by
  intro h1 h2 n hn
  change target n
  by_cases hh : n≤3256
  · exact witness_target (checkedRange n hn hh)
  · rcases Nat.even_or_odd n with he | ho
    · exact h1 n (by omega) he
    · exact h2 n (by omega) ho

end OMA.R_oeis_a069003_R1_H2_R1

