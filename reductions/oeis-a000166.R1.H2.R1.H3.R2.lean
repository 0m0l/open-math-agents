import OMAReductions.R_oeis_a000166_R1_H2_R1

/-!
# Exceptional prime factors in the ramified square-derangement branch

Credit: @ryouiki.

The signed derangement at p−1 is congruent to the left factorial modulo p
by Kellner, Lemma 2.1 (https://arxiv.org/pdf/math/0410477#page=3).
H1 singles out the finite tabulation from Andrejić and Tatarevic
(https://arxiv.org/pdf/1409.0800#page=2) and Andrejić, Bostan and Tatarevic,
Table 1 (https://arxiv.org/pdf/1904.09196#page=4).

For squarefree part three, the proof verifies a 13-modulus sieve through
2^40. The 5,003 eligible values of v lie in two classes modulo 242. Signed
periodicity permits each exclusion to use fewer than 90 recurrence steps.
H2 concerns larger indices in six lifts modulo 1331. H3 concerns indices
whose predecessor has a prime factor greater than 2^40 to odd order.
Both branches carry the character obstruction from the ninth shift.
-/

namespace OMA.R_oeis_a000166_R1_H2_R1_H3_R2

/-- Finite exceptional-prime tabulation for the signed derangement recurrence. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p ≤ 2^40 →
  ((-1 : ℤ)^(p-1) * numDerangements (p-1)) ≡ 1 [ZMOD (p : ℤ)] → p = 3 ∨ p = 11

/-- The six surviving lifts in the large-index branch with squarefree part three. -/
def H2 : Prop := ∀ n v a : ℕ, 2^40 < n → n = 3*v^2+1 → Even n →
  n%1331 ∈ ({280,522,643,885,1006,1127} : Finset ℕ) →
  (∀ d : ℕ, d ∣ n-3 → d%8=1 ∨ d%8=3) →
  (∀ d : ℕ, d ∣ n-5 → d%11 ∈ ({0,1,3,4,5,9} : Finset ℕ)) →
  jacobiSym ((n-9 : ℕ) : ℤ) 37 * jacobiSym ((n-9 : ℕ) : ℤ) 41 ≠ -1 →
  numDerangements n ≠ a^2

/-- A prime above the tabulation bound occurs to odd order in the index minus one. -/
def H3 : Prop := ∀ n p m v a : ℕ, p.Prime → 2^40 < p →
  ((-1 : ℤ)^(p-1) * numDerangements (p-1)) ≡ 1 [ZMOD (p : ℤ)] →
  ¬ p ∣ m → n = p*m*v^2+1 → Even n →
  n%1331 ∈ ({152,273,280,394,522,636,643,757,885,999,1006,1127} : Finset ℕ) →
  jacobiSym ((n-9 : ℕ) : ℤ) 37 * jacobiSym ((n-9 : ℕ) : ℤ) 41 ≠ -1 →
  numDerangements n ≠ a^2

namespace DerangementBranch

theorem bounded_factors_branch (computation : H1) {n u v : ℕ}
    (lo : 10000<n) (small : ∀ p : ℕ, p.Prime → p ∣ u → p ≤ 2^40)
    (mod8 : n%8=4 ∨ n%8=6)
    (mod121 : n%121 ∈ ({31,38} : Finset ℕ)) (sf : Squarefree u)
    (shape : n-1=u*v^2)
    (exceptional : ∀ p : ℕ, p.Prime → p ∣ u →
      ((-1:ℤ)^(p-1) * numDerangements (p-1)) ≡ 1 [ZMOD (p:ℤ)]) :
    u=3 ∧ n%121=38 := by
  have branch : n%121=31 ∨ n%121=38 := by simpa using mod121
  have ud : u ∣ n-1 := ⟨v^2,shape⟩
  have nodiv : ¬11 ∣ n-1 := by
    rintro ⟨j,hj⟩
    omega
  have only : u.primeFactors ⊆ (3 : ℕ).primeFactors := by
    intro p mem
    obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp mem
    rcases computation p prime (small p prime div) (exceptional p prime div) with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨prime, dvd_refl _, by decide⟩
    · exact (nodiv (div.trans ud)).elim
  have divisor : u ∣ 3 := by
    rw [← Nat.prod_primeFactors_of_squarefree sf]
    exact (Nat.prod_primeFactors_dvd_iff (by decide)).mpr only
  have actual : u=3 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp divisor with one | three
    · rw [one, one_mul] at shape
      have forbid : ∀ t : Fin 8, t.val^2%8 ≠ 3 ∧ t.val^2%8 ≠ 5 := by decide
      have h := forbid ⟨v%8,Nat.mod_lt _ (by decide)⟩
      change (v%8)^2%8 ≠ 3 ∧ (v%8)^2%8 ≠ 5 at h
      rw [← Nat.pow_mod] at h
      omega
    · exact three
  refine ⟨actual, branch.resolve_left ?_⟩
  intro wrong
  have forbid : ∀ t : Fin 11, (3*t.val^2)%11 ≠ 8 := by decide
  have h := forbid ⟨v%11,Nat.mod_lt _ (by decide)⟩
  change (3*(v%11)^2)%11 ≠ 8 at h
  have eq : (3*(v%11)^2)%11 = (3*v^2)%11 :=
    (Nat.ModEq.refl 3).mul ((Nat.mod_modEq v 11).pow 2)
  rw [eq] at h
  rw [actual] at shape
  omega

end DerangementBranch

namespace DerangementLifts

set_option maxRecDepth 8192 in
/-- The square cofactor leaves twelve lifts modulo 1331, two if its remaining
square root is again divisible by eleven. -/
theorem counterexample_lifts {n u v w : ℕ} (hn : 2 ≤ n) (even : Even n)
    (shape : n-1 = u*v^2) (branch : n%121 ∈ ({31,38} : Finset ℕ))
    (co : numDerangements (n-2) + numDerangements (n-1) = 121*u*w^2) :
    n%1331 ∈ ({152,273,280,394,522,636,643,757,885,999,1006,1127} : Finset ℕ) ∧
    (11 ∣ w → n%1331 ∈ ({522,757} : Finset ℕ)) := by
  let residue : ℕ → ZMod 1331 := Nat.rec 1 (fun i s => 1-((i+1 : ℕ) : ZMod 1331)*s)
  have signed (i : ℕ) : residue i =
      (((-1 : ℤ)^i * (numDerangements i : ℤ) : ℤ) : ZMod 1331) := by
    induction i with
    | zero => simp [residue]
    | succ i ih =>
      change 1-((i+1 : ℕ) : ZMod 1331)*residue i = _
      rw [ih, A000166.signedDerangements_succ]; push_cast; rfl
  have eq : residue (n%1331) = (numDerangements n : ZMod 1331) := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ 1331).mpr (A000166.signed_mod_reduce 1331 n)
    rw [signed]
    simpa only [Even.neg_one_pow even, one_mul, Int.cast_natCast] using h.symm
  let squares : Finset (ZMod 1331) := {0,121,363,484,605,1089}
  have squares_ok : ∀ x : ZMod 1331, (11*x)^2 ∈ squares := by
    dsimp only [squares]; decide +kernel
  have table : ∀ i : Fin 1331, i.val%121 ∈ ({31,38} : Finset ℕ) →
      residue i.val ∈ squares →
      i.val ∈ ({152,273,280,394,522,636,643,757,885,999,1006,1127} : Finset ℕ) ∧
      (residue i.val = 0 → i.val ∈ ({522,757} : Finset ℕ)) := by
    dsimp only [residue, squares]; decide +kernel
  have sq : numDerangements n = (u*v*(11*w))^2 := by
    apply OMA.R_oeis_a000166_R1_H2_R1.recover hn shape
    rw [co]; ring
  rw [sq] at eq
  have good : residue (n%1331) ∈ squares := by
    rw [eq, show u*v*(11*w)=11*(u*v*w) by ring]
    push_cast
    exact squares_ok _
  have lower : (n%1331)%121 = n%121 := Nat.mod_mod_of_dvd n (by decide)
  obtain ⟨full, zero⟩ := table ⟨n%1331, Nat.mod_lt _ (by decide)⟩ (lower.symm ▸ branch) good
  refine ⟨full, ?_⟩
  rintro ⟨t,rfl⟩
  apply zero
  rw [eq]
  apply (ZMod.natCast_eq_zero_iff _ _).mpr
  exact ⟨11*(u*v*t)^2, by ring⟩

end DerangementLifts

namespace DerangementJacobi

set_option maxHeartbeats 1000000 in

/-- Periodicity of the signed recurrence makes its value at every earlier shift
a square modulo every divisor of the index difference. -/
theorem jacobi_shift {n t a d : ℕ} (ht : t ≤ n) (he : Even n)
    (hsq : numDerangements n = a ^ 2) (hd : d ∣ n - t) :
    jacobiSym ((-1 : ℤ) ^ t * (numDerangements t : ℤ)) d ≠ -1 := by
  obtain ⟨k, hk⟩ := hd
  have hh := A000166.signed_mod_multiple d t k
  rw [show t + d * k = n by omega, he.neg_one_pow, one_mul] at hh
  have hc := (ZMod.intCast_eq_intCast_iff _ _ d).mpr hh
  rw [hsq] at hc
  push_cast at hc
  intro h
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one h
  refine ⟨(a : ZMod d), ?_⟩
  simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, pow_two]
    using hc.symm

set_option maxHeartbeats 1000000 in
private theorem ninth_character {d : ℕ} (hd : Odd d) :
    jacobiSym (-133496) d =
    (if d % 8 = 1 ∨ d % 8 = 7 then (1 : ℤ) else -1) *
      jacobiSym d 11 * jacobiSym d 37 * jacobiSym d 41 := by
  have hm := Nat.odd_iff.mp hd
  rw [show (-133496 : ℤ) = 4 * (-1) * 2 * 11 * 37 * 41 by norm_num]
  simp only [jacobiSym.mul_left, jacobiSym.at_four hd, one_mul,
    jacobiSym.at_neg_one hd, jacobiSym.at_two hd, ZMod.χ₄_nat_eq_if_mod_four,
    ZMod.χ₈_nat_eq_if_mod_eight, hm, reduceCtorEq, if_false]
  have h37 := jacobiSym.quadratic_reciprocity_one_mod_four (a := 37) (by decide) hd
  have h41 := jacobiSym.quadratic_reciprocity_one_mod_four (a := 41) (by decide) hd
  have h11 := jacobiSym.quadratic_reciprocity_if (a := 11) (by decide) hm
  norm_num only [Nat.cast_ofNat] at h37 h41 h11
  rw [h37, h41, ← h11]
  rcases (show d % 4 = 1 ∨ d % 4 = 3 by omega) with h | h <;>
    by_cases c : d % 8 = 1 ∨ d % 8 = 7 <;> simp [h, c]

set_option maxHeartbeats 1000000 in
private theorem ninth_obstruction {n a d : ℕ} (hn : 9 ≤ n) (he : Even n)
    (hsq : numDerangements n = a ^ 2) (hd : d ∣ n - 9) (ho : Odd d) :
    (if d % 8 = 1 ∨ d % 8 = 7 then (1 : ℤ) else -1) *
      jacobiSym d 11 * jacobiSym d 37 * jacobiSym d 41 ≠ -1 := by
  rw [← ninth_character ho]
  have h := jacobi_shift hn he hsq hd
  rwa [show ((-1 : ℤ) ^ 9 * (numDerangements 9 : ℤ)) = -133496 by decide] at h

set_option maxHeartbeats 1000000 in
private theorem symbol_mod_eleven {d s : ℕ} (h : d % 11 = s) :
    jacobiSym d 11 = jacobiSym s 11 := by
  rw [jacobiSym.mod_left (d : ℤ) 11]
  congr 1
  exact_mod_cast h

private theorem odd_shift_nine {n : ℕ} (hn : 9 ≤ n) (he : Even n) : Odd (n - 9) := by
  have hn2 := Nat.even_iff.mp he
  exact Nat.odd_iff.mpr (by omega)

set_option maxHeartbeats 1000000 in
/-- This obstruction works for both of the surviving classes modulo 121.
The product is allowed to vanish when 37 or 41 divides the shift. -/
theorem ninth_mod_1517 {n a : ℕ} (hn : 9 ≤ n) (he : Even n)
    (h8 : n % 8 = 4 ∨ n % 8 = 6) (h121 : n % 121 = 31 ∨ n % 121 = 38)
    (hsq : numDerangements n = a ^ 2) :
    jacobiSym ((n - 9 : ℕ) : ℤ) 37 * jacobiSym ((n - 9 : ℕ) : ℤ) 41 ≠ -1 := by
  rcases h121 with h31 | h38
  · let d := (n - 9) / 11
    have hfactor : n - 9 = 11 * d := by dsimp [d]; omega
    have d8 : d % 8 = 1 ∨ d % 8 = 7 := by dsimp [d]; omega
    have d11 : d % 11 = 2 := by dsimp [d]; omega
    have h := ninth_obstruction hn he hsq (d := d) (hfactor ▸ dvd_mul_left _ _)
      (Nat.odd_iff.mpr (by omega))
    have j11 : jacobiSym (d : ℤ) 11 = -1 :=
      (symbol_mod_eleven d11).trans (by norm_num)
    rw [if_pos d8, j11] at h
    intro hbad
    rw [hfactor, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, jacobiSym.mul_left,
      show jacobiSym 11 37 = 1 by norm_num, show jacobiSym 11 41 = -1 by norm_num] at hbad
    apply h
    linear_combination hbad
  · let d := n - 9
    have d8 : ¬ (d % 8 = 1 ∨ d % 8 = 7) := by dsimp [d]; omega
    have d11 : d % 11 = 7 := by dsimp [d]; omega
    have h := ninth_obstruction hn he hsq (d := d) (dvd_refl _) (odd_shift_nine hn he)
    have j11 : jacobiSym (d : ℤ) 11 = -1 :=
      (symbol_mod_eleven d11).trans (by norm_num)
    simpa [d8, j11] using h

end DerangementJacobi

namespace DerangementFinite

set_option maxRecDepth 40000 in
theorem candidateClasses : ∀ a : Fin 242,
    ((3*a.val^2+1)%242)%121 ∈ ({31,38} : Finset ℕ) →
    ((3*a.val^2+1)%242)%2 = 0 → a.val = 59 ∨ a.val = 183 := by
  decide +kernel

theorem classes {n v : ℕ} (hn : n = 3*v^2+1) (he : Even n)
    (h121 : n%121 ∈ ({31,38} : Finset ℕ)) : v%242 = 59 ∨ v%242 = 183 := by
  let a : Fin 242 := ⟨v%242, Nat.mod_lt _ (by decide)⟩
  have hv : a.val ≡ v [MOD 242] := Nat.mod_modEq _ _
  have ha : (3*a.val^2+1)%242 = n%242 := by
    rw [hn]
    exact ((hv.pow 2).mul_left 3).add_right 1
  apply candidateClasses a
  · rwa [ha, Nat.mod_mod_of_dvd _ (by decide : 121 ∣ 242)]
  · rw [ha, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 242)]
    exact Nat.even_iff.mp he

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem nonsquare_u_three {n v x : ℕ} (hn : n = 3*v^2+1) (he : Even n)
    (h121 : n%121 ∈ ({31,38} : Finset ℕ)) (hle : n ≤ 2^40) :
    numDerangements n ≠ x^2 := by
  intro hs
  let residue (m : ℕ) : ℕ → ZMod m :=
    Nat.rec 1 fun j z => 1 - ((j+1 : ℕ) : ZMod m) * z
  have residue_eq (m j : ℕ) :
      residue m j = (((-1 : ℤ)^j * (numDerangements j : ℤ) : ℤ) : ZMod m) := by
    induction j with
    | zero => simp [residue]
    | succ j ih =>
      change 1 - _ * residue m j = _
      rw [ih, A000166.signedDerangements_succ]
      push_cast
      rfl
  have residue_even (m : ℕ) : residue m (n%m) = (numDerangements n : ZMod m) := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ m).mpr (A000166.signed_mod_reduce m n)
    rw [residue_eq]
    simpa only [Even.neg_one_pow he, one_mul, Int.cast_natCast] using h.symm
  let tables : List (ℕ × ℕ × ℕ) :=
    [(61, 0x1713e6940a59f23b, 0x161902cc0cd0261b),
     (47, 0x4351b2753df, 0x4c942e742933),
     (83, 0x26873a80b1372fea31e9b, 0x568b480afb9df5012d16b),
     (71, 0x1164729716b1d977f, 0x660771c8ff138ee067),
     (43, 0x35883a3ee53, 0x453ae075ca3),
     (79, 0x130b409e755186fd2f37, 0x6cf4ce2997e994732f37),
     (89, 0x1b3c3b902a6b59502770f37, 0x12abd3ca873873854f2f553),
     (5, 0x13, 0x13), (7, 0x17, 0x5b), (29, 0x13d122f3, 0x1317fa33),
     (17, 0x1a317, 0x15ceb), (37, 0x165e211e9b, 0x17fb6db7fb),
     (41, 0x1b382b50737, 0x13afdfefd73)]
  let valid (t : ℕ × ℕ × ℕ) : Bool := decide (
      0 < t.1 ∧
      (∀ y : Fin t.1, t.2.1.testBit (((y.val : ZMod t.1)^2).val) = true) ∧
      (∀ r : Fin t.1, t.2.1.testBit ((residue t.1 ((3*r.val^2+1)%t.1)).val) = true →
        t.2.2.testBit r.val = true))
  have checked : tables.all valid = true := by
    dsimp only [tables, valid, residue]
    decide +kernel
  let passes (z : ℕ) : Bool := tables.all fun t => t.2.2.testBit (z%t.1)
  have hx : passes v = true := by
    apply List.all_eq_true.mpr
    intro t ht
    have ht' := List.all_eq_true.mp checked t ht
    dsimp only [valid] at ht'
    obtain ⟨hp, hsq, hr⟩ := of_decide_eq_true ht'
    let r : Fin t.1 := ⟨v%t.1, Nat.mod_lt _ hp⟩
    let y : Fin t.1 := ⟨x%t.1, Nat.mod_lt _ hp⟩
    apply hr r
    have hv : r.val ≡ v [MOD t.1] := Nat.mod_modEq _ _
    have ha : (3*r.val^2+1)%t.1 = n%t.1 := by
      rw [hn]
      exact ((hv.pow 2).mul_left 3).add_right 1
    rw [ha, residue_even, hs, Nat.cast_pow]
    simpa only [y, ZMod.natCast_mod] using hsq y
  have sieve : ∀ j : Fin 2502, (!(passes (242*j.val+59) || passes (242*j.val+183))) = true := by
    dsimp only [passes, tables]
    decide +kernel
  have hv : v < 605396 := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left h 2
    norm_num at hsq hle
    omega
  have bad := sieve ⟨v/242, by omega⟩
  change (!(passes (242*(v/242)+59) || passes (242*(v/242)+183))) = true at bad
  rcases classes hn he h121 with h | h
  · have eq : 242*(v/242)+59 = v := by omega
    simp [eq, hx] at bad
  · have eq : 242*(v/242)+183 = v := by omega
    simp [eq, hx] at bad

end DerangementFinite

private theorem lifts_over_38 {n : ℕ} (h38 : n%121 = 38)
    (h : n%1331 ∈ ({152,273,280,394,522,636,643,757,885,999,1006,1127} : Finset ℕ)) :
    n%1331 ∈ ({280,522,643,885,1006,1127} : Finset ℕ) := by
  have hm : (n%1331)%121 = 38 := (Nat.mod_mod_of_dvd n (by decide : 121 ∣ 1331)).trans h38
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000166_R1_H2_R1.H3 := by
  intro finitePrimes largeThree largePrime n u v w hn he h8 _ _ hthree hfive _ _ sf shape exc h121 _ co
  have sq : numDerangements n = (u*v*(11*w))^2 := by
    apply OMA.R_oeis_a000166_R1_H2_R1.recover (by omega) shape
    rw [co]; ring
  have lifts : n%1331 ∈ ({152,273,280,394,522,636,643,757,885,999,1006,1127} : Finset ℕ) :=
    (DerangementLifts.counterexample_lifts (by omega) he shape h121 co).1
  have obstruction := DerangementJacobi.ninth_mod_1517 (by omega : 9 ≤ n) he h8
    (by simpa only [Finset.mem_insert, Finset.mem_singleton] using h121) sq
  by_cases small : ∀ p : ℕ, p.Prime → p ∣ u → p ≤ 2^40
  · obtain ⟨rfl, h38⟩ := DerangementBranch.bounded_factors_branch finitePrimes hn small h8 h121 sf shape exc
    have form : n = 3*v^2+1 := by omega
    by_cases low : n ≤ 2^40
    · exact DerangementFinite.nonsquare_u_three form he h121 low sq
    · exact largeThree n v _ (by omega) form he (lifts_over_38 h38 lifts) hthree hfive obstruction sq
  · push Not at small
    obtain ⟨p, hp, hpu, high⟩ := small
    obtain ⟨m, hm⟩ := hpu
    have cop : ¬ p ∣ m := by
      rintro ⟨k, hk⟩
      have unit := sf p (show p*p ∣ u from ⟨k, by rw [hm, hk]; ring⟩)
      exact hp.ne_one (Nat.isUnit_iff.mp unit)
    have form : n = p*m*v^2+1 := by rw [hm] at shape; omega
    exact largePrime n p m v _ hp high (exc p hp ⟨m,hm⟩) cop form he lifts obstruction sq

end OMA.R_oeis_a000166_R1_H2_R1_H3_R2
