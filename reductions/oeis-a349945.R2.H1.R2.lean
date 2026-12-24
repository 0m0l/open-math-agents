import OMAReductions.R_oeis_a349945_R2

-- Credit: @Cameron-Lyons
/-!
# Two representations for odd arguments of Zhi-Wei Sun's A349945

Source: https://oeis.org/A349945, Conjecture 1.
S. R. Damugatla reports a numerical check through 10^8
(https://doi.org/10.5281/zenodo.24964154). Here the kernel proves
multiplicity for every odd input through 10^9.

For a fixed y, tabulate x⁴ + (z⁴ + w²)/5 by splitting z and w into
residue classes modulo 5. Passing from y² to (y+1)² shifts the earlier
contributions by 2y+1 places. If two rows overlap, their y coordinates
are distinct. Check the first eight odd numbers separately.

For the remaining range we look for a single residual integer 9s²m,
where m is a nonzero square modulo 5 and -5 is a square modulo m.
A rectangle argument shows that m is a norm u²+5v². Multiplying by
9 in two ways then supplies the two representations. The two open
additive covering hypotheses correspond to n = 4k+1 and n = 4k+3.
For a prime m congruent to 1 modulo 20, quadratic reciprocity gives
the required conditions. Modulo 4, when s is odd this prime route
requires both quartic variables to be even in the first case and odd
in the second. Composite witnesses are allowed in both hypotheses.
-/

namespace OMA.R_oeis_a349945_R2_H1_R2
open OMA.S_oeis_a349945
open OMA.R_oeis_a349945_R2 (cleared scaleCount)

-- Finiteness argument from @Deldor14 via the first reduction of this step.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a349945.R2.H1.R1.lean
theorem finite_reps (n : ℕ) :
    Set.Finite {t : ℕ×ℕ×ℕ×ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
  let B := {j : ℕ | j < 5*n+1}
  have fin : B.Finite := Set.finite_lt_nat _
  apply (fin.prod (fin.prod (fin.prod fin))).subset
  rintro ⟨x,b,c,d⟩ rep
  have eq := (cleared n x b c d).mp rep
  change x < 5*n+1 ∧ b < 5*n+1 ∧ c < 5*n+1 ∧ d < 5*n+1
  have hx := Nat.le_self_pow (by decide : (4:ℕ)≠0) x
  have hb := Nat.le_self_pow (by decide : (2:ℕ)≠0) b
  have hc := Nat.le_self_pow (by decide : (4:ℕ)≠0) c
  have hd := Nat.le_self_pow (by decide : (2:ℕ)≠0) d
  omega

private lemma pair_count (n : ℕ) (u v : ℕ × ℕ × ℕ × ℕ)
    (hu : P n u.1 u.2.1 u.2.2.1 u.2.2.2) (hv : P n v.1 v.2.1 v.2.2.1 v.2.2.2)
    (ne : u ≠ v) : 2 ≤ a n :=
  (Set.one_lt_ncard (finite_reps n)).mpr ⟨u, hu, v, hv, ne⟩


set_option maxRecDepth 20000 in
section
set_option maxHeartbeats 6000000 in
section

private theorem initial : ∀ n k : ℕ, k < 4 → Odd n → k^2 ≤ n → n < (k+1)^2 → 2 ≤ a n := by
  intro n k hk odd _ lt
  have small : n < 16 := lt.trans_le (Nat.pow_le_pow_left (show k+1 ≤ 4 by omega) 2)
  rw [Nat.odd_iff] at odd
  have h : n=1 ∨ n=3 ∨ n=5 ∨ n=7 ∨ n=9 ∨ n=11 ∨ n=13 ∨ n=15 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply pair_count 1 (0,0,1,2) (0,1,0,0) <;> norm_num [P]
  · apply pair_count 3 (0,1,1,3) (1,0,1,3) <;> norm_num [P]
  · apply pair_count 5 (0,0,0,5) (0,0,2,3) <;> norm_num [P]
  · apply pair_count 7 (1,1,0,5) (1,1,2,3) <;> norm_num [P]
  · apply pair_count 9 (0,2,0,5) (0,2,2,3) <;> norm_num [P]
  · apply pair_count 11 (0,1,1,7) (0,3,1,3) <;> norm_num [P]
  · apply pair_count 13 (0,0,1,8) (0,0,2,7) <;> norm_num [P]
  · apply pair_count 15 (1,1,1,8) (1,1,2,7) <;> norm_num [P]

/-- One block of consecutive square intervals. Starting at an earlier row
allows overlaps with representations just before the block. No completeness
claim about the cropped tables is needed. -/
private theorem extend {first : ℕ} (stop back : ℕ)
    (prev : ∀ n k : ℕ, k < first → Odd n → k^2 ≤ n → n < (k+1)^2 → 2 ≤ a n)
    (hb : back ≤ first) :
    let overlay := fun (A : ℕ) (f : ℕ → ℕ) =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun i r => r ||| (A <<< f i))
    let pack := fun (f : ℕ → ℕ) =>
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
        (fun k prev b =>
          let j := b + 2^k
          if f b ≤ f j then prev b ||| (prev j <<< (f j - f b)) else 0)
    let crop := fun (a : ℕ) => a &&& ((1 <<< 2500000) - 1)
    let row := fun (f : ℕ → ℕ) (k : ℕ) => crop (pack f k 0 <<< f 0)
    let z1 := fun i : ℕ => 5*(i/4) + i%4 + 1
    let w1 := fun i : ℕ => 5*(i/2) + i%2 + 2
    let residues :=
      let v := row (fun i => (5*i)^2 / 5) 10
      let w := row (fun i => (w1 i)^2 / 5) 11
      let c := overlay v (fun i => (5*i)^4 / 5) 12
      let d := overlay w (fun i => (z1 i)^4 / 5 + 1) 48
      crop (overlay (crop (c ||| d)) (fun i => i^4) 40)
    let stripe := Nat.rec (motive := fun _ => ℕ) 1 (fun k b => b ||| (b <<< (2 * 2^k)))
    let full := fun y B : ℕ =>
      let mask := (1 <<< (2*y+1)) - 1
      ((B ||| (stripe 15 <<< (y%2))) &&& mask) == mask
    let check := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
      (fun _ _ _ => true)
      (fun _ prev y A B =>
        let next := B ||| (A &&& residues)
        (decide (y < first) || full y next) &&
          prev (y+1) ((A ||| residues) >>> (2*y+1)) (next >>> (2*y+1)))
    check (stop-back) back 0 0 = true →
    ∀ n k : ℕ, k < stop → Odd n → k^2 ≤ n → n < (k+1)^2 → 2 ≤ a n := by
  intro overlay pack crop row z1 w1 residues stripe full check cert
  have ov0 (A f) : overlay A f 0 = 0 := rfl
  have ovS (A f k) : overlay A f (k+1) = overlay A f k ||| (A <<< f k) := rfl
  have pack0 (f b) : pack f 0 b = 1 := rfl
  have packS (f k b) : pack f (k+1) b =
      (if f b ≤ f (b+2^k) then pack f k b |||
        (pack f k (b+2^k) <<< (f (b+2^k) - f b)) else 0) := rfl
  have st0 : stripe 0 = 1 := rfl
  have stS (k) : stripe (k+1) = stripe k ||| (stripe k <<< (2 * 2^k)) := rfl
  have chS (s y A B) : check (s+1) y A B =
      ((decide (y < first) || full y (B ||| (A &&& residues))) &&
        check s (y+1) ((A ||| residues) >>> (2*y+1))
          ((B ||| (A &&& residues)) >>> (2*y+1))) := rfl
  have rows : residues =
      let v := row (fun i => (5*i)^2 / 5) 10
      let w := row (fun i => (w1 i)^2 / 5) 11
      let c := overlay v (fun i => (5*i)^4 / 5) 12
      let d := overlay w (fun i => (z1 i)^4 / 5 + 1) 48
      crop (overlay (crop (c ||| d)) (fun i => i^4) 40) := rfl
  have rowEq (f k) : row f k = crop (pack f k 0 <<< f 0) := rfl
  have maskEq (y B) : full y B =
      ((B ||| (stripe 15 <<< (y%2))) &&& ((1 <<< (2*y+1)) - 1) == ((1 <<< (2*y+1)) - 1)) := rfl
  clear_value check
  clear_value full
  clear_value stripe
  clear_value residues
  clear_value row
  clear_value pack
  clear_value overlay
  have overlay_spec {A : ℕ} {f : ℕ → ℕ} {k n : ℕ}
      (h : (overlay A f k).testBit n = true) :
      ∃ j r, n = f j + r ∧ A.testBit r = true := by
    induction k with
    | zero => simp [ov0] at h
    | succ k ih =>
      rw [ovS, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨le, h⟩
      · exact ih h
      · exact ⟨k, n - f k, (Nat.add_sub_of_le le).symm, h⟩

  have pack_spec {f : ℕ → ℕ} {k b n : ℕ}
      (h : (pack f k b).testBit n = true) : ∃ j, n + f b = f j := by
    induction k generalizing b n with
    | zero =>
      rw [pack0, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨b, by omega⟩
    | succ k ih =>
      rw [packS] at h
      split at h
      · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
          Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with h | ⟨hle, h⟩
        · exact ih h
        · obtain ⟨j, hj⟩ := ih h
          exact ⟨j, by omega⟩
      · simp at h

  have single_spec {f : ℕ → ℕ} {k n : ℕ}
      (h : (row f k).testBit n = true) : ∃ j, n = f j := by
    rw [rowEq] at h
    unfold crop at h
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨j, hj⟩ := pack_spec h.1.2
    exact ⟨j, by omega⟩

  have zrem (i : ℕ) : z1 i ^ 4 % 5 = 1 := by
    rw [Nat.pow_mod]
    have h : z1 i % 5 = i%4 + 1 := by unfold z1; omega
    rw [h]
    have b := Nat.mod_lt i (by decide : 0 < 4)
    interval_cases i % 4 <;> decide

  have wrem (i : ℕ) : w1 i ^ 2 % 5 = 4 := by
    rw [Nat.pow_mod]
    have h : w1 i % 5 = i%2 + 2 := by unfold w1; omega
    rw [h]
    have b := Nat.mod_lt i (by decide : 0 < 2)
    interval_cases i % 2 <;> decide

  have new_rep {r : ℕ} (hr : residues.testBit r = true) (y : ℕ) :
      ∃ x z w, P (y^2 + r) x y z w := by
    rw [rows] at hr
    unfold crop at hr
    dsimp only at hr
    rw [Nat.testBit_and, Bool.and_eq_true] at hr
    obtain ⟨x, m, hx, hm⟩ := overlay_spec (k := 40) hr.1
    rw [Nat.testBit_and, Bool.and_eq_true] at hm
    have hm := hm.1
    rw [Nat.testBit_or, Bool.or_eq_true] at hm
    change r = x^4 + m at hx
    rcases hm with h | h
    · obtain ⟨z, t, hz, ht⟩ := overlay_spec (k := 12) h
      obtain ⟨w, hw⟩ := single_spec (k := 10) ht
      change m = (5*z)^4 / 5 + t at hz
      change t = (5*w)^2 / 5 at hw
      refine ⟨x, 5*z, 5*w, (cleared ..).mpr ?_⟩
      have a1 : (5*z)^4 % 5 = 0 := by simp [Nat.pow_mod (5*z) 4 5]
      have a2 : (5*w)^2 % 5 = 0 := by simp [Nat.pow_mod (5*w) 2 5]
      omega
    · obtain ⟨z, t, hz, ht⟩ := overlay_spec (k := 48) h
      obtain ⟨w, hw⟩ := single_spec (k := 11) ht
      change m = z1 z ^ 4 / 5 + 1 + t at hz
      change t = w1 w ^ 2 / 5 at hw
      refine ⟨x, z1 z, w1 w, (cleared ..).mpr ?_⟩
      have := zrem z
      have := wrem w
      omega

  have striped (k i : ℕ) (h : (stripe k).testBit i = true) : i%2 = 0 := by
    induction k generalizing i with
    | zero =>
      rw [st0, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      omega
    | succ k ih =>
      simp only [stS, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨le,h⟩
      · exact ih i h
      · have := ih _ h
        omega

  have full_spec {y B : ℕ} (h : full y B = true) (r : ℕ)
      (lt : r < 2*y+1) (odd : Odd (y^2+r)) : B.testBit r = true := by
    rw [maskEq] at h
    rw [beq_iff_eq, Nat.shiftLeft_eq 1 (2*y+1), one_mul] at h
    have hbit := congrArg (fun m : ℕ => m.testBit r) h
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one, lt,
      decide_true, Bool.and_true, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at hbit
    rcases hbit with hB | ⟨le, hh⟩
    · exact hB
    · have := striped 15 _ hh
      have parity : y^2 % 2 = y%2 := by
        rw [sq, Nat.mul_mod]
        have bound := Nat.mod_lt y (by decide : 0 < 2)
        interval_cases y%2 <;> decide
      rw [Nat.odd_iff] at odd
      omega

  let Old (y A B : ℕ) : Prop :=
    ∀ r : ℕ, (A.testBit r = true → ∃ x b z w, b < y ∧ P (y^2+r) x b z w) ∧
      (B.testBit r = true → 2 ≤ a (y^2+r))

  have overlap {y A B : ℕ} (old : Old y A B) (r : ℕ)
      (h : (B ||| (A &&& residues)).testBit r = true) : 2 ≤ a (y^2+r) := by
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true] at h
    rcases h with h | ⟨ha, hb⟩
    · exact (old r).2 h
    · obtain ⟨x, b, z, w, lt, hp⟩ := (old r).1 ha
      obtain ⟨u, v, t, hq⟩ := new_rep hb y
      exact pair_count _ (x,b,z,w) (u,y,v,t) hp hq
        (fun e => lt.ne (congrArg (fun j : ℕ × ℕ × ℕ × ℕ => j.2.1) e))

  have advance {y A B : ℕ} (old : Old y A B) :
      Old (y+1) ((A ||| residues) >>> (2*y+1)) ((B ||| (A &&& residues)) >>> (2*y+1)) := by
    intro r
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_or,
      Bool.or_eq_true, show (y+1)^2+r = y^2+(2*y+1+r) by ring]
    refine ⟨?_, overlap old _⟩
    rintro (h|h)
    · obtain ⟨x,b,z,w,lt,hp⟩ := (old _).1 h
      exact ⟨x,b,z,w,by omega,hp⟩
    · obtain ⟨x,z,w,hp⟩ := new_rep h y
      exact ⟨x,y,z,w,by omega,hp⟩

  have checked {steps y A B n k : ℕ} (old : Old y A B)
      (cert : check steps y A B = true)
      (hlo : first ≤ k) (hyk : y ≤ k) (hi : k < y+steps)
      (odd : Odd n) (lo : k^2 ≤ n) (lt : n < (k+1)^2) : 2 ≤ a n := by
    induction steps generalizing y A B with
    | zero => omega
    | succ s ih =>
      rw [chS] at cert
      rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at cert
      by_cases eq : y = k
      · subst k
        have gap : n - y^2 < 2*y+1 := by
          rw [show (y+1)^2 = y^2+(2*y+1) by ring] at lt
          omega
        have odd' : Odd (y^2 + (n-y^2)) := (Nat.add_sub_of_le lo).symm ▸ odd
        have h := full_spec (cert.1.resolve_left (by omega)) _ gap odd'
        simpa only [Nat.add_sub_of_le lo] using overlap old _ h
      · exact ih (advance old) cert.2 (by omega) (by omega)

  intro n k h odd lo lt
  rcases lt_or_ge k first with h1 | h1
  · exact prev n k h1 odd lo lt
  · have zero : Old back 0 0 := by intro r; simp
    exact checked (steps := stop-back) zero cert h1 (by omega) (by omega) odd lo lt

/-- The kernel checks each block separately to limit peak memory use. -/
private theorem coverage : ∀ n k : ℕ, k < 31623 → Odd n → k^2 ≤ n → n < (k+1)^2 → 2 ≤ a n := by
  have part1 :=
    extend (first := 4) 516 0 initial (by decide) (by decide +kernel)

  have part2 :=
    extend (first := 516) 1028 452 part1 (by decide) (by decide +kernel)

  have part3 :=
    extend (first := 1028) 1540 964 part2 (by decide) (by decide +kernel)

  have part4 :=
    extend (first := 1540) 2052 1476 part3 (by decide) (by decide +kernel)

  have part5 :=
    extend (first := 2052) 2564 1988 part4 (by decide) (by decide +kernel)

  have part6 :=
    extend (first := 2564) 3076 2500 part5 (by decide) (by decide +kernel)

  have part7 :=
    extend (first := 3076) 3588 3012 part6 (by decide) (by decide +kernel)

  have part8 :=
    extend (first := 3588) 4100 3524 part7 (by decide) (by decide +kernel)

  have part9 :=
    extend (first := 4100) 4612 4036 part8 (by decide) (by decide +kernel)

  have part10 :=
    extend (first := 4612) 5124 4548 part9 (by decide) (by decide +kernel)

  have part11 :=
    extend (first := 5124) 5636 5060 part10 (by decide) (by decide +kernel)

  have part12 :=
    extend (first := 5636) 6148 5572 part11 (by decide) (by decide +kernel)

  have part13 :=
    extend (first := 6148) 6660 6084 part12 (by decide) (by decide +kernel)

  have part14 :=
    extend (first := 6660) 7172 6596 part13 (by decide) (by decide +kernel)

  have part15 :=
    extend (first := 7172) 7684 7108 part14 (by decide) (by decide +kernel)

  have part16 :=
    extend (first := 7684) 8196 7620 part15 (by decide) (by decide +kernel)

  have part17 :=
    extend (first := 8196) 8708 8132 part16 (by decide) (by decide +kernel)

  have part18 :=
    extend (first := 8708) 9220 8644 part17 (by decide) (by decide +kernel)

  have part19 :=
    extend (first := 9220) 9732 9156 part18 (by decide) (by decide +kernel)

  have part20 :=
    extend (first := 9732) 10244 9668 part19 (by decide) (by decide +kernel)

  have part21 :=
    extend (first := 10244) 10756 10180 part20 (by decide) (by decide +kernel)

  have part22 :=
    extend (first := 10756) 11268 10692 part21 (by decide) (by decide +kernel)

  have part23 :=
    extend (first := 11268) 11780 11204 part22 (by decide) (by decide +kernel)

  have part24 :=
    extend (first := 11780) 12292 11716 part23 (by decide) (by decide +kernel)

  have part25 :=
    extend (first := 12292) 12804 12228 part24 (by decide) (by decide +kernel)

  have part26 :=
    extend (first := 12804) 13316 12740 part25 (by decide) (by decide +kernel)

  have part27 :=
    extend (first := 13316) 13828 13252 part26 (by decide) (by decide +kernel)

  have part28 :=
    extend (first := 13828) 14340 13764 part27 (by decide) (by decide +kernel)

  have part29 :=
    extend (first := 14340) 14852 14276 part28 (by decide) (by decide +kernel)

  have part30 :=
    extend (first := 14852) 15364 14788 part29 (by decide) (by decide +kernel)

  have part31 :=
    extend (first := 15364) 15876 15300 part30 (by decide) (by decide +kernel)

  have part32 :=
    extend (first := 15876) 16388 15812 part31 (by decide) (by decide +kernel)

  have part33 :=
    extend (first := 16388) 16900 16324 part32 (by decide) (by decide +kernel)

  have part34 :=
    extend (first := 16900) 17412 16836 part33 (by decide) (by decide +kernel)

  have part35 :=
    extend (first := 17412) 17924 17348 part34 (by decide) (by decide +kernel)

  have part36 :=
    extend (first := 17924) 18436 17860 part35 (by decide) (by decide +kernel)

  have part37 :=
    extend (first := 18436) 18948 18372 part36 (by decide) (by decide +kernel)

  have part38 :=
    extend (first := 18948) 19460 18884 part37 (by decide) (by decide +kernel)

  have part39 :=
    extend (first := 19460) 19972 19396 part38 (by decide) (by decide +kernel)

  have part40 :=
    extend (first := 19972) 20484 19908 part39 (by decide) (by decide +kernel)

  have part41 :=
    extend (first := 20484) 20996 20420 part40 (by decide) (by decide +kernel)

  have part42 :=
    extend (first := 20996) 21508 20932 part41 (by decide) (by decide +kernel)

  have part43 :=
    extend (first := 21508) 22020 21444 part42 (by decide) (by decide +kernel)

  have part44 :=
    extend (first := 22020) 22532 21956 part43 (by decide) (by decide +kernel)

  have part45 :=
    extend (first := 22532) 23044 22468 part44 (by decide) (by decide +kernel)

  have part46 :=
    extend (first := 23044) 23556 22980 part45 (by decide) (by decide +kernel)

  have part47 :=
    extend (first := 23556) 24068 23492 part46 (by decide) (by decide +kernel)

  have part48 :=
    extend (first := 24068) 24580 24004 part47 (by decide) (by decide +kernel)

  have part49 :=
    extend (first := 24580) 25092 24516 part48 (by decide) (by decide +kernel)

  have part50 :=
    extend (first := 25092) 25604 25028 part49 (by decide) (by decide +kernel)

  have part51 :=
    extend (first := 25604) 26116 25540 part50 (by decide) (by decide +kernel)

  have part52 :=
    extend (first := 26116) 26628 26052 part51 (by decide) (by decide +kernel)

  have part53 :=
    extend (first := 26628) 27140 26564 part52 (by decide) (by decide +kernel)

  have part54 :=
    extend (first := 27140) 27652 27076 part53 (by decide) (by decide +kernel)

  have part55 :=
    extend (first := 27652) 28164 27588 part54 (by decide) (by decide +kernel)

  have part56 :=
    extend (first := 28164) 28676 28100 part55 (by decide) (by decide +kernel)

  have part57 :=
    extend (first := 28676) 29188 28612 part56 (by decide) (by decide +kernel)

  have part58 :=
    extend (first := 29188) 29700 29124 part57 (by decide) (by decide +kernel)

  have part59 :=
    extend (first := 29700) 30212 29636 part58 (by decide) (by decide +kernel)

  have part60 :=
    extend (first := 30212) 30724 30148 part59 (by decide) (by decide +kernel)

  have part61 :=
    extend (first := 30724) 31236 30660 part60 (by decide) (by decide +kernel)

  have part62 :=
    extend (first := 31236) 31623 31172 part61 (by decide) (by decide +kernel)

  exact part62

/-- Every odd positive n through a billion, and every multiple obtained by
repeated scaling by 16, has at least two representations. -/
theorem many (n : ℕ) (odd : Odd n) (hi : n ≤ 1000000000) (j : ℕ) :
    2 ≤ a (16^j * n) := by
  induction j with
  | zero =>
    rw [pow_zero, one_mul]
    have lt : n.sqrt < 31623 := Nat.sqrt_lt.mpr (by omega)
    exact coverage n n.sqrt lt odd (Nat.sqrt_le' n) (Nat.lt_succ_sqrt' n)
  | succ j ih =>
    rw [pow_succ', mul_assoc, scaleCount]
    exact ih

end
end

private theorem short_box (m : ℕ) (hm : 0 < m) :
    m < ((2*m).sqrt+1) * ((m/2).sqrt+1) := by
  have a : 2*m < ((2*m).sqrt+1)^2 := Nat.lt_succ_sqrt' _
  have b : m < 2*((m/2).sqrt+1)^2 := by
    have h : m/2 < ((m/2).sqrt+1)^2 := Nat.lt_succ_sqrt' _
    omega
  have h := Nat.mul_lt_mul_of_pos_right a hm
  have j := Nat.mul_lt_mul_of_pos_left b (show 0 < ((2*m).sqrt+1)^2 by positivity)
  by_contra! le
  have k := Nat.pow_le_pow_left le 2
  nlinarith only [h, j, k]

/-- A short nonzero multiple of m by a collision of residues in a rectangle. -/
private theorem short_multiple (m t : ℕ) (pos : 0 < m) (root : m ∣ t^2 + 5) :
    ∃ u v : ℕ, 0 < u^2 + 5*v^2 ∧ u^2 + 5*v^2 < 5*m ∧ m ∣ u^2 + 5*v^2 := by
  let A := (2*m).sqrt
  let B := (m/2).sqrt
  let f := fun z : Fin (A+1) × Fin (B+1) =>
    (⟨(z.1.val + t*z.2.val)%m, Nat.mod_lt _ pos⟩ : Fin m)
  obtain ⟨a,b,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    exact short_box _ pos)
  have eq : a.1.val + t*a.2.val ≡ b.1.val + t*b.2.val [MOD m] := congrArg Fin.val he
  let x := (b.1.val : ℤ) - a.1.val
  let y := (b.2.val : ℤ) - a.2.val
  have div : (m : ℤ) ∣ x + t*y := by
    simpa only [Int.natCast_add, Int.natCast_mul, mul_sub, add_sub_add_comm, x, y]
      using (Nat.modEq_iff_dvd.mp eq)
  have norm : (m : ℤ) ∣ x^2 + 5*y^2 := by
    have div' : (m : ℤ) ∣ (t : ℤ)^2 + 5 := by exact_mod_cast root
    rw [show x^2 + 5*y^2 = (x+t*y)*(x-t*y) + ((t:ℤ)^2+5)*y^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left div _) (dvd_mul_of_dvd_left div' _)
  refine ⟨x.natAbs,y.natAbs,?_,?_,?_⟩
  · by_contra! h
    have h0 : x.natAbs^2 = 0 ∧ y.natAbs^2 = 0 := by omega
    simp only [sq_eq_zero_iff, Int.natAbs_eq_zero, x, y, sub_eq_zero, Int.natCast_inj] at h0
    exact ne (Prod.ext (Fin.ext h0.1.symm) (Fin.ext h0.2.symm))
  · have ha : x.natAbs ≤ A := by unfold x; omega
    have hb : y.natAbs ≤ B := by unfold y; omega
    have hu := (Nat.pow_le_pow_left ha 2).trans (Nat.sqrt_le' _)
    have hv := (Nat.pow_le_pow_left hb 2).trans (Nat.sqrt_le' _)
    omega
  · exact_mod_cast (show (m : ℤ) ∣ (x.natAbs : ℤ)^2 + 5*(y.natAbs : ℤ)^2 by
      simpa only [Int.natCast_natAbs, sq_abs] using norm)

/-- A root of -5 modulo m gives a representation when m is a nonzero square
modulo 5. The only possible short multiples are m and 4m. In the latter
case both coordinates are even. -/
theorem norm_of_root (m t : ℕ) (r : m%5 = 1 ∨ m%5 = 4) (rt : m ∣ t^2+5) :
    ∃ u v : ℕ, u^2 + 5*v^2 = m := by
  obtain ⟨u,v,lo,hi,k,eq⟩ := short_multiple m t (by omega) rt
  have kl : 0 < k := Nat.pos_of_mul_pos_left (show 0 < m*k by rw [← eq]; exact lo)
  have kh : k < 5 := by
    rw [eq, mul_comm m k] at hi
    exact Nat.lt_of_mul_lt_mul_right hi
  have km : k = 1 ∨ k = 4 := by
    have hm := congrArg (fun n : ℕ => n%5) eq
    change (u^2 + 5*v^2)%5 = (m*k)%5 at hm
    rw [Nat.add_mul_mod_self_left, Nat.pow_mod, Nat.mul_mod m k] at hm
    have hu := Nat.mod_lt u (by decide : 0 < 5)
    rcases r with r|r <;> rw [r] at hm <;> interval_cases u%5 <;>
      interval_cases k <;> norm_num at *
  rcases km with rfl|rfl
  · exact ⟨u,v,by simpa using eq⟩
  · have hm : (u^2 + 5*v^2)%4 = 0 := by omega
    have hu := Nat.mod_lt u (by decide : 0 < 4)
    have hv := Nat.mod_lt v (by decide : 0 < 4)
    rw [Nat.add_mod, Nat.mul_mod 5, Nat.pow_mod u, Nat.pow_mod v] at hm
    have both : u%2 = 0 ∧ v%2 = 0 := by
      have ht : ∀ i j : Fin 4, (i.val^2%4 + (5%4*(j.val^2%4))%4)%4 = 0 →
          i.val%2=0 ∧ j.val%2=0 := by decide
      have e := ht ⟨u%4,hu⟩ ⟨v%4,hv⟩ hm
      simp only at e
      omega
    refine ⟨u/2,v/2,?_⟩
    have e : (2*(u/2))^2 + 5*(2*(v/2))^2 = m*4 := by
      rwa [show 2*(u/2)=u by omega, show 2*(v/2)=v by omega]
    nlinarith only [e]

/-- Since 9 = 2² + 5, a nonzero norm multiplied by 9 gives two
different pairs, with a separate choice on the diagonal. -/
theorem double_norm (n x z u v : ℕ) (nz : 0 < u^2+5*v^2)
    (eq : 5*x^4+z^4+9*(u^2+5*v^2)=5*n) : 2 ≤ a n := by
  have rep : P n x (3*v) z (3*u) := (cleared ..).mpr (by nlinarith only [eq])
  by_cases same : u=v
  · subst u
    have pos : v ≠ 0 := by intro h; simp [h] at nz
    apply pair_count _ (x,3*v,z,3*v) (x,v,z,7*v) rep
    · exact (cleared ..).mpr (by nlinarith only [eq])
    · intro h
      have e : 3*v=v := congrArg (fun a : ℕ × ℕ × ℕ × ℕ => a.2.1) h
      omega
  · let w : ℤ := 2*(u:ℤ)-5*v
    have rot : 5*(u+2*v)^2+w.natAbs^2 = 9*(u^2+5*v^2) := by
      exact_mod_cast (show 5*((u:ℤ)+2*v)^2+(w.natAbs:ℤ)^2 = 9*((u:ℤ)^2+5*(v:ℤ)^2) by
        rw [Int.natCast_natAbs, sq_abs]
        unfold w
        ring)
    apply pair_count _ (x,3*v,z,3*u) (x,u+2*v,z,w.natAbs) rep
    · apply (cleared ..).mpr
      dsimp only
      omega
    · intro h
      have e : 3*v=u+2*v := congrArg (fun a : ℕ × ℕ × ℕ × ℕ => a.2.1) h
      omega

/-- The additive part of the problem needs just one auxiliary integer
with a square root of -5, and allows an arbitrary square multiplier. -/
theorem sufficient (n x z m t s : ℕ)
    (hs : 0 < s) (hm : m%5 = 1 ∨ m%5 = 4) (ht : m ∣ t^2+5)
    (hn : 5*x^4 + z^4 + 9*s^2*m = 5*n) : 2 ≤ a n := by
  obtain ⟨u,v,hu⟩ := norm_of_root m t hm ht
  have eq : (s*u)^2 + 5*(s*v)^2 = s^2*m := by rw [← hu]; ring
  refine double_norm n x z (s*u) (s*v) ?_ ?_
  · rw [eq]
    exact Nat.mul_pos (by positivity) (by omega)
  · rw [eq, ← mul_assoc]
    exact hn

/-- In either covering hypothesis, it suffices to hit a prime that is
1 modulo 20. This criterion allows composite witnesses as well. -/
theorem prime_witness (p : ℕ) (hp : p.Prime) (r : p%20=1) :
    (p%5=1 ∨ p%5=4) ∧ ∃ t : ℕ, p ∣ t^2+5 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have r5 : p%5=1 := by omega
  have h5 : IsSquare ((5:ℕ) : ZMod p) := by
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega : p%4=1) (by decide)]
    rw [show (p : ZMod 5) = 1 by
      simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff p 1 5).mpr
        (show p ≡ 1 [MOD 5] from r5)]
    exact ⟨1,by simp⟩
  have hn : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨a, ha⟩ := hn.mul h5
  refine ⟨Or.inl r5,a.val,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val, sq, ← ha, neg_one_mul, neg_add_cancel]

/-- Even quartic coordinates. A prime p equal to (20k + 5 - 80i⁴ - 16j⁴)/9
and congruent to 1 modulo 20 provides m = p and s = 1. -/
def H1 : Prop := ∀ k : ℕ, 250000000 ≤ k → ∃ i j s m t : ℕ,
  0 < s ∧ (m%5 = 1 ∨ m%5 = 4) ∧ m ∣ t^2+5 ∧
    80*i^4 + 16*j^4 + 9*s^2*m = 20*k + 5

/-- Odd quartic coordinates. The same prime criterion applies to
(20k + 15 - 5(2i+1)⁴ - (2j+1)⁴)/9. -/
def H2 : Prop := ∀ k : ℕ, 250000000 ≤ k → ∃ i j s m t : ℕ,
  0 < s ∧ (m%5 = 1 ∨ m%5 = 4) ∧ m ∣ t^2+5 ∧
    5*(2*i+1)^4 + (2*j+1)^4 + 9*s^2*m = 20*k + 15

theorem main : H1 → H2 → OMA.R_oeis_a349945_R2.H1 := by
  intro h1 h2 n odd
  by_cases small : n ≤ 1000000000
  · simpa using many n odd small 0
  rw [Nat.odd_iff] at odd
  have k : 250000000 ≤ n/4 := by omega
  rcases show n = 4*(n/4)+1 ∨ n = 4*(n/4)+3 by omega with h|h
  · obtain ⟨i,j,s,m,t,hs,hm,ht,he⟩ := h1 (n/4) k
    apply sufficient n (2*i) (2*j) m t s hs hm ht
    rw [show 5*(2*i)^4 + (2*j)^4 = 80*i^4 + 16*j^4 by ring, he]
    omega
  · obtain ⟨i,j,s,m,t,hs,hm,ht,he⟩ := h2 (n/4) k
    apply sufficient n (2*i+1) (2*j+1) m t s hs hm ht
    rw [he]
    omega

end OMA.R_oeis_a349945_R2_H1_R2
