import OMAReductions.R_oeis_a087583_R1

-- Reduction oeis-a087583.R1.H2.R1.
-- Credit: @kimihiro64
-- A forced greedy prefix covers all positive even palindromic gaps below 1000.
-- Source for the first 54 values: https://oeis.org/A087583

open OMA.S_oeis_a087583

namespace OMA.R_oeis_a087583_R1_H2_R1

private def table : List ℕ := [2, 3, 5, 11, 7, 29, 37, 103, 59, 271, 19, 107, 349, 127, 359, 157, 419, 137, 409, 701, 277, 691, 257, 661, 197, 641, 167, 773, 97, 733, 239, 1087, 461, 1117, 431, 1097, 643, 1259, 613, 1451, 967, 149, 977, 281, 2393, 61, 919, 41, 929, 31, 839, 3061, 619, 1487]
private def b (n : ℕ) : ℕ := (table[n]?).getD 0

/-- Check the palindromic gap and finite exclusions before calling primality. -/
private def quick (n p : ℕ) : Prop :=
   IsPalindrome (absDiff p (b n)) ∧ absDiff p (b n) ∉ usedDiffs b n ∧
   p ∉ usedPrimes b n ∧ p.Prime

private instance (n p : ℕ) : Decidable (quick n p) := by
  unfold quick IsPalindrome
  infer_instance

private theorem quick_iff (n p : ℕ) : quick n p ↔ eligible b n p := by
  unfold quick eligible
  tauto

private def cert (n : ℕ) : Prop :=
   quick n (b (n+1)) ∧ (b (n+1) < b n ∨ b n < b (n+1)) ∧
   ∀ p : Fin (max (b n) (b (n+1))),
      ((b (n+1) < p.val ∧ p.val < b n) ∨ (b n < b (n+1) ∧ p.val < b (n+1))) →
      ¬quick n p.val

private def palTable : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 22, 33, 44, 55, 66, 77, 88, 99, 101, 111, 121, 131, 141, 151, 161, 171, 181, 191, 202, 212, 222, 232, 242, 252, 262, 272, 282, 292, 303, 313, 323, 333, 343, 353, 363, 373, 383, 393, 404, 414, 424, 434, 444, 454, 464, 474, 484, 494, 505, 515, 525, 535, 545, 555, 565, 575, 585, 595, 606, 616, 626, 636, 646, 656, 666, 676, 686, 696, 707, 717, 727, 737, 747, 757, 767, 777, 787, 797, 808, 818, 828, 838, 848, 858, 868, 878, 888, 898, 909, 919, 929, 939, 949, 959, 969, 979, 989, 999, 1001, 1111, 1221, 1331, 1441, 1551, 1661, 1771, 1881, 1991, 2002, 2112, 2222, 2332, 2442, 2552, 2662, 2772, 2882, 2992, 3003]

private def gapCheck : Bool := (List.range 3062).all (fun r =>
  if (Nat.digits 10 r).reverse = Nat.digits 10 r then palTable.contains r else true)

set_option maxHeartbeats 0 in
private theorem gap_mem {r : ℕ} (hr : r ≤ 3061) (hp : IsPalindrome r) :
    r ∈ palTable := by
  have h : gapCheck = true := by
    set_option maxRecDepth 18000 in
    decide +kernel
  have hh := List.all_eq_true.mp h r (List.mem_range.mpr (by omega))
  simpa [IsPalindrome] using (show palTable.contains r = true from by
    change (if (Nat.digits 10 r).reverse = Nat.digits 10 r then palTable.contains r else true) = true at hh
    simpa [show (Nat.digits 10 r).reverse = Nat.digits 10 r from hp] using hh)

private def rejected (n p : ℕ) : Bool :=
  if ((b (n+1) < p ∧ p < b n) ∨ (b n < b (n+1) ∧ p < b (n+1))) then
    !decide (quick n p) else true

private def checkStep (n : ℕ) : Bool :=
  decide (quick n (b (n+1))) &&
  decide (b (n+1) < b n ∨ b n < b (n+1)) &&
  decide (max (b n) (b (n+1)) ≤ 3061) &&
  palTable.all (fun d => rejected n (b n-d) && rejected n (b n+d))

private theorem checkStep_sound (n : ℕ) (h : checkStep n = true) : cert n := by
  simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨he,hord⟩, hbound⟩, hall⟩ := h
  refine ⟨he,hord,?_⟩
  intro p hp hq
  have hx : b n ≤ 3061 := (le_max_left _ _).trans hbound
  have hpa : p.val ≤ 3061 := p.isLt.le.trans hbound
  have abs_nat {x y : ℕ} (hy : y ≤ x) : absDiff x y = x-y := by
    unfold absDiff
    rw [← Int.ofNat_sub hy]
    rfl
  have hh : p.val = b n - absDiff p.val (b n) ∨ p.val = b n + absDiff p.val (b n) := by
    by_cases h : b n ≤ p.val
    · right
      rw [abs_nat h]
      omega
    · left
      have hsym : absDiff p.val (b n) = absDiff (b n) p.val := by
        unfold absDiff
        rw [← Int.natAbs_neg ((p.val:ℤ) - b n)]
        congr 1
        ring
      rw [hsym,abs_nat (by omega)]
      omega
  have hm : absDiff p.val (b n) ∈ palTable := by
    apply gap_mem _ hq.1
    unfold absDiff
    omega
  have hboth := List.all_eq_true.mp hall _ hm
  simp only [Bool.and_eq_true] at hboth
  have hn : rejected n p.val = true := by
    rcases hh with hh|hh
    · exact (congrArg (rejected n) hh).trans hboth.1
    · exact (congrArg (rejected n) hh).trans hboth.2
  simpa [rejected,hp,hq] using hn

set_option maxHeartbeats 0 in
private theorem checked (n : ℕ) (hhi : n < 53) : cert n := by
  apply checkStep_sound
  set_option maxRecDepth 16000 in
  interval_cases n <;> decide +kernel

private theorem agree_eligibility {a : ℕ → ℕ} {n : ℕ} (h : ∀ i, i ≤ n → a i = b i) (p : ℕ) :
    eligible a n p ↔ quick n p := by
  have hP : usedPrimes a n = usedPrimes b n := by
    unfold usedPrimes
    apply Finset.image_congr
    intro i hi
    exact h i (by have := Finset.mem_range.mp hi; omega)
  have hD : usedDiffs a n = usedDiffs b n := by
    unfold usedDiffs
    apply Finset.image_congr
    intro i hi
    have hi' := Finset.mem_range.mp hi
    change absDiff (a (i+1)) (a i) = absDiff (b (i+1)) (b i)
    rw [h i (by omega), h (i+1) (by omega)]
  rw [quick_iff]
  unfold eligible
  rw [h n le_rfl, hP, hD]

private theorem abs_of_ge {x y : ℕ} (h : y ≤ x) : absDiff x y = x-y := by
  unfold absDiff
  rw [← Int.ofNat_sub h]
  rfl

private theorem forced_step {a : ℕ → ℕ} {n : ℕ} (hg : IsGreedy a)
    (h : ∀ i, i ≤ n → a i = b i) (hc : cert n) : a (n+1) = b (n+1) := by
  obtain ⟨hme,hd,hu⟩ := hg.2 n
  obtain ⟨hqe,hor,hcert⟩ := hc
  have hX := h n le_rfl
  have hq := (agree_eligibility h _).mpr hqe
  rcases hor with hqdown | hqup
  · have hpref : prefersDown a n := ⟨_,hq,hX.symm ▸ hqdown⟩
    obtain ⟨halt, hgmin⟩ := hd hpref
    have hdiff := hgmin _ hq (hX.symm ▸ hqdown)
    rw [abs_of_ge halt.le, abs_of_ge (hX.symm ▸ hqdown.le),hX] at hdiff
    by_contra hneq
    have hgt : b (n+1) < a (n+1) := by omega
    have hsmall : a (n+1) < b n := by simpa only [hX] using halt
    have hf := hsmall.trans_le (le_max_left (b n) (b (n+1)))
    exact hcert ⟨_,hf⟩ (Or.inl ⟨hgt,hsmall⟩) ((agree_eligibility h _).mp hme)
  · have hn : ¬ prefersDown a n := by
      rintro ⟨p,hpe,hpd⟩
      have hpq : p < b (n+1) := by omega
      have hf := hpq.trans_le (le_max_right (b n) (b (n+1)))
      exact hcert ⟨p,hf⟩ (Or.inr ⟨hqup,hpq⟩) ((agree_eligibility h p).mp hpe)
    have hle := (hu hn).2 _ hq
    by_contra hneq
    have hlt : a (n+1) < b (n+1) := by omega
    have hf := hlt.trans_le (le_max_right (b n) (b (n+1)))
    exact hcert ⟨_,hf⟩ (Or.inr ⟨hqup,hlt⟩) ((agree_eligibility h _).mp hme)

private theorem agree_prefix (a : ℕ → ℕ) (hg : IsGreedy a)
    : ∀ i, i ≤ 53 → a i = b i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases h0 : i = 0
    · subst i
      exact hg.1
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact forced_step hg (fun j hj => ih j (by omega) (by omega))
        (checked n (by omega))

private def hits (r : ℕ) : Bool :=
  (List.range 53).any (fun k => decide (absDiff (b (k+1)) (b k) = r))

private def checkCover : Bool := (List.range 1000).all (fun r =>
  if 252 < r ∧ r % 2 = 0 ∧ (Nat.digits 10 r).reverse = Nat.digits 10 r
  then hits r else true)

set_option maxHeartbeats 0 in
private theorem cover (r : Fin 1000) (hr : 252 < r.val) (he : r.val % 2 = 0)
    (hp : (Nat.digits 10 r.val).reverse = Nat.digits 10 r.val) :
    ∃ k : Fin 53, absDiff (b (k.val+1)) (b k.val) = r.val := by
  have h : checkCover = true := by
    set_option maxRecDepth 10000 in
    decide +kernel
  have hh := List.all_eq_true.mp h r.val (List.mem_range.mpr r.isLt)
  have hhit : hits r.val = true := by simpa [hr,he,hp] using hh
  obtain ⟨k,hk,heq⟩ := List.any_eq_true.mp hhit
  exact ⟨⟨k,List.mem_range.mp hk⟩,of_decide_eq_true heq⟩

/-- Remaining palindromic gaps divisible by eleven; in particular all even digit lengths. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsGreedy a →
    ∀ r : ℕ, Even r → IsPalindrome r → 1000 ≤ r → r % 11 = 0 →
      ∃ k, absDiff (a (k+1)) (a k) = r

/-- Remaining palindromic gaps outside the multiples of eleven. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsGreedy a →
    ∀ r : ℕ, Even r → IsPalindrome r → 1000 ≤ r → r % 11 ≠ 0 →
      ∃ k, absDiff (a (k+1)) (a k) = r

theorem main : H1 → H2 → OMA.R_oeis_a087583_R1.H2 := by
  intro h1 h2 a hg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r hE _ hp hr
  by_cases hb : r < 1000
  · have ha := agree_prefix a hg
    obtain ⟨k,hk⟩ := cover ⟨r,hb⟩ hr (Nat.even_iff.mp hE) hp
    refine ⟨k.val,?_⟩
    rw [ha (k.val+1) (by have := k.isLt; omega),ha k.val (by have := k.isLt; omega)]
    exact hk
  · by_cases hm : r % 11 = 0
    · exact h1 a hg r hE hp (by omega) hm
    · exact h2 a hg r hE hp (by omega) hm

end OMA.R_oeis_a087583_R1_H2_R1

