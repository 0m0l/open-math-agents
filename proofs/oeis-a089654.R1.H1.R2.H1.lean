import OMAReductions.R_oeis_a089654_R1_H1_R2

-- Credit: @chuyeow
/-! Each bit indexes a possible odd multiple of 306110805. A divisor p removes
the residue classes in which subtracting one of the first 35 powers of two
leaves a multiple of p. The intersection of the periodic masks is empty. -/
namespace PrimeRowSieve

open OMA.S_oeis_a089654
open OMA.R_oeis_a089654_R1_H1_R2 (mod_obstruction)

private def base (j : ℕ) := 306110805 * (2*j+1)

private def survives (p r : ℕ) : Bool :=
  !(List.range 35).any (fun k => base r % p == 2^(k+1) % p)

private def mask (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => (if survives p r then 1 <<< r else 0) ||| mask p r

private theorem mask_bit {p r j : ℕ} (hj : j < r) (hb : survives p j = true) :
    (mask p r).testBit j = true := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [mask, Nat.testBit_or, Bool.or_eq_true]
    by_cases he : j = r
    · subst r
      left
      simp [hb]
    · exact Or.inr (ih (by omega))

private def repeatMask (p b : ℕ) : ℕ → ℕ
  | 0 => b
  | d+1 =>
    let w := repeatMask p b d
    w ||| (w <<< (p * 2^d))

private theorem repeat_bit {p b d j : ℕ} (hj : j < p * 2^d) (hb : b.testBit (j%p) = true) :
    (repeatMask p b d).testBit j = true := by
  induction d generalizing j with
  | zero =>
    simp only [pow_zero, mul_one] at hj
    simpa [repeatMask, Nat.mod_eq_of_lt hj] using hb
  | succ d ih =>
    rw [repeatMask, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : j < p * 2^d
    · exact Or.inl (ih h hb)
    · right
      have hh : p * 2^d ≤ j := by omega
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hh
      subst j
      simp only [pow_succ, ← Nat.mul_assoc] at hj
      have hm : (p * 2^d + t) % p = t % p := by simp [Nat.add_mod]
      rw [hm] at hb
      simpa [Nat.testBit_shiftLeft] using ih (j := t) (by omega) hb

private def cover (width : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => (1 <<< width) - 1
  | (p,d)::tail => repeatMask p (mask p p) d &&& cover width tail

private theorem cover_bit {n j width : ℕ} (row : RowAllPrime n) (eqn : 2*n+1 = base j)
    (lo : 2^36+37 < 2*n+1) (bound : j < width)
    (ps : List (ℕ × ℕ)) (valid : ∀ x ∈ ps, 1 < x.1 ∧ x.1 ≤ 233 ∧ width ≤ x.1 * 2^x.2) :
    (cover width ps).testBit j = true := by
  induction ps with
  | nil =>
    rw [cover, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true bound
  | cons x xs ih =>
    obtain ⟨p,d⟩ := x
    obtain ⟨hp, hsmall, hspan⟩ := valid (p,d) (by simp)
    change 1 < p at hp
    change p ≤ 233 at hsmall
    change width ≤ p*2^d at hspan
    rw [cover, Nat.testBit_and, Bool.and_eq_true]
    refine ⟨repeat_bit (bound.trans_le hspan) (mask_bit (Nat.mod_lt j (by omega)) ?_),
      ih (fun y hy => valid y (by simp [hy]))⟩
    simp only [survives, Bool.not_eq_true', List.any_eq_false, List.mem_range]
    intro k hk bad
    have hm : base (j % p) % p = base j % p := by
      simp [base, Nat.add_mod, Nat.mul_mod]
    have hpow : 2^(k+1) ≤ (2:ℕ)^35 := Nat.pow_le_pow_right (by decide) (by omega)
    apply mod_obstruction row hp (by omega : 1 ≤ k+1) (by norm_num at lo hpow ⊢ <;> omega)
    rw [eqn, ←hm]
    exact eq_of_beq bad

private def divisors : List (ℕ × ℕ) :=
  [(17,19), (23,19), (41,18), (43,18), (47,18), (53,18),
   (59,18), (61,18), (67,17), (71,17), (73,17), (79,17),
   (83,17), (97,17), (101,17), (103,17), (107,17), (109,17),
   (113,17), (127,17), (131,16), (137,16), (139,16), (149,16),
   (157,16), (163,16), (173,16), (179,16), (197,16), (223,16),
   (229,16), (233,16)]

private theorem valid_divisors : ∀ x ∈ divisors,
    1 < x.1 ∧ x.1 ≤ 233 ∧ 2^23 ≤ x.1 * 2^x.2 := by
  have h : divisors.all (fun x => decide (1 < x.1 ∧ x.1 ≤ 233 ∧ 2^23 ≤ x.1 * 2^x.2)) = true := by decide
  exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem empty_cover : cover (2^23) divisors = 0 := by decide

theorem exclude : OMA.R_oeis_a089654_R1_H1_R2.H1 := by
  intro n _ row hm lo hi
  obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero hm
  have ho : Odd (2*n+1) := ⟨n,rfl⟩
  rw [hq] at ho
  obtain ⟨j,hj⟩ := (Nat.odd_mul.mp ho).2
  have he : 2*n+1 = base j := hq.trans (congrArg (306110805 * ·) hj)
  have bound : j < 2^23 := by
    by_contra! h
    have lower := Nat.mul_le_mul_left 306110805 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1)
    exact (by decide : ¬ 306110805*(2*2^23+1) ≤ 2^52+53) (lower.trans (he.symm.le.trans hi))
  have h := cover_bit row he lo bound divisors valid_divisors
  rw [empty_cover, Nat.zero_testBit] at h
  contradiction

end PrimeRowSieve

theorem OMA.solution : OMA.R_oeis_a089654_R1_H1_R2.H1 := PrimeRowSieve.exclude
