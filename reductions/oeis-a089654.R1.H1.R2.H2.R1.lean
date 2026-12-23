import OMAReductions.R_oeis_a089654_R1_H1_R2

-- Credit: @chuyeow
/-! A periodic sieve rules out every odd multiple of 16223872665 in the first
interval. Beyond it, the powers of two force divisibility by 59, then 61. -/
namespace OMA.R_oeis_a089654_R1_H1_R2_H2_R1

open OMA.S_oeis_a089654 (RowAllPrime)
open OMA.R_oeis_a089654_R1_H1_R2 (mod_obstruction mod_mul_eq_zero dvd_of_prim_root)

/-- Intersect the periodic masks for the listed divisors. If a candidate row
were all prime, its odd multiplier would index a surviving bit. -/
theorem sieve {n m ex width pmax : ℕ} (ps : List (ℕ × ℕ))
    (hrow : RowAllPrime n) (hm : (2*n+1) % m = 0)
    (hlo : 2^ex+pmax < 2*n+1) (hi : 2*n+1 < m*(2*width+1))
    (spans : ps.all (fun x => decide (1 < x.1 ∧ x.1 ≤ pmax ∧ width ≤ x.1 * 2^x.2)) = true) :
  let base (j : ℕ) := m * (2*j+1)
  let survives (p r : ℕ) := !(List.range ex).any (fun k => base r % p == 2^(k+1) % p)
  let mask (p r : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => (if survives p i then 1 <<< i else 0) ||| acc) r
  let repeatMask (p b d : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) b (fun i w => w ||| (w <<< (p * 2^i))) d
  let cover (width : ℕ) (ps : List (ℕ × ℕ)) :=
    ps.foldr (fun x acc => repeatMask x.1 (mask x.1 x.1) x.2 &&& acc) ((1 <<< width) - 1)
  cover width ps = 0 → False := by
  intro base survives mask repeatMask cover empty
  have mask_bit {p r j : ℕ} (hj : j < r) (hb : survives p j = true) :
      (mask p r).testBit j = true := by
    induction r with
    | zero => omega
    | succ r ih =>
      change ((if survives p r then 1 <<< r else 0) ||| mask p r).testBit j = true
      rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases he : j = r
      · subst r
        left
        simp [hb]
      · exact Or.inr (ih (by omega))
  have repeat_bit {p b d j : ℕ} (hj : j < p * 2^d) (hb : b.testBit (j%p) = true) :
      (repeatMask p b d).testBit j = true := by
    induction d generalizing j with
    | zero =>
      simp only [pow_zero, mul_one] at hj
      change b.testBit j = true
      simpa [Nat.mod_eq_of_lt hj] using hb
    | succ d ih =>
      change (repeatMask p b d ||| (repeatMask p b d <<< (p * 2^d))).testBit j = true
      rw [Nat.testBit_or, Bool.or_eq_true]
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
  have cover_bit {j : ℕ} (eqn : 2*n+1 = base j)
      (bound : j < width)
      (ps : List (ℕ × ℕ)) (valid : ∀ x ∈ ps, 1 < x.1 ∧ x.1 ≤ pmax ∧ width ≤ x.1 * 2^x.2) :
      (cover width ps).testBit j = true := by
    induction ps with
    | nil =>
      change ((1 <<< width) - 1 : ℕ).testBit j = true
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bound
    | cons x xs ih =>
      obtain ⟨p,d⟩ := x
      obtain ⟨hp, hsmall, hspan⟩ := valid (p,d) (by simp)
      change 1 < p at hp
      change p ≤ pmax at hsmall
      change width ≤ p*2^d at hspan
      change (repeatMask p (mask p p) d &&& cover width xs).testBit j = true
      rw [Nat.testBit_and, Bool.and_eq_true]
      refine ⟨repeat_bit (bound.trans_le hspan) (mask_bit (Nat.mod_lt j (by omega)) ?_),
        ih (fun y hy => valid y (by simp [hy]))⟩
      simp only [survives, Bool.not_eq_true', List.any_eq_false, List.mem_range]
      intro k hk bad
      have hm : base (j % p) % p = base j % p := by
        simp [base, Nat.add_mod, Nat.mul_mod]
      have hpow : 2^(k+1) ≤ (2:ℕ)^ex := Nat.pow_le_pow_right (by decide) (by omega)
      apply mod_obstruction hrow hp (by omega : 1 ≤ k+1) (by omega)
      rw [eqn, ←hm]
      exact eq_of_beq bad
  obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero hm
  have ho : Odd (2*n+1) := ⟨n,rfl⟩
  rw [hq] at ho
  obtain ⟨j,hj⟩ := (Nat.odd_mul.mp ho).2
  have he : 2*n+1 = base j := hq.trans (congrArg (m * ·) hj)
  have bound : j < width := by
    by_contra! h
    have lower := Nat.mul_le_mul_left m (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1)
    exact (Nat.not_le_of_lt hi) (lower.trans he.symm.le)
  have h := cover_bit he bound ps (fun x hx => of_decide_eq_true (List.all_eq_true.mp spans x hx))
  rw [empty, Nat.zero_testBit] at h
  contradiction

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem interval {n : ℕ} (row : RowAllPrime n) (hm : (2*n+1) % 16223872665 = 0)
    (lo : 2^52+53 < 2*n+1) (hi : 2*n+1 ≤ 2^58+59) : False := by
  apply sieve (m := 16223872665) (ex := 51) (width := 2^24) (pmax := 157)
    [(17,20), (23,20), (41,19), (43,19), (47,19), (59,19),
     (61,19), (67,18), (71,18), (79,18), (83,18), (97,18),
     (101,18), (103,18), (107,18), (113,18), (131,17), (137,17),
     (139,17), (157,17)] row hm
    (lt_trans (by decide : 2^51+157 < 2^52+53) lo)
    (lt_of_le_of_lt hi (by decide : 2^58+59 < 16223872665*(2*2^24+1))) (by decide)
  decide

private theorem force_factor {n p : ℕ} (row : RowAllPrime n) (hp : 1 < p)
    (bound : 2^(p-1)+p < 2*n+1)
    (powers : ∀ r : Fin p, 0 < r.val → ∃ k : Fin p, 0 < k.val ∧ 2^k.val % p = r.val) :
    (2*n+1) % p = 0 := by
  apply dvd_of_prim_root row hp bound
  intro r hr hrp
  obtain ⟨k,hk,he⟩ := powers ⟨r,hrp⟩ hr
  exact ⟨k.val, hk, by have := k.isLt; omega, he⟩

def H1 : Prop :=
  ∀ n : ℕ, 19 ≤ n → RowAllPrime n → (2*n+1) % 957208487235 = 0 →
    2^58+59 < 2*n+1 → 2*n+1 ≤ 2^60+61 → False

def H2 : Prop :=
  ∀ n : ℕ, 19 ≤ n → RowAllPrime n → (2*n+1) % 58389717721335 = 0 →
    2^60+61 < 2*n+1 → False

theorem main : H1 → H2 → OMA.R_oeis_a089654_R1_H1_R2.H2 := by
  intro h1 h2 n hn row hm lo
  by_cases ha : 2*n+1 ≤ 2^58+59
  · exact interval row hm lo ha
  have h59 : 2^58+59 < 2*n+1 := Nat.lt_of_not_ge ha
  have m59 := mod_mul_eq_zero (by decide : Nat.Coprime 16223872665 59) hm
    (force_factor (p := 59) row (by decide) h59 (by set_option maxRecDepth 4096 in decide))
  by_cases hb : 2*n+1 ≤ 2^60+61
  · exact h1 n hn row m59 h59 hb
  have h61 : 2^60+61 < 2*n+1 := Nat.lt_of_not_ge hb
  exact h2 n hn row (mod_mul_eq_zero (by decide : Nat.Coprime 957208487235 61) m59
    (force_factor (p := 61) row (by decide) h61 (by set_option maxRecDepth 4096 in decide))) h61

end OMA.R_oeis_a089654_R1_H1_R2_H2_R1
