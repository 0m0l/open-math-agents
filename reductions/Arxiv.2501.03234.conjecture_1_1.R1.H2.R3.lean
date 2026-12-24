import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R1

/-!
A sound replacement for the reduction `conjecture_1_1.R1.H2.R1`, whose step H2 is false at
p = 750749 and p = 810809 (review report #324519).

Write p = 2n+1 and a = 2k+1. By the floor-row identity of the parent reduction the odd row is
`p - 1 - 2A` with `A = ∑_{0<m<a} (-1)^m ⌊(mp-1)/a⌋`. Consecutive floors differ by `⌊p/a⌋` or
`⌊p/a⌋ + 1`. Pairing the terms as (1,2),(3,4),… gives `A ≤ k(⌊p/a⌋+1)`; pairing them as
(2,3),(4,5),… and using the two end values gives `A ≤ p - 1 - (k+1)⌊p/a⌋`. Adding the two bounds:

    row(a) ≥ ⌊p/a⌋ - k,   so   row(a) ≥ p/a - 1 - k       (`row_int`, `row_lower`),

where R1.H2.R1 has `p/a - a`. The integer bound is attained (a = 3, p ≡ 2 mod 3). The first L odd
rows therefore lose at most L(L+1)/2 instead of L², the cut can be lowered to L = ⌊√n⌋/2 + 1, and
the long rows only have to be nonnegative.

H1 is an elementary estimate for odd harmonic sums: its two sides differ by more than 0.32 n
(the difference tends to (γ - 1/4) n = 0.327 n). It follows by telescoping
1 - 1/y ≤ log y ≤ y - 1 from the eighth term on; that proof has been checked in Lean.
H2 is the arithmetic part. It holds at each of the 68906 primes 100000 ≤ p < 10⁶ (exact
computation; smallest value 0.76 p, at p = 750749). With F(p) = S(p)/p - ½ log p - 0.2399 it
says F(p) > c - ¼ log p with c between 0.21 and 0.24; the target step says the same with
c = 0.078, and the false step of R1.H2.R1 needed c = 1.07.

Pull request #317994 (another contributor) proposes, as R2, the cut ⌊√(n/2)⌋ with the row bound
`p/a - a` (c = 0.39); this file is numbered R3 so that the two do not collide. The lemmas
`row_even`, `split_rows` and the frame of `main` follow R1.H2.R1.
-/
open Finset
namespace OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R3
open OMA.R_Arxiv_2501_03234_conjecture_1_1_R1

/-- Harmonic gap: with L = ⌊√n⌋/2 + 1, twice the first L odd reciprocals exceed the first n
by at least L(L+1)/(2n+1). -/
def H1 : Prop := ∀ n : ℕ, 50000 ≤ n →
    (((Nat.sqrt n / 2 + 1) * (Nat.sqrt n / 2 + 2) : ℕ) : ℚ) ≤
      ((2*n+1 : ℕ) : ℚ) * (2 * ∑ k ∈ range (Nat.sqrt n / 2 + 1), (1 : ℚ)/(2*k+1)
        - ∑ k ∈ range n, (1 : ℚ)/(2*k+1))

/-- The odd rows from index ⌊√n⌋/2 + 1 on have a nonnegative total. -/
def H2 : Prop := ∀ n : ℕ, (2*n+1).Prime → 100000 ≤ 2*n+1 →
    0 ≤ ∑ k ∈ Ico (Nat.sqrt n / 2 + 1) n,
      ∑ j ∈ Ico 1 (2*n+1), (-1 : ℤ)^((2*k+1)*j/(2*n+1))

lemma row_even (p a : ℕ) (hp : p.Prime) (ha : 0 < a) (hap : a < p)
    (he : Even a) : (∑ j ∈ Ico 1 p, (-1 : ℤ)^(a*j/p)) = 0 := by
  have aux (j : ℕ) (hj : j ∈ Ico 1 p) :
      (-1 : ℤ)^(a*(p-j)/p) = -((-1 : ℤ)^(a*j/p)) := by
    rcases mem_Ico.mp hj with ⟨hj1,hjp⟩
    have h := refl_aux p j a hp hj1 hjp ha hap
    rw [mul_comm (p-j) a, mul_comm j a] at h
    obtain ⟨b,hb⟩ := he
    have hpow : (-1 : ℤ)^(a*(p-j)/p) * (-1 : ℤ)^(a*j/p) = -1 := by
      rw [← pow_add, show a*(p-j)/p+a*j/p=2*(b-1)+1 by omega, pow_succ, pow_mul]
      norm_num
    rcases neg_one_pow_eq_or ℤ (a*j/p) with hh | hh <;> simp [hh] at hpow ⊢ <;> omega
  have href : (∑ j ∈ Ico 1 p, (-1 : ℤ)^(a*j/p)) = ∑ j ∈ Ico 1 p, (-1 : ℤ)^(a*(p-j)/p) := by
    rw [Finset.sum_Ico_reflect (fun j => (-1 : ℤ)^(a*j/p)) 1 (by omega)]
    congr 1
    ext j
    simp only [mem_Ico]
    omega
  have hneg := Finset.sum_congr (s₁:=Ico 1 p) (s₂:=Ico 1 p) rfl aux
  rw [Finset.sum_neg_distrib] at hneg
  change _ = -(∑ j ∈ Ico 1 p, (-1 : ℤ)^(a*j/p)) at hneg
  omega

/-- Consecutive floors `⌊(xp-1)/a⌋` differ by `⌊p/a⌋` or by `⌊p/a⌋ + 1`. -/
lemma gap (p a x : ℕ) (hp : 0 < p) (ha : 0 < a) (hx : 0 < x) :
    (x*p-1)/a + p/a ≤ ((x+1)*p-1)/a ∧ ((x+1)*p-1)/a ≤ (x*p-1)/a + p/a + 1 := by
  have hxp : 0 < x*p := Nat.mul_pos hx hp
  have e : (x+1)*p-1 = (x*p-1)+p := by
    have h : (x+1)*p = x*p+p := by ring
    omega
  rw [e, Nat.add_div ha]
  constructor <;> split_ifs <;> omega

/-- Pairs (1,2),(3,4),…: each pair costs at most `⌊p/a⌋ + 1`. -/
lemma alt_le_pairs (p a k : ℕ) (hp : 0 < p) (ha : 0 < a) :
    ∑ m ∈ Ico 1 (2*k+1), (-1:ℤ)^m * ((m*p-1)/a : ℕ) ≤ (k:ℤ) * (((p/a : ℕ) : ℤ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+1+1 by ring, sum_Ico_succ_top (by omega),
      sum_Ico_succ_top (by omega)]
    rw [show 2*k+1+1=2*(k+1) by omega,
      show (-1:ℤ)^(2*k+1) = -1 by rw [pow_succ,pow_mul]; norm_num,
      show (-1:ℤ)^(2*(k+1)) = 1 by rw [pow_mul]; norm_num]
    have h := (gap p a (2*k+1) hp ha (by omega)).2
    rw [show 2*k+1+1=2*(k+1) by omega] at h
    have hz : (((2*(k+1)*p-1)/a : ℕ) : ℤ) ≤ (((2*k+1)*p-1)/a : ℕ) + ((p/a : ℕ) : ℤ) + 1 := by
      exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith only [ih, hz]

/-- Pairs (2,3),(4,5),…: each pair gains at least `⌊p/a⌋`. -/
lemma alt_le_shift (p a k : ℕ) (hp : 0 < p) (ha : 0 < a) :
    ∑ m ∈ Ico 1 (2*(k+1)+1), (-1:ℤ)^m * ((m*p-1)/a : ℕ) + (k:ℤ) * ((p/a : ℕ) : ℤ)
      ≤ ((2*(k+1)*p-1)/a : ℕ) - (((1*p-1)/a : ℕ) : ℤ) := by
  induction k with
  | zero =>
    rw [show 2*(0+1)+1=(1+1)+1 by norm_num, sum_Ico_succ_top (by norm_num),
      sum_Ico_succ_top (by norm_num)]
    simp
  | succ k ih =>
    rw [show 2*(k+1+1)+1=(2*(k+1)+1)+1+1 by ring, sum_Ico_succ_top (by omega),
      sum_Ico_succ_top (by omega)]
    rw [show 2*(k+1)+1+1=2*(k+1+1) by omega,
      show (-1:ℤ)^(2*(k+1)+1) = -1 by rw [pow_succ,pow_mul]; norm_num,
      show (-1:ℤ)^(2*(k+1+1)) = 1 by rw [pow_mul]; norm_num]
    have h := (gap p a (2*(k+1)) hp ha (by omega)).1
    have hz : (((2*(k+1)*p-1)/a : ℕ) : ℤ) + ((p/a : ℕ) : ℤ) ≤ (((2*(k+1)+1)*p-1)/a : ℕ) := by
      exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith only [ih, hz]

/-- The sharp integer bound: an odd row `a = 2k+1 ≥ 3` at a prime `p > a` is at least `⌊p/a⌋ - k`. -/
lemma row_int (p k : ℕ) (hp : p.Prime) (ha : 2*(k+1)+1 < p) :
    ((p/(2*(k+1)+1) : ℕ) : ℤ) - ((k:ℤ)+1) ≤ ∑ j ∈ Ico 1 p, (-1 : ℤ)^((2*(k+1)+1)*j/p) := by
  have h := inner_eq p (2*(k+1)+1) hp.pos (by omega) ha
  change (∑ j ∈ Ico 1 p, (-1 : ℤ)^((2*(k+1)+1)*j/p)) = _ at h
  rw [show 2*(k+1)+1-1=2*(k+1) by omega, pow_mul, show ((-1:ℤ)^2) = 1 by norm_num, one_pow,
    mul_one] at h
  rw [h]
  have b1 := alt_le_pairs p (2*(k+1)+1) (k+1) hp.pos (by omega)
  rw [Nat.cast_add, Nat.cast_one] at b1
  have b2 := alt_le_shift p (2*(k+1)+1) k hp.pos (by omega)
  have hnd : ¬ (2*(k+1)+1) ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).1 hd with h1 | h1 <;> omega
  have hmod : 1 ≤ p % (2*(k+1)+1) :=
    Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
  have hdm := Nat.div_add_mod p (2*(k+1)+1)
  have f1 : p/(2*(k+1)+1) ≤ (1*p-1)/(2*(k+1)+1) := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    omega
  have hX : (2*(k+1)*p-1)/(2*(k+1)+1) * (2*(k+1)+1) ≤ 2*(k+1)*p-1 := Nat.div_mul_le_self _ _
  have hT : p/(2*(k+1)+1) * (2*(k+1)+1) ≤ p := Nat.div_mul_le_self _ _
  have hY : 1 ≤ 2*(k+1)*p := Nat.mul_pos (by omega) hp.pos
  have f2 : (2*(k+1)*p-1)/(2*(k+1)+1) + p/(2*(k+1)+1) + 1 ≤ p := by
    by_contra hcon
    have hge : p ≤ (2*(k+1)*p-1)/(2*(k+1)+1) + p/(2*(k+1)+1) := by omega
    have hmul := Nat.mul_le_mul_right (2*(k+1)+1) hge
    have e1 : p * (2*(k+1)+1) = 2*(k+1)*p + p := by ring
    rw [Nat.add_mul, e1] at hmul
    omega
  have f1z : ((p/(2*(k+1)+1) : ℕ) : ℤ) ≤ (((1*p-1)/(2*(k+1)+1) : ℕ) : ℤ) := by exact_mod_cast f1
  have f2z : (((2*(k+1)*p-1)/(2*(k+1)+1) : ℕ) : ℤ) + ((p/(2*(k+1)+1) : ℕ) : ℤ) + 1 ≤ (p : ℤ) := by
    exact_mod_cast f2
  nlinarith only [b1, b2, f1z, f2z]

/-- Every odd row `a = 2k+1 < p` at a prime `p` is at least `p/a - 1 - k`. -/
lemma row_lower (p k : ℕ) (hp : p.Prime) (ha : 2*k+1 < p) :
    (p:ℚ)/(2*k+1) - 1 - k ≤ ((∑ j ∈ Ico 1 p, (-1 : ℤ)^((2*k+1)*j/p) : ℤ) : ℚ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h := inner_eq p 1 hp.pos one_pos (by omega)
    simp only [Ico_self, sum_empty, mul_zero, sub_zero, Nat.sub_self, pow_zero, mul_one] at h
    simp only [Nat.mul_zero, Nat.zero_add]
    rw [h]
    push_cast
    simp
  · obtain ⟨k, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    have hz := row_int p k hp ha
    have hq : ((p/(2*(k+1)+1) : ℕ) : ℚ) - ((k:ℚ)+1) ≤
        ((∑ j ∈ Ico 1 p, (-1 : ℤ)^((2*(k+1)+1)*j/p) : ℤ) : ℚ) := by exact_mod_cast hz
    have h1 : p < (2*(k+1)+1) * (p/(2*(k+1)+1) + 1) := Nat.lt_mul_div_succ p (by omega)
    have h2 : (p:ℚ) < (2*((k:ℚ)+1)+1) * (((p/(2*(k+1)+1) : ℕ) : ℚ) + 1) := by exact_mod_cast h1
    have hpos : (0:ℚ) < 2*((k:ℚ)+1)+1 := by positivity
    have hdiv : (p:ℚ)/(2*((k:ℚ)+1)+1) < ((p/(2*(k+1)+1) : ℕ) : ℚ) + 1 := by
      rw [div_lt_iff₀ hpos]
      linarith
    rw [Nat.cast_add, Nat.cast_one]
    linarith

lemma split_rows {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ∑ a ∈ Ico 1 (2*n+1), f a =
      (∑ k ∈ range n, f (2*k+1)) + ∑ k ∈ range n, f (2*k+2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1=(2*n+1)+1+1 by ring, sum_Ico_succ_top (by omega),
      sum_Ico_succ_top (by omega), ih, sum_range_succ, sum_range_succ]
    ac_rfl

lemma triangle (L : ℕ) : ∑ k ∈ range L, ((k:ℚ)+1) = (L:ℚ)*((L:ℚ)+1)/2 := by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_range_succ,ih]; push_cast; ring

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_1_1_R1.H2 := by
  intro hh ht p hp hbig
  obtain ⟨n,hn⟩ := hp.odd_of_ne_two (by omega)
  have hp' : p=2*n+1 := by omega
  clear hn
  subst p
  have hn5 : 50000 ≤ n := by omega
  let L := Nat.sqrt n / 2 + 1
  have hL : L ≤ n := by
    have h := Nat.sqrt_le_self n
    dsimp [L]
    omega
  have hT := ht n hp hbig
  have hm := hh n hn5
  have hM : ∑ a ∈ (Ico 1 (2*n+1)).filter Odd, ((2*n+1 : ℕ):ℚ)/a =
      ∑ k ∈ range n, ((2*n+1 : ℕ):ℚ)/(2*k+1) := by
    rw [Finset.sum_filter, split_rows]
    have odd1 (k : ℕ) : Odd (2*k+1) := ⟨k,rfl⟩
    have even2 (k : ℕ) : ¬ Odd (2*k+2) := by rintro ⟨t, ht⟩; omega
    simp [odd1,even2]
  have htot : Arxiv.«2501.03234».S (2*n+1) = ∑ k ∈ range n, (∑ j ∈ Ico 1 (2*n+1), (-1 : ℤ)^((2*k+1)*j/(2*n+1))) := by
    rw [S_eq _ hp]
    rw [split_rows]
    suffices (∑ k ∈ range n, (∑ j ∈ Ico 1 (2*n+1), (-1 : ℤ)^((2*k+2)*j/(2*n+1)))) = 0 by simp [this]
    apply sum_eq_zero
    intro k hk
    exact row_even _ _ hp (by omega) (by have := mem_range.mp hk; omega) ⟨k+1,by omega⟩
  rw [hM, ← S_eq_T _ hp ⟨n,by omega⟩, htot]
  let P : ℚ := ((2*n+1 : ℕ):ℚ)
  have hscale (t : ℕ) : P * (∑ k ∈ range t, (1:ℚ)/(2*k+1)) =
      ∑ k ∈ range t, P/(2*k+1) := by
    rw [mul_sum]
    simp only [div_eq_mul_inv, one_mul]
  have hgap : ∑ k ∈ range n, P/(2*k+1) + (L:ℚ)*((L:ℚ)+1) ≤ 2 * ∑ k ∈ range L, P/(2*k+1) := by
    have e : P * (2 * ∑ k ∈ range L, (1:ℚ)/(2*k+1) - ∑ k ∈ range n, (1:ℚ)/(2*k+1)) =
        2 * (P * ∑ k ∈ range L, (1:ℚ)/(2*k+1)) - P * ∑ k ∈ range n, (1:ℚ)/(2*k+1) := by ring
    have hm' : (L:ℚ)*((L:ℚ)+1) ≤
        P * (2 * ∑ k ∈ range L, (1:ℚ)/(2*k+1) - ∑ k ∈ range n, (1:ℚ)/(2*k+1)) := by
      have h := hm
      dsimp only [L, P]
      push_cast at h ⊢
      linarith
    rw [e, hscale, hscale] at hm'
    linarith
  dsimp only [P] at hgap
  have hsmall := sum_le_sum (s:=range L) (fun k hk =>
    row_lower (2*n+1) k hp (by have := mem_range.mp hk; omega))
  have hre : ∀ k : ℕ, (((2*n+1 : ℕ):ℚ)/(2*k+1) - 1 - k) = ((2*n+1 : ℕ):ℚ)/(2*k+1) - ((k:ℚ)+1) := by
    intro k; ring
  simp only [hre] at hsmall
  rw [sum_sub_distrib, triangle] at hsmall
  have hr := sum_range_add_sum_Ico (f:=fun k => (∑ j ∈ Ico 1 (2*n+1), (-1 : ℤ)^((2*k+1)*j/(2*n+1)))) hL
  have htail : (0:ℚ) ≤ ((∑ k ∈ Ico L n, (∑ j ∈ Ico 1 (2*n+1), (-1 : ℤ)^((2*k+1)*j/(2*n+1))) : ℤ):ℚ) := by exact_mod_cast hT
  push_cast at hr ⊢
  have hrq := congrArg (fun x : ℤ => (x:ℚ)) hr
  push_cast at hrq htail
  push_cast at hsmall hgap ⊢
  linarith

end OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R3
