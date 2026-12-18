import OMAReductions.R_oeis_a014015_R1_H1_R1

/-!
Certify a finite upper bound for the twentieth denominator. A Taylor enclosure
for e is propagated through the twenty alternating greedy steps using exact
natural-number arithmetic; each step certifies that its floor is unambiguous.

The balanced Taylor blocks and interval machinery below adapt the accepted
A014015 R1 reduction by @Air-crypto:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a014015.R1.lean
The bound at this new q20 uses a larger Taylor enclosure and the lower
remainder endpoint, rather than the upper endpoint used for the earlier lower
bound.
-/

namespace A014015Checkpoint20
open OMA.S_oeis_a014015

/-- Balanced factorial blocks. The first value is the product of the entries
and the second is the numerator added by iterating the exponential recursion. -/
private def q0 : ℕ → ℕ → ℕ × ℕ
  | 0, lo => (lo+1,1)
  | h+1, lo =>
    let left := q0 h lo
    let right := q0 h (lo+2^h)
    (left.1*right.1,left.2*right.1+right.2)

private structure Interval where
  lo : ℕ
  hi : ℕ
  den : ℕ
  deriving DecidableEq

private def q1 (b : ℕ × ℕ) : Interval :=
  let p := b.1+b.2
  ⟨p-1-2*b.1, p+1-2*b.1, b.1⟩

private def q2 : Interval := q1 (q0 17 0)

private def Interval.k (s : Interval) := s.den/s.hi

private def Interval.next (s : Interval) : Interval :=
  let k := s.k
  ⟨s.den-k*s.hi, s.den-k*s.lo, s.den*k⟩

private def q3 (s : Interval) : Prop :=
  0 < s.lo ∧ s.lo ≤ s.hi ∧ 0 < s.den ∧ 0 < s.k ∧ s.k*s.hi ≤ s.den ∧
  s.den < (s.k+1)*s.lo

private instance (s : Interval) : Decidable (q3 s) := inferInstanceAs
  (Decidable (0 < s.lo ∧ s.lo ≤ s.hi ∧ 0 < s.den ∧ 0 < s.k ∧ s.k*s.hi ≤ s.den ∧
    s.den < (s.k+1)*s.lo))

private def q4 : ℕ → Interval → Prop
  | 0, s => 0 < s.lo ∧ s.lo ≤ s.hi ∧ 0 < s.den ∧ s.den ≤ 2^1474759*s.lo
  | i+1, s => q3 s ∧ q4 i s.next

private instance (i : ℕ) (s : Interval) : Decidable (q4 i s) := by
  induction i generalizing s with
  | zero => exact inferInstanceAs (Decidable
      (0 < s.lo ∧ s.lo ≤ s.hi ∧ 0 < s.den ∧ s.den ≤ 2^1474759*s.lo))
  | succ i ih =>
    have := ih s.next
    exact inferInstanceAs (Decidable (q3 s ∧ q4 i s.next))


set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
private theorem q5 : q4 20 q2 := by decide +kernel

private def q6 (lo : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 =>
      let data := q6 lo n
      (data.1*(lo+n+1), data.2*(lo+n+1)+1)

private theorem q7 (lo n m : ℕ) :
    q6 lo (n+m) =
      ((q6 lo n).1 * (q6 (lo+n) m).1,
        (q6 lo n).2 * (q6 (lo+n) m).1 + (q6 (lo+n) m).2) := by
  induction m with
  | zero => simp [q6]
  | succ m ih =>
    rw [Nat.add_succ, q6, q6, ih]
    simp only [Nat.add_assoc]
    congr 1 <;> ring

private theorem q8 (h lo : ℕ) : q0 h lo = q6 lo (2^h) := by
  induction h generalizing lo with
  | zero => simp [q0,q6]
  | succ h ih =>
    rw [pow_succ, mul_two, q7]
    simp [q0,ih]

private theorem q9 (n : ℕ) : (q6 0 n).1 = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [q6,ih,Nat.factorial_succ,Nat.mul_comm]

private def q10 (n : ℕ) := (q6 0 n).1+(q6 0 n).2

private theorem q11 (n : ℕ) :
    (q10 n : ℝ) / n.factorial =
      ∑ j ∈ Finset.range (n+1), (1:ℝ)/j.factorial := by
  have hrec (n : ℕ) : q10 (n+1) = q10 n*(n+1)+1 := by
    simp [q10,q6]
    ring
  induction n with
  | zero => simp [q10,q6]
  | succ n ih =>
    rw [hrec, Finset.sum_range_succ, ← ih, Nat.factorial_succ]
    push_cast
    field_simp [show (n.factorial : ℝ) ≠ 0 by positivity,show (n:ℝ)+1 ≠ 0 by positivity]

private theorem q12 (n : ℕ) : (q10 n : ℝ) / n.factorial < Real.exp 1 := by
  have hs : HasSum (fun n : ℕ => (1:ℝ)/n.factorial) (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa using NormedSpace.expSeries_div_hasSum_exp (1:ℝ)
  rw [q11]
  have hle : (∑ j ∈ Finset.range (n+2), (1:ℝ)/j.factorial) ≤ Real.exp 1 := by
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun j _ => by positivity)
  rw [Finset.sum_range_succ] at hle
  have : 0 < (1:ℝ)/(n+1).factorial := by positivity
  linarith

private theorem q13 (n : ℕ) (hn : 2 ≤ n) :
    Real.exp 1 < ((q10 n : ℝ)+1) / n.factorial := by
  have h := Real.exp_bound' (n := n+1) (by norm_num : (0:ℝ) ≤ 1) (by rfl)
    (Nat.succ_pos n)
  simp only [one_pow,one_mul] at h
  rw [← q11 n,Nat.factorial_succ] at h
  push_cast at h
  have hc : (0:ℝ) < n.factorial := by positivity
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  have hn0 : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hh : (n+1+1:ℝ) / (((n:ℝ)+1) * n.factorial * ((n:ℝ)+1)) <
      1/(n.factorial:ℝ) := by
    apply (div_lt_div_iff₀ (by positivity) hc).2
    have hpoly : (n:ℝ)+1+1 < ((n:ℝ)+1)^2 := by nlinarith [sq_nonneg (n:ℝ)]
    have hz := mul_lt_mul_of_pos_right hpoly hc
    nlinarith only [hz]
  have hh' := add_lt_add_right hh ((q10 n : ℝ)/n.factorial)
  exact h.trans_lt (by rwa [← add_div] at hh')

private def q14 (s : Interval) (x : ℝ) : Prop :=
  (s.lo : ℝ) ≤ (s.den : ℝ)*x ∧ (s.den : ℝ)*x ≤ (s.hi : ℝ)

private theorem q15 (b : ℕ × ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hb : b = q6 0 n) (hlo : 0 < (q1 b).lo) :
    q14 (q1 b) (r 0) := by
  let p := b.1+b.2
  change 0 < p-1-2*b.1 at hlo
  have h₁ : 1 ≤ p := by omega
  have h₂ : 2*b.1 ≤ p-1 := by omega
  have h₃ : 2*b.1 ≤ p+1 := by omega
  have hd : b.1 = n.factorial := by rw [hb,q9]
  have hp : p = q10 n := by simp [p,hb,q10]
  have hpos : (0:ℝ) < b.1 := by rw [hd]; positivity
  have hlow : (p:ℝ) < Real.exp 1 * b.1 := (div_lt_iff₀ hpos).1 (by rw [hd,hp]; exact q12 _)
  have hhi : Real.exp 1 * b.1 < (p:ℝ)+1 := (lt_div_iff₀ hpos).1
    (by rw [hd,hp]; exact q13 _ hn)
  change ((p-1-2*b.1 : ℕ):ℝ) ≤ (b.1:ℝ)*(Real.exp 1-2) ∧
    (b.1:ℝ)*(Real.exp 1-2) ≤ ((p+1-2*b.1 : ℕ):ℝ)
  push_cast [Nat.cast_sub h₁, Nat.cast_sub h₂, Nat.cast_sub h₃]
  constructor <;> nlinarith only [hlow,hhi]


private theorem q16 (s : Interval) (n : ℕ)
    (hl : 0 < s.lo) (hd : 0 < s.den) (hc : q14 s (r n)) : 0 < r n := by
  have hl' : (0 : ℝ) < (s.lo : ℝ) := by exact_mod_cast hl
  have hd' : (0 : ℝ) < (s.den : ℝ) := by exact_mod_cast hd
  exact pos_of_mul_pos_right (hl'.trans_le hc.1) hd'.le

private theorem q17 (s : Interval) (n : ℕ) (hg : q3 s) (hc : q14 s (r n)) :
    a n = s.k := by
  obtain ⟨hlo,horder,hden,hk,hkle,hkl⟩ := hg
  have hpos := q16 s n hlo hden hc
  have hd : (0:ℝ) < s.den := by exact_mod_cast hden
  have hk0 : (0:ℝ) ≤ s.k := by positivity
  have hcast₁ : (s.k:ℝ)*s.hi ≤ s.den := by exact_mod_cast hkle
  have hcast₂ : (s.den:ℝ) < ((s.k:ℝ)+1)*s.lo := by exact_mod_cast hkl
  apply (Nat.floor_eq_iff (by positivity : 0 ≤ (1:ℝ)/r n)).2
  constructor
  · apply (le_div_iff₀ hpos).2
    have hl := mul_le_mul_of_nonneg_left hc.2 hk0
    apply (mul_le_mul_iff_right₀ hd).1
    nlinarith only [hcast₁,hl]
  · apply (div_lt_iff₀ hpos).2
    have hu := mul_le_mul_of_nonneg_left hc.1 (by positivity : 0 ≤ (s.k:ℝ)+1)
    apply (mul_lt_mul_iff_right₀ hd).1
    nlinarith only [hcast₂,hu]

private theorem q18 (s : Interval) (n : ℕ) (hg : q3 s) (hc : q14 s (r n)) :
    q14 s.next (r (n+1)) := by
  have hf := q17 s n hg hc
  obtain ⟨hlo,horder,hden,hk,hkle,hkl⟩ := hg
  have hh : s.k*s.lo ≤ s.den := (Nat.mul_le_mul_left _ horder).trans hkle
  have hkpos : (0:ℝ) < s.k := by exact_mod_cast hk
  have hdpos : (0:ℝ) < s.den := by exact_mod_cast hden
  change ((s.den-s.k*s.hi : ℕ):ℝ) ≤ (s.den*s.k : ℕ)*(1/(a n : ℝ)-r n) ∧
    (s.den*s.k : ℕ)*(1/(a n : ℝ)-r n) ≤ ((s.den-s.k*s.lo : ℕ):ℝ)
  rw [hf]
  push_cast [Nat.cast_sub hkle,Nat.cast_sub hh]
  have hcancel : (s.den:ℝ)*(s.k:ℝ)*(1/(s.k:ℝ)) = s.den := by field_simp
  simp only [mul_sub,hcancel]
  have h₁ := mul_le_mul_of_nonneg_left hc.1 hkpos.le
  have h₂ := mul_le_mul_of_nonneg_left hc.2 hkpos.le
  constructor <;> nlinarith only [h₁,h₂]


private theorem q19 (i n : ℕ) (s : Interval)
    (hg : q4 i s) (hc : q14 s (r n)) :
    a (n+i) ≤ 2^1474759 := by
  induction i generalizing n s with
  | zero =>
    obtain ⟨hl, _, hd, hp⟩ := hg
    have hr := q16 s n hl hd hc
    have hd' : (0 : ℝ) < s.den := by exact_mod_cast hd
    have hp' : (s.den : ℝ) ≤ (2 : ℝ)^1474759 * s.lo := by exact_mod_cast hp
    rw [Nat.add_zero]
    apply Nat.floor_le_of_le
    rw [Nat.cast_pow, Nat.cast_ofNat]
    apply (div_le_iff₀ hr).2
    apply (mul_le_mul_iff_right₀ hd').1
    have hmul := mul_le_mul_of_nonneg_left hc.1
      (show (0 : ℝ) ≤ 2^1474759 by positivity)
    rw [mul_one, ← mul_assoc, mul_comm (s.den : ℝ) ((2 : ℝ)^1474759), mul_assoc]
    exact hp'.trans hmul
  | succ i ih =>
    obtain ⟨hgood, hstep⟩ := hg
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      ih (n+1) s.next hstep (q18 s n hgood hc)

theorem q20 : a 20 ≤ 2^1474759 := by
  have top : q3 q2 ∧ q4 19 q2.next := q5
  have hc : q14 q2 (r 0) :=
    q15 _ 131072 (by decide) (q8 17 0) top.1.1
  simpa only [Nat.zero_add] using q19 20 0 q2 q5 hc

end A014015Checkpoint20

theorem OMA.solution : OMA.R_oeis_a014015_R1_H1_R1.H1 :=
  A014015Checkpoint20.q20
