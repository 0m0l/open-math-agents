import OMAReductions.R_arxiv_2604_14639_R1_H3_R1_H2_R1
import Mathlib

/-!
# Removing the square power from the odd-weight peak problem

For w = a+1, s = r+1 and a ≥ 3, the denominator growth is at least
w²(1-7/(10s)). When a(m-r) ≤ w(s-1/2) and s ≥ 3, the numerator
growth is strictly smaller. The tie congruence puts the right-hand
candidate in precisely this range.

Source for the peak problem: Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
Source for the tie obstruction: https://github.com/lefttosolve2/open-math-agents/pull/57991 (via LTS Wiki)
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R1

open Finset OMA.S_arxiv_2604_14639

private lemma row_identities (a : ℝ) (b : ℕ → ℕ → ℝ)
    (hb : ∀ n i, b n i = (n.choose i : ℝ) * a^i)
    (D C : ℕ → ℝ)
    (hD : ∀ n, D n = ∑ i ∈ range (n+1), b n i ^ 2)
    (hC : ∀ n, C n = ∑ i ∈ range n, b n i * b n (i+1)) :
    (∀ n, D (n+1) = (1+a^2)*D n + 2*a*C n) ∧
    (∀ n : ℕ, ((n:ℝ)+2)*C (n+1) = (n+1:ℝ)*(2*a*D n + (1+a^2)*C n)) := by
  have step (n i : ℕ) : b (n+1) (i+1) = a*b n i + b n (i+1) := by
    rw [hb, hb, hb, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
    ring
  have e0 (n : ℕ) : b n 0 = 1 := by simp [hb]
  have e1 (n : ℕ) : b n (n+1) = 0 := by simp [hb]
  have ch (n : ℕ) : ∑ i ∈ range (n+1), b n i * b n (i+1) = C n := by
    rw [sum_range_succ, e1, mul_zero, add_zero, hC]
  constructor
  · intro n
    have t : ∑ i ∈ range (n+1), b n (i+1)^2 = D n - 1 := by
      rw [hD, sum_range_succ, sum_range_succ' (fun i => b n i ^ 2), e1, e0]
      ring
    rw [hD (n+1), sum_range_succ', e0]
    have eq (i : ℕ) : b (n+1) (i+1)^2 =
        a^2 * b n i ^ 2 + 2*a*(b n i*b n (i+1)) + b n (i+1)^2 := by
      rw [step]
      ring
    simp_rw [eq]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ch, t, ← hD]
    ring
  · intro n
    have left : ∑ i ∈ range (n+1), b (n+1) i * b n i = D n + a * C n := by
      rw [sum_range_succ', hD, sum_range_succ', hC, e0, e0]
      have eq (i : ℕ) : b (n+1) (i+1) * b n (i+1) =
          b n (i+1)^2 + a * (b n i * b n (i+1)) := by rw [step]; ring
      simp_rw [eq]
      rw [sum_add_distrib, ← mul_sum]
      ring
    have right : ∑ i ∈ range (n+1), b (n+1) (i+1)*b n i = a * D n + C n := by
      have eq (i : ℕ) : b (n+1) (i+1)*b n i =
          a * b n i ^ 2 + b n i * b n (i+1) := by rw [step]; ring
      simp_rw [eq]
      rw [sum_add_distrib, ← mul_sum, ch, hD]
    have point (i : ℕ) (hi : i ∈ range (n+1)) :
        ((n:ℝ)+2)*(b (n+1) i * b (n+1) (i+1)) =
        ((n:ℝ)+1)*(a*(b (n+1) i*b n i) + b (n+1) (i+1)*b n i) := by
      have h : i ≤ n+1 := (mem_range.mp hi).le
      have p : ((i:ℝ)+1)*b (n+1) (i+1) = ((n:ℝ)+1)*a*b n i := by
        have e := congrArg (fun j : ℕ => (j : ℝ)) (Nat.add_one_mul_choose_eq n i)
        push_cast at e
        rw [hb, hb, pow_succ]
        linear_combination -(a^i*a)*e
      have q : ((n:ℝ)+1-i)*b (n+1) i = ((n:ℝ)+1)*b n i := by
        have e := congrArg (fun j : ℕ => (j : ℝ)) (Nat.choose_mul_succ_eq n i)
        simp only [Nat.cast_mul, Nat.cast_sub h, Nat.cast_add, Nat.cast_one] at e
        rw [hb, hb]
        linear_combination -(a^i)*e
      linear_combination b (n+1) i * p + b (n+1) (i+1) * q
    rw [hC (n+1), mul_sum, sum_congr rfl point, ← mul_sum, sum_add_distrib, ← mul_sum,
      left, right]
    ring

private lemma row_overlap (a : ℝ) (ha : 0 < a) (b : ℕ → ℕ → ℝ)
    (hb : ∀ n i, b n i = (n.choose i : ℝ) * a^i)
    (D C : ℕ → ℝ)
    (hD : ∀ n, D n = ∑ i ∈ range (n+1), b n i ^ 2)
    (hC : ∀ n, C n = ∑ i ∈ range n, b n i * b n (i+1)) (r : ℕ) (hr : 1 ≤ r) :
    a*r*D r ≤ (a^2+(r:ℝ)^2) * C r := by
  have bpos (i : ℕ) : 0 ≤ b r i := by rw [hb]; positivity
  have p (i : ℕ) (hi : i < r) :
      ((i:ℝ)+1)*b r (i+1) = ((r:ℝ)-i)*a*b r i := by
    have h := congrArg (fun j : ℕ => (j : ℝ)) (Nat.choose_succ_right_eq r i)
    simp only [Nat.cast_mul, Nat.cast_sub hi.le, Nat.cast_add, Nat.cast_one] at h
    rw [hb, hb, pow_succ]
    linear_combination a^i*a*h
  have first : a * (D r - b r r ^ 2) ≤ (r:ℝ) * C r := by
    rw [hD, sum_range_succ, add_sub_cancel_right, hC, mul_sum, mul_sum]
    apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    have hw : (i:ℝ)+1 ≤ r := by exact_mod_cast h
    have key : a*b r i ≤ (r:ℝ)*b r (i+1) := by
      calc
      _ ≤ ((r:ℝ)-i)*a*b r i := by
        nlinarith only [mul_nonneg (show 0 ≤ (r:ℝ)-i-1 by linarith) (mul_nonneg ha.le (bpos i))]
      _ = ((i:ℝ)+1)*b r (i+1) := (p i h).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hw (bpos _)
    nlinarith only [mul_le_mul_of_nonneg_left key (bpos i)]
  have last : (r:ℝ)*b r r ^ 2 ≤ a * C r := by
    have mem : r-1 ∈ range r := mem_range.mpr (by omega)
    have h := single_le_sum (f := fun i => b r i * b r (i+1))
      (fun i _ => mul_nonneg (bpos i) (bpos _)) mem
    rw [Nat.sub_add_cancel hr, ← hC] at h
    have z := p (r-1) (by omega)
    rw [Nat.sub_add_cancel hr, Nat.cast_sub hr, Nat.cast_one] at z
    nlinarith only [mul_le_mul_of_nonneg_left h ha.le, congrArg (fun q => q*b r r) z]
  nlinarith only [mul_le_mul_of_nonneg_left first (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_left last ha.le]

private lemma low_region (a r : ℝ) (hr : 1 ≤ r) (h : 8*r ≤ 5*a) :
    0 ≤ 7*(a+1)^2*(a^2+r^2)-20*a*(r+1)*(a^2-a*r+r^2) := by
  let d := 5*a-8*r
  let x := r-1
  have hd : 0 ≤ d := sub_nonneg.mpr h
  have hx : 0 ≤ x := sub_nonneg.mpr hr
  have e : 7*(a+1)^2*(a^2+r^2)-20*a*(r+1)*(a^2-a*r+r^2) =
      (7*d^4+(124*x+94)*d^3+(963*x^2+1706*x+918)*d^2+
      (3436*x^3+11798*x^2+16088*x+7726)*d+
      672*x^4+13328*x^3+51527*x^2+65758*x+26887)/625 := by
    dsimp [x, d]
    ring
  rw [e]
  positivity

private lemma low_growth (a r D C : ℝ) (ha : 2 ≤ a) (hr : 1 ≤ r) (h : 8*r ≤ 5*a)
    (hD : 0 ≤ D) (hC : a*r*D ≤ (a^2+r^2)*C) :
    (10*(r+1)-7)*(a+1)^2*D ≤ 10*(r+1)*((1+a^2)*D + 2*a*C) := by
  apply le_of_mul_le_mul_left _ (show 0 < a^2+r^2 by positivity)
  have k := mul_nonneg (low_region a r hr h) hD
  have t := mul_le_mul_of_nonneg_left hC (show 0 ≤ 20*a*(r+1) by positivity)
  linarith only [k,t]

private lemma high_growth (a r D C E : ℝ) (ha : 2 ≤ a) (hr : 1 ≤ r) (h : 5*a ≤ 8*r)
    (hD : 0 ≤ D)
    (recEq : (r+1)*E = (2*r+1)*(1+a^2)*D-r*(a^2-1)^2*C)
    (ih : (10*r-7)*(a+1)^2*C ≤ 10*r*D) :
    (10*(r+1)-7)*(a+1)^2*D ≤ 10*(r+1)*E := by
  have k : 0 ≤ 80*a*r - 49*a^2+42*a-49 := by
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 10*a by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 10*r-7 by linarith)
  have p := mul_nonneg k hD
  have t := mul_le_mul_of_nonneg_left ih (show 0 ≤ 10*r*(a-1)^2 by positivity)
  have eq := congrArg (fun z => 10*(10*r-7)*z) recEq
  linarith only [p,t,eq]

private lemma denominator_growth (a : ℝ) (ha : 2 ≤ a) (r : ℕ) :
    (10*((r:ℝ)+1)-7)*(a+1)^2*(∑ i ∈ range (r+1), ((r.choose i:ℝ)*a^i)^2) ≤
      10*((r:ℝ)+1)*(∑ i ∈ range (r+1+1), (((r+1).choose i:ℝ)*a^i)^2) := by
  let b := fun n i : ℕ => (n.choose i:ℝ) * a^i
  let D := fun n : ℕ => ∑ i ∈ range (n+1), b n i ^ 2
  let C := fun n : ℕ => ∑ i ∈ range n, b n i * b n (i+1)
  obtain ⟨p, q⟩ := row_identities a b (fun _ _ => rfl) D C (fun _ => rfl) (fun _ => rfl)
  have hD (n : ℕ) : 0 ≤ D n := sum_nonneg fun _ _ => sq_nonneg _
  change (10*((r:ℝ)+1)-7)*(a+1)^2*D r ≤ 10*((r:ℝ)+1)*D (r+1)
  induction r with
  | zero =>
    have hd : D 0 = 1 := by simp [D, b]
    have hc : C 0 = 0 := by simp [C]
    rw [p, hd, hc, Nat.cast_zero]
    nlinarith [sq_nonneg (a-1)]
  | succ n ih =>
    let r := n+1
    have hr : (1:ℝ) ≤ r := by simp [r]
    change (10*((r:ℝ)+1)-7)*(a+1)^2*D r ≤ 10*((r:ℝ)+1)*D (r+1)
    rcases le_total (8*(r:ℝ)) (5*a) with hlo | hhi
    · rw [p r]
      apply low_growth a r (D r) (C r) ha hr hlo (hD r)
      exact row_overlap a (by linarith) b (fun _ _ => rfl) D C (fun _ => rfl)
        (fun _ => rfl) r (by omega)
    · have recEq : ((r:ℝ)+1)*D (r+1) =
          (2*(r:ℝ)+1)*(1+a^2)*D r - (r:ℝ)*(a^2-1)^2*D n := by
        dsimp [r]
        push_cast
        rw [p (n+1), p n]
        linear_combination 2*a*q n
      apply high_growth a r (D r) (D n) (D (r+1)) ha hr hhi (hD r) recEq
      simpa only [r, Nat.cast_add, Nat.cast_one] using ih

private lemma square_slack (s k u v : ℝ) (hs : 0 ≤ s) (hk : 0 ≤ k)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : (s-k-1)*u ≤ (s+k+1/2)*v) :
    s*(u^2-v^2) ≤ (4*k+3)*u^2 := by
  rcases le_total v u with h1 | h1
  · have e : s*(u-v) ≤ (2*k+3/2)*u := by
      nlinarith only [h, mul_le_mul_of_nonneg_left h1 (show 0 ≤ k+1/2 by positivity)]
    have p := mul_le_mul_of_nonneg_right e (show 0 ≤ u+v by positivity)
    have q := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2*k+3/2)*u by positivity)
    linarith only [p,q]
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hs
      (sub_nonpos.mpr (pow_le_pow_left₀ hu h1 2))) (by positivity)

private lemma tail_update (s k w X Y S : ℝ) (hs : 3 ≤ s) (hk : 0 ≤ k)
    (hks : k+1 < s) (hw : 4 ≤ w) (hx : 0 ≤ X)
    (h : s*(X-w^2*Y) ≤ (4*k+3)*X)
    (ih : w^2*(225*s-(60*(k+1)+49))*Y ≤ 225*s*(w^2-1)*S) :
    w^2*(225*s-(60*k+49))*X ≤ 225*s*(w^2-1)*(S+X) := by
  have h1 := mul_le_mul_of_nonneg_left h
    (show 0 ≤ 225*s-(60*(k+1)+49) by linarith)
  have h2 : 0 ≤ (60*(k+1)+49)*(4*k+3)*X := by positivity
  have h3 : 0 ≤ s*(w^2-16)*(60*k+49)*X := by
    have : 0 ≤ w^2-16 := by nlinarith
    positivity
  have h4 := mul_le_mul_of_nonneg_left ih (show 0 ≤ s by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < s by positivity)
  linarith only [h1,h2,h3,h4]

private lemma tail_finish (s w X Y S : ℝ) (hs : 3 ≤ s) (hw : 4 ≤ w)
    (hx : 0 < X)
    (h : 4*s^2*Y ≤ w^2*(2*s-1)^2*X)
    (ih : w^2*(225*s-49)*X ≤ 225*s*(w^2-1)*S) :
    10*s*(S+Y) < (10*s-7)*w^2*S := by
  have coeff : 0 < 4*(10*s*(w^2-1)-7*w^2)*(225*s-49)-2250*(w^2-1)*(2*s-1)^2 := by
    let x := s-3
    let y := w-4
    have hx0 : 0 ≤ x := sub_nonneg.mpr hs
    have hy0 : 0 ≤ y := sub_nonneg.mpr hw
    have e : 4*(10*s*(w^2-1)-7*w^2)*(225*s-49)-2250*(w^2-1)*(2*s-1)^2 =
        740*x*y^2+5920*x*y+4800*x+1342*y^2+10736*y+2602 := by
      dsimp [x,y]
      ring
    rw [e]
    positivity
  have hw1 : 0 < w^2-1 := by nlinarith
  have hp : 0 < 10*s*(w^2-1)-7*w^2 := by
    nlinarith only [hw1, hw, sq_nonneg (w-4), mul_nonneg (sub_nonneg.mpr hs) hw1.le]
  have p := mul_pos coeff (show 0 < w^2*X by positivity)
  have q := mul_le_mul_of_nonneg_left ih (show 0 ≤ 4*(10*s*(w^2-1)-7*w^2) by positivity)
  have t := mul_le_mul_of_nonneg_left h (show 0 ≤ 2250*(w^2-1) by positivity)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 900*s*(w^2-1) by positivity)
  linarith only [p,q,t]

private lemma numerator_growth (m r : ℕ) (a : ℝ) (ha : 3 ≤ a) (hr : 2 ≤ r) (hm : r ≤ m)
    (hcut : a*((m:ℝ)-r) ≤ (a+1)*((r:ℝ)+1/2)) :
    10*((r:ℝ)+1)*(∑ i ∈ range (r+1+1), ((m.choose i:ℝ)*a^i)^2) <
      (10*((r:ℝ)+1)-7)*(a+1)^2*(∑ i ∈ range (r+1), ((m.choose i:ℝ)*a^i)^2) := by
  let s := (r:ℝ)+1
  let w := a+1
  let b := fun i : ℕ => (m.choose i : ℝ)*a^i
  let N := fun i : ℕ => ∑ j ∈ range (i+1), b j^2
  have hs : 3 ≤ s := by
    have : (2:ℝ) ≤ r := by exact_mod_cast hr
    dsimp [s]
    linarith
  have hw : 4 ≤ w := by dsimp [w]; linarith
  have bp (i : ℕ) : 0 ≤ b i := by dsimp [b]; positivity
  have p (i : ℕ) (hi : i ≤ r) :
      ((i:ℝ)+1)*b (i+1) = a*((m:ℝ)-i)*b i := by
    have e := congrArg (fun t : ℕ => (t:ℝ)) (Nat.choose_succ_right_eq m i)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (hi.trans hm)] at e
    dsimp [b]
    rw [pow_succ]
    linear_combination a*a^i*e
  have tail (i : ℕ) (hi : i ≤ r) :
      w^2*(225*s-(60*((r:ℝ)-i)+49))*b i^2 ≤ 225*s*(w^2-1)*N i := by
    induction i with
    | zero =>
      have hb : b 0 = 1 := by simp [b]
      have hn : N 0 = 1 := by simp [N, hb]
      rw [hb, hn, Nat.cast_zero]
      have hs' : (r:ℝ) ≥ 2 := by exact_mod_cast hr
      dsimp [s]
      nlinarith only [mul_nonneg (show 0 ≤ w^2-16 by nlinarith)
        (show 0 ≤ 60*(r:ℝ)+49 by positivity), hs']
    | succ i ih =>
      have hi' : (i:ℝ)+1 ≤ r := by exact_mod_cast hi
      let k := (r:ℝ)-((i:ℝ)+1)
      have hk : 0 ≤ k := sub_nonneg.mpr hi'
      have hks : k+1 < s := by dsimp [k,s]; linarith [Nat.cast_nonneg (α := ℝ) i]
      have key : (s-k-1)*b (i+1) ≤ (s+k+1/2)*(w*b i) := by
        have eq : s-k-1 = (i:ℝ)+1 := by dsimp [s,k]; ring
        rw [eq, p i (by omega), ← mul_assoc (s+k+1/2) w (b i)]
        apply mul_le_mul_of_nonneg_right _ (bp i)
        dsimp [s,k,w]
        linarith only [hcut,hi']
      have h := square_slack s k (b (i+1)) (w*b i) (by linarith)
        hk (bp _) (mul_nonneg (by linarith) (bp _)) key
      rw [mul_pow w (b i)] at h
      have step : N (i+1) = N i + b (i+1)^2 := sum_range_succ _ _
      rw [step, Nat.cast_add, Nat.cast_one]
      apply tail_update s k w _ _ _ hs hk hks hw (sq_nonneg _) h
      rw [show k+1 = (r:ℝ)-i by dsimp [k]; ring]
      exact ih (by omega)
  have final : 4*s^2*b (r+1)^2 ≤ w^2*(2*s-1)^2*b r^2 := by
    have h : 2*s*b (r+1) ≤ w*(2*s-1)*b r := by
      rw [mul_assoc, show s*b (r+1) = _ from p r le_rfl, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (bp r)
      dsimp [w,s]
      linarith only [hcut]
    have h2 := pow_le_pow_left₀ (mul_nonneg (by positivity) (bp _)) h 2
    linarith only [h2]
  have hbr : 0 < b r := by
    have hx := Nat.choose_pos hm
    dsimp [b]
    positivity
  have h := tail r le_rfl
  rw [sub_self, mul_zero, zero_add] at h
  rw [sum_range_succ]
  exact tail_finish s w _ _ (N r) hs hw (sq_pos_of_pos hbr) final h

private lemma weighted_pos (a : ℝ) (n r : ℕ) :
    0 < ∑ i ∈ range (r+1), ((n.choose i:ℝ)*a^i)^2 := by
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨0,mem_range.mpr (by omega), by simp⟩

/-- A square-power tie congruence fixes the side of the half-step
cut. This argument also applies at the left boundary when the
elementary ascent test has failed. -/
theorem square_descent (m r a : ℕ) (ha : 3 ≤ a) (hr : 2 ≤ r) (hm : r ≤ m)
    (hbelow : a*m < (r+1)*(a+1) + a*r)
    (hf : (a:ℤ)^2 ∣ ((r:ℤ)+1)^2-(r:ℤ)^2) :
    x m 2 a (r+1) < x m 2 a r := by
  have hd : (a:ℤ) ∣ 2*((r+1:ℤ)*(a+1)+a*r-a*m)-1 := by
    obtain ⟨k, hk⟩ := hf
    refine ⟨a*k + 4*r+2-2*m, ?_⟩
    linear_combination hk
  have hbelow' : (a:ℤ)*m < (r+1:ℤ)*(a+1) + a*r := by exact_mod_cast hbelow
  have hle := Int.le_of_dvd (by omega : 0 < 2*((r+1:ℤ)*(a+1)+a*r-a*m)-1) hd
  have hle' : (a:ℝ) ≤ 2*((r+1:ℝ)*(a+1)+a*r-a*m)-1 := by exact_mod_cast hle
  have ha' : (3:ℝ) ≤ a := by exact_mod_cast ha
  have hcut : (a:ℝ)*((m:ℝ)-r) ≤ ((a:ℝ)+1)*((r:ℝ)+1/2) := by linarith only [hle']
  have hN := numerator_growth m r a ha' hr hm hcut
  have hD := denominator_growth a (by linarith) r
  unfold x
  apply (div_lt_div_iff₀ (weighted_pos a (r+1) (r+1)) (weighted_pos a r r)).mpr
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 10*((r:ℝ)+1) by positivity)
  have h1 := mul_lt_mul_of_pos_right hN (weighted_pos a r r)
  have h2 := mul_le_mul_of_nonneg_left hD (weighted_pos a m r).le
  linarith only [h1,h2]

/-- Odd powers greater than one. -/
def H1 : Prop := ∀ l a m r : ℕ, 3 ≤ l → Odd l → 3 ≤ a → Odd a → 2 ≤ m →
  l < m^3*(m+1) → a*(m%2+1) < m/2 → 2 ≤ r → 2*r+2 ≤ m →
  (a*m+a+2)/(2*a+1) = r →
  (a : ℤ)^l ∣ ((r:ℤ)+1)^l-(r:ℤ)^l →
  (((a:ℤ)^l)^2 ∣ ((r:ℤ)+1)^l-(r:ℤ)^l +
    (a:ℤ)^l*(((r+1).choose 2:ℤ)^l-(r.choose 2:ℤ)^l)) →
  (∀ p e : ℕ, p.Prime → Odd p → 0 < e → p^e ∣ a →
    let d := Nat.gcd l (p-1)
    2 ≤ d ∧ p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d) →
  (3 ∣ a → padicValNat 3 (2*r+1)+padicValNat 3 l = l*padicValNat 3 a) →
  x m l (a:ℝ) (r-1) ≤ x m l (a:ℝ) r →
  x m l (a:ℝ) r ≠ x m l (a:ℝ) (r+1)

/-- Even powers strictly above the square. -/
def H2 : Prop := ∀ l a m r : ℕ, 4 ≤ l → Even l → 3 ≤ a → Odd a → 2 ≤ m →
  l < m^3*(m+1) → a*(m%2+1) < m/2 → 2 ≤ r → 2*r+2 ≤ m →
  (a*m+a+2)/(2*a+1) = r →
  (a : ℤ)^l ∣ ((r:ℤ)+1)^l-(r:ℤ)^l →
  (((a:ℤ)^l)^2 ∣ ((r:ℤ)+1)^l-(r:ℤ)^l +
    (a:ℤ)^l*(((r+1).choose 2:ℤ)^l-(r.choose 2:ℤ)^l)) →
  (∀ p e : ℕ, p.Prime → Odd p → 0 < e → p^e ∣ a →
    let d := Nat.gcd l (p-1)
    2 ≤ d ∧ p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d) →
  (3 ∣ a → padicValNat 3 (2*r+1)+padicValNat 3 l = l*padicValNat 3 a) →
  x m l (a:ℝ) (r-1) ≤ x m l (a:ℝ) r →
  x m l (a:ℝ) r ≠ x m l (a:ℝ) (r+1)

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 l a m r hl ha hoa hm hb hw hr hmr hloc hf hs hp h3 hprev
  rcases lt_or_ge l 3 with hlow | hhigh
  · rcases show l = 1 ∨ l = 2 by omega with rfl | rfl
    · have hz : (a:ℤ) ∣ 1 := by simpa using hf
      have hle := Int.le_of_dvd (by decide : (0:ℤ) < 1) hz
      omega
    · have hchi := Nat.lt_mul_div_succ (a*m+a+2) (by omega : 0 < 2*a+1)
      rw [hloc] at hchi
      have hbelow : a*m < (r+1)*(a+1)+a*r := by nlinarith
      exact (square_descent m r a ha hr (by omega) hbelow hf).ne.symm
  rcases Nat.even_or_odd l with he | ho
  · have hl4 : 4 ≤ l := by
      have := Nat.even_iff.mp he
      omega
    exact h2 l a m r hl4 he ha hoa hm hb hw hr hmr hloc hf hs hp h3 hprev
  · exact h1 l a m r hhigh ho ha hoa hm hb hw hr hmr hloc hf hs hp h3 hprev

end OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1_H2_R1
