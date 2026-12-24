import OMAReductions.R_oeis_a047802_R1_H2_R1_H3_R1
import Mathlib

/-!
# A two-percent prime interval by weighted factorials

Credit: @lastguru-net. This proves the tail of @MBimrose's reduction.
The interval also follows from estimates of Dusart. We give an elementary proof.

For y = x/m count multiples of d in (y, 51y/50] with signed weights b_d.
The weighted sum against the von Mangoldt function equals a combination of
log factorial ratios. The coefficients cancel the leading x log x term and
leave more than 190 x even after the elementary factorial estimates.
If there is no prime in the requested interval, prime powers above x and a
checked step-function majorant below x give at most 190 x. The finite data
were found by linear programming. Only the exact certificate is used.
-/

namespace Gap

structure Coeff where
  d : ℕ
  p : ℕ
  m : ℕ

structure Cut where
  t : ℕ
  h : ℕ

def Coeff.a (c : Coeff) : ℤ := (c.p : ℤ) - c.m
def Coeff.b (c : Coeff) : ℤ := c.d * c.a

def F (A : List Coeff) (k r : ℕ) : ℤ :=
  (A.map fun c => c.b * ((↑(r/c.d) : ℤ) - ↑(k/c.d))).sum

def E (T : List Cut) (k : ℕ) : ℕ :=
  (T.map fun z => if z.t ≤ k then z.h else 0).sum

structure Certificate (A : List Coeff) (T : List Cut) : Prop where
  bounds : ∀ c ∈ A, 1 ≤ c.d ∧ c.d ≤ 600
  total : (A.map Coeff.a).sum = 0
  weight : (A.map (fun c => c.b.natAbs)).sum ≤ 3000000
  prod : 2^14000 * (A.map fun c => c.d ^ c.p).prod ≤ (A.map fun c => c.d ^ c.m).prod
  near : F A 0 1 = 9998
  cut : ∀ z ∈ T, 1 ≤ z.t ∧ z.t ≤ 260000
  mass : (T.map fun z => (z.h : ℝ) / z.t).sum ≤ 130
  envelope : ∀ k r : ℕ, 1 ≤ k → (r = 51*k/50 ∨ r = 51*k/50 + 1) → F A k r ≤ (E T k : ℤ)

end Gap

namespace Gap
open Real

private theorem log_root_lemma {y a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b)
    (hl : Real.log a ≤ b) (hy : a ^ 2 ≤ y) :
    Real.log y ≤ 2 * b / a * √y := by
  have hy0 : 0 < y := (sq_pos_of_pos ha).trans_le hy
  have hs : a ≤ √y := (Real.le_sqrt ha.le hy0.le).mpr hy
  have h := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr hy0) ha)
  rw [Real.log_div (Real.sqrt_pos.mpr hy0).ne' ha.ne', Real.log_sqrt hy0.le] at h
  have hr : 1 ≤ √y / a := (one_le_div ha).mpr hs
  rw [show 2*b/a*√y = 2*b*(√y/a) by ring]
  nlinarith only [h,hl,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hr)]

theorem psi_bound {x : ℝ} (hx : 30000000 ≤ x) : Chebyshev.psi x ≤ 1.42 * x := by
  have h0 : 0 ≤ x := by linarith
  have hl : Real.log ((2:ℝ)^12) ≤ 9 := by
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have h := log_root_lemma (by positivity) (by norm_num) hl
    (show ((2:ℝ)^12)^2 ≤ x by linarith)
  have hl4 : Real.log 4 ≤ 1.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  refine (Chebyshev.psi_le (show 1 ≤ x by linarith)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hl4 h0, h0,
    mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg x),Real.sq_sqrt h0]

private theorem log_51 {x : ℝ} (hx : 10^13 ≤ x) :
    Real.log (51*x/50) ≤ (28 / (2:ℝ)^20) * √(51*x/50) := by
  have hl : Real.log ((2:ℝ)^20) ≤ 14 := by
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  simpa only [show (2:ℝ) * 14 = 28 by norm_num] using
    log_root_lemma (by positivity) (by norm_num) hl
      (show ((2:ℝ)^20)^2 ≤ 51*x/50 by linarith)

theorem psi_tail {x : ℝ} (hx : 10^13 ≤ x) :
    Chebyshev.psi (51 * x / 50) - Chebyshev.theta (51 * x / 50) ≤ x / 10000 := by
  have h0 : 0 ≤ 51*x/50 := by linarith
  refine (Chebyshev.psi_sub_theta_le (show 1 ≤ 51*x/50 by linarith)).trans ?_
  linarith only [h0,mul_le_mul_of_nonneg_left (log_51 hx) (Real.sqrt_nonneg (51*x/50)),
    Real.sq_sqrt h0]

theorem logScale {x : ℝ} (hx : 10^13 ≤ x) :
    1 + Real.log (51 * x / 50) ≤ x / 10000000000 := by
  have h0 : 0 ≤ 51*x/50 := by linarith
  have hs : 1000000 ≤ √(51*x/50) :=
    (Real.le_sqrt (by norm_num) h0).mpr (by linarith)
  have hr := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (51*x/50))
  linarith only [hx,log_51 hx,hr,Real.sq_sqrt h0]

end Gap

namespace Gap

/-- A tangent bound for the logarithm with the denominator cleared. -/
lemma stir_log_ratio {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u * (Real.log v - Real.log u) ≤ v - u := by
  rw [← Real.log_div hv.ne' hu.ne']
  calc
    _ ≤ u * (v / u - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hv hu)) hu.le
    _ = v - u := by rw [mul_sub, mul_div_cancel₀ _ hu.ne', mul_one]

/-- Bracket log(n!) by consecutive rectangles for the integral of log. -/
lemma stir_nat {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ Real.log (Nat.factorial n) ∧
    Real.log (Nat.factorial n) ≤ (n : ℝ) * Real.log n - n + 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    have hq : (0 : ℝ) < n + 1 := by positivity
    have hf : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.log_mul hq.ne' hf.ne']
    constructor
    · linarith only [ih.1, stir_log_ratio hp hq]
    · linarith only [ih.2, stir_log_ratio hq hp]

/-- The error from replacing the factorial argument by its floor is at most log x. -/
theorem stir {x : ℝ} (hx : 1 ≤ x) :
    |Real.log (Nat.factorial ⌊x⌋₊) - (x * Real.log x - x)| ≤ 3 * (1 + Real.log x) := by
  have hp : 0 < x := by linarith
  have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hn' : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hn
  have hq : (0 : ℝ) < ⌊x⌋₊ := by linarith
  have hle := Nat.floor_le hp.le
  have ht := Nat.lt_floor_add_one x
  have hlog := Real.log_nonneg hx
  have hlog' := Real.log_le_log hq hle
  obtain ⟨hl, hu⟩ := stir_nat hn
  apply abs_le.mpr
  constructor
  · have hsmall := mul_le_mul_of_nonneg_right (show x - (⌊x⌋₊ : ℝ) ≤ 1 by linarith) hlog
    linarith only [hl, stir_log_ratio hq hp, hsmall, hlog]
  · have hbig := mul_le_mul_of_nonneg_right hle (Real.log_nonneg hn')
    linarith only [hu, stir_log_ratio hp hq, hbig, hlog', hlog]

end Gap

namespace Gap

theorem von (n N : ℕ) (h : n ≤ N) :
    Real.log (Nat.factorial n) =
      ∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt m * ((n / m : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : (n + 1).divisors = (Finset.Icc 1 N).filter (· ∣ n + 1) := by
      ext m
      rw [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hm
        have hmd := Nat.dvd_of_mem_divisors hm
        exact ⟨⟨Nat.pos_of_mem_divisors hm, (Nat.le_of_dvd (Nat.succ_pos n) hmd).trans h⟩, hmd⟩
      · exact fun hm => Nat.mem_divisors.mpr ⟨hm.2, Nat.succ_ne_zero n⟩
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne'),
      ih (Nat.le_of_succ_le h), ← ArithmeticFunction.vonMangoldt_sum, hd, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m ∣ n + 1
    · rw [if_pos hm, Nat.succ_div_of_dvd hm, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm]
    · rw [if_neg hm, zero_add, Nat.succ_div_of_not_dvd hm]

end Gap

namespace Gap
open Real

private noncomputable def Lfact (A : List Coeff) (x : ℕ) : ℝ :=
  (A.map fun c => (c.b : ℝ) * log (Nat.factorial (x / c.d))).sum

private theorem to_Lfact (A : List Coeff) (x y : ℕ) (h : x ≤ y) :
    (∑ m ∈ Finset.Icc 1 y, ArithmeticFunction.vonMangoldt m *
      (F A (x/m) (y/m) : ℝ)) = Lfact A y - Lfact A x := by
  induction A with
  | nil => simp [F, Lfact]
  | cons c A ih =>
    simp only [F, Lfact, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul,
      Int.cast_sub, Int.cast_natCast, mul_add, Finset.sum_add_distrib] at *
    rw [ih, von (y / c.d) y (Nat.div_le_self _ _),
      von (x / c.d) y ((Nat.div_le_self _ _).trans h)]
    rw [← sub_add_sub_comm, add_left_inj, ← mul_sub, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Nat.div_right_comm y m c.d, Nat.div_right_comm x m c.d]
    ring

private theorem prod_pos (A : List Coeff) (g : Coeff → ℕ)
    (h : ∀ c ∈ A, 1 ≤ c.d ∧ c.d ≤ 600) :
    (0 : ℝ) < ((A.map fun c => c.d ^ g c).prod : ℕ) := by
  induction A with
  | nil => simp
  | cons c A ih =>
    simp only [List.forall_mem_cons] at h
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_pow]
    exact mul_pos (pow_pos (by exact_mod_cast h.1.1) _) (ih h.2)

private theorem scale_one (x : ℝ) (hx : 600 ≤ x) (c : Coeff)
    (hc : 1 ≤ c.d ∧ c.d ≤ 600) :
    |(c.b : ℝ) * log (Nat.factorial (⌊x⌋₊ / c.d)) -
      (c.a * (x * log x - x) + ((c.m : ℝ) * log c.d - (c.p : ℝ) * log c.d) * x)| ≤
        (c.b.natAbs : ℝ) * (3 * (1 + log x)) := by
  have hd : (1 : ℝ) ≤ c.d := by exact_mod_cast hc.1
  have hp : (0 : ℝ) < c.d := by linarith
  have hu : (c.d : ℝ) ≤ 600 := by exact_mod_cast hc.2
  have hx0 : 0 < x := by linarith
  have hq : 1 ≤ x / c.d := (one_le_div hp).mpr (hu.trans hx)
  have he := stir hq
  rw [Nat.floor_div_natCast] at he
  have he' : |log (Nat.factorial (⌊x⌋₊ / c.d)) - (x / c.d * log (x / c.d) - x / c.d)| ≤
      3 * (1 + log x) := he.trans (by
        have := log_le_log (div_pos hx0 hp) (div_le_self hx0.le hd)
        linarith)
  have eq : c.a * (x * log x - x) + ((c.m : ℝ) * log c.d - (c.p : ℝ) * log c.d) * x =
      (c.b : ℝ) * (x / c.d * log (x / c.d) - x / c.d) := by
    rw [log_div hx0.ne' hp.ne']
    simp only [Coeff.b, Coeff.a, Int.cast_mul, Int.cast_natCast, Int.cast_sub]
    field_simp
    ring
  rw [eq, ← mul_sub, abs_mul, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact mul_le_mul_of_nonneg_left he' (by positivity)

private theorem scale_all (x : ℝ) (hx : 600 ≤ x) (A : List Coeff)
    (h : ∀ c ∈ A, 1 ≤ c.d ∧ c.d ≤ 600) :
    |Lfact A ⌊x⌋₊ - (((A.map Coeff.a).sum : ℝ) * (x * log x - x) +
        (log ((A.map fun c => c.d ^ c.m).prod : ℕ) -
         log ((A.map fun c => c.d ^ c.p).prod : ℕ)) * x)| ≤
      (((A.map fun c => c.b.natAbs).sum : ℕ) : ℝ) * (3 * (1 + log x)) := by
  induction A with
  | nil => simp [Lfact]
  | cons c A ih =>
    simp only [List.forall_mem_cons] at h
    have hc : (0 : ℝ) < c.d := by exact_mod_cast h.1.1
    have hm := prod_pos A Coeff.m h.2
    have hp := prod_pos A Coeff.p h.2
    have e := (abs_add_le _ _).trans (add_le_add (scale_one x hx c h.1) (ih h.2))
    simp only [Lfact, List.map_cons, List.sum_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_add, Int.cast_add] at e ⊢
    rw [log_mul (pow_pos hc _).ne' hm.ne', log_mul (pow_pos hc _).ne' hp.ne',
      log_pow, log_pow, add_mul, add_mul]
    convert e using 1
    congr 1
    ring_nf

private theorem scale_cert (A : List Coeff) (T : List Cut) (cert : Certificate A T)
    (x : ℝ) (hx : 10^13 ≤ x) (y : ℝ) (hy : x ≤ y) (hy' : y ≤ 51 * x / 50) :
    |Lfact A ⌊y⌋₊ - (log ((A.map fun c => c.d ^ c.m).prod : ℕ) -
         log ((A.map fun c => c.d ^ c.p).prod : ℕ)) * y| ≤ x := by
  have he := scale_all y (by linarith) A cert.bounds
  rw [cert.total, Int.cast_zero, zero_mul, zero_add] at he
  have hw : (((A.map fun c => c.b.natAbs).sum : ℕ) : ℝ) ≤ 3000000 := by
    exact_mod_cast cert.weight
  have hlog := log_le_log (by linarith : 0 < y) hy'
  apply he.trans
  calc
    _ ≤ 3000000 * (3 * (x / 10000000000)) :=
      mul_le_mul hw (by linarith [logScale hx]) (by
        have := log_nonneg (by linarith : 1 ≤ y)
        linarith) (by norm_num)
    _ ≤ x := by linarith

theorem lower (x : ℕ) (hx : 10^13 ≤ x) (A : List Coeff) (T : List Cut)
    (cert : Certificate A T) :
    190 * (x : ℝ) < ∑ m ∈ Finset.Icc 1 (51*x/50), ArithmeticFunction.vonMangoldt m *
      (F A (x/m) ((51*x/50)/m) : ℝ) := by
  rw [to_Lfact A x _ (by omega)]
  have he : (10 : ℝ)^13 ≤ x := by exact_mod_cast hx
  have ha := (abs_le.mp (scale_cert A T cert x he x le_rfl (by linarith))).2
  have hb := (abs_le.mp (scale_cert A T cert x he (51*x/50) (by linarith) le_rfl)).1
  rw [Nat.floor_natCast] at ha
  have hf : ⌊(51 : ℝ)*x/50⌋₊ = 51*x/50 := by
    simpa using Nat.floor_div_eq_div (K := ℝ) (51*x) 50
  rw [hf] at hb
  have hp := prod_pos A Coeff.p cert.bounds
  have hprod : (2 : ℝ)^14000 * ((A.map fun c => c.d ^ c.p).prod : ℕ) ≤
      ((A.map fun c => c.d ^ c.m).prod : ℕ) := by exact_mod_cast cert.prod
  have hl := log_le_log (mul_pos (pow_pos (by norm_num) _) hp) hprod
  rw [log_mul (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne' hp.ne', log_pow] at hl
  have hlog : 9650 < log ((A.map fun c => c.d ^ c.m).prod : ℕ) -
      log ((A.map fun c => c.d ^ c.p).prod : ℕ) := by
    norm_num only [Nat.cast_ofNat] at hl
    linarith only [hl, log_two_gt_d9]
  have h0 : (0 : ℝ) < x := by linarith
  linarith only [ha, hb, mul_lt_mul_of_pos_right hlog h0, h0]

end Gap

namespace Gap

open Finset Chebyshev ArithmeticFunction

private theorem scale_floor (x m : ℕ) (hm : 0 < m) :
    51*x/50/m = 51*(x/m)/50 ∨ 51*x/50/m = 51*(x/m)/50 + 1 := by
  have h₁ : 51 * (x / m) ≤ 51 * x / m := by
    rw [Nat.le_div_iff_mul_le hm, mul_assoc]
    exact Nat.mul_le_mul_left 51 (Nat.div_mul_le_self x m)
  have h₂ : 51 * x / m < 51 * (x / m) + 51 := by
    rw [Nat.div_lt_iff_lt_mul hm, add_mul, mul_assoc]
    simpa [mul_add] using Nat.mul_lt_mul_of_pos_left
      (Nat.lt_div_mul_add (a := x) hm) (by decide : 0 < 51)
  rw [Nat.div_div_eq_div_mul, mul_comm 50 m, ← Nat.div_div_eq_div_mul]
  omega

private theorem cut_sum (x : ℕ) (z : Cut) (hz : 1 ≤ z.t) :
    (∑ m ∈ Icc 1 (51*x/50), vonMangoldt m *
      ((if z.t ≤ x/m then z.h else 0 : ℕ) : ℝ)) = z.h * psi (x / (z.t : ℝ)) := by
  have hf : {m ∈ Icc 1 (51*x/50) | z.t ≤ x/m} = Icc 1 (x/z.t) := by
    ext m
    simp only [mem_filter, mem_Icc]
    by_cases hm : 0 < m
    · rw [Nat.le_div_iff_mul_le hm, mul_comm z.t m, ← Nat.le_div_iff_mul_le hz]
      have := Nat.div_le_self x z.t
      omega
    · omega
  unfold psi
  rw [Nat.floor_div_natCast, Nat.floor_natCast, ← Icc_add_one_left_eq_Ioc, zero_add,
    ← hf, mul_comm (z.h : ℝ), Finset.sum_mul, Finset.sum_filter]
  simp only [Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero]

private theorem envelope_sum
    (x : ℕ) (hx : 10^13 ≤ x) (T : List Cut)
    (cut : ∀ z ∈ T, 1 ≤ z.t ∧ z.t ≤ 260000) :
    (∑ m ∈ Icc 1 (51*x/50), vonMangoldt m * (E T (x/m) : ℝ)) ≤
      1.42 * x * (T.map fun z => (z.h : ℝ) / z.t).sum := by
  induction T with
  | nil => simp [E]
  | cons z T ih =>
    obtain ⟨hl,hu⟩ := cut z (by simp)
    have ht : 0 < (z.t : ℝ) := by exact_mod_cast hl
    have hu' : (z.t : ℝ) ≤ 260000 := by exact_mod_cast hu
    have hx' : (10:ℝ)^13 ≤ x := by exact_mod_cast hx
    have hψ := psi_bound (x := (x : ℝ)/z.t) (by
      rw [le_div_iff₀ ht]
      linarith)
    simp only [E, List.map_cons, List.sum_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib]
    apply add_le_add _ (ih (fun u hu => cut u (by simp [hu])))
    rw [cut_sum x z hl]
    refine (mul_le_mul_of_nonneg_left hψ (Nat.cast_nonneg _)).trans_eq ?_
    ring

private theorem tail_sum (x : ℕ) :
    (∑ m ∈ Icc 1 (51*x/50),
      (vonMangoldt m - if m.Prime then Real.log m else 0)) =
    psi (51 * x / 50) - theta (51 * x / 50) := by
  have hf : ⌊(51 * (x : ℝ) / 50)⌋₊ = 51*x/50 := by
    have hr := Nat.floor_div_natCast ((↑(51*x) : ℝ)) 50
    rw [Nat.floor_natCast] at hr
    simpa using hr
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, psi, theta, hf,
    ← Icc_add_one_left_eq_Ioc, zero_add]

theorem upper
    (x : ℕ) (hx : 10^13 ≤ x)
    (no : ¬∃ p : ℕ, p.Prime ∧ x < p ∧ 50*p ≤ 51*x)
    (A : List Coeff) (T : List Cut) (cert : Certificate A T) :
    (∑ m ∈ Icc 1 (51*x/50), vonMangoldt m * (F A (x/m) ((51*x/50)/m) : ℝ))
      ≤ 190 * (x : ℝ) := by
  calc
    _ ≤ ∑ m ∈ Icc 1 (51*x/50), (vonMangoldt m * (E T (x/m) : ℝ)
        + 9998 * (vonMangoldt m - if m.Prime then Real.log m else 0)) := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hm,hmax⟩ := mem_Icc.mp hm
      by_cases h : m ≤ x
      · have hk : 1 ≤ x / m := (Nat.le_div_iff_mul_le hm).2 (by simpa using h)
        have hF : (F A (x/m) (51*x/50/m) : ℝ) ≤ E T (x/m) := by
          exact_mod_cast cert.envelope _ _ hk (scale_floor x m hm)
        refine (mul_le_mul_of_nonneg_left hF vonMangoldt_nonneg).trans (le_add_of_nonneg_right ?_)
        apply mul_nonneg (by norm_num)
        by_cases hp : m.Prime
        · rw [if_pos hp, vonMangoldt_apply_prime hp, sub_self]
        · simp [hp]
      · have hp : ¬m.Prime := fun hp => no ⟨m,hp,by omega,by omega⟩
        have hk : x/m = 0 := Nat.div_eq_of_lt (by omega)
        have hr : 51*x/50/m = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hk, hr, cert.near, if_neg hp, sub_zero, mul_comm 9998]
        norm_num
        exact mul_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, tail_sum]
      have hE := (envelope_sum x hx T cert.cut).trans
        (mul_le_mul_of_nonneg_left cert.mass (by positivity))
      have ht := psi_tail (x := x) (by exact_mod_cast hx)
      linarith [Nat.cast_nonneg (α := ℝ) x]

end Gap

namespace Gap

theorem interval_of_certificate (A : List Coeff) (T : List Cut) (cert : Certificate A T)
    (x : ℕ) (hx : 10^13 ≤ x) : ∃ p : ℕ, p.Prime ∧ x < p ∧ 50*p ≤ 51*x := by
  by_contra no
  exact (lower x hx A T cert).not_ge (upper x hx no A T cert)

end Gap

namespace Gap
def AA : List Coeff := [
  ⟨1,9998,0⟩,
  ⟨2,0,4999⟩,
  ⟨3,0,3333⟩,
  ⟨5,0,2000⟩,
  ⟨6,1666,0⟩,
  ⟨7,0,1428⟩,
  ⟨10,1000,0⟩,
  ⟨11,0,909⟩,
  ⟨13,0,769⟩,
  ⟨14,714,0⟩,
  ⟨15,667,0⟩,
  ⟨17,0,588⟩,
  ⟨19,0,526⟩,
  ⟨21,476,0⟩,
  ⟨22,454,0⟩,
  ⟨23,0,435⟩,
  ⟨26,385,0⟩,
  ⟨29,0,345⟩,
  ⟨30,0,333⟩,
  ⟨31,0,323⟩,
  ⟨33,303,0⟩,
  ⟨34,294,0⟩,
  ⟨35,286,0⟩,
  ⟨37,0,270⟩,
  ⟨38,263,0⟩,
  ⟨39,256,0⟩,
  ⟨41,0,244⟩,
  ⟨42,0,238⟩,
  ⟨43,0,233⟩,
  ⟨46,217,0⟩,
  ⟨47,0,213⟩,
  ⟨51,196,0⟩,
  ⟨53,0,189⟩,
  ⟨55,182,0⟩,
  ⟨57,175,0⟩,
  ⟨58,172,0⟩,
  ⟨59,0,169⟩,
  ⟨61,0,164⟩,
  ⟨62,161,0⟩,
  ⟨65,154,0⟩,
  ⟨66,0,151⟩,
  ⟨67,0,149⟩,
  ⟨69,145,0⟩,
  ⟨70,0,143⟩,
  ⟨71,0,141⟩,
  ⟨73,0,137⟩,
  ⟨74,135,0⟩,
  ⟨77,130,0⟩,
  ⟨78,0,128⟩,
  ⟨79,0,127⟩,
  ⟨82,122,0⟩,
  ⟨83,0,120⟩,
  ⟨85,118,0⟩,
  ⟨86,116,0⟩,
  ⟨87,111,0⟩,
  ⟨89,0,112⟩,
  ⟨91,110,0⟩,
  ⟨93,108,0⟩,
  ⟨94,106,0⟩,
  ⟨95,105,0⟩,
  ⟨97,0,103⟩,
  ⟨101,0,99⟩,
  ⟨102,0,98⟩,
  ⟨103,0,97⟩,
  ⟨105,0,95⟩,
  ⟨106,94,0⟩,
  ⟨107,0,93⟩,
  ⟨109,0,92⟩,
  ⟨110,0,91⟩,
  ⟨111,90,0⟩,
  ⟨113,0,88⟩,
  ⟨114,0,88⟩,
  ⟨115,52,0⟩,
  ⟨116,12,0⟩,
  ⟨117,0,12⟩,
  ⟨118,85,0⟩,
  ⟨119,84,0⟩,
  ⟨122,82,0⟩,
  ⟨123,70,0⟩,
  ⟨124,11,0⟩,
  ⟨127,0,64⟩,
  ⟨129,78,0⟩,
  ⟨130,0,67⟩,
  ⟨131,0,72⟩,
  ⟨133,85,0⟩,
  ⟨134,79,0⟩,
  ⟨136,10,0⟩,
  ⟨137,0,69⟩,
  ⟨138,0,72⟩,
  ⟨139,0,62⟩,
  ⟨140,4,0⟩,
  ⟨141,71,0⟩,
  ⟨142,80,0⟩,
  ⟨143,65,0⟩,
  ⟨144,9,0⟩,
  ⟨145,72,0⟩,
  ⟨146,69,0⟩,
  ⟨147,9,0⟩,
  ⟨149,0,63⟩,
  ⟨150,9,0⟩,
  ⟨151,0,66⟩,
  ⟨152,4,0⟩,
  ⟨153,9,0⟩,
  ⟨154,0,65⟩,
  ⟨155,59,0⟩,
  ⟨157,0,46⟩,
  ⟨158,50,0⟩,
  ⟨159,71,0⟩,
  ⟨161,62,0⟩,
  ⟨163,0,50⟩,
  ⟨165,0,60⟩,
  ⟨166,60,0⟩,
  ⟨167,0,49⟩,
  ⟨170,0,59⟩,
  ⟨173,0,47⟩,
  ⟨174,0,56⟩,
  ⟨177,56,0⟩,
  ⟨178,67,0⟩,
  ⟨179,0,56⟩,
  ⟨181,0,55⟩,
  ⟨182,0,44⟩,
  ⟨183,55,0⟩,
  ⟨185,46,0⟩,
  ⟨186,0,35⟩,
  ⟨187,43,0⟩,
  ⟨188,0,9⟩,
  ⟨189,6,0⟩,
  ⟨190,0,53⟩,
  ⟨191,0,40⟩,
  ⟨192,1,0⟩,
  ⟨193,0,46⟩,
  ⟨194,52,0⟩,
  ⟨195,0,39⟩,
  ⟨196,1,0⟩,
  ⟨197,0,45⟩,
  ⟨199,0,38⟩,
  ⟨200,1,0⟩,
  ⟨201,56,0⟩,
  ⟨202,49,0⟩,
  ⟨203,2,0⟩,
  ⟨205,48,0⟩,
  ⟨206,13,0⟩,
  ⟨209,48,0⟩,
  ⟨210,23,0⟩,
  ⟨211,0,5⟩,
  ⟨213,47,0⟩,
  ⟨214,23,0⟩,
  ⟨215,30,0⟩,
  ⟨216,29,0⟩,
  ⟨217,35,0⟩,
  ⟨218,0,3⟩,
  ⟨219,65,0⟩,
  ⟨220,20,0⟩,
  ⟨221,0,6⟩,
  ⟨222,0,45⟩,
  ⟨223,0,40⟩,
  ⟨224,0,2⟩,
  ⟨226,57,0⟩,
  ⟨227,0,44⟩,
  ⟨228,3,0⟩,
  ⟨229,0,44⟩,
  ⟨230,0,26⟩,
  ⟨231,0,30⟩,
  ⟨232,0,6⟩,
  ⟨233,0,40⟩,
  ⟨234,6,0⟩,
  ⟨235,43,0⟩,
  ⟨236,13,0⟩,
  ⟨237,45,0⟩,
  ⟨238,0,42⟩,
  ⟨239,0,39⟩,
  ⟨240,1,0⟩,
  ⟨241,0,29⟩,
  ⟨242,3,0⟩,
  ⟨244,2,0⟩,
  ⟨245,1,0⟩,
  ⟨246,0,41⟩,
  ⟨247,40,0⟩,
  ⟨248,0,2⟩,
  ⟨249,43,0⟩,
  ⟨251,0,29⟩,
  ⟨253,40,0⟩,
  ⟨254,30,0⟩,
  ⟨255,0,31⟩,
  ⟨257,0,28⟩,
  ⟨258,0,39⟩,
  ⟨259,37,0⟩,
  ⟨260,0,5⟩,
  ⟨261,1,0⟩,
  ⟨262,25,0⟩,
  ⟨263,0,10⟩,
  ⟨264,0,4⟩,
  ⟨265,24,0⟩,
  ⟨266,0,26⟩,
  ⟨267,27,0⟩,
  ⟨268,0,2⟩,
  ⟨269,0,27⟩,
  ⟨270,0,3⟩,
  ⟨271,0,33⟩,
  ⟨272,1,0⟩,
  ⟨273,0,37⟩,
  ⟨274,34,0⟩,
  ⟨275,4,0⟩,
  ⟨277,0,29⟩,
  ⟨278,31,0⟩,
  ⟨280,0,2⟩,
  ⟨281,0,27⟩,
  ⟨282,0,38⟩,
  ⟨283,0,26⟩,
  ⟨284,0,5⟩,
  ⟨285,0,35⟩,
  ⟨286,0,35⟩,
  ⟨287,23,0⟩,
  ⟨288,12,0⟩,
  ⟨290,0,51⟩,
  ⟨291,18,0⟩,
  ⟨293,0,4⟩,
  ⟨294,11,0⟩,
  ⟨296,0,20⟩,
  ⟨298,45,0⟩,
  ⟨300,11,0⟩,
  ⟨301,0,2⟩,
  ⟨302,33,0⟩,
  ⟨303,21,0⟩,
  ⟨304,0,2⟩,
  ⟨305,0,1⟩,
  ⟨306,0,4⟩,
  ⟨307,0,16⟩,
  ⟨308,0,10⟩,
  ⟨309,11,0⟩,
  ⟨311,0,32⟩,
  ⟨313,0,32⟩,
  ⟨314,20,0⟩,
  ⟨315,0,17⟩,
  ⟨316,8,0⟩,
  ⟨318,0,36⟩,
  ⟨319,26,0⟩,
  ⟨320,3,0⟩,
  ⟨322,0,41⟩,
  ⟨323,0,33⟩,
  ⟨324,0,19⟩,
  ⟨325,1,0⟩,
  ⟨326,25,0⟩,
  ⟨327,18,0⟩,
  ⟨329,2,0⟩,
  ⟨330,6,0⟩,
  ⟨331,0,3⟩,
  ⟨334,42,0⟩,
  ⟨335,2,0⟩,
  ⟨336,0,22⟩,
  ⟨337,0,22⟩,
  ⟨338,0,1⟩,
  ⟨339,26,0⟩,
  ⟨340,0,13⟩,
  ⟨341,16,0⟩,
  ⟨342,6,0⟩,
  ⟨343,5,0⟩,
  ⟨345,0,17⟩,
  ⟨346,23,0⟩,
  ⟨347,0,27⟩,
  ⟨348,0,4⟩,
  ⟨349,0,23⟩,
  ⟨350,5,0⟩,
  ⟨351,4,0⟩,
  ⟨353,0,28⟩,
  ⟨354,0,26⟩,
  ⟨355,28,0⟩,
  ⟨357,0,25⟩,
  ⟨360,2,0⟩,
  ⟨362,30,0⟩,
  ⟨365,1,0⟩,
  ⟨366,0,26⟩,
  ⟨368,0,23⟩,
  ⟨369,8,0⟩,
  ⟨371,5,0⟩,
  ⟨372,0,12⟩,
  ⟨373,0,27⟩,
  ⟨374,0,22⟩,
  ⟨375,5,0⟩,
  ⟨376,4,0⟩,
  ⟨377,27,0⟩,
  ⟨379,0,25⟩,
  ⟨381,22,0⟩,
  ⟨382,20,0⟩,
  ⟨383,0,20⟩,
  ⟨385,0,26⟩,
  ⟨386,26,0⟩,
  ⟨387,2,0⟩,
  ⟨388,0,11⟩,
  ⟨389,0,14⟩,
  ⟨390,16,0⟩,
  ⟨391,18,0⟩,
  ⟨392,7,0⟩,
  ⟨393,18,0⟩,
  ⟨394,22,0⟩,
  ⟨395,21,0⟩,
  ⟨397,0,12⟩,
  ⟨398,15,0⟩,
  ⟨399,0,23⟩,
  ⟨400,14,0⟩,
  ⟨401,0,25⟩,
  ⟨402,0,33⟩,
  ⟨403,25,0⟩,
  ⟨406,0,8⟩,
  ⟨407,5,0⟩,
  ⟨408,27,0⟩,
  ⟨410,0,41⟩,
  ⟨411,13,0⟩,
  ⟨412,1,0⟩,
  ⟨414,0,3⟩,
  ⟨417,11,0⟩,
  ⟨418,0,24⟩,
  ⟨419,0,7⟩,
  ⟨421,6,0⟩,
  ⟨422,1,0⟩,
  ⟨425,0,10⟩,
  ⟨426,0,27⟩,
  ⟨427,23,0⟩,
  ⟨428,5,0⟩,
  ⟨429,0,18⟩,
  ⟨430,0,11⟩,
  ⟨431,0,15⟩,
  ⟨432,0,25⟩,
  ⟨433,0,24⟩,
  ⟨434,0,3⟩,
  ⟨435,0,14⟩,
  ⟨436,14,0⟩,
  ⟨438,0,17⟩,
  ⟨439,0,5⟩,
  ⟨440,0,16⟩,
  ⟨441,0,5⟩,
  ⟨442,0,11⟩,
  ⟨443,13,0⟩,
  ⟨444,0,1⟩,
  ⟨445,0,8⟩,
  ⟨446,20,0⟩,
  ⟨447,17,0⟩,
  ⟨448,9,0⟩,
  ⟨449,0,3⟩,
  ⟨450,0,8⟩,
  ⟨451,0,28⟩,
  ⟨452,0,9⟩,
  ⟨453,22,0⟩,
  ⟨454,22,0⟩,
  ⟨455,0,22⟩,
  ⟨456,4,0⟩,
  ⟨458,30,0⟩,
  ⟨459,0,3⟩,
  ⟨460,0,22⟩,
  ⟨461,0,15⟩,
  ⟨462,15,0⟩,
  ⟨463,0,22⟩,
  ⟨465,0,20⟩,
  ⟨466,26,0⟩,
  ⟨468,8,0⟩,
  ⟨470,0,27⟩,
  ⟨471,12,0⟩,
  ⟨472,0,8⟩,
  ⟨473,2,0⟩,
  ⟨474,0,7⟩,
  ⟨475,0,3⟩,
  ⟨478,21,0⟩,
  ⟨481,9,0⟩,
  ⟨482,15,0⟩,
  ⟨483,0,21⟩,
  ⟨485,8,0⟩,
  ⟨486,3,0⟩,
  ⟨487,0,2⟩,
  ⟨489,15,0⟩,
  ⟨491,0,11⟩,
  ⟨492,3,0⟩,
  ⟨493,0,1⟩,
  ⟨494,0,10⟩,
  ⟨496,1,0⟩,
  ⟨497,10,0⟩,
  ⟨498,0,19⟩,
  ⟨500,0,14⟩,
  ⟨501,4,0⟩,
  ⟨502,14,0⟩,
  ⟨504,0,2⟩,
  ⟨505,0,2⟩,
  ⟨507,0,15⟩,
  ⟨508,3,0⟩,
  ⟨509,20,0⟩,
  ⟨510,4,0⟩,
  ⟨512,3,0⟩,
  ⟨514,29,0⟩,
  ⟨515,5,0⟩,
  ⟨518,0,13⟩,
  ⟨519,19,0⟩,
  ⟨522,0,6⟩,
  ⟨523,0,5⟩,
  ⟨524,5,0⟩,
  ⟨525,1,0⟩,
  ⟨526,5,0⟩,
  ⟨528,2,0⟩,
  ⟨529,6,0⟩,
  ⟨530,0,9⟩,
  ⟨532,5,0⟩,
  ⟨533,7,0⟩,
  ⟨534,0,21⟩,
  ⟨535,1,0⟩,
  ⟨537,14,0⟩,
  ⟨538,22,0⟩,
  ⟨542,13,0⟩,
  ⟨543,0,4⟩,
  ⟨545,7,0⟩,
  ⟨546,16,0⟩,
  ⟨549,14,0⟩,
  ⟨550,0,10⟩,
  ⟨551,0,12⟩,
  ⟨552,2,0⟩,
  ⟨553,16,0⟩,
  ⟨554,15,0⟩,
  ⟨555,0,6⟩,
  ⟨557,5,0⟩,
  ⟨559,20,0⟩,
  ⟨560,3,0⟩,
  ⟨561,0,5⟩,
  ⟨563,0,9⟩,
  ⟨565,22,0⟩,
  ⟨566,13,0⟩,
  ⟨567,7,0⟩,
  ⟨570,14,0⟩,
  ⟨572,4,0⟩,
  ⟨573,10,0⟩,
  ⟨574,0,11⟩,
  ⟨577,0,10⟩,
  ⟨579,24,0⟩,
  ⟨580,5,0⟩,
  ⟨581,22,0⟩,
  ⟨584,2,0⟩,
  ⟨585,18,0⟩,
  ⟨587,0,10⟩,
  ⟨591,17,0⟩,
  ⟨592,9,0⟩,
  ⟨593,0,5⟩,
  ⟨596,0,5⟩,
  ⟨597,12,0⟩,
  ⟨600,0,24⟩]

def TT : List Cut := [
  ⟨6,2⟩,
  ⟨14,2⟩,
  ⟨25,9⟩,
  ⟨58,26⟩,
  ⟨88,3⟩,
  ⟨102,17⟩,
  ⟨117,14⟩,
  ⟨123,1258⟩,
  ⟨124,534⟩,
  ⟨125,2⟩,
  ⟨126,45⟩,
  ⟨128,9⟩,
  ⟨131,14⟩,
  ⟨133,32⟩,
  ⟨136,1⟩,
  ⟨137,15⟩,
  ⟨148,22⟩,
  ⟨150,11⟩,
  ⟨178,28⟩,
  ⟨179,86⟩,
  ⟨188,1455⟩,
  ⟨190,179⟩,
  ⟨191,38⟩,
  ⟨192,7⟩,
  ⟨193,13⟩,
  ⟨197,105⟩,
  ⟨232,611⟩,
  ⟨235,149⟩,
  ⟨265,1⟩,
  ⟨267,3⟩,
  ⟨305,31⟩,
  ⟨380,55⟩,
  ⟨381,128⟩,
  ⟨392,2368⟩,
  ⟨393,2359⟩,
  ⟨394,170⟩,
  ⟨395,393⟩,
  ⟨415,157⟩,
  ⟨427,159⟩,
  ⟨473,73⟩,
  ⟨546,4207⟩,
  ⟨551,12338⟩,
  ⟨553,73⟩,
  ⟨562,609⟩,
  ⟨565,174⟩,
  ⟨570,192⟩,
  ⟨583,25⟩,
  ⟨589,632⟩,
  ⟨1007,4922⟩,
  ⟨1008,10144⟩,
  ⟨1011,3788⟩,
  ⟨1081,90⟩,
  ⟨1084,34⟩,
  ⟨1161,1312⟩,
  ⟨1169,1246⟩,
  ⟨1273,4⟩,
  ⟨1275,49⟩,
  ⟨1276,147⟩,
  ⟨1278,145⟩,
  ⟨1426,11⟩,
  ⟨1428,76⟩,
  ⟨1432,33⟩,
  ⟨2315,139⟩,
  ⟨2327,1611⟩,
  ⟨2329,12168⟩,
  ⟨2330,7202⟩,
  ⟨2338,329⟩,
  ⟨2369,33⟩,
  ⟨2370,67⟩,
  ⟨4199,1223⟩,
  ⟨4200,3633⟩,
  ⟨4204,76⟩,
  ⟨4216,321⟩,
  ⟨4220,78⟩,
  ⟨4420,703⟩,
  ⟨4906,1281⟩,
  ⟨4908,1⟩,
  ⟨4911,3246⟩,
  ⟨4912,14910⟩,
  ⟨4927,154⟩,
  ⟨4930,140⟩,
  ⟨5377,845⟩,
  ⟨5379,194⟩,
  ⟨5380,53⟩,
  ⟨5768,1629⟩,
  ⟨5769,1⟩,
  ⟨21451,5806⟩,
  ⟨21459,489⟩,
  ⟨21995,797⟩,
  ⟨26611,1459⟩,
  ⟨27305,252⟩,
  ⟨27727,631⟩,
  ⟨32530,697⟩,
  ⟨36059,1323⟩,
  ⟨36065,4501⟩,
  ⟨36066,3⟩,
  ⟨36069,368⟩,
  ⟨36070,7019⟩,
  ⟨36071,9996⟩,
  ⟨36928,904⟩,
  ⟨42935,1285⟩,
  ⟨42951,1194⟩,
  ⟨44452,2373⟩,
  ⟨44456,807⟩,
  ⟨56590,471⟩,
  ⟨85082,877⟩,
  ⟨101648,653⟩,
  ⟨103958,4923⟩,
  ⟨103959,5⟩,
  ⟨107917,2171⟩,
  ⟨126161,1671⟩,
  ⟨138540,1295⟩,
  ⟨138545,2187⟩,
  ⟨138546,835⟩,
  ⟨138550,3432⟩,
  ⟨138551,13⟩,
  ⟨138553,1894⟩,
  ⟨176015,2183⟩,
  ⟨183251,13997⟩,
  ⟨183252,3⟩,
  ⟨183253,6563⟩,
  ⟨260000,2813057⟩]
end Gap

namespace Gap

set_option maxRecDepth 4096 in
theorem A_bounds : ∀ c ∈ AA, 1 ≤ c.d ∧ c.d ≤ 600 := by decide +kernel

set_option maxRecDepth 4096 in
theorem A_total : (AA.map Coeff.a).sum = 0 := by decide +kernel

set_option maxRecDepth 4096 in
theorem A_weight : (AA.map (fun c => c.b.natAbs)).sum ≤ 3000000 := by decide +kernel

set_option maxRecDepth 4096 in
theorem A_prod : 2^14000 * (AA.map fun c => c.d ^ c.p).prod ≤
    (AA.map fun c => c.d ^ c.m).prod := by decide +kernel

set_option maxRecDepth 4096 in
theorem A_near : F AA 0 1 = 9998 := by decide +kernel

set_option maxRecDepth 4096 in
theorem T_bounds : ∀ z ∈ TT, 1 ≤ z.t ∧ z.t ≤ 260000 := by decide +kernel

set_option maxRecDepth 4096 in
theorem checkW : (AA.map (fun c => c.d * (c.p+c.m))).sum ≤ 3000000 := by decide +kernel

set_option maxRecDepth 4096 in
theorem checkH : (TT.map Cut.h).sum ≤ 3000000 := by decide +kernel

theorem checkD : ∀ c ∈ AA, 1 ≤ c.d := fun c hc => (A_bounds c hc).1

/-- Integer upper bounds in thousandths for the contributions of the jumps. -/
def mscale (z : Cut) : ℕ := 1000 * z.h / z.t + 1

set_option maxRecDepth 4096 in
theorem mcheck : (TT.map mscale).sum ≤ 130000 := by decide +kernel

theorem mass_aux (T : List Cut) (ht : ∀ z ∈ T, 1 ≤ z.t) :
    (T.map (fun z => (z.h : ℝ) / z.t)).sum * 1000 ≤ ((T.map mscale).sum : ℝ) := by
  induction T with
  | nil => simp
  | cons z T ih =>
    have hz := ht z (by simp)
    have hlt : 1000 * z.h < mscale z * z.t := by
      unfold mscale
      rw [Nat.add_mul, one_mul, Nat.mul_comm (1000*z.h/z.t)]
      have hl := Nat.mod_lt (1000*z.h) hz
      have he := Nat.mod_add_div (1000*z.h) z.t
      omega
    have hr : (1000 : ℝ) * z.h ≤ (mscale z : ℝ) * z.t := by exact_mod_cast hlt.le
    have hb : (z.h : ℝ) / z.t * 1000 ≤ mscale z := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (show (0 : ℝ) < z.t by exact_mod_cast hz)]
      simpa only [mul_comm] using hr
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    exact add_le_add hb (ih fun t th => ht t (by simp [th]))

theorem T_mass : (TT.map (fun z => (z.h : ℝ) / z.t)).sum ≤ 130 := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 1000 by norm_num)
  refine (mass_aux TT (fun z hz => (T_bounds z hz).1)).trans ?_
  rw [show (130:ℝ) * 1000 = 130000 by norm_num]
  exact_mod_cast mcheck

/-- After removing the linear term the two remainders differ by at most d,
so the error of this summand is bounded by the absolute weight. -/
theorem F_term (c : Coeff) (hd : 1 ≤ c.d) (k r : ℕ) :
    c.b * ((↑(r/c.d) : ℤ) - ↑(k/c.d)) ≤
    ((r:ℤ) - k) * c.a + c.b.natAbs := by
  have qr : (r:ℤ) = ↑(r%c.d) + (c.d:ℤ) * ↑(r/c.d) := by
    exact_mod_cast (Nat.mod_add_div r c.d).symm
  have qk : (k:ℤ) = ↑(k%c.d) + (c.d:ℤ) * ↑(k/c.d) := by
    exact_mod_cast (Nat.mod_add_div k c.d).symm
  have h : |(↑(k%c.d):ℤ) - ↑(r%c.d)| ≤ (c.d:ℤ) := by
    rw [abs_le]
    have hk := Nat.mod_lt k hd
    have hr := Nat.mod_lt r hd
    omega
  calc
    _ = ((r:ℤ) - k) * c.a + (↑(k%c.d) - ↑(r%c.d)) * c.a := by
      unfold Coeff.b
      linear_combination c.a * qk - c.a * qr
    _ ≤ _ := by
      apply add_le_add_right
      refine (le_abs_self _).trans ?_
      rw [abs_mul, Int.natCast_natAbs, Coeff.b, abs_mul, Int.abs_natCast]
      exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem F_sum_bound (A : List Coeff) (hd : ∀ c ∈ A, 1 ≤ c.d) (k r : ℕ) :
    F A k r ≤ ((r : ℤ) - k) * (A.map Coeff.a).sum +
      (↑((A.map (fun c => c.b.natAbs)).sum : ℕ) : ℤ) := by
  unfold F
  induction A with
  | nil => simp
  | cons c A ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    rw [add_add_add_comm]
    exact add_le_add (F_term c (hd c (by simp)) k r)
      (ih fun x hx => hd x (by simp [hx]))

theorem T_full (k : ℕ) (hk : 260000 ≤ k) : E TT k = (TT.map Cut.h).sum := by
  unfold E
  congr 1
  apply List.map_congr_left
  intro z hz
  simp only [if_pos ((T_bounds z hz).2.trans hk)]

set_option maxRecDepth 4096 in
theorem W_eq_H : (AA.map (fun c => c.b.natAbs)).sum = (TT.map Cut.h).sum := by decide +kernel

theorem finish_cert (hf : ∀ k r : ℕ, 1 ≤ k → k < 260000 →
    (r = 51*k/50 ∨ r = 51*k/50+1) → F AA k r ≤ (E TT k : ℤ)) : Certificate AA TT := by
  refine ⟨A_bounds, A_total, A_weight, A_prod, A_near, T_bounds, T_mass, ?_⟩
  intro k r hk hr
  by_cases hlt : k < 260000
  · exact hf k r hk hlt hr
  have h := F_sum_bound AA checkD k r
  rw [A_total, mul_zero, zero_add, W_eq_H, ← T_full k (by omega)] at h
  exact h

end Gap

namespace Gap
def mask (n : ℕ) := (1 <<< (48*n)) - 1
def series (L d : ℕ) := mask ((L / d + 1)*d) / mask d
def base (L s d : ℕ) := (series L d <<< (48*(d-s%d))) + s/d
def weightJump (L s : ℕ) (c : Coeff) := c.d * base L s c.d
def agg (L s : ℕ) (A : List Coeff) (v : Coeff → ℕ) :=
  ((A.map (fun c => v c * weightJump L s c)).sum * series L 1) % (1 <<< (48*L))
def before (L s : ℕ) (T : List Cut) :=
  ((T.map (fun t => if t.t ≤ s+L then t.h <<< (48*(t.t-s)) else 0)).sum * series L 1)
    % (1 <<< (48*L))
def hold {α : Type} (m : ℕ) (f : ℕ → α) : α :=
  match m + 1 with
  | 0 => f m
  | k + 1 => f k
def check (gp gm t rp rm : ℕ) : Bool :=
  let mark := ((mask 50 / mask 1) <<< 47)
  let a := (gp &&& mask 50) + (rm &&& mask 50) + (t &&& mask 50) + mark
  let b := (gm &&& mask 50) + (rp &&& mask 50)
  decide (((a-b) &&& mark) = mark)
def chunk (gp gm t rp rm : ℕ) : Bool :=
  check gp gm t rp rm && check gp gm t (rp >>> 48) (rm >>> 48)
def walk : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,gp,gm,t,rp,rm => chunk gp gm t rp rm
  | n+1,gp,gm,t,rp,rm =>
    let w := 50*2^n
    let u := 51*2^n
    walk n (gp &&& mask w) (gm &&& mask w) (t &&& mask w) (rp &&& mask u) (rm &&& mask u) &&
    walk n (gp >>> (48*w)) (gm >>> (48*w)) (t >>> (48*w)) (rp >>> (48*u)) (rm >>> (48*u))
def verify (n b : ℕ) (A : List Coeff) (T : List Cut) : Bool :=
  let L := 50*2^n
  let R := 51*2^n
  hold (agg L (50*b) A Coeff.p) fun gp =>
  hold (agg L (50*b) A Coeff.m) fun gm =>
  hold (before L (50*b) T) fun t =>
  hold (agg R (51*b) A Coeff.p) fun rp =>
  hold (agg R (51*b) A Coeff.m) fun rm =>
  walk n gp gm (t+(if b=0 then 10000 else 0)) rp rm
end Gap

namespace Gap
open Finset
def radix : ℕ := 2^48
def flag : ℕ := 2^47
theorem radix_pos : 0 < radix := by decide
theorem radix_big : 1 < radix := by decide

/-- Pack L integer fields of 48 bits into one natural number. -/
def pack (L : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range L, f i * radix^i

theorem pack_congr {L : ℕ} {f g : ℕ → ℕ} (h : ∀ i < L, f i = g i) :
    pack L f = pack L g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem pack_add (L : ℕ) (f g : ℕ → ℕ) :
    pack L (fun i => f i + g i) = pack L f + pack L g := by
  simp only [pack, add_mul, sum_add_distrib]

theorem pack_mul (L c : ℕ) (f : ℕ → ℕ) :
    pack L (fun i => c * f i) = c * pack L f := by
  simp only [pack, mul_assoc, mul_sum]

theorem pack_split (L R : ℕ) (f : ℕ → ℕ) :
    pack (L+R) f = pack L f + radix ^ L * pack R (fun i => f (L+i)) := by
  simp only [pack, sum_range_add, mul_sum, pow_add]
  congr 1
  apply sum_congr rfl
  intros
  ring

theorem pack_lt {L : ℕ} {f : ℕ → ℕ} (h : ∀ i < L, f i < radix) :
    pack L f < radix^L := by
  induction L with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, sum_range_succ, pow_succ]
    have hn := ih (fun i hi => h i (by omega))
    change pack n f + _ < _
    have ht := Nat.mul_le_mul_right (radix ^ n) (show f n + 1 ≤ radix from h n (by omega))
    rw [add_mul, one_mul, mul_comm radix] at ht
    omega

theorem pack_mod {L R : ℕ} {f : ℕ → ℕ} (hLR : L ≤ R) (h : ∀ i < L, f i < radix) :
    pack R f % (radix^L) = pack L f := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hLR
  rw [pack_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pack_lt h)]

theorem pack_div {L R : ℕ} {f : ℕ → ℕ} (h : ∀ i < L, f i < radix) :
    pack (L+R) f / (radix^L) = pack R (fun i => f (L+i)) := by
  rw [pack_split, Nat.add_mul_div_left _ _ (pow_pos radix_pos _),
    Nat.div_eq_of_lt (pack_lt h), zero_add]

theorem pack_digit {L i : ℕ} {f : ℕ → ℕ} (hi : i < L) (h : ∀ j < L, f j < radix) :
    (pack L f / radix^i) % radix = f i := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ L from hi)
  rw [add_assoc,add_comm 1] at hr
  subst L
  rw [pack_div (fun j hj => h j (by omega))]
  have hh := pack_mod (f := fun j => f (i+j)) (L := 1) (R := r+1)
    (by omega) (fun j hj => h _ (by omega))
  simpa [pack] using hh

theorem mask_eq (n : ℕ) : mask n = radix^n-1 := by
  simp [mask,radix,Nat.shiftLeft_eq,pow_mul]

theorem geom_eq {d : ℕ} (hd : 0 < d) (n : ℕ) :
    mask (n*d) / mask d = ∑ j ∈ range n, radix^(d*j) := by
  have hp := one_lt_pow₀ radix_big hd.ne'
  rw [mask_eq, mask_eq, mul_comm n d, pow_mul]
  have h := geom_sum_mul_add (radix^d-1) n
  rw [Nat.sub_add_cancel hp.le] at h
  simp_rw [pow_mul]
  rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

theorem geom_one (L : ℕ) : mask L / mask 1 = pack L (fun _ => 1) := by
  simpa [pack] using geom_eq (d:=1) (by decide) L

theorem pack_modEq {L : ℕ} {R : ℕ} (hLR : L ≤ R) (f : ℕ → ℕ) :
    pack R f ≡ pack L f [MOD radix^L] := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hLR
  rw [pack_split]
  exact Nat.add_mul_mod_self_left _ _ _

theorem series_one (L : ℕ) : series L 1 ≡ pack L (fun _ => 1) [MOD radix^L] := by
  simp only [series,Nat.div_one,mul_one,geom_one]
  exact pack_modEq (by omega) _

/-- An impulse at position t produces the indicator i ≥ t by convolution. -/
theorem pack_step (L t : ℕ) : radix^t * series L 1 ≡
    pack L (fun i => if t ≤ i then 1 else 0) [MOD radix^L] := by
  let f := fun i => if t ≤ i then (1:ℕ) else 0
  have h0 : pack t f = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [f,not_le.mpr (mem_range.mp hi)]
  have he : pack (t+L) f = radix^t * pack L (fun _ => 1) := by
    rw [pack_split, h0, zero_add]
    simp [f]
  apply ((series_one L).mul_left (radix^t)).trans
  rw [← he]
  exact pack_modEq (by omega) f

theorem modEq_sum {I : Type} (s : Finset I) {n : ℕ} (f g : I → ℕ)
    (h : ∀ i ∈ s, f i ≡ g i [MOD n]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD n] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

end Gap

namespace Gap
open Finset

/-- Count floor increments triggered by positions in a fixed residue class. -/
theorem count_jumps (s d L i : ℕ) (hd : 0 < d) (hi : i < L) :
    (∑ j ∈ range (L/d+1), (if d*j + (d-s%d) ≤ i then 1 else 0 : ℕ)) + s/d =
    (s+i)/d := by
  let n := (s%d+i)/d
  have hn : n ≤ L/d+1 := by
    have h : s%d+i ≤ L+d := by have := Nat.mod_lt s hd; omega
    have hh := Nat.div_le_div_right (c:=d) h
    simpa [n,Nat.add_div_of_dvd_left (dvd_refl d),Nat.div_self hd] using hh
  have hc : (range (L/d+1)).filter (fun j => d*j + (d-s%d) ≤ i) = range n := by
    ext j
    rw [mem_filter,mem_range,mem_range]
    have he : j < n ↔ d*j + (d-s%d) ≤ i := by
      change j+1 ≤ (s%d+i)/d ↔ _
      rw [Nat.le_div_iff_mul_le hd,add_mul,one_mul,mul_comm j]
      have := Nat.mod_lt s hd
      omega
    omega
  rw [← sum_filter, hc, sum_const, card_range, smul_eq_mul, mul_one]
  conv_rhs => rw [← Nat.mod_add_div s d, add_right_comm, Nat.add_mul_div_left _ _ hd]

theorem pack_jumps (L s d : ℕ) (hd : 0 < d) :
    base L s d * series L 1 ≡ pack L (fun i => (s+i)/d) [MOD radix^L] := by
  let W := range (L/d+1)
  let t (j : ℕ) := d*j + (d-s%d)
  let f (j i : ℕ) := if t j ≤ i then (1:ℕ) else 0
  have hg : base L s d = (∑ j ∈ W, radix^(t j)) + s/d := by
    rw [base, Nat.shiftLeft_eq, series, geom_eq hd, sum_mul]
    simp only [W,t,pow_add,radix,pow_mul]
  have hp : pack L (fun i => (s+i)/d) = (∑ j ∈ W, pack L (f j)) +
      s/d * pack L (fun _ => 1) := by
    trans pack L (fun i => (∑ j ∈ W, f j i) + s/d * 1)
    · apply pack_congr
      intro i hi
      rw [mul_one]
      exact (count_jumps s d L i hd hi).symm
    rw [pack_add, pack_mul]
    congr 1
    simp only [pack,sum_mul]
    rw [sum_comm]
  rw [hg,add_mul,sum_mul,hp]
  exact (modEq_sum W _ _ (fun j _ => pack_step L (t j))).add ((series_one L).mul_left (s/d))

/-- Accumulated positive or negative part at a single integer. -/
def cum (A : List Coeff) (v : Coeff → ℕ) (x : ℕ) :=
  (A.map (fun c => (v c * c.d) * (x / c.d))).sum

theorem agg_modEq (L s : ℕ) (A : List Coeff) (v : Coeff → ℕ)
    (hd : ∀ c ∈ A, 1 ≤ c.d) :
    (A.map (fun c => v c * weightJump L s c)).sum * series L 1 ≡
      pack L (fun i => cum A v (s+i)) [MOD radix^L] := by
  induction A with
  | nil => simp [cum,pack,Nat.ModEq]
  | cons c A ih =>
    simp only [List.forall_mem_cons] at hd
    simp only [List.map_cons,List.sum_cons,add_mul,cum]
    rw [pack_add,pack_mul,weightJump,← mul_assoc,mul_assoc]
    exact ((pack_jumps L s c.d hd.1).mul_left (v c * c.d)).add (ih hd.2)

theorem cut_impulse (L s : ℕ) (z : Cut) :
    (if z.t ≤ s+L then z.h <<< (48*(z.t-s)) else 0) * series L 1 ≡
      pack L (fun i => if z.t ≤ s+i then z.h else 0) [MOD radix^L] := by
  split
  · rw [Nat.shiftLeft_eq, mul_assoc]
    have he : pack L (fun i => if z.t ≤ s+i then z.h else 0) =
        z.h * pack L (fun i => if z.t-s ≤ i then 1 else 0) := by
      rw [← pack_mul]
      apply pack_congr
      intro i _
      simp [show z.t-s ≤ i ↔ z.t ≤ s+i by omega]
    rw [he]
    simpa only [radix,pow_mul] using (pack_step L (z.t-s)).mul_left z.h
  · have he : pack L (fun i => if z.t ≤ s+i then z.h else 0) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      dsimp only
      rw [if_neg (by omega),zero_mul]
    rw [he, zero_mul]

theorem before_modEq (L s : ℕ) (T : List Cut) :
    (T.map (fun t => if t.t ≤ s+L then t.h <<< (48*(t.t-s)) else 0)).sum * series L 1 ≡
      pack L (fun i => E T (s+i)) [MOD radix^L] := by
  induction T with
  | nil => simp [E,pack,Nat.ModEq]
  | cons z T ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,E]
    rw [pack_add]
    exact (cut_impulse L s z).add ih

theorem agg_spec (L s : ℕ) (A : List Coeff) (v : Coeff → ℕ)
    (hd : ∀ c ∈ A, 1 ≤ c.d) (hu : ∀ i < L, cum A v (s+i) < radix) :
    agg L s A v = pack L (fun i => cum A v (s+i)) := by
  have h := agg_modEq L s A v hd
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt (pack_lt hu)] at h
  simpa only [agg,Nat.shiftLeft_eq,one_mul,radix,pow_mul] using h

theorem before_spec (L s : ℕ) (T : List Cut)
    (hu : ∀ i < L, E T (s+i) < radix) :
    before L s T = pack L (fun i => E T (s+i)) := by
  have h := before_modEq L s T
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt (pack_lt hu)] at h
  simpa only [before,Nat.shiftLeft_eq,one_mul,radix,pow_mul] using h

theorem cum_bound (A : List Coeff) (v : Coeff → ℕ) (x : ℕ) (h : ∀ c, v c ≤ c.p + c.m) :
    cum A v x ≤ (A.map (fun c => c.d * (c.p + c.m))).sum * x := by
  induction A with
  | nil => simp [cum]
  | cons c A ih =>
    simp only [cum,List.map_cons,List.sum_cons,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (by
      rw [mul_comm]
      exact Nat.mul_le_mul_left c.d (h c)) (Nat.div_le_self _ _)) ih

theorem E_bound (T : List Cut) (x : ℕ) : E T x ≤ (T.map Cut.h).sum := by
  induction T with
  | nil => simp [E]
  | cons z T ih =>
    simp only [E,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (by split <;> omega) ih

theorem F_parts (A : List Coeff) (k r : ℕ) : F A k r =
    (cum A Coeff.p r : ℤ) - cum A Coeff.m r - cum A Coeff.p k + cum A Coeff.m k := by
  induction A with
  | nil => simp [F,cum]
  | cons c A ih =>
    simp only [F,cum,List.map_cons,List.sum_cons] at *
    rw [ih]
    simp only [Coeff.b,Coeff.a,Nat.cast_add,Nat.cast_mul]
    ring
end Gap

namespace Gap

theorem pack_test {L i : ℕ} {f : ℕ → ℕ} (hi : i < L) (h : ∀ j < L, f j < radix) :
    (pack L f).testBit (48*i + 47) = true ↔ flag ≤ f i := by
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,pow_add,← Nat.div_div_eq_div_mul,
    ← Nat.mod_mul_right_div_self]
  change ((pack L f / 2^(48*i)) % radix) / flag = 1 ↔ _
  rw [pow_mul]
  change ((pack L f / radix^i) % radix) / flag = 1 ↔ _
  rw [pack_digit hi h]
  have hi' := h _ hi
  norm_num [flag,radix] at *
  omega

theorem pack_cmp {L : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ i < L, f i < flag) (hg : ∀ i < L, g i < flag)
    (h : ((pack L f + pack L (fun _ => flag) - pack L g) &&& pack L (fun _ => flag)) =
      pack L (fun _ => flag)) : ∀ i < L, g i ≤ f i := by
  let d (i : ℕ) := f i + flag - g i
  have hd : pack L f + pack L (fun _ => flag) - pack L g = pack L d := by
    have hh : pack L f + pack L (fun _ => flag) = pack L d + pack L g := by
      rw [← pack_add,← pack_add]
      apply pack_congr
      intro i hi
      have := hg i hi
      dsimp [d]
      omega
    rw [hh,Nat.add_sub_cancel]
  have hd' : ∀ i < L, d i < radix := by
    intro i hi
    have := hf i hi
    dsimp [d]
    rw [show radix = flag + flag by decide]
    omega
  rw [hd] at h
  intro i hi
  have hi' := congrArg (fun q : ℕ => q.testBit (48*i+47)) h
  have hm := (pack_test (f:=fun _ => flag) hi (fun _ _ => by decide)).mpr (by exact le_rfl)
  rw [Nat.testBit_and,hm,Bool.and_true,pack_test hi hd'] at hi'
  have : 0 < flag := by decide
  dsimp [d] at hi'
  omega

theorem pack_low {L R : ℕ} {f : ℕ → ℕ} (hLR : L ≤ R) (h : ∀ i < L, f i < radix) :
    pack R f &&& mask L = pack L f := by
  rw [mask_eq, show radix^L = 2^(48*L) by rw [pow_mul]; rfl, Nat.and_two_pow_sub_one_eq_mod,
    pow_mul]
  exact pack_mod hLR h

theorem pack_high {L R : ℕ} {f : ℕ → ℕ} (h : ∀ i < L, f i < radix) :
    pack (L+R) f >>> (48*L) = pack R (fun i => f (L+i)) := by
  rw [Nat.shiftRight_eq_div_pow, pow_mul]
  exact pack_div h

theorem mark_eq : (mask 50 / mask 1) <<< 47 = pack 50 (fun _ => flag) := by
  rw [Nat.shiftLeft_eq,geom_one,mul_comm,← pack_mul]
  simp [flag]

def small (n : ℕ) (f : ℕ → ℕ) : Prop := ∀ i < n, f i ≤ 1000000000000

theorem small.lt {n : ℕ} {f : ℕ → ℕ} (h : small n f) : ∀ i < n, f i < radix :=
  fun i hi => (h i hi).trans_lt (by decide)

theorem check_spec {n : ℕ} (hn : 50 ≤ n) {p m t u v : ℕ → ℕ}
    (hp : small 50 p) (hm : small 50 m) (ht : small 50 t)
    (hu : small n u) (hv : small n v)
    (h : check (pack 50 p) (pack 50 m) (pack 50 t) (pack n u) (pack n v) = true) :
    ∀ i < 50, m i + u i ≤ p i + v i + t i := by
  unfold check at h
  simp only [decide_eq_true_eq, mark_eq,pack_low le_rfl hp.lt,pack_low le_rfl hm.lt,
    pack_low le_rfl ht.lt,pack_low hn (fun i hi => hu.lt i (hi.trans_le hn)),
    pack_low hn (fun i hi => hv.lt i (hi.trans_le hn))] at h
  rw [← pack_add 50 p v,← pack_add 50 _ t, ← pack_add 50 m u] at h
  apply pack_cmp _ _ h
  · intro i hi
    have := hp i hi
    have := hv i (hi.trans_le hn)
    have := ht i hi
    norm_num [flag]
    omega
  · intro i hi
    have := hm i hi
    have := hu i (hi.trans_le hn)
    norm_num [flag]
    omega

theorem chunk_spec {p m t u v : ℕ → ℕ}
    (hp : small 50 p) (hm : small 50 m) (ht : small 50 t)
    (hu : small 51 u) (hv : small 51 v)
    (h : chunk (pack 50 p) (pack 50 m) (pack 50 t) (pack 51 u) (pack 51 v) = true) :
    ∀ i < 50, ∀ e ≤ 1, m i + u (i+e) ≤ p i + v (i+e) + t i := by
  rw [chunk,Bool.and_eq_true] at h
  intro i hi e he
  interval_cases e
  · exact check_spec (by decide : 50 ≤ 51) hp hm ht hu hv h.1 i hi
  · have h' := h.2
    rw [pack_high (L:=1) (R:=50) (f:=u) (fun j hj => hu.lt j (by omega)),
        pack_high (L:=1) (R:=50) (f:=v) (fun j hj => hv.lt j (by omega))] at h'
    rw [add_comm i 1]
    exact check_spec le_rfl hp hm ht (fun j hj => hu (1+j) (by omega))
      (fun j hj => hv (1+j) (by omega)) h' i hi
end Gap

namespace Gap

theorem small.low {n : ℕ} {f : ℕ → ℕ} (h : small (n+n) f) : small n f :=
  fun i hi => h i (by omega)

theorem small.high {n : ℕ} {f : ℕ → ℕ} (h : small (n+n) f) :
    small n (fun i => f (n+i)) :=
  fun i hi => h _ (by omega)

theorem small.left {n : ℕ} {f : ℕ → ℕ} (h : small (n+n) f) :
    pack (n+n) f &&& mask n = pack n f := pack_low (by omega) h.low.lt

theorem small.right {n : ℕ} {f : ℕ → ℕ} (h : small (n+n) f) :
    pack (n+n) f >>> (48*n) = pack n (fun i => f (n+i)) := pack_high h.low.lt

theorem walk_spec (n : ℕ) {p m t u v : ℕ → ℕ}
    (hp : small (50*2^n) p) (hm : small (50*2^n) m) (ht : small (50*2^n) t)
    (hu : small (51*2^n) u) (hv : small (51*2^n) v)
    (h : walk n (pack (50*2^n) p) (pack (50*2^n) m) (pack (50*2^n) t)
      (pack (51*2^n) u) (pack (51*2^n) v) = true) :
    ∀ j < 2^n, ∀ i < 50, ∀ e ≤ 1,
      m (50*j+i) + u (51*j+i+e) ≤ p (50*j+i) + v (51*j+i+e) + t (50*j+i) := by
  induction n generalizing p m t u v with
  | zero =>
    simp only [pow_zero,mul_one,walk] at *
    intro j hj
    have := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j
    simpa using chunk_spec hp hm ht hu hv h
  | succ n ih =>
    simp only [walk,Bool.and_eq_true,pow_succ,mul_two,mul_add] at *
    rcases h with ⟨hl,hr⟩
    rw [hp.left,hm.left,ht.left,hu.left,hv.left] at hl
    rw [hp.right,hm.right,ht.right,hu.right,hv.right] at hr
    intro j hj i hi e he
    by_cases hj' : j < 2^n
    · exact ih hp.low hm.low ht.low hu.low hv.low hl j hj' i hi e he
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj')
    subst j
    simpa only [mul_add,add_assoc] using
      ih hp.high hm.high ht.high hu.high hv.high hr w (by omega) i hi e he

/-- Only the cell k = 0 is outside the tail estimate. -/
def bonus (k : ℕ) := if k = 0 then (10000 : ℕ) else 0

theorem bonus_pack (L s : ℕ) (hL : 0 < L) :
    pack L (fun i => bonus (50*s+i)) = if s=0 then 10000 else 0 := by
  cases L with
  | zero => omega
  | succ l =>
    rw [pack, Finset.sum_range_succ']
    simp [bonus]

theorem hold_eq {α : Type} (m : ℕ) (f : ℕ → α) : hold m f = f m := rfl
end Gap

namespace Gap
section Packing
variable (A : List Coeff) (T : List Cut)


theorem small_cum (hw : (A.map (fun c => c.d * (c.p+c.m))).sum ≤ 3000000) {n s : ℕ} (h : s+n ≤ 300000)
    {v : Coeff → ℕ} (hv : ∀ c, v c ≤ c.p + c.m) :
    small n (fun i => cum A v (s+i)) := by
  intro i hi
  refine (cum_bound A v (s+i) hv).trans ?_
  exact (Nat.mul_le_mul hw (show s+i ≤ 300000 by omega)).trans (by decide)

theorem small_E (hc : (T.map Cut.h).sum ≤ 3000000) (n s : ℕ) : small n (fun i => E T (s+i)) :=
  fun i _ => ((E_bound T (s+i)).trans hc).trans (by decide)

theorem small_bonus (hc : (T.map Cut.h).sum ≤ 3000000) (n s : ℕ) : small n (fun i => E T (s+i) + bonus (s+i)) := by
  intro i hi
  have := (E_bound T (s+i)).trans hc
  unfold bonus
  dsimp only
  split <;> omega

set_option maxHeartbeats 1500000 in
theorem verify_spec
    (hw : (A.map (fun c => c.d * (c.p+c.m))).sum ≤ 3000000)
    (hc : (T.map Cut.h).sum ≤ 3000000)
    (hd : ∀ c ∈ A, 1 ≤ c.d)
    (n : ℕ) (hn : 2^n = 32) (b : ℕ) (hb : b ≤ 5184) (h : verify n b A T = true) :
    ∀ k r : ℕ, 1 ≤ k → 50*b ≤ k → k < 50*b + 1600 →
      (r = 51*k/50 ∨ r = 51*k/50+1) → F A k r ≤ (E T k : ℤ) := by
  have hp := small_cum A hw (s:=50*b) (n:=50*2^n) (by omega)
    (v:=Coeff.p) (fun _ => Nat.le_add_right _ _)
  have hm := small_cum A hw (s:=50*b) (n:=50*2^n) (by omega)
    (v:=Coeff.m) (fun _ => Nat.le_add_left _ _)
  have hu := small_cum A hw (s:=51*b) (n:=51*2^n) (by omega)
    (v:=Coeff.p) (fun _ => Nat.le_add_right _ _)
  have hv := small_cum A hw (s:=51*b) (n:=51*2^n) (by omega)
    (v:=Coeff.m) (fun _ => Nat.le_add_left _ _)
  have ht := small_E T hc (50*2^n) (50*b)
  simp only [verify,hold_eq] at h
  rw [agg_spec _ _ _ _ hd hp.lt, agg_spec _ _ _ _ hd hm.lt,
      agg_spec _ _ _ _ hd hu.lt, agg_spec _ _ _ _ hd hv.lt,
      before_spec _ _ _ ht.lt, ← bonus_pack (50*2^n) b (by omega),← pack_add] at h
  have w := walk_spec n hp hm (small_bonus T hc _ _) hu hv h
  intro k r hk h0 h1 hr
  let j := k / 50 - b
  let i := k % 50
  let e := r - 51*k/50
  have he : e ≤ 1 := by unfold e; omega
  have hj : j < 2^n := by unfold j; omega
  have hi : i < 50 := Nat.mod_lt _ (by decide)
  have eqk : 50*b + (50*j+i) = k := by unfold j i; omega
  have eqr : 51*b + (51*j+i+e) = r := by unfold j i e; omega
  specialize w j hj i hi e he
  rw [eqk,eqr,bonus,if_neg (by omega)] at w
  rw [F_parts]
  omega

end Packing

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab0 : verify 5 0 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab1 : verify 5 32 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab2 : verify 5 64 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab3 : verify 5 96 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab4 : verify 5 128 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab5 : verify 5 160 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab6 : verify 5 192 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab7 : verify 5 224 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab8 : verify 5 256 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab9 : verify 5 288 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab10 : verify 5 320 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab11 : verify 5 352 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab12 : verify 5 384 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab13 : verify 5 416 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab14 : verify 5 448 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab15 : verify 5 480 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab16 : verify 5 512 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab17 : verify 5 544 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab18 : verify 5 576 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab19 : verify 5 608 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab20 : verify 5 640 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab21 : verify 5 672 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab22 : verify 5 704 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab23 : verify 5 736 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab24 : verify 5 768 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab25 : verify 5 800 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab26 : verify 5 832 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab27 : verify 5 864 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab28 : verify 5 896 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab29 : verify 5 928 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab30 : verify 5 960 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab31 : verify 5 992 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab32 : verify 5 1024 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab33 : verify 5 1056 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab34 : verify 5 1088 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab35 : verify 5 1120 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab36 : verify 5 1152 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab37 : verify 5 1184 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab38 : verify 5 1216 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab39 : verify 5 1248 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab40 : verify 5 1280 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab41 : verify 5 1312 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab42 : verify 5 1344 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab43 : verify 5 1376 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab44 : verify 5 1408 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab45 : verify 5 1440 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab46 : verify 5 1472 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab47 : verify 5 1504 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab48 : verify 5 1536 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab49 : verify 5 1568 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab50 : verify 5 1600 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab51 : verify 5 1632 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab52 : verify 5 1664 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab53 : verify 5 1696 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab54 : verify 5 1728 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab55 : verify 5 1760 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab56 : verify 5 1792 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab57 : verify 5 1824 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab58 : verify 5 1856 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab59 : verify 5 1888 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab60 : verify 5 1920 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab61 : verify 5 1952 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab62 : verify 5 1984 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab63 : verify 5 2016 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab64 : verify 5 2048 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab65 : verify 5 2080 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab66 : verify 5 2112 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab67 : verify 5 2144 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab68 : verify 5 2176 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab69 : verify 5 2208 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab70 : verify 5 2240 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab71 : verify 5 2272 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab72 : verify 5 2304 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab73 : verify 5 2336 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab74 : verify 5 2368 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab75 : verify 5 2400 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab76 : verify 5 2432 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab77 : verify 5 2464 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab78 : verify 5 2496 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab79 : verify 5 2528 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab80 : verify 5 2560 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab81 : verify 5 2592 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab82 : verify 5 2624 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab83 : verify 5 2656 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab84 : verify 5 2688 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab85 : verify 5 2720 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab86 : verify 5 2752 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab87 : verify 5 2784 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab88 : verify 5 2816 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab89 : verify 5 2848 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab90 : verify 5 2880 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab91 : verify 5 2912 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab92 : verify 5 2944 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab93 : verify 5 2976 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab94 : verify 5 3008 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab95 : verify 5 3040 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab96 : verify 5 3072 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab97 : verify 5 3104 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab98 : verify 5 3136 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab99 : verify 5 3168 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab100 : verify 5 3200 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab101 : verify 5 3232 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab102 : verify 5 3264 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab103 : verify 5 3296 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab104 : verify 5 3328 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab105 : verify 5 3360 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab106 : verify 5 3392 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab107 : verify 5 3424 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab108 : verify 5 3456 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab109 : verify 5 3488 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab110 : verify 5 3520 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab111 : verify 5 3552 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab112 : verify 5 3584 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab113 : verify 5 3616 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab114 : verify 5 3648 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab115 : verify 5 3680 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab116 : verify 5 3712 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab117 : verify 5 3744 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab118 : verify 5 3776 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab119 : verify 5 3808 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab120 : verify 5 3840 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab121 : verify 5 3872 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab122 : verify 5 3904 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab123 : verify 5 3936 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab124 : verify 5 3968 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab125 : verify 5 4000 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab126 : verify 5 4032 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab127 : verify 5 4064 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab128 : verify 5 4096 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab129 : verify 5 4128 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab130 : verify 5 4160 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab131 : verify 5 4192 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab132 : verify 5 4224 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab133 : verify 5 4256 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab134 : verify 5 4288 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab135 : verify 5 4320 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab136 : verify 5 4352 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab137 : verify 5 4384 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab138 : verify 5 4416 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab139 : verify 5 4448 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab140 : verify 5 4480 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab141 : verify 5 4512 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab142 : verify 5 4544 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab143 : verify 5 4576 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab144 : verify 5 4608 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab145 : verify 5 4640 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab146 : verify 5 4672 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab147 : verify 5 4704 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab148 : verify 5 4736 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab149 : verify 5 4768 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab150 : verify 5 4800 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab151 : verify 5 4832 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab152 : verify 5 4864 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab153 : verify 5 4896 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab154 : verify 5 4928 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab155 : verify 5 4960 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab156 : verify 5 4992 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab157 : verify 5 5024 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab158 : verify 5 5056 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab159 : verify 5 5088 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab160 : verify 5 5120 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab161 : verify 5 5152 AA TT = true := by exact of_decide_eq_true rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem slab162 : verify 5 5184 AA TT = true := by exact of_decide_eq_true rfl


set_option maxHeartbeats 5000000 in
theorem finite_checked : ∀ k r : ℕ, 1 ≤ k → k < 260000 →
    (r = 51*k/50 ∨ r = 51*k/50+1) → F AA k r ≤ (E TT k : ℤ) := by
  intro k r hk hlt hr
  have v := verify_spec AA TT checkW checkH checkD 5 (by decide)
  have pick : ∃ b : ℕ, b ≤ 5184 ∧ verify 5 b AA TT = true ∧ 50*b ≤ k ∧ k < 50*b+1600 := by
    by_cases h81 : k < 129600
    · by_cases h40 : k < 64000
      · by_cases h20 : k < 32000
        · by_cases h10 : k < 16000
          · by_cases h5 : k < 8000
            · by_cases h2 : k < 3200
              · by_cases h1 : k < 1600
                · exact ⟨0, by decide, slab0, by omega, by omega⟩
                · exact ⟨32, by decide, slab1, by omega, by omega⟩
              · by_cases h3 : k < 4800
                · exact ⟨64, by decide, slab2, by omega, by omega⟩
                · by_cases h4 : k < 6400
                  · exact ⟨96, by decide, slab3, by omega, by omega⟩
                  · exact ⟨128, by decide, slab4, by omega, by omega⟩
            · by_cases h7 : k < 11200
              · by_cases h6 : k < 9600
                · exact ⟨160, by decide, slab5, by omega, by omega⟩
                · exact ⟨192, by decide, slab6, by omega, by omega⟩
              · by_cases h8 : k < 12800
                · exact ⟨224, by decide, slab7, by omega, by omega⟩
                · by_cases h9 : k < 14400
                  · exact ⟨256, by decide, slab8, by omega, by omega⟩
                  · exact ⟨288, by decide, slab9, by omega, by omega⟩
          · by_cases h15 : k < 24000
            · by_cases h12 : k < 19200
              · by_cases h11 : k < 17600
                · exact ⟨320, by decide, slab10, by omega, by omega⟩
                · exact ⟨352, by decide, slab11, by omega, by omega⟩
              · by_cases h13 : k < 20800
                · exact ⟨384, by decide, slab12, by omega, by omega⟩
                · by_cases h14 : k < 22400
                  · exact ⟨416, by decide, slab13, by omega, by omega⟩
                  · exact ⟨448, by decide, slab14, by omega, by omega⟩
            · by_cases h17 : k < 27200
              · by_cases h16 : k < 25600
                · exact ⟨480, by decide, slab15, by omega, by omega⟩
                · exact ⟨512, by decide, slab16, by omega, by omega⟩
              · by_cases h18 : k < 28800
                · exact ⟨544, by decide, slab17, by omega, by omega⟩
                · by_cases h19 : k < 30400
                  · exact ⟨576, by decide, slab18, by omega, by omega⟩
                  · exact ⟨608, by decide, slab19, by omega, by omega⟩
        · by_cases h30 : k < 48000
          · by_cases h25 : k < 40000
            · by_cases h22 : k < 35200
              · by_cases h21 : k < 33600
                · exact ⟨640, by decide, slab20, by omega, by omega⟩
                · exact ⟨672, by decide, slab21, by omega, by omega⟩
              · by_cases h23 : k < 36800
                · exact ⟨704, by decide, slab22, by omega, by omega⟩
                · by_cases h24 : k < 38400
                  · exact ⟨736, by decide, slab23, by omega, by omega⟩
                  · exact ⟨768, by decide, slab24, by omega, by omega⟩
            · by_cases h27 : k < 43200
              · by_cases h26 : k < 41600
                · exact ⟨800, by decide, slab25, by omega, by omega⟩
                · exact ⟨832, by decide, slab26, by omega, by omega⟩
              · by_cases h28 : k < 44800
                · exact ⟨864, by decide, slab27, by omega, by omega⟩
                · by_cases h29 : k < 46400
                  · exact ⟨896, by decide, slab28, by omega, by omega⟩
                  · exact ⟨928, by decide, slab29, by omega, by omega⟩
          · by_cases h35 : k < 56000
            · by_cases h32 : k < 51200
              · by_cases h31 : k < 49600
                · exact ⟨960, by decide, slab30, by omega, by omega⟩
                · exact ⟨992, by decide, slab31, by omega, by omega⟩
              · by_cases h33 : k < 52800
                · exact ⟨1024, by decide, slab32, by omega, by omega⟩
                · by_cases h34 : k < 54400
                  · exact ⟨1056, by decide, slab33, by omega, by omega⟩
                  · exact ⟨1088, by decide, slab34, by omega, by omega⟩
            · by_cases h37 : k < 59200
              · by_cases h36 : k < 57600
                · exact ⟨1120, by decide, slab35, by omega, by omega⟩
                · exact ⟨1152, by decide, slab36, by omega, by omega⟩
              · by_cases h38 : k < 60800
                · exact ⟨1184, by decide, slab37, by omega, by omega⟩
                · by_cases h39 : k < 62400
                  · exact ⟨1216, by decide, slab38, by omega, by omega⟩
                  · exact ⟨1248, by decide, slab39, by omega, by omega⟩
      · by_cases h60 : k < 96000
        · by_cases h50 : k < 80000
          · by_cases h45 : k < 72000
            · by_cases h42 : k < 67200
              · by_cases h41 : k < 65600
                · exact ⟨1280, by decide, slab40, by omega, by omega⟩
                · exact ⟨1312, by decide, slab41, by omega, by omega⟩
              · by_cases h43 : k < 68800
                · exact ⟨1344, by decide, slab42, by omega, by omega⟩
                · by_cases h44 : k < 70400
                  · exact ⟨1376, by decide, slab43, by omega, by omega⟩
                  · exact ⟨1408, by decide, slab44, by omega, by omega⟩
            · by_cases h47 : k < 75200
              · by_cases h46 : k < 73600
                · exact ⟨1440, by decide, slab45, by omega, by omega⟩
                · exact ⟨1472, by decide, slab46, by omega, by omega⟩
              · by_cases h48 : k < 76800
                · exact ⟨1504, by decide, slab47, by omega, by omega⟩
                · by_cases h49 : k < 78400
                  · exact ⟨1536, by decide, slab48, by omega, by omega⟩
                  · exact ⟨1568, by decide, slab49, by omega, by omega⟩
          · by_cases h55 : k < 88000
            · by_cases h52 : k < 83200
              · by_cases h51 : k < 81600
                · exact ⟨1600, by decide, slab50, by omega, by omega⟩
                · exact ⟨1632, by decide, slab51, by omega, by omega⟩
              · by_cases h53 : k < 84800
                · exact ⟨1664, by decide, slab52, by omega, by omega⟩
                · by_cases h54 : k < 86400
                  · exact ⟨1696, by decide, slab53, by omega, by omega⟩
                  · exact ⟨1728, by decide, slab54, by omega, by omega⟩
            · by_cases h57 : k < 91200
              · by_cases h56 : k < 89600
                · exact ⟨1760, by decide, slab55, by omega, by omega⟩
                · exact ⟨1792, by decide, slab56, by omega, by omega⟩
              · by_cases h58 : k < 92800
                · exact ⟨1824, by decide, slab57, by omega, by omega⟩
                · by_cases h59 : k < 94400
                  · exact ⟨1856, by decide, slab58, by omega, by omega⟩
                  · exact ⟨1888, by decide, slab59, by omega, by omega⟩
        · by_cases h70 : k < 112000
          · by_cases h65 : k < 104000
            · by_cases h62 : k < 99200
              · by_cases h61 : k < 97600
                · exact ⟨1920, by decide, slab60, by omega, by omega⟩
                · exact ⟨1952, by decide, slab61, by omega, by omega⟩
              · by_cases h63 : k < 100800
                · exact ⟨1984, by decide, slab62, by omega, by omega⟩
                · by_cases h64 : k < 102400
                  · exact ⟨2016, by decide, slab63, by omega, by omega⟩
                  · exact ⟨2048, by decide, slab64, by omega, by omega⟩
            · by_cases h67 : k < 107200
              · by_cases h66 : k < 105600
                · exact ⟨2080, by decide, slab65, by omega, by omega⟩
                · exact ⟨2112, by decide, slab66, by omega, by omega⟩
              · by_cases h68 : k < 108800
                · exact ⟨2144, by decide, slab67, by omega, by omega⟩
                · by_cases h69 : k < 110400
                  · exact ⟨2176, by decide, slab68, by omega, by omega⟩
                  · exact ⟨2208, by decide, slab69, by omega, by omega⟩
          · by_cases h75 : k < 120000
            · by_cases h72 : k < 115200
              · by_cases h71 : k < 113600
                · exact ⟨2240, by decide, slab70, by omega, by omega⟩
                · exact ⟨2272, by decide, slab71, by omega, by omega⟩
              · by_cases h73 : k < 116800
                · exact ⟨2304, by decide, slab72, by omega, by omega⟩
                · by_cases h74 : k < 118400
                  · exact ⟨2336, by decide, slab73, by omega, by omega⟩
                  · exact ⟨2368, by decide, slab74, by omega, by omega⟩
            · by_cases h78 : k < 124800
              · by_cases h76 : k < 121600
                · exact ⟨2400, by decide, slab75, by omega, by omega⟩
                · by_cases h77 : k < 123200
                  · exact ⟨2432, by decide, slab76, by omega, by omega⟩
                  · exact ⟨2464, by decide, slab77, by omega, by omega⟩
              · by_cases h79 : k < 126400
                · exact ⟨2496, by decide, slab78, by omega, by omega⟩
                · by_cases h80 : k < 128000
                  · exact ⟨2528, by decide, slab79, by omega, by omega⟩
                  · exact ⟨2560, by decide, slab80, by omega, by omega⟩
    · by_cases h122 : k < 195200
      · by_cases h101 : k < 161600
        · by_cases h91 : k < 145600
          · by_cases h86 : k < 137600
            · by_cases h83 : k < 132800
              · by_cases h82 : k < 131200
                · exact ⟨2592, by decide, slab81, by omega, by omega⟩
                · exact ⟨2624, by decide, slab82, by omega, by omega⟩
              · by_cases h84 : k < 134400
                · exact ⟨2656, by decide, slab83, by omega, by omega⟩
                · by_cases h85 : k < 136000
                  · exact ⟨2688, by decide, slab84, by omega, by omega⟩
                  · exact ⟨2720, by decide, slab85, by omega, by omega⟩
            · by_cases h88 : k < 140800
              · by_cases h87 : k < 139200
                · exact ⟨2752, by decide, slab86, by omega, by omega⟩
                · exact ⟨2784, by decide, slab87, by omega, by omega⟩
              · by_cases h89 : k < 142400
                · exact ⟨2816, by decide, slab88, by omega, by omega⟩
                · by_cases h90 : k < 144000
                  · exact ⟨2848, by decide, slab89, by omega, by omega⟩
                  · exact ⟨2880, by decide, slab90, by omega, by omega⟩
          · by_cases h96 : k < 153600
            · by_cases h93 : k < 148800
              · by_cases h92 : k < 147200
                · exact ⟨2912, by decide, slab91, by omega, by omega⟩
                · exact ⟨2944, by decide, slab92, by omega, by omega⟩
              · by_cases h94 : k < 150400
                · exact ⟨2976, by decide, slab93, by omega, by omega⟩
                · by_cases h95 : k < 152000
                  · exact ⟨3008, by decide, slab94, by omega, by omega⟩
                  · exact ⟨3040, by decide, slab95, by omega, by omega⟩
            · by_cases h98 : k < 156800
              · by_cases h97 : k < 155200
                · exact ⟨3072, by decide, slab96, by omega, by omega⟩
                · exact ⟨3104, by decide, slab97, by omega, by omega⟩
              · by_cases h99 : k < 158400
                · exact ⟨3136, by decide, slab98, by omega, by omega⟩
                · by_cases h100 : k < 160000
                  · exact ⟨3168, by decide, slab99, by omega, by omega⟩
                  · exact ⟨3200, by decide, slab100, by omega, by omega⟩
        · by_cases h111 : k < 177600
          · by_cases h106 : k < 169600
            · by_cases h103 : k < 164800
              · by_cases h102 : k < 163200
                · exact ⟨3232, by decide, slab101, by omega, by omega⟩
                · exact ⟨3264, by decide, slab102, by omega, by omega⟩
              · by_cases h104 : k < 166400
                · exact ⟨3296, by decide, slab103, by omega, by omega⟩
                · by_cases h105 : k < 168000
                  · exact ⟨3328, by decide, slab104, by omega, by omega⟩
                  · exact ⟨3360, by decide, slab105, by omega, by omega⟩
            · by_cases h108 : k < 172800
              · by_cases h107 : k < 171200
                · exact ⟨3392, by decide, slab106, by omega, by omega⟩
                · exact ⟨3424, by decide, slab107, by omega, by omega⟩
              · by_cases h109 : k < 174400
                · exact ⟨3456, by decide, slab108, by omega, by omega⟩
                · by_cases h110 : k < 176000
                  · exact ⟨3488, by decide, slab109, by omega, by omega⟩
                  · exact ⟨3520, by decide, slab110, by omega, by omega⟩
          · by_cases h116 : k < 185600
            · by_cases h113 : k < 180800
              · by_cases h112 : k < 179200
                · exact ⟨3552, by decide, slab111, by omega, by omega⟩
                · exact ⟨3584, by decide, slab112, by omega, by omega⟩
              · by_cases h114 : k < 182400
                · exact ⟨3616, by decide, slab113, by omega, by omega⟩
                · by_cases h115 : k < 184000
                  · exact ⟨3648, by decide, slab114, by omega, by omega⟩
                  · exact ⟨3680, by decide, slab115, by omega, by omega⟩
            · by_cases h119 : k < 190400
              · by_cases h117 : k < 187200
                · exact ⟨3712, by decide, slab116, by omega, by omega⟩
                · by_cases h118 : k < 188800
                  · exact ⟨3744, by decide, slab117, by omega, by omega⟩
                  · exact ⟨3776, by decide, slab118, by omega, by omega⟩
              · by_cases h120 : k < 192000
                · exact ⟨3808, by decide, slab119, by omega, by omega⟩
                · by_cases h121 : k < 193600
                  · exact ⟨3840, by decide, slab120, by omega, by omega⟩
                  · exact ⟨3872, by decide, slab121, by omega, by omega⟩
      · by_cases h142 : k < 227200
        · by_cases h132 : k < 211200
          · by_cases h127 : k < 203200
            · by_cases h124 : k < 198400
              · by_cases h123 : k < 196800
                · exact ⟨3904, by decide, slab122, by omega, by omega⟩
                · exact ⟨3936, by decide, slab123, by omega, by omega⟩
              · by_cases h125 : k < 200000
                · exact ⟨3968, by decide, slab124, by omega, by omega⟩
                · by_cases h126 : k < 201600
                  · exact ⟨4000, by decide, slab125, by omega, by omega⟩
                  · exact ⟨4032, by decide, slab126, by omega, by omega⟩
            · by_cases h129 : k < 206400
              · by_cases h128 : k < 204800
                · exact ⟨4064, by decide, slab127, by omega, by omega⟩
                · exact ⟨4096, by decide, slab128, by omega, by omega⟩
              · by_cases h130 : k < 208000
                · exact ⟨4128, by decide, slab129, by omega, by omega⟩
                · by_cases h131 : k < 209600
                  · exact ⟨4160, by decide, slab130, by omega, by omega⟩
                  · exact ⟨4192, by decide, slab131, by omega, by omega⟩
          · by_cases h137 : k < 219200
            · by_cases h134 : k < 214400
              · by_cases h133 : k < 212800
                · exact ⟨4224, by decide, slab132, by omega, by omega⟩
                · exact ⟨4256, by decide, slab133, by omega, by omega⟩
              · by_cases h135 : k < 216000
                · exact ⟨4288, by decide, slab134, by omega, by omega⟩
                · by_cases h136 : k < 217600
                  · exact ⟨4320, by decide, slab135, by omega, by omega⟩
                  · exact ⟨4352, by decide, slab136, by omega, by omega⟩
            · by_cases h139 : k < 222400
              · by_cases h138 : k < 220800
                · exact ⟨4384, by decide, slab137, by omega, by omega⟩
                · exact ⟨4416, by decide, slab138, by omega, by omega⟩
              · by_cases h140 : k < 224000
                · exact ⟨4448, by decide, slab139, by omega, by omega⟩
                · by_cases h141 : k < 225600
                  · exact ⟨4480, by decide, slab140, by omega, by omega⟩
                  · exact ⟨4512, by decide, slab141, by omega, by omega⟩
        · by_cases h152 : k < 243200
          · by_cases h147 : k < 235200
            · by_cases h144 : k < 230400
              · by_cases h143 : k < 228800
                · exact ⟨4544, by decide, slab142, by omega, by omega⟩
                · exact ⟨4576, by decide, slab143, by omega, by omega⟩
              · by_cases h145 : k < 232000
                · exact ⟨4608, by decide, slab144, by omega, by omega⟩
                · by_cases h146 : k < 233600
                  · exact ⟨4640, by decide, slab145, by omega, by omega⟩
                  · exact ⟨4672, by decide, slab146, by omega, by omega⟩
            · by_cases h149 : k < 238400
              · by_cases h148 : k < 236800
                · exact ⟨4704, by decide, slab147, by omega, by omega⟩
                · exact ⟨4736, by decide, slab148, by omega, by omega⟩
              · by_cases h150 : k < 240000
                · exact ⟨4768, by decide, slab149, by omega, by omega⟩
                · by_cases h151 : k < 241600
                  · exact ⟨4800, by decide, slab150, by omega, by omega⟩
                  · exact ⟨4832, by decide, slab151, by omega, by omega⟩
          · by_cases h157 : k < 251200
            · by_cases h154 : k < 246400
              · by_cases h153 : k < 244800
                · exact ⟨4864, by decide, slab152, by omega, by omega⟩
                · exact ⟨4896, by decide, slab153, by omega, by omega⟩
              · by_cases h155 : k < 248000
                · exact ⟨4928, by decide, slab154, by omega, by omega⟩
                · by_cases h156 : k < 249600
                  · exact ⟨4960, by decide, slab155, by omega, by omega⟩
                  · exact ⟨4992, by decide, slab156, by omega, by omega⟩
            · by_cases h160 : k < 256000
              · by_cases h158 : k < 252800
                · exact ⟨5024, by decide, slab157, by omega, by omega⟩
                · by_cases h159 : k < 254400
                  · exact ⟨5056, by decide, slab158, by omega, by omega⟩
                  · exact ⟨5088, by decide, slab159, by omega, by omega⟩
              · by_cases h161 : k < 257600
                · exact ⟨5120, by decide, slab160, by omega, by omega⟩
                · by_cases h162 : k < 259200
                  · exact ⟨5152, by decide, slab161, by omega, by omega⟩
                  · exact ⟨5184, by decide, slab162, by omega, by omega⟩

  obtain ⟨b,hb,hv,h0,h1⟩ := pick
  exact v b hb hv k r hk h0 h1 hr

theorem certificate_exists : ∃ A T, Certificate A T := ⟨AA,TT,finish_cert finite_checked⟩

end Gap

theorem OMA.solution : OMA.R_oeis_a047802_R1_H2_R1_H3_R1.H2 := by
  obtain ⟨A, T, cert⟩ := Gap.certificate_exists
  exact Gap.interval_of_certificate A T cert
