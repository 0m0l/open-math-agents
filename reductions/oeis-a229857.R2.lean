import OMAStatements.S_oeis_a229857

/-!
Work at the rational cutoff x = 2^(2^n)/(3r+1) for r = 2^(n+2).
A lower bound on theta in the class 1+r modulo 2r suffices.
Compare log p with m log 2 - log 3 and keep the gap after rounding.
-/

namespace OMA.R_oeis_a229857_R2

open Finset OMA.S_oeis_a229857

private theorem scale {n : ℕ} (h : 6 ≤ n) :
    56 ≤ m n ∧ n+2 ≤ m n ∧ m n ≤ 2*(m n-n-2) := by
  have g : 3*(n+2)+40 ≤ 2^n := by
    induction n, h using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  unfold m
  omega

private theorem margin {n : ℕ} (hn : 6 ≤ n) :
    40*((m n : ℝ)*Real.log 2)^2 < (2 : ℝ)^(m n-n-2) := by
  obtain ⟨hl,_,he⟩ := scale hn
  have pow (j : ℕ) (hj : 28 ≤ j) : 160*j^2 < 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ 2 j]
      nlinarith [Nat.mul_le_mul_right j hj]
  let k := m n-n-2
  have cmp : 40*(m n)^2 < 2^k := by
    have hu : m n ≤ 2*k := he
    have g := pow k (by omega)
    nlinarith
  have h0 := Real.log_two_gt_d9
  have h1 := Real.log_two_lt_d9
  have h2 : (m n : ℝ)*Real.log 2 ≤ m n := by
    simpa using mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith) (Nat.cast_nonneg (α := ℝ) (m n))
  calc
    _ ≤ 40*(m n : ℝ)^2 := by gcongr
    _ < _ := by exact_mod_cast cmp

private theorem bound {n p : ℕ} (hn : 6 ≤ n)
    (hp : p ≤ (2^(2^n)+1)/(3*2^(n+2)+1)) (h : p.Prime) :
    Real.log p ≤ (m n : ℝ)*Real.log 2 - Real.log 3 := by
  have t := (Nat.le_div_iff_mul_le (by positivity : 0 < 3*2^(n+2)+1)).mp hp
  have v := h.pos
  have le : 3*p*2^(n+2) ≤ 2^(2^n) := by nlinarith
  have ds : m n+(n+2) = 2^n := by
    have hh := (scale hn).1
    unfold m at *
    omega
  have pp : 3*p ≤ 2^(m n) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(n+2))
    rw [← pow_add,ds]
    exact le
  have log := Real.log_le_log (by positivity : 0 < (3 : ℝ)*p)
    (by exact_mod_cast pp : (3 : ℝ)*p ≤ 2^(m n))
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at log
  linarith

/-- Enough prime witnesses in the first progression. -/
def H1 : Prop := 5044 ≤ f 5

/-- Relative error allowed for the Chebyshev sum is 1.05 divided by m log 2,
using the slightly enlarged reference point 2^m/3. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    ((m n : ℝ)*Real.log 2 - 1.05) * 2^(m n-n-2) ≤
    3*((m n : ℝ)*Real.log 2) *
      ∑ p ∈ (Icc (2^(n+2)+1) ((2^(2^n)+1)/(3*2^(n+2)+1))).filter
        (fun p : ℕ => p.Prime ∧ 2^(n+2) ∣ p-1 ∧ Odd ((p-1)/2^(n+2))), Real.log p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229857.main := by
  intro small weighted n hn
  have l8 : Real.log 8 = 3*Real.log 2 := by
    rw [show (8 : ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num
  have l2 := Real.log_two_gt_d9
  have lp : 0 < Real.log 2 := by linarith
  apply Int.cast_lt (R := ℝ) |>.mp
  rw [Int.cast_natCast]
  unfold a
  refine lt_of_le_of_lt (round_le_add_half _) ?_
  rw [l8]
  rcases eq_or_lt_of_le hn with rfl|hn
  · have lo : (5044 : ℝ) ≤ f 5 := by exact_mod_cast (show 5044 ≤ f 5 from small)
    refine lt_of_lt_of_le ?_ lo
    rw [show m 5 = 25 by rfl]
    norm_num
    field_simp
    linarith
  have h6 : 6 ≤ n := hn
  let w := (m n : ℝ)*Real.log 2
  let T := (2 : ℝ)^(m n-n-2)
  have wbig : 37 < w := by
    have h : (56 : ℝ) ≤ m n := by exact_mod_cast (scale h6).1
    unfold w
    nlinarith
  let s := (Icc (2^(n+2)+1) ((2^(2^n)+1)/(3*2^(n+2)+1))).filter
        (fun p : ℕ => p.Prime ∧ 2^(n+2) ∣ p-1 ∧ Odd ((p-1)/2^(n+2)))
  have cap : (∑ p ∈ s, Real.log p) ≤ (f n : ℝ)*(w-1.09) := by
    have each (p : ℕ) (hp : p ∈ s) : Real.log p ≤ w-1.09 := by
      obtain ⟨ht,pr,_⟩ := mem_filter.mp hp
      have := bound h6 (mem_Icc.mp ht).2 pr
      unfold w
      linarith [Real.log_three_gt_d9]
    change (∑ p ∈ s, Real.log p) ≤ (s.card : ℝ)*(w-1.09)
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum each
  have pos : 0 < w := by linarith
  have comb : (w-1.05)*T ≤ 3*w*((f n : ℝ)*(w-1.09)) :=
    (weighted n h6).trans (mul_le_mul_of_nonneg_left cap (by positivity))
  rw [show (m n : ℝ)*(3*Real.log 2) = 3*w by unfold w; ring]
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity : 0 < 3*w)]
  have gap : 40*w^2 < T := margin h6
  by_contra! h
  have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ w-1.09 by linarith)
  nlinarith only [h',gap,comb,pos]

end OMA.R_oeis_a229857_R2
