import OMAStatements.S_mo_176134
import Mathlib

namespace OMA.P176134

open OMA.S_mo_176134 Finset

lemma S_full (N : ℕ) (ω : Fin N → Bool) : S N ω N = ∑ i, X (ω i) := by
  simp [S]

lemma X_sq (b : Bool) : X b ^ 2 = 1 := by cases b <;> norm_num [X]

lemma pair_sum (N : ℕ) (i j : Fin N) (hij : i ≠ j) :
    ∑ ω : Fin N → Bool, X (ω i) * X (ω j) = 0 := by
  let f : Fin N → Bool → ℝ := fun k b => if k = i ∨ k = j then X b else 1
  have e : ∀ ω : Fin N → Bool, X (ω i) * X (ω j) = ∏ k, f k (ω k) := by
    intro ω
    simp only [f]
    rw [Finset.prod_ite, prod_const_one, mul_one]
    have : (univ.filter fun k => k = i ∨ k = j) = {i, j} := by ext k; simp
    rw [this, prod_pair hij]
  calc ∑ ω : Fin N → Bool, X (ω i) * X (ω j) = ∑ ω : Fin N → Bool, ∏ k, f k (ω k) :=
        sum_congr rfl fun ω _ => e ω
    _ = ∏ k, ∑ b, f k b := (Fintype.prod_sum f).symm
    _ = 0 := by
        apply prod_eq_zero (mem_univ i)
        simp [f, X]

lemma ES2 (N : ℕ) : ∑ ω : Fin N → Bool, (∑ i, X (ω i)) ^ 2 = 2 ^ N * N := by
  have h1 : ∀ ω : Fin N → Bool, (∑ i, X (ω i)) ^ 2 = ∑ i, ∑ j, X (ω i) * X (ω j) := by
    intro ω; rw [sq, sum_mul_sum]
  rw [sum_congr rfl fun ω _ => h1 ω, sum_comm]
  have h2 : ∀ i : Fin N, ∑ ω : Fin N → Bool, ∑ j, X (ω i) * X (ω j) = 2 ^ N := by
    intro i
    rw [sum_comm, sum_eq_single i]
    · simp_rw [← sq, X_sq]; simp
    · intro j _ hj; exact pair_sum N i j (Ne.symm hj)
    · simp
  rw [sum_congr rfl fun i _ => h2 i]; simp; ring

lemma Ecos (N : ℕ) (t : ℝ) :
    ∑ ω : Fin N → Bool, Real.cos (t * ∑ i, X (ω i)) = (2 * Real.cos t) ^ N := by
  let g : Fin N → Bool → ℂ := fun _ b => Complex.exp (↑(t * X b) * Complex.I)
  have h : ∀ ω : Fin N → Bool, Real.cos (t * ∑ i, X (ω i)) = (∏ k, g k (ω k)).re := by
    intro ω
    have : (∏ k, g k (ω k)) = Complex.exp (↑(t * ∑ i, X (ω i)) * Complex.I) := by
      simp only [g]
      rw [← Complex.exp_sum]; congr 1; rw [mul_sum, Complex.ofReal_sum, sum_mul]
    rw [this, Complex.exp_ofReal_mul_I_re]
  have hb : ∀ k, ∑ b, g k b = ((2 * Real.cos t : ℝ) : ℂ) := by
    intro k
    simp only [g, Fintype.sum_bool, X]
    simp only [if_true, Bool.false_eq_true, if_false, mul_one, mul_neg]
    push_cast
    rw [Complex.cos.eq_1]
    rw [show (-(↑t : ℂ)) * Complex.I = -(↑t * Complex.I) by ring]
    ring
  calc ∑ ω : Fin N → Bool, Real.cos (t * ∑ i, X (ω i))
      = (∑ ω : Fin N → Bool, ∏ k, g k (ω k)).re := by
        rw [Complex.re_sum]; exact sum_congr rfl fun ω _ => h ω
    _ = (∏ k, ∑ b, g k b).re := by rw [(Fintype.prod_sum g).symm]
    _ = (2 * Real.cos t) ^ N := by
        simp_rw [hb]
        rw [prod_const, card_univ, Fintype.card_fin, ← Complex.ofReal_pow, Complex.ofReal_re]

lemma pw (x : ℝ) : 1 + Real.cos (Real.pi * x) ≤ 5 * |x ^ 2 - 1| := by
  wlog hx : 0 ≤ x generalizing x
  · have := this (-x) (by linarith); rwa [mul_neg, Real.cos_neg, neg_sq] at this
  have hc : Real.cos (Real.pi * x) = - Real.cos (Real.pi * (x - 1)) := by
    rw [show Real.pi * x = Real.pi * (x - 1) + Real.pi by ring, Real.cos_add_pi]
  have h1 : 1 - (Real.pi * (x - 1)) ^ 2 / 2 ≤ Real.cos (Real.pi * (x - 1)) :=
    Real.one_sub_sq_div_two_le_cos
  have h2 : -1 ≤ Real.cos (Real.pi * (x - 1)) := Real.neg_one_le_cos _
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hab : |x ^ 2 - 1| = |x - 1| * (x + 1) := by
    rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, abs_mul,
      abs_of_pos (by linarith : (0 : ℝ) < x + 1)]
  rw [hc, hab]
  have hd0 := abs_nonneg (x - 1)
  rcases le_or_gt (2 / 5) |x - 1| with h | h
  · nlinarith [mul_nonneg hd0 hx]
  · have hp2 : Real.pi ^ 2 < 10 := by nlinarith
    have e1 : (Real.pi * (x - 1)) ^ 2 ≤ 10 * |x - 1| ^ 2 := by
      rw [mul_pow, sq_abs]; nlinarith [sq_nonneg (x - 1)]
    have e2 : |x - 1| ^ 2 ≤ |x - 1| := by nlinarith
    nlinarith [mul_nonneg hd0 hx]

lemma pw2 (N : ℕ) (hN : 0 < N) (s : ℝ) :
    (N : ℝ) / 5 * (1 + Real.cos (Real.pi / Real.sqrt N * s)) ≤ |s ^ 2 - N| := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN'.le
  have h := pw (s / Real.sqrt N)
  have e1 : Real.pi / Real.sqrt N * s = Real.pi * (s / Real.sqrt N) := by ring
  have e2 : s ^ 2 - N = N * ((s / Real.sqrt N) ^ 2 - 1) := by
    rw [div_pow, hsq]; field_simp
  rw [e1, e2, abs_mul, abs_of_pos hN']
  nlinarith [mul_le_mul_of_nonneg_left h hN'.le]

lemma E_mono (N : ℕ) (f g : (Fin N → Bool) → ℝ) (h : ∀ ω, f ω ≤ g ω) : E N f ≤ E N g := by
  unfold E
  exact div_le_div_of_nonneg_right (sum_le_sum fun ω _ => h ω) (by positivity)

lemma part1 (N : ℕ) (hN : 4 ≤ N) : (N : ℝ) / 5 ≤ M N := by
  have hN0 : 0 < N := by omega
  have hE : E N (fun ω' => S N ω' N ^ 2) = N := by
    unfold E; simp_rw [S_full]; rw [ES2]; field_simp
  have hA : E N (fun ω => |(∑ i, X (ω i)) ^ 2 - N|) ≤ M N := by
    unfold M
    apply E_mono
    intro ω
    have := Finset.le_sup' (fun n => |S N ω n ^ 2 - E N (fun ω' => S N ω' n ^ 2)|)
      (mem_range.2 (Nat.lt_succ_self N))
    beta_reduce at this
    rwa [hE, S_full] at this
  refine le_trans ?_ hA
  unfold E
  rw [le_div_iff₀ (by positivity)]
  set t := Real.pi / Real.sqrt N
  have hs2 : 2 ≤ Real.sqrt N := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hs2
  have hct : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) ht1
  calc (N : ℝ) / 5 * 2 ^ N ≤ (N : ℝ) / 5 * ∑ ω : Fin N → Bool, (1 + Real.cos (t * ∑ i, X (ω i))) := by
        rw [sum_add_distrib, Ecos]
        have : (0 : ℝ) ≤ (2 * Real.cos t) ^ N := by positivity
        simp
        nlinarith
    _ = ∑ ω : Fin N → Bool, (N : ℝ) / 5 * (1 + Real.cos (t * ∑ i, X (ω i))) := by rw [mul_sum]
    _ ≤ ∑ ω : Fin N → Bool, |(∑ i, X (ω i)) ^ 2 - N| :=
        sum_le_sum fun ω _ => pw2 N hN0 _

end OMA.P176134

open OMA.P176134 in
theorem OMA.solution : type_of% @OMA.S_mo_176134.main := by
  refine ⟨part1, ?_⟩
  rintro ⟨C, hC⟩
  set N := ⌈25 * C ^ 2⌉₊ + 4 with hNdef
  have h1 := part1 N (by omega)
  have h2 := hC N
  have hN' : (0 : ℝ) < N := by positivity
  have hr : 0 < Real.sqrt N := Real.sqrt_pos.2 hN'
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN'.le
  have hc : 25 * C ^ 2 < N := by
    have := Nat.le_ceil (25 * C ^ 2)
    rw [hNdef]; push_cast; linarith
  have h3 : Real.sqrt N ≤ 5 * C := by nlinarith
  have h4 : Real.sqrt N ^ 2 ≤ 25 * C ^ 2 := by nlinarith
  linarith
