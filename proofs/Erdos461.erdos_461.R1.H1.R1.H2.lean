-- Credit: @longvvy
import OMAReductions.R_Erdos461_erdos_461_R1_H1_R1
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Proof of `Erdos461.erdos_461.R1.H1.R1.H2`

For each fixed `q ≥ 3` and `t^(q-1) ≤ n ≤ t^q`, we count integers in `[n+1, n+t]`
divisible by a product `d` of `2q` distinct primes in `(t^a, t^b]`, where
`a = (1 + ξ) / (2q)`, `b = (1 + 2ξ) / (2q)`, and `ξ = 1 / (100 (2^q - 2))`.
The main term is bounded below by an elementary Mertens estimate plus Maclaurin's
inequality, while the sawtooth error term is controlled by an explicit piecewise-linear
Fourier majorant, a dyadic bilinear Cauchy–Schwarz split `d = r * v`, and a
self-contained van der Corput `q`-th derivative test (via discrete Kusmin–Landau and
the Weyl A-process).
-/

namespace HeliumErdos461H2

open scoped BigOperators Nat
open Finset Filter Real Complex

/- Section 1: Character `e(x) = exp(2πi x)` and sawtooth `ψ(x) = fract(x) - 1/2` -/

noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

noncomputable def ψ (x : ℝ) : ℝ :=
  Int.fract x - 1 / 2

@[simp] lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma e_zero : e 0 = 1 := by
  simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma e_sub (x y : ℝ) : e (x - y) = e x * starRingEnd ℂ (e y) := by
  unfold e
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  have := e_sub 0 x
  simpa [e_zero] using this

lemma e_int (n : ℤ) : e (n : ℝ) = 1 := by
  unfold e
  have h : 2 * Real.pi * Complex.I * ((n : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma e_add_int (x : ℝ) (n : ℤ) : e (x + n) = e x := by
  rw [e_add, e_int, mul_one]

lemma e_sub_int (x : ℝ) (n : ℤ) : e (x - n) = e x := by
  simpa [sub_eq_add_neg] using e_add_int x (-n)

lemma e_eq_cos_add_sin (x : ℝ) :
    e x = (Real.cos (2 * Real.pi * x) : ℂ) + (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I := by
  unfold e
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma e_sub_one_eq (x : ℝ) :
    e x - 1 = 2 * Complex.I * (Real.sin (Real.pi * x) : ℂ) *
      ((Real.cos (Real.pi * x) : ℂ) + (Real.sin (Real.pi * x) : ℂ) * Complex.I) := by
  rw [e_eq_cos_add_sin]
  have hc : Real.cos (2 * Real.pi * x) = Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2 := by
    have := Real.cos_two_mul' (Real.pi * x)
    rwa [show 2 * (Real.pi * x) = 2 * Real.pi * x by ring] at this
  have hs : Real.sin (2 * Real.pi * x) = 2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) := by
    have := Real.sin_two_mul (Real.pi * x)
    rwa [show 2 * (Real.pi * x) = 2 * Real.pi * x by ring] at this
  have h1 : (Real.cos (Real.pi * x) : ℂ) ^ 2 + (Real.sin (Real.pi * x) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi * x)
  rw [hc, hs]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  calc (Real.cos (Real.pi * x) : ℂ) ^ 2 - (Real.sin (Real.pi * x) : ℂ) ^ 2 +
        2 * (Real.sin (Real.pi * x) : ℂ) * (Real.cos (Real.pi * x) : ℂ) * Complex.I - 1
      = -2 * (Real.sin (Real.pi * x) : ℂ) ^ 2 +
        2 * (Real.sin (Real.pi * x) : ℂ) * (Real.cos (Real.pi * x) : ℂ) * Complex.I := by
        linear_combination h1
    _ = 2 * Complex.I * (Real.sin (Real.pi * x) : ℂ) *
        ((Real.cos (Real.pi * x) : ℂ) + (Real.sin (Real.pi * x) : ℂ) * Complex.I) := by
        ring_nf; rw [Complex.I_sq]; ring

lemma norm_e_sub_one (x : ℝ) : ‖e x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  rw [e_sub_one_eq]
  have hunit : ‖(Real.cos (Real.pi * x) : ℂ) + (Real.sin (Real.pi * x) : ℂ) * Complex.I‖ = 1 := by
    have he : Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I) =
        (Real.cos (Real.pi * x) : ℂ) + (Real.sin (Real.pi * x) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [← he, Complex.norm_exp_ofReal_mul_I]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, hunit]

lemma norm_e_sub_one_le (x : ℝ) : ‖e x - 1‖ ≤ 2 * Real.pi * |x| := by
  rw [norm_e_sub_one]
  have := Real.abs_sin_le_abs (x := Real.pi * x)
  rw [abs_mul, abs_of_pos Real.pi_pos] at this
  linarith

lemma inv_e_sub_one {x : ℝ} (hsin : Real.sin (Real.pi * x) ≠ 0) :
    (e x - 1)⁻¹ = -(1 / 2 : ℂ) - (Complex.I / 2) * (Real.cot (Real.pi * x) : ℂ) := by
  apply inv_eq_of_mul_eq_one_right
  rw [e_sub_one_eq, Real.cot_eq_cos_div_sin]
  have hsinC : (Real.sin (Real.pi * x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have h1 : (Real.cos (Real.pi * x) : ℂ) ^ 2 + (Real.sin (Real.pi * x) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi * x)
  simp only [Complex.ofReal_div]
  field_simp [hsinC]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI]; ring
  ring_nf
  rw [hI, hI3]
  linear_combination h1

lemma norm_sum_e_neg {α : Type*} (s : Finset α) (f : α → ℝ) :
    ‖∑ n ∈ s, e (-f n)‖ = ‖∑ n ∈ s, e (f n)‖ := by
  have : ∑ n ∈ s, e (-f n) = starRingEnd ℂ (∑ n ∈ s, e (f n)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun n _ => e_neg (f n)
  rw [this, Complex.norm_conj]

lemma sum_e_add_const {α : Type*} (s : Finset α) (f : α → ℝ) (c : ℝ) :
    ‖∑ n ∈ s, e (f n + c)‖ = ‖∑ n ∈ s, e (f n)‖ := by
  have : ∑ n ∈ s, e (f n + c) = e c * ∑ n ∈ s, e (f n) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [e_add, mul_comm]
  rw [this, norm_mul, norm_e, one_mul]

lemma e_shift_int {α : Type*} (s : Finset α) (f : α → ℝ) (k : ℤ) :
    ∑ n ∈ s, e (f n - k) = ∑ n ∈ s, e (f n) :=
  Finset.sum_congr rfl fun n _ => e_sub_int (f n) k

/- Section 2: Elementary Mertens and Maclaurin lower bounds -/

lemma log_factorial_le (m : ℕ) :
    Real.log (m ! : ℝ) ≤ (m : ℝ) * Real.log m := by
  have hfac : (m ! : ℝ) ≤ (m : ℝ) ^ m := by
    exact_mod_cast Nat.factorial_le_pow m
  have hpos : (0 : ℝ) < (m ! : ℝ) := by positivity
  calc Real.log (m ! : ℝ) ≤ Real.log ((m : ℝ) ^ m) := Real.log_le_log hpos hfac
    _ = (m : ℝ) * Real.log m := Real.log_pow (m : ℝ) m

lemma log_factorial_ge (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) * Real.log m - m ≤ Real.log (m ! : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    have hstep : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have hdiv : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
        push_cast; field_simp
      rw [hdiv]
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (k : ℝ))]
    have hmul : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
      calc (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))
          ≤ (k : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hstep hkpos.le
        _ = 1 := by field_simp
    have hfac : ((k + 1)! : ℝ) = ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) := by
      push_cast [Nat.factorial_succ]; ring
    rw [hfac, Real.log_mul (by positivity) (by positivity)]
    push_cast at hmul ⊢
    linarith

lemma prime_dvd_choose_of_lt {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n)
    (h2 : k < p) (h3 : n - k < p) (h4 : p ≤ n) :
    p ∣ n.choose k := by
  have hdvd : p ∣ n.choose k * k ! * (n - k)! := by
    rw [Nat.choose_mul_factorial_mul_factorial hkn]
    exact hp.dvd_factorial.mpr h4
  have hn1 : ¬ p ∣ k ! := by rwa [hp.dvd_factorial, not_le]
  have hn2 : ¬ p ∣ (n - k)! := by rwa [hp.dvd_factorial, not_le]
  rcases hp.dvd_mul.mp hdvd with h | h
  · rcases hp.dvd_mul.mp h with h' | h'
    · exact h'
    · exact (hn1 h').elim
  · exact (hn2 h).elim

lemma prod_primes_dvd_of_forall_dvd (S : Finset ℕ) (n : ℕ)
    (hP : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, p ∣ n) :
    ∏ p ∈ S, p ∣ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq' : q.Prime := hP q (Finset.mem_insert_of_mem hq)
      exact (Nat.coprime_primes hp hq').mpr (fun heq => hps (heq ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd p (Finset.mem_insert_self p s))
      (ih (fun q hq => hP q (Finset.mem_insert_of_mem hq))
          (fun q hq => hd q (Finset.mem_insert_of_mem hq)))

lemma theta_Ioc_le_odd (k : ℕ) :
    ∑ p ∈ (Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime, Real.log p ≤ (k : ℝ) * Real.log 4 := by
  have hle_choose : (2 * k + 1).choose k ≤ 4 ^ k := by
    have hsum : (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) ≤ ∑ i ∈ range (2 * k + 2), (2 * k + 1).choose i := by
      rw [← Finset.sum_pair (by omega : k ≠ k + 1)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (by intro x hx; simp at hx ⊢; omega) (fun _ _ _ => Nat.zero_le _)
    have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
      rw [show 2 * k + 1 = k + (k + 1) by omega, Nat.choose_symm_add]
    have htot : ∑ i ∈ range (2 * k + 2), (2 * k + 1).choose i = 2 ^ (2 * k + 1) :=
      Nat.sum_range_choose (2 * k + 1)
    have hpow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
      rw [pow_succ, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
    omega
  have hdvd : ∏ p ∈ (Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime, p ∣ (2 * k + 1).choose k :=
    prod_primes_dvd_of_forall_dvd _ _ (fun _ hp => (Finset.mem_filter.mp hp).2) fun p hp => by
      obtain ⟨hmem, hpr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hmem
      exact prime_dvd_choose_of_lt hpr (by omega) (by omega) (by omega) hle
  have hpos : 0 < (2 * k + 1).choose k := Nat.choose_pos (by omega)
  have hple : (∏ p ∈ (Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime, p : ℕ) ≤ 4 ^ k :=
    (Nat.le_of_dvd hpos hdvd).trans hle_choose
  have hlog : Real.log ((∏ p ∈ (Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime, p : ℕ) : ℝ) ≤
      Real.log ((4 ^ k : ℕ) : ℝ) := by
    apply Real.log_le_log
    · exact_mod_cast Finset.prod_pos fun p hp => Nat.Prime.pos (Finset.mem_filter.mp hp).2
    · exact_mod_cast hple
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (Nat.Prime.ne_zero (Finset.mem_filter.mp hp).2)),
      Nat.cast_pow, Real.log_pow] at hlog
  simpa using hlog

lemma theta_Ioc_le_even (k : ℕ) :
    ∑ p ∈ (Finset.Ioc k (2 * k)).filter Nat.Prime, Real.log p ≤ (k : ℝ) * Real.log 4 := by
  have hdvd : ∏ p ∈ (Finset.Ioc k (2 * k)).filter Nat.Prime, p ∣ k.centralBinom :=
    prod_primes_dvd_of_forall_dvd _ _ (fun _ hp => (Finset.mem_filter.mp hp).2) fun p hp => by
      obtain ⟨hmem, hpr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hmem
      exact prime_dvd_choose_of_lt hpr (by omega) (by omega) (by omega) hle
  have hpos : 0 < k.centralBinom := Nat.centralBinom_pos k
  have hple : (∏ p ∈ (Finset.Ioc k (2 * k)).filter Nat.Prime, p : ℕ) ≤ 4 ^ k :=
    (Nat.le_of_dvd hpos hdvd).trans (Nat.centralBinom_le_four_pow k)
  have hlog : Real.log ((∏ p ∈ (Finset.Ioc k (2 * k)).filter Nat.Prime, p : ℕ) : ℝ) ≤
      Real.log ((4 ^ k : ℕ) : ℝ) := by
    apply Real.log_le_log
    · exact_mod_cast Finset.prod_pos fun p hp => Nat.Prime.pos (Finset.mem_filter.mp hp).2
    · exact_mod_cast hple
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (Nat.Prime.ne_zero (Finset.mem_filter.mp hp).2)),
      Nat.cast_pow, Real.log_pow] at hlog
  simpa using hlog

lemma theta_le (m : ℕ) :
    ∑ p ∈ (Finset.Iic m).filter Nat.Prime, Real.log p ≤ 2 * Real.log 4 * (m : ℝ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    by_cases hm1 : m ≤ 1
    · have hempty : (Finset.Iic m).filter Nat.Prime = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.notMem_empty, iff_false]
        rintro ⟨hle, hp⟩; have := hp.two_le; omega
      rw [hempty, Finset.sum_empty]
      positivity
    · by_cases heven : m % 2 = 0
      · set k := m / 2 with hk_def
        have hm_eq : m = 2 * k := by omega
        have hklt : k < m := by omega
        have hsplit : (Finset.Iic m).filter Nat.Prime =
            (Finset.Iic k).filter Nat.Prime ∪ (Finset.Ioc k (2 * k)).filter Nat.Prime := by
          ext p; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc, Finset.mem_union]
          constructor
          · rintro ⟨hle, hp⟩; by_cases hpk : p ≤ k
            · exact Or.inl ⟨hpk, hp⟩
            · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
          · rintro (⟨hle, hp⟩ | ⟨⟨_, hle⟩, hp⟩) <;> exact ⟨by omega, hp⟩
        have hdisj : Disjoint ((Finset.Iic k).filter Nat.Prime) ((Finset.Ioc k (2 * k)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc] at h1 h2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have h1 := ih k hklt
        have h2 := theta_Ioc_le_even k
        have hmcast : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hm_eq
        rw [hmcast]; nlinarith
      · set k := m / 2 with hk_def
        have hm_eq : m = 2 * k + 1 := by omega
        have hklt : k + 1 < m := by omega
        have hsplit : (Finset.Iic m).filter Nat.Prime =
            (Finset.Iic (k + 1)).filter Nat.Prime ∪ (Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime := by
          ext p; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc, Finset.mem_union]
          constructor
          · rintro ⟨hle, hp⟩; by_cases hpk : p ≤ k + 1
            · exact Or.inl ⟨hpk, hp⟩
            · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
          · rintro (⟨hle, hp⟩ | ⟨⟨_, hle⟩, hp⟩) <;> exact ⟨by omega, hp⟩
        have hdisj : Disjoint ((Finset.Iic (k + 1)).filter Nat.Prime)
            ((Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc] at h1 h2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have h1 := ih (k + 1) hklt
        have h2 := theta_Ioc_le_odd k
        have hmcast : (m : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hm_eq
        push_cast at h1
        rw [hmcast]; nlinarith

lemma sum_log_div_mul_pred_le (m : ℕ) :
    ∑ n ∈ Finset.Icc 2 m, Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 8 := by
  have hterm : ∀ n ∈ Finset.Icc 2 m,
      Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤
        8 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
    intro n hn
    obtain ⟨hn2, _⟩ := Finset.mem_Icc.mp hn
    have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hn1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsn1 : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
    have hlog : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hsn
      rw [Real.log_sqrt (by linarith)] at this
      linarith
    have hstep1 : Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 4 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      have hden : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by linarith)
      rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
      calc Real.log (n : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ))
          ≤ (2 * Real.sqrt (n : ℝ)) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by gcongr
        _ = 2 * (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = 2 * (n : ℝ) ^ 2 := by rw [hsq]; ring
        _ ≤ 4 * ((n : ℝ) * ((n : ℝ) - 1)) := by nlinarith
    have hstep2 : 1 / (2 * (n : ℝ) * Real.sqrt (n : ℝ)) ≤
        1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ) := by
      have hdiff : 1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ) =
          1 / (Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1))) := by
        have hrat : (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) = 1 := by
          have hs1 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
          have hs2 : Real.sqrt ((n : ℝ) - 1) ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt (by linarith)
          nlinarith
        field_simp [hsn.ne', hsn1.ne']
        nlinarith
      rw [hdiff]
      apply one_div_le_one_div_of_le (by positivity)
      have hle : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by linarith)
      calc Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1))
          ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ)) := by gcongr
        _ = 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by rw [hsq]; ring
    rw [hn1_eq]
    have h8 : 8 * (1 / (2 * (n : ℝ) * Real.sqrt (n : ℝ))) = 4 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
    linarith [hstep1, mul_le_mul_of_nonneg_left hstep2 (by norm_num : (0 : ℝ) ≤ 8), h8]
  calc ∑ n ∈ Finset.Icc 2 m, Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))
      ≤ ∑ n ∈ Finset.Icc 2 m, 8 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 8 * ∑ n ∈ Finset.Icc 2 m, (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 8 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        clear hterm
        induction m with
        | zero => simp
        | succ k ih =>
          by_cases hk : k < 2
          · interval_cases k <;> norm_num
          · have hsplit : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
              ext x; simp; omega
            have hnotmem : k + 1 ∉ Finset.Icc 2 k := by simp
            -- Use direct telescoping formula
            have htele : ∀ j : ℕ, 1 ≤ j →
                ∑ n ∈ Finset.Icc 2 j, (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) =
                  1 - 1 / Real.sqrt (j : ℝ) := by
              intro j hj
              induction j, hj using Nat.le_induction with
              | base => norm_num
              | succ r hr ihr =>
                have hs : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
                  ext x; simp; omega
                rw [hs, Finset.sum_insert (by simp), ihr]
                have : (r + 1 - 1 : ℕ) = r := by omega
                rw [this]; ring
            rw [htele (k + 1) (by omega)]
            have : 0 ≤ 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by positivity
            linarith
    _ = 8 := by norm_num

lemma log_factorial_eq_sum_primes (m : ℕ) :
    Real.log (m ! : ℝ) = ∑ p ∈ (Finset.Iic m).filter Nat.Prime,
      (∑ i ∈ Finset.Ico 1 (m + 1), (m / p ^ i : ℕ) : ℝ) * Real.log p := by
  have hfac_ne : m ! ≠ 0 := Nat.factorial_ne_zero m
  have hprod : m ! = ∏ p ∈ (m !).primeFactors, p ^ ((m !).factorization p) := by
    have := Nat.prod_factorization_pow_eq_self hfac_ne
    simpa [Finsupp.prod, Nat.support_factorization] using this.symm
  have hsub : (m !).primeFactors ⊆ (Finset.Iic m).filter Nat.Prime := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ?_, hp.1⟩
    exact hp.1.dvd_factorial.mp hp.2.1
  have hval : Real.log (m ! : ℝ) = ∑ p ∈ (Finset.Iic m).filter Nat.Prime,
      ((m !).factorization p : ℝ) * Real.log p := by
    conv_lhs => rw [hprod]
    rw [Nat.cast_prod, Real.log_prod]
    · rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Nat.cast_pow, Real.log_pow]
      · intro p _ hp
        have : (m !).factorization p = 0 := by
          rw [Nat.factorization_eq_zero_iff]
          right; left
          exact fun hdvd => hp (Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp ‹_›).2, hdvd, hfac_ne⟩)
        simp [this]
    · intro p hp
      have hpr := (Nat.mem_primeFactors.mp hp).1
      exact_mod_cast pow_ne_zero _ hpr.ne_zero
  rw [hval]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpr := (Finset.mem_filter.mp hp).2
  have hlog_lt : Nat.log p m < m + 1 := by
    calc Nat.log p m ≤ m := Nat.log_le_self p m
      _ < m + 1 := Nat.lt_succ_self m
  rw [Nat.factorization_factorial hpr hlog_lt]
  push_cast
  rfl

lemma sum_div_pow_tail_le {p m : ℕ} (hp : 2 ≤ p) :
    (∑ i ∈ Finset.Ico 2 (m + 1), (m / p ^ i : ℕ) : ℝ) ≤ (m : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hpr : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 : (∑ i ∈ Finset.Ico 2 (m + 1), (m / p ^ i : ℕ) : ℝ) ≤
      (m : ℝ) * ∑ i ∈ Finset.Ico 2 (m + 1), (1 / (p : ℝ)) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hd : ((m / p ^ i : ℕ) : ℝ) ≤ (m : ℝ) / (p : ℝ) ^ i := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self m (p ^ i)
    simpa [div_eq_mul_inv, inv_pow] using hd
  have hgeom : ∑ i ∈ Finset.Ico 2 (m + 1), (1 / (p : ℝ)) ^ i ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    have hsplit : ∑ i ∈ Finset.Ico 2 (m + 1), (1 / (p : ℝ)) ^ i =
        (1 / (p : ℝ)) ^ 2 * ∑ j ∈ range (m - 1), (1 / (p : ℝ)) ^ j := by
      by_cases hm : m < 2
      · have h1' : Finset.Ico 2 (m + 1) = ∅ := Finset.Ico_eq_empty (by omega)
        have h2' : m - 1 = 0 := by omega
        simp [h1', h2']
      · rw [Finset.mul_sum]
        refine Finset.sum_bij (fun i _ => i - 2) ?_ ?_ ?_ ?_
        · intro i hi; simp at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ heq; simp at hi₁ hi₂; omega
        · intro j hj; simp at hj; exact ⟨j + 2, by simp; omega, by omega⟩
        · intro i hi; simp at hi; rw [← pow_add]; congr 1; omega
    rw [hsplit]
    have hr : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    have hr1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hs : ∑ j ∈ range (m - 1), (1 / (p : ℝ)) ^ j ≤ 1 / (1 - 1 / (p : ℝ)) := by
      rw [geom_sum_eq hr1.ne]
      have : (1 - 1 / (p : ℝ)) > 0 := by linarith
      rw [show ((1 / (p : ℝ)) ^ (m - 1) - 1) / (1 / (p : ℝ) - 1) =
          (1 - (1 / (p : ℝ)) ^ (m - 1)) / (1 - 1 / (p : ℝ)) by
            have hne1 : (1 / (p : ℝ)) - 1 ≠ 0 := by linarith
            have hne2 : 1 - (1 / (p : ℝ)) ≠ 0 := by linarith
            set r : ℝ := 1 / (p : ℝ)
            field_simp [hne1, hne2]; ring]
      apply div_le_div_of_nonneg_right _ this.le
      linarith [pow_nonneg hr (m - 1)]
    calc (1 / (p : ℝ)) ^ 2 * ∑ j ∈ range (m - 1), (1 / (p : ℝ)) ^ j
        ≤ (1 / (p : ℝ)) ^ 2 * (1 / (1 - 1 / (p : ℝ))) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by field_simp
  calc (∑ i ∈ Finset.Ico 2 (m + 1), (m / p ^ i : ℕ) : ℝ)
      ≤ (m : ℝ) * ∑ i ∈ Finset.Ico 2 (m + 1), (1 / (p : ℝ)) ^ i := h1
    _ ≤ (m : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (m : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring

lemma mertens_lower (m : ℕ) (hm : 1 ≤ m) :
    Real.log m - 9 ≤ ∑ p ∈ (Finset.Iic m).filter Nat.Prime, Real.log p / p := by
  have hlogm : (m : ℝ) * Real.log m - m ≤ Real.log (m ! : ℝ) := log_factorial_ge m hm
  rw [log_factorial_eq_sum_primes m] at hlogm
  have hbound : ∑ p ∈ (Finset.Iic m).filter Nat.Prime,
      (∑ i ∈ Finset.Ico 1 (m + 1), (m / p ^ i : ℕ) : ℝ) * Real.log p ≤
      (m : ℝ) * ∑ p ∈ (Finset.Iic m).filter Nat.Prime, Real.log p / p + 8 * (m : ℝ) := by
    have hsplit : ∀ p ∈ (Finset.Iic m).filter Nat.Prime,
        (∑ i ∈ Finset.Ico 1 (m + 1), (m / p ^ i : ℕ) : ℝ) ≤
          (m : ℝ) / p + (m : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      intro p hp
      obtain ⟨hpm, hpr⟩ := Finset.mem_filter.mp hp
      have hpm' : p ≤ m := Finset.mem_Iic.mp hpm
      have h1mem : 1 ∈ Finset.Ico 1 (m + 1) := by simp; omega
      have hico : Finset.Ico 1 (m + 1) = insert 1 (Finset.Ico 2 (m + 1)) := by
        ext i; simp; omega
      rw [hico, Finset.sum_insert (by simp)]
      have hdiv1 : ((m / p ^ 1 : ℕ) : ℝ) ≤ (m : ℝ) / p := by
        simp only [pow_one]
        have hprpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        rw [le_div_iff₀ hprpos]
        exact_mod_cast Nat.div_mul_le_self m p
      linarith [sum_div_pow_tail_le (m := m) hpr.two_le]
    calc ∑ p ∈ (Finset.Iic m).filter Nat.Prime,
            (∑ i ∈ Finset.Ico 1 (m + 1), (m / p ^ i : ℕ) : ℝ) * Real.log p
        ≤ ∑ p ∈ (Finset.Iic m).filter Nat.Prime,
            ((m : ℝ) / p + (m : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log p :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hsplit p hp)
            (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le))
      _ = (m : ℝ) * ∑ p ∈ (Finset.Iic m).filter Nat.Prime, Real.log p / p +
          (m : ℝ) * ∑ p ∈ (Finset.Iic m).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
          simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (m : ℝ) * ∑ p ∈ (Finset.Iic m).filter Nat.Prime, Real.log p / p + (m : ℝ) * 8 := by
          gcongr
          calc ∑ p ∈ (Finset.Iic m).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
              ≤ ∑ n ∈ Finset.Icc 2 m, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro p hp
                  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
                  exact Finset.mem_Icc.mpr ⟨h2.two_le, Finset.mem_Iic.mp h1⟩
                · intro n hn _
                  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
                  exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
            _ ≤ 8 := sum_log_div_mul_pred_le m
      _ = (m : ℝ) * ∑ p ∈ (Finset.Iic m).filter Nat.Prime, Real.log p / p + 8 * (m : ℝ) := by ring
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  nlinarith

lemma mertens_upper (m : ℕ) (hm : 1 ≤ m) :
    ∑ p ∈ (Finset.Iic m).filter Nat.Prime, Real.log p / p ≤ Real.log m + 2 * Real.log 4 := by
  have hlogm : Real.log (m ! : ℝ) ≤ (m : ℝ) * Real.log m := log_factorial_le m
  rw [log_factorial_eq_sum_primes m] at hlogm
  have hbound : (m : ℝ) * ∑ p ∈ (Finset.Iic m).filter Nat.Prime, Real.log p / p -
      ∑ p ∈ (Finset.Iic m).filter Nat.Prime, Real.log p ≤
      ∑ p ∈ (Finset.Iic m).filter Nat.Prime,
        (∑ i ∈ Finset.Ico 1 (m + 1), (m / p ^ i : ℕ) : ℝ) * Real.log p := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpm, hpr⟩ := Finset.mem_filter.mp hp
    have hpm' : p ≤ m := Finset.mem_Iic.mp hpm
    have h1mem : 1 ∈ Finset.Ico 1 (m + 1) := by simp; omega
    have hge1 : ((m / p : ℕ) : ℝ) ≤ (∑ i ∈ Finset.Ico 1 (m + 1), (m / p ^ i : ℕ) : ℝ) := by
      have := Finset.single_le_sum (f := fun i => ((m / p ^ i : ℕ) : ℝ))
        (fun i _ => Nat.cast_nonneg _) h1mem
      simpa using this
    have hdiv_ge : (m : ℝ) / p - 1 ≤ ((m / p : ℕ) : ℝ) := by
      have hmod : m % p < p := Nat.mod_lt m hpr.pos
      have heq : (m : ℝ) = (p : ℝ) * (m / p : ℕ) + (m % p : ℕ) := by
        exact_mod_cast (Nat.div_add_mod m p).symm
      have hmodr : ((m % p : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hmod
      have hprpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      rw [sub_le_iff_le_add, div_le_iff₀ hprpos]
      linarith
    have hlognn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
    calc (m : ℝ) * (Real.log p / p) - Real.log p
        = ((m : ℝ) / p - 1) * Real.log p := by ring
      _ ≤ (∑ i ∈ Finset.Ico 1 (m + 1), (m / p ^ i : ℕ) : ℝ) * Real.log p :=
          mul_le_mul_of_nonneg_right (hdiv_ge.trans hge1) hlognn
  have hth := theta_le m
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  nlinarith

/-- Elementary symmetric polynomial `e_k(w)`. -/
def esym (P : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard k, ∏ p ∈ S, w p

lemma esym_upper (P : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) (k : ℕ) :
    ((k ! : ℕ) : ℝ) * esym P w k ≤ (∑ p ∈ P, w p) ^ k := by
  induction k with
  | zero => simp [esym]
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * esym P w (k + 1) ≤ esym P w k * (∑ p ∈ P, w p) := by
      have hlhs : ((k + 1 : ℕ) : ℝ) * esym P w (k + 1) =
          ∑ S ∈ P.powersetCard k, ∑ p ∈ P \ S, (∏ x ∈ S, w x) * w p := by
        have hsum_eq : ∑ T ∈ P.powersetCard (k + 1), ∑ p ∈ T, ∏ x ∈ T, w x =
            ∑ S ∈ P.powersetCard k, ∑ p ∈ P \ S, (∏ x ∈ S, w x) * w p := by
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_bij (fun ⟨T, p⟩ _ => ⟨T.erase p, p⟩) ?_ ?_ ?_ ?_
          · rintro ⟨T, p⟩ h
            simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h ⊢
            refine ⟨⟨Finset.erase_subset p T |>.trans h.1.1, ?_⟩, h.1.1 h.2, Finset.notMem_erase p T⟩
            rw [Finset.card_erase_of_mem h.2, h.1.2]; omega
          · rintro ⟨T₁, p₁⟩ h₁ ⟨T₂, p₂⟩ h₂ heq
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
            simp only [Finset.mem_sigma] at h₁ h₂
            obtain ⟨hTeq, hpeq⟩ := heq
            subst hpeq
            ext
            · rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, hTeq]
            · rfl
          · rintro ⟨S, p⟩ h
            simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h ⊢
            refine ⟨⟨insert p S, p⟩, ⟨⟨Finset.insert_subset h.2.1 h.1.1, ?_⟩, Finset.mem_insert_self p S⟩, ?_⟩
            · rw [Finset.card_insert_of_notMem h.2.2, h.1.2]
            · simp [Finset.erase_insert h.2.2]
          · rintro ⟨T, p⟩ h
            simp only [Finset.mem_sigma] at h
            rw [← Finset.mul_prod_erase T w h.2, mul_comm]
        calc ((k + 1 : ℕ) : ℝ) * esym P w (k + 1)
            = ∑ T ∈ P.powersetCard (k + 1), ((k + 1 : ℕ) : ℝ) * ∏ x ∈ T, w x := by
              unfold esym; rw [Finset.mul_sum]
          _ = ∑ T ∈ P.powersetCard (k + 1), ∑ p ∈ T, ∏ x ∈ T, w x := by
              refine Finset.sum_congr rfl fun T hT => ?_
              rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul]
          _ = ∑ S ∈ P.powersetCard k, ∑ p ∈ P \ S, (∏ x ∈ S, w x) * w p := hsum_eq
      rw [hlhs, esym, Finset.sum_mul]
      refine Finset.sum_le_sum fun S hS => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p hp _ =>
        mul_nonneg (Finset.prod_nonneg fun x hx => hw x ((Finset.mem_powersetCard.mp hS).1 hx)) (hw p hp)
    have hS1 : 0 ≤ ∑ p ∈ P, w p := Finset.sum_nonneg hw
    calc (((k + 1)! : ℕ) : ℝ) * esym P w (k + 1)
        = ((k ! : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * esym P w (k + 1)) := by
          push_cast [Nat.factorial_succ]; ring
      _ ≤ ((k ! : ℕ) : ℝ) * (esym P w k * ∑ p ∈ P, w p) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (((k ! : ℕ) : ℝ) * esym P w k) * ∑ p ∈ P, w p := by ring
      _ ≤ (∑ p ∈ P, w p) ^ k * ∑ p ∈ P, w p := mul_le_mul_of_nonneg_right ih hS1
      _ = (∑ p ∈ P, w p) ^ (k + 1) := by ring

lemma esym_lower (P : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) (k : ℕ) :
    (∑ p ∈ P, w p) ^ k - ((k ! : ℕ) : ℝ) * esym P w k ≤
      ((k ^ 2 : ℕ) : ℝ) * (∑ p ∈ P, (w p) ^ 2) * (∑ p ∈ P, w p) ^ (k - 2) := by
  have hS1 : 0 ≤ ∑ p ∈ P, w p := Finset.sum_nonneg hw
  have hS2 : 0 ≤ ∑ p ∈ P, (w p) ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  induction k with
  | zero => simp [esym]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [esym, Nat.zero_add, Nat.factorial_one, Nat.cast_one, one_mul, pow_one,
        Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk,
        Finset.prod_singleton, sub_self]
      positivity
    | succ m =>
      cases m with
      | zero =>
        -- k + 1 = 2: S₁^2 - 2 e₂ = ∑ w^2 ≤ 4 * S₂
        simp only [Nat.zero_add]
        have hsq : (∑ p ∈ P, w p) ^ 2 =
            (∑ p ∈ P, (w p) ^ 2) + 2 * esym P w 2 := by
          have hexp : (∑ p ∈ P, w p) ^ 2 = ∑ p ∈ P, ∑ q ∈ P, w p * w q := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
          have hpair : ∑ p ∈ P, ∑ q ∈ P, w p * w q =
              (∑ p ∈ P, (w p) ^ 2) + ∑ p ∈ P, ∑ q ∈ P.erase p, w p * w q := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [← Finset.add_sum_erase P (fun q => w p * w q) hp, sq]
          have htwo : ∑ p ∈ P, ∑ q ∈ P.erase p, w p * w q = 2 * esym P w 2 := by
            have hlhs : 2 * esym P w 2 = ∑ T ∈ P.powersetCard 2, ∑ p ∈ T, ∏ x ∈ T, w x := by
              unfold esym; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun T hT => ?_
              rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul]; push_cast; rfl
            rw [hlhs, Finset.sum_sigma', Finset.sum_sigma']
            refine Finset.sum_bij (fun ⟨p, q⟩ _ => ⟨{p, q}, p⟩) ?_ ?_ ?_ ?_
            · rintro ⟨p, q⟩ h
              simp only [Finset.mem_sigma, Finset.mem_erase] at h
              have hpq : p ≠ q := h.2.1.symm
              simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
              exact ⟨by intro x hx; simp at hx; rcases hx with rfl | rfl; exact h.1; exact h.2.2,
                Finset.card_pair hpq⟩
            · rintro ⟨p₁, q₁⟩ h₁ ⟨p₂, q₂⟩ h₂ heq
              simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
              obtain ⟨hset, hpeq⟩ := heq
              subst hpeq
              simp only [Finset.mem_sigma, Finset.mem_erase] at h₁ h₂
              have hq1_mem : q₁ ∈ ({p₁, q₂} : Finset ℕ) := hset ▸ (by simp)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq1_mem
              have : q₁ = q₂ := hq1_mem.resolve_left h₁.2.1
              subst this; rfl
            · rintro ⟨T, p⟩ h
              simp only [Finset.mem_sigma, Finset.mem_powersetCard] at h
              have hcard1 : (T.erase p).card = 1 := by rw [Finset.card_erase_of_mem h.2, h.1.2]
              obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard1
              have hq_mem : q ∈ T.erase p := hq_eq ▸ Finset.mem_singleton_self q
              have hTeq : T = {p, q} := by
                rw [← Finset.insert_erase h.2, hq_eq]
              refine ⟨⟨p, q⟩, ?_, ?_⟩
              · simp only [Finset.mem_sigma, Finset.mem_erase]
                exact ⟨h.1.1 h.2, (Finset.mem_erase.mp hq_mem).1, h.1.1 (Finset.mem_erase.mp hq_mem).2⟩
              · simp [hTeq]
            · rintro ⟨p, q⟩ h
              simp only [Finset.mem_sigma, Finset.mem_erase] at h
              rw [Finset.prod_pair h.2.1.symm]
          linarith
        have hf2 : (((1 + 1)! : ℕ) : ℝ) = 2 := by norm_num
        rw [hf2, show (1 + 1 : ℕ) = 2 by rfl, Nat.sub_self, pow_zero, mul_one]
        change (∑ p ∈ P, w p) ^ 2 - 2 * esym P w 2 ≤ (4 : ℝ) * ∑ p ∈ P, w p ^ 2
        nlinarith
      | succ m' =>
        set k := m' + 2 with hk_def
        have hsplit : esym P w k * ∑ p ∈ P, w p ≤
            ((k + 1 : ℕ) : ℝ) * esym P w (k + 1) + (∑ p ∈ P, (w p) ^ 2) * esym P w (k - 1) := by
          have hlhs : esym P w k * ∑ p ∈ P, w p =
              (∑ S ∈ P.powersetCard k, ∑ p ∈ P \ S, (∏ x ∈ S, w x) * w p) +
              (∑ S ∈ P.powersetCard k, ∑ p ∈ S, (∏ x ∈ S, w x) * w p) := by
            rw [esym, Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun S hS => ?_
            have hSP : S ⊆ P := (Finset.mem_powersetCard.mp hS).1
            rw [Finset.mul_sum, add_comm, ← Finset.sum_union Finset.disjoint_sdiff,
                Finset.union_sdiff_of_subset hSP]
          have hpart1 : ∑ S ∈ P.powersetCard k, ∑ p ∈ P \ S, (∏ x ∈ S, w x) * w p =
              ((k + 1 : ℕ) : ℝ) * esym P w (k + 1) := by
            have hsum_eq : ∑ T ∈ P.powersetCard (k + 1), ∑ p ∈ T, ∏ x ∈ T, w x =
                ∑ S ∈ P.powersetCard k, ∑ p ∈ P \ S, (∏ x ∈ S, w x) * w p := by
              rw [Finset.sum_sigma', Finset.sum_sigma']
              refine Finset.sum_bij (fun ⟨T, p⟩ _ => ⟨T.erase p, p⟩) ?_ ?_ ?_ ?_
              · rintro ⟨T, p⟩ h
                simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h ⊢
                refine ⟨⟨(Finset.erase_subset p T).trans h.1.1, ?_⟩, h.1.1 h.2, Finset.notMem_erase p T⟩
                rw [Finset.card_erase_of_mem h.2, h.1.2]; omega
              · rintro ⟨T₁, p₁⟩ h₁ ⟨T₂, p₂⟩ h₂ heq
                simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
                simp only [Finset.mem_sigma] at h₁ h₂
                obtain ⟨hTeq, hpeq⟩ := heq
                subst hpeq
                ext
                · rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, hTeq]
                · rfl
              · rintro ⟨S, p⟩ h
                simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h ⊢
                refine ⟨⟨insert p S, p⟩, ⟨⟨Finset.insert_subset h.2.1 h.1.1, ?_⟩, Finset.mem_insert_self p S⟩, ?_⟩
                · rw [Finset.card_insert_of_notMem h.2.2, h.1.2]
                · simp [Finset.erase_insert h.2.2]
              · rintro ⟨T, p⟩ h
                simp only [Finset.mem_sigma] at h
                rw [← Finset.mul_prod_erase T w h.2, mul_comm]
            symm
            calc ((k + 1 : ℕ) : ℝ) * esym P w (k + 1)
                = ∑ T ∈ P.powersetCard (k + 1), ((k + 1 : ℕ) : ℝ) * ∏ x ∈ T, w x := by
                  unfold esym; rw [Finset.mul_sum]
              _ = ∑ T ∈ P.powersetCard (k + 1), ∑ p ∈ T, ∏ x ∈ T, w x := by
                  refine Finset.sum_congr rfl fun T hT => ?_
                  rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul]
              _ = ∑ S ∈ P.powersetCard k, ∑ p ∈ P \ S, (∏ x ∈ S, w x) * w p := hsum_eq
          have hpart2 : ∑ S ∈ P.powersetCard k, ∑ p ∈ S, (∏ x ∈ S, w x) * w p ≤
              (∑ p ∈ P, (w p) ^ 2) * esym P w (k - 1) := by
            have hbij : ∑ S ∈ P.powersetCard k, ∑ p ∈ S, (∏ x ∈ S, w x) * w p =
                ∑ p ∈ P, (w p) ^ 2 * ∑ S' ∈ (P.erase p).powersetCard (k - 1), ∏ x ∈ S', w x := by
              rw [Finset.sum_sigma']
              have hrhs : ∑ p ∈ P, (w p) ^ 2 * ∑ S' ∈ (P.erase p).powersetCard (k - 1), ∏ x ∈ S', w x =
                  ∑ x ∈ P.sigma (fun p => (P.erase p).powersetCard (k - 1)), (w x.1) ^ 2 * ∏ y ∈ x.2, w y := by
                rw [Finset.sum_sigma]
                refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
              rw [hrhs]
              refine Finset.sum_bij (fun ⟨S, p⟩ _ => ⟨p, S.erase p⟩) ?_ ?_ ?_ ?_
              · rintro ⟨S, p⟩ h
                simp only [Finset.mem_sigma, Finset.mem_powersetCard] at h ⊢
                refine ⟨h.1.1 h.2, ?_, ?_⟩
                · intro x hx
                  exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, h.1.1 (Finset.mem_erase.mp hx).2⟩
                · rw [Finset.card_erase_of_mem h.2, h.1.2]
              · rintro ⟨S₁, p₁⟩ h₁ ⟨S₂, p₂⟩ h₂ heq
                simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
                simp only [Finset.mem_sigma] at h₁ h₂
                obtain ⟨hpeq, hSeq⟩ := heq
                subst hpeq
                ext
                · rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, hSeq]
                · rfl
              · rintro ⟨p, S'⟩ h
                simp only [Finset.mem_sigma, Finset.mem_powersetCard] at h ⊢
                have hpnot : p ∉ S' := fun hm => (Finset.mem_erase.mp (h.2.1 hm)).1 rfl
                refine ⟨⟨insert p S', p⟩, ⟨⟨Finset.insert_subset h.1 (fun x hx => (Finset.mem_erase.mp (h.2.1 hx)).2), ?_⟩,
                  Finset.mem_insert_self p S'⟩, ?_⟩
                · rw [Finset.card_insert_of_notMem hpnot, h.2.2]; omega
                · simp [Finset.erase_insert hpnot]
              · rintro ⟨S, p⟩ h
                simp only [Finset.mem_sigma] at h
                rw [← Finset.mul_prod_erase S w h.2]
                ring
            rw [hbij, Finset.sum_mul]
            refine Finset.sum_le_sum fun p _ => ?_
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.powersetCard_mono (Finset.erase_subset p P))
              fun S' hS' _ => Finset.prod_nonneg fun x hx => hw x ((Finset.mem_powersetCard.mp hS').1 hx)
          linarith
        have hfac_step : ((k ! : ℕ) : ℝ) * (esym P w k * ∑ p ∈ P, w p) ≤
            (((k + 1)! : ℕ) : ℝ) * esym P w (k + 1) +
              (k : ℝ) * (∑ p ∈ P, (w p) ^ 2) * (∑ p ∈ P, w p) ^ (k - 1) := by
          have hup := esym_upper P w hw (k - 1)
          have hfk : ((k ! : ℕ) : ℝ) = (k : ℝ) * (((k - 1)! : ℕ) : ℝ) := by
            have : k ! = k * (k - 1)! := by rw [hk_def]; simp [Nat.factorial_succ]
            exact_mod_cast this
          have hfk1 : (((k + 1)! : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * ((k ! : ℕ) : ℝ) := by
            exact_mod_cast Nat.factorial_succ k
          calc ((k ! : ℕ) : ℝ) * (esym P w k * ∑ p ∈ P, w p)
              ≤ ((k ! : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * esym P w (k + 1) +
                  (∑ p ∈ P, (w p) ^ 2) * esym P w (k - 1)) :=
                mul_le_mul_of_nonneg_left hsplit (Nat.cast_nonneg _)
            _ = (((k + 1)! : ℕ) : ℝ) * esym P w (k + 1) +
                (k : ℝ) * (∑ p ∈ P, (w p) ^ 2) * ((((k - 1)! : ℕ) : ℝ) * esym P w (k - 1)) := by
                rw [hfk1, hfk]; ring
            _ ≤ (((k + 1)! : ℕ) : ℝ) * esym P w (k + 1) +
                (k : ℝ) * (∑ p ∈ P, (w p) ^ 2) * (∑ p ∈ P, w p) ^ (k - 1) := by
                gcongr
        have hpow_eq : (∑ p ∈ P, w p) ^ (k - 2) * ∑ p ∈ P, w p = (∑ p ∈ P, w p) ^ (k - 1) := by
          rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
        have hcoeff : ((k ^ 2 : ℕ) : ℝ) + (k : ℝ) ≤ (((k + 1) ^ 2 : ℕ) : ℝ) := by
          push_cast; nlinarith
        calc (∑ p ∈ P, w p) ^ (k + 1) - (((k + 1)! : ℕ) : ℝ) * esym P w (k + 1)
            = ((∑ p ∈ P, w p) ^ k - ((k ! : ℕ) : ℝ) * esym P w k) * ∑ p ∈ P, w p +
              (((k ! : ℕ) : ℝ) * (esym P w k * ∑ p ∈ P, w p) -
                (((k + 1)! : ℕ) : ℝ) * esym P w (k + 1)) := by ring
          _ ≤ (((k ^ 2 : ℕ) : ℝ) * (∑ p ∈ P, (w p) ^ 2) * (∑ p ∈ P, w p) ^ (k - 2)) * ∑ p ∈ P, w p +
              (k : ℝ) * (∑ p ∈ P, (w p) ^ 2) * (∑ p ∈ P, w p) ^ (k - 1) := by
              gcongr; linarith
          _ = (((k ^ 2 : ℕ) : ℝ) + (k : ℝ)) * (∑ p ∈ P, (w p) ^ 2) * (∑ p ∈ P, w p) ^ (k - 1) := by
              rw [← hpow_eq]; ring
          _ ≤ (((k + 1) ^ 2 : ℕ) : ℝ) * (∑ p ∈ P, (w p) ^ 2) * (∑ p ∈ P, w p) ^ (k - 1) := by
              gcongr
          _ = (((k + 1) ^ 2 : ℕ) : ℝ) * (∑ p ∈ P, (w p) ^ 2) * (∑ p ∈ P, w p) ^ (k + 1 - 2) := by
              congr 2

/- Section 3: Smoothed sawtooth Fourier majorant/minorant -/

/-- Continuous 1-periodic piecewise-linear upper bound on `ψ(x)` matching `ψ(x)` on `[δ, 1)`. -/
noncomputable def sawtoothTop (δ : ℝ) (x : ℝ) : ℝ :=
  let u := Int.fract x
  if u ≤ δ then (u - 1 / 2) + (1 - u / δ) else u - 1 / 2

lemma psi_le_sawtoothTop {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : ψ x ≤ sawtoothTop δ x := by
  unfold ψ sawtoothTop
  dsimp only
  split_ifs with h
  · have : 0 ≤ 1 - Int.fract x / δ := by
      have : Int.fract x / δ ≤ 1 := (div_le_one hδ).mpr h
      linarith
    linarith
  · exact le_rfl

lemma sawtoothTop_periodic (δ : ℝ) : Function.Periodic (sawtoothTop δ) 1 := by
  intro x
  unfold sawtoothTop
  simp [Int.fract_add_one]

lemma sawtoothTop_eq_on_Icc {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    sawtoothTop δ x = if x ≤ δ then (x - 1 / 2) + (1 - x / δ) else x - 1 / 2 := by
  unfold sawtoothTop
  dsimp only
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · simp [Int.fract_one, hδ.le, hδ1.not_ge]; ring
  · rw [Int.fract_eq_self.mpr ⟨hx.1, hlt⟩]

lemma sawtoothTop_piece_continuousOn {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (fun x : ℝ => if x ≤ δ then (x - 1 / 2) + (1 - x / δ) else x - 1 / 2)
      (Set.Icc 0 1) := by
  refine ContinuousOn.if ?_ (by fun_prop) (by fun_prop)
  intro x hx
  have hxeq : x = δ := by
    have hfr := hx.2
    have hle : x ≤ δ := by
      have : x ∈ closure (Set.Iic δ) := hfr.1
      rwa [closure_Iic] at this
    have hge : δ ≤ x := by
      have : x ∉ interior (Set.Iic δ) := hfr.2
      rw [interior_Iic] at this
      exact le_of_not_gt this
    exact le_antisymm hle hge
  subst hxeq
  field_simp [hδ.ne']
  ring

noncomputable def sawtoothCoeff (δ : ℝ) (h : ℤ) : ℂ :=
  if h = 0 then ((δ / 2 : ℝ) : ℂ)
  else
    let ω : ℂ := -(2 * Real.pi * Complex.I * (h : ℂ))
    (Complex.exp (ω * (δ : ℂ)) - 1) / ((δ : ℂ) * ω ^ 2)

lemma norm_sawtoothCoeff_le_inv_abs {δ : ℝ} (hδ : 0 < δ) {h : ℤ} (hh : h ≠ 0) :
    ‖sawtoothCoeff δ h‖ ≤ 1 / (2 * Real.pi * |(h : ℝ)|) := by
  unfold sawtoothCoeff
  rw [if_neg hh]
  dsimp only
  set ω : ℂ := -(2 * Real.pi * Complex.I * (h : ℂ))
  have hωnorm : ‖ω‖ = 2 * Real.pi * |(h : ℝ)| := by
    simp only [ω, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_intCast, abs_of_pos Real.pi_pos]
  have hnum : ‖Complex.exp (ω * (δ : ℂ)) - 1‖ ≤ 2 * Real.pi * |(h : ℝ)| * δ := by
    have : Complex.exp (ω * (δ : ℂ)) = e (-(h : ℝ) * δ) := by
      unfold e; congr 1; simp only [ω]; push_cast; ring
    rw [this]
    calc ‖e (-(h : ℝ) * δ) - 1‖ ≤ 2 * Real.pi * |-(h : ℝ) * δ| := norm_e_sub_one_le _
      _ = 2 * Real.pi * |(h : ℝ)| * δ := by rw [abs_mul, abs_neg, abs_of_pos hδ]; ring
  have hden : ‖(δ : ℂ) * ω ^ 2‖ = δ * (2 * Real.pi * |(h : ℝ)|) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, norm_pow, hωnorm]
  rw [norm_div, hden]
  have hpos : 0 < 2 * Real.pi * |(h : ℝ)| := by
    have : (0 : ℝ) < |(h : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hh)
    positivity
  rw [div_le_div_iff₀ (by positivity) hpos]
  nlinarith

lemma norm_sawtoothCoeff_le_inv_sq {δ : ℝ} (hδ : 0 < δ) {h : ℤ} (hh : h ≠ 0) :
    ‖sawtoothCoeff δ h‖ ≤ 1 / (2 * Real.pi ^ 2 * δ * (h : ℝ) ^ 2) := by
  unfold sawtoothCoeff
  rw [if_neg hh]
  dsimp only
  set ω : ℂ := -(2 * Real.pi * Complex.I * (h : ℂ))
  have hωnorm : ‖ω‖ = 2 * Real.pi * |(h : ℝ)| := by
    simp only [ω, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_intCast, abs_of_pos Real.pi_pos]
  have hnum : ‖Complex.exp (ω * (δ : ℂ)) - 1‖ ≤ 2 := by
    have : Complex.exp (ω * (δ : ℂ)) = e (-(h : ℝ) * δ) := by
      unfold e; congr 1; simp only [ω]; push_cast; ring
    rw [this]
    calc ‖e (-(h : ℝ) * δ) - 1‖ ≤ ‖e (-(h : ℝ) * δ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp; norm_num
  have hden : ‖(δ : ℂ) * ω ^ 2‖ = 4 * Real.pi ^ 2 * δ * (h : ℝ) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, norm_pow, hωnorm,
        mul_pow, mul_pow, sq_abs]
    ring
  rw [norm_div, hden]
  have hpos : (0 : ℝ) < (h : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hh)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ Real.pi ^ 2 * δ * (h : ℝ) ^ 2 := by positivity
  nlinarith

lemma sawtoothCoeff_neg (δ : ℝ) (h : ℤ) :
    sawtoothCoeff δ (-h) = starRingEnd ℂ (sawtoothCoeff δ h) := by
  unfold sawtoothCoeff
  by_cases hh : h = 0
  · subst hh; simp only [neg_zero, ↓reduceIte, Complex.conj_ofReal]
  · have hnh : -h ≠ 0 := neg_ne_zero.mpr hh
    rw [if_neg hnh, if_neg hh]
    simp only [Int.cast_neg, map_div₀, map_sub, map_one, ← Complex.exp_conj, map_mul, map_pow,
      map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    congr 1 <;> ring

lemma sawtoothTop_fourierCoeff {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (h : ℤ) :
    fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (fun x => (sawtoothTop δ x : ℂ)) h =
      sawtoothCoeff δ h := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, one_div, inv_one, one_smul]
  have hcong : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      (fourier (-h) (x : AddCircle (1 : ℝ))) • (sawtoothTop δ x : ℂ) =
        ((if x ≤ δ then (x - 1 / 2) + (1 - x / δ) else x - 1 / 2 : ℝ) : ℂ) * e (-(h : ℝ) * x) := by
    intro x hx
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le (by norm_num)] at hx
    rw [sawtoothTop_eq_on_Icc hδ hδ1 hx', smul_eq_mul, mul_comm]
    congr 1
    rw [fourier_coe_apply]
    unfold e
    congr 1; push_cast; ring
  have hce : ∫ x in (0 : ℝ)..1, (fourier (T := (1 : ℝ)) (-h) (x : AddCircle (1 : ℝ))) • (sawtoothTop δ x : ℂ) =
      ∫ x in (0 : ℝ)..1, ((if x ≤ δ then (x - 1 / 2) + (1 - x / δ) else x - 1 / 2 : ℝ) : ℂ) * e (-(h : ℝ) * x) :=
    intervalIntegral.integral_congr hcong
  trans (∫ x in (0 : ℝ)..1, ((if x ≤ δ then (x - 1 / 2) + (1 - x / δ) else x - 1 / 2 : ℝ) : ℂ) * e (-(h : ℝ) * x))
  · exact (by simpa [sub_zero] using hce)
  have hsplit : ∫ x in (0 : ℝ)..1,
      ((if x ≤ δ then (x - 1 / 2) + (1 - x / δ) else x - 1 / 2 : ℝ) : ℂ) * e (-(h : ℝ) * x) =
      (∫ x in (0 : ℝ)..1, ((x - 1 / 2 : ℝ) : ℂ) * e (-(h : ℝ) * x)) +
      (∫ x in (0 : ℝ)..δ, ((1 - x / δ : ℝ) : ℂ) * e (-(h : ℝ) * x)) := by
    have ha : ∫ x in (0 : ℝ)..1,
        ((if x ≤ δ then (x - 1 / 2) + (1 - x / δ) else x - 1 / 2 : ℝ) : ℂ) * e (-(h : ℝ) * x) =
        (∫ x in (0 : ℝ)..δ, ((if x ≤ δ then (x - 1 / 2) + (1 - x / δ) else x - 1 / 2 : ℝ) : ℂ) * e (-(h : ℝ) * x)) +
        (∫ x in δ..1, ((if x ≤ δ then (x - 1 / 2) + (1 - x / δ) else x - 1 / 2 : ℝ) : ℂ) * e (-(h : ℝ) * x)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals]
      · refine ContinuousOn.intervalIntegrable ?_
        have : ContinuousOn (fun x : ℝ => if x ≤ δ then (x - 1 / 2) + (1 - x / δ) else x - 1 / 2)
            (Set.Icc 0 δ) :=
          (by fun_prop : ContinuousOn (fun x : ℝ => (x - 1 / 2) + (1 - x / δ)) _).congr
            (fun x hx => by simp [hx.2])
        rw [Set.uIcc_of_le hδ.le]
        exact (Complex.continuous_ofReal.comp_continuousOn this).mul (by unfold e; fun_prop)
      · refine ContinuousOn.intervalIntegrable ?_
        have : ContinuousOn (fun x : ℝ => if x ≤ δ then (x - 1 / 2) + (1 - x / δ) else x - 1 / 2)
            (Set.Icc δ 1) :=
          (by fun_prop : ContinuousOn (fun x : ℝ => x - 1 / 2) _).congr
            (fun x hx => by
              rcases eq_or_lt_of_le hx.1 with rfl | hgt
              · simp; field_simp [hδ.ne']; ring
              · simp [hgt.not_ge])
        rw [Set.uIcc_of_le hδ1.le]
        exact (Complex.continuous_ofReal.comp_continuousOn this).mul (by unfold e; fun_prop)
    rw [ha]
    have h1 : ∫ x in (0 : ℝ)..δ,
        ((if x ≤ δ then (x - 1 / 2) + (1 - x / δ) else x - 1 / 2 : ℝ) : ℂ) * e (-(h : ℝ) * x) =
        (∫ x in (0 : ℝ)..δ, ((x - 1 / 2 : ℝ) : ℂ) * e (-(h : ℝ) * x)) +
        (∫ x in (0 : ℝ)..δ, ((1 - x / δ : ℝ) : ℂ) * e (-(h : ℝ) * x)) := by
      have : ∫ x in (0 : ℝ)..δ,
          ((if x ≤ δ then (x - 1 / 2) + (1 - x / δ) else x - 1 / 2 : ℝ) : ℂ) * e (-(h : ℝ) * x) =
          ∫ x in (0 : ℝ)..δ,
            (((x - 1 / 2 : ℝ) : ℂ) * e (-(h : ℝ) * x) + ((1 - x / δ : ℝ) : ℂ) * e (-(h : ℝ) * x)) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hδ.le] at hx
        simp [hx.2, add_mul]
      rw [this, intervalIntegral.integral_add]
      · exact Continuous.intervalIntegrable (by unfold e; fun_prop) _ _
      · exact Continuous.intervalIntegrable (by unfold e; fun_prop) _ _
    have h2 : ∫ x in δ..1,
        ((if x ≤ δ then (x - 1 / 2) + (1 - x / δ) else x - 1 / 2 : ℝ) : ℂ) * e (-(h : ℝ) * x) =
        ∫ x in δ..1, ((x - 1 / 2 : ℝ) : ℂ) * e (-(h : ℝ) * x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hδ1.le] at hx
      rcases eq_or_lt_of_le hx.1 with rfl | hgt
      · simp [hδ.ne']
      · simp [hgt.not_ge]
    rw [h1, h2]
    have hjoin : (∫ x in (0 : ℝ)..δ, ((x - 1 / 2 : ℝ) : ℂ) * e (-(h : ℝ) * x)) +
        (∫ x in δ..1, ((x - 1 / 2 : ℝ) : ℂ) * e (-(h : ℝ) * x)) =
        ∫ x in (0 : ℝ)..1, ((x - 1 / 2 : ℝ) : ℂ) * e (-(h : ℝ) * x) :=
      intervalIntegral.integral_add_adjacent_intervals
        (Continuous.intervalIntegrable (by unfold e; fun_prop) _ _)
        (Continuous.intervalIntegrable (by unfold e; fun_prop) _ _)
    linear_combination hjoin
  rw [hsplit]
  by_cases hh : h = 0
  · subst hh
    simp only [sawtoothCoeff, ↓reduceIte, Int.cast_zero, neg_zero, zero_mul, e_zero, mul_one]
    have hA : ∫ x in (0 : ℝ)..1, ((x - 1 / 2 : ℝ) : ℂ) = 0 := by
      rw [intervalIntegral.integral_ofReal]
      have : ∫ x in (0 : ℝ)..1, (x - 1 / 2) = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x : ℝ => x ^ 2 / 2 - x / 2)
          (fun x _ => (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_id x).div_const 2)).congr_deriv (by ring))
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        norm_num
      rw [this]; simp
    have hB : ∫ x in (0 : ℝ)..δ, ((1 - x / δ : ℝ) : ℂ) = ((δ / 2 : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_ofReal]
      congr 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => x - x ^ 2 / (2 * δ))
        (fun x _ => ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const (2 * δ))).congr_deriv
          (by field_simp [hδ.ne']; ring))
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      field_simp [hδ.ne']; ring
    rw [hA, hB, zero_add]
  · unfold sawtoothCoeff
    rw [if_neg hh]
    dsimp only
    set ω : ℂ := -(2 * Real.pi * Complex.I * (h : ℂ))
    have hω : ω ≠ 0 := by
      simp only [ω, neg_ne_zero, mul_ne_zero_iff]
      refine ⟨⟨⟨by norm_num, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero⟩, Complex.I_ne_zero⟩,
        Int.cast_ne_zero.mpr hh⟩
    have he_eq : ∀ x : ℝ, e (-(h : ℝ) * x) = Complex.exp (ω * (x : ℂ)) := fun x => by
      unfold e; congr 1; simp only [ω]; push_cast; ring
    have hexp1 : Complex.exp ω = 1 := by
      have := he_eq 1
      simp only [Complex.ofReal_one, mul_one] at this
      rw [← this]
      have := e_int (-h)
      simpa using this
    simp_rw [he_eq]
    have hA : ∫ x in (0 : ℝ)..1, ((x - 1 / 2 : ℝ) : ℂ) * Complex.exp (ω * (x : ℂ)) = 1 / ω := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => (((x : ℂ) - 1 / 2) / ω - 1 / ω ^ 2) * Complex.exp (ω * (x : ℂ)))
        (fun x _ => by
          have hd1 : HasDerivAt (fun t : ℝ => ((t : ℂ) - 1 / 2) / ω - 1 / ω ^ 2) (1 / ω) x := by
            have := ((Complex.ofRealCLM.hasDerivAt (x := x)).sub_const (1 / 2 : ℂ)).div_const ω
            exact (this.sub_const (1 / ω ^ 2))
          have hd2 : HasDerivAt (fun t : ℝ => Complex.exp (ω * (t : ℂ)))
              (Complex.exp (ω * (x : ℂ)) * ω) x := by
            have hlin : HasDerivAt (fun t : ℝ => ω * (t : ℂ)) (ω * 1) x :=
              (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul ω
            simpa using hlin.cexp
          exact (hd1.mul hd2).congr_deriv (by
            have hcast : ((x - 1 / 2 : ℝ) : ℂ) = (x : ℂ) - 1 / 2 := by push_cast; rfl
            rw [hcast]; field_simp [hω]; ring))
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [Complex.ofReal_one, mul_one, hexp1, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      field_simp [hω]; ring
    have hB : ∫ x in (0 : ℝ)..δ, ((1 - x / δ : ℝ) : ℂ) * Complex.exp (ω * (x : ℂ)) =
        -(1 / ω) + (Complex.exp (ω * (δ : ℂ)) - 1) / ((δ : ℂ) * ω ^ 2) := by
      have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => ((1 - (x : ℂ) / (δ : ℂ)) / ω + 1 / ((δ : ℂ) * ω ^ 2)) * Complex.exp (ω * (x : ℂ)))
        (fun x _ => by
          have hd1 : HasDerivAt (fun t : ℝ => (1 - (t : ℂ) / (δ : ℂ)) / ω + 1 / ((δ : ℂ) * ω ^ 2))
              (-(1 / ((δ : ℂ) * ω))) x := by
            have := (((Complex.ofRealCLM.hasDerivAt (x := x)).div_const (δ : ℂ)).const_sub 1).div_const ω
            exact (this.add_const (1 / ((δ : ℂ) * ω ^ 2))).congr_deriv (by
              simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]
              field_simp [hω, hδC])
          have hd2 : HasDerivAt (fun t : ℝ => Complex.exp (ω * (t : ℂ)))
              (Complex.exp (ω * (x : ℂ)) * ω) x := by
            have hlin : HasDerivAt (fun t : ℝ => ω * (t : ℂ)) (ω * 1) x :=
              (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul ω
            simpa using hlin.cexp
          exact (hd1.mul hd2).congr_deriv (by
            have hcast : ((1 - x / δ : ℝ) : ℂ) = 1 - (x : ℂ) / (δ : ℂ) := by push_cast; rfl
            rw [hcast]; field_simp [hω, hδC]; ring))
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_div, sub_zero, div_self hδC,
        sub_self, zero_add, mul_one]
      field_simp [hω, hδC]; ring
    rw [hA, hB]; ring

lemma summable_inv_sq_tail (H : ℕ) :
    Summable (fun n : ℕ => 1 / ((n + H + 1 : ℕ) : ℝ) ^ 2) := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  exact hs.comp_injective (fun a b h => by omega)

lemma tsum_inv_sq_tail_le (H : ℕ) (hH : 1 ≤ H) :
    ∑' n : ℕ, 1 / ((n + H + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (H : ℝ) := by
  refine (summable_inv_sq_tail H).tsum_le_of_sum_range_le fun N => ?_
  have hterm : ∀ n : ℕ, 1 / ((n + H + 1 : ℕ) : ℝ) ^ 2 ≤
      1 / ((n + H : ℕ) : ℝ) - 1 / ((n + H + 1 : ℕ) : ℝ) := by
    intro n
    have ha : (0 : ℝ) < ((n + H : ℕ) : ℝ) := by positivity
    have hb : ((n + H + 1 : ℕ) : ℝ) = ((n + H : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hb, div_sub_div _ _ ha.ne' (by linarith)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc ∑ n ∈ range N, 1 / ((n + H + 1 : ℕ) : ℝ) ^ 2
      ≤ ∑ n ∈ range N, (1 / ((n + H : ℕ) : ℝ) - 1 / ((n + H + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun n _ => hterm n
    _ = 1 / (H : ℝ) - 1 / ((N + H : ℕ) : ℝ) := by
        induction N with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]; ring
    _ ≤ 1 / (H : ℝ) := by
        have : 0 ≤ 1 / ((N + H : ℕ) : ℝ) := by positivity
        linarith

lemma summable_sawtoothCoeff {δ : ℝ} (hδ : 0 < δ) : Summable (fun h : ℤ => sawtoothCoeff δ h) := by
  have hpos : Summable (fun n : ℕ => ‖sawtoothCoeff δ ((n + 1 : ℕ) : ℤ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => norm_sawtoothCoeff_le_inv_sq hδ (by positivity)) ?_
    have hs := (summable_inv_sq_tail 0).mul_left (1 / (2 * Real.pi ^ 2 * δ))
    refine hs.congr fun n => ?_
    simp only [Nat.add_zero, Int.cast_natCast]; ring
  have hneg : Summable (fun n : ℕ => ‖sawtoothCoeff δ (-((n + 1 : ℕ) : ℤ))‖) :=
    hpos.congr fun n => by rw [sawtoothCoeff_neg, Complex.norm_conj]
  have hsum_int : Summable (fun h : ℤ => ‖sawtoothCoeff δ h‖) := by
    refine summable_of_sum_le (c := ‖sawtoothCoeff δ 0‖ +
        (∑' n : ℕ, ‖sawtoothCoeff δ ((n + 1 : ℕ) : ℤ)‖) +
        (∑' n : ℕ, ‖sawtoothCoeff δ (-((n + 1 : ℕ) : ℤ))‖)) (fun _ => norm_nonneg _) ?_
    intro S
    let S0 := S.filter (· = 0)
    let Sp := S.filter (0 < ·)
    let Sn := S.filter (· < 0)
    have hsplit : ∑ h ∈ S, ‖sawtoothCoeff δ h‖ =
        (∑ h ∈ S0, ‖sawtoothCoeff δ h‖) + (∑ h ∈ Sp, ‖sawtoothCoeff δ h‖) +
        (∑ h ∈ Sn, ‖sawtoothCoeff δ h‖) := by
      have hu : S = S0 ∪ (Sp ∪ Sn) := by
        ext h; simp only [S0, Sp, Sn, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hh; rcases lt_trichotomy h 0 with hlt | heq | hgt
          · exact Or.inr (Or.inr ⟨hh, hlt⟩)
          · exact Or.inl ⟨hh, heq⟩
          · exact Or.inr (Or.inl ⟨hh, hgt⟩)
        · rintro (⟨hh, _⟩ | ⟨hh, _⟩ | ⟨hh, _⟩) <;> exact hh
      have hd1 : Disjoint S0 (Sp ∪ Sn) := by
        rw [Finset.disjoint_left]; intro h h1 h2
        simp only [S0, Sp, Sn, Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h2 with h2 | h2 <;> omega
      have hd2 : Disjoint Sp Sn := by
        rw [Finset.disjoint_left]; intro h h1 h2
        simp only [Sp, Sn, Finset.mem_filter] at h1 h2; omega
      conv_lhs => rw [hu]
      rw [Finset.sum_union hd1, Finset.sum_union hd2, add_assoc]
    have h0 : ∑ h ∈ S0, ‖sawtoothCoeff δ h‖ ≤ ‖sawtoothCoeff δ 0‖ := by
      have hsub : S0 ⊆ {0} := fun h hh => by simp only [S0, Finset.mem_filter] at hh; simp [hh.2]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)).trans (by simp)
    have hp : ∑ h ∈ Sp, ‖sawtoothCoeff δ h‖ ≤ ∑' n : ℕ, ‖sawtoothCoeff δ ((n + 1 : ℕ) : ℤ)‖ := by
      let T := Sp.image (fun h => (h - 1).toNat)
      have heq : ∑ h ∈ Sp, ‖sawtoothCoeff δ h‖ = ∑ n ∈ T, ‖sawtoothCoeff δ ((n + 1 : ℕ) : ℤ)‖ := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun h hh => ?_
          have hpos' : 0 < h := (Finset.mem_filter.mp hh).2
          congr 2; omega
        · intro a ha b hb heq
          have ha' : 0 < a := (Finset.mem_filter.mp ha).2
          have hb' : 0 < b := (Finset.mem_filter.mp hb).2
          have heq' : (a - 1).toNat = (b - 1).toNat := heq
          omega
      rw [heq]; exact hpos.sum_le_tsum T (fun _ _ => norm_nonneg _)
    have hn : ∑ h ∈ Sn, ‖sawtoothCoeff δ h‖ ≤ ∑' n : ℕ, ‖sawtoothCoeff δ (-((n + 1 : ℕ) : ℤ))‖ := by
      let T := Sn.image (fun h => (-h - 1).toNat)
      have heq : ∑ h ∈ Sn, ‖sawtoothCoeff δ h‖ = ∑ n ∈ T, ‖sawtoothCoeff δ (-((n + 1 : ℕ) : ℤ))‖ := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun h hh => ?_
          have hneg' : h < 0 := (Finset.mem_filter.mp hh).2
          congr 2; omega
        · intro a ha b hb heq
          have ha' : a < 0 := (Finset.mem_filter.mp ha).2
          have hb' : b < 0 := (Finset.mem_filter.mp hb).2
          have heq' : (-a - 1).toNat = (-b - 1).toNat := heq
          omega
      rw [heq]; exact hneg.sum_le_tsum T (fun _ _ => norm_nonneg _)
    linarith
  exact hsum_int.of_norm

lemma sawtoothTop_hasSum {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (x : ℝ) :
    HasSum (fun h : ℤ => sawtoothCoeff δ h * e ((h : ℝ) * x)) (sawtoothTop δ x : ℂ) := by
  have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  have hlift_eq : ∀ y : ℝ, AddCircle.liftIco (1 : ℝ) 0 (fun z => (sawtoothTop δ z : ℂ)) (y : AddCircle (1 : ℝ)) =
      (sawtoothTop δ y : ℂ) := by
    intro y
    have hy_coe : (y : AddCircle (1 : ℝ)) = ((Int.fract y : ℝ) : AddCircle (1 : ℝ)) := by
      have : y = Int.fract y + (⌊y⌋ : ℝ) := by unfold Int.fract; ring
      conv_lhs => rw [this]
      rw [QuotientAddGroup.mk_add]
      have hz : (((⌊y⌋ : ℝ) : AddCircle (1 : ℝ))) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]
        exact ⟨⌊y⌋, by simp⟩
      simp [hz]
    rw [hy_coe, AddCircle.liftIco_coe_apply (by simp [Int.fract_nonneg, Int.fract_lt_one])]
    congr 1
    unfold sawtoothTop
    simp [Int.fract_fract]
  let g : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 (fun z => (sawtoothTop δ z : ℂ)),
      AddCircle.liftIco_continuous (by
        simp only [zero_add]
        rw [sawtoothTop_eq_on_Icc hδ hδ1 ⟨le_rfl, by norm_num⟩,
            sawtoothTop_eq_on_Icc hδ hδ1 ⟨by norm_num, le_rfl⟩]
        simp [hδ.le, hδ1.not_ge]; ring)
        (by
          have hc : ContinuousOn (sawtoothTop δ) (Set.Icc (0 : ℝ) 1) :=
            (sawtoothTop_piece_continuousOn hδ).congr (fun y hy => sawtoothTop_eq_on_Icc hδ hδ1 hy)
          rw [zero_add]
          exact Complex.continuous_ofReal.comp_continuousOn hc)⟩
  have hg_coe : ∀ y : ℝ, g (y : AddCircle (1 : ℝ)) = (sawtoothTop δ y : ℂ) := hlift_eq
  have hfc : ∀ h : ℤ, fourierCoeff g h = sawtoothCoeff δ h := by
    intro h
    rw [fourierCoeff_eq_intervalIntegral g h 0]
    have h1 := sawtoothTop_fourierCoeff hδ hδ1 h
    rw [fourierCoeffOn_eq_integral] at h1
    simpa [hg_coe, sub_zero] using h1
  have hsum : Summable (fourierCoeff (⇑g)) := (summable_sawtoothCoeff hδ).congr (fun h => (hfc h).symm)
  have hHS := hasSum_fourier_series_of_summable hsum
  have hval := (ContinuousMap.evalCLM ℂ (x : AddCircle (1 : ℝ))).hasSum hHS
  simp only [ContinuousMap.evalCLM_apply, hg_coe] at hval
  refine hval.congr_fun ?_
  intro h
  simp only [hfc]
  congr 1
  unfold e; congr 1; push_cast; ring

lemma sawtoothTop_le_trig {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 4) {H : ℕ}
    (hH : (δ ^ 2)⁻¹ ≤ (H : ℝ)) (x : ℝ) :
    sawtoothTop δ x ≤ (3 / 2) * δ +
      ∑ h ∈ Finset.Icc 1 H, (sawtoothCoeff δ (h : ℤ) * e ((h : ℝ) * x) +
        sawtoothCoeff δ (-(h : ℤ)) * e (-(h : ℝ) * x)).re := by
  have hH1 : 1 ≤ H := by
    have : (1 : ℝ) < (δ ^ 2)⁻¹ := by
      rw [one_lt_inv₀ (sq_pos_of_pos hδ)]; nlinarith
    exact_mod_cast (this.trans_le hH).le
  have hHS := sawtoothTop_hasSum hδ (by linarith) x
  have hnorm_sum : Summable (fun h : ℤ => ‖sawtoothCoeff δ h * e ((h : ℝ) * x)‖) := by
    have := (summable_sawtoothCoeff hδ).norm
    refine this.congr fun h => ?_
    simp [norm_e]
  let S : Finset ℤ := Finset.Icc (-(H : ℤ)) (H : ℤ)
  have hfin : (sawtoothTop δ x : ℂ) =
      (∑ h ∈ S, sawtoothCoeff δ h * e ((h : ℝ) * x)) +
      (∑' h : {h : ℤ // h ∉ S}, sawtoothCoeff δ h.1 * e ((h.1 : ℝ) * x)) := by
    have := hHS.tsum_eq.symm
    rw [this]
    exact (hHS.summable.sum_add_tsum_compl (s := S)).symm
  have hS_split : ∑ h ∈ S, sawtoothCoeff δ h * e ((h : ℝ) * x) =
      ((δ / 2 : ℝ) : ℂ) + ∑ h ∈ Finset.Icc 1 H,
        (sawtoothCoeff δ (h : ℤ) * e ((h : ℝ) * x) +
         sawtoothCoeff δ (-(h : ℤ)) * e (-(h : ℝ) * x)) := by
    have h0 : (0 : ℤ) ∈ S := by simp [S]
    rw [← Finset.add_sum_erase S _ h0]
    have hc0 : sawtoothCoeff δ 0 * e ((0 : ℝ) * x) = ((δ / 2 : ℝ) : ℂ) := by
      simp [sawtoothCoeff, e_zero]
    rw [show sawtoothCoeff δ 0 * e (((0 : ℤ) : ℝ) * x) = ((δ / 2 : ℝ) : ℂ) by simpa using hc0]
    congr 1
    rw [Finset.sum_add_distrib]
    have hpos_eq : ∑ h ∈ Finset.Icc 1 H, sawtoothCoeff δ (h : ℤ) * e ((h : ℝ) * x) =
        ∑ h ∈ (Finset.Icc (1 : ℤ) (H : ℤ)), sawtoothCoeff δ h * e ((h : ℝ) * x) := by
      refine Finset.sum_bij (fun h _ => (h : ℤ)) ?_ ?_ ?_ ?_
      · intro h hh; simp at hh ⊢; omega
      · intro a _ b _ heq; exact_mod_cast heq
      · intro h hh; simp at hh; exact ⟨h.toNat, by simp; omega, by omega⟩
      · intro h _; rfl
    have hneg_eq : ∑ h ∈ Finset.Icc 1 H, sawtoothCoeff δ (-(h : ℤ)) * e (-(h : ℝ) * x) =
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) (-1 : ℤ)), sawtoothCoeff δ h * e ((h : ℝ) * x) := by
      refine Finset.sum_bij (fun h _ => -(h : ℤ)) ?_ ?_ ?_ ?_
      · intro h hh; simp at hh ⊢; omega
      · intro a _ b _ heq; omega
      · intro h hh; simp at hh; exact ⟨(-h).toNat, by simp; omega, by omega⟩
      · intro h _; push_cast; rfl
    rw [hpos_eq, hneg_eq, ← Finset.sum_union]
    · congr 1; ext h; simp [S]; omega
    · rw [Finset.disjoint_left]; intro h h1 h2; simp at h1 h2; omega
  have htail_le : ‖∑' h : {h : ℤ // h ∉ S}, sawtoothCoeff δ h.1 * e ((h.1 : ℝ) * x)‖ ≤ δ := by
    have hsub_s : Summable (fun h : {h : ℤ // h ∉ S} => ‖sawtoothCoeff δ h.1‖) :=
      ((summable_sawtoothCoeff hδ).norm).subtype (· ∉ S)
    have h1 : ‖∑' h : {h : ℤ // h ∉ S}, sawtoothCoeff δ h.1 * e ((h.1 : ℝ) * x)‖ ≤
        ∑' h : {h : ℤ // h ∉ S}, ‖sawtoothCoeff δ h.1‖ := by
      calc _ ≤ ∑' h : {h : ℤ // h ∉ S}, ‖sawtoothCoeff δ h.1 * e ((h.1 : ℝ) * x)‖ :=
            norm_tsum_le_tsum_norm (hnorm_sum.subtype (· ∉ S))
        _ = ∑' h : {h : ℤ // h ∉ S}, ‖sawtoothCoeff δ h.1‖ := by simp [norm_e]
    have h2 : ∑' h : {h : ℤ // h ∉ S}, ‖sawtoothCoeff δ h.1‖ ≤
        2 * ∑' n : ℕ, ‖sawtoothCoeff δ ((n + H + 1 : ℕ) : ℤ)‖ := by
      have hinj : Function.Injective (fun n : ℕ => ((n + H + 1 : ℕ) : ℤ)) := by
        intro a b h; have := Int.ofNat.inj h; omega
      have hpos_t : Summable (fun n : ℕ => ‖sawtoothCoeff δ ((n + H + 1 : ℕ) : ℤ)‖) :=
        Summable.comp_injective (f := fun z : ℤ => ‖sawtoothCoeff δ z‖) ((summable_sawtoothCoeff hδ).norm) hinj
      have hneg_t : Summable (fun n : ℕ => ‖sawtoothCoeff δ (-((n + H + 1 : ℕ) : ℤ))‖) :=
        hpos_t.congr fun n => by rw [sawtoothCoeff_neg, Complex.norm_conj]
      refine hsub_s.tsum_le_of_sum_le fun T => ?_
      let Tp := (T.filter (fun h => 0 < h.1)).image (fun h => (h.1 - (H : ℤ) - 1).toNat)
      let Tn := (T.filter (fun h => h.1 < 0)).image (fun h => (-h.1 - (H : ℤ) - 1).toNat)
      have hsplit : ∑ h ∈ T, ‖sawtoothCoeff δ h.1‖ =
          (∑ h ∈ T.filter (fun h => 0 < h.1), ‖sawtoothCoeff δ h.1‖) +
          (∑ h ∈ T.filter (fun h => h.1 < 0), ‖sawtoothCoeff δ h.1‖) := by
        have hpart : ∀ h ∈ T, (0 < h.1) ↔ ¬ (h.1 < 0) := by
          intro h _
          have hh := h.2
          simp only [S, Finset.mem_Icc, not_and_or, not_le] at hh
          omega
        have := (Finset.sum_filter_add_sum_filter_not T (fun h => 0 < h.1) (fun h => ‖sawtoothCoeff δ h.1‖)).symm
        rw [this]; congr 1
        refine Finset.sum_congr (by ext h; simp only [Finset.mem_filter]; exact and_congr_right fun hh => by rw [hpart h hh, not_not]) (fun _ _ => rfl)
      have hp : ∑ h ∈ T.filter (fun h => 0 < h.1), ‖sawtoothCoeff δ h.1‖ ≤
          ∑' n : ℕ, ‖sawtoothCoeff δ ((n + H + 1 : ℕ) : ℤ)‖ := by
        have heq : ∑ h ∈ T.filter (fun h => 0 < h.1), ‖sawtoothCoeff δ h.1‖ =
            ∑ n ∈ Tp, ‖sawtoothCoeff δ ((n + H + 1 : ℕ) : ℤ)‖ := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun h hh => ?_
            have h1' : H < h.1 := by
              have hmem := h.2
              simp only [S, Finset.mem_Icc, not_and_or, not_le] at hmem
              have := (Finset.mem_filter.mp hh).2; omega
            congr 2; omega
          · intro a ha b hb heq
            have ha1 : H < a.1 := by
              have hm := a.2; simp only [S, Finset.mem_Icc, not_and_or, not_le] at hm
              have := (Finset.mem_filter.mp ha).2; omega
            have hb1 : H < b.1 := by
              have hm := b.2; simp only [S, Finset.mem_Icc, not_and_or, not_le] at hm
              have := (Finset.mem_filter.mp hb).2; omega
            have heq' : (a.1 - (H : ℤ) - 1).toNat = (b.1 - (H : ℤ) - 1).toNat := heq
            exact Subtype.ext (by omega)
        rw [heq]; exact hpos_t.sum_le_tsum Tp (fun _ _ => norm_nonneg _)
      have hn : ∑ h ∈ T.filter (fun h => h.1 < 0), ‖sawtoothCoeff δ h.1‖ ≤
          ∑' n : ℕ, ‖sawtoothCoeff δ (-((n + H + 1 : ℕ) : ℤ))‖ := by
        have heq : ∑ h ∈ T.filter (fun h => h.1 < 0), ‖sawtoothCoeff δ h.1‖ =
            ∑ n ∈ Tn, ‖sawtoothCoeff δ (-((n + H + 1 : ℕ) : ℤ))‖ := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun h hh => ?_
            have h1' : h.1 < -(H : ℤ) := by
              have hmem := h.2
              simp only [S, Finset.mem_Icc, not_and_or, not_le] at hmem
              have := (Finset.mem_filter.mp hh).2; omega
            congr 2; omega
          · intro a ha b hb heq
            have ha1 : a.1 < -(H : ℤ) := by
              have hm := a.2; simp only [S, Finset.mem_Icc, not_and_or, not_le] at hm
              have := (Finset.mem_filter.mp ha).2; omega
            have hb1 : b.1 < -(H : ℤ) := by
              have hm := b.2; simp only [S, Finset.mem_Icc, not_and_or, not_le] at hm
              have := (Finset.mem_filter.mp hb).2; omega
            have heq' : (-a.1 - (H : ℤ) - 1).toNat = (-b.1 - (H : ℤ) - 1).toNat := heq
            exact Subtype.ext (by omega)
        rw [heq]; exact hneg_t.sum_le_tsum Tn (fun _ _ => norm_nonneg _)
      have heq_tn : (∑' n : ℕ, ‖sawtoothCoeff δ (-((n + H + 1 : ℕ) : ℤ))‖) =
          ∑' n : ℕ, ‖sawtoothCoeff δ ((n + H + 1 : ℕ) : ℤ)‖ :=
        tsum_congr fun n => by rw [sawtoothCoeff_neg, Complex.norm_conj]
      linarith
    have h3 : ∑' n : ℕ, ‖sawtoothCoeff δ ((n + H + 1 : ℕ) : ℤ)‖ ≤
        (1 / (2 * Real.pi ^ 2 * δ)) * (1 / (H : ℝ)) := by
      have hinj : Function.Injective (fun n : ℕ => ((n + H + 1 : ℕ) : ℤ)) := by
        intro a b h; have := Int.ofNat.inj h; omega
      have hpos_t : Summable (fun n : ℕ => ‖sawtoothCoeff δ ((n + H + 1 : ℕ) : ℤ)‖) :=
        Summable.comp_injective (f := fun z : ℤ => ‖sawtoothCoeff δ z‖) ((summable_sawtoothCoeff hδ).norm) hinj
      calc _ ≤ ∑' n : ℕ, (1 / (2 * Real.pi ^ 2 * δ)) * (1 / ((n + H + 1 : ℕ) : ℝ) ^ 2) :=
            hpos_t.tsum_le_tsum (fun n => by
              have := norm_sawtoothCoeff_le_inv_sq hδ (h := ((n + H + 1 : ℕ) : ℤ)) (by omega)
              rw [show (((n + H + 1 : ℕ) : ℤ) : ℝ) = ((n + H + 1 : ℕ) : ℝ) by norm_cast] at this
              calc ‖sawtoothCoeff δ ((n + H + 1 : ℕ) : ℤ)‖
                  ≤ 1 / (2 * Real.pi ^ 2 * δ * ((n + H + 1 : ℕ) : ℝ) ^ 2) := this
                _ = 1 / (2 * Real.pi ^ 2 * δ) * (1 / ((n + H + 1 : ℕ) : ℝ) ^ 2) := by ring)
              ((summable_inv_sq_tail H).mul_left _)
        _ = (1 / (2 * Real.pi ^ 2 * δ)) * ∑' n : ℕ, 1 / ((n + H + 1 : ℕ) : ℝ) ^ 2 := tsum_mul_left
        _ ≤ (1 / (2 * Real.pi ^ 2 * δ)) * (1 / (H : ℝ)) :=
            mul_le_mul_of_nonneg_left (tsum_inv_sq_tail_le H hH1) (by positivity)
    have h4 : (1 / (Real.pi ^ 2 * δ)) * (1 / (H : ℝ)) ≤ δ := by
      have hpi : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hHinv : 1 / (H : ℝ) ≤ δ ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hH (sq_nonneg δ)
        rwa [mul_inv_cancel₀ (sq_pos_of_pos hδ).ne'] at this
      calc (1 / (Real.pi ^ 2 * δ)) * (1 / (H : ℝ))
          ≤ (1 / (1 * δ)) * δ ^ 2 := by gcongr
        _ = δ := by field_simp [hδ.ne']
    have hmul2 : 2 * ((1 / (2 * Real.pi ^ 2 * δ)) * (1 / (H : ℝ))) =
        (1 / (Real.pi ^ 2 * δ)) * (1 / (H : ℝ)) := by ring
    linarith
  have hre := congr_arg Complex.re hfin
  rw [Complex.ofReal_re, Complex.add_re, hS_split, Complex.add_re, Complex.ofReal_re,
      Complex.re_sum] at hre
  have htail_re : (∑' h : {h : ℤ // h ∉ S}, sawtoothCoeff δ h.1 * e ((h.1 : ℝ) * x)).re ≤ δ :=
    (Complex.re_le_norm _).trans htail_le
  linarith

lemma neg_sawtoothTop_neg_le_psi {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    -sawtoothTop δ (-x) ≤ ψ x := by
  unfold ψ
  by_cases hint : Int.fract x = 0
  · rw [hint]
    have h0 : sawtoothTop δ (-x) = 1 / 2 := by
      unfold sawtoothTop
      have : Int.fract (-x) = 0 := by
        rw [Int.fract_eq_zero_iff] at hint ⊢
        obtain ⟨k, hk⟩ := hint
        exact ⟨-k, by push_cast; linarith⟩
      simp [this, hδ.le]; ring
    linarith
  · have hpos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hint)
    have hneg_fr : Int.fract (-x) = 1 - Int.fract x := Int.fract_neg hint
    have hge : ψ (-x) ≤ sawtoothTop δ (-x) := psi_le_sawtoothTop hδ (-x)
    unfold ψ at hge
    rw [hneg_fr] at hge
    linarith

lemma abs_sum_psi_le_fourier (D : Finset ℕ) (X δ : ℝ) (H : ℕ)
    (hδ : 0 < δ) (hδ1 : δ < 1 / 4) (hH : (δ ^ 2)⁻¹ ≤ (H : ℝ)) :
    |∑ d ∈ D, ψ (X / d)| ≤
      (3 / 2) * δ * (D.card : ℝ) +
      ∑ h ∈ Finset.Icc 1 H, (1 / (Real.pi * (h : ℝ))) * ‖∑ d ∈ D, e ((h : ℝ) * X / d)‖ := by
  have hbound : ∀ y : ℝ,
      ∑ d ∈ D, sawtoothTop δ (y / d) ≤
        (3 / 2) * δ * (D.card : ℝ) +
        ∑ h ∈ Finset.Icc 1 H, (1 / (Real.pi * (h : ℝ))) * ‖∑ d ∈ D, e ((h : ℝ) * y / d)‖ := by
    intro y
    calc ∑ d ∈ D, sawtoothTop δ (y / d)
        ≤ ∑ d ∈ D, ((3 / 2) * δ + ∑ h ∈ Finset.Icc 1 H,
            (sawtoothCoeff δ (h : ℤ) * e ((h : ℝ) * (y / d)) +
             sawtoothCoeff δ (-(h : ℤ)) * e (-(h : ℝ) * (y / d))).re) :=
          Finset.sum_le_sum fun d _ => sawtoothTop_le_trig hδ hδ1 hH (y / d)
      _ = (3 / 2) * δ * (D.card : ℝ) +
          ∑ h ∈ Finset.Icc 1 H,
            (sawtoothCoeff δ (h : ℤ) * (∑ d ∈ D, e ((h : ℝ) * y / d)) +
             sawtoothCoeff δ (-(h : ℤ)) * (∑ d ∈ D, e (-(h : ℝ) * y / d))).re := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (D.card : ℝ)]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [← Complex.re_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have hs1 : ∑ d ∈ D, e ((h : ℝ) * (y / (d : ℝ))) = ∑ d ∈ D, e ((h : ℝ) * y / (d : ℝ)) :=
            Finset.sum_congr rfl fun d _ => by congr 1; ring
          have hs2 : ∑ d ∈ D, e (-(h : ℝ) * (y / (d : ℝ))) = ∑ d ∈ D, e (-(h : ℝ) * y / (d : ℝ)) :=
            Finset.sum_congr rfl fun d _ => by congr 1; ring
          rw [hs1, hs2]
      _ ≤ (3 / 2) * δ * (D.card : ℝ) +
          ∑ h ∈ Finset.Icc 1 H, (1 / (Real.pi * (h : ℝ))) * ‖∑ d ∈ D, e ((h : ℝ) * y / d)‖ := by
          gcongr with h hh
          have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
          have hhpos : (0 : ℝ) < (h : ℝ) := by positivity
          have hc1 : ‖sawtoothCoeff δ (h : ℤ)‖ ≤ 1 / (2 * Real.pi * (h : ℝ)) := by
            simpa [abs_of_pos hhpos] using norm_sawtoothCoeff_le_inv_abs hδ (h := (h : ℤ)) (by omega)
          have hc2 : ‖sawtoothCoeff δ (-(h : ℤ))‖ ≤ 1 / (2 * Real.pi * (h : ℝ)) := by
            rw [sawtoothCoeff_neg, Complex.norm_conj]; exact hc1
          have hnegn : ‖∑ d ∈ D, e (-(h : ℝ) * y / d)‖ = ‖∑ d ∈ D, e ((h : ℝ) * y / d)‖ := by
            convert norm_sum_e_neg D (fun d => (h : ℝ) * y / d) using 2
            refine Finset.sum_congr rfl fun d _ => by congr 1; ring
          calc (sawtoothCoeff δ (h : ℤ) * (∑ d ∈ D, e ((h : ℝ) * y / d)) +
                sawtoothCoeff δ (-(h : ℤ)) * (∑ d ∈ D, e (-(h : ℝ) * y / d))).re
              ≤ ‖sawtoothCoeff δ (h : ℤ) * (∑ d ∈ D, e ((h : ℝ) * y / d)) +
                 sawtoothCoeff δ (-(h : ℤ)) * (∑ d ∈ D, e (-(h : ℝ) * y / d))‖ := Complex.re_le_norm _
            _ ≤ ‖sawtoothCoeff δ (h : ℤ)‖ * ‖∑ d ∈ D, e ((h : ℝ) * y / d)‖ +
                ‖sawtoothCoeff δ (-(h : ℤ))‖ * ‖∑ d ∈ D, e (-(h : ℝ) * y / d)‖ :=
                (norm_add_le _ _).trans (by simp)
            _ = (‖sawtoothCoeff δ (h : ℤ)‖ + ‖sawtoothCoeff δ (-(h : ℤ))‖) *
                ‖∑ d ∈ D, e ((h : ℝ) * y / d)‖ := by rw [hnegn]; ring
            _ ≤ (1 / (2 * Real.pi * (h : ℝ)) + 1 / (2 * Real.pi * (h : ℝ))) *
                ‖∑ d ∈ D, e ((h : ℝ) * y / d)‖ := by gcongr
            _ = (1 / (Real.pi * (h : ℝ))) * ‖∑ d ∈ D, e ((h : ℝ) * y / d)‖ := by ring
  rw [abs_le]
  constructor
  · have hlow : -(∑ d ∈ D, sawtoothTop δ ((-X) / d)) ≤ ∑ d ∈ D, ψ (X / d) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun d _ => by
        simpa [neg_div] using neg_sawtoothTop_neg_le_psi hδ (X / d)
    have hup := hbound (-X)
    have hnorm_eq : ∀ h : ℕ, ‖∑ d ∈ D, e ((h : ℝ) * (-X) / d)‖ = ‖∑ d ∈ D, e ((h : ℝ) * X / d)‖ := by
      intro h
      convert norm_sum_e_neg D (fun d => (h : ℝ) * X / d) using 2
      refine Finset.sum_congr rfl fun d _ => by congr 1; ring
    simp_rw [hnorm_eq] at hup
    linarith
  · exact (Finset.sum_le_sum (s := D) fun d _ => psi_le_sawtoothTop hδ (X / (d : ℝ))).trans (hbound X)

/- Section 4: Discrete Kusmin–Landau (`k = 1`) and van der Corput `k`-th derivative test -/

lemma sin_pi_ge_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    2 * x ≤ Real.sin (Real.pi * x) := by
  have := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * x) (by nlinarith [Real.pi_pos])
  calc 2 * x = 2 / Real.pi * (Real.pi * x) := by field_simp [Real.pi_ne_zero]
    _ ≤ Real.sin (Real.pi * x) := this

lemma sin_pi_ge_of_mem_Icc {x lam : ℝ} (hlam : 0 < lam)
    (hx1 : lam ≤ x) (hx2 : x ≤ 1 - lam) :
    2 * lam ≤ Real.sin (Real.pi * x) := by
  by_cases hhalf : x ≤ 1 / 2
  · calc 2 * lam ≤ 2 * x := by linarith
      _ ≤ Real.sin (Real.pi * x) := sin_pi_ge_two_mul (by linarith) hhalf
  · have hsym : Real.sin (Real.pi * x) = Real.sin (Real.pi * (1 - x)) := by
      rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
    rw [hsym]
    calc 2 * lam ≤ 2 * (1 - x) := by linarith
      _ ≤ Real.sin (Real.pi * (1 - x)) := sin_pi_ge_two_mul (by linarith) (by linarith)

lemma cot_pi_antitone {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y < 1) :
    Real.cot (Real.pi * y) ≤ Real.cot (Real.pi * x) := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  have hsx : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsy : 0 < Real.sin (Real.pi * y) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (lt_of_lt_of_le hx0 hxy)) (by nlinarith [Real.pi_pos])
  rw [div_le_div_iff₀ hsy hsx]
  have hsin_sub : 0 ≤ Real.sin (Real.pi * (y - x)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [show Real.pi * (y - x) = Real.pi * y - Real.pi * x by ring, Real.sin_sub] at hsin_sub
  linarith

/-- Discrete Kusmin–Landau inequality for monotone differences in `[lam, 1 - lam]`. -/
lemma kusmin_landau_mono (f : ℕ → ℝ) (M : ℕ) (lam : ℝ)
    (hlam : 0 < lam) (_hlam1 : lam ≤ 1 / 2)
    (hmono : ∀ n, n + 1 < M → f (n + 1) - f n ≤ f (n + 2) - f (n + 1))
    (hlo : ∀ n, n < M → lam ≤ f (n + 1) - f n)
    (hhi : ∀ n, n < M → f (n + 1) - f n ≤ 1 - lam) :
    ‖∑ n ∈ Finset.range M, e (f n)‖ ≤ 1 / lam := by
  cases M with
  | zero => simp; positivity
  | succ m =>
    let a : ℕ → ℝ := fun n => f (n + 1) - f n
    let z : ℕ → ℂ := fun n => (e (a n) - 1)⁻¹
    have hspos : ∀ n, n < m + 1 → 2 * lam ≤ Real.sin (Real.pi * a n) :=
      fun n hn => sin_pi_ge_of_mem_Icc hlam (hlo n hn) (hhi n hn)
    have hzne : ∀ n, n < m + 1 → e (a n) - 1 ≠ 0 := by
      intro n hn heq
      have h0 : ‖e (a n) - 1‖ = 0 := by simp [heq]
      rw [norm_e_sub_one, abs_of_pos (by linarith [hspos n hn])] at h0
      linarith [hspos n hn]
    have hzeq : ∀ n, n < m + 1 → z n = -(1 / 2 : ℂ) - (Complex.I / 2) * (Real.cot (Real.pi * a n) : ℂ) :=
      fun n hn => inv_e_sub_one (by linarith [hspos n hn])
    have hznorm : ∀ n, n < m + 1 → ‖z n‖ ≤ 1 / (4 * lam) := by
      intro n hn
      show ‖(e (a n) - 1)⁻¹‖ ≤ 1 / (4 * lam)
      rw [norm_inv, norm_e_sub_one, abs_of_pos (by linarith [hspos n hn]), ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      linarith [hspos n hn]
    have hcot_abs : ∀ n, n < m + 1 → |Real.cot (Real.pi * a n)| ≤ 1 / (2 * lam) := by
      intro n hn
      have hsinp : 0 < Real.sin (Real.pi * a n) := by linarith [hspos n hn]
      rw [Real.cot_eq_cos_div_sin, abs_div, abs_of_pos hsinp]
      calc |Real.cos (Real.pi * a n)| / Real.sin (Real.pi * a n)
          ≤ 1 / Real.sin (Real.pi * a n) :=
            div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hsinp.le
        _ ≤ 1 / (2 * lam) := one_div_le_one_div_of_le (by positivity) (hspos n hn)
    have hstep_id : ∀ n, n < m + 1 → e (f n) = (e (f (n + 1)) - e (f n)) * z n := by
      intro n hn
      have : e (f (n + 1)) - e (f n) = e (f n) * (e (a n) - 1) := by
        rw [mul_sub, mul_one, ← e_add]; congr 2; simp only [a]; ring
      rw [this, mul_assoc, mul_inv_cancel₀ (hzne n hn), mul_one]
    have hsbp : ∀ k : ℕ, k ≤ m →
        ∑ n ∈ Finset.range (k + 1), e (f n) =
          e (f (k + 1)) * z k - e (f 0) * z 0 +
          ∑ n ∈ Finset.range k, e (f (n + 1)) * (z n - z (n + 1)) := by
      intro k hk
      induction k with
      | zero =>
        rw [Finset.range_one, Finset.sum_singleton, Finset.range_zero, Finset.sum_empty, add_zero]
        have := hstep_id 0 (by omega)
        calc e (f 0) = (e (f 1) - e (f 0)) * z 0 := this
          _ = e (f 1) * z 0 - e (f 0) * z 0 := by ring
      | succ j ih =>
        rw [Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ]
        have hst := hstep_id (j + 1) (by omega)
        linear_combination hst
    rw [hsbp m le_rfl]
    have hdiff_norm : ∀ n, n < m →
        ‖z n - z (n + 1)‖ = (1 / 2) * (Real.cot (Real.pi * a n) - Real.cot (Real.pi * a (n + 1))) := by
      intro n hn
      rw [hzeq n (by omega), hzeq (n + 1) (by omega)]
      have : (-(1 / 2 : ℂ) - (Complex.I / 2) * (Real.cot (Real.pi * a n) : ℂ)) -
             (-(1 / 2 : ℂ) - (Complex.I / 2) * (Real.cot (Real.pi * a (n + 1)) : ℂ)) =
             -(Complex.I / 2) * ((Real.cot (Real.pi * a n) - Real.cot (Real.pi * a (n + 1)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg]
      have := cot_pi_antitone (x := a n) (y := a (n + 1))
        (by linarith [hlo n (by omega)]) (hmono n (by omega)) (by linarith [hhi (n + 1) (by omega)])
      linarith
    have htele : ∑ n ∈ Finset.range m, (Real.cot (Real.pi * a n) - Real.cot (Real.pi * a (n + 1))) =
        Real.cot (Real.pi * a 0) - Real.cot (Real.pi * a m) := by
      clear hspos hzne hzeq hznorm hcot_abs hstep_id hsbp hdiff_norm hmono hlo hhi
      induction m with
      | zero => simp
      | succ j ih => rw [Finset.sum_range_succ, ih]; ring
    calc ‖e (f (m + 1)) * z m - e (f 0) * z 0 + ∑ n ∈ Finset.range m, e (f (n + 1)) * (z n - z (n + 1))‖
        ≤ ‖e (f (m + 1)) * z m - e (f 0) * z 0‖ +
          ‖∑ n ∈ Finset.range m, e (f (n + 1)) * (z n - z (n + 1))‖ := norm_add_le _ _
      _ ≤ (‖e (f (m + 1)) * z m‖ + ‖e (f 0) * z 0‖) +
          ∑ n ∈ Finset.range m, ‖e (f (n + 1)) * (z n - z (n + 1))‖ :=
          add_le_add (norm_sub_le _ _) (norm_sum_le _ _)
      _ = (‖z m‖ + ‖z 0‖) + ∑ n ∈ Finset.range m, ‖z n - z (n + 1)‖ := by
          simp [norm_e]
      _ = (‖z m‖ + ‖z 0‖) + (1 / 2) * (Real.cot (Real.pi * a 0) - Real.cot (Real.pi * a m)) := by
          congr 1
          rw [Finset.sum_congr rfl (fun n hn => hdiff_norm n (Finset.mem_range.mp hn)),
              ← Finset.mul_sum, htele]
      _ ≤ (1 / (4 * lam) + 1 / (4 * lam)) + (1 / 2) * (1 / (2 * lam) + 1 / (2 * lam)) := by
          have hc0 := (abs_le.mp (hcot_abs 0 (by omega))).2
          have hcm := (abs_le.mp (hcot_abs m (by omega))).1
          linarith [hznorm m (by omega), hznorm 0 (by omega)]
      _ = 1 / lam := by ring

lemma kusmin_landau_Ico (f : ℕ → ℝ) (L R : ℕ) (lam : ℝ)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    (hmono : ∀ n, L ≤ n → n + 1 < R → f (n + 1) - f n ≤ f (n + 2) - f (n + 1))
    (hlo : ∀ n, L ≤ n → n < R → lam ≤ f (n + 1) - f n)
    (hhi : ∀ n, L ≤ n → n < R → f (n + 1) - f n ≤ 1 - lam) :
    ‖∑ n ∈ Finset.Ico L R, e (f n)‖ ≤ 1 / lam := by
  have heq : ∑ n ∈ Finset.Ico L R, e (f n) = ∑ j ∈ Finset.range (R - L), e (f (L + j)) := by
    refine Finset.sum_bij (fun n _ => n - L) ?_ ?_ ?_ ?_
    · intro n hn; simp at hn ⊢; omega
    · intro a ha b hb heq; simp at ha hb; omega
    · intro j hj; simp at hj; exact ⟨L + j, by simp; omega, by omega⟩
    · intro n hn; simp at hn; congr 2; omega
  rw [heq]
  refine kusmin_landau_mono (fun j => f (L + j)) (R - L) lam hlam hlam1 ?_ ?_ ?_
  · intro j hj
    have := hmono (L + j) (by omega) (by omega)
    simpa [Nat.add_assoc] using this
  · intro j hj
    have := hlo (L + j) (by omega) (by omega)
    simpa [Nat.add_assoc] using this
  · intro j hj
    have := hhi (L + j) (by omega) (by omega)
    simpa [Nat.add_assoc] using this

/-- Smoothness predicate: `f` has differentiable `m`-th derivatives for `m < k` and continuous `k`-th derivative on `[0, N]`. -/
def SmoothUpTo (k : ℕ) (f : ℝ → ℝ) (N : ℕ) : Prop :=
  (∀ m < k, ∀ x ∈ Set.Icc (0 : ℝ) (N : ℝ), DifferentiableAt ℝ (iteratedDeriv m f) x) ∧
  ContinuousOn (iteratedDeriv k f) (Set.Icc (0 : ℝ) (N : ℝ))

lemma iteratedDeriv_neg_fun (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv m (fun y => -f y) x = -iteratedDeriv m f x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv m (fun y => -f y) = -iteratedDeriv m f by
      ext y; exact ih y, deriv.neg, iteratedDeriv_succ]

lemma SmoothUpTo_neg {k N : ℕ} {f : ℝ → ℝ} (hf : SmoothUpTo k f N) :
    SmoothUpTo k (fun y => -f y) N := by
  constructor
  · intro m hm x hx
    have hfun : iteratedDeriv m (fun y => -f y) = fun y => -iteratedDeriv m f y := by
      ext y; exact iteratedDeriv_neg_fun m f y
    rw [hfun]; exact (hf.1 m hm x hx).neg
  · have hfun : iteratedDeriv k (fun y => -f y) = fun y => -iteratedDeriv k f y := by
      ext y; exact iteratedDeriv_neg_fun k f y
    rw [hfun]; exact hf.2.neg

/-- Van der Corput second-derivative test (`k = 2`). -/
lemma vdc_second_deriv (N : ℕ) (f : ℝ → ℝ) (lam ρ : ℝ)
    (hlam : 0 < lam) (hρ : 1 ≤ ρ)
    (hC2 : SmoothUpTo 2 f N)
    (hbound : ∀ x ∈ Set.Icc (0 : ℝ) (N : ℝ),
      lam ≤ |iteratedDeriv 2 f x| ∧ |iteratedDeriv 2 f x| ≤ ρ * lam) :
    ‖∑ n ∈ Finset.range N, e (f n)‖ ≤
      12 * ρ * ((N : ℝ) * lam ^ (1 / 2 : ℝ) + lam ^ (-(1 / 2 : ℝ))) := by
  by_cases hN1 : N ≤ 1
  · interval_cases N
    · simp; positivity
    · simp only [Finset.range_one, Finset.sum_singleton, norm_e, Nat.cast_one, one_mul]
      have ham : (2 : ℝ) ≤ lam ^ (1 / 2 : ℝ) + lam ^ (-(1 / 2 : ℝ)) := by
        have hpos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
        rw [show lam ^ (1 / 2 : ℝ) = Real.sqrt lam by rw [Real.sqrt_eq_rpow],
            show lam ^ (-(1 / 2 : ℝ)) = (Real.sqrt lam)⁻¹ by
              rw [Real.rpow_neg hlam.le, Real.sqrt_eq_rpow]]
        have : 0 ≤ (Real.sqrt lam - 1) ^ 2 := sq_nonneg _
        field_simp [hpos.ne']; linarith
      nlinarith
  by_cases hlam_big : 1 / 4 < lam
  · calc ‖∑ n ∈ Finset.range N, e (f n)‖
        ≤ ∑ n ∈ Finset.range N, ‖e (f n)‖ := norm_sum_le _ _
      _ = (N : ℝ) := by simp
      _ ≤ 2 * (N : ℝ) * Real.sqrt lam := by
          have : 1 / 2 < Real.sqrt lam := by
            have := Real.sqrt_lt_sqrt (by norm_num) hlam_big
            rwa [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by norm_num] at this
          nlinarith
      _ ≤ 12 * ρ * ((N : ℝ) * lam ^ (1 / 2 : ℝ) + lam ^ (-(1 / 2 : ℝ))) := by
          rw [Real.sqrt_eq_rpow]
          have h1 : 0 ≤ (N : ℝ) * lam ^ (1 / 2 : ℝ) := by positivity
          have h2 : 0 ≤ lam ^ (-(1 / 2 : ℝ)) := by positivity
          nlinarith
  push Not at hlam_big
  -- Since f'' is continuous and nonvanishing on [0, N], it has constant sign.
  have hcont2 : ContinuousOn (iteratedDeriv 2 f) (Set.Icc (0 : ℝ) (N : ℝ)) := hC2.2
  have hsign : (∀ x ∈ Set.Icc (0 : ℝ) (N : ℝ), lam ≤ iteratedDeriv 2 f x) ∨
      (∀ x ∈ Set.Icc (0 : ℝ) (N : ℝ), iteratedDeriv 2 f x ≤ -lam) := by
    by_contra hneither
    push Not at hneither
    obtain ⟨⟨x₁, hx₁, hlt₁⟩, ⟨x₂, hx₂, hlt₂⟩⟩ := hneither
    have hneg₁ : iteratedDeriv 2 f x₁ < 0 := by
      have := (hbound x₁ hx₁).1
      rcases le_or_gt 0 (iteratedDeriv 2 f x₁) with h | h
      · rw [abs_of_nonneg h] at this; linarith
      · exact h
    have hpos₂ : 0 < iteratedDeriv 2 f x₂ := by
      have := (hbound x₂ hx₂).1
      rcases le_or_gt 0 (iteratedDeriv 2 f x₂) with h | h
      · rw [abs_of_nonneg h] at this; linarith
      · rw [abs_of_neg h] at this; linarith
    have hmem0 : (0 : ℝ) ∈ (iteratedDeriv 2 f) '' Set.Icc (0 : ℝ) (N : ℝ) := by
      refine IsConnected.Icc_subset ((isConnected_Icc (by positivity : (0 : ℝ) ≤ N)).image _ hcont2)
        ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ ⟨hneg₁.le, hpos₂.le⟩
    obtain ⟨x₀, hx₀, hz₀⟩ := hmem0
    have := (hbound x₀ hx₀).1
    rw [hz₀, abs_zero] at this
    linarith
  -- WLOG f'' ≥ lam (otherwise replace f by -f)
  suffices hpos_case : ∀ g : ℝ → ℝ,
      SmoothUpTo 2 g N →
      (∀ x ∈ Set.Icc (0 : ℝ) (N : ℝ), lam ≤ iteratedDeriv 2 g x ∧ iteratedDeriv 2 g x ≤ ρ * lam) →
      ‖∑ n ∈ Finset.range N, e (g n)‖ ≤
        12 * ρ * ((N : ℝ) * lam ^ (1 / 2 : ℝ) + lam ^ (-(1 / 2 : ℝ))) by
    rcases hsign with hp | hn
    · exact hpos_case f hC2 (fun x hx => ⟨hp x hx, by
        have := (hbound x hx).2; rwa [abs_of_pos (by linarith [hp x hx])] at this⟩)
    · rw [← norm_sum_e_neg]
      refine hpos_case (fun x => -f x) (SmoothUpTo_neg hC2) (fun x hx => ?_)
      rw [iteratedDeriv_neg_fun]
      have hb := hbound x hx
      rw [abs_of_neg (by linarith [hn x hx])] at hb
      exact ⟨by linarith [hn x hx], hb.2⟩
  intro g hCg hbg
  -- Step bounds on a n = g (n + 1) - g n via MVT
  let a : ℕ → ℝ := fun n => g ((n + 1 : ℕ) : ℝ) - g (n : ℝ)
  have hdiff_bounds : ∀ n, n + 2 ≤ N → lam ≤ a (n + 1) - a n ∧ a (n + 1) - a n ≤ ρ * lam := by
    intro n hn
    have hNge : (n : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hn
    have hdiff_g : ∀ x ∈ Set.Icc (n : ℝ) (n + 2 : ℝ), DifferentiableAt ℝ g x := fun x hx => by
      have := hCg.1 0 (by omega) x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simpa using this
    have hdiff_g' : ∀ x ∈ Set.Icc (n : ℝ) (n + 2 : ℝ), DifferentiableAt ℝ (deriv g) x := fun x hx => by
      have := hCg.1 1 (by omega) x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simpa [iteratedDeriv_one] using this
    let hfun : ℝ → ℝ := fun x => g (x + 1) - g x
    have hhd : ∀ x ∈ Set.Icc (n : ℝ) (n + 1 : ℝ),
        HasDerivAt hfun (deriv g (x + 1) - deriv g x) x := fun x hx => by
      have hd1 : HasDerivAt (fun y : ℝ => g (y + 1)) (deriv g (x + 1)) x := by
        simpa [Function.comp_def] using
          (hdiff_g (x + 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩).hasDerivAt.comp x
            ((hasDerivAt_id x).add_const 1)
      have hd2 : HasDerivAt g (deriv g x) x :=
        (hdiff_g x ⟨hx.1, by linarith [hx.2]⟩).hasDerivAt
      exact hd1.sub hd2
    obtain ⟨η, hη, hηeq⟩ := exists_hasDerivAt_eq_slope hfun (fun x => deriv g (x + 1) - deriv g x)
      (by linarith : (n : ℝ) < (n : ℝ) + 1)
      (fun x hx => (hhd x hx).continuousAt.continuousWithinAt)
      (fun x hx => hhd x ⟨hx.1.le, hx.2.le⟩)
    obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope (deriv g) (by linarith : η < η + 1)
      (fun x hx => (hdiff_g' x ⟨by linarith [hη.1, hx.1], by linarith [hη.2, hx.2]⟩).continuousAt.continuousWithinAt)
      (fun x hx => (hdiff_g' x ⟨by linarith [hη.1, hx.1], by linarith [hη.2, hx.2]⟩).differentiableWithinAt)
    have hξmem : ξ ∈ Set.Icc (0 : ℝ) (N : ℝ) :=
      ⟨by linarith [hη.1, hξ.1], by linarith [hη.2, hξ.2]⟩
    have hval : a (n + 1) - a n = iteratedDeriv 2 g ξ := by
      have haeq : a (n + 1) - a n = hfun ((n : ℝ) + 1) - hfun (n : ℝ) := by
        simp only [a, hfun]; push_cast; ring
      have hd2 : iteratedDeriv 2 g ξ = deriv (deriv g) ξ := by
        rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
      rw [haeq, hd2]
      have h1 : deriv g (η + 1) - deriv g η = hfun ((n : ℝ) + 1) - hfun (n : ℝ) := by
        simpa using hηeq
      have h2 : deriv (deriv g) ξ = deriv g (η + 1) - deriv g η := by
        simpa using hξeq
      linarith
    rw [hval]
    exact hbg ξ hξmem
  -- Split range (N - 1) by k = ⌊a n⌋
  have ha_mono : ∀ n₁ n₂, n₁ ≤ n₂ → n₂ + 1 < N → a n₁ ≤ a n₂ := by
    intro n₁ n₂ hle hlt
    induction n₂ with
    | zero =>
      have : n₁ = 0 := by omega
      rw [this]
    | succ r ih =>
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · rfl
      · linarith [ih (by omega) (by omega), (hdiff_bounds r (by omega)).1]
  have ha_gap : ∀ n₁ n₂, n₁ ≤ n₂ → n₂ + 1 < N → ((n₂ - n₁ : ℕ) : ℝ) * lam ≤ a n₂ - a n₁ := by
    intro n₁ n₂ hle hlt
    induction n₂ with
    | zero =>
      have : n₁ = 0 := by omega
      rw [this]; simp
    | succ r ih =>
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · simp
      · have h1 := ih (by omega) (by omega)
        have h2 := (hdiff_bounds r (by omega)).1
        have hsub : ((r + 1 - n₁ : ℕ) : ℝ) = ((r - n₁ : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : r + 1 - n₁ = r - n₁ + 1)
        rw [hsub]; linarith
  have ha_span : a (N - 2) - a 0 ≤ (N : ℝ) * (ρ * lam) := by
    have : ∀ k : ℕ, k + 1 < N → a k - a 0 ≤ (k : ℝ) * (ρ * lam) := by
      intro k hk
      induction k with
      | zero => simp
      | succ r ih =>
        have h1 := ih (by omega)
        have h2 := (hdiff_bounds r (by omega)).2
        push_cast; linarith
    have h1 := this (N - 2) (by omega)
    have h2 : ((N - 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N - 2 ≤ N)
    have hrl : 0 ≤ ρ * lam := by positivity
    nlinarith
  set δ : ℝ := Real.sqrt lam with hδ_def
  have hδpos : 0 < δ := Real.sqrt_pos.mpr hlam
  have hδhalf : δ ≤ 1 / 2 := by
    have := Real.sqrt_le_sqrt hlam_big
    rwa [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by norm_num] at this
  have hδsq : δ ^ 2 = lam := Real.sq_sqrt hlam.le
  set k₀ : ℤ := ⌊a 0⌋
  set k₁ : ℤ := ⌊a (N - 2)⌋
  have hk_le : k₀ ≤ k₁ := Int.floor_mono (ha_mono 0 (N - 2) (Nat.zero_le _) (by omega))
  -- For each integer k ∈ [k₀, k₁], bound the sum over {n < N - 1 | ⌊a n⌋ = k}
  have hblock : ∀ k : ℤ,
      ‖∑ n ∈ (Finset.range (N - 1)).filter (fun n => ⌊a n⌋ = k), e (g n)‖ ≤
        1 / δ + 2 * (δ / lam + 1) := by
    intro k
    set B := (Finset.range (N - 1)).filter (fun n => ⌊a n⌋ = k)
    set Lpart := B.filter (fun n => a n < (k : ℝ) + δ)
    set Mpart := B.filter (fun n => (k : ℝ) + δ ≤ a n ∧ a n ≤ (k : ℝ) + 1 - δ)
    set Rpart := B.filter (fun n => (k : ℝ) + 1 - δ < a n)
    have hcover : B ⊆ Lpart ∪ (Mpart ∪ Rpart) := by
      intro n hn
      simp only [Finset.mem_union, Finset.mem_filter, Lpart, Mpart, Rpart]
      by_cases h1 : a n < (k : ℝ) + δ
      · exact Or.inl ⟨hn, h1⟩
      · by_cases h2 : a n ≤ (k : ℝ) + 1 - δ
        · exact Or.inr (Or.inl ⟨hn, le_of_not_gt h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hn, lt_of_not_ge h2⟩)
    have hcard_L : (Lpart.card : ℝ) ≤ δ / lam + 1 := by
      by_cases hne : Lpart.Nonempty
      · let nmin := Lpart.min' hne
        let nmax := Lpart.max' hne
        have hmin_mem : nmin ∈ Lpart := Finset.min'_mem Lpart hne
        have hmax_mem : nmax ∈ Lpart := Finset.max'_mem Lpart hne
        have hmin_lo : (k : ℝ) ≤ a nmin := by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hmin_mem).1).2
          rw [← this]; exact Int.floor_le (a nmin)
        have hmax_hi : a nmax < (k : ℝ) + δ := (Finset.mem_filter.mp hmax_mem).2
        have hmax_lt : nmax + 1 < N := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmax_mem).1).1; omega
        have hgap := ha_gap nmin nmax (Finset.min'_le Lpart nmax hmax_mem) hmax_lt
        have hsub : Lpart ⊆ Finset.Icc nmin nmax := fun n hn =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le Lpart n hn, Finset.le_max' Lpart n hn⟩
        have hcard_le : Lpart.card ≤ nmax - nmin + 1 := by
          have hle_mm : nmin ≤ nmax := Finset.min'_le Lpart nmax hmax_mem
          calc Lpart.card ≤ (Finset.Icc nmin nmax).card := Finset.card_le_card hsub
            _ = nmax - nmin + 1 := by rw [Nat.card_Icc]; omega
        have : ((nmax - nmin : ℕ) : ℝ) ≤ δ / lam := by
          rw [le_div_iff₀ hlam]; linarith
        have hc : (Lpart.card : ℝ) ≤ ((nmax - nmin : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; positivity
    have hcard_R : (Rpart.card : ℝ) ≤ δ / lam + 1 := by
      by_cases hne : Rpart.Nonempty
      · let nmin := Rpart.min' hne
        let nmax := Rpart.max' hne
        have hmin_mem : nmin ∈ Rpart := Finset.min'_mem Rpart hne
        have hmax_mem : nmax ∈ Rpart := Finset.max'_mem Rpart hne
        have hmin_lo : (k : ℝ) + 1 - δ < a nmin := (Finset.mem_filter.mp hmin_mem).2
        have hmax_hi : a nmax < (k : ℝ) + 1 := by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hmax_mem).1).2
          rw [← this]; exact Int.lt_floor_add_one (a nmax)
        have hmax_lt : nmax + 1 < N := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmax_mem).1).1; omega
        have hgap := ha_gap nmin nmax (Finset.min'_le Rpart nmax hmax_mem) hmax_lt
        have hsub : Rpart ⊆ Finset.Icc nmin nmax := fun n hn =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le Rpart n hn, Finset.le_max' Rpart n hn⟩
        have hcard_le : Rpart.card ≤ nmax - nmin + 1 := by
          have hle_mm : nmin ≤ nmax := Finset.min'_le Rpart nmax hmax_mem
          calc Rpart.card ≤ (Finset.Icc nmin nmax).card := Finset.card_le_card hsub
            _ = nmax - nmin + 1 := by rw [Nat.card_Icc]; omega
        have : ((nmax - nmin : ℕ) : ℝ) ≤ δ / lam := by
          rw [le_div_iff₀ hlam]; linarith
        have hc : (Rpart.card : ℝ) ≤ ((nmax - nmin : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; positivity
    have hM_bound : ‖∑ n ∈ Mpart, e (g n)‖ ≤ 1 / δ := by
      by_cases hne : Mpart.Nonempty
      · let nmin := Mpart.min' hne
        let nmax := Mpart.max' hne
        have hmin_mem : nmin ∈ Mpart := Finset.min'_mem Mpart hne
        have hmax_mem : nmax ∈ Mpart := Finset.max'_mem Mpart hne
        have hmax_lt : nmax + 1 < N := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmax_mem).1).1; omega
        have hMeq : Mpart = Finset.Ico nmin (nmax + 1) := by
          ext n; constructor
          · intro hn; exact Finset.mem_Ico.mpr ⟨Finset.min'_le Mpart n hn, Nat.lt_succ_of_le (Finset.le_max' Mpart n hn)⟩
          · intro hn
            obtain ⟨hlo', hhi'⟩ := Finset.mem_Ico.mp hn
            have hnmax : n ≤ nmax := Nat.le_of_lt_succ hhi'
            have h1 : (k : ℝ) + δ ≤ a n := by
              linarith [(Finset.mem_filter.mp hmin_mem).2.1, ha_mono nmin n hlo' (by omega)]
            have h2 : a n ≤ (k : ℝ) + 1 - δ := by
              linarith [(Finset.mem_filter.mp hmax_mem).2.2, ha_mono n nmax hnmax hmax_lt]
            have hfl : ⌊a n⌋ = k := by
              exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hfl⟩, h1, h2⟩
        rw [hMeq]
        have hshift : ∑ n ∈ Finset.Ico nmin (nmax + 1), e (g n) =
            ∑ n ∈ Finset.Ico nmin (nmax + 1), e (g n - (k : ℝ) * n) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          have := e_sub_int (g n) (k * n)
          simpa [Int.cast_mul, Int.cast_natCast] using this.symm
        rw [hshift]
        refine kusmin_landau_Ico (fun n => g n - (k : ℝ) * n) nmin (nmax + 1) δ hδpos hδhalf ?_ ?_ ?_
        · intro n hlo' hhi'
          have h1 := (hdiff_bounds n (by omega)).1
          have hsub1 : (g ((n + 1 : ℕ) : ℝ) - (k : ℝ) * (n + 1 : ℕ)) - (g (n : ℝ) - (k : ℝ) * n) = a n - (k : ℝ) := by
            simp only [a]; push_cast; ring
          have hsub2 : (g ((n + 2 : ℕ) : ℝ) - (k : ℝ) * (n + 2 : ℕ)) - (g ((n + 1 : ℕ) : ℝ) - (k : ℝ) * (n + 1 : ℕ)) = a (n + 1) - (k : ℝ) := by
            simp only [a]; push_cast; ring
          rw [show (n + 1 + 1 : ℕ) = n + 2 by omega]
          linarith
        · intro n hlo' hhi'
          have h1 : (k : ℝ) + δ ≤ a n := by
            linarith [(Finset.mem_filter.mp hmin_mem).2.1, ha_mono nmin n hlo' (by omega)]
          have hsub : (g ((n + 1 : ℕ) : ℝ) - (k : ℝ) * (n + 1 : ℕ)) - (g (n : ℝ) - (k : ℝ) * n) = a n - (k : ℝ) := by
            simp only [a]; push_cast; ring
          rw [hsub]; linarith
        · intro n hlo' hhi'
          have hnmax : n ≤ nmax := Nat.le_of_lt_succ hhi'
          have h2 : a n ≤ (k : ℝ) + 1 - δ := by
            linarith [(Finset.mem_filter.mp hmax_mem).2.2, ha_mono n nmax hnmax hmax_lt]
          have hsub : (g ((n + 1 : ℕ) : ℝ) - (k : ℝ) * (n + 1 : ℕ)) - (g (n : ℝ) - (k : ℝ) * n) = a n - (k : ℝ) := by
            simp only [a]; push_cast; ring
          rw [hsub]; linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; positivity
    -- Partition B into disjoint Lpart, Mpart, Rpart
    have hBeq : B = Lpart ∪ (Mpart ∪ Rpart) := by
      apply Finset.Subset.antisymm hcover
      intro n hn
      simp only [Finset.mem_union, Finset.mem_filter, Lpart, Mpart, Rpart] at hn
      rcases hn with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    have hdisj1 : Disjoint Lpart (Mpart ∪ Rpart) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Lpart, Mpart, Rpart] at h1 h2
      rcases h2 with h2 | h2 <;> linarith [h1.2, h2.2]
    have hdisj2 : Disjoint Mpart Rpart := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_filter, Mpart, Rpart] at h1 h2; linarith [h1.2.2, h2.2]
    rw [hBeq, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have hLn : ‖∑ n ∈ Lpart, e (g n)‖ ≤ (Lpart.card : ℝ) :=
      (norm_sum_le _ _).trans (by simp)
    have hRn : ‖∑ n ∈ Rpart, e (g n)‖ ≤ (Rpart.card : ℝ) :=
      (norm_sum_le _ _).trans (by simp)
    calc ‖(∑ n ∈ Lpart, e (g n)) + ((∑ n ∈ Mpart, e (g n)) + (∑ n ∈ Rpart, e (g n)))‖
        ≤ ‖∑ n ∈ Lpart, e (g n)‖ + ‖(∑ n ∈ Mpart, e (g n)) + (∑ n ∈ Rpart, e (g n))‖ := norm_add_le _ _
      _ ≤ ‖∑ n ∈ Lpart, e (g n)‖ + (‖∑ n ∈ Mpart, e (g n)‖ + ‖∑ n ∈ Rpart, e (g n)‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ (δ / lam + 1) + (1 / δ + (δ / lam + 1)) := by linarith
      _ = 1 / δ + 2 * (δ / lam + 1) := by ring
  -- Sum over all blocks k ∈ [k₀, k₁] plus the single term n = N - 1
  have hpart : ∑ n ∈ Finset.range (N - 1), e (g n) =
      ∑ k ∈ Finset.Icc k₀ k₁, ∑ n ∈ (Finset.range (N - 1)).filter (fun n => ⌊a n⌋ = k), e (g n) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext n; simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · intro hn
        refine ⟨⌊a n⌋, ⟨Int.floor_mono (ha_mono 0 n (Nat.zero_le _) (by omega)),
          Int.floor_mono (ha_mono n (N - 2) (by omega) (by omega))⟩, hn, rfl⟩
      · rintro ⟨_, _, hn, _⟩; exact hn
    · intro k₁' _ k₂' _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro n h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hnum_blocks : ((Finset.Icc k₀ k₁).card : ℝ) ≤ (N : ℝ) * (ρ * lam) + 2 := by
    have hc : (Finset.Icc k₀ k₁).card = (k₁ + 1 - k₀).toNat := Int.card_Icc k₀ k₁
    have hcr : ((Finset.Icc k₀ k₁).card : ℝ) = (k₁ : ℝ) - (k₀ : ℝ) + 1 := by
      rw [hc]
      have : ((k₁ + 1 - k₀).toNat : ℤ) = k₁ + 1 - k₀ := Int.toNat_of_nonneg (by omega)
      have := congr_arg (fun z : ℤ => (z : ℝ)) this
      push_cast at this; linarith
    have hk0 : a 0 - 1 < (k₀ : ℝ) := Int.sub_one_lt_floor (a 0)
    have hk1 : (k₁ : ℝ) ≤ a (N - 2) := Int.floor_le (a (N - 2))
    linarith
  have hper_block : 1 / δ + 2 * (δ / lam + 1) ≤ 5 / δ := by
    have h1 : δ / lam = 1 / δ := by rw [← hδsq]; field_simp [hδpos.ne']
    have h2 : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδpos]; linarith
    rw [h1]
    have h5 : 1 / δ + 2 * (1 / δ + 1) ≤ 5 * (1 / δ) := by linarith
    calc 1 / δ + 2 * (1 / δ + 1) ≤ 5 * (1 / δ) := h5
      _ = 5 / δ := by ring
  have hlast : ∑ n ∈ Finset.range N, e (g n) = (∑ n ∈ Finset.range (N - 1), e (g n)) + e (g ((N - 1 : ℕ) : ℝ)) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega]
    rw [Finset.sum_range_succ]
  rw [hlast]
  have hmain : ‖∑ n ∈ Finset.range (N - 1), e (g n)‖ ≤ ((N : ℝ) * (ρ * lam) + 2) * (5 / δ) := by
    rw [hpart]
    calc ‖∑ k ∈ Finset.Icc k₀ k₁, ∑ n ∈ (Finset.range (N - 1)).filter (fun n => ⌊a n⌋ = k), e (g n)‖
        ≤ ∑ k ∈ Finset.Icc k₀ k₁, ‖∑ n ∈ (Finset.range (N - 1)).filter (fun n => ⌊a n⌋ = k), e (g n)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc k₀ k₁, (5 / δ) := Finset.sum_le_sum fun k _ => (hblock k).trans hper_block
      _ = ((Finset.Icc k₀ k₁).card : ℝ) * (5 / δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) * (ρ * lam) + 2) * (5 / δ) := mul_le_mul_of_nonneg_right hnum_blocks (by positivity)
  have h1le : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδpos]; linarith
  have hrpow1 : lam ^ (1 / 2 : ℝ) = δ := (Real.sqrt_eq_rpow lam).symm
  have hrpow2 : lam ^ (-(1 / 2 : ℝ)) = 1 / δ := by
    rw [Real.rpow_neg hlam.le, ← Real.sqrt_eq_rpow, one_div]
  have hlam_div : lam / δ = δ := by rw [← hδsq]; field_simp [hδpos.ne']
  calc ‖(∑ n ∈ Finset.range (N - 1), e (g n)) + e (g ((N - 1 : ℕ) : ℝ))‖
      ≤ ‖∑ n ∈ Finset.range (N - 1), e (g n)‖ + ‖e (g ((N - 1 : ℕ) : ℝ))‖ := norm_add_le _ _
    _ ≤ ((N : ℝ) * (ρ * lam) + 2) * (5 / δ) + 1 := by simp [norm_e]; linarith
    _ = 5 * ρ * ((N : ℝ) * (lam / δ)) + 10 * (1 / δ) + 1 := by ring
    _ ≤ 5 * ρ * ((N : ℝ) * (lam / δ)) + 11 * (1 / δ) := by linarith
    _ = 5 * ρ * ((N : ℝ) * δ) + 11 * (1 / δ) := by rw [hlam_div]
    _ ≤ 12 * ρ * ((N : ℝ) * lam ^ (1 / 2 : ℝ) + lam ^ (-(1 / 2 : ℝ))) := by
        rw [hrpow1, hrpow2]; nlinarith [show 0 ≤ (N : ℝ) * δ by positivity, show 0 ≤ 1 / δ by positivity]

/-- Weyl–van der Corput A-process inequality. -/
lemma weyl_van_der_corput (f : ℕ → ℝ) (N H : ℕ) (hH : 1 ≤ H) :
    ‖∑ n ∈ Finset.range N, e (f n)‖ ^ 2 ≤
      ((N + H : ℝ) / (H : ℝ)) *
        ((N : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (H - 1), ‖∑ n ∈ Finset.range (N - h), e (f (n + h) - f n)‖) := by
  let g : ℤ → ℂ := fun n => if 0 ≤ n ∧ n < N then e (f n.toNat) else 0
  have hsum_eq : (H : ℂ) * ∑ n ∈ Finset.range N, e (f n) =
      ∑ m ∈ Finset.range (N + H), ∑ j ∈ Finset.range H, g ((m : ℤ) - (j : ℤ)) := by
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.range H,
        ∑ m ∈ Finset.range (N + H), g ((m : ℤ) - (j : ℤ)) = ∑ n ∈ Finset.range N, e (f n) := by
      intro j hj
      have hjlt : j < H := Finset.mem_range.mp hj
      have h1 : ∑ m ∈ Finset.range (N + H), g ((m : ℤ) - (j : ℤ)) =
          ∑ m ∈ (Finset.range (N + H)).filter (fun m => j ≤ m ∧ m < N + j), g ((m : ℤ) - (j : ℤ)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro m hm hnot
        simp only [Finset.mem_filter, Finset.mem_range, not_and, not_lt] at hnot
        have : ¬ (0 ≤ (m : ℤ) - (j : ℤ) ∧ (m : ℤ) - (j : ℤ) < (N : ℤ)) := by
          by_cases hjm : j ≤ m
          · have := hnot (Finset.mem_range.mp hm) hjm; omega
          · omega
        exact if_neg this
      rw [h1]
      refine Finset.sum_bij (fun m _ => m - j) ?_ ?_ ?_ ?_
      · intro m hm; simp at hm ⊢; omega
      · intro a ha b hb heq; simp at ha hb; omega
      · intro n hn; simp at hn; exact ⟨n + j, by simp; omega, by omega⟩
      · intro m hm
        simp only [Finset.mem_filter] at hm
        have hcond : 0 ≤ (m : ℤ) - (j : ℤ) ∧ (m : ℤ) - (j : ℤ) < (N : ℤ) := by omega
        simp only [g, hcond, and_self, ↓reduceIte]
        congr 2; omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcs : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.range N, e (f n)‖ ^ 2 ≤
      (N + H : ℝ) * ∑ m ∈ Finset.range (N + H), ‖∑ j ∈ Finset.range H, g ((m : ℤ) - (j : ℤ))‖ ^ 2 := by
    have hnorm := congr_arg (fun z : ℂ => ‖z‖ ^ 2) hsum_eq
    simp only [norm_mul, Complex.norm_natCast, mul_pow] at hnorm
    rw [hnorm]
    calc ‖∑ m ∈ Finset.range (N + H), ∑ j ∈ Finset.range H, g ((m : ℤ) - (j : ℤ))‖ ^ 2
        ≤ (∑ m ∈ Finset.range (N + H), ‖∑ j ∈ Finset.range H, g ((m : ℤ) - (j : ℤ))‖) ^ 2 := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (Finset.range (N + H)).card *
          ∑ m ∈ Finset.range (N + H), ‖∑ j ∈ Finset.range H, g ((m : ℤ) - (j : ℤ))‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (N + H : ℝ) *
          ∑ m ∈ Finset.range (N + H), ‖∑ j ∈ Finset.range H, g ((m : ℤ) - (j : ℤ))‖ ^ 2 := by
          rw [Finset.card_range]; push_cast; rfl
  -- Expand ∑_m ‖∑_j g(m-j)‖^2 into diagonal + off-diagonal
  have hexpand : ∑ m ∈ Finset.range (N + H), ‖∑ j ∈ Finset.range H, g ((m : ℤ) - (j : ℤ))‖ ^ 2 ≤
      (H : ℝ) * ((N : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (H - 1),
        ‖∑ n ∈ Finset.range (N - h), e (f (n + h) - f n)‖) := by
    have hsq_re : ∀ z : ℂ, (‖z‖ ^ 2 : ℝ) = (z * starRingEnd ℂ z).re := fun z => by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hre_eq : ∑ m ∈ Finset.range (N + H), ‖∑ j ∈ Finset.range H, g ((m : ℤ) - (j : ℤ))‖ ^ 2 =
        (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
          ∑ m ∈ Finset.range (N + H), g ((m : ℤ) - (j₁ : ℤ)) * starRingEnd ℂ (g ((m : ℤ) - (j₂ : ℤ)))).re := by
      simp_rw [hsq_re, ← Complex.re_sum]
      congr 1
      calc ∑ m ∈ Finset.range (N + H), (∑ j ∈ Finset.range H, g ((m : ℤ) - (j : ℤ))) *
              starRingEnd ℂ (∑ j ∈ Finset.range H, g ((m : ℤ) - (j : ℤ)))
          = ∑ m ∈ Finset.range (N + H), ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
              g ((m : ℤ) - (j₁ : ℤ)) * starRingEnd ℂ (g ((m : ℤ) - (j₂ : ℤ))) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₁ _ => Finset.mul_sum _ _ _
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    have hpair_eq : ∀ j₁ ∈ Finset.range H, ∀ j₂ ∈ Finset.range H,
        ‖∑ m ∈ Finset.range (N + H), g ((m : ℤ) - (j₁ : ℤ)) * starRingEnd ℂ (g ((m : ℤ) - (j₂ : ℤ)))‖ =
          if j₁ = j₂ then (N : ℝ)
          else if j₂ < j₁ then ‖∑ n ∈ Finset.range (N - (j₁ - j₂)), e (f (n + (j₁ - j₂)) - f n)‖
          else ‖∑ n ∈ Finset.range (N - (j₂ - j₁)), e (f (n + (j₂ - j₁)) - f n)‖ := by
      intro j₁ hj₁ j₂ hj₂
      have hj₁lt : j₁ < H := Finset.mem_range.mp hj₁
      have hj₂lt : j₂ < H := Finset.mem_range.mp hj₂
      have hshift : ∀ a b : ℕ, a < H → b < H → b ≤ a →
          ∑ m ∈ Finset.range (N + H), g ((m : ℤ) - (b : ℤ)) * starRingEnd ℂ (g ((m : ℤ) - (a : ℤ))) =
            ∑ n ∈ Finset.range (N - (a - b)), e (f (n + (a - b)) - f n) := by
        intro a b ha hb hba
        have h1 : ∑ m ∈ Finset.range (N + H), g ((m : ℤ) - (b : ℤ)) * starRingEnd ℂ (g ((m : ℤ) - (a : ℤ))) =
            ∑ m ∈ (Finset.range (N + H)).filter (fun m => a ≤ m ∧ m < N + b),
              g ((m : ℤ) - (b : ℤ)) * starRingEnd ℂ (g ((m : ℤ) - (a : ℤ))) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro m hm hnot
          simp only [Finset.mem_filter, not_and, not_lt] at hnot
          by_cases hlow : m < a
          · have h1' : ¬ (0 ≤ (m : ℤ) - (a : ℤ) ∧ (m : ℤ) - (a : ℤ) < (N : ℤ)) := by omega
            simp only [g, if_neg h1', map_zero, mul_zero]
          · have hhi : N + b ≤ m := hnot hm (le_of_not_gt hlow)
            have h1' : ¬ (0 ≤ (m : ℤ) - (b : ℤ) ∧ (m : ℤ) - (b : ℤ) < (N : ℤ)) := by omega
            simp only [g, if_neg h1', zero_mul]
        rw [h1]
        refine Finset.sum_bij (fun m _ => m - a) ?_ ?_ ?_ ?_
        · intro m hm; simp at hm ⊢; omega
        · intro x hx y hy heq; simp at hx hy; omega
        · intro n hn; simp at hn; exact ⟨n + a, by simp; omega, by omega⟩
        · intro m hm
          simp only [Finset.mem_filter] at hm
          have hc1 : 0 ≤ (m : ℤ) - (b : ℤ) ∧ (m : ℤ) - (b : ℤ) < (N : ℤ) := by omega
          have hc2 : 0 ≤ (m : ℤ) - (a : ℤ) ∧ (m : ℤ) - (a : ℤ) < (N : ℤ) := by omega
          have ht1 : ((m : ℤ) - (b : ℤ)).toNat = m - a + (a - b) := by omega
          have ht2 : ((m : ℤ) - (a : ℤ)).toNat = m - a := by omega
          simp only [g, if_pos hc1, if_pos hc2, ht1, ht2, ← e_sub]
      by_cases heq : j₁ = j₂
      · subst heq
        simp only [↓reduceIte]
        have := hshift j₁ j₁ hj₁lt hj₁lt le_rfl
        simp only [Nat.sub_self, Nat.sub_zero, add_zero, sub_self, e_zero, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one] at this
        rw [this, Complex.norm_natCast]
      · simp only [heq, ↓reduceIte]
        split_ifs with hlt
        · have hconj : ∑ m ∈ Finset.range (N + H), g ((m : ℤ) - (j₁ : ℤ)) * starRingEnd ℂ (g ((m : ℤ) - (j₂ : ℤ))) =
              starRingEnd ℂ (∑ m ∈ Finset.range (N + H), g ((m : ℤ) - (j₂ : ℤ)) * starRingEnd ℂ (g ((m : ℤ) - (j₁ : ℤ)))) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun m _ => by simp [mul_comm]
          rw [hconj, Complex.norm_conj, hshift j₁ j₂ hj₁lt hj₂lt hlt.le]
        · rw [hshift j₂ j₁ hj₂lt hj₁lt (by omega)]
    rw [hre_eq]
    calc (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
            ∑ m ∈ Finset.range (N + H), g ((m : ℤ) - (j₁ : ℤ)) * starRingEnd ℂ (g ((m : ℤ) - (j₂ : ℤ)))).re
        ≤ ‖∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
            ∑ m ∈ Finset.range (N + H), g ((m : ℤ) - (j₁ : ℤ)) * starRingEnd ℂ (g ((m : ℤ) - (j₂ : ℤ)))‖ :=
          Complex.re_le_norm _
      _ ≤ ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
            ‖∑ m ∈ Finset.range (N + H), g ((m : ℤ) - (j₁ : ℤ)) * starRingEnd ℂ (g ((m : ℤ) - (j₂ : ℤ)))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ = ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
            (if j₁ = j₂ then (N : ℝ)
             else if j₂ < j₁ then ‖∑ n ∈ Finset.range (N - (j₁ - j₂)), e (f (n + (j₁ - j₂)) - f n)‖
             else ‖∑ n ∈ Finset.range (N - (j₂ - j₁)), e (f (n + (j₂ - j₁)) - f n)‖) :=
          Finset.sum_congr rfl fun j₁ hj₁ => Finset.sum_congr rfl fun j₂ hj₂ => hpair_eq j₁ hj₁ j₂ hj₂
      _ ≤ (H : ℝ) * ((N : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (H - 1),
            ‖∑ n ∈ Finset.range (N - h), e (f (n + h) - f n)‖) := by
          have hrow : ∀ j₁ ∈ Finset.range H,
              ∑ j₂ ∈ Finset.range H,
                (if j₁ = j₂ then (N : ℝ)
                 else if j₂ < j₁ then ‖∑ n ∈ Finset.range (N - (j₁ - j₂)), e (f (n + (j₁ - j₂)) - f n)‖
                 else ‖∑ n ∈ Finset.range (N - (j₂ - j₁)), e (f (n + (j₂ - j₁)) - f n)‖) ≤
              (N : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (H - 1),
                ‖∑ n ∈ Finset.range (N - h), e (f (n + h) - f n)‖ := by
            intro j₁ hj₁
            have hj₁lt : j₁ < H := Finset.mem_range.mp hj₁
            let F : ℕ → ℝ := fun h => ‖∑ n ∈ Finset.range (N - h), e (f (n + h) - f n)‖
            have hpart : ∑ j₂ ∈ Finset.range H,
                (if j₁ = j₂ then (N : ℝ) else if j₂ < j₁ then F (j₁ - j₂) else F (j₂ - j₁)) =
                (N : ℝ) + (∑ j₂ ∈ (Finset.range H).filter (· < j₁), F (j₁ - j₂)) +
                (∑ j₂ ∈ (Finset.range H).filter (j₁ < ·), F (j₂ - j₁)) := by
              rw [← Finset.add_sum_erase _ _ hj₁]
              simp only [↓reduceIte]
              have hsplit : (Finset.range H).erase j₁ =
                  (Finset.range H).filter (· < j₁) ∪ (Finset.range H).filter (j₁ < ·) := by
                ext j; simp; omega
              have hdisj : Disjoint ((Finset.range H).filter (· < j₁)) ((Finset.range H).filter (j₁ < ·)) := by
                rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
              rw [hsplit, Finset.sum_union hdisj, add_assoc]
              congr 1; congr 1
              · refine Finset.sum_congr rfl fun j hj => by
                  simp only [Finset.mem_filter] at hj; simp [hj.2.ne', hj.2]
              · refine Finset.sum_congr rfl fun j hj => by
                  simp only [Finset.mem_filter] at hj; simp [hj.2.ne, hj.2.not_gt]
            rw [hpart]
            have hleft : ∑ j₂ ∈ (Finset.range H).filter (· < j₁), F (j₁ - j₂) ≤
                ∑ h ∈ Finset.Icc 1 (H - 1), F h := by
              have hinj : ∑ j₂ ∈ (Finset.range H).filter (· < j₁), F (j₁ - j₂) =
                  ∑ h ∈ Finset.Icc 1 j₁, F h := by
                refine Finset.sum_bij (fun j _ => j₁ - j) ?_ ?_ ?_ ?_
                · intro j hj; simp at hj ⊢; omega
                · intro a ha b hb heq; simp at ha hb; omega
                · intro h hh; simp at hh; exact ⟨j₁ - h, by simp; omega, by omega⟩
                · intro _ _; rfl
              rw [hinj]
              exact Finset.sum_le_sum_of_subset_of_nonneg (by intro h hh; simp at hh ⊢; omega)
                (fun _ _ _ => norm_nonneg _)
            have hright : ∑ j₂ ∈ (Finset.range H).filter (j₁ < ·), F (j₂ - j₁) ≤
                ∑ h ∈ Finset.Icc 1 (H - 1), F h := by
              have hinj : ∑ j₂ ∈ (Finset.range H).filter (j₁ < ·), F (j₂ - j₁) =
                  ∑ h ∈ Finset.Icc 1 (H - 1 - j₁), F h := by
                refine Finset.sum_bij (fun j _ => j - j₁) ?_ ?_ ?_ ?_
                · intro j hj; simp at hj ⊢; omega
                · intro a ha b hb heq; simp at ha hb; omega
                · intro h hh; simp at hh; exact ⟨j₁ + h, by simp; omega, by omega⟩
                · intro _ _; rfl
              rw [hinj]
              exact Finset.sum_le_sum_of_subset_of_nonneg (by intro h hh; simp at hh ⊢; omega)
                (fun _ _ _ => norm_nonneg _)
            linarith
          calc _ ≤ ∑ _j₁ ∈ Finset.range H,
                ((N : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (H - 1),
                  ‖∑ n ∈ Finset.range (N - h), e (f (n + h) - f n)‖) :=
                Finset.sum_le_sum hrow
            _ = (H : ℝ) * ((N : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (H - 1),
                  ‖∑ n ∈ Finset.range (N - h), e (f (n + h) - f n)‖) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  calc ‖∑ n ∈ Finset.range N, e (f n)‖ ^ 2
      ≤ ((N + H : ℝ) * ∑ m ∈ Finset.range (N + H), ‖∑ j ∈ Finset.range H, g ((m : ℤ) - (j : ℤ))‖ ^ 2) /
        (H : ℝ) ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    _ ≤ ((N + H : ℝ) * ((H : ℝ) * ((N : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (H - 1),
          ‖∑ n ∈ Finset.range (N - h), e (f (n + h) - f n)‖))) / (H : ℝ) ^ 2 := by gcongr
    _ = ((N + H : ℝ) / (H : ℝ)) *
        ((N : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (H - 1), ‖∑ n ∈ Finset.range (N - h), e (f (n + h) - f n)‖) := by
        field_simp [hHpos.ne']

lemma sum_rpow_neg_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2) (H : ℕ) :
    ∑ h ∈ Finset.Icc 1 H, (h : ℝ) ^ (-θ) ≤ 2 * (H : ℝ) ^ (1 - θ) := by
  have hstep : ∀ h : ℕ, 1 ≤ h →
      (h : ℝ) ^ (-θ) ≤ ((h : ℝ) ^ (1 - θ) - ((h - 1 : ℕ) : ℝ) ^ (1 - θ)) / (1 - θ) := by
    intro h hh
    by_cases h1 : h = 1
    · subst h1; simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero]
      rw [Real.zero_rpow (by linarith), sub_zero, le_div_iff₀ (by linarith)]
      linarith
    · have hh2 : 2 ≤ h := by omega
      have hpos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h - 1)
      have hlt : ((h - 1 : ℕ) : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : h - 1 < h)
      have hdiff : ∀ x ∈ Set.Icc ((h - 1 : ℕ) : ℝ) (h : ℝ),
          HasDerivAt (fun t : ℝ => t ^ (1 - θ)) ((1 - θ) * x ^ (-θ)) x := fun x hx => by
        have hxpos : 0 < x := lt_of_lt_of_le hpos hx.1
        convert Real.hasDerivAt_rpow_const (Or.inl hxpos.ne') (p := 1 - θ) using 1
        ring_nf
      obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - θ))
        (fun x => (1 - θ) * x ^ (-θ)) hlt
        (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt)
        (fun x hx => hdiff x ⟨hx.1.le, hx.2.le⟩)
      have hsub1 : (h : ℝ) - ((h - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hsub1, div_one] at hξeq
      rw [← hξeq, show (1 - θ) * ξ ^ (-θ) / (1 - θ) = ξ ^ (-θ) by field_simp [show 1 - θ ≠ 0 by linarith]]
      exact Real.rpow_le_rpow_of_nonpos (lt_trans hpos hξ.1) hξ.2.le (by linarith)
  have htele : ∑ h ∈ Finset.Icc 1 H, ((h : ℝ) ^ (1 - θ) - ((h - 1 : ℕ) : ℝ) ^ (1 - θ)) =
      (H : ℝ) ^ (1 - θ) := by
    induction H with
    | zero => simp [Real.zero_rpow (by linarith : 1 - θ ≠ 0)]
    | succ k ih =>
      have hs : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp; omega
      rw [hs, Finset.sum_insert (by simp), ih]
      simp
  calc ∑ h ∈ Finset.Icc 1 H, (h : ℝ) ^ (-θ)
      ≤ ∑ h ∈ Finset.Icc 1 H, ((h : ℝ) ^ (1 - θ) - ((h - 1 : ℕ) : ℝ) ^ (1 - θ)) / (1 - θ) :=
        Finset.sum_le_sum fun h hh => hstep h (Finset.mem_Icc.mp hh).1
    _ = (H : ℝ) ^ (1 - θ) / (1 - θ) := by rw [← Finset.sum_div, htele]
    _ ≤ 2 * (H : ℝ) ^ (1 - θ) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [Real.rpow_nonneg (Nat.cast_nonneg H) (1 - θ)]

/-- Smoothness predicate: `f` is `C^k` on an open neighborhood of `[0, N]`. -/
def SmoothOpen (k : ℕ) (f : ℝ → ℝ) (N : ℕ) : Prop :=
  ∃ U : Set ℝ, IsOpen U ∧ Set.Icc (0 : ℝ) (N : ℝ) ⊆ U ∧
    (∀ m < k, ∀ x ∈ U, DifferentiableAt ℝ (iteratedDeriv m f) x) ∧
    ContinuousOn (iteratedDeriv k f) (Set.Icc (0 : ℝ) (N : ℝ))

lemma SmoothOpen_to_SmoothUpTo {k N : ℕ} {f : ℝ → ℝ} (hf : SmoothOpen k f N) :
    SmoothUpTo k f N := by
  obtain ⟨U, _, hsub, hd, hc⟩ := hf
  exact ⟨fun m hm x hx => hd m hm x (hsub hx), hc⟩

lemma iteratedDeriv_shift_sub_open (m : ℕ) (f : ℝ → ℝ) (h : ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hf : ∀ j < m, ∀ x ∈ U, DifferentiableAt ℝ (iteratedDeriv j f) x)
    {x : ℝ} (hx1 : x ∈ U) (hx2 : x + h ∈ U) :
    iteratedDeriv m (fun y => f (y + h) - f y) x =
      iteratedDeriv m f (x + h) - iteratedDeriv m f x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hV : IsOpen (U ∩ (fun y => y + h) ⁻¹' U) :=
      hU.inter (hU.preimage (continuous_id.add continuous_const))
    have hloc : iteratedDeriv m (fun y => f (y + h) - f y) =ᶠ[nhds x]
        fun y => iteratedDeriv m f (y + h) - iteratedDeriv m f y :=
      Filter.eventually_of_mem (hV.mem_nhds ⟨hx1, hx2⟩) fun y hy =>
        ih (fun j hj z hz => hf j (Nat.lt_succ_of_lt hj) z hz) hy.1 hy.2
    rw [hloc.deriv_eq]
    have hd1 : HasDerivAt (fun y => iteratedDeriv m f (y + h))
        (deriv (iteratedDeriv m f) (x + h)) x := by
      simpa [Function.comp_def] using
        (hf m (Nat.lt_succ_self m) (x + h) hx2).hasDerivAt.comp x ((hasDerivAt_id x).add_const h)
    have hd2 : HasDerivAt (iteratedDeriv m f) (deriv (iteratedDeriv m f) x) x :=
      (hf m (Nat.lt_succ_self m) x hx1).hasDerivAt
    exact (hd1.sub hd2).deriv

lemma quad_bound_vdc {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (4 + 4 * a) * x ^ 2 + 16 * a * y ^ 2 ≤ (4 + 16 * a) * (x + y) ^ 2 := by
  nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg hx hy]

lemma combine_three_le {x y z c u : ℝ} (hc : 0 ≤ c) (hx : x ≤ u) (hy : y ≤ u) (hz : z ≤ u) :
    x + y + c * z ≤ (2 + c) * u := by
  have h1 := add_le_add (add_le_add hx hy) (mul_le_mul_of_nonneg_left hz hc)
  have h2 : u + u + c * u = (2 + c) * u := by ring
  exact h1.trans_eq h2

theorem vdc_deriv_test (k : ℕ) (hk : 2 ≤ k) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (N : ℕ) (f : ℝ → ℝ) (lam : ℝ),
      0 < lam →
      SmoothOpen k f N →
      (∀ x ∈ Set.Icc (0 : ℝ) (N : ℝ), lam ≤ |iteratedDeriv k f x| ∧ |iteratedDeriv k f x| ≤ ρ * lam) →
      ‖∑ n ∈ Finset.range N, e (f n)‖ ≤
        A * ((N : ℝ) * lam ^ (1 / ((2 ^ k - 2 : ℕ) : ℝ)) +
             (N : ℝ) ^ (1 - 1 / ((2 ^ (k - 2) : ℕ) : ℝ)) * lam ^ (-(1 / ((2 ^ k - 2 : ℕ) : ℝ)))) := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨12 * ρ, by positivity, fun N f lam hlam hC hbd => ?_⟩
    have h := vdc_second_deriv N f lam ρ hlam hρ (SmoothOpen_to_SmoothUpTo hC) hbd
    simpa using h
  | succ k hk ih =>
    obtain ⟨Ak, hAk, hIH⟩ := ih
    refine ⟨Real.sqrt (4 + 16 * Ak) + 2, by positivity, fun N f lam hlam hC hbd => ?_⟩
    obtain ⟨U, hU_open, hU_sub, hU_diff, hU_cont⟩ := hC
    set Qk : ℕ := 2 ^ k - 2
    set Q1 : ℕ := 2 ^ (k + 1) - 2
    have hQk_ge : 2 ≤ Qk := by
      have : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    have hQ1_eq : Q1 = 2 * (Qk + 1) := by
      simp only [Q1, Qk, pow_succ]
      have : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    have hQ1_pos : (0 : ℝ) < (Q1 : ℝ) := by
      have : 2 ≤ Q1 := by omega
      positivity
    have hQk_pos : (0 : ℝ) < (Qk : ℝ) := by
      have : 2 ≤ Qk := hQk_ge
      positivity
    set αk : ℝ := 1 / ((2 ^ (k - 2) : ℕ) : ℝ)
    set α1 : ℝ := 1 / ((2 ^ (k + 1 - 2) : ℕ) : ℝ)
    have hα1_eq : α1 = αk / 2 := by
      simp only [α1, αk]
      have : k + 1 - 2 = (k - 2) + 1 := by omega
      rw [this, pow_succ]; push_cast; field_simp
    have hα1_le : α1 ≤ 1 / 2 := by
      simp only [α1]
      apply one_div_le_one_div_of_le (by norm_num)
      have : 1 ≤ k + 1 - 2 := by omega
      calc (2 : ℝ) = (2 ^ 1 : ℕ) := by norm_num
        _ ≤ ((2 ^ (k + 1 - 2) : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) this
    set Hreal : ℝ := lam ^ (-(2 / (Q1 : ℝ)))
    have hHreal_pos : 0 < Hreal := Real.rpow_pos_of_pos hlam _
    -- Case 1: Hreal < 1 (i.e. lam > 1)
    by_cases hHsmall : Hreal < 1
    · have hlam1 : 1 < lam := by
        by_contra hle; push Not at hle
        have h1 : 1 ≤ lam ^ (-(2 / (Q1 : ℝ))) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hle (neg_nonpos.mpr (by positivity))
        linarith
      calc ‖∑ n ∈ Finset.range N, e (f n)‖
          ≤ (N : ℝ) := (norm_sum_le _ _).trans (by simp)
        _ ≤ (N : ℝ) * lam ^ (1 / (Q1 : ℝ)) := by
            have : 1 ≤ lam ^ (1 / (Q1 : ℝ)) := Real.one_le_rpow hlam1.le (by positivity)
            nlinarith
        _ ≤ (Real.sqrt (4 + 16 * Ak) + 2) *
            ((N : ℝ) * lam ^ (1 / (Q1 : ℝ)) + (N : ℝ) ^ (1 - α1) * lam ^ (-(1 / (Q1 : ℝ)))) := by
            have h1 : 1 ≤ Real.sqrt (4 + 16 * Ak) + 2 := by linarith [Real.sqrt_nonneg (4 + 16 * Ak)]
            have h2 : 0 ≤ (N : ℝ) ^ (1 - α1) * lam ^ (-(1 / (Q1 : ℝ))) := by positivity
            have h3 : 0 ≤ (N : ℝ) * lam ^ (1 / (Q1 : ℝ)) := by positivity
            nlinarith
    push Not at hHsmall
    -- Case 2: Hreal > N / 2
    by_cases hHbig : (N : ℝ) / 2 < Hreal
    · have hsqrt : Real.sqrt ((N : ℝ) / 2) ≤ lam ^ (-(1 / (Q1 : ℝ))) := by
        have : lam ^ (-(1 / (Q1 : ℝ))) = Real.sqrt Hreal := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le]
          congr 1; ring
        rw [this]; exact Real.sqrt_le_sqrt hHbig.le
      have hterm2 : (N : ℝ) / 2 ≤ (N : ℝ) ^ (1 - α1) * lam ^ (-(1 / (Q1 : ℝ))) := by
        by_cases hN0 : N = 0
        · subst hN0; simp; positivity
        · have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
          have hNpow : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 - α1) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
          calc (N : ℝ) / 2
              ≤ (N : ℝ) / Real.sqrt 2 := by
                apply div_le_div_of_nonneg_left hNpos.le (Real.sqrt_pos.mpr (by norm_num))
                have : Real.sqrt 2 ≤ 2 := by
                  calc Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
                    _ = 2 := by norm_num
                exact this
            _ = (N : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt ((N : ℝ) / 2) := by
                rw [← Real.sqrt_eq_rpow, Real.sqrt_div hNpos.le]
                have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
                field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
                exact hsq.symm
            _ ≤ (N : ℝ) ^ (1 - α1) * lam ^ (-(1 / (Q1 : ℝ))) :=
                mul_le_mul hNpow hsqrt (by positivity) (by positivity)
      calc ‖∑ n ∈ Finset.range N, e (f n)‖
          ≤ (N : ℝ) := (norm_sum_le _ _).trans (by simp)
        _ ≤ 2 * ((N : ℝ) ^ (1 - α1) * lam ^ (-(1 / (Q1 : ℝ)))) := by linarith
        _ ≤ (Real.sqrt (4 + 16 * Ak) + 2) *
            ((N : ℝ) * lam ^ (1 / (Q1 : ℝ)) + (N : ℝ) ^ (1 - α1) * lam ^ (-(1 / (Q1 : ℝ)))) := by
            have h1 : 0 ≤ (N : ℝ) * lam ^ (1 / (Q1 : ℝ)) := by positivity
            have h2 : 0 ≤ Real.sqrt (4 + 16 * Ak) := Real.sqrt_nonneg _
            nlinarith
    push Not at hHbig
    -- Case 3: 1 ≤ Hreal ≤ N / 2. Apply Weyl A-process with H = ⌊Hreal⌋₊.
    set H : ℕ := ⌊Hreal⌋₊
    have hH1 : 1 ≤ H := Nat.one_le_floor_iff Hreal |>.mpr hHsmall
    have hH_le_real : (H : ℝ) ≤ Hreal := Nat.floor_le hHreal_pos.le
    have hH_ge_half : Hreal / 2 ≤ (H : ℝ) := by
      have : Hreal < (H : ℝ) + 1 := Nat.lt_floor_add_one Hreal
      have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
      linarith
    have hH_le_N : 2 * H ≤ N := by
      have : (H : ℝ) ≤ (N : ℝ) / 2 := hH_le_real.trans hHbig
      have : (2 * H : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast this
    -- Apply IH to each g_h(x) = f(x + h) - f(x) for 1 ≤ h ≤ H - 1
    have hinner : ∀ h ∈ Finset.Icc 1 (H - 1),
        ‖∑ n ∈ Finset.range (N - h), e (f (n + h : ℕ) - f (n : ℝ))‖ ≤
          Ak * ((N : ℝ) * ((h : ℝ) * lam) ^ (1 / (Qk : ℝ)) +
                (N : ℝ) ^ (1 - αk) * ((h : ℝ) * lam) ^ (-(1 / (Qk : ℝ)))) := by
      intro h hh
      obtain ⟨hh1, hhH⟩ := Finset.mem_Icc.mp hh
      have hhpos : (0 : ℝ) < (h : ℝ) := by positivity
      let g : ℝ → ℝ := fun x => f (x + (h : ℝ)) - f x
      have hsub_eq : ((N - h : ℕ) : ℝ) + (h : ℝ) = (N : ℝ) := by
        exact_mod_cast (by omega : N - h + h = N)
      let V : Set ℝ := U ∩ (fun y => y + (h : ℝ)) ⁻¹' U
      have hV_open : IsOpen V := hU_open.inter (hU_open.preimage (continuous_id.add continuous_const))
      have hV_sub : Set.Icc (0 : ℝ) ((N - h : ℕ) : ℝ) ⊆ V := fun x hx =>
        ⟨hU_sub ⟨hx.1, by linarith [hx.2]⟩, hU_sub ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
      have hCg : SmoothOpen k g (N - h) := by
        refine ⟨V, hV_open, hV_sub, ?_, ?_⟩
        · intro m hm x hx
          have hloc : iteratedDeriv m g =ᶠ[nhds x]
              fun y => iteratedDeriv m f (y + (h : ℝ)) - iteratedDeriv m f y :=
            Filter.eventually_of_mem (hV_open.mem_nhds hx) fun y hy =>
              iteratedDeriv_shift_sub_open m f (h : ℝ) U hU_open
                (fun j hj z hz => hU_diff j (by omega) z hz) hy.1 hy.2
          have hd1 : DifferentiableAt ℝ (fun y => iteratedDeriv m f (y + (h : ℝ))) x :=
            (hU_diff m (by omega) (x + (h : ℝ)) hx.2).comp x (differentiableAt_id.add_const (h : ℝ))
          have hd2 : DifferentiableAt ℝ (iteratedDeriv m f) x :=
            hU_diff m (by omega) x hx.1
          exact (hd1.sub hd2).congr_of_eventuallyEq hloc
        · have heq : Set.EqOn (iteratedDeriv k g)
              (fun y => iteratedDeriv k f (y + (h : ℝ)) - iteratedDeriv k f y)
              (Set.Icc (0 : ℝ) ((N - h : ℕ) : ℝ)) := fun x hx =>
            iteratedDeriv_shift_sub_open k f (h : ℝ) U hU_open
              (fun j hj z hz => hU_diff j (by omega) z hz) (hV_sub hx).1 (hV_sub hx).2
          refine ContinuousOn.congr ?_ heq
          have hc1 : ContinuousOn (fun y => iteratedDeriv k f (y + (h : ℝ)))
              (Set.Icc (0 : ℝ) ((N - h : ℕ) : ℝ)) := fun x hx =>
            ((hU_diff k (Nat.lt_succ_self k) (x + (h : ℝ)) (hV_sub hx).2).continuousAt.comp
              (f := fun y : ℝ => y + (h : ℝ)) (continuousAt_id.add continuousAt_const)).continuousWithinAt
          have hc2 : ContinuousOn (iteratedDeriv k f) (Set.Icc (0 : ℝ) ((N - h : ℕ) : ℝ)) :=
            fun x hx => (hU_diff k (Nat.lt_succ_self k) x (hV_sub hx).1).continuousAt.continuousWithinAt
          exact hc1.sub hc2
      have hbdg : ∀ x ∈ Set.Icc (0 : ℝ) ((N - h : ℕ) : ℝ),
          (h : ℝ) * lam ≤ |iteratedDeriv k g x| ∧ |iteratedDeriv k g x| ≤ ρ * ((h : ℝ) * lam) := by
        intro x hx
        have hx1 : x ∈ Set.Icc (0 : ℝ) (N : ℝ) := ⟨hx.1, by linarith [hx.2]⟩
        have hx2 : x + (h : ℝ) ∈ Set.Icc (0 : ℝ) (N : ℝ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hdg : iteratedDeriv k g x = iteratedDeriv k f (x + (h : ℝ)) - iteratedDeriv k f x :=
          iteratedDeriv_shift_sub_open k f (h : ℝ) U hU_open
            (fun j hj z hz => hU_diff j (by omega) z hz) (hU_sub hx1) (hU_sub hx2)
        rw [hdg]
        have hdiff_it : ∀ y ∈ Set.Icc x (x + (h : ℝ)), DifferentiableAt ℝ (iteratedDeriv k f) y := fun y hy =>
          hU_diff k (Nat.lt_succ_self k) y (hU_sub ⟨by linarith [hx1.1, hy.1], by linarith [hx2.2, hy.2]⟩)
        obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope (iteratedDeriv k f) (by linarith : x < x + (h : ℝ))
          (fun y hy => (hdiff_it y hy).continuousAt.continuousWithinAt)
          (fun y hy => (hdiff_it y ⟨hy.1.le, hy.2.le⟩).differentiableWithinAt)
        have hξmem : ξ ∈ Set.Icc (0 : ℝ) (N : ℝ) := ⟨by linarith [hx1.1, hξ.1], by linarith [hx2.2, hξ.2]⟩
        have hval : iteratedDeriv k f (x + (h : ℝ)) - iteratedDeriv k f x =
            (h : ℝ) * iteratedDeriv (k + 1) f ξ := by
          rw [iteratedDeriv_succ]
          have : x + (h : ℝ) - x = (h : ℝ) := by ring
          rw [this] at hξeq
          have := congr_arg ((h : ℝ) * ·) hξeq
          field_simp [hhpos.ne'] at this
          linarith
        rw [hval, abs_mul, abs_of_pos hhpos]
        obtain ⟨h1, h2⟩ := hbd ξ hξmem
        exact ⟨by nlinarith, by nlinarith⟩
      have hres := hIH (N - h) g ((h : ℝ) * lam) (by positivity) hCg hbdg
      have hNle : ((N - h : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N h
      have hα_nn : 0 ≤ 1 - αk := by
        simp only [αk]
        have : (1 : ℝ) ≤ ((2 ^ (k - 2) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
        have : 1 / ((2 ^ (k - 2) : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact this
        linarith
      calc ‖∑ n ∈ Finset.range (N - h), e (f (n + h : ℕ) - f (n : ℝ))‖
          = ‖∑ n ∈ Finset.range (N - h), e (g n)‖ := by
            congr 1; refine Finset.sum_congr rfl fun n _ => by simp [g]
        _ ≤ Ak * (((N - h : ℕ) : ℝ) * ((h : ℝ) * lam) ^ (1 / (Qk : ℝ)) +
                  ((N - h : ℕ) : ℝ) ^ (1 - αk) * ((h : ℝ) * lam) ^ (-(1 / (Qk : ℝ)))) := hres
        _ ≤ Ak * ((N : ℝ) * ((h : ℝ) * lam) ^ (1 / (Qk : ℝ)) +
                  (N : ℝ) ^ (1 - αk) * ((h : ℝ) * lam) ^ (-(1 / (Qk : ℝ)))) := by
            gcongr
    have hweyl := weyl_van_der_corput (fun n => f (n : ℝ)) N H hH1
    have hsum_bd : ∑ h ∈ Finset.Icc 1 (H - 1),
        ‖∑ n ∈ Finset.range (N - h), e (f (n + h : ℕ) - f (n : ℝ))‖ ≤
        Ak * ((H : ℝ) * (N : ℝ) * ((H : ℝ) * lam) ^ (1 / (Qk : ℝ)) +
              2 * (H : ℝ) ^ (1 - 1 / (Qk : ℝ)) * (N : ℝ) ^ (1 - αk) * lam ^ (-(1 / (Qk : ℝ)))) := by
      calc _ ≤ ∑ h ∈ Finset.Icc 1 (H - 1),
              Ak * ((N : ℝ) * ((h : ℝ) * lam) ^ (1 / (Qk : ℝ)) +
                    (N : ℝ) ^ (1 - αk) * ((h : ℝ) * lam) ^ (-(1 / (Qk : ℝ)))) :=
            Finset.sum_le_sum hinner
        _ = Ak * ((N : ℝ) * (∑ h ∈ Finset.Icc 1 (H - 1), ((h : ℝ) * lam) ^ (1 / (Qk : ℝ))) +
                  (N : ℝ) ^ (1 - αk) * lam ^ (-(1 / (Qk : ℝ))) *
                    (∑ h ∈ Finset.Icc 1 (H - 1), (h : ℝ) ^ (-(1 / (Qk : ℝ))))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            congr 1; congr 1
            have hrw : ∑ h ∈ Finset.Icc 1 (H - 1), ((h : ℝ) * lam) ^ (-(1 / (Qk : ℝ))) =
                lam ^ (-(1 / (Qk : ℝ))) * ∑ h ∈ Finset.Icc 1 (H - 1), (h : ℝ) ^ (-(1 / (Qk : ℝ))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [Real.mul_rpow (Nat.cast_nonneg _) hlam.le]; ring
            rw [hrw, mul_assoc]
        _ ≤ Ak * ((N : ℝ) * ((H : ℝ) * ((H : ℝ) * lam) ^ (1 / (Qk : ℝ))) +
                  (N : ℝ) ^ (1 - αk) * lam ^ (-(1 / (Qk : ℝ))) *
                    (2 * (H : ℝ) ^ (1 - 1 / (Qk : ℝ)))) := by
            gcongr
            · calc ∑ h ∈ Finset.Icc 1 (H - 1), ((h : ℝ) * lam) ^ (1 / (Qk : ℝ))
                  ≤ ∑ _h ∈ Finset.Icc 1 (H - 1), ((H : ℝ) * lam) ^ (1 / (Qk : ℝ)) := by
                    refine Finset.sum_le_sum fun h hh => ?_
                    have hhH' : h ≤ H - 1 := (Finset.mem_Icc.mp hh).2
                    have : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast (hhH'.trans (Nat.sub_le H 1))
                    gcongr
                _ = ((H - 1 : ℕ) : ℝ) * ((H : ℝ) * lam) ^ (1 / (Qk : ℝ)) := by
                    rw [Finset.sum_const, Nat.card_Icc, show H - 1 + 1 - 1 = H - 1 by omega, nsmul_eq_mul]
                _ ≤ (H : ℝ) * ((H : ℝ) * lam) ^ (1 / (Qk : ℝ)) := by
                    gcongr; exact_mod_cast Nat.sub_le H 1
            · calc ∑ h ∈ Finset.Icc 1 (H - 1), (h : ℝ) ^ (-(1 / (Qk : ℝ)))
                  ≤ ∑ h ∈ Finset.Icc 1 H, (h : ℝ) ^ (-(1 / (Qk : ℝ))) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (by intro x hx; simp at hx ⊢; omega)
                      (fun _ _ _ => by positivity)
                _ ≤ 2 * (H : ℝ) ^ (1 - 1 / (Qk : ℝ)) :=
                    sum_rpow_neg_le (by positivity)
                      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hQk_ge)) H
        _ = _ := by ring
    have hexp_pos : (Hreal * lam) ^ (1 / (Qk : ℝ)) = lam ^ (2 / (Q1 : ℝ)) := by
      rw [show Hreal * lam = lam ^ (1 - 2 / (Q1 : ℝ)) by
            rw [show Hreal = lam ^ (-(2 / (Q1 : ℝ))) by rfl, ← Real.rpow_add_one hlam.ne']; ring_nf]
      rw [← Real.rpow_mul hlam.le]
      congr 1
      have hQ1r : (Q1 : ℝ) = 2 * ((Qk : ℝ) + 1) := by exact_mod_cast hQ1_eq
      rw [hQ1r]; field_simp; ring
    have hexp_neg : (Hreal * lam) ^ (-(1 / (Qk : ℝ))) = lam ^ (-(2 / (Q1 : ℝ))) := by
      rw [Real.rpow_neg (by positivity), hexp_pos, ← Real.rpow_neg hlam.le]
    have hHinv : 1 / (H : ℝ) ≤ 2 * lam ^ (2 / (Q1 : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : lam ^ (2 / (Q1 : ℝ)) * Hreal = 1 := by
        rw [show Hreal = lam ^ (-(2 / (Q1 : ℝ))) by rfl, ← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero]
      nlinarith
    have hNH : (N + H : ℝ) / (H : ℝ) ≤ 2 * (N : ℝ) / (H : ℝ) := by
      gcongr; linarith [(show (H : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : H ≤ N))]
    have hsq_bd : ‖∑ n ∈ Finset.range N, e (f n)‖ ^ 2 ≤
        (4 + 16 * Ak) * ((N : ℝ) * lam ^ (1 / (Q1 : ℝ)) +
          (N : ℝ) ^ (1 - α1) * lam ^ (-(1 / (Q1 : ℝ)))) ^ 2 := by
      have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
      have hpow_neg_eq : (H : ℝ) ^ (-(1 / (Qk : ℝ))) * lam ^ (-(1 / (Qk : ℝ))) ≤
          2 * lam ^ (-(2 / (Q1 : ℝ))) := by
        calc (H : ℝ) ^ (-(1 / (Qk : ℝ))) * lam ^ (-(1 / (Qk : ℝ)))
            = ((H : ℝ) * lam) ^ (-(1 / (Qk : ℝ))) := (Real.mul_rpow hHpos.le hlam.le).symm
          _ ≤ (Hreal / 2 * lam) ^ (-(1 / (Qk : ℝ))) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (neg_nonpos.mpr (by positivity))
          _ = (2 : ℝ) ^ (1 / (Qk : ℝ)) * (Hreal * lam) ^ (-(1 / (Qk : ℝ))) := by
              rw [show Hreal / 2 * lam = 2⁻¹ * (Hreal * lam) by ring,
                  Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num),
                  Real.rpow_neg (by positivity), inv_inv]
          _ ≤ 2 * lam ^ (-(2 / (Q1 : ℝ))) := by
              rw [hexp_neg]
              have h2le : (2 : ℝ) ^ (1 / (Qk : ℝ)) ≤ 2 := by
                calc (2 : ℝ) ^ (1 / (Qk : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                        rw [div_le_one hQk_pos]; exact_mod_cast (by omega : 1 ≤ Qk))
                  _ = 2 := Real.rpow_one 2
              gcongr
      have hsq_N : ((N : ℝ) ^ (1 - α1)) ^ 2 = (N : ℝ) ^ (2 - αk) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), hα1_eq]
        congr 1; push_cast; ring
      have hNpow_split : (N : ℝ) * (N : ℝ) ^ (1 - αk) = (N : ℝ) ^ (2 - αk) := by
        by_cases hN0 : N = 0
        · subst hN0
          have h2α : (2 - αk : ℝ) ≠ 0 := by
            have : αk ≤ 1 := by
              simp only [αk]
              rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
            linarith
          simp [Real.zero_rpow h2α]
        · have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
          calc (N : ℝ) * (N : ℝ) ^ (1 - αk) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 - αk) := by rw [Real.rpow_one]
            _ = (N : ℝ) ^ (1 + (1 - αk)) := (Real.rpow_add hNpos _ _).symm
            _ = (N : ℝ) ^ (2 - αk) := by congr 1; ring
      have hHpow_split : (H : ℝ) ^ (1 - 1 / (Qk : ℝ)) / (H : ℝ) = (H : ℝ) ^ (-(1 / (Qk : ℝ))) := by
        calc (H : ℝ) ^ (1 - 1 / (Qk : ℝ)) / (H : ℝ)
            = (H : ℝ) ^ (1 - 1 / (Qk : ℝ)) / (H : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (H : ℝ) ^ ((1 - 1 / (Qk : ℝ)) - 1) := (Real.rpow_sub hHpos _ _).symm
          _ = (H : ℝ) ^ (-(1 / (Qk : ℝ))) := by congr 1; ring
      have ht1 : (2 * (N : ℝ) / (H : ℝ)) * (N : ℝ) ≤ 4 * ((N : ℝ) * lam ^ (1 / (Q1 : ℝ))) ^ 2 := by
        have hsq : (lam ^ (1 / (Q1 : ℝ))) ^ 2 = lam ^ (2 / (Q1 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]; congr 1; push_cast; ring
        rw [mul_pow, hsq]
        calc (2 * (N : ℝ) / (H : ℝ)) * (N : ℝ) = 2 * (N : ℝ) ^ 2 * (1 / (H : ℝ)) := by ring
          _ ≤ 2 * (N : ℝ) ^ 2 * (2 * lam ^ (2 / (Q1 : ℝ))) := by gcongr
          _ = 4 * ((N : ℝ) ^ 2 * lam ^ (2 / (Q1 : ℝ))) := by ring
      have ht2 : (2 * (N : ℝ) / (H : ℝ)) * (2 * Ak * ((H : ℝ) * (N : ℝ) * ((H : ℝ) * lam) ^ (1 / (Qk : ℝ)))) ≤
          4 * Ak * ((N : ℝ) * lam ^ (1 / (Q1 : ℝ))) ^ 2 := by
        have hsq : (lam ^ (1 / (Q1 : ℝ))) ^ 2 = lam ^ (2 / (Q1 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]; congr 1; push_cast; ring
        rw [mul_pow, hsq]
        have hHlam : ((H : ℝ) * lam) ^ (1 / (Qk : ℝ)) ≤ lam ^ (2 / (Q1 : ℝ)) := by
          rw [← hexp_pos]; gcongr
        calc (2 * (N : ℝ) / (H : ℝ)) * (2 * Ak * ((H : ℝ) * (N : ℝ) * ((H : ℝ) * lam) ^ (1 / (Qk : ℝ))))
            = 4 * Ak * ((N : ℝ) ^ 2 * ((H : ℝ) * lam) ^ (1 / (Qk : ℝ))) := by field_simp [hHpos.ne']; ring
          _ ≤ 4 * Ak * ((N : ℝ) ^ 2 * lam ^ (2 / (Q1 : ℝ))) := by gcongr
      have ht3 : (2 * (N : ℝ) / (H : ℝ)) *
          (2 * Ak * (2 * (H : ℝ) ^ (1 - 1 / (Qk : ℝ)) * (N : ℝ) ^ (1 - αk) * lam ^ (-(1 / (Qk : ℝ))))) ≤
          16 * Ak * ((N : ℝ) ^ (1 - α1) * lam ^ (-(1 / (Q1 : ℝ)))) ^ 2 := by
        have hsq : (lam ^ (-(1 / (Q1 : ℝ)))) ^ 2 = lam ^ (-(2 / (Q1 : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]; congr 1; push_cast; ring
        rw [mul_pow, hsq_N, hsq]
        calc (2 * (N : ℝ) / (H : ℝ)) *
              (2 * Ak * (2 * (H : ℝ) ^ (1 - 1 / (Qk : ℝ)) * (N : ℝ) ^ (1 - αk) * lam ^ (-(1 / (Qk : ℝ)))))
            = 8 * Ak * (((N : ℝ) * (N : ℝ) ^ (1 - αk)) *
                (((H : ℝ) ^ (1 - 1 / (Qk : ℝ)) / (H : ℝ)) * lam ^ (-(1 / (Qk : ℝ))))) := by ring
          _ = 8 * Ak * ((N : ℝ) ^ (2 - αk) *
                ((H : ℝ) ^ (-(1 / (Qk : ℝ))) * lam ^ (-(1 / (Qk : ℝ))))) := by
              rw [hNpow_split, hHpow_split]
          _ ≤ 8 * Ak * ((N : ℝ) ^ (2 - αk) * (2 * lam ^ (-(2 / (Q1 : ℝ))))) := by gcongr
          _ = 16 * Ak * ((N : ℝ) ^ (2 - αk) * lam ^ (-(2 / (Q1 : ℝ)))) := by ring
      have hcomb : ‖∑ n ∈ Finset.range N, e (f n)‖ ^ 2 ≤
          (2 * (N : ℝ) / (H : ℝ)) *
            ((N : ℝ) + 2 * (Ak * ((H : ℝ) * (N : ℝ) * ((H : ℝ) * lam) ^ (1 / (Qk : ℝ)) +
              2 * (H : ℝ) ^ (1 - 1 / (Qk : ℝ)) * (N : ℝ) ^ (1 - αk) * lam ^ (-(1 / (Qk : ℝ)))))) := by
        refine hweyl.trans ?_
        have hnn1 : 0 ≤ (N : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (H - 1),
            ‖∑ n ∈ Finset.range (N - h), e (f (n + h : ℕ) - f (n : ℝ))‖ := by positivity
        exact (mul_le_mul_of_nonneg_right hNH hnn1).trans
          (mul_le_mul_of_nonneg_left (by linarith [hsum_bd]) (by positivity))
      set T1 : ℝ := (N : ℝ) * lam ^ (1 / (Q1 : ℝ))
      set T2 : ℝ := (N : ℝ) ^ (1 - α1) * lam ^ (-(1 / (Q1 : ℝ)))
      have hT1_nn : 0 ≤ T1 := by positivity
      have hT2_nn : 0 ≤ T2 := by positivity
      have hsum3 : ‖∑ n ∈ Finset.range N, e (f n)‖ ^ 2 ≤
          (2 * (N : ℝ) / (H : ℝ)) * (N : ℝ) +
          (2 * (N : ℝ) / (H : ℝ)) * (2 * Ak * ((H : ℝ) * (N : ℝ) * ((H : ℝ) * lam) ^ (1 / (Qk : ℝ)))) +
          (2 * (N : ℝ) / (H : ℝ)) * (2 * Ak * (2 * (H : ℝ) ^ (1 - 1 / (Qk : ℝ)) * (N : ℝ) ^ (1 - αk) *
            lam ^ (-(1 / (Qk : ℝ))))) := by
        linear_combination hcomb
      have h12 : (2 * (N : ℝ) / (H : ℝ)) * (N : ℝ) +
          (2 * (N : ℝ) / (H : ℝ)) * (2 * Ak * ((H : ℝ) * (N : ℝ) * ((H : ℝ) * lam) ^ (1 / (Qk : ℝ)))) +
          (2 * (N : ℝ) / (H : ℝ)) * (2 * Ak * (2 * (H : ℝ) ^ (1 - 1 / (Qk : ℝ)) * (N : ℝ) ^ (1 - αk) *
            lam ^ (-(1 / (Qk : ℝ))))) ≤
          (4 * T1 ^ 2 + 4 * Ak * T1 ^ 2) + 16 * Ak * T2 ^ 2 :=
        add_le_add (add_le_add ht1 ht2) ht3
      exact hsum3.trans (by
        have hstep1 : (4 * T1 ^ 2 + 4 * Ak * T1 ^ 2) + 16 * Ak * T2 ^ 2 =
            (4 + 4 * Ak) * T1 ^ 2 + 16 * Ak * T2 ^ 2 := by ring
        exact (h12.trans_eq hstep1).trans (quad_bound_vdc hAk.le hT1_nn hT2_nn))
    have hT_nn : 0 ≤ (N : ℝ) * lam ^ (1 / (Q1 : ℝ)) + (N : ℝ) ^ (1 - α1) * lam ^ (-(1 / (Q1 : ℝ))) := by positivity
    have hsqrt_le := Real.sqrt_le_sqrt hsq_bd
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity : 0 ≤ 4 + 16 * Ak),
        Real.sqrt_sq hT_nn] at hsqrt_le
    exact hsqrt_le.trans (mul_le_mul_of_nonneg_right (by linarith) hT_nn)

/- Section 5: Reciprocal phase derivatives and bilinear Cauchy–Schwarz -/

lemma iteratedDeriv_div_add_const (k : ℕ) (c r₀ : ℝ) {x : ℝ} (hx : x + r₀ ≠ 0) :
    iteratedDeriv k (fun y => c / (y + r₀)) x =
      (-1 : ℝ) ^ k * (k ! : ℝ) * c / (x + r₀) ^ (k + 1) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hloc : iteratedDeriv k (fun y => c / (y + r₀)) =ᶠ[nhds x]
        fun y => (-1 : ℝ) ^ k * (k ! : ℝ) * c / (y + r₀) ^ (k + 1) := by
      have hopen : IsOpen {y : ℝ | y + r₀ ≠ 0} := isOpen_ne.preimage (continuous_id.add continuous_const)
      exact Filter.eventually_of_mem (hopen.mem_nhds hx) (fun y hy => ih hy)
    rw [hloc.deriv_eq]
    have hd : HasDerivAt (fun y : ℝ => (-1 : ℝ) ^ k * (k ! : ℝ) * c / (y + r₀) ^ (k + 1))
        ((-1 : ℝ) ^ (k + 1) * ((k + 1)! : ℝ) * c / (x + r₀) ^ (k + 2)) x := by
      have hden : HasDerivAt (fun y : ℝ => (y + r₀) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * (x + r₀) ^ k) x := by
        have hlin : HasDerivAt (fun y : ℝ => y + r₀) 1 x := (hasDerivAt_id x).add_const r₀
        have hp : HasDerivAt (fun z : ℝ => z ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (x + r₀) ^ k) (x + r₀) :=
          hasDerivAt_pow (k + 1) (x + r₀)
        simpa [Function.comp_def, mul_one] using hp.comp x hlin
      have hne : (x + r₀) ^ (k + 1) ≠ 0 := pow_ne_zero _ hx
      have hd := (hasDerivAt_const x ((-1 : ℝ) ^ k * (k ! : ℝ) * c)).div hden hne
      refine hd.congr_deriv ?_
      have hfk : ((k + 1)! : ℝ) = ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) := by
        exact_mod_cast Nat.factorial_succ k
      rw [hfk, pow_succ (-1 : ℝ) k]
      have hden2 : ((x + r₀) ^ (k + 1)) ^ 2 = (x + r₀) ^ (k + 2) * (x + r₀) ^ k := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [hden2]
      field_simp [hx]
      ring
    exact hd.deriv

lemma contDiffAt_div_add_const (k : ℕ) (c r₀ : ℝ) {x : ℝ} (hx : x + r₀ ≠ 0) :
    ContDiffAt ℝ k (fun y => c / (y + r₀)) x :=
  contDiffAt_const.div (contDiffAt_id.add contDiffAt_const) hx

lemma vdc_reciprocal_Ico (q : ℕ) (hq : 3 ≤ q) :
    ∃ A : ℝ, 0 < A ∧ ∀ (R : ℕ) (c : ℝ), 1 ≤ R → c ≠ 0 →
      let lam : ℝ := (q ! : ℝ) * |c| / ((2 * R : ℝ) ^ (q + 1))
      ‖∑ r ∈ Finset.Ico R (2 * R), e (c / (r : ℝ))‖ ≤
        A * ((R : ℝ) * lam ^ (1 / ((2 ^ q - 2 : ℕ) : ℝ)) +
             (R : ℝ) ^ (1 - 1 / ((2 ^ (q - 2) : ℕ) : ℝ)) * lam ^ (-(1 / ((2 ^ q - 2 : ℕ) : ℝ)))) := by
  obtain ⟨A, hA, hVDC⟩ := vdc_deriv_test q (by omega) ((2 : ℝ) ^ (q + 1)) (by
    calc (1 : ℝ) = 2 ^ 0 := by norm_num
      _ ≤ 2 ^ (q + 1) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.zero_le _))
  refine ⟨A, hA, fun R c hR hc => ?_⟩
  dsimp only
  set lam : ℝ := (q ! : ℝ) * |c| / ((2 * R : ℝ) ^ (q + 1))
  have hlam : 0 < lam := by
    have : 0 < |c| := abs_pos.mpr hc
    positivity
  have hsum_eq : ∑ r ∈ Finset.Ico R (2 * R), e (c / (r : ℝ)) =
      ∑ n ∈ Finset.range R, e (c / ((n : ℝ) + (R : ℝ))) := by
    refine Finset.sum_bij (fun r _ => r - R) ?_ ?_ ?_ ?_
    · intro r hr; simp at hr ⊢; omega
    · intro a ha b hb heq; simp at ha hb; omega
    · intro n hn; simp at hn; exact ⟨n + R, by simp; omega, by omega⟩
    · intro r hr; simp at hr; congr 2; exact_mod_cast (by omega : r = r - R + R)
  rw [hsum_eq]
  refine hVDC R (fun x => c / (x + (R : ℝ))) lam hlam ?_ ?_
  · refine ⟨Set.Ioi (-(R : ℝ)), isOpen_Ioi,
      fun x hx => by change -(R : ℝ) < x; linarith [hx.1, (show (0 : ℝ) < R by positivity)], ?_, ?_⟩
    · intro m _ x hx
      have hne : x + (R : ℝ) ≠ 0 := by change -(R : ℝ) < x at hx; linarith
      have hopen : IsOpen {y : ℝ | y + (R : ℝ) ≠ 0} := isOpen_ne.preimage (continuous_id.add continuous_const)
      have hloc : iteratedDeriv m (fun y => c / (y + (R : ℝ))) =ᶠ[nhds x]
          fun y => (-1 : ℝ) ^ m * (m ! : ℝ) * c / (y + (R : ℝ)) ^ (m + 1) :=
        Filter.eventually_of_mem (hopen.mem_nhds hne) fun y hy => iteratedDeriv_div_add_const m c (R : ℝ) hy
      exact ((differentiableAt_const _).div
        ((differentiableAt_id.add_const (R : ℝ)).pow (m + 1)) (pow_ne_zero _ hne)).congr_of_eventuallyEq hloc
    · refine ContinuousOn.congr (f := fun y => (-1 : ℝ) ^ q * (q ! : ℝ) * c / (y + (R : ℝ)) ^ (q + 1)) ?_ ?_
      · intro x hx
        have hne : x + (R : ℝ) ≠ 0 := by linarith [hx.1, (show (0 : ℝ) < R by positivity)]
        exact (continuousAt_const.div ((continuousAt_id.add continuousAt_const).pow (q + 1))
          (pow_ne_zero _ hne)).continuousWithinAt
      · intro x hx
        exact iteratedDeriv_div_add_const q c (R : ℝ) (by linarith [hx.1, (show (0 : ℝ) < R by positivity)])
  · intro x hx
    have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
    have hlo : (R : ℝ) ≤ x + (R : ℝ) := by linarith [hx.1]
    have hhi : x + (R : ℝ) ≤ (2 * R : ℝ) := by linarith [hx.2]
    have hxr_pos : 0 < x + (R : ℝ) := lt_of_lt_of_le hRpos hlo
    rw [iteratedDeriv_div_add_const q c (R : ℝ) hxr_pos.ne',
        abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (q ! : ℝ)),
        abs_of_pos (pow_pos hxr_pos _)]
    constructor
    · simp only [lam]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hxr_pos _)
        (pow_le_pow_left₀ hxr_pos.le hhi _)
    · simp only [lam]
      rw [show (2 : ℝ) ^ (q + 1) * ((q ! : ℝ) * |c| / (2 * R : ℝ) ^ (q + 1)) =
          (q ! : ℝ) * |c| / (R : ℝ) ^ (q + 1) by rw [mul_pow]; field_simp]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hRpos _)
        (pow_le_pow_left₀ hRpos.le hlo _)

/-- Bilinear Cauchy–Schwarz bound for `∑_{r ∈ D_R} ∑_{v ∈ P} e(y / (r * v))` on a dyadic range `D_R ⊆ [R, 2R)`. -/
lemma bilinear_cs_Ico (D_R P : Finset ℕ) (R : ℕ) (y : ℝ)
    (hsub : D_R ⊆ Finset.Ico R (2 * R)) (hR : 1 ≤ R) (hP : ∀ p ∈ P, 1 ≤ p)
    (B : ℝ) (hB : 0 ≤ B)
    (h_off : ∀ v₁ ∈ P, ∀ v₂ ∈ P, v₁ ≠ v₂ →
      ‖∑ r ∈ Finset.Ico R (2 * R), e (y * ((v₂ : ℝ) - (v₁ : ℝ)) / ((v₁ : ℝ) * (v₂ : ℝ)) / (r : ℝ))‖ ≤ B) :
    ‖∑ r ∈ D_R, ∑ v ∈ P, e (y / ((r : ℝ) * (v : ℝ)))‖ ^ 2 ≤
      (R : ℝ) ^ 2 * ((P.card : ℝ) + (P.card : ℝ) ^ 2 * (B / (R : ℝ))) := by
  have hDR_le : (D_R.card : ℝ) ≤ (R : ℝ) := by
    have : D_R.card ≤ (Finset.Ico R (2 * R)).card := Finset.card_le_card hsub
    rw [Nat.card_Ico, show 2 * R - R = R by omega] at this
    exact_mod_cast this
  have hcs : ‖∑ r ∈ D_R, ∑ v ∈ P, e (y / ((r : ℝ) * (v : ℝ)))‖ ^ 2 ≤
      (D_R.card : ℝ) * ∑ r ∈ Finset.Ico R (2 * R), ‖∑ v ∈ P, e (y / ((r : ℝ) * (v : ℝ)))‖ ^ 2 := by
    calc ‖∑ r ∈ D_R, ∑ v ∈ P, e (y / ((r : ℝ) * (v : ℝ)))‖ ^ 2
        ≤ (∑ r ∈ D_R, ‖∑ v ∈ P, e (y / ((r : ℝ) * (v : ℝ)))‖) ^ 2 := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (D_R.card : ℝ) * ∑ r ∈ D_R, ‖∑ v ∈ P, e (y / ((r : ℝ) * (v : ℝ)))‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (D_R.card : ℝ) * ∑ r ∈ Finset.Ico R (2 * R), ‖∑ v ∈ P, e (y / ((r : ℝ) * (v : ℝ)))‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
            (Nat.cast_nonneg _)
  have hsq_re : ∀ z : ℂ, (‖z‖ ^ 2 : ℝ) = (z * starRingEnd ℂ z).re := fun z => by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hexpand : ∑ r ∈ Finset.Ico R (2 * R), ‖∑ v ∈ P, e (y / ((r : ℝ) * (v : ℝ)))‖ ^ 2 ≤
      (P.card : ℝ) * (R : ℝ) + (P.card : ℝ) ^ 2 * B := by
    have hre : ∑ r ∈ Finset.Ico R (2 * R), ‖∑ v ∈ P, e (y / ((r : ℝ) * (v : ℝ)))‖ ^ 2 =
        (∑ v₁ ∈ P, ∑ v₂ ∈ P, ∑ r ∈ Finset.Ico R (2 * R),
          e (y * ((v₂ : ℝ) - (v₁ : ℝ)) / ((v₁ : ℝ) * (v₂ : ℝ)) / (r : ℝ))).re := by
      simp_rw [hsq_re, ← Complex.re_sum]
      congr 1
      calc ∑ r ∈ Finset.Ico R (2 * R), (∑ v ∈ P, e (y / ((r : ℝ) * (v : ℝ)))) *
              starRingEnd ℂ (∑ v ∈ P, e (y / ((r : ℝ) * (v : ℝ))))
          = ∑ r ∈ Finset.Ico R (2 * R), ∑ v₁ ∈ P, ∑ v₂ ∈ P,
              e (y * ((v₂ : ℝ) - (v₁ : ℝ)) / ((v₁ : ℝ) * (v₂ : ℝ)) / (r : ℝ)) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrpos : (r : ℝ) ≠ 0 := by
              have : 1 ≤ r := hR.trans (Finset.mem_Ico.mp hr).1
              positivity
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun v₁ hv₁ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v₂ hv₂ => ?_
            have hv₁ne : (v₁ : ℝ) ≠ 0 := by have := hP v₁ hv₁; positivity
            have hv₂ne : (v₂ : ℝ) ≠ 0 := by have := hP v₂ hv₂; positivity
            rw [← e_sub]; congr 1; field_simp [hrpos, hv₁ne, hv₂ne]
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_comm
    rw [hre]
    calc (∑ v₁ ∈ P, ∑ v₂ ∈ P, ∑ r ∈ Finset.Ico R (2 * R),
            e (y * ((v₂ : ℝ) - (v₁ : ℝ)) / ((v₁ : ℝ) * (v₂ : ℝ)) / (r : ℝ))).re
        ≤ ‖∑ v₁ ∈ P, ∑ v₂ ∈ P, ∑ r ∈ Finset.Ico R (2 * R),
            e (y * ((v₂ : ℝ) - (v₁ : ℝ)) / ((v₁ : ℝ) * (v₂ : ℝ)) / (r : ℝ))‖ := Complex.re_le_norm _
      _ ≤ ∑ v₁ ∈ P, ∑ v₂ ∈ P, ‖∑ r ∈ Finset.Ico R (2 * R),
            e (y * ((v₂ : ℝ) - (v₁ : ℝ)) / ((v₁ : ℝ) * (v₂ : ℝ)) / (r : ℝ))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ v₁ ∈ P, ∑ v₂ ∈ P, (if v₁ = v₂ then (R : ℝ) else B) := by
          refine Finset.sum_le_sum fun v₁ hv₁ => Finset.sum_le_sum fun v₂ hv₂ => ?_
          split_ifs with heq
          · subst heq
            simp only [sub_self, mul_zero, zero_div, e_zero, Finset.sum_const, Nat.card_Ico,
              show 2 * R - R = R by omega, nsmul_eq_mul, mul_one, Complex.norm_natCast, le_rfl]
          · exact h_off v₁ hv₁ v₂ hv₂ heq
      _ ≤ (P.card : ℝ) * (R : ℝ) + (P.card : ℝ) ^ 2 * B := by
          have hrow : ∀ v₁ ∈ P, ∑ v₂ ∈ P, (if v₁ = v₂ then (R : ℝ) else B) ≤ (R : ℝ) + (P.card : ℝ) * B := by
            intro v₁ hv₁
            rw [← Finset.add_sum_erase _ _ hv₁]
            simp only [↓reduceIte]
            have : ∑ v₂ ∈ P.erase v₁, (if v₁ = v₂ then (R : ℝ) else B) = ((P.erase v₁).card : ℝ) * B := by
              have hcg : ∑ v₂ ∈ P.erase v₁, (if v₁ = v₂ then (R : ℝ) else B) = ∑ _v₂ ∈ P.erase v₁, B :=
                Finset.sum_congr rfl (fun v₂ hv₂ => by simp [(Finset.mem_erase.mp hv₂).1.symm])
              rw [hcg, Finset.sum_const, nsmul_eq_mul]
            rw [this]
            have hcle : ((P.erase v₁).card : ℝ) ≤ (P.card : ℝ) := by
              exact_mod_cast (Finset.card_erase_le (s := P) (a := v₁))
            nlinarith
          calc _ ≤ ∑ _v₁ ∈ P, ((R : ℝ) + (P.card : ℝ) * B) := Finset.sum_le_sum hrow
            _ = (P.card : ℝ) * ((R : ℝ) + (P.card : ℝ) * B) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = (P.card : ℝ) * (R : ℝ) + (P.card : ℝ) ^ 2 * B := by ring
  have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
  calc ‖∑ r ∈ D_R, ∑ v ∈ P, e (y / ((r : ℝ) * (v : ℝ)))‖ ^ 2
      ≤ (D_R.card : ℝ) * ((P.card : ℝ) * (R : ℝ) + (P.card : ℝ) ^ 2 * B) :=
        hcs.trans (mul_le_mul_of_nonneg_left hexpand (Nat.cast_nonneg _))
    _ ≤ (R : ℝ) * ((P.card : ℝ) * (R : ℝ) + (P.card : ℝ) ^ 2 * B) := by gcongr
    _ = (R : ℝ) ^ 2 * ((P.card : ℝ) + (P.card : ℝ) ^ 2 * (B / (R : ℝ))) := by
        field_simp [hRpos.ne']

/- Section 6: Combinatorial lower bound and main theorem `H2` -/

lemma prod_primeFactors_eq_self_of_mem_image (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k : ℕ) :
    Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (P.powersetCard k : Set (Finset ℕ)) := by
  intro S₁ hS₁ S₂ hS₂ heq
  have hp1 : ∀ p ∈ S₁, p.Prime := fun p hp => hP p ((Finset.mem_powersetCard.mp hS₁).1 hp)
  have hp2 : ∀ p ∈ S₂, p.Prime := fun p hp => hP p ((Finset.mem_powersetCard.mp hS₂).1 hp)
  have := congr_arg Nat.primeFactors heq
  rwa [Nat.primeFactors_prod hp1, Nat.primeFactors_prod hp2] at this

lemma prime_dvd_finset_prod_iff {p : ℕ} (hp : p.Prime) (S : Finset ℕ) :
    p ∣ ∏ x ∈ S, x ↔ ∃ x ∈ S, p ∣ x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a s has ih =>
    rw [Finset.prod_insert has, hp.dvd_mul, ih]
    simp

lemma dvd_smoothComponent_of_primeFactors_lt {d m t : ℕ} (hm : m ≠ 0) (hd : d ∣ m)
    (hlt : ∀ p ∈ d.primeFactors, p < t) :
    d ∣ Erdos461.smoothComponent t m := by
  unfold Erdos461.smoothComponent
  have hprod : m = (m.primeFactorsList.filter (· < t)).prod *
      (m.primeFactorsList.filter (fun p => !decide (p < t))).prod := by
    have hperm : List.Perm m.primeFactorsList
        (m.primeFactorsList.filter (· < t) ++ m.primeFactorsList.filter (fun p => !decide (p < t))) :=
      (List.filter_append_perm (· < t) m.primeFactorsList).symm
    have hpeq := hperm.prod_eq
    rw [List.prod_append, Nat.prod_primeFactorsList hm] at hpeq
    exact hpeq
  have hcop : d.Coprime (m.primeFactorsList.filter (fun p => !decide (p < t))).prod := by
    have hlist : ∀ L : List ℕ, (∀ p ∈ L, d.Coprime p) → d.Coprime L.prod := by
      intro L hL
      induction L with
      | nil => simp
      | cons a l ih =>
        rw [List.prod_cons]
        exact (hL a (by simp)).mul_right (ih fun p hp => hL p (by simp [hp]))
    refine hlist _ fun p hp => ?_
    rw [List.mem_filter] at hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactorsList hp.1
    have hnot_lt : ¬ p < t := by simpa using hp.2
    refine ((Nat.Prime.coprime_iff_not_dvd hpr).mpr ?_).symm
    intro hpd
    have hdne : d ≠ 0 := by rintro rfl; exact hm (zero_dvd_iff.mp hd)
    exact hnot_lt (hlt p (Nat.mem_primeFactors.mpr ⟨hpr, hpd, hdne⟩))
  exact hcop.dvd_of_dvd_mul_right (hprod ▸ hd)

lemma card_Icc_dvd (n t d : ℕ) (hd : 0 < d) :
    ((Finset.Icc (n + 1) (n + t)).filter (d ∣ ·)).card = (n + t) / d - n / d := by
  have hcard_one : ∀ k : ℕ, ((Finset.Icc 1 k).filter (d ∣ ·)).card = k / d := by
    intro k
    have : (Finset.Icc 1 k).filter (d ∣ ·) = (Finset.Icc 1 (k / d)).image (fun j => d * j) := by
      ext m; constructor
      · intro hm
        obtain ⟨hm_icc, hdm⟩ := Finset.mem_filter.mp hm
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm_icc
        obtain ⟨j, rfl⟩ := hdm
        refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra h; push Not at h; interval_cases j; simp at h1
        · exact (Nat.le_div_iff_mul_le hd).mpr (by linarith)
      · intro hm
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right d j⟩
        · nlinarith
        · have := (Nat.le_div_iff_mul_le hd).mp h2; linarith
    rw [this, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hd h),
        Nat.card_Icc]
    simp
  have hsplit : (Finset.Icc 1 (n + t)).filter (d ∣ ·) =
      (Finset.Icc 1 n).filter (d ∣ ·) ∪ (Finset.Icc (n + 1) (n + t)).filter (d ∣ ·) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint ((Finset.Icc 1 n).filter (d ∣ ·))
      ((Finset.Icc (n + 1) (n + t)).filter (d ∣ ·)) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
  have := congr_arg Finset.card hsplit
  rw [Finset.card_union_of_disjoint hdisj, hcard_one (n + t), hcard_one n] at this
  omega

lemma comb_lower_bound_f (n t q J : ℕ) (P D : Finset ℕ) (a : ℝ)
    (ht : 2 ≤ t) (hq : 1 ≤ q) (hn : n ≤ t ^ q) (ha : 0 < a)
    (hP_prime : ∀ p ∈ P, p.Prime)
    (hP_lo : ∀ p ∈ P, (t : ℝ) ^ a < (p : ℝ))
    (hP_hi : ∀ p ∈ P, p < t)
    (hD : D = (P.powersetCard (2 * q)).image (fun S => ∏ p ∈ S, p))
    (hD_gt : ∀ d ∈ D, t < d)
    (hJ : ((q : ℝ) + 1) / a ≤ (J : ℝ)) :
    (t : ℝ) * (∑ d ∈ D, (1 / (d : ℝ))) -
      |∑ d ∈ D, ψ (((n + t : ℕ) : ℝ) / (d : ℝ))| -
      |∑ d ∈ D, ψ ((n : ℝ) / (d : ℝ))| ≤
    (J.choose (2 * q) : ℝ) * (Erdos461.f n t : ℝ) := by
  let I := Finset.Icc (n + 1) (n + t)
  let A := I.filter (fun m => ∃ d ∈ D, d ∣ m)
  have hD_pos : ∀ d ∈ D, 0 < d := fun d hd => by linarith [hD_gt d hd]
  -- 1. smoothComponent t is injective on A, so A.card ≤ f n t
  have hA_le_f : A.card ≤ Erdos461.f n t := by
    have hinj : Set.InjOn (Erdos461.smoothComponent t) (A : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      obtain ⟨hm₁I, d, hdD, hdm₁⟩ := Finset.mem_filter.mp hm₁
      obtain ⟨hm₂I, _⟩ := Finset.mem_filter.mp hm₂
      have hm₁_ne : m₁ ≠ 0 := by have := (Finset.mem_Icc.mp hm₁I).1; omega
      have hds_lt : ∀ p ∈ d.primeFactors, p < t := by
        rw [hD] at hdD
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hdD
        rw [Nat.primeFactors_prod (fun p hp => hP_prime p ((Finset.mem_powersetCard.mp hS).1 hp))]
        exact fun p hp => hP_hi p ((Finset.mem_powersetCard.mp hS).1 hp)
      have hd_s1 : d ∣ Erdos461.smoothComponent t m₁ :=
        dvd_smoothComponent_of_primeFactors_lt hm₁_ne hdm₁ hds_lt
      have hs2_dvd : Erdos461.smoothComponent t m₂ ∣ m₂ := by
        unfold Erdos461.smoothComponent
        have hperm : List.Perm m₂.primeFactorsList
            (m₂.primeFactorsList.filter (· < t) ++ m₂.primeFactorsList.filter (fun p => !decide (p < t))) :=
          (List.filter_append_perm (· < t) m₂.primeFactorsList).symm
        have hpeq := hperm.prod_eq
        rw [List.prod_append, Nat.prod_primeFactorsList (by have := (Finset.mem_Icc.mp hm₂I).1; omega)] at hpeq
        exact ⟨_, hpeq⟩
      have hdm₂ : d ∣ m₂ := (heq ▸ hd_s1).trans hs2_dvd
      have hm₁_icc := Finset.mem_Icc.mp hm₁I
      have hm₂_icc := Finset.mem_Icc.mp hm₂I
      have hd_gt' : t < d := hD_gt d hdD
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hd_sub : d ∣ m₂ - m₁ := Nat.dvd_sub hdm₂ hdm₁
        have hle := Nat.le_of_dvd (by omega) hd_sub
        omega
      · have hd_sub : d ∣ m₁ - m₂ := Nat.dvd_sub hdm₁ hdm₂
        have hle := Nat.le_of_dvd (by omega) hd_sub
        omega
    calc A.card = (A.image (Erdos461.smoothComponent t)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (I.image (Erdos461.smoothComponent t)).card :=
          Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
      _ = Erdos461.f n t := rfl
  -- 2. Every m ∈ I has at most J.choose (2*q) divisors in D
  have hmult : ∀ m ∈ I, (D.filter (· ∣ m)).card ≤ J.choose (2 * q) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    let Pm := P.filter (· ∣ m)
    have hPm_card : Pm.card ≤ J := by
      have hm_le : (m : ℝ) ≤ (t : ℝ) ^ (q + 1) := by
        have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        have hq1 : (t : ℝ) ^ q + (t : ℝ) ≤ (t : ℝ) ^ (q + 1) := by
          rw [pow_succ]
          have : (t : ℝ) ≤ (t : ℝ) ^ q := by
            calc (t : ℝ) = (t : ℝ) ^ 1 := by ring
              _ ≤ (t : ℝ) ^ q := pow_le_pow_right₀ (by linarith) hq
          nlinarith
        calc (m : ℝ) ≤ (n : ℝ) + (t : ℝ) := by exact_mod_cast hm2
          _ ≤ (t : ℝ) ^ q + (t : ℝ) := by gcongr; exact_mod_cast hn
          _ ≤ (t : ℝ) ^ (q + 1) := hq1
      have hprod_dvd : ∏ p ∈ Pm, p ∣ m :=
        prod_primes_dvd_of_forall_dvd Pm m (fun p hp => hP_prime p (Finset.mem_filter.mp hp).1)
          (fun p hp => (Finset.mem_filter.mp hp).2)
      have hprod_le : ((∏ p ∈ Pm, p : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (by omega) hprod_dvd
      have hprod_ge : (t : ℝ) ^ (a * (Pm.card : ℝ)) ≤ ((∏ p ∈ Pm, p : ℕ) : ℝ) := by
        rw [Nat.cast_prod]
        calc (t : ℝ) ^ (a * (Pm.card : ℝ))
            = ∏ _p ∈ Pm, (t : ℝ) ^ a := by
              rw [Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          _ ≤ ∏ p ∈ Pm, (p : ℝ) :=
              Finset.prod_le_prod (fun _ _ => by positivity)
                (fun p hp => (hP_lo p (Finset.mem_filter.mp hp).1).le)
      have hpow_le : (t : ℝ) ^ (a * (Pm.card : ℝ)) ≤ (t : ℝ) ^ ((q : ℝ) + 1) := by
        calc (t : ℝ) ^ (a * (Pm.card : ℝ)) ≤ (m : ℝ) := hprod_ge.trans hprod_le
          _ ≤ (t : ℝ) ^ (q + 1) := hm_le
          _ = (t : ℝ) ^ ((q : ℝ) + 1) := by rw [← Real.rpow_natCast]; push_cast; rfl
      have hlog_le : a * (Pm.card : ℝ) ≤ (q : ℝ) + 1 := by
        have ht1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 1 < t)
        exact (Real.rpow_le_rpow_left_iff ht1).mp hpow_le
      have : (Pm.card : ℝ) ≤ (J : ℝ) := ((le_div_iff₀ ha).mpr (by linarith)).trans hJ
      exact_mod_cast this
    have hsub : D.filter (· ∣ m) ⊆ (Pm.powersetCard (2 * q)).image (fun S => ∏ p ∈ S, p) := by
      intro d hd
      obtain ⟨hdD, hdm⟩ := Finset.mem_filter.mp hd
      rw [hD] at hdD
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hdD
      obtain ⟨hSP, hScard⟩ := Finset.mem_powersetCard.mp hS
      refine Finset.mem_image.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨?_, hScard⟩, rfl⟩
      intro p hp
      exact Finset.mem_filter.mpr ⟨hSP hp, (Finset.dvd_prod_of_mem _ hp).trans hdm⟩
    calc (D.filter (· ∣ m)).card
        ≤ ((Pm.powersetCard (2 * q)).image (fun S => ∏ p ∈ S, p)).card := Finset.card_le_card hsub
      _ ≤ (Pm.powersetCard (2 * q)).card := Finset.card_image_le
      _ = Pm.card.choose (2 * q) := Finset.card_powersetCard (2 * q) Pm
      _ ≤ J.choose (2 * q) := Nat.choose_le_choose (2 * q) hPm_card
  -- 3. Double counting
  have hdc : ∑ d ∈ D, ((I.filter (d ∣ ·)).card : ℝ) ≤ (J.choose (2 * q) : ℝ) * (Erdos461.f n t : ℝ) := by
    have hnat : ∑ d ∈ D, (I.filter (d ∣ ·)).card ≤ J.choose (2 * q) * Erdos461.f n t := by
      calc ∑ d ∈ D, (I.filter (d ∣ ·)).card
          = ∑ d ∈ D, ∑ m ∈ I, if d ∣ m then 1 else 0 := by
            refine Finset.sum_congr rfl fun d _ => by rw [Finset.card_filter]
        _ = ∑ m ∈ I, ∑ d ∈ D, if d ∣ m then 1 else 0 := Finset.sum_comm
        _ = ∑ m ∈ I, (D.filter (· ∣ m)).card := by
            refine Finset.sum_congr rfl fun m _ => by rw [Finset.card_filter]
        _ = ∑ m ∈ A, (D.filter (· ∣ m)).card := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) ?_
            intro m hm hnot
            simp only [A, Finset.mem_filter, not_and, not_exists] at hnot
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            exact fun d hd hdm => hnot hm d hd hdm
        _ ≤ ∑ _m ∈ A, J.choose (2 * q) := Finset.sum_le_sum fun m hm => hmult m (Finset.mem_filter.mp hm).1
        _ = A.card * J.choose (2 * q) := by rw [Finset.sum_const, smul_eq_mul]
        _ = J.choose (2 * q) * A.card := mul_comm _ _
        _ ≤ J.choose (2 * q) * Erdos461.f n t := Nat.mul_le_mul_left _ hA_le_f
    exact_mod_cast hnat
  -- 4. Rewrite ((n+t)/d - n/d) = t/d - (ψ((n+t)/d) - ψ(n/d))
  have hlhs_eq : ∑ d ∈ D, ((I.filter (d ∣ ·)).card : ℝ) =
      (t : ℝ) * (∑ d ∈ D, (1 / (d : ℝ))) -
      (∑ d ∈ D, ψ (((n + t : ℕ) : ℝ) / (d : ℝ))) +
      (∑ d ∈ D, ψ ((n : ℝ) / (d : ℝ))) := by
    have hterm : ∀ d ∈ D, ((I.filter (d ∣ ·)).card : ℝ) =
        (t : ℝ) * (1 / (d : ℝ)) - ψ (((n + t : ℕ) : ℝ) / (d : ℝ)) + ψ ((n : ℝ) / (d : ℝ)) := by
      intro d hd
      have hdpos : 0 < d := hD_pos d hd
      have hdposr : (0 : ℝ) < (d : ℝ) := by positivity
      rw [card_Icc_dvd n t d hdpos, Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right n t))]
      have hdiv_eq : ∀ k : ℕ, ((k / d : ℕ) : ℝ) = (k : ℝ) / (d : ℝ) - ψ ((k : ℝ) / (d : ℝ)) - 1 / 2 := by
        intro k
        have hfl : (k / d : ℕ) = ⌊(k : ℝ) / (d : ℝ)⌋₊ := (Nat.floor_div_eq_div k d).symm
        have hfr : Int.fract ((k : ℝ) / (d : ℝ)) = (k : ℝ) / (d : ℝ) - (⌊(k : ℝ) / (d : ℝ)⌋₊ : ℝ) := by
          unfold Int.fract
          have hfl_eq : ⌊(k : ℝ) / (d : ℝ)⌋ = (⌊(k : ℝ) / (d : ℝ)⌋₊ : ℤ) :=
            Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le (by positivity),
              by exact_mod_cast Nat.lt_floor_add_one ((k : ℝ) / (d : ℝ))⟩
          rw [hfl_eq]; push_cast; rfl
        unfold ψ; rw [hfl, hfr]; ring
      rw [hdiv_eq (n + t), hdiv_eq n]
      push_cast; field_simp [hdposr.ne']; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hlhs_eq] at hdc
  have h1 := le_abs_self (∑ d ∈ D, ψ (((n + t : ℕ) : ℝ) / (d : ℝ)))
  have h2 := neg_le_abs (∑ d ∈ D, ψ ((n : ℝ) / (d : ℝ)))
  linarith

/-- Reduction of `∑_{d ∈ D} e(y / d)` to `∑_{r ∈ D'} ∑_{v ∈ P} e(y / (r * v))`. -/
lemma sum_D_eq_bilinear (q : ℕ) (hq : 1 ≤ q) (P D D' : Finset ℕ) (y : ℝ)
    (hP_prime : ∀ p ∈ P, p.Prime)
    (hD : D = (P.powersetCard (2 * q)).image (fun S => ∏ p ∈ S, p))
    (hD' : D' = (P.powersetCard (2 * q - 1)).image (fun S => ∏ p ∈ S, p)) :
    ‖((2 * q : ℕ) : ℂ) * ∑ d ∈ D, e (y / (d : ℝ)) -
      ∑ r ∈ D', ∑ v ∈ P, e (y / ((r : ℝ) * (v : ℝ)))‖ ≤
      ((D'.filter (fun _ => True)).sum (fun r => (P.filter (· ∣ r)).card) : ℝ) := by
  have hbij : ((2 * q : ℕ) : ℂ) * ∑ d ∈ D, e (y / (d : ℝ)) =
      ∑ r ∈ D', ∑ v ∈ P.filter (fun v => ¬ v ∣ r), e (y / ((r : ℝ) * (v : ℝ))) := by
    have hinjD := prod_primeFactors_eq_self_of_mem_image P hP_prime (2 * q)
    have hinjD' := prod_primeFactors_eq_self_of_mem_image P hP_prime (2 * q - 1)
    rw [hD, Finset.sum_image hinjD, Finset.mul_sum]
    have hD'_sum : ∑ r ∈ D', ∑ v ∈ P.filter (fun v => ¬ v ∣ r), e (y / ((r : ℝ) * (v : ℝ))) =
        ∑ S ∈ P.powersetCard (2 * q - 1), ∑ v ∈ P \ S,
          e (y / (((∏ p ∈ S, p : ℕ) : ℝ) * (v : ℝ))) := by
      rw [hD', Finset.sum_image hinjD']
      refine Finset.sum_congr rfl fun S hS => ?_
      congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_sdiff]
      refine and_congr_right fun hvP => not_congr ?_
      have hpr := hP_prime v hvP
      rw [prime_dvd_finset_prod_iff hpr S]
      constructor
      · rintro ⟨p, hpS, hvp⟩
        have := (Nat.prime_dvd_prime_iff_eq hpr (hP_prime p ((Finset.mem_powersetCard.mp hS).1 hpS))).mp hvp
        subst this; exact hpS
      · intro hvS; exact ⟨v, hvS, dvd_refl v⟩
    rw [hD'_sum]
    have hleft : ∑ T ∈ P.powersetCard (2 * q), ((2 * q : ℕ) : ℂ) * e (y / ((∏ p ∈ T, p : ℕ) : ℝ)) =
        ∑ T ∈ P.powersetCard (2 * q), ∑ v ∈ T, e (y / ((∏ p ∈ T, p : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul]
    rw [hleft, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun ⟨T, v⟩ _ => ⟨T.erase v, v⟩) ?_ ?_ ?_ ?_
    · rintro ⟨T, v⟩ h
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h ⊢
      refine ⟨⟨(Finset.erase_subset v T).trans h.1.1, ?_⟩, h.1.1 h.2, Finset.notMem_erase v T⟩
      rw [Finset.card_erase_of_mem h.2, h.1.2]
    · rintro ⟨T₁, v₁⟩ h₁ ⟨T₂, v₂⟩ h₂ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      simp only [Finset.mem_sigma] at h₁ h₂
      obtain ⟨hTeq, hveq⟩ := heq; subst hveq
      ext
      · rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, hTeq]
      · rfl
    · rintro ⟨S, v⟩ h
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h ⊢
      refine ⟨⟨insert v S, v⟩, ⟨⟨Finset.insert_subset h.2.1 h.1.1, ?_⟩, Finset.mem_insert_self v S⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem h.2.2, h.1.2]; omega
      · simp [Finset.erase_insert h.2.2]
    · rintro ⟨T, v⟩ h
      simp only [Finset.mem_sigma] at h
      congr 2
      have : (∏ p ∈ T.erase v, p) * v = ∏ p ∈ T, p := by
        rw [mul_comm, Finset.mul_prod_erase T (fun p => p) h.2]
      exact_mod_cast this.symm
  rw [hbij]
  have hdiff : (∑ r ∈ D', ∑ v ∈ P.filter (fun v => ¬ v ∣ r), e (y / ((r : ℝ) * (v : ℝ)))) -
      (∑ r ∈ D', ∑ v ∈ P, e (y / ((r : ℝ) * (v : ℝ)))) =
      -(∑ r ∈ D', ∑ v ∈ P.filter (· ∣ r), e (y / ((r : ℝ) * (v : ℝ)))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have : ∑ v ∈ P, e (y / ((r : ℝ) * (v : ℝ))) =
        (∑ v ∈ P.filter (· ∣ r), e (y / ((r : ℝ) * (v : ℝ)))) +
        (∑ v ∈ P.filter (fun v => ¬ v ∣ r), e (y / ((r : ℝ) * (v : ℝ)))) :=
      (Finset.sum_filter_add_sum_filter_not P (· ∣ r) _).symm
    rw [this]; ring
  rw [hdiff, norm_neg]
  calc ‖∑ r ∈ D', ∑ v ∈ P.filter (· ∣ r), e (y / ((r : ℝ) * (v : ℝ)))‖
      ≤ ∑ r ∈ D', ‖∑ v ∈ P.filter (· ∣ r), e (y / ((r : ℝ) * (v : ℝ)))‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ D', ((P.filter (· ∣ r)).card : ℝ) :=
        Finset.sum_le_sum fun r _ => (norm_sum_le _ _).trans (by simp)
    _ = ((D'.filter (fun _ => True)).sum (fun r => (P.filter (· ∣ r)).card) : ℝ) := by
        simp

lemma eventually_log_sq_mul_rpow_le (ε C : ℝ) (hε : 0 < ε) (hC : 0 < C) :
    ∀ᶠ t : ℕ in atTop,
      (2 * Real.log (t : ℝ) + 4) * (2 * Real.log (t : ℝ) + 4) * (t : ℝ) ^ (-ε) ≤ C := by
  have hlog_bd : ∀ᶠ t : ℕ in atTop, (2 * Real.log (t : ℝ) + 4) ≤ (t : ℝ) ^ (ε / 4) := by
    have hlo : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (ε / 4)) :=
      isLittleO_log_rpow_atTop (by positivity)
    have hev := tendsto_natCast_atTop_atTop.eventually (hlo.bound (by norm_num : (0 : ℝ) < 1 / 4))
    have h4 : ∀ᶠ t : ℕ in atTop, (8 : ℝ) ≤ (t : ℝ) ^ (ε / 4) :=
      ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop 8)
    filter_upwards [hev, h4, eventually_ge_atTop 1] with t ht h4t ht1
    have ht1r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1r),
      abs_of_pos (by positivity : (0 : ℝ) < (t : ℝ) ^ (ε / 4))] at ht
    linarith
  have ht_small : ∀ᶠ t : ℕ in atTop, (t : ℝ) ^ (-(ε / 2)) ≤ C := by
    have htend : Tendsto (fun t : ℕ => (t : ℝ) ^ (ε / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually (eventually_ge_atTop C⁻¹), eventually_ge_atTop 1] with t ht ht1
    have htpos : (0 : ℝ) < (t : ℝ) := by positivity
    rw [Real.rpow_neg htpos.le]
    exact (inv_le_comm₀ (by positivity) hC).mpr ht
  filter_upwards [hlog_bd, ht_small, eventually_ge_atTop 1] with t hlb hts ht1
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht1r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  calc (2 * Real.log (t : ℝ) + 4) * (2 * Real.log (t : ℝ) + 4) * (t : ℝ) ^ (-ε)
      ≤ ((t : ℝ) ^ (ε / 4) * (t : ℝ) ^ (ε / 4)) * (t : ℝ) ^ (-ε) := by
        have hnn : 0 ≤ 2 * Real.log (t : ℝ) + 4 := by linarith [Real.log_nonneg ht1r]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hlb hlb hnn (by positivity)) (by positivity)
    _ = (t : ℝ) ^ (-(ε / 2)) := by
        rw [← Real.rpow_add htpos, ← Real.rpow_add htpos]; congr 1; ring
    _ ≤ C := hts

lemma eventually_three_rpow_bound (q Q : ℕ) (ξ a c₁ C0 : ℝ)
    (hq : 0 < (q : ℝ)) (hQ : 0 < (Q : ℝ)) (hc₁ : 0 < c₁) (hC0 : 0 < C0)
    (hneg0 : 0 < a - 2 * ξ) (hneg1 : 0 < 1 / (8 * (q : ℝ)) - 3 * ξ) :
    ∀ᶠ t : ℕ in atTop,
      (2 * Real.log (t : ℝ) + 4) * (2 * Real.log (t : ℝ) + 4) *
        ((t : ℝ) ^ (2 * ξ - a) + (t : ℝ) ^ (-(1 / (8 * (q : ℝ))) + 3 * ξ) +
          Real.sqrt C0 * (t : ℝ) ^ (-(1 / (12 * (Q : ℝ))))) ≤
      (q : ℝ) * c₁ / 6 := by
  have hneg2 : 0 < 1 / (12 * (Q : ℝ)) := by positivity
  let ε : ℝ := min (a - 2 * ξ) (min (1 / (8 * (q : ℝ)) - 3 * ξ) (1 / (12 * (Q : ℝ))))
  have hε_pos : 0 < ε := lt_min hneg0 (lt_min hneg1 hneg2)
  have hsqC0 : 0 ≤ Real.sqrt C0 := Real.sqrt_nonneg C0
  have h2C0_pos : 0 < 2 + Real.sqrt C0 := add_pos_of_pos_of_nonneg (by norm_num) hsqC0
  have hbase := eventually_log_sq_mul_rpow_le ε ((q : ℝ) * c₁ / (6 * (2 + Real.sqrt C0)))
    hε_pos (by positivity)
  filter_upwards [hbase, eventually_ge_atTop 1] with t hbt ht1
  have ht1r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  have hε0 : ε ≤ a - 2 * ξ := min_le_left _ _
  have hε1 : ε ≤ 1 / (8 * (q : ℝ)) - 3 * ξ := (min_le_right _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ 1 / (12 * (Q : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
  have hp0 : (t : ℝ) ^ (2 * ξ - a) ≤ (t : ℝ) ^ (-ε) :=
    Real.rpow_le_rpow_of_exponent_le ht1r (by linarith)
  have hp1 : (t : ℝ) ^ (-(1 / (8 * (q : ℝ))) + 3 * ξ) ≤ (t : ℝ) ^ (-ε) :=
    Real.rpow_le_rpow_of_exponent_le ht1r (by linarith)
  have hp2 : (t : ℝ) ^ (-(1 / (12 * (Q : ℝ)))) ≤ (t : ℝ) ^ (-ε) :=
    Real.rpow_le_rpow_of_exponent_le ht1r (neg_le_neg hε2)
  have hsum3 := combine_three_le hsqC0 hp0 hp1 hp2
  have hlog_nn : 0 ≤ (2 * Real.log (t : ℝ) + 4) * (2 * Real.log (t : ℝ) + 4) := mul_self_nonneg _
  calc (2 * Real.log (t : ℝ) + 4) * (2 * Real.log (t : ℝ) + 4) *
          ((t : ℝ) ^ (2 * ξ - a) + (t : ℝ) ^ (-(1 / (8 * (q : ℝ))) + 3 * ξ) +
            Real.sqrt C0 * (t : ℝ) ^ (-(1 / (12 * (Q : ℝ)))))
      ≤ (2 * Real.log (t : ℝ) + 4) * (2 * Real.log (t : ℝ) + 4) *
          ((2 + Real.sqrt C0) * (t : ℝ) ^ (-ε)) := mul_le_mul_of_nonneg_left hsum3 hlog_nn
    _ = (2 + Real.sqrt C0) * ((2 * Real.log (t : ℝ) + 4) * (2 * Real.log (t : ℝ) + 4) *
          (t : ℝ) ^ (-ε)) := by ring
    _ ≤ (2 + Real.sqrt C0) * ((q : ℝ) * c₁ / (6 * (2 + Real.sqrt C0))) :=
        mul_le_mul_of_nonneg_left hbt h2C0_pos.le
    _ = (q : ℝ) * c₁ / 6 := by rw [mul_comm 6, mul_div_assoc', mul_div_mul_left _ _ h2C0_pos.ne']

/-- Off-diagonal reciprocal exponential sum bound inside `err_bound_layer`. -/
lemma b_bound_offdiag (q Q : ℕ) (hq : 3 ≤ q) (hQ_def : Q = 2 ^ q - 2)
    (hQ_ge_2q : 2 * q ≤ Q) (hQ_pos : (0 : ℝ) < (Q : ℝ))
    (ξ a b Avdc C0 : ℝ) (hξ_def : ξ = 1 / (100 * (Q : ℝ))) (hξ_pos : 0 < ξ)
    (ha_def : a = (1 + ξ) / (2 * (q : ℝ))) (hb_def : b = (1 + 2 * ξ) / (2 * (q : ℝ)))
    (hq_pos : (0 : ℝ) < (q : ℝ)) (hAvdc_pos : 0 < Avdc)
    (hC0_def : C0 = Avdc * (1 + (2 : ℝ) ^ (1 / ((2 ^ (q - 2) : ℕ) : ℝ)) *
      ((q ! : ℝ) / (2 : ℝ) ^ (q + 1)) ^ (-(1 / (Q : ℝ)))))
    (hVDC : ∀ (R : ℕ) (c : ℝ), 1 ≤ R → c ≠ 0 →
      let lam : ℝ := (q ! : ℝ) * |c| / ((2 * R : ℝ) ^ (q + 1))
      ‖∑ r ∈ Finset.Ico R (2 * R), e (c / (r : ℝ))‖ ≤
        Avdc * ((R : ℝ) * lam ^ (1 / ((2 ^ q - 2 : ℕ) : ℝ)) +
             (R : ℝ) ^ (1 - 1 / ((2 ^ (q - 2) : ℕ) : ℝ)) * lam ^ (-(1 / ((2 ^ q - 2 : ℕ) : ℝ)))))
    (t R h v₁ v₂ : ℕ) (htpos : (0 : ℝ) < (t : ℝ)) (ht1r : (1 : ℝ) ≤ (t : ℝ))
    (hR1 : 1 ≤ R) (hh1 : 1 ≤ h)
    (hlamup : (q ! : ℝ) * 4 * (t : ℝ) ^ (8 * ξ - 1 / 2) ≤ (t : ℝ) ^ (-(1 / 3 : ℝ)))
    (hh_le : (h : ℝ) ≤ 2 * (t : ℝ) ^ (8 * ξ))
    (X : ℝ) (hXlo : (t : ℝ) ^ (q - 1) ≤ X) (hXhi : X ≤ 2 * (t : ℝ) ^ q)
    (hR_lo : (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * a) / 2 < (R : ℝ))
    (hR_hi : (R : ℝ) ≤ (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b))
    (hv₁_lo : (t : ℝ) ^ a < (v₁ : ℝ)) (hv₁_hi : (v₁ : ℝ) ≤ (t : ℝ) ^ b)
    (hv₂_lo : (t : ℝ) ^ a < (v₂ : ℝ)) (hv₂_hi : (v₂ : ℝ) ≤ (t : ℝ) ^ b)
    (hne : v₁ ≠ v₂) :
    ‖∑ r ∈ Finset.Ico R (2 * R),
      e ((h : ℝ) * X * ((v₂ : ℝ) - (v₁ : ℝ)) / ((v₁ : ℝ) * (v₂ : ℝ)) / (r : ℝ))‖ ≤
    C0 * (R : ℝ) * (t : ℝ) ^ (-(1 / (3 * (Q : ℝ)))) := by
  set c : ℝ := (h : ℝ) * X * ((v₂ : ℝ) - (v₁ : ℝ)) / ((v₁ : ℝ) * (v₂ : ℝ))
  have hhpos : (0 : ℝ) < (h : ℝ) := by positivity
  have hv₁_pos : (0 : ℝ) < (v₁ : ℝ) := lt_trans (by positivity) hv₁_lo
  have hv₂_pos : (0 : ℝ) < (v₂ : ℝ) := lt_trans (by positivity) hv₂_lo
  have hdiff_ge1 : (1 : ℝ) ≤ |(v₂ : ℝ) - (v₁ : ℝ)| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt))]
      have hstep : (v₁ : ℝ) + 1 ≤ (v₂ : ℝ) := by exact_mod_cast hlt
      linarith only [hstep]
    · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hgt))]
      have hstep : (v₂ : ℝ) + 1 ≤ (v₁ : ℝ) := by exact_mod_cast hgt
      linarith only [hstep]
  have hdiff_div_le : |(v₂ : ℝ) - (v₁ : ℝ)| / ((v₁ : ℝ) * (v₂ : ℝ)) ≤ (t : ℝ) ^ (-a) := by
    rw [Real.rpow_neg htpos.le]
    rcases le_or_gt v₁ v₂ with hle | hgt
    · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
      have h1 : ((v₂ : ℝ) - (v₁ : ℝ)) / ((v₁ : ℝ) * (v₂ : ℝ)) ≤ 1 / (v₁ : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos hv₁_pos hv₂_pos) hv₁_pos]
        have hsub_le : (v₂ : ℝ) - (v₁ : ℝ) ≤ (v₂ : ℝ) := by linarith only [hv₁_pos]
        calc ((v₂ : ℝ) - (v₁ : ℝ)) * (v₁ : ℝ) ≤ (v₂ : ℝ) * (v₁ : ℝ) :=
              mul_le_mul_of_nonneg_right hsub_le hv₁_pos.le
          _ = 1 * ((v₁ : ℝ) * (v₂ : ℝ)) := by ring
      exact h1.trans (by rw [one_div]; exact inv_anti₀ (by positivity) hv₁_lo.le)
    · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hgt))]
      have h1 : -((v₂ : ℝ) - (v₁ : ℝ)) / ((v₁ : ℝ) * (v₂ : ℝ)) ≤ 1 / (v₂ : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos hv₁_pos hv₂_pos) hv₂_pos]
        have hsub_le : -((v₂ : ℝ) - (v₁ : ℝ)) ≤ (v₁ : ℝ) := by linarith only [hv₂_pos]
        calc -((v₂ : ℝ) - (v₁ : ℝ)) * (v₂ : ℝ) ≤ (v₁ : ℝ) * (v₂ : ℝ) :=
              mul_le_mul_of_nonneg_right hsub_le hv₂_pos.le
          _ = 1 * ((v₁ : ℝ) * (v₂ : ℝ)) := by ring
      exact h1.trans (by rw [one_div]; exact inv_anti₀ (by positivity) hv₂_lo.le)
  have hXpos : 0 < X := lt_of_lt_of_le (by positivity) hXlo
  have hc_ne : c ≠ 0 := by
    simp only [c]
    have hsub_ne : (v₂ : ℝ) - (v₁ : ℝ) ≠ 0 := by
      intro hz
      have heq : (v₁ : ℝ) = (v₂ : ℝ) := by linarith only [hz]
      exact hne (Nat.cast_injective heq)
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hhpos.ne' hXpos.ne') hsub_ne)
      (mul_ne_zero hv₁_pos.ne' hv₂_pos.ne')
  have hvdc := hVDC R c hR1 hc_ne
  dsimp only at hvdc
  rw [← hQ_def] at hvdc
  set lam : ℝ := (q ! : ℝ) * |c| / ((2 * R : ℝ) ^ (q + 1))
  have hlam_pos : 0 < lam := by have := abs_pos.mpr hc_ne; positivity
  have hlam_hi : lam ≤ (t : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hc_hi : |c| ≤ 4 * (t : ℝ) ^ (8 * ξ + (q : ℝ) - a) := by
      simp only [c, abs_div, abs_mul, abs_of_pos hhpos, abs_of_pos hXpos,
        abs_of_pos (mul_pos hv₁_pos hv₂_pos)]
      have hmul1 : (h : ℝ) * X ≤ (2 * (t : ℝ) ^ (8 * ξ)) * (2 * (t : ℝ) ^ q) :=
        mul_le_mul hh_le hXhi hXpos.le (by positivity)
      calc (h : ℝ) * X * |(v₂ : ℝ) - (v₁ : ℝ)| / ((v₁ : ℝ) * (v₂ : ℝ))
          = ((h : ℝ) * X) * (|(v₂ : ℝ) - (v₁ : ℝ)| / ((v₁ : ℝ) * (v₂ : ℝ))) := by ring
        _ ≤ ((2 * (t : ℝ) ^ (8 * ξ)) * (2 * (t : ℝ) ^ q)) * (t : ℝ) ^ (-a) :=
            mul_le_mul hmul1 hdiff_div_le (by positivity) (by positivity)
        _ = 4 * ((t : ℝ) ^ (8 * ξ) * (t : ℝ) ^ (q : ℝ) * (t : ℝ) ^ (-a)) := by
            rw [← Real.rpow_natCast]; ring
        _ = 4 * (t : ℝ) ^ (8 * ξ + (q : ℝ) - a) := by
            rw [← Real.rpow_add htpos, ← Real.rpow_add htpos, sub_eq_add_neg]
    have h2R_lo : (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * a) ≤ (2 * R : ℝ) := by linarith only [hR_lo]
    have hexp_eq : (8 * ξ + (q : ℝ) - a) - ((q + 1 : ℕ) : ℝ) * (((2 * q - 1 : ℕ) : ℝ) * a) ≤
        8 * ξ - 1 / 2 := by
      have h1 : a + ((q + 1 : ℕ) : ℝ) * (((2 * q - 1 : ℕ) : ℝ) * a) =
          (1 + ξ) * (q : ℝ) + (1 + ξ) / 2 := by
        simp only [ha_def]
        have h2q : ((2 * q - 1 : ℕ) : ℝ) = 2 * (q : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        rw [h2q]; push_cast; field_simp; ring
      have hqξ : 0 ≤ (q : ℝ) * ξ := mul_nonneg hq_pos.le hξ_pos.le
      linarith only [h1, hqξ, hξ_pos]
    have hpow_lo : ((t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * a)) ^ (q + 1) ≤ (2 * R : ℝ) ^ (q + 1) :=
      pow_le_pow_left₀ (by positivity) h2R_lo (q + 1)
    have hfrac : |c| / (2 * R : ℝ) ^ (q + 1) ≤ 4 * (t : ℝ) ^ (8 * ξ - 1 / 2) := by
      calc |c| / (2 * R : ℝ) ^ (q + 1)
          ≤ (4 * (t : ℝ) ^ (8 * ξ + (q : ℝ) - a)) /
            ((t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * a)) ^ (q + 1) :=
            div_le_div₀ (by positivity) hc_hi (by positivity) hpow_lo
        _ = 4 * (t : ℝ) ^ ((8 * ξ + (q : ℝ) - a) - ((q + 1 : ℕ) : ℝ) * (((2 * q - 1 : ℕ) : ℝ) * a)) := by
            rw [← Real.rpow_natCast ((t : ℝ) ^ _), ← Real.rpow_mul htpos.le,
                mul_div_assoc, ← Real.rpow_sub htpos]
            congr 2; ring
        _ ≤ 4 * (t : ℝ) ^ (8 * ξ - 1 / 2) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1r hexp_eq) (by norm_num)
    calc lam = (q ! : ℝ) * (|c| / (2 * R : ℝ) ^ (q + 1)) := by simp only [lam]; ring
      _ ≤ (q ! : ℝ) * (4 * (t : ℝ) ^ (8 * ξ - 1 / 2)) := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (q ! : ℝ) * 4 * (t : ℝ) ^ (8 * ξ - 1 / 2) := by ring
      _ ≤ (t : ℝ) ^ (-(1 / 3 : ℝ)) := hlamup
  have hterm1 : (R : ℝ) * lam ^ (1 / (Q : ℝ)) ≤ (R : ℝ) * (t : ℝ) ^ (-(1 / (3 * (Q : ℝ)))) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg R)
    calc lam ^ (1 / (Q : ℝ))
        ≤ ((t : ℝ) ^ (-(1 / 3 : ℝ))) ^ (1 / (Q : ℝ)) :=
          Real.rpow_le_rpow hlam_pos.le hlam_hi (by positivity)
      _ = (t : ℝ) ^ (-(1 / (3 * (Q : ℝ)))) := by
          rw [← Real.rpow_mul htpos.le]; congr 1; ring
  have hterm2 : (R : ℝ) ^ (1 - 1 / ((2 ^ (q - 2) : ℕ) : ℝ)) * lam ^ (-(1 / (Q : ℝ))) ≤
      ((2 : ℝ) ^ (1 / ((2 ^ (q - 2) : ℕ) : ℝ)) *
        ((q ! : ℝ) / (2 : ℝ) ^ (q + 1)) ^ (-(1 / (Q : ℝ)))) *
      (R : ℝ) * (t : ℝ) ^ (-(1 / (3 * (Q : ℝ)))) := by
    have hc_lo : (t : ℝ) ^ ((q : ℝ) - 1 - 2 * b) ≤ |c| := by
      simp only [c, abs_div, abs_mul, abs_of_pos hhpos, abs_of_pos hXpos,
        abs_of_pos (mul_pos hv₁_pos hv₂_pos)]
      have hnum : (t : ℝ) ^ (q - 1) ≤ (h : ℝ) * X * |(v₂ : ℝ) - (v₁ : ℝ)| := by
        have hh1r : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hh1
        have h1 : (t : ℝ) ^ (q - 1) ≤ (h : ℝ) * X := by
          calc (t : ℝ) ^ (q - 1) = 1 * (t : ℝ) ^ (q - 1) := (one_mul _).symm
            _ ≤ (h : ℝ) * X := mul_le_mul hh1r hXlo (by positivity) (by positivity)
        calc (t : ℝ) ^ (q - 1) = (t : ℝ) ^ (q - 1) * 1 := (mul_one _).symm
          _ ≤ ((h : ℝ) * X) * |(v₂ : ℝ) - (v₁ : ℝ)| :=
              mul_le_mul h1 hdiff_ge1 (by norm_num) (by positivity)
      have hden : (v₁ : ℝ) * (v₂ : ℝ) ≤ (t : ℝ) ^ (2 * b) := by
        calc (v₁ : ℝ) * (v₂ : ℝ) ≤ (t : ℝ) ^ b * (t : ℝ) ^ b :=
              mul_le_mul hv₁_hi hv₂_hi hv₂_pos.le (by positivity)
          _ = (t : ℝ) ^ (2 * b) := by rw [← Real.rpow_add htpos]; congr 1; ring
      calc (t : ℝ) ^ ((q : ℝ) - 1 - 2 * b)
          = (t : ℝ) ^ (q - 1) / (t : ℝ) ^ (2 * b) := by
            rw [Real.rpow_sub htpos, ← Real.rpow_natCast, Nat.cast_sub (by omega)]; push_cast; rfl
        _ ≤ (h : ℝ) * X * |(v₂ : ℝ) - (v₁ : ℝ)| / ((v₁ : ℝ) * (v₂ : ℝ)) :=
            div_le_div₀ (by positivity) hnum (mul_pos hv₁_pos hv₂_pos) hden
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
    set E1 : ℝ := ((2 * q - 1 : ℕ) : ℝ) * a
    set E2 : ℝ := ((2 * q - 1 : ℕ) : ℝ) * b
    have hR_pow_lo : (R : ℝ) ^ (-(1 / ((2 ^ (q - 2) : ℕ) : ℝ))) ≤
        (2 : ℝ) ^ (1 / ((2 ^ (q - 2) : ℕ) : ℝ)) * (t : ℝ) ^ (-(E1 / ((2 ^ (q - 2) : ℕ) : ℝ))) := by
      calc (R : ℝ) ^ (-(1 / ((2 ^ (q - 2) : ℕ) : ℝ)))
          ≤ ((t : ℝ) ^ E1 / 2) ^ (-(1 / ((2 ^ (q - 2) : ℕ) : ℝ))) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hR_lo.le (neg_nonpos.mpr (by positivity))
        _ = (2 : ℝ) ^ (1 / ((2 ^ (q - 2) : ℕ) : ℝ)) *
            ((t : ℝ) ^ E1) ^ (-(1 / ((2 ^ (q - 2) : ℕ) : ℝ))) := by
            rw [div_eq_inv_mul, Real.mul_rpow (by norm_num) (by positivity),
                Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        _ = (2 : ℝ) ^ (1 / ((2 ^ (q - 2) : ℕ) : ℝ)) *
            (t : ℝ) ^ (-(E1 / ((2 ^ (q - 2) : ℕ) : ℝ))) := by
            rw [← Real.rpow_mul htpos.le]; congr 2; ring
    have hlam_lo : ((q ! : ℝ) / (2 : ℝ) ^ (q + 1)) *
        (t : ℝ) ^ (((q : ℝ) - 1 - 2 * b) - ((q + 1 : ℕ) : ℝ) * E2) ≤ lam := by
      simp only [lam, mul_pow]
      have hRpow : (R : ℝ) ^ (q + 1) ≤ (t : ℝ) ^ (((q + 1 : ℕ) : ℝ) * E2) := by
        calc (R : ℝ) ^ (q + 1) ≤ ((t : ℝ) ^ E2) ^ (q + 1) :=
              pow_le_pow_left₀ hR_pos.le hR_hi (q + 1)
          _ = (t : ℝ) ^ (((q + 1 : ℕ) : ℝ) * E2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]; congr 1; ring
      calc ((q ! : ℝ) / (2 : ℝ) ^ (q + 1)) *
            (t : ℝ) ^ (((q : ℝ) - 1 - 2 * b) - ((q + 1 : ℕ) : ℝ) * E2)
          = (q ! : ℝ) * (t : ℝ) ^ ((q : ℝ) - 1 - 2 * b) /
            ((2 : ℝ) ^ (q + 1) * (t : ℝ) ^ (((q + 1 : ℕ) : ℝ) * E2)) := by
            rw [Real.rpow_sub htpos]; ring
        _ ≤ (q ! : ℝ) * |c| / ((2 : ℝ) ^ (q + 1) * (R : ℝ) ^ (q + 1)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hc_lo (by positivity))
              (by positivity)
              (mul_le_mul_of_nonneg_left hRpow (by positivity))
    have hlam_neg : lam ^ (-(1 / (Q : ℝ))) ≤
        ((q ! : ℝ) / (2 : ℝ) ^ (q + 1)) ^ (-(1 / (Q : ℝ))) *
        (t : ℝ) ^ ((((q + 1 : ℕ) : ℝ) * E2 - ((q : ℝ) - 1 - 2 * b)) / (Q : ℝ)) := by
      calc lam ^ (-(1 / (Q : ℝ)))
          ≤ (((q ! : ℝ) / (2 : ℝ) ^ (q + 1)) *
              (t : ℝ) ^ (((q : ℝ) - 1 - 2 * b) - ((q + 1 : ℕ) : ℝ) * E2)) ^ (-(1 / (Q : ℝ))) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hlam_lo (neg_nonpos.mpr (by positivity))
        _ = ((q ! : ℝ) / (2 : ℝ) ^ (q + 1)) ^ (-(1 / (Q : ℝ))) *
            (t : ℝ) ^ ((((q + 1 : ℕ) : ℝ) * E2 - ((q : ℝ) - 1 - 2 * b)) / (Q : ℝ)) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul htpos.le]
            congr 2; ring
    have hexp_E : -(E1 / ((2 ^ (q - 2) : ℕ) : ℝ)) +
        (((q + 1 : ℕ) : ℝ) * E2 - ((q : ℝ) - 1 - 2 * b)) / (Q : ℝ) ≤ -(1 / (3 * (Q : ℝ))) := by
      have h2q_eq : (2 : ℝ) ^ q = 4 * ((2 ^ (q - 2) : ℕ) : ℝ) := by
        have hnat : 2 ^ q = 4 * 2 ^ (q - 2) := by
          conv_lhs => rw [show q = (q - 2) + 2 by omega, pow_add]
          ring
        exact_mod_cast hnat
      have hQ_ge3 : 3 * ((2 ^ (q - 2) : ℕ) : ℝ) ≤ (Q : ℝ) := by
        have h2ge : (2 : ℝ) ≤ ((2 ^ (q - 2) : ℕ) : ℝ) := by
          have h1 : 1 ≤ q - 2 := by omega
          exact_mod_cast (show 2 ≤ 2 ^ (q - 2) from
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (q - 2) := Nat.pow_le_pow_right (by norm_num) h1)
        have hQeq : (Q : ℝ) = (2 : ℝ) ^ q - 2 := by
          simp only [hQ_def]
          rw [Nat.cast_sub (show 2 ≤ 2 ^ q from
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega))]
          push_cast; rfl
        linarith only [h2q_eq, h2ge, hQeq]
      have hE1_ge : (5 / 6 : ℝ) ≤ E1 := by
        simp only [E1, ha_def]
        have h2q : ((2 * q - 1 : ℕ) : ℝ) = 2 * (q : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        rw [h2q]
        have hq3 : (3 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
        have hdiv : (5 / 6 : ℝ) ≤ (2 * (q : ℝ) - 1) / (2 * (q : ℝ)) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [hq3]
        calc (5 / 6 : ℝ) ≤ (2 * (q : ℝ) - 1) / (2 * (q : ℝ)) := hdiv
          _ ≤ ((2 * (q : ℝ) - 1) / (2 * (q : ℝ))) * (1 + ξ) :=
              le_mul_of_one_le_right (by linarith only [hdiv]) (by linarith only [hξ_pos])
          _ = (2 * (q : ℝ) - 1) * ((1 + ξ) / (2 * (q : ℝ))) := by ring
      have hterm_pos : (5 / 2 : ℝ) ≤ ((Q : ℝ) / ((2 ^ (q - 2) : ℕ) : ℝ)) * E1 := by
        have h3 : (3 : ℝ) ≤ (Q : ℝ) / ((2 ^ (q - 2) : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by positivity)]; exact hQ_ge3
        calc (5 / 2 : ℝ) = 3 * (5 / 6) := by norm_num
          _ ≤ ((Q : ℝ) / ((2 ^ (q - 2) : ℕ) : ℝ)) * E1 :=
              mul_le_mul h3 hE1_ge (by norm_num) (by positivity)
      have hterm_neg : ((q + 1 : ℕ) : ℝ) * E2 - ((q : ℝ) - 1 - 2 * b) ≤ 2 := by
        have h2q : ((2 * q - 1 : ℕ) : ℝ) = 2 * (q : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        have hq3 : (3 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
        have hQ2q : 2 * (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge_2q
        have hξ_q : (q : ℝ) * ξ ≤ 1 / 200 := by
          simp only [hξ_def]
          rw [← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith only [hQ2q]
        have hsimp : ((q + 1 : ℕ) : ℝ) * E2 - ((q : ℝ) - 1 - 2 * b) =
            3 / 2 + 1 / (2 * (q : ℝ)) + (2 * (q : ℝ) + 1 + 1 / (q : ℝ)) * ξ := by
          simp only [E2, hb_def, h2q]; push_cast; field_simp; ring
        rw [hsimp]
        have h16 : 1 / (2 * (q : ℝ)) ≤ 1 / 6 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith only [hq3])
        have h13 : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one hq_pos]; linarith only [hq3]
        have hcoef : (2 * (q : ℝ) + 1 + 1 / (q : ℝ)) * ξ ≤ 3 * ((q : ℝ) * ξ) := by
          have hsum : 2 * (q : ℝ) + 1 + 1 / (q : ℝ) ≤ 3 * (q : ℝ) := by linarith only [hq3, h13]
          calc (2 * (q : ℝ) + 1 + 1 / (q : ℝ)) * ξ ≤ (3 * (q : ℝ)) * ξ :=
                mul_le_mul_of_nonneg_right hsum hξ_pos.le
            _ = 3 * ((q : ℝ) * ξ) := by ring
        linarith only [h16, hcoef, hξ_q]
      have hmul : (Q : ℝ) * (-(E1 / ((2 ^ (q - 2) : ℕ) : ℝ)) +
          (((q + 1 : ℕ) : ℝ) * E2 - ((q : ℝ) - 1 - 2 * b)) / (Q : ℝ)) ≤ -(1 / 3 : ℝ) := by
        have heq : (Q : ℝ) * (-(E1 / ((2 ^ (q - 2) : ℕ) : ℝ)) +
            (((q + 1 : ℕ) : ℝ) * E2 - ((q : ℝ) - 1 - 2 * b)) / (Q : ℝ)) =
            -((Q : ℝ) / ((2 ^ (q - 2) : ℕ) : ℝ)) * E1 +
            (((q + 1 : ℕ) : ℝ) * E2 - ((q : ℝ) - 1 - 2 * b)) := by
          field_simp [hQ_pos.ne']
        rw [heq]; linarith only [hterm_pos, hterm_neg]
      calc -(E1 / ((2 ^ (q - 2) : ℕ) : ℝ)) +
            (((q + 1 : ℕ) : ℝ) * E2 - ((q : ℝ) - 1 - 2 * b)) / (Q : ℝ)
          ≤ (-(1 / 3 : ℝ)) / (Q : ℝ) := (le_div_iff₀ hQ_pos).mpr (by linarith only [hmul])
        _ = -(1 / (3 * (Q : ℝ))) := by ring
    have hR_split : (R : ℝ) ^ (1 - 1 / ((2 ^ (q - 2) : ℕ) : ℝ)) =
        (R : ℝ) * (R : ℝ) ^ (-(1 / ((2 ^ (q - 2) : ℕ) : ℝ))) := by
      rw [show (1 - 1 / ((2 ^ (q - 2) : ℕ) : ℝ) : ℝ) = (-(1 / ((2 ^ (q - 2) : ℕ) : ℝ))) + 1 by ring,
          Real.rpow_add_one hR_pos.ne', mul_comm]
    rw [hR_split]
    calc (R : ℝ) * (R : ℝ) ^ (-(1 / ((2 ^ (q - 2) : ℕ) : ℝ))) * lam ^ (-(1 / (Q : ℝ)))
        ≤ ((R : ℝ) * ((2 : ℝ) ^ (1 / ((2 ^ (q - 2) : ℕ) : ℝ)) *
            (t : ℝ) ^ (-(E1 / ((2 ^ (q - 2) : ℕ) : ℝ))))) *
          (((q ! : ℝ) / (2 : ℝ) ^ (q + 1)) ^ (-(1 / (Q : ℝ))) *
            (t : ℝ) ^ ((((q + 1 : ℕ) : ℝ) * E2 - ((q : ℝ) - 1 - 2 * b)) / (Q : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hR_pow_lo hR_pos.le) hlam_neg
            (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ (1 / ((2 ^ (q - 2) : ℕ) : ℝ)) *
            ((q ! : ℝ) / (2 : ℝ) ^ (q + 1)) ^ (-(1 / (Q : ℝ)))) * (R : ℝ) *
          (t : ℝ) ^ (-(E1 / ((2 ^ (q - 2) : ℕ) : ℝ)) +
            (((q + 1 : ℕ) : ℝ) * E2 - ((q : ℝ) - 1 - 2 * b)) / (Q : ℝ)) := by
          rw [Real.rpow_add htpos]; ring
      _ ≤ ((2 : ℝ) ^ (1 / ((2 ^ (q - 2) : ℕ) : ℝ)) *
            ((q ! : ℝ) / (2 : ℝ) ^ (q + 1)) ^ (-(1 / (Q : ℝ)))) * (R : ℝ) *
          (t : ℝ) ^ (-(1 / (3 * (Q : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le ht1r hexp_E) (by positivity)
  calc ‖∑ r ∈ Finset.Ico R (2 * R), e (c / (r : ℝ))‖
      ≤ Avdc * ((R : ℝ) * lam ^ (1 / (Q : ℝ)) +
          (R : ℝ) ^ (1 - 1 / ((2 ^ (q - 2) : ℕ) : ℝ)) * lam ^ (-(1 / (Q : ℝ)))) := hvdc
    _ ≤ Avdc * ((R : ℝ) * (t : ℝ) ^ (-(1 / (3 * (Q : ℝ)))) +
          ((2 : ℝ) ^ (1 / ((2 ^ (q - 2) : ℕ) : ℝ)) *
            ((q ! : ℝ) / (2 : ℝ) ^ (q + 1)) ^ (-(1 / (Q : ℝ)))) *
          (R : ℝ) * (t : ℝ) ^ (-(1 / (3 * (Q : ℝ))))) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hAvdc_pos.le
    _ = C0 * (R : ℝ) * (t : ℝ) ^ (-(1 / (3 * (Q : ℝ)))) := by rw [hC0_def]; ring

/-- Elementary harmonic sum bound `∑_{h=1}^H 1/h ≤ 1 + log H`. -/
lemma harmonic_sum_le_one_add_log (H : ℕ) :
    ∑ h ∈ Finset.Icc 1 H, (1 / (h : ℝ)) ≤ 1 + Real.log (H : ℝ) := by
  induction H with
  | zero => simp
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hs : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp; omega
      rw [hs, Finset.sum_insert (by simp)]
      have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
        have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ))
        rw [Real.log_div hkpos.ne' (by positivity)] at h
        have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        rw [hsub] at h; linarith only [h]
      linarith only [ih, hstep]

/-- Dyadic bilinear slice bound inside `err_bound_layer`. -/
lemma dyad_part_bound (q Q : ℕ) (hq : 3 ≤ q) (hQ_def : Q = 2 ^ q - 2)
    (hQ_ge_2q : 2 * q ≤ Q) (hQ_pos : (0 : ℝ) < (Q : ℝ))
    (ξ a b Avdc C0 : ℝ) (hξ_def : ξ = 1 / (100 * (Q : ℝ))) (hξ_pos : 0 < ξ)
    (ha_def : a = (1 + ξ) / (2 * (q : ℝ))) (hb_def : b = (1 + 2 * ξ) / (2 * (q : ℝ)))
    (hq_pos : (0 : ℝ) < (q : ℝ)) (hAvdc_pos : 0 < Avdc) (hC0_pos : 0 < C0)
    (hC0_def : C0 = Avdc * (1 + (2 : ℝ) ^ (1 / ((2 ^ (q - 2) : ℕ) : ℝ)) *
      ((q ! : ℝ) / (2 : ℝ) ^ (q + 1)) ^ (-(1 / (Q : ℝ)))))
    (hVDC : ∀ (R : ℕ) (c : ℝ), 1 ≤ R → c ≠ 0 →
      let lam : ℝ := (q ! : ℝ) * |c| / ((2 * R : ℝ) ^ (q + 1))
      ‖∑ r ∈ Finset.Ico R (2 * R), e (c / (r : ℝ))‖ ≤
        Avdc * ((R : ℝ) * lam ^ (1 / ((2 ^ q - 2 : ℕ) : ℝ)) +
             (R : ℝ) ^ (1 - 1 / ((2 ^ (q - 2) : ℕ) : ℝ)) * lam ^ (-(1 / ((2 ^ q - 2 : ℕ) : ℝ)))))
    (t h k : ℕ) (htpos : (0 : ℝ) < (t : ℝ)) (ht1r : (1 : ℝ) ≤ (t : ℝ)) (hh1 : 1 ≤ h)
    (hlamup : (q ! : ℝ) * 4 * (t : ℝ) ^ (8 * ξ - 1 / 2) ≤ (t : ℝ) ^ (-(1 / 3 : ℝ)))
    (hh_le : (h : ℝ) ≤ 2 * (t : ℝ) ^ (8 * ξ))
    (X : ℝ) (hXlo : (t : ℝ) ^ (q - 1) ≤ X) (hXhi : X ≤ 2 * (t : ℝ) ^ q)
    (P D' : Finset ℕ) (hP_prime : ∀ p ∈ P, p.Prime)
    (hP_bounds : ∀ p ∈ P, (t : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) ≤ (t : ℝ) ^ b)
    (hP_card : (P.card : ℝ) ≤ (t : ℝ) ^ b)
    (hD'_bounds : ∀ r ∈ D', (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * a) < (r : ℝ) ∧
      (r : ℝ) ≤ (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b))
    (hne : (D'.filter (fun r => 2 ^ k ≤ r ∧ r < 2 * 2 ^ k)).Nonempty) :
    ‖∑ r ∈ D'.filter (fun r => 2 ^ k ≤ r ∧ r < 2 * 2 ^ k),
      ∑ v ∈ P, e ((h : ℝ) * X / ((r : ℝ) * (v : ℝ)))‖ ≤
      (t : ℝ) ^ (1 - 1 / (8 * (q : ℝ)) + 3 * ξ) +
        Real.sqrt C0 * (t : ℝ) ^ (1 - 1 / (12 * (Q : ℝ))) := by
  set Dk := D'.filter (fun r => 2 ^ k ≤ r ∧ r < 2 * 2 ^ k)
  set R : ℕ := 2 ^ k
  have hR1 : 1 ≤ R := Nat.one_le_pow k 2 (by norm_num)
  obtain ⟨r₀, hr₀⟩ := hne
  have hr₀_D' : r₀ ∈ D' := (Finset.mem_filter.mp hr₀).1
  have hr₀_range := (Finset.mem_filter.mp hr₀).2
  have hR_lo : (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * a) / 2 < (R : ℝ) := by
    have h1 := (hD'_bounds r₀ hr₀_D').1
    have h2 : (r₀ : ℝ) < 2 * (R : ℝ) := by exact_mod_cast hr₀_range.2
    linarith only [h1, h2]
  have hR_hi : (R : ℝ) ≤ (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b) := by
    have h1 : (R : ℝ) ≤ (r₀ : ℝ) := Nat.cast_le.mpr hr₀_range.1
    exact h1.trans (hD'_bounds r₀ hr₀_D').2
  have hsub : Dk ⊆ Finset.Ico R (2 * R) := fun r hr =>
    Finset.mem_Ico.mpr (Finset.mem_filter.mp hr).2
  have hB_bound : ∀ v₁ ∈ P, ∀ v₂ ∈ P, v₁ ≠ v₂ →
      ‖∑ r ∈ Finset.Ico R (2 * R),
        e ((h : ℝ) * X * ((v₂ : ℝ) - (v₁ : ℝ)) / ((v₁ : ℝ) * (v₂ : ℝ)) / (r : ℝ))‖ ≤
      C0 * (R : ℝ) * (t : ℝ) ^ (-(1 / (3 * (Q : ℝ)))) :=
    fun v₁ hv₁ v₂ hv₂ hne =>
      b_bound_offdiag q Q hq hQ_def hQ_ge_2q hQ_pos ξ a b Avdc C0 hξ_def hξ_pos ha_def hb_def
        hq_pos hAvdc_pos hC0_def hVDC t R h v₁ v₂ htpos ht1r hR1 hh1 hlamup hh_le X hXlo hXhi
        hR_lo hR_hi (hP_bounds v₁ hv₁).1 (hP_bounds v₁ hv₁).2
        (hP_bounds v₂ hv₂).1 (hP_bounds v₂ hv₂).2 hne
  have hcs := bilinear_cs_Ico Dk P R ((h : ℝ) * X) hsub hR1 (fun p hp => (hP_prime p hp).pos)
    (C0 * (R : ℝ) * (t : ℝ) ^ (-(1 / (3 * (Q : ℝ))))) (by positivity) hB_bound
  have hRP_le : (R : ℝ) * (P.card : ℝ) ≤ (t : ℝ) ^ (1 + 2 * ξ) := by
    calc (R : ℝ) * (P.card : ℝ)
        ≤ (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b) * (t : ℝ) ^ b :=
          mul_le_mul hR_hi hP_card (Nat.cast_nonneg _) (by positivity)
      _ = (t : ℝ) ^ (1 + 2 * ξ) := by
          rw [← Real.rpow_add htpos]; congr 1
          have h1 : ((2 * q - 1 : ℕ) : ℝ) = (2 * q : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; rfl
          rw [h1]; simp only [hb_def]; field_simp; ring
  have hdiag_le : (R : ℝ) ^ 2 * (P.card : ℝ) ≤ ((t : ℝ) ^ (1 - 1 / (8 * (q : ℝ)) + 3 * ξ)) ^ 2 := by
    have h1 : (R : ℝ) ^ 2 * (P.card : ℝ) ≤ (t : ℝ) ^ (2 - 1 / (4 * (q : ℝ)) + 6 * ξ) := by
      calc (R : ℝ) ^ 2 * (P.card : ℝ)
          = ((R : ℝ) * (P.card : ℝ)) * (R : ℝ) := by ring
        _ ≤ (t : ℝ) ^ (1 + 2 * ξ) * (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b) :=
            mul_le_mul hRP_le hR_hi (Nat.cast_nonneg _) (by positivity)
        _ = (t : ℝ) ^ ((1 + 2 * ξ) + ((2 * q - 1 : ℕ) : ℝ) * b) := (Real.rpow_add htpos _ _).symm
        _ ≤ (t : ℝ) ^ (2 - 1 / (4 * (q : ℝ)) + 6 * ξ) := by
            apply Real.rpow_le_rpow_of_exponent_le ht1r
            have h1' : ((2 * q - 1 : ℕ) : ℝ) * b = 1 + 2 * ξ - b := by
              have hsub' : ((2 * q - 1 : ℕ) : ℝ) = (2 * q : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega)]; push_cast; rfl
              rw [hsub']; simp only [hb_def]; field_simp
            have hb_ge : 1 / (4 * (q : ℝ)) ≤ b := by
              simp only [hb_def]
              calc 1 / (4 * (q : ℝ)) = (1 / 2) / (2 * (q : ℝ)) := by ring
                _ ≤ (1 + 2 * ξ) / (2 * (q : ℝ)) :=
                    div_le_div_of_nonneg_right (by linarith only [hξ_pos]) (by positivity)
            linarith only [h1', hb_ge, hξ_pos]
    calc _ ≤ (t : ℝ) ^ (2 - 1 / (4 * (q : ℝ)) + 6 * ξ) := h1
      _ = ((t : ℝ) ^ (1 - 1 / (8 * (q : ℝ)) + 3 * ξ)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]; congr 1; push_cast; ring
  have hoff_le : (R : ℝ) ^ 2 * ((P.card : ℝ) ^ 2 * ((C0 * (R : ℝ) * (t : ℝ) ^ (-(1 / (3 * (Q : ℝ))))) / (R : ℝ))) ≤
      (Real.sqrt C0 * (t : ℝ) ^ (1 - 1 / (12 * (Q : ℝ)))) ^ 2 := by
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
    rw [show C0 * (R : ℝ) * (t : ℝ) ^ (-(1 / (3 * (Q : ℝ)))) / (R : ℝ) =
          C0 * (t : ℝ) ^ (-(1 / (3 * (Q : ℝ)))) by field_simp [hRpos.ne'],
        show (R : ℝ) ^ 2 * ((P.card : ℝ) ^ 2 * (C0 * (t : ℝ) ^ (-(1 / (3 * (Q : ℝ)))))) =
          C0 * ((R : ℝ) * (P.card : ℝ)) ^ 2 * (t : ℝ) ^ (-(1 / (3 * (Q : ℝ)))) by ring]
    rw [mul_pow (Real.sqrt C0), Real.sq_sqrt hC0_pos.le,
        ← Real.rpow_natCast ((t : ℝ) ^ (1 - 1 / (12 * (Q : ℝ)))),
        ← Real.rpow_mul htpos.le]
    calc C0 * ((R : ℝ) * (P.card : ℝ)) ^ 2 * (t : ℝ) ^ (-(1 / (3 * (Q : ℝ))))
        ≤ C0 * ((t : ℝ) ^ (1 + 2 * ξ)) ^ 2 * (t : ℝ) ^ (-(1 / (3 * (Q : ℝ)))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRP_le 2) hC0_pos.le)
            (by positivity)
      _ = C0 * (t : ℝ) ^ (2 + 4 * ξ - 1 / (3 * (Q : ℝ))) := by
          rw [mul_assoc, ← Real.rpow_natCast ((t : ℝ) ^ (1 + 2 * ξ)),
              ← Real.rpow_mul htpos.le, ← Real.rpow_add htpos]
          congr 2; push_cast; ring
      _ ≤ C0 * (t : ℝ) ^ ((1 - 1 / (12 * (Q : ℝ))) * (2 : ℕ)) := by
          apply mul_le_mul_of_nonneg_left _ hC0_pos.le
          apply Real.rpow_le_rpow_of_exponent_le ht1r
          push_cast
          have h1 : 4 * ξ = 4 / (100 * (Q : ℝ)) := by simp only [hξ_def]; ring
          have h2 : 1 / (3 * (Q : ℝ)) - 1 / (6 * (Q : ℝ)) = 1 / (6 * (Q : ℝ)) := by
            field_simp; ring
          have h3 : 4 / (100 * (Q : ℝ)) ≤ 1 / (6 * (Q : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hQ_pos]
          have h4 : (1 - 1 / (12 * (Q : ℝ))) * 2 = 2 - 1 / (6 * (Q : ℝ)) := by ring
          linarith only [h1, h2, h3, h4]
  have hsq_final : ‖∑ r ∈ Dk, ∑ v ∈ P, e ((h : ℝ) * X / ((r : ℝ) * (v : ℝ)))‖ ^ 2 ≤
      ((t : ℝ) ^ (1 - 1 / (8 * (q : ℝ)) + 3 * ξ) +
        Real.sqrt C0 * (t : ℝ) ^ (1 - 1 / (12 * (Q : ℝ)))) ^ 2 := by
    set u1 : ℝ := (t : ℝ) ^ (1 - 1 / (8 * (q : ℝ)) + 3 * ξ)
    set u2 : ℝ := Real.sqrt C0 * (t : ℝ) ^ (1 - 1 / (12 * (Q : ℝ)))
    have hu1 : 0 ≤ u1 := by positivity
    have hu2 : 0 ≤ u2 := by positivity
    calc ‖∑ r ∈ Dk, ∑ v ∈ P, e ((h : ℝ) * X / ((r : ℝ) * (v : ℝ)))‖ ^ 2
        ≤ (R : ℝ) ^ 2 * ((P.card : ℝ) + (P.card : ℝ) ^ 2 *
            ((C0 * (R : ℝ) * (t : ℝ) ^ (-(1 / (3 * (Q : ℝ))))) / (R : ℝ))) := hcs
      _ = (R : ℝ) ^ 2 * (P.card : ℝ) +
          (R : ℝ) ^ 2 * ((P.card : ℝ) ^ 2 * ((C0 * (R : ℝ) * (t : ℝ) ^ (-(1 / (3 * (Q : ℝ))))) / (R : ℝ))) := by ring
      _ ≤ u1 ^ 2 + u2 ^ 2 := add_le_add hdiag_le hoff_le
      _ ≤ (u1 + u2) ^ 2 := by rw [add_sq]; linarith only [mul_nonneg hu1 hu2]
  have := Real.sqrt_le_sqrt hsq_final
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at this

/-- Main theorem `H2`: linear lower bound on `f(n, t)` for `t^(q-1) ≤ n ≤ t^q`, `q ≥ 3`. -/
lemma err_bound_layer (q Q _J : ℕ) (hq : 3 ≤ q) (hQ_def : Q = 2 ^ q - 2)
    (hQ_ge_2q : 2 * q ≤ Q) (hQ_ge6 : 6 ≤ Q) (hQ_pos : (0 : ℝ) < (Q : ℝ))
    (ξ a b c₁ Avdc : ℝ) (hξ_def : ξ = 1 / (100 * (Q : ℝ))) (hξ_pos : 0 < ξ) (hξ_small : ξ ≤ 1 / 600)
    (ha_def : a = (1 + ξ) / (2 * (q : ℝ))) (hb_def : b = (1 + 2 * ξ) / (2 * (q : ℝ)))
    (hq_pos : (0 : ℝ) < (q : ℝ)) (ha_pos : 0 < a) (hab : a < b) (hb_lt1 : b < 1)
    (hc₁_pos : 0 < c₁) (hAvdc_pos : 0 < Avdc)
    (hVDC : ∀ (R : ℕ) (c : ℝ), 1 ≤ R → c ≠ 0 →
      let lam : ℝ := (q ! : ℝ) * |c| / ((2 * R : ℝ) ^ (q + 1))
      ‖∑ r ∈ Finset.Ico R (2 * R), e (c / (r : ℝ))‖ ≤
        Avdc * ((R : ℝ) * lam ^ (1 / ((2 ^ q - 2 : ℕ) : ℝ)) +
             (R : ℝ) ^ (1 - 1 / ((2 ^ (q - 2) : ℕ) : ℝ)) * lam ^ (-(1 / ((2 ^ q - 2 : ℕ) : ℝ)))))
    (hev_t2 : ∀ᶠ t : ℕ in atTop, 2 ≤ t)
    (hev_ta : ∀ᶠ t : ℕ in atTop, (2 : ℝ) ≤ (t : ℝ) ^ a)
    (hev_δ : ∀ᶠ t : ℕ in atTop, (t : ℝ) ^ (-4 * ξ) < 1 / 4) :
    ∀ᶠ t : ℕ in atTop, ∀ X : ℝ,
      (t : ℝ) ^ (q - 1) ≤ X → X ≤ 2 * (t : ℝ) ^ q →
      |∑ d ∈ ((Finset.Ioc ⌊(t : ℝ) ^ a⌋₊ ⌊(t : ℝ) ^ b⌋₊).filter Nat.Prime |>.powersetCard (2 * q)).image (fun S => ∏ p ∈ S, p),
        ψ (X / (d : ℝ))| ≤ (c₁ / 4) * (t : ℝ) := by
  -- Compute the constant factor for the off-diagonal saving t^(-1/(3Q))
  set C0 : ℝ := Avdc * (1 + (2 : ℝ) ^ (1 / ((2 ^ (q - 2) : ℕ) : ℝ)) *
    ((q ! : ℝ) / (2 : ℝ) ^ (q + 1)) ^ (-(1 / (Q : ℝ)))) with hC0_def
  have hC0_pos : 0 < C0 := by positivity
  -- Choose t large enough that EVERY power-saving term beats c₁ / 20
  have hev_pow1 : ∀ᶠ t : ℕ in atTop, (3 / 2 : ℝ) * (t : ℝ) ^ (-2 * ξ) ≤ c₁ / 12 := by
    have htend : Tendsto (fun t : ℕ => (t : ℝ) ^ (2 * ξ)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually (eventually_ge_atTop (18 / c₁)), eventually_ge_atTop 1] with t ht ht1
    have htpos : (0 : ℝ) < (t : ℝ) := by positivity
    rw [show (-2 * ξ : ℝ) = -(2 * ξ) by ring, Real.rpow_neg htpos.le]
    have : (t : ℝ) ^ (2 * ξ) ≥ 18 / c₁ := ht
    have hpos : 0 < (t : ℝ) ^ (2 * ξ) := by positivity
    rw [mul_comm, ← div_eq_inv_mul, div_le_div_iff₀ hpos (by norm_num)]
    have := mul_le_mul_of_nonneg_left this hc₁_pos.le
    have hcancel : c₁ * (18 / c₁) = 18 := by field_simp [hc₁_pos.ne']
    linarith
  have hev_pow3 : ∀ᶠ t : ℕ in atTop,
      (2 * Real.log (t : ℝ) + 4) * (2 * Real.log (t : ℝ) + 4) *
        ((t : ℝ) ^ (2 * ξ - a) + (t : ℝ) ^ (-(1 / (8 * (q : ℝ))) + 3 * ξ) +
          Real.sqrt C0 * (t : ℝ) ^ (-(1 / (12 * (Q : ℝ))))) ≤
      (q : ℝ) * c₁ / 6 := by
    have hQ2q : 2 * (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge_2q
    have hξ_q : ξ ≤ 1 / (200 * (q : ℝ)) := by
      simp only [hξ_def]; apply one_div_le_one_div_of_le (by positivity); linarith
    have hneg1 : 0 < 1 / (8 * (q : ℝ)) - 3 * ξ := by
      have h3ξ : 3 * ξ ≤ 3 / (200 * (q : ℝ)) := by
        calc 3 * ξ ≤ 3 * (1 / (200 * (q : ℝ))) := by gcongr
          _ = 3 / (200 * (q : ℝ)) := by ring
      have hdiff : 1 / (8 * (q : ℝ)) - 3 / (200 * (q : ℝ)) = 22 / (200 * (q : ℝ)) := by
        field_simp; ring
      have hpos22 : 0 < 22 / (200 * (q : ℝ)) := by positivity
      linarith
    have hneg0 : 0 < a - 2 * ξ := by
      simp only [ha_def]
      have h4ξ : 4 * (q : ℝ) * ξ ≤ 1 / 50 := by
        calc 4 * (q : ℝ) * ξ ≤ 4 * (q : ℝ) * (1 / (200 * (q : ℝ))) := by gcongr
          _ = 1 / 50 := by field_simp; norm_num
      have heq : (1 + ξ) / (2 * (q : ℝ)) - 2 * ξ = (1 + ξ - 4 * (q : ℝ) * ξ) / (2 * (q : ℝ)) := by
        field_simp; ring
      rw [heq]
      exact div_pos (by linarith) (by positivity)
    exact eventually_three_rpow_bound q Q ξ a c₁ C0 hq_pos hQ_pos hc₁_pos hC0_pos hneg0 hneg1
  have hev_lam_up : ∀ᶠ t : ℕ in atTop,
      ((q ! : ℝ) * 4 * (t : ℝ) ^ (8 * ξ - 1 / 2)) ≤ (t : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have htend : Tendsto (fun t : ℕ => (t : ℝ) ^ (1 / 6 - 8 * ξ)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < 1 / 6 - 8 * ξ)).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually (eventually_ge_atTop ((q ! : ℝ) * 4)), eventually_ge_atTop 1] with t ht ht1
    have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hsum_exp : (1 / 6 - 8 * ξ) + (8 * ξ - 1 / 2) = -(1 / 3 : ℝ) := by ring
    calc (q ! : ℝ) * 4 * (t : ℝ) ^ (8 * ξ - 1 / 2)
        ≤ (t : ℝ) ^ (1 / 6 - 8 * ξ) * (t : ℝ) ^ (8 * ξ - 1 / 2) :=
          mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg htpos.le _)
      _ = (t : ℝ) ^ ((1 / 6 - 8 * ξ) + (8 * ξ - 1 / 2)) := (Real.rpow_add htpos _ _).symm
      _ = (t : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [hsum_exp]
  have hev_log_H : ∀ᶠ t : ℕ in atTop, (⌈(t : ℝ) ^ (8 * ξ)⌉₊ : ℝ) ≤ 2 * (t : ℝ) ^ (8 * ξ) := by
    have htend : Tendsto (fun t : ℕ => (t : ℝ) ^ (8 * ξ)) atTop atTop :=
      (tendsto_rpow_atTop (mul_pos (by norm_num) hξ_pos)).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually (eventually_ge_atTop 1)] with t ht
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ (t : ℝ) ^ (8 * ξ))
    linarith
  have hev_rmin : ∀ᶠ t : ℕ in atTop, (2 : ℝ) ≤ (t : ℝ) ^ ((2 * q - 1 : ℕ) * a) := by
    have hpos_e : 0 < ((2 * q - 1 : ℕ) : ℝ) * a :=
      mul_pos (by exact_mod_cast (by omega : 0 < 2 * q - 1)) ha_pos
    have htend : Tendsto (fun t : ℕ => (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * a)) atTop atTop :=
      (tendsto_rpow_atTop hpos_e).comp tendsto_natCast_atTop_atTop
    exact htend.eventually (eventually_ge_atTop 2)
  filter_upwards [hev_t2, hev_ta, hev_δ, hev_pow1, hev_pow3,
    hev_lam_up, hev_log_H, hev_rmin]
    with t ht hta hδ1 hpw1 hpw3 hlamup hHle hrmin X hXlo hXhi
  set P := (Finset.Ioc ⌊(t : ℝ) ^ a⌋₊ ⌊(t : ℝ) ^ b⌋₊).filter Nat.Prime
  set D := (P.powersetCard (2 * q)).image (fun S => ∏ p ∈ S, p)
  set D' := (P.powersetCard (2 * q - 1)).image (fun S => ∏ p ∈ S, p)
  set δ : ℝ := (t : ℝ) ^ (-4 * ξ)
  set H : ℕ := ⌈(t : ℝ) ^ (8 * ξ)⌉₊
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht1r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
  have hδpos : 0 < δ := by positivity
  have hH_ge : (δ ^ 2)⁻¹ ≤ (H : ℝ) := by
    have : (δ ^ 2)⁻¹ = (t : ℝ) ^ (8 * ξ) := by
      simp only [δ, ← Real.rpow_natCast, ← Real.rpow_mul htpos.le]
      rw [← Real.rpow_neg htpos.le]; congr 1; push_cast; ring
    rw [this]; exact Nat.le_ceil _
  have hH_le_2 : (H : ℝ) ≤ 2 * (t : ℝ) ^ (8 * ξ) := hHle
  -- Apply sawtooth Fourier bound
  have hfour := abs_sum_psi_le_fourier D X δ H hδpos hδ1 hH_ge
  -- Size bounds on P, D, D'
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hP_bounds : ∀ p ∈ P, (t : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) ≤ (t : ℝ) ^ b := by
    intro p hp
    have hm := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    constructor
    · have h1 := Nat.lt_floor_add_one ((t : ℝ) ^ a)
      have h2 : (⌊(t : ℝ) ^ a⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hm.1
      linarith
    · exact (by exact_mod_cast hm.2 : (p : ℝ) ≤ (⌊(t : ℝ) ^ b⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  have hP_card : (P.card : ℝ) ≤ (t : ℝ) ^ b := by
    have hsub : P ⊆ Finset.Icc 1 ⌊(t : ℝ) ^ b⌋₊ := fun p hp =>
      Finset.mem_Icc.mpr ⟨(hP_prime p hp).pos, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩
    calc (P.card : ℝ) ≤ ((Finset.Icc 1 ⌊(t : ℝ) ^ b⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊(t : ℝ) ^ b⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
      _ ≤ (t : ℝ) ^ b := Nat.floor_le (by positivity)
  have hD_card : (D.card : ℝ) ≤ (t : ℝ) ^ (1 + 2 * ξ) := by
    have hsub : D ⊆ Finset.Icc 1 ⌊(t : ℝ) ^ (1 + 2 * ξ)⌋₊ := by
      intro d hd
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hSP, hScard⟩ := Finset.mem_powersetCard.mp hS
      refine Finset.mem_Icc.mpr ⟨Finset.prod_pos fun p hp => (hP_prime p (hSP hp)).pos, ?_⟩
      rw [Nat.le_floor_iff (by positivity), Nat.cast_prod]
      calc ∏ p ∈ S, (p : ℝ) ≤ ∏ _p ∈ S, (t : ℝ) ^ b :=
            Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => (hP_bounds p (hSP hp)).2)
        _ = ((t : ℝ) ^ b) ^ (2 * q) := by rw [Finset.prod_const, hScard]
        _ = (t : ℝ) ^ (1 + 2 * ξ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]
            congr 1; simp only [hb_def]; push_cast; field_simp
    calc (D.card : ℝ) ≤ ((Finset.Icc 1 ⌊(t : ℝ) ^ (1 + 2 * ξ)⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (⌊(t : ℝ) ^ (1 + 2 * ξ)⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
      _ ≤ (t : ℝ) ^ (1 + 2 * ξ) := Nat.floor_le (by positivity)
  have hD'_bounds : ∀ r ∈ D',
      (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * a) < (r : ℝ) ∧
      (r : ℝ) ≤ (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b) := by
    intro r hr
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hSP, hScard⟩ := Finset.mem_powersetCard.mp hS
    rw [Nat.cast_prod]
    constructor
    · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      calc (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * a)
          = ∏ _p ∈ S, (t : ℝ) ^ a := by
            rw [Finset.prod_const, hScard, ← Real.rpow_natCast, ← Real.rpow_mul htpos.le]; congr 1; ring
        _ < ∏ p ∈ S, (p : ℝ) :=
            Finset.prod_lt_prod_of_nonempty (fun _ _ => by positivity)
              (fun p hp => (hP_bounds p (hSP hp)).1) hne
    · calc ∏ p ∈ S, (p : ℝ) ≤ ∏ _p ∈ S, (t : ℝ) ^ b :=
            Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => (hP_bounds p (hSP hp)).2)
        _ = (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b) := by
            rw [Finset.prod_const, hScard, ← Real.rpow_natCast, ← Real.rpow_mul htpos.le]; congr 1; ring
  have hD'_card : (D'.card : ℝ) ≤ (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b) := by
    have hsub : D' ⊆ Finset.Icc 1 ⌊(t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b)⌋₊ := fun r hr =>
      Finset.mem_Icc.mpr ⟨by have := (hD'_bounds r hr).1; exact_mod_cast (by linarith [show (0 : ℝ) < (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * a) by positivity] : (0 : ℝ) < r),
        (Nat.le_floor_iff (by positivity)).mpr (hD'_bounds r hr).2⟩
    calc (D'.card : ℝ) ≤ ((Finset.Icc 1 ⌊(t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b)⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (⌊(t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b)⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
      _ ≤ (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b) := Nat.floor_le (by positivity)
  -- Term 1: (3/2) * δ * |D| ≤ (c₁ / 12) * t
  have hterm_saw : (3 / 2 : ℝ) * δ * (D.card : ℝ) ≤ (c₁ / 12) * (t : ℝ) := by
    calc (3 / 2 : ℝ) * δ * (D.card : ℝ)
        ≤ (3 / 2 : ℝ) * (t : ℝ) ^ (-4 * ξ) * (t : ℝ) ^ (1 + 2 * ξ) := by gcongr
      _ = ((3 / 2 : ℝ) * (t : ℝ) ^ (-2 * ξ)) * (t : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add htpos,
              show (-4 * ξ + (1 + 2 * ξ) : ℝ) = (-2 * ξ) + 1 by ring,
              Real.rpow_add_one htpos.ne', mul_assoc]
      _ ≤ (c₁ / 12) * (t : ℝ) := mul_le_mul_of_nonneg_right hpw1 htpos.le
  -- Term 2: bound ‖∑_{d ∈ D} e(h * X / d)‖ uniformly for 1 ≤ h ≤ H!
  have hexp_sum_bd : ∀ h ∈ Finset.Icc 1 H,
      ‖∑ d ∈ D, e ((h : ℝ) * X / (d : ℝ))‖ ≤ (c₁ / 12) * (t : ℝ) / (2 * Real.log (t : ℝ) + 4) := by
    intro h hh
    obtain ⟨hh1, hhH⟩ := Finset.mem_Icc.mp hh
    have hhpos : (0 : ℝ) < (h : ℝ) := by positivity
    have hh_le : (h : ℝ) ≤ 2 * (t : ℝ) ^ (8 * ξ) := (Nat.cast_le.mpr hhH).trans hH_le_2
    -- Step A: reduce to bilinear sum over D' × P
    have hgcd := sum_D_eq_bilinear q (by omega) P D D' ((h : ℝ) * X) hP_prime rfl rfl
    have hgcd_card : ((D'.filter (fun _ => True)).sum (fun r => (P.filter (· ∣ r)).card) : ℝ) ≤
        (t : ℝ) ^ (1 + 2 * ξ - a) := by
      have hnat_r : (∑ r ∈ D', (P.filter (· ∣ r)).card : ℝ) ≤ (t : ℝ) ^ (1 + 2 * ξ - a) := by
        have hswap : (∑ r ∈ D', (P.filter (· ∣ r)).card : ℝ) = ∑ p ∈ P, ((D'.filter (p ∣ ·)).card : ℝ) := by
          exact_mod_cast (by simp_rw [Finset.card_filter]; exact Finset.sum_comm)
        rw [hswap]
        have hper : ∀ p ∈ P, ((D'.filter (p ∣ ·)).card : ℝ) ≤ (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b - a) := by
          intro p hp
          have hsub : (D'.filter (p ∣ ·)).image (· / p) ⊆
              Finset.Icc 1 ⌊(t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b - a)⌋₊ := by
            intro m hm
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
            obtain ⟨hrD', hpr⟩ := Finset.mem_filter.mp hr
            have hr_gt := (hD'_bounds r hrD').1
            have hr_le := (hD'_bounds r hrD').2
            have hp_gt := (hP_bounds p hp).1
            have hdiv_pos : 1 ≤ r / p := Nat.div_pos (Nat.le_of_dvd (by
              have : (0 : ℝ) < (r : ℝ) := by linarith [show (0 : ℝ) < (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * a) by positivity]
              exact_mod_cast this) hpr) (hP_prime p hp).pos
            refine Finset.mem_Icc.mpr ⟨hdiv_pos, (Nat.le_floor_iff (by positivity)).mpr ?_⟩
            have hmul : ((r / p : ℕ) : ℝ) * (p : ℝ) = (r : ℝ) := by exact_mod_cast Nat.div_mul_cancel hpr
            rw [Real.rpow_sub htpos, le_div_iff₀ (by positivity)]
            calc ((r / p : ℕ) : ℝ) * (t : ℝ) ^ a ≤ ((r / p : ℕ) : ℝ) * (p : ℝ) := by gcongr
              _ = (r : ℝ) := hmul
              _ ≤ (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b) := hr_le
          have hinj : Set.InjOn (· / p) (D'.filter (p ∣ ·) : Set ℕ) := by
            intro r₁ hr₁ r₂ hr₂ heq
            have heq' : r₁ / p = r₂ / p := heq
            rw [← Nat.div_mul_cancel (Finset.mem_filter.mp hr₁).2,
                ← Nat.div_mul_cancel (Finset.mem_filter.mp hr₂).2, heq']
          calc ((D'.filter (p ∣ ·)).card : ℝ)
              = (((D'.filter (p ∣ ·)).image (· / p)).card : ℝ) := by
                exact_mod_cast (Finset.card_image_of_injOn hinj).symm
            _ ≤ ((Finset.Icc 1 ⌊(t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b - a)⌋₊).card : ℝ) := by
                exact_mod_cast Finset.card_le_card hsub
            _ = (⌊(t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b - a)⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
            _ ≤ (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b - a) := Nat.floor_le (by positivity)
        calc ∑ p ∈ P, ((D'.filter (p ∣ ·)).card : ℝ)
            ≤ ∑ _p ∈ P, (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b - a) := Finset.sum_le_sum hper
          _ = (P.card : ℝ) * (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b - a) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (t : ℝ) ^ b * (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b - a) := by gcongr
          _ = (t : ℝ) ^ (1 + 2 * ξ - a) := by
              rw [← Real.rpow_add htpos]; congr 1
              have : b + ((2 * q - 1 : ℕ) : ℝ) * b = (2 * q : ℝ) * b := by
                have h1 : ((2 * q - 1 : ℕ) : ℝ) = (2 * q : ℝ) - 1 := by
                  rw [Nat.cast_sub (by omega)]; push_cast; rfl
                rw [h1]; ring
              have h2 : (2 * q : ℝ) * b = 1 + 2 * ξ := by simp only [hb_def]; field_simp
              linarith
      simpa using hnat_r
    -- Step B: dyadic decomposition of D' into [2^k, 2^(k+1))
    set K : ℕ := Nat.log 2 ⌊(t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b)⌋₊
    have hK_le : ((K + 1 : ℕ) : ℝ) ≤ 2 * Real.log (t : ℝ) + 4 := by
      have hpow : (2 : ℝ) ^ K ≤ (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b) := by
        calc (2 : ℝ) ^ K ≤ (⌊(t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b)⌋₊ : ℝ) := by
              exact_mod_cast Nat.pow_log_le_self 2 (by
                have h1 : (2 : ℝ) ≤ (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b) :=
                  hrmin.trans (Real.rpow_le_rpow_of_exponent_le ht1r (by gcongr))
                have : 2 ≤ ⌊(t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b)⌋₊ :=
                  (Nat.le_floor_iff (by positivity)).mpr h1
                omega)
          _ ≤ (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b) := Nat.floor_le (by positivity)
      have hlog_pow := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Real.log_rpow htpos] at hlog_pow
      have hlog2 : (3 / 5 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hble : (((2 * q - 1 : ℕ) : ℝ) * b) ≤ 6 / 5 := by
        have h1 : ((2 * q - 1 : ℕ) : ℝ) * b ≤ (2 * q : ℝ) * b :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (2 * q) 1) (by linarith)
        have h2 : (2 * q : ℝ) * b = 1 + 2 * ξ := by simp only [hb_def]; field_simp
        linarith
      have hK_bd : (K : ℝ) ≤ 2 * Real.log (t : ℝ) := by
        have hlogt : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg ht1r
        have h1 : (K : ℝ) * (3 / 5) ≤ (K : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg K)
        have h2 : (((2 * q - 1 : ℕ) : ℝ) * b) * Real.log (t : ℝ) ≤ (6 / 5) * Real.log (t : ℝ) :=
          mul_le_mul_of_nonneg_right hble hlogt
        linarith
      push_cast; linarith
    have hdyad_part : ∀ k : ℕ,
        let Dk := D'.filter (fun r => 2 ^ k ≤ r ∧ r < 2 * 2 ^ k)
        Dk.Nonempty →
        ‖∑ r ∈ Dk, ∑ v ∈ P, e ((h : ℝ) * X / ((r : ℝ) * (v : ℝ)))‖ ≤
          (t : ℝ) ^ (1 - 1 / (8 * (q : ℝ)) + 3 * ξ) +
            Real.sqrt C0 * (t : ℝ) ^ (1 - 1 / (12 * (Q : ℝ))) :=
      fun k hne =>
        dyad_part_bound q Q hq hQ_def hQ_ge_2q hQ_pos ξ a b Avdc C0 hξ_def hξ_pos ha_def hb_def
          hq_pos hAvdc_pos hC0_pos hC0_def hVDC t h k htpos ht1r hh1 hlamup hh_le X hXlo hXhi
          P D' hP_prime hP_bounds hP_card hD'_bounds hne
    -- Sum dyadic pieces k = 0..K
    have hbi_eq : ∑ r ∈ D', ∑ v ∈ P, e ((h : ℝ) * X / ((r : ℝ) * (v : ℝ))) =
        ∑ k ∈ Finset.range (K + 1), ∑ r ∈ D'.filter (fun r => 2 ^ k ≤ r ∧ r < 2 * 2 ^ k),
          ∑ v ∈ P, e ((h : ℝ) * X / ((r : ℝ) * (v : ℝ))) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext r; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hr
          have hr_pos : r ≠ 0 := by
            have := (hD'_bounds r hr).1
            have : (0 : ℝ) < (r : ℝ) := by linarith [show (0 : ℝ) < (t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * a) by positivity]
            exact_mod_cast this.ne'
          have hr_le : r ≤ ⌊(t : ℝ) ^ (((2 * q - 1 : ℕ) : ℝ) * b)⌋₊ :=
            (Nat.le_floor_iff (by positivity)).mpr (hD'_bounds r hr).2
          refine ⟨Nat.log 2 r, Nat.lt_succ_of_le (Nat.log_mono_right hr_le), hr,
            Nat.pow_log_le_self 2 hr_pos, ?_⟩
          rw [mul_comm, ← pow_succ]
          exact Nat.lt_pow_succ_log_self (by norm_num) r
        · rintro ⟨_, _, hr, _⟩; exact hr
      · intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro r h1 h2
        have ⟨_, ha1, hb1⟩ := Finset.mem_filter.mp h1
        have ⟨_, ha2, hb2⟩ := Finset.mem_filter.mp h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : 2 * 2 ^ k₁ ≤ 2 ^ k₂ := by
            rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hlt
          omega
        · have : 2 * 2 ^ k₂ ≤ 2 ^ k₁ := by
            rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hgt
          omega
    have hbilin_le : ‖∑ r ∈ D', ∑ v ∈ P, e ((h : ℝ) * X / ((r : ℝ) * (v : ℝ)))‖ ≤
        ((K + 1 : ℕ) : ℝ) * ((t : ℝ) ^ (1 - 1 / (8 * (q : ℝ)) + 3 * ξ) +
          Real.sqrt C0 * (t : ℝ) ^ (1 - 1 / (12 * (Q : ℝ)))) := by
      rw [hbi_eq]
      calc _ ≤ ∑ k ∈ Finset.range (K + 1),
              ‖∑ r ∈ D'.filter (fun r => 2 ^ k ≤ r ∧ r < 2 * 2 ^ k),
                ∑ v ∈ P, e ((h : ℝ) * X / ((r : ℝ) * (v : ℝ)))‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range (K + 1),
              ((t : ℝ) ^ (1 - 1 / (8 * (q : ℝ)) + 3 * ξ) +
                Real.sqrt C0 * (t : ℝ) ^ (1 - 1 / (12 * (Q : ℝ)))) := by
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases hne : (D'.filter (fun r => 2 ^ k ≤ r ∧ r < 2 * 2 ^ k)).Nonempty
            · exact hdyad_part k hne
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; positivity
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    -- Combine gcd error + bilinear bound, divide by 2q
    have hcomb : ‖((2 * q : ℕ) : ℂ) * ∑ d ∈ D, e ((h : ℝ) * X / (d : ℝ))‖ ≤
        (t : ℝ) ^ (1 + 2 * ξ - a) +
        ((K + 1 : ℕ) : ℝ) * ((t : ℝ) ^ (1 - 1 / (8 * (q : ℝ)) + 3 * ξ) +
          Real.sqrt C0 * (t : ℝ) ^ (1 - 1 / (12 * (Q : ℝ)))) := by
      have htri := norm_le_norm_sub_add
        (((2 * q : ℕ) : ℂ) * ∑ d ∈ D, e ((h : ℝ) * X / (d : ℝ)))
        (∑ r ∈ D', ∑ v ∈ P, e ((h : ℝ) * X / ((r : ℝ) * (v : ℝ))))
      exact htri.trans (add_le_add (hgcd.trans hgcd_card) hbilin_le)
    rw [norm_mul, Complex.norm_natCast] at hcomb
    have hlogpos : 0 < 2 * Real.log (t : ℝ) + 4 := by linarith only [Real.log_nonneg ht1r]
    have hlog_ge1 : (1 : ℝ) ≤ 2 * Real.log (t : ℝ) + 4 := by linarith only [Real.log_nonneg ht1r]
    have hK_ge1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + 1)
    have htot_bd : (t : ℝ) ^ (1 + 2 * ξ - a) +
        ((K + 1 : ℕ) : ℝ) * ((t : ℝ) ^ (1 - 1 / (8 * (q : ℝ)) + 3 * ξ) +
          Real.sqrt C0 * (t : ℝ) ^ (1 - 1 / (12 * (Q : ℝ)))) ≤
        ((q : ℝ) * c₁ / 6) * (t : ℝ) / (2 * Real.log (t : ℝ) + 4) := by
      have ht_fac : (t : ℝ) ^ (1 + 2 * ξ - a) +
          (t : ℝ) ^ (1 - 1 / (8 * (q : ℝ)) + 3 * ξ) +
          Real.sqrt C0 * (t : ℝ) ^ (1 - 1 / (12 * (Q : ℝ))) =
          ((t : ℝ) ^ (2 * ξ - a) + (t : ℝ) ^ (-(1 / (8 * (q : ℝ))) + 3 * ξ) +
            Real.sqrt C0 * (t : ℝ) ^ (-(1 / (12 * (Q : ℝ))))) * (t : ℝ) := by
        rw [add_mul, add_mul, mul_assoc]
        congr 1; congr 1
        · rw [show (1 + 2 * ξ - a : ℝ) = (2 * ξ - a) + 1 by ring, Real.rpow_add_one htpos.ne']
        · rw [show (1 - 1 / (8 * (q : ℝ)) + 3 * ξ : ℝ) = (-(1 / (8 * (q : ℝ))) + 3 * ξ) + 1 by ring,
              Real.rpow_add_one htpos.ne']
        · congr 1
          rw [show (1 - 1 / (12 * (Q : ℝ)) : ℝ) = -(1 / (12 * (Q : ℝ))) + 1 by ring,
              Real.rpow_add_one htpos.ne']
      rw [le_div_iff₀ hlogpos]
      calc ((t : ℝ) ^ (1 + 2 * ξ - a) +
            ((K + 1 : ℕ) : ℝ) * ((t : ℝ) ^ (1 - 1 / (8 * (q : ℝ)) + 3 * ξ) +
              Real.sqrt C0 * (t : ℝ) ^ (1 - 1 / (12 * (Q : ℝ))))) * (2 * Real.log (t : ℝ) + 4)
          ≤ (((K + 1 : ℕ) : ℝ) * ((t : ℝ) ^ (1 + 2 * ξ - a) +
              (t : ℝ) ^ (1 - 1 / (8 * (q : ℝ)) + 3 * ξ) +
              Real.sqrt C0 * (t : ℝ) ^ (1 - 1 / (12 * (Q : ℝ))))) * (2 * Real.log (t : ℝ) + 4) := by
            apply mul_le_mul_of_nonneg_right _ hlogpos.le
            have ht0 : 0 ≤ (t : ℝ) ^ (1 + 2 * ξ - a) := by positivity
            have hle1 : (t : ℝ) ^ (1 + 2 * ξ - a) ≤ ((K + 1 : ℕ) : ℝ) * (t : ℝ) ^ (1 + 2 * ξ - a) :=
              le_mul_of_one_le_left ht0 hK_ge1
            calc (t : ℝ) ^ (1 + 2 * ξ - a) +
                  ((K + 1 : ℕ) : ℝ) * ((t : ℝ) ^ (1 - 1 / (8 * (q : ℝ)) + 3 * ξ) +
                    Real.sqrt C0 * (t : ℝ) ^ (1 - 1 / (12 * (Q : ℝ))))
                ≤ ((K + 1 : ℕ) : ℝ) * (t : ℝ) ^ (1 + 2 * ξ - a) +
                  ((K + 1 : ℕ) : ℝ) * ((t : ℝ) ^ (1 - 1 / (8 * (q : ℝ)) + 3 * ξ) +
                    Real.sqrt C0 * (t : ℝ) ^ (1 - 1 / (12 * (Q : ℝ)))) := add_le_add hle1 le_rfl
              _ = ((K + 1 : ℕ) : ℝ) * ((t : ℝ) ^ (1 + 2 * ξ - a) +
                    (t : ℝ) ^ (1 - 1 / (8 * (q : ℝ)) + 3 * ξ) +
                    Real.sqrt C0 * (t : ℝ) ^ (1 - 1 / (12 * (Q : ℝ)))) := by ring
        _ = ((K + 1 : ℕ) : ℝ) * (2 * Real.log (t : ℝ) + 4) *
              ((t : ℝ) ^ (2 * ξ - a) + (t : ℝ) ^ (-(1 / (8 * (q : ℝ))) + 3 * ξ) +
                Real.sqrt C0 * (t : ℝ) ^ (-(1 / (12 * (Q : ℝ))))) * (t : ℝ) := by
            rw [ht_fac]; ring
        _ ≤ (2 * Real.log (t : ℝ) + 4) * (2 * Real.log (t : ℝ) + 4) *
              ((t : ℝ) ^ (2 * ξ - a) + (t : ℝ) ^ (-(1 / (8 * (q : ℝ))) + 3 * ξ) +
                Real.sqrt C0 * (t : ℝ) ^ (-(1 / (12 * (Q : ℝ))))) * (t : ℝ) := by gcongr
        _ ≤ ((q : ℝ) * c₁ / 6) * (t : ℝ) := mul_le_mul_of_nonneg_right hpw3 htpos.le
    rw [show ((2 * q : ℕ) : ℝ) = 2 * (q : ℝ) by push_cast; rfl] at hcomb
    have hdiv_le : ‖∑ d ∈ D, e ((h : ℝ) * X / (d : ℝ))‖ ≤
        (((q : ℝ) * c₁ / 6) * (t : ℝ) / (2 * Real.log (t : ℝ) + 4)) / (2 * (q : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      calc ‖∑ d ∈ D, e ((h : ℝ) * X / (d : ℝ))‖ * (2 * (q : ℝ))
          = 2 * (q : ℝ) * ‖∑ d ∈ D, e ((h : ℝ) * X / (d : ℝ))‖ := mul_comm _ _
        _ ≤ _ := hcomb.trans htot_bd
    calc ‖∑ d ∈ D, e ((h : ℝ) * X / (d : ℝ))‖
        ≤ (((q : ℝ) * c₁ / 6) * (t : ℝ) / (2 * Real.log (t : ℝ) + 4)) / (2 * (q : ℝ)) := hdiv_le
      _ = (c₁ / 12) * (t : ℝ) / (2 * Real.log (t : ℝ) + 4) := by
          rw [div_div, mul_comm (2 * Real.log (t : ℝ) + 4) (2 * (q : ℝ)), ← div_div]
          congr 1
          rw [div_eq_iff (mul_ne_zero (by norm_num) hq_pos.ne')]; ring
  -- Finish harmonic sum ∑_{h=1}^H 1/(π h) ≤ 2 log t + 4!
  have hharm : ∑ h ∈ Finset.Icc 1 H, (1 / (Real.pi * (h : ℝ))) ≤ 2 * Real.log (t : ℝ) + 4 := by
    have h1 : ∑ h ∈ Finset.Icc 1 H, (1 / (Real.pi * (h : ℝ))) ≤ ∑ h ∈ Finset.Icc 1 H, (1 / (h : ℝ)) := by
      refine Finset.sum_le_sum fun h hh => ?_
      have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hh).1
      apply one_div_le_one_div_of_le hhpos
      calc (h : ℝ) = 1 * (h : ℝ) := (one_mul _).symm
        _ ≤ Real.pi * (h : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_three]) (Nat.cast_nonneg h)
    have h2 : ∑ h ∈ Finset.Icc 1 H, (1 / (h : ℝ)) ≤ 1 + Real.log (H : ℝ) :=
      harmonic_sum_le_one_add_log H
    have hlogH : Real.log (H : ℝ) ≤ 2 * Real.log (t : ℝ) + 1 := by
      calc Real.log (H : ℝ) ≤ Real.log (2 * (t : ℝ) ^ (8 * ξ)) :=
            Real.log_le_log (by
              have : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr (by
                intro hz
                have hle0 : (t : ℝ) ^ (8 * ξ) ≤ 0 := Nat.ceil_eq_zero.mp hz
                have hpos0 : (0 : ℝ) < (t : ℝ) ^ (8 * ξ) := by positivity
                linarith only [hle0, hpos0])
              positivity) hH_le_2
        _ = Real.log 2 + 8 * ξ * Real.log (t : ℝ) := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow htpos]
        _ ≤ 2 * Real.log (t : ℝ) + 1 := by
            have hl2 : Real.log 2 ≤ 1 := by
              have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
              linarith only [h]
            have h8 : 8 * ξ ≤ 2 := by linarith only [hξ_small]
            rw [add_comm (2 * Real.log (t : ℝ)) 1]
            exact add_le_add hl2 (mul_le_mul_of_nonneg_right h8 (Real.log_nonneg ht1r))
    linarith only [h1, h2, hlogH]
  have hterm_exp : ∑ h ∈ Finset.Icc 1 H, (1 / (Real.pi * (h : ℝ))) * ‖∑ d ∈ D, e ((h : ℝ) * X / (d : ℝ))‖ ≤
      (c₁ / 12) * (t : ℝ) := by
    have hlogpos : 0 < 2 * Real.log (t : ℝ) + 4 := by linarith only [Real.log_nonneg ht1r]
    calc _ ≤ ∑ h ∈ Finset.Icc 1 H, (1 / (Real.pi * (h : ℝ))) * ((c₁ / 12) * (t : ℝ) / (2 * Real.log (t : ℝ) + 4)) :=
          Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hexp_sum_bd h hh) (by positivity)
      _ = (∑ h ∈ Finset.Icc 1 H, (1 / (Real.pi * (h : ℝ)))) * ((c₁ / 12) * (t : ℝ) / (2 * Real.log (t : ℝ) + 4)) := by
          rw [← Finset.sum_mul]
      _ ≤ (2 * Real.log (t : ℝ) + 4) * ((c₁ / 12) * (t : ℝ) / (2 * Real.log (t : ℝ) + 4)) := by gcongr
      _ = (c₁ / 12) * (t : ℝ) := by field_simp [hlogpos.ne']
  linarith only [hfour, hterm_saw, hterm_exp, mul_pos hc₁_pos htpos]

theorem main_H2 : OMA.R_Erdos461_erdos_461_R1_H1_R1.H2 := by
  intro q hq
  set Q : ℕ := 2 ^ q - 2 with hQ_def
  have hQ_ge_2q : 2 * q ≤ Q := by
    simp only [hQ_def]
    induction q, hq using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ]; omega
  have hQ_ge6 : 6 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  set ξ : ℝ := 1 / (100 * (Q : ℝ)) with hξ_def
  have hξ_pos : 0 < ξ := by positivity
  have hξ_small : ξ ≤ 1 / 600 := by
    simp only [hξ_def]
    apply one_div_le_one_div_of_le (by norm_num)
    have : (6 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge6
    linarith
  set a : ℝ := (1 + ξ) / (2 * (q : ℝ)) with ha_def
  set b : ℝ := (1 + 2 * ξ) / (2 * (q : ℝ)) with hb_def
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have ha_pos : 0 < a := by positivity
  have hab : a < b := by
    simp only [ha_def, hb_def]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hb_lt1 : b < 1 := by
    simp only [hb_def]
    rw [div_lt_one (by positivity)]
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  set J : ℕ := ⌈((q : ℝ) + 1) / a⌉₊ with hJ_def
  have hJ_ge : ((q : ℝ) + 1) / a ≤ (J : ℝ) := Nat.le_ceil _
  set c₀ : ℝ := (b - a) / (2 * b) with hc₀_def
  have hc₀_pos : 0 < c₀ := by positivity
  set c₁ : ℝ := c₀ ^ (2 * q) / (2 * ((2 * q)! : ℝ)) with hc₁_def
  have hc₁_pos : 0 < c₁ := by positivity
  have hch_pos : (0 : ℝ) < (J.choose (2 * q) : ℝ) := by
    have hle : 2 * q ≤ J := by
      have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have h1 : (2 * (q : ℝ)) ≤ ((q : ℝ) + 1) / a := by
        simp only [ha_def]
        rw [le_div_iff₀ (by positivity)]
        have : (2 * q : ℝ) * ((1 + ξ) / (2 * q)) = 1 + ξ := by field_simp
        rw [this]; linarith
      exact_mod_cast h1.trans hJ_ge
    exact_mod_cast Nat.choose_pos hle
  obtain ⟨Avdc, hAvdc_pos, hVDC⟩ := vdc_reciprocal_Ico q hq
  -- Main term constant: c₁ / (2 * J.choose (2 * q))
  refine ⟨c₁ / (2 * (J.choose (2 * q) : ℝ)), by positivity, ?_⟩
  -- Gather all `∀ᶠ t : ℕ in atTop` bounds cleanly!
  have hev_t2 : ∀ᶠ t : ℕ in atTop, 2 ≤ t := eventually_ge_atTop 2
  -- 1. δ = t^(-4ξ) < 1/4, and t^a ≥ 2
  have hev_ta : ∀ᶠ t : ℕ in atTop, (2 : ℝ) ≤ (t : ℝ) ^ a := by
    have htend : Tendsto (fun t : ℕ => (t : ℝ) ^ a) atTop atTop :=
      (tendsto_rpow_atTop ha_pos).comp tendsto_natCast_atTop_atTop
    exact htend.eventually (eventually_ge_atTop 2)
  have hev_δ : ∀ᶠ t : ℕ in atTop, (t : ℝ) ^ (-4 * ξ) < 1 / 4 := by
    have htend : Tendsto (fun t : ℕ => (t : ℝ) ^ (4 * ξ)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually (eventually_gt_atTop 4), eventually_ge_atTop 1] with t ht ht1
    have htpos : (0 : ℝ) < (t : ℝ) := by positivity
    rw [show (-4 * ξ : ℝ) = -(4 * ξ) by ring, Real.rpow_neg htpos.le, one_div]
    exact inv_strictAnti₀ (by norm_num) ht
  -- 2. Main term Mertens bound: ∑_{p ∈ P} log p / p ≥ ((b - a) / 2) * log t
  have hev_mertens : ∀ᶠ t : ℕ in atTop,
      c₁ ≤ ∑ d ∈ ((Finset.Ioc ⌊(t : ℝ) ^ a⌋₊ ⌊(t : ℝ) ^ b⌋₊).filter Nat.Prime |>.powersetCard (2 * q)).image (fun S => ∏ p ∈ S, p),
        (1 / (d : ℝ)) := by
    have hlog_big : ∀ᶠ t : ℕ in atTop,
        ((9 + 2 * Real.log 4 + 2) * 2 / (b - a)) ≤ Real.log (t : ℝ) := by
      have htend : Tendsto (fun t : ℕ => Real.log (t : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      exact htend.eventually (eventually_ge_atTop _)
    have hta_big : ∀ᶠ t : ℕ in atTop, (2 * ((2 * q : ℕ) ^ 2 : ℝ) / c₀) ≤ (t : ℝ) ^ a := by
      have htend : Tendsto (fun t : ℕ => (t : ℝ) ^ a) atTop atTop :=
        (tendsto_rpow_atTop ha_pos).comp tendsto_natCast_atTop_atTop
      exact htend.eventually (eventually_ge_atTop _)
    filter_upwards [hev_t2, hev_ta, hlog_big, hta_big] with t ht hta hlog htab
    set P := (Finset.Ioc ⌊(t : ℝ) ^ a⌋₊ ⌊(t : ℝ) ^ b⌋₊).filter Nat.Prime
    set D := (P.powersetCard (2 * q)).image (fun S => ∏ p ∈ S, p)
    have htpos : (0 : ℝ) < (t : ℝ) := by positivity
    have htb_ge_ta : (t : ℝ) ^ a ≤ (t : ℝ) ^ b :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ t)) hab.le
    set m₁ := ⌊(t : ℝ) ^ a⌋₊
    set m₂ := ⌊(t : ℝ) ^ b⌋₊
    have hm₁_ge1 : 1 ≤ m₁ := Nat.one_le_floor_iff _ |>.mpr (by linarith)
    have hm₁_le : m₁ ≤ m₂ := Nat.floor_mono htb_ge_ta
    have hm₂_ge1 : 1 ≤ m₂ := hm₁_ge1.trans hm₁_le
    have hP_split : ∑ p ∈ P, Real.log p / p =
        (∑ p ∈ (Finset.Iic m₂).filter Nat.Prime, Real.log p / p) -
        (∑ p ∈ (Finset.Iic m₁).filter Nat.Prime, Real.log p / p) := by
      have hunion : (Finset.Iic m₂).filter Nat.Prime =
          (Finset.Iic m₁).filter Nat.Prime ∪ P := by
        ext p; simp only [P, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc, Finset.mem_union]
        constructor
        · rintro ⟨h2, hp⟩; by_cases h1 : p ≤ m₁
          · exact Or.inl ⟨h1, hp⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
        · rintro (⟨h1, hp⟩ | ⟨⟨_, h2⟩, hp⟩) <;> exact ⟨by omega, hp⟩
      have hdisj : Disjoint ((Finset.Iic m₁).filter Nat.Prime) P := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [P, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj]; ring
    have hlog_m₂ : b * Real.log t - 1 ≤ Real.log (m₂ : ℝ) := by
      have hge : (t : ℝ) ^ b / 2 ≤ (m₂ : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((t : ℝ) ^ b)
        have h2 : (2 : ℝ) ≤ (t : ℝ) ^ b := hta.trans htb_ge_ta
        linarith
      calc b * Real.log t - 1
          ≤ b * Real.log t - Real.log 2 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ = Real.log ((t : ℝ) ^ b / 2) := by
            rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow htpos]
        _ ≤ Real.log (m₂ : ℝ) := Real.log_le_log (by positivity) hge
    have hlog_m₁ : Real.log (m₁ : ℝ) ≤ a * Real.log t := by
      have hle : (m₁ : ℝ) ≤ (t : ℝ) ^ a := Nat.floor_le (by positivity)
      calc Real.log (m₁ : ℝ) ≤ Real.log ((t : ℝ) ^ a) := Real.log_le_log (by positivity) hle
        _ = a * Real.log t := Real.log_rpow htpos a
    have hsum_log : ((b - a) / 2) * Real.log t ≤ ∑ p ∈ P, Real.log p / p := by
      rw [hP_split]
      have hlo := mertens_lower m₂ hm₂_ge1
      have hhi := mertens_upper m₁ hm₁_ge1
      have hdiff : (9 + 2 * Real.log 4 + 2) ≤ ((b - a) / 2) * Real.log t := by
        have := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (b - a) / 2)
        have hcancel : (b - a) / 2 * ((9 + 2 * Real.log 4 + 2) * 2 / (b - a)) = 9 + 2 * Real.log 4 + 2 := by
          field_simp [show b - a ≠ 0 by linarith]
        linarith
      linarith
    have hS1_ge : c₀ ≤ ∑ p ∈ P, (1 / (p : ℝ)) := by
      have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
      have hup : ∑ p ∈ P, Real.log p / p ≤ (b * Real.log t) * ∑ p ∈ P, (1 / (p : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hple : (p : ℝ) ≤ (t : ℝ) ^ b :=
          (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ (m₂ : ℝ)).trans
            (Nat.floor_le (by positivity))
        have hlp : Real.log (p : ℝ) ≤ b * Real.log t := by
          calc Real.log (p : ℝ) ≤ Real.log ((t : ℝ) ^ b) :=
                Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos) hple
            _ = b * Real.log t := Real.log_rpow htpos b
        have : Real.log p / p = Real.log p * (1 / p) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hlp (by positivity)
      simp only [hc₀_def]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    -- Now apply Maclaurin lower bound!
    set S₁ := ∑ p ∈ P, (1 / (p : ℝ))
    set S₂ := ∑ p ∈ P, (1 / (p : ℝ)) ^ 2
    have hS2_le : S₂ ≤ (t : ℝ) ^ (-a) * S₁ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpgt : (t : ℝ) ^ a < (p : ℝ) := by
        have h1 := Nat.lt_floor_add_one ((t : ℝ) ^ a)
        have h2 : (m₁ + 1 : ℕ) ≤ p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        have h2r : (m₁ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h2
        linarith
      have hpinv : 1 / (p : ℝ) ≤ (t : ℝ) ^ (-a) := by
        rw [Real.rpow_neg htpos.le, one_div]
        exact inv_anti₀ (by positivity) hpgt.le
      calc (1 / (p : ℝ)) ^ 2 = (1 / (p : ℝ)) * (1 / (p : ℝ)) := sq _
        _ ≤ (t : ℝ) ^ (-a) * (1 / (p : ℝ)) := mul_le_mul_of_nonneg_right hpinv (by positivity)
    have hmac := esym_lower P (fun p => 1 / (p : ℝ)) (fun p _ => by positivity) (2 * q)
    have hD_eq_esym : ∑ d ∈ D, (1 / (d : ℝ)) = esym P (fun p => 1 / (p : ℝ)) (2 * q) := by
      rw [show D = (P.powersetCard (2 * q)).image (fun S => ∏ p ∈ S, p) from rfl,
          Finset.sum_image (prod_primeFactors_eq_self_of_mem_image P (fun p hp => (Finset.mem_filter.mp hp).2) (2 * q))]
      unfold esym
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
    rw [hD_eq_esym]
    have hpow_ge : S₁ ^ (2 * q) / 2 ≤ (((2 * q)! : ℕ) : ℝ) * esym P (fun p => 1 / (p : ℝ)) (2 * q) := by
      have h1 : ((2 * q : ℕ) ^ 2 : ℝ) * S₂ * S₁ ^ (2 * q - 2) ≤ (S₁ / 2) * S₁ ^ (2 * q - 1) := by
        have hS1_ge_c0 : c₀ ≤ S₁ := hS1_ge
        have hcoeff : ((2 * q : ℕ) ^ 2 : ℝ) * (t : ℝ) ^ (-a) ≤ c₀ / 2 := by
          rw [Real.rpow_neg htpos.le]
          have : ((2 * q : ℕ) ^ 2 : ℝ) ≤ (c₀ / 2) * (t : ℝ) ^ a := by
            have := mul_le_mul_of_nonneg_left htab (by positivity : 0 ≤ c₀ / 2)
            have hcancel : c₀ / 2 * (2 * ((2 * q : ℕ) ^ 2 : ℝ) / c₀) = ((2 * q : ℕ) ^ 2 : ℝ) := by
              field_simp [hc₀_pos.ne']
            linarith
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; exact this
        have h2 : ((2 * q : ℕ) ^ 2 : ℝ) * S₂ ≤ (c₀ / 2) * S₁ := by
          calc _ ≤ ((2 * q : ℕ) ^ 2 : ℝ) * ((t : ℝ) ^ (-a) * S₁) := by gcongr
            _ = (((2 * q : ℕ) ^ 2 : ℝ) * (t : ℝ) ^ (-a)) * S₁ := by ring
            _ ≤ (c₀ / 2) * S₁ := by gcongr
        have hpow_eq : S₁ * S₁ ^ (2 * q - 2) = S₁ ^ (2 * q - 1) := by
          rw [← pow_succ', show 2 * q - 2 + 1 = 2 * q - 1 by omega]
        calc ((2 * q : ℕ) ^ 2 : ℝ) * S₂ * S₁ ^ (2 * q - 2)
            ≤ (c₀ / 2) * S₁ * S₁ ^ (2 * q - 2) := by gcongr
          _ = (c₀ / 2) * S₁ ^ (2 * q - 1) := by rw [mul_assoc, hpow_eq]
          _ ≤ (S₁ / 2) * S₁ ^ (2 * q - 1) := by gcongr
      have hpow_eq2 : S₁ * S₁ ^ (2 * q - 1) = S₁ ^ (2 * q) := by
        rw [← pow_succ', show 2 * q - 1 + 1 = 2 * q by omega]
      have hmac' : S₁ ^ (2 * q) - (((2 * q)! : ℕ) : ℝ) * esym P (fun p => 1 / (p : ℝ)) (2 * q) ≤
          ((2 * q : ℕ) ^ 2 : ℝ) * S₂ * S₁ ^ (2 * q - 2) := by
        simpa only [S₁, S₂, Nat.cast_pow, one_div, inv_pow] using hmac
      linarith
    have hc0_pow : c₀ ^ (2 * q) ≤ S₁ ^ (2 * q) := pow_le_pow_left₀ hc₀_pos.le hS1_ge (2 * q)
    simp only [hc₁_def]
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- 3. Error term bound: for all X ∈ [t^(q-1), 2 * t^q], |∑_{d ∈ D} ψ(X/d)| ≤ (c₁ / 4) * t
  have hev_err := err_bound_layer q Q J hq hQ_def hQ_ge_2q hQ_ge6 hQ_pos
    ξ a b c₁ Avdc hξ_def hξ_pos hξ_small ha_def hb_def hq_pos ha_pos hab hb_lt1
    hc₁_pos hAvdc_pos hVDC hev_t2 hev_ta hev_δ
  -- Assemble the final `∀ᶠ t in atTop`!
  filter_upwards [hev_t2, hev_ta, hev_mertens, hev_err] with t ht hta hmert herr n hnlo hnhi
  set P := (Finset.Ioc ⌊(t : ℝ) ^ a⌋₊ ⌊(t : ℝ) ^ b⌋₊).filter Nat.Prime
  set D := (P.powersetCard (2 * q)).image (fun S => ∏ p ∈ S, p)
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hP_lo : ∀ p ∈ P, (t : ℝ) ^ a < (p : ℝ) := by
    intro p hp
    have h1 := Nat.lt_floor_add_one ((t : ℝ) ^ a)
    have h2 : (⌊(t : ℝ) ^ a⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    linarith
  have hP_hi : ∀ p ∈ P, p < t := by
    intro p hp
    have h1 : (p : ℝ) ≤ (t : ℝ) ^ b :=
      (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ (⌊(t : ℝ) ^ b⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have h2 : (t : ℝ) ^ b < (t : ℝ) := by
      calc (t : ℝ) ^ b < (t : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < t)) hb_lt1
        _ = (t : ℝ) := Real.rpow_one _
    exact_mod_cast h1.trans_lt h2
  have hD_gt : ∀ d ∈ D, t < d := by
    intro d hd
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hSP, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hgt_r : (t : ℝ) ^ (1 + ξ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      calc (t : ℝ) ^ (1 + ξ)
          = ∏ _p ∈ S, (t : ℝ) ^ a := by
            rw [Finset.prod_const, hScard, ← Real.rpow_natCast, ← Real.rpow_mul htpos.le]
            congr 1; simp only [ha_def]; push_cast; field_simp
        _ < ∏ p ∈ S, (p : ℝ) :=
            Finset.prod_lt_prod_of_nonempty (fun _ _ => by positivity) (fun p hp => hP_lo p (hSP hp)) hne
    have h1 : (t : ℝ) < (t : ℝ) ^ (1 + ξ) := by
      calc (t : ℝ) = (t : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ < (t : ℝ) ^ (1 + ξ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < t)) (by linarith)
    exact_mod_cast h1.trans hgt_r
  have hcomb := comb_lower_bound_f n t q J P D a ht (by omega) hnhi ha_pos hP_prime hP_lo hP_hi rfl hD_gt hJ_ge
  have hX1_lo : (t : ℝ) ^ (q - 1) ≤ ((n + t : ℕ) : ℝ) := by
    have : t ^ (q - 1) ≤ n + t := hnlo.trans (Nat.le_add_right n t)
    exact_mod_cast this
  have hX1_hi : ((n + t : ℕ) : ℝ) ≤ 2 * (t : ℝ) ^ q := by
    have h1 : n ≤ t ^ q := hnhi
    have h2 : t ≤ t ^ q := by
      calc t = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ q := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast (by omega : n + t ≤ 2 * t ^ q)
  have hX2_lo : (t : ℝ) ^ (q - 1) ≤ (n : ℝ) := by exact_mod_cast hnlo
  have hX2_hi : (n : ℝ) ≤ 2 * (t : ℝ) ^ q := by
    have : n ≤ 2 * t ^ q := by omega
    exact_mod_cast this
  have he1 := herr ((n + t : ℕ) : ℝ) hX1_lo hX1_hi
  have he2 := herr (n : ℝ) hX2_lo hX2_hi
  have hlow : (c₁ / 2) * (t : ℝ) ≤ (J.choose (2 * q) : ℝ) * (Erdos461.f n t : ℝ) := by
    have hm : c₁ * (t : ℝ) ≤ (t : ℝ) * ∑ d ∈ D, (1 / (d : ℝ)) := by
      calc c₁ * (t : ℝ) = (t : ℝ) * c₁ := mul_comm _ _
        _ ≤ (t : ℝ) * ∑ d ∈ D, (1 / (d : ℝ)) := mul_le_mul_of_nonneg_left hmert htpos.le
    linarith only [hcomb, hm, he1, he2]
  calc c₁ / (2 * (J.choose (2 * q) : ℝ)) * (t : ℝ)
      = ((c₁ / 2) * (t : ℝ)) / (J.choose (2 * q) : ℝ) := by ring
    _ ≤ ((J.choose (2 * q) : ℝ) * (Erdos461.f n t : ℝ)) / (J.choose (2 * q) : ℝ) := by gcongr
    _ = (Erdos461.f n t : ℝ) := by field_simp [hch_pos.ne']

end HeliumErdos461H2

theorem OMA.solution : OMA.R_Erdos461_erdos_461_R1_H1_R1.H2 :=
  HeliumErdos461H2.main_H2

