import OMAStatements.S_mo_155778
/- References:
Yıldırım A., Convergence of certain L-series, 2014, https://mathoverflow.net/questions/155778
Pafnuty Chebyshev, prime-counting lower bound, 1852, https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Chebyshev.html
Niels Henrik Abel, summation by parts, 1826, https://kskedlaya.org/18.785/dseries.pdf
René Baire, Baire category theorem, 1899, https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Baire/Basic.html
-/

open Finset Filter Set
open scoped Topology

namespace OMA.Mo155778

noncomputable abbrev primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

theorem primeAt_strictMono : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem primeAt_prime (i : ℕ) : (primeAt i).Prime := Nat.prime_nth_prime i

def signValue (b : Fin 3) : ℝ := if b = 0 then 0 else if b = 1 then 1 else -1

theorem abs_signValue (b : Fin 3) : |signValue b| ≤ 1 := by
  unfold signValue
  split <;> norm_num
  split <;> norm_num

def indexWeight (b : ℕ → Fin 3) (i : ℕ) : ℝ :=
  if i % 2 = 0 then signValue (b (i / 2)) else -signValue (b (i / 2))

@[simp] theorem indexWeight_even (b : ℕ → Fin 3) (j : ℕ) :
    indexWeight b (2*j) = signValue (b j) := by
  simp [indexWeight, show (2*j) / 2 = j by omega]

@[simp] theorem indexWeight_odd (b : ℕ → Fin 3) (j : ℕ) :
    indexWeight b (2*j+1) = -signValue (b j) := by
  simp [indexWeight, show (2*j+1) % 2 = 1 by omega, show (2*j+1) / 2 = j by omega]

theorem abs_indexWeight (b : ℕ → Fin 3) (i : ℕ) : |indexWeight b i| ≤ 1 := by
  unfold indexWeight
  split <;> simpa using abs_signValue (b (i / 2))

noncomputable def primeWeight (b : ℕ → Fin 3) (p : ℕ) : ℝ :=
  if 4 ≤ p then indexWeight b (Nat.count Nat.Prime p - 2) else 0

noncomputable def coeff (b : ℕ → Fin 3) (n : ℕ) : ℝ :=
  n.factorization.prod (fun p e => primeWeight b p ^ e)

theorem coeff_one (b : ℕ → Fin 3) : coeff b 1 = 1 := by
  simp [coeff]

theorem coeff_mul (b : ℕ → Fin 3) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    coeff b (m*n) = coeff b m * coeff b n := by
  unfold coeff
  rw [Nat.factorization_mul hm.ne' hn.ne']
  exact Finsupp.prod_add_index' (fun p => pow_zero (primeWeight b p))
    (fun p => pow_add (primeWeight b p))

theorem coeff_prime (b : ℕ → Fin 3) {p : ℕ} (hp : p.Prime) :
    coeff b p = primeWeight b p := by
  simp [coeff, hp.factorization]

theorem abs_primeWeight (b : ℕ → Fin 3) (p : ℕ) : |primeWeight b p| ≤ 1 := by
  unfold primeWeight
  split
  · exact abs_indexWeight b _
  · norm_num

theorem abs_coeff (b : ℕ → Fin 3) (n : ℕ) : |coeff b n| ≤ 1 := by
  simp only [coeff, Finsupp.prod, abs_prod, abs_pow]
  apply Finset.prod_le_one
  · intro p _
    positivity
  · intro p _
    exact pow_le_one₀ (abs_nonneg _) (abs_primeWeight b _)

theorem primeAt_add_two_ge_four (i : ℕ) : 4 ≤ primeAt (i + 2) := by
  have h : i+2+2 ≤ primeAt (i+2) := Nat.add_two_le_nth_prime (i+2)
  omega

@[simp] theorem primeWeight_primeAt_add_two (b : ℕ → Fin 3) (i : ℕ) :
    primeWeight b (primeAt (i+2)) = indexWeight b i := by
  have hcount : Nat.count Nat.Prime (primeAt (i+2)) = i+2 :=
    primeAt_strictMono.injective (Nat.nth_count (primeAt_prime (i+2)))
  simp [primeWeight, primeAt_add_two_ge_four, hcount]

theorem primeAt_zero : primeAt 0 = 2 := by
  have h : Nat.count Nat.Prime 2 = 0 := by decide
  simpa only [h] using Nat.nth_count (show Nat.Prime 2 by decide)

theorem primeAt_one : primeAt 1 = 3 := by
  have h : Nat.count Nat.Prime 3 = 1 := by decide
  simpa only [h] using Nat.nth_count (show Nat.Prime 3 by decide)

theorem primesLE_as_image (N : ℕ) :
    Nat.primesLE N = (range (Nat.primeCounting N)).image primeAt := by
  ext p
  simp only [Nat.mem_primesLE, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hle, hprime⟩
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hprime⟩
    change Nat.count Nat.Prime p < Nat.count Nat.Prime (N+1)
    have hstep : Nat.count Nat.Prime (p+1) = Nat.count Nat.Prime p + 1 := by
      simp [Nat.count_succ, hprime]
    apply Nat.lt_of_succ_le
    rw [Nat.succ_eq_add_one, ← hstep]
    exact Nat.count_monotone Nat.Prime (show p+1 ≤ N+1 by omega)
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count hi), primeAt_prime i⟩

theorem sum_indexWeight_even (b : ℕ → Fin 3) (n : ℕ) :
    ∑ i ∈ range (2*n), indexWeight b i = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ, ih]
    simp

theorem abs_sum_indexWeight (b : ℕ → Fin 3) (n : ℕ) :
    |∑ i ∈ range n, indexWeight b i| ≤ 1 := by
  by_cases h : n % 2 = 0
  · rw [show n = 2*(n/2) by omega, sum_indexWeight_even]
    norm_num
  · rw [show n = 2*(n/2)+1 by omega, sum_range_succ, sum_indexWeight_even, zero_add]
    exact abs_indexWeight b _

theorem prime_cancellation (b : ℕ → Fin 3) (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, coeff b p| ≤ 1 := by
  rw [primesLE_as_image, sum_image primeAt_strictMono.injective.injOn]
  have h2 : coeff b 2 = 0 := by
    norm_num [coeff_prime b (show Nat.Prime 2 by decide), primeWeight]
  have h3 : coeff b 3 = 0 := by
    norm_num [coeff_prime b (show Nat.Prime 3 by decide), primeWeight]
  have hs (j : ℕ) : (∑ i ∈ range j, coeff b (primeAt i)) =
      ∑ i ∈ range (j-2), indexWeight b i := by
    cases j with
    | zero => simp
    | succ j =>
      cases j with
      | zero => simp [h2]
      | succ j =>
        induction j with
        | zero =>
          norm_num [sum_range_succ, primeAt_zero, primeAt_one, h2, h3]
        | succ j ih =>
          rw [sum_range_succ, ih]
          rw [show j+1+1-2 = j by omega, show j+1+1+1-2 = j+1 by omega,
            coeff_prime b (primeAt_prime (j+2)), primeWeight_primeAt_add_two, sum_range_succ]
  rw [hs]
  exact abs_sum_indexWeight b _

end OMA.Mo155778

open Complex Filter Set Finset MeasureTheory
open scoped Topology Interval

namespace OMA.Mo155778

noncomputable def wave (s : ℂ) (x : ℝ) : ℂ := Complex.exp (-s * (x : ℂ))

theorem norm_wave (s : ℂ) (x : ℝ) : ‖wave s x‖ = Real.exp (-s.re * x) := by
  rw [wave, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.neg_re]

theorem wave_log (s : ℂ) (n : ℕ) (hn : 0 < n) :
    wave s (Real.log n) = (n : ℂ) ^ (-s) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne')]
  simp [wave, Complex.natCast_log, mul_comm]

theorem wave_re (r t x : ℝ) :
    (wave ((r : ℂ) + (t : ℂ) * I) x).re =
      Real.exp (-r*x) * Real.cos (t*x) := by
  simp [wave, Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Real.cos_neg]

theorem wave_deriv (s : ℂ) (x : ℝ) :
    HasDerivAt (wave s) (-s * wave s x) x := by
  have h := ((Complex.hasDerivAt_exp (-s * (x : ℂ))).comp (x : ℂ)
    ((hasDerivAt_id (x : ℂ)).const_mul (-s))).comp_ofReal
  change HasDerivAt (fun y : ℝ => Complex.exp (-s * (y : ℂ))) _ _
  simpa [wave, mul_comm] using h

theorem wave_sub_bound {d : ℝ} {s : ℂ} {u v : ℝ}
    (hd : 0 < d) (hs : d ≤ s.re) (hu : 0 ≤ u) (huv : u ≤ v) :
    ‖wave s u - wave s v‖ ≤
      (‖s‖ / d) * (Real.exp (-d*u) - Real.exp (-d*v)) := by
  let K : ℝ → ℂ := fun x => -s * wave s x
  have hInt : IntervalIntegrable K volume u v := (by unfold K wave; fun_prop : Continuous K).intervalIntegrable _ _
  have hsub : wave s v - wave s u = ∫ x in u..v, K x :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => wave_deriv s x) hInt).symm
  let B : ℝ → ℝ := fun x => ‖s‖ * Real.exp (-d*x)
  have hB : IntervalIntegrable B volume u v := (by unfold B; fun_prop : Continuous B).intervalIntegrable _ _
  have hbound : ‖∫ x in u..v, K x‖ ≤ ∫ x in u..v, B x := by
    apply intervalIntegral.norm_integral_le_of_norm_le huv _ hB
    exact Eventually.of_forall fun x hx => by
      change ‖-s * wave s x‖ ≤ ‖s‖ * Real.exp (-d*x)
      rw [norm_mul, norm_neg, norm_wave]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) (hu.trans hx.1.le)))
        (norm_nonneg _)
  have hder (x : ℝ) : HasDerivAt
      (fun t : ℝ => -(‖s‖ / d) * Real.exp (-d*t)) (B x) x := by
    convert (((Real.hasDerivAt_exp (-d*x)).comp x ((hasDerivAt_id x).const_mul (-d))).const_mul
      (-(‖s‖ / d))) using 1 <;> try rfl
    change ‖s‖ * Real.exp (-d*x) = -(‖s‖/d) * (Real.exp (-d*x) * (-d * 1))
    field_simp
  rw [norm_sub_rev, hsub]
  calc
    _ ≤ ∫ x in u..v, B x := hbound
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x) hB]
      ring

theorem exp_diff_summable {d : ℝ} (hd : 0 < d) {l : ℕ → ℝ} (hl : Monotone l) :
    Summable (fun j : ℕ => Real.exp (-d * l j) - Real.exp (-d * l (j+1))) := by
  have hm : Antitone (fun j : ℕ => Real.exp (-d * l j)) := by
    intro i j hij
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hl hij) (neg_nonpos.mpr hd.le))
  apply summable_of_sum_range_le (c := Real.exp (-d * l 0))
  · exact fun n => sub_nonneg.mpr (hm (Nat.le_succ n))
  · intro n
    rw [Finset.sum_range_sub']
    exact sub_le_self _ (Real.exp_nonneg _)

end OMA.Mo155778

open Complex Filter Set Finset MeasureTheory
open scoped Topology Interval

namespace OMA.Mo155778

noncomputable def term (b : ℕ → Fin 3) (s : ℂ) : ℕ →*₀ ℂ where
  toFun n := LSeries.term (fun j => (coeff b j : ℂ)) s n
  map_one' := by simp [coeff_one, LSeries.term_of_ne_zero]
  map_zero' := LSeries.term_zero _ _
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm, LSeries.term_zero]
    by_cases hn : n = 0
    · simp [hn, LSeries.term_zero]
    simp only [LSeries.term_of_ne_zero (mul_ne_zero hm hn),
      LSeries.term_of_ne_zero hm, LSeries.term_of_ne_zero hn,
      coeff_mul b m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn),
      Complex.ofReal_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, mul_div_mul_comm]

noncomputable def primeLog (i : ℕ) : ℝ := Real.log (primeAt (i+2))

theorem primeLog_nonneg (i : ℕ) : 0 ≤ primeLog i := by
  apply Real.log_nonneg
  exact_mod_cast (show 1 ≤ primeAt (i+2) from (by norm_num : 1 ≤ 4).trans (primeAt_add_two_ge_four i))

theorem primeLog_strictMono : StrictMono primeLog := by
  intro i j hij
  apply Real.log_lt_log _ (by exact_mod_cast primeAt_strictMono (show i+2 < j+2 by omega))
  exact_mod_cast (primeAt_prime (i+2)).pos

noncomputable def primeTerm (b : ℕ → Fin 3) (s : ℂ) (i : ℕ) : ℂ :=
  (indexWeight b i : ℂ) * wave s (primeLog i)

theorem primeTerm_eq (b : ℕ → Fin 3) (s : ℂ) (i : ℕ) :
    primeTerm b s i = term b s (primeAt (i+2)) := by
  have hp := primeAt_prime (i+2)
  change _ = LSeries.term (fun j => (coeff b j : ℂ)) s _
  rw [LSeries.term_of_ne_zero hp.ne_zero, coeff_prime b hp,
    primeWeight_primeAt_add_two, primeTerm, primeLog, wave_log s _ hp.pos,
    Complex.cpow_neg, div_eq_mul_inv]

theorem norm_primeTerm_le {b : ℕ → Fin 3} {s : ℂ} {d : ℝ} (hs : d ≤ s.re) (i : ℕ) :
    ‖primeTerm b s i‖ ≤ Real.exp (-d * primeLog i) := by
  rw [primeTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_wave]
  calc
    _ ≤ 1 * Real.exp (-s.re * primeLog i) :=
      mul_le_mul_of_nonneg_right (abs_indexWeight b i) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [one_mul]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hs) (primeLog_nonneg i))

theorem exp_primeLog_eq (i : ℕ) (d : ℝ) :
    Real.exp (-d * primeLog i) = (primeAt (i+2) : ℝ)^(-d) := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast (primeAt_prime (i+2)).pos), primeLog, mul_comm]

theorem norm_primeTerm_le_half {b : ℕ → Fin 3} {s : ℂ} (hs : 1/2 ≤ s.re) (i : ℕ) :
    ‖primeTerm b s i‖ ≤ 1/2 := by
  have h4 : (4:ℝ) ≤ primeAt (i+2) := by exact_mod_cast primeAt_add_two_ge_four i
  have hpow : (4:ℝ)^(-(1/2):ℝ) = 1/2 := by
    have he : Real.sqrt (4:ℝ) = 2 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, he]
    norm_num
  calc
    _ ≤ (primeAt (i+2) : ℝ)^(-(1/2):ℝ) := by simpa only [exp_primeLog_eq] using norm_primeTerm_le (b := b) hs i
    _ ≤ (4:ℝ)^(-(1/2):ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) h4 (by norm_num)
    _ = _ := hpow

theorem primeTerm_sub_ne_zero {b : ℕ → Fin 3} {s : ℂ} (hs : 1/2 ≤ s.re) (i : ℕ) :
    1 - primeTerm b s i ≠ 0 :=
  Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one (z := -primeTerm b s i)
    (by simpa only [norm_neg] using (norm_primeTerm_le_half (b := b) hs i).trans_lt (by norm_num : (1/2:ℝ)<1)))

noncomputable def logLocal (z : ℂ) : ℂ := -Complex.log (1-z) - z

theorem norm_logLocal {z : ℂ} (hz : ‖z‖ ≤ 1/2) : ‖logLocal z‖ ≤ ‖z‖^2 := by
  have h1 : ‖-z‖ < 1 := by rw [norm_neg]; linarith
  have h2 := Complex.norm_log_one_add_sub_self_le h1
  rw [norm_neg] at h2
  have h3 : (1 - ‖z‖)⁻¹ ≤ 2 := by
    have h : (1/2:ℝ) ≤ 1-‖z‖ := by linarith
    calc
      _ ≤ (1/2:ℝ)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 2 := by norm_num
  have h4 : ‖z‖^2 * (1-‖z‖)⁻¹/2 ≤ ‖z‖^2 := by
    linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖z‖)]
  have he : logLocal z = -(Complex.log (1 + -z) - -z) := by
    rw [logLocal, ← sub_eq_add_neg]
    ring
  rw [he, norm_neg]
  exact h2.trans h4

noncomputable def pairLinear (b : ℕ → Fin 3) (j : ℕ) (s : ℂ) : ℂ :=
  primeTerm b s (2*j) + primeTerm b s (2*j+1)

noncomputable def pairLog (b : ℕ → Fin 3) (j : ℕ) (s : ℂ) : ℂ :=
  pairLinear b j s + logLocal (primeTerm b s (2*j)) + logLocal (primeTerm b s (2*j+1))

theorem pairLog_eq (b : ℕ → Fin 3) (j : ℕ) (s : ℂ) :
    pairLog b j s =
      -Complex.log (1-primeTerm b s (2*j)) - Complex.log (1-primeTerm b s (2*j+1)) := by
  unfold pairLog pairLinear logLocal
  ring

theorem differentiable_primeTerm (b : ℕ → Fin 3) (i : ℕ) :
    Differentiable ℂ (fun s => primeTerm b s i) := by
  unfold primeTerm wave
  fun_prop

theorem differentiableAt_pairLog (b : ℕ → Fin 3) (j : ℕ) {s : ℂ} (hs : 1/2 ≤ s.re) :
    DifferentiableAt ℂ (pairLog b j) s := by
  change DifferentiableAt ℂ (fun z => pairLog b j z) s
  simp_rw [pairLog_eq]
  have h (i : ℕ) : DifferentiableAt ℂ (fun z => Complex.log (1-primeTerm b z i)) s := by
    apply DifferentiableAt.clog
    · exact (show DifferentiableAt ℂ (fun _ : ℂ => (1:ℂ)) s by fun_prop).sub ((differentiable_primeTerm b i) s)
    · exact Complex.mem_slitPlane_of_norm_lt_one (z := -primeTerm b s i) (by
        rw [norm_neg]
        exact (norm_primeTerm_le_half (b := b) hs i).trans_lt (by norm_num))
  exact (h _).neg.sub (h _)

theorem pairLinear_norm_le {s : ℂ} {d B : ℝ} (hd : 0 < d) (hs : d ≤ s.re) (hB : ‖s‖ ≤ B)
    (b : ℕ → Fin 3) (j : ℕ) :
    ‖pairLinear b j s‖ ≤ B/d * (Real.exp (-d*primeLog (2*j)) - Real.exp (-d*primeLog (2*j+1))) := by
  have hdiff := wave_sub_bound hd hs (primeLog_nonneg (2*j))
    (primeLog_strictMono.monotone (Nat.le_succ (2*j)))
  have heq : pairLinear b j s = (signValue (b j) : ℂ) *
      (wave s (primeLog (2*j)) - wave s (primeLog (2*j+1))) := by
    simp [pairLinear, primeTerm, sub_eq_add_neg]
    ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ 1 * ‖wave s (primeLog (2*j)) - wave s (primeLog (2*j+1))‖ :=
      mul_le_mul_of_nonneg_right (abs_signValue _) (norm_nonneg _)
    _ ≤ _ := by
      rw [one_mul]
      exact hdiff.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hB hd.le)
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (primeLog_strictMono.monotone (Nat.le_succ (2*j))) (by linarith)))))

theorem logLocal_norm_le {s : ℂ} {d : ℝ} (hd : 1/2 ≤ d) (hs : d ≤ s.re)
    (b : ℕ → Fin 3) (i : ℕ) :
    ‖logLocal (primeTerm b s i)‖ ≤ (primeAt (i+2) : ℝ)^(-2*d) := by
  have hh := norm_logLocal (norm_primeTerm_le_half (b := b) (hd.trans hs) i)
  have he := norm_primeTerm_le (b := b) hs i
  refine hh.trans ?_
  calc
    _ ≤ Real.exp (-d*primeLog i)^2 := pow_le_pow_left₀ (norm_nonneg _) he 2
    _ = _ := by
      rw [pow_two, ← Real.exp_add, show -2*d = -(2*d) by ring, ← exp_primeLog_eq]
      congr 1
      ring

theorem differentiableAt_extension (b : ℕ → Fin 3) {s : ℂ} (hs : 1/2 < s.re) :
    DifferentiableAt ℂ (fun z => Complex.exp (∑' j, pairLog b j z)) s := by
  apply DifferentiableAt.cexp
  let d := (1/2 + s.re)/2
  let B := ‖s‖ + 1
  let U : Set ℂ := {z | d < z.re} ∩ {z | ‖z‖ < B}
  have hd : 1/2 < d := by dsimp [d]; linarith
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := by
    constructor <;> dsimp [d,B] <;> linarith
  have hb₁ := ((exp_diff_summable (show 0 < d by linarith) primeLog_strictMono.monotone).comp_injective
    (show Function.Injective (fun j : ℕ => 2*j) from by intro i j hij; dsimp at hij; omega)).mul_left (B/d)
  have hb₂ := Real.summable_nat_rpow.mpr (by linarith : -2*d < -1)
  have he := hb₂.comp_injective (show Function.Injective (fun j : ℕ => primeAt (2*j+2)) from
    fun i j hij => by have h := primeAt_strictMono.injective hij; omega)
  have ho := hb₂.comp_injective (show Function.Injective (fun j : ℕ => primeAt (2*j+1+2)) from
    fun i j hij => by have h := primeAt_strictMono.injective hij; omega)
  apply DifferentiableOn.differentiableAt _ (hU.mem_nhds hsU)
  refine Complex.differentiableOn_tsum_of_summable_norm ((hb₁.add he).add ho)
    (fun j z hz => (differentiableAt_pairLog b j (hd.le.trans hz.1.le)).differentiableWithinAt)
    hU (fun j z hz => ?_)
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add
      (pairLinear_norm_le (by linarith) hz.1.le hz.2.le b j)
      (logLocal_norm_le hd.le hz.1.le b _)))
      (logLocal_norm_le hd.le hz.1.le b _))

noncomputable def primeEquiv : ℕ ≃ Nat.Primes :=
  Equiv.ofBijective (fun n => ⟨primeAt n, primeAt_prime n⟩)
    ⟨fun i j h => primeAt_strictMono.injective (congrArg Subtype.val h), fun q => by
      exact ⟨Nat.count Nat.Prime q.val, Subtype.ext (Nat.nth_count q.prop)⟩⟩

theorem small_prime_term (b : ℕ → Fin 3) (s : ℂ) (j : ℕ) (hj : j < 2) :
    term b s (primeAt j) = 0 := by
  have hp := primeAt_prime j
  change LSeries.term (fun i => (coeff b i : ℂ)) s _ = _
  rw [LSeries.term_of_ne_zero hp.ne_zero, coeff_prime b hp, primeWeight]
  have hlt : primeAt j < 4 := by interval_cases j <;> norm_num [primeAt_zero, primeAt_one]
  rw [if_neg (not_le_of_gt hlt)]
  simp

theorem extension_eq (b : ℕ → Fin 3) {s : ℂ} (hs : 1/2 < s.re)
    (hab : Summable (fun n => ‖term b s n‖)) :
    Complex.exp (∑' j, pairLog b j s) = LSeries (fun n => (coeff b n : ℂ)) s := by
  let f : ℕ → ℂ := fun i => 1 - term b s (primeAt i)
  have hf : ∀ i, f i ≠ 0 := by
    intro i
    by_cases hi : i < 2
    · simp [f, small_prime_term b s i hi]
    · have hi' : i-2+2 = i := by omega
      simpa only [f, primeTerm_eq, hi'] using primeTerm_sub_ne_zero (b := b) hs.le (i-2)
  have hfSum : Summable (fun i => Complex.log (f i)) := by
    have h := Complex.summable_log_one_add_of_summable
      (hab.of_norm.comp_injective primeAt_strictMono.injective).neg
    simpa only [f, Function.comp_apply, sub_eq_add_neg] using h
  have hs₂ : Summable (fun i => Complex.log (f (i+2))) :=
    hfSum.comp_injective (fun i j h => Nat.add_right_cancel h)
  have he : Summable (fun i : ℕ => Complex.log (f (2*i+2))) :=
    hs₂.comp_injective (show Function.Injective (fun i : ℕ => 2*i) from
    fun i j h => by dsimp at h; omega)
  have ho : Summable (fun i : ℕ => Complex.log (f (2*i+1+2))) :=
    hs₂.comp_injective (show Function.Injective (fun i : ℕ => 2*i+1) from
    fun i j h => by dsimp at h; omega)
  have hpair : (∑' j, pairLog b j s) = -(∑' i, Complex.log (f i)) := by
    simp_rw [pairLog_eq, primeTerm_eq]
    change (∑' j : ℕ, (-Complex.log (f (2*j+2)) - Complex.log (f (2*j+1+2)))) = _
    calc
      _ = -(∑' i : ℕ, Complex.log (f (i+2))) := by
        rw [he.neg.tsum_sub ho, tsum_neg, sub_eq_add_neg, ← neg_add,
          tsum_even_add_odd (f := fun i => Complex.log (f (i+2))) he ho]
      _ = _ := by
        congr 1
        have h₀ : Complex.log (f 0) = 0 := by
          simp only [f, small_prime_term b s 0 (by decide), sub_zero, Complex.log_one]
        have h₁ : Complex.log (f 1) = 0 := by
          simp only [f, small_prime_term b s 1 (by decide), sub_zero, Complex.log_one]
        simpa only [Finset.sum_range_succ, Finset.sum_range_zero, h₀, h₁, zero_add] using
          hfSum.sum_add_tsum_nat_add 2
  rw [hpair, Complex.exp_neg, Complex.cexp_tsum_eq_tprod hf hfSum]
  have hp := Complex.hasProd_of_hasSum_log hf hfSum.hasSum
  have hp' := hp.inv₀ (Complex.exp_ne_zero _)
  rw [Complex.cexp_tsum_eq_tprod hf hfSum] at hp'
  rw [← hp'.tprod_eq]
  have heuler := EulerProduct.eulerProduct_completely_multiplicative_tprod (f := term b s) hab
  change _ = ∑' n, term b s n
  rw [← heuler]
  exact primeEquiv.tprod_eq (fun p : Nat.Primes => (1-term b s p.val)⁻¹)

theorem continues (b : ℕ → Fin 3) : OMA.S_mo_155778.Continues (coeff b) (1/2) := by
  refine ⟨fun s => Complex.exp (∑' j, pairLog b j s), ?_, ?_⟩
  · intro s hs
    change 1 - (1/2:ℝ) < s.re at hs
    exact (differentiableAt_extension b (by linarith)).differentiableWithinAt
  · intro s hs
    apply extension_eq b (by linarith)
    apply summable_norm_iff.mpr
    exact LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_coeff b n) hs

end OMA.Mo155778

open Complex Filter Set Finset
open scoped Topology

namespace OMA.Mo155778

theorem partialSum_eq_range (a : ℕ → ℝ) (s : ℂ) (n : ℕ) :
    OMA.S_mo_155778.partialSum a s n =
      ∑ j ∈ range n, (a (j+1) : ℂ) / ((j+1 : ℕ) : ℂ)^s := by
  induction n with
  | zero => simp [OMA.S_mo_155778.partialSum]
  | succ n ih =>
    rw [OMA.S_mo_155778.partialSum, Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1),
      sum_range_succ]
    rw [← ih]
    rfl

theorem wave_weighted_sum_le {f : ℕ → ℂ} {M : ℝ}
    (hM : ∀ n, ‖∑ j ∈ range n, f j‖ ≤ M) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖∑ j ∈ range n, wave s (Real.log ((j+1 : ℕ) : ℝ)) * f j‖ ≤ M * (1+‖s‖/s.re) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let l : ℕ → ℝ := fun j => Real.log ((j+1 : ℕ) : ℝ)
  let w : ℕ → ℂ := fun j => wave s (l j)
  let A : ℕ → ℂ := fun k => ∑ j ∈ range k, f j
  have hl0 (j : ℕ) : 0 ≤ l j := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ j+1 by omega)
  have hl : Monotone l := fun i j hij => Real.log_le_log
    (by exact_mod_cast (show 0 < i+1 by omega))
    (by exact_mod_cast (show i+1 ≤ j+1 by omega))
  have hw (j : ℕ) : ‖w j‖ ≤ 1 := by
    change ‖wave s (l j)‖ ≤ 1
    rw [norm_wave, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (hl0 j)
  change ‖∑ j ∈ range n, w j * f j‖ ≤ _
  cases n with
  | zero => simp; positivity
  | succ n =>
    have he := Finset.sum_range_by_parts w f (n+1)
    simp only [smul_eq_mul, Nat.add_one_sub_one] at he
    rw [he]
    change ‖w n * A (n+1) - ∑ j ∈ range n, (w (j+1)-w j) * A (j+1)‖ ≤ _
    have hfirst : ‖w n * A (n+1)‖ ≤ M := by
      rw [norm_mul]
      exact (mul_le_mul (hw n) (hM _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    have hterm (j : ℕ) : ‖(w (j+1)-w j) * A (j+1)‖ ≤
        (‖s‖/s.re*M) * (Real.exp (-s.re*l j) - Real.exp (-s.re*l (j+1))) := by
      rw [norm_mul, norm_sub_rev]
      have hh := wave_sub_bound hs le_rfl (hl0 j) (hl (Nat.le_succ j))
      calc
        _ ≤ (‖s‖/s.re * (Real.exp (-s.re*l j) - Real.exp (-s.re*l (j+1)))) * M :=
          mul_le_mul hh (hM (j+1)) (norm_nonneg _) ((norm_nonneg _).trans hh)
        _ = _ := by ring
    calc
      _ ≤ ‖w n * A (n+1)‖ + ‖∑ j ∈ range n, (w (j+1)-w j) * A (j+1)‖ := norm_sub_le _ _
      _ ≤ M + ∑ j ∈ range n, (‖s‖/s.re*M) *
          (Real.exp (-s.re*l j) - Real.exp (-s.re*l (j+1))) := by
        exact add_le_add hfirst ((norm_sum_le _ _).trans (sum_le_sum fun j _ => hterm j))
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_range_sub']
        have h0 : l 0 = 0 := by norm_num [l]
        rw [h0, mul_zero, Real.exp_zero]
        have hh := mul_le_mul_of_nonneg_left (sub_le_self (1:ℝ) (Real.exp_nonneg (-s.re*l n)))
          (show 0 ≤ ‖s‖/s.re*M by positivity)
        linarith

theorem weighted_partialSum_le {a : ℕ → ℝ} {s₀ s : ℂ} {M : ℝ} (hs : 0 < (s-s₀).re)
    (hM : ∀ n, ‖OMA.S_mo_155778.partialSum a s₀ n‖ ≤ M) (n : ℕ) :
    ‖OMA.S_mo_155778.partialSum a s n‖ ≤ M * (1+‖s-s₀‖/(s-s₀).re) := by
  rw [partialSum_eq_range]
  have hr (j : ℕ) : (a (j+1) : ℂ) / ((j+1 : ℕ) : ℂ)^s =
      wave (s-s₀) (Real.log ((j+1 : ℕ) : ℝ)) *
        ((a (j+1) : ℂ) / ((j+1 : ℕ) : ℂ)^s₀) := by
    have hj : 0 < j+1 := by omega
    have hj' : (((j+1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
    rw [wave_log _ _ hj, div_eq_mul_inv, div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.cpow_neg]
    rw [← mul_assoc, mul_comm (_ ^ _) (a _ : ℂ), mul_assoc, ← Complex.cpow_add _ _ hj']
    congr 2
    ring
  simp_rw [hr]
  exact wave_weighted_sum_le (fun j => by rw [← partialSum_eq_range]; exact hM j) hs n

theorem continuous_coeff (n : ℕ) : Continuous (fun b : ℕ → Fin 3 => coeff b n) := by
  classical
  unfold coeff Finsupp.prod
  apply continuous_finsetProd
  intro p _
  change Continuous (fun b : ℕ → Fin 3 => primeWeight b p ^ n.factorization p)
  apply Continuous.pow
  by_cases hp : 4 ≤ p
  · simp only [primeWeight, if_pos hp]
    let j := Nat.count Nat.Prime p - 2
    have hc : Continuous (fun b : ℕ → Fin 3 => signValue (b (j/2))) :=
      (continuous_of_discreteTopology : Continuous signValue).comp (continuous_apply (j/2))
    change Continuous (fun b : ℕ → Fin 3 => indexWeight b j)
    by_cases hi : j % 2 = 0
    · simpa only [indexWeight, if_pos hi] using hc
    · have he : (fun b : ℕ → Fin 3 => indexWeight b j) =
          (fun x : ℝ => -x) ∘ (fun b : ℕ → Fin 3 => signValue (b (j/2))) := by
        funext b
        simp [indexWeight, hi]
      rw [he]
      exact (show Continuous (fun x : ℝ => -x) by fun_prop).comp hc
  · simp only [primeWeight, if_neg hp]
    exact continuous_const

theorem continuous_partialSum (s : ℂ) (n : ℕ) :
    Continuous (fun b : ℕ → Fin 3 => OMA.S_mo_155778.partialSum (coeff b) s n) := by
  unfold OMA.S_mo_155778.partialSum
  exact continuous_finsetSum _ fun k _ =>
    (Complex.continuous_ofReal.comp (continuous_coeff k)).div_const _

theorem fixed_prefix_bound
    (h : ∀ b : ℕ → Fin 3, ∃ M : ℕ, ∀ n,
      ‖OMA.S_mo_155778.partialSum (coeff b) (13/16 : ℂ) n‖ ≤ M) :
    ∃ (M K : ℕ) (b₀ : ℕ → Fin 3), ∀ (b : ℕ → Fin 3),
      (∀ j < K, b j = b₀ j) → ∀ n, ‖OMA.S_mo_155778.partialSum (coeff b) (13/16 : ℂ) n‖ ≤ M := by
  classical
  let Z (M : ℕ) : Set (ℕ → Fin 3) := ⋂ n : ℕ,
    {b | ‖OMA.S_mo_155778.partialSum (coeff b) (13/16 : ℂ) n‖ ≤ M}
  have hc (M : ℕ) : IsClosed (Z M) :=
    isClosed_iInter fun n => isClosed_le (continuous_partialSum _ n).norm continuous_const
  have hi : ∃ M, (interior (Z M)).Nonempty := by
    by_contra! hh
    have hd (M : ℕ) : Dense ((Z M)ᶜ) := interior_eq_empty_iff_dense_compl.mp (hh M)
    obtain ⟨b, hb⟩ := (dense_iInter_of_isOpen_nat (fun M => (hc M).isOpen_compl) hd).nonempty
    obtain ⟨M, hM⟩ := h b
    exact (Set.mem_iInter.mp hb M) (Set.mem_iInter.mpr hM)
  obtain ⟨M, b₀, hb₀⟩ := hi
  have hprefix : ∃ K : ℕ, ∀ b : ℕ → Fin 3,
      (∀ j < K, b j = b₀ j) → b ∈ interior (Z M) := by
    by_contra! hh
    choose b hEq hBad using hh
    have hlim : Tendsto b atTop (𝓝 b₀) := tendsto_pi_nhds.mpr fun j => by
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [eventually_gt_atTop j] with K hK
      exact (hEq K j hK).symm
    exact (hlim.eventually (isOpen_interior.mem_nhds hb₀)).exists.elim fun k hk => hBad k hk
  obtain ⟨K, hK⟩ := hprefix
  exact ⟨M,K,b₀,fun b hb n => Set.mem_iInter.mp (interior_subset (hK b hb)) n⟩

theorem norm_term_prime_lt_one (b : ℕ → Fin 3) {s : ℂ} (hs : 0 < s.re)
    (p : ℕ) (hp : p.Prime) : ‖term b s p‖ < 1 := by
  change ‖LSeries.term (fun j => (coeff b j : ℂ)) s p‖ < 1
  rw [LSeries.term_of_ne_zero hp.ne_zero, norm_div, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast_cpow_of_pos hp.pos,
    div_lt_one (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _)]
  exact (abs_coeff b p).trans_lt (Real.one_lt_rpow (by exact_mod_cast hp.one_lt) hs)

theorem smooth_norm_summable (b : ℕ → Fin 3) {s : ℂ} (hs : 0 < s.re) (X : ℕ) :
    Summable (fun n : X.smoothNumbers => ‖term b s n.val‖) := by
  exact (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := (term b s).toMonoidHom) (fun {p} hp => norm_term_prime_lt_one b hs p hp) X).1

theorem term_zero_of_not_smooth (b : ℕ → Fin 3) (s : ℂ) {X : ℕ}
    (hX : ∀ p : ℕ, p.Prime → X ≤ p → primeWeight b p = 0)
    (n : ℕ) (hn : n ∉ X.smoothNumbers) : term b s n = 0 := by
  by_cases hn0 : n = 0
  · simp [hn0]
  have hex : ∃ p, p.Prime ∧ p ∣ n ∧ X ≤ p := by
    by_contra! hh
    exact hn (Nat.mem_smoothNumbers'.mpr fun p hp hpdiv => hh p hp hpdiv)
  obtain ⟨p,hp,⟨m, rfl⟩, hm⟩ := hex
  rw [map_mul]
  have hp0 : term b s p = 0 := by
    change LSeries.term (fun j => (coeff b j : ℂ)) s p = _
    simp [LSeries.term_of_ne_zero hp.ne_zero, coeff_prime b hp, hX p hp hm]
  simp [hp0]

theorem finite_prime_support_summable (b : ℕ → Fin 3) {s : ℂ} (hs : 0 < s.re) {X : ℕ}
    (hX : ∀ p : ℕ, p.Prime → X ≤ p → primeWeight b p = 0) :
    Summable (fun n => ‖term b s n‖) := by
  have hsum : Summable (X.smoothNumbers.indicator (fun n => ‖term b s n‖)) :=
    summable_subtype_iff_indicator.mp (smooth_norm_summable b hs X)
  refine hsum.congr (fun n => ?_)
  by_cases hn : n ∈ X.smoothNumbers
  · exact Set.indicator_of_mem hn _
  · rw [Set.indicator_of_notMem hn, term_zero_of_not_smooth b s hX n hn, norm_zero]

theorem norm_LSeries_le_of_partialSum_le {b : ℕ → Fin 3} {s : ℂ}
    (hs : 0 < (s-(13/16 : ℂ)).re) {M : ℝ}
    (hM : ∀ n, ‖OMA.S_mo_155778.partialSum (coeff b) (13/16 : ℂ) n‖ ≤ M)
    (hab : Summable (fun n => ‖term b s n‖)) :
    ‖LSeries (fun n => (coeff b n : ℂ)) s‖ ≤ M*(1+‖s-(13/16 : ℂ)‖/(s-(13/16 : ℂ)).re) := by
  change ‖∑' n, term b s n‖ ≤ _
  have ht := hab.of_norm.hasSum.tendsto_sum_nat
  have hshift : Tendsto (fun n => ∑ j ∈ range (n+1), term b s j) atTop (𝓝 (∑' n, term b s n)) :=
    ht.comp (tendsto_add_atTop_nat 1)
  apply le_of_tendsto hshift.norm
  refine Eventually.of_forall fun n => ?_
  rw [sum_range_succ', map_zero, add_zero]
  have hh (j : ℕ) : term b s (j+1) = (coeff b (j+1) : ℂ) / ((j+1:ℕ):ℂ)^s := by
    change LSeries.term (fun k => (coeff b k : ℂ)) s (j+1) = _
    exact LSeries.term_of_ne_zero (Nat.succ_ne_zero j) _ _
  simp only [hh]
  rw [← partialSum_eq_range]
  exact weighted_partialSum_le hs hM n

end OMA.Mo155778

open Set Finset MeasureTheory
open scoped Interval

namespace OMA.Mo155778

theorem cos_integral_bound {T f : ℝ} (hf : 0 < f) :
    |∫ t in (0 : ℝ)..T, Real.cos (f*t)| ≤ 1/f := by
  have h := intervalIntegral.mul_integral_comp_mul_left (f := Real.cos)
    (a := (0 : ℝ)) (b := T) f
  rw [mul_zero, integral_cos, Real.sin_zero, sub_zero] at h
  rw [show (∫ t in (0 : ℝ)..T, Real.cos (f*t)) = Real.sin (f*T)/f by
      apply (eq_div_iff hf.ne').2
      simp [mul_comm] at h ⊢, abs_div, abs_of_pos hf]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hf.le

theorem abs_pair_integral_lower {X A B u v : ℝ}
    (hX : 2 ≤ X) (hB : 0 < B) (hAB : B ≤ A) (hu : 1/2 ≤ u) (huv : 1/X ≤ v-u) :
    2*X*B ≤ ∫ t in (0 : ℝ)..8*X, |A*Real.cos (u*t) - B*Real.cos (v*t)| := by
  let T := 8*X
  let D : ℝ → ℝ := fun t => A*Real.cos (u*t) - B*Real.cos (v*t)
  have hXpos : 0 < X := by linarith
  have hXA : 0 < A := hB.trans_le hAB
  have huf : 0 < u := by linarith
  have hvu : 0 < v-u := (one_div_pos.mpr hXpos).trans_le huv
  have hvf : 0 < v := by linarith
  have h1X : 1/X ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hX
  have hcos (f : ℝ) (hf : 1/X ≤ f) : |∫ t in (0:ℝ)..T, Real.cos (f*t)| ≤ X := by
    have hfpos := (one_div_pos.mpr hXpos).trans_le hf
    apply (cos_integral_bound (T := T) hfpos).trans
    rw [div_le_iff₀ hfpos]
    exact (div_le_iff₀ hXpos).mp hf |>.trans_eq (mul_comm f X)
  have hU := abs_le.mp (hcos (2*u) (by linarith))
  have hV := abs_le.mp (hcos (2*v) (by linarith))
  have hSum := abs_le.mp (hcos (u+v) (by linarith))
  have hDiff := abs_le.mp (hcos (v-u) huv)
  have hDcont : Continuous D := by unfold D; fun_prop
  have hDabs (t : ℝ) : |D t| ≤ A+B := by
    calc
      _ ≤ |A * Real.cos (u*t)| + |B * Real.cos (v*t)| := abs_sub _ _
      _ ≤ A+B := by
        rw [abs_mul, abs_mul, abs_of_pos hXA, abs_of_pos hB]
        exact add_le_add (mul_le_of_le_one_right hXA.le (Real.abs_cos_le_one _))
          (mul_le_of_le_one_right hB.le (Real.abs_cos_le_one _))
  have hSq :
      (∫ t in (0 : ℝ)..T, D t ^ 2) =
      (A^2 + B^2)/2*T +
        A^2/2 * (∫ t in (0 : ℝ)..T, Real.cos ((2*u)*t)) +
        B^2/2 * (∫ t in (0 : ℝ)..T, Real.cos ((2*v)*t)) -
        A*B * (∫ t in (0 : ℝ)..T, Real.cos ((u+v)*t)) -
        A*B * (∫ t in (0 : ℝ)..T, Real.cos ((v-u)*t)) := by
    let f : ℝ → ℝ := fun t => (A^2 + B^2)/2 +
      A^2/2 * Real.cos ((2*u)*t) + B^2/2 * Real.cos ((2*v)*t) -
      A*B * Real.cos ((u+v)*t) - A*B * Real.cos ((v-u)*t)
    have he (t : ℝ) : D t ^ 2 = f t := by
      have hu' := Real.cos_two_mul (u*t)
      have hv' := Real.cos_two_mul (v*t)
      have hab := Real.cos_add (u*t) (v*t)
      have hba := Real.cos_sub (v*t) (u*t)
      rw [← mul_assoc] at hu' hv'
      rw [← add_mul] at hab
      rw [← sub_mul] at hba
      unfold D f
      rw [hu', hv', hab, hba]
      ring
    simp_rw [he]
    unfold f
    repeat rw [intervalIntegral.integral_sub (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
    repeat rw [intervalIntegral.integral_add (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_comm T]
  have hL : T/4*(A^2+B^2) ≤ ∫ t in (0 : ℝ)..T, D t^2 := by
    rw [hSq]
    have h1 := mul_le_mul_of_nonneg_left hU.1 (show 0 ≤ A^2/2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hV.1 (show 0 ≤ B^2/2 by positivity)
    have h3 := mul_le_mul_of_nonneg_left hSum.2 (mul_nonneg hXA.le hB.le)
    have h4 := mul_le_mul_of_nonneg_left hDiff.2 (mul_nonneg hXA.le hB.le)
    have h5 : 0 ≤ X*(A-B)^2 := by positivity
    have h6 : 0 ≤ X*(A^2+B^2) := by positivity
    dsimp [T] at *
    nlinarith only [h1, h2, h3, h4, h5, h6]
  have hUpper : (∫ t in (0 : ℝ)..T, D t^2) ≤
      (A+B) * (∫ t in (0 : ℝ)..T, |D t|) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by dsimp [T]; positivity)
      ((hDcont.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul hDcont.abs).intervalIntegrable _ _)
    intro t _
    change D t ^ 2 ≤ (A+B) * |D t|
    rw [← sq_abs]
    nlinarith only [mul_le_mul_of_nonneg_right (hDabs t) (abs_nonneg (D t))]
  have hmult : (A+B)*(T/4*B) ≤ (A+B)*(∫ t in (0 : ℝ)..T, |D t|) := by
    have hh := mul_le_mul_of_nonneg_left (mul_nonneg hXA.le (sub_nonneg.mpr hAB))
      (show 0 ≤ T/4 by dsimp [T]; positivity)
    calc
      _ ≤ T/4*(A^2+B^2) := by nlinarith only [hh]
      _ ≤ _ := hL.trans hUpper
  have hfinal := le_of_mul_le_mul_left hmult (add_pos hXA hB)
  change 2*X*B ≤ ∫ t in (0:ℝ)..T, |D t|
  rw [show 2*X*B = T/4*B by dsimp [T]; ring]
  exact hfinal

end OMA.Mo155778

open Complex Filter Set Finset MeasureTheory
open scoped Topology Interval

namespace OMA.Mo155778

noncomputable def evaluationPoint (t : ℝ) : ℂ := (7/8 : ℂ) + (t : ℂ) * I

@[simp] theorem evaluationPoint_re (t : ℝ) : (evaluationPoint t).re = 7/8 := by
  simp [evaluationPoint, Complex.add_re, Complex.mul_re]

noncomputable def pairAmplitude (j : ℕ) (t : ℝ) : ℝ :=
  (wave (evaluationPoint t) (primeLog (2*j)) -
    wave (evaluationPoint t) (primeLog (2*j+1))).re

theorem continuous_pairAmplitude (j : ℕ) : Continuous (pairAmplitude j) := by
  unfold pairAmplitude wave evaluationPoint
  fun_prop

theorem primeLog_gap (i : ℕ) :
    1/(primeAt (i+1+2) : ℝ) ≤ primeLog (i+1) - primeLog i := by
  let u : ℝ := primeAt (i+2)
  let v : ℝ := primeAt (i+1+2)
  have hu : 0 < u := by
    dsimp [u]
    exact_mod_cast (primeAt_prime (i+2)).pos
  have huv : u+1 ≤ v := by
    dsimp [u,v]
    exact_mod_cast (show primeAt (i+2)+1 ≤ primeAt (i+1+2) from
      Nat.succ_le_of_lt (primeAt_strictMono (show i+2 < i+1+2 by omega)))
  have hv : 0 < v := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
  rw [Real.log_div hu.ne' hv.ne'] at h
  have hd : u/v + 1/v ≤ 1 := by rwa [← add_div, div_le_one hv]
  change 1/v ≤ Real.log v - Real.log u
  linarith

theorem primeLog_ge_half (i : ℕ) : 1/2 ≤ primeLog i := by
  have hh : (2:ℝ) ≤ primeAt (i+2) := by exact_mod_cast (primeAt_prime (i+2)).two_le
  exact (by linarith [Real.log_two_gt_d9] : (1/2:ℝ) ≤ Real.log 2).trans
    (Real.log_le_log (by norm_num) hh)

theorem pairAmplitude_integral_lower {X : ℕ} (hX : 2 ≤ X) {j : ℕ}
    (hj : 2*j+1+2 < X.primeCounting) :
    2*(X:ℝ)*(X:ℝ)^(-(7/8):ℝ) ≤ ∫ t in (0 : ℝ)..8*(X:ℝ), |pairAmplitude j t| := by
  let u := primeLog (2*j)
  let v := primeLog (2*j+1)
  have hq : primeAt (2*j+1+2) ≤ X := Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count hj)
  have hq' : (primeAt (2*j+1+2) : ℝ) ≤ X := by exact_mod_cast hq
  have hX' : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hqu : u ≤ v := primeLog_strictMono.monotone (by omega)
  have hqpos : 0 < (primeAt (2*j+1+2) : ℝ) := by exact_mod_cast (primeAt_prime _).pos
  have hgap : 1/(X:ℝ) ≤ v-u :=
    (one_div_le_one_div_of_le hqpos hq').trans (primeLog_gap (2*j))
  have hB : 0 < Real.exp (-(7/8)*v) := Real.exp_pos _
  have hAB : Real.exp (-(7/8)*v) ≤ Real.exp (-(7/8)*u) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hqu (by norm_num))
  have hmass : (X:ℝ)^(-(7/8):ℝ) ≤ Real.exp (-(7/8)*v) := by
    rw [show Real.exp (-(7/8)*v) = (primeAt (2*j+1+2) : ℝ)^(-(7/8):ℝ) from exp_primeLog_eq _ _]
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (primeAt_prime (2*j+1+2)).one_lt.le)
      hq' (by norm_num)
  have h := abs_pair_integral_lower hX' hB hAB (primeLog_ge_half _) hgap
  refine (mul_le_mul_of_nonneg_left hmass (by positivity)).trans ?_
  have hwave (t x : ℝ) :
      (wave (evaluationPoint t) x).re = Real.exp (-(7/8)*x)*Real.cos (x*t) := by
    simpa [evaluationPoint, mul_comm x t] using wave_re (7/8) t x
  simpa only [pairAmplitude, Complex.sub_re, hwave, u, v] using h

theorem some_large_amplitudes {K L X : ℕ} (hX : 2 ≤ X) (hKL : K < L)
    (hL : 2*L+2 ≤ X.primeCounting) :
    ∃ t : ℝ, t ∈ Icc 0 (8*(X:ℝ)) ∧
      ((L-K : ℕ) : ℝ) * (X:ℝ)^(-(7/8):ℝ) / 8 ≤
        ∑ j ∈ Ico K L, |pairAmplitude j t| := by
  let mass := ((L-K : ℕ) : ℝ) * (X:ℝ)^(-(7/8):ℝ)
  let F : ℝ → ℝ := fun t => ∑ j ∈ Ico K L, |pairAmplitude j t|
  have hmass : 0 < mass := by
    unfold mass
    exact mul_pos (by exact_mod_cast (show 0 < L-K by omega)) (Real.rpow_pos_of_pos (by positivity) _)
  have hF : Continuous F := continuous_finsetSum _ (fun j _ => (continuous_pairAmplitude j).abs)
  have hlower : 2*(X:ℝ)*mass ≤ ∫ t in (0 : ℝ)..8*(X:ℝ), F t := by
    change _ ≤ ∫ t in (0 : ℝ)..8*(X:ℝ), ∑ j ∈ Ico K L, |pairAmplitude j t|
    rw [intervalIntegral.integral_finsetSum
      (fun j _ => (continuous_pairAmplitude j).abs.intervalIntegrable _ _)]
    have hh := sum_le_sum (s := Ico K L) fun j hj =>
      pairAmplitude_integral_lower hX
        (show 2*j+1+2 < X.primeCounting by have := (mem_Ico.mp hj).2; omega)
    rw [sum_const, nsmul_eq_mul, Nat.card_Ico] at hh
    simpa only [mass, mul_comm, mul_left_comm, mul_assoc] using hh
  by_contra! hh
  have hu : (∫ t in (0 : ℝ)..8*(X:ℝ), F t) ≤ ∫ _ in (0 : ℝ)..8*(X:ℝ), mass/8 := by
    apply intervalIntegral.integral_mono_on (by positivity) (hF.intervalIntegrable _ _)
      intervalIntegrable_const
    exact fun t ht => (hh t ht).le
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hu
  have hXM : 0 < (X:ℝ)*mass := mul_pos (by exact_mod_cast (show 0 < X by omega)) hmass
  nlinarith only [hXM, hlower, hu]

theorem pairLinear_re (b : ℕ → Fin 3) (j : ℕ) (t : ℝ) :
    (pairLinear b j (evaluationPoint t)).re = signValue (b j) * pairAmplitude j t := by
  simp [pairLinear, primeTerm, pairAmplitude, Complex.add_re, Complex.mul_re, Complex.sub_re]
  ring

theorem finite_extension_lower {K L X : ℕ} {b₀ : ℕ → Fin 3}
    (hX : 2 ≤ X) (hKL : K < L) (hL : 2*L+2 ≤ X.primeCounting)
    {E : ℝ} (hE : E = ∑' i : ℕ, (primeAt (i+2) : ℝ)^(-(7/4):ℝ)) :
    ∃ (b : ℕ → Fin 3) (t : ℝ),
      (∀ j < K, b j = b₀ j) ∧ t ∈ Icc 0 (8*(X:ℝ)) ∧
      Real.exp ((((L-K : ℕ) : ℝ) * (X:ℝ)^(-(7/8):ℝ) / 8) - K - E) ≤
        ‖LSeries (fun n => (coeff b n : ℂ)) (evaluationPoint t)‖ ∧
      Summable (fun n => ‖term b (evaluationPoint t) n‖) := by
  obtain ⟨t, ht, hmass⟩ := some_large_amplitudes hX hKL hL
  let b : ℕ → Fin 3 := fun j =>
    if j < K then b₀ j else if j < L then if 0 ≤ pairAmplitude j t then 1 else 2 else 0
  let s := evaluationPoint t
  have hs : s.re = 7/8 := evaluationPoint_re t
  have hb_zero (j : ℕ) (hj : L ≤ j) : b j = 0 := by
    simp [b, not_lt_of_ge ((Nat.le_of_lt hKL).trans hj), not_lt_of_ge hj]
  have hb_early (j : ℕ) (hj : j < K) : b j = b₀ j := by simp [b, hj]
  have hab : Summable (fun n => ‖term b s n‖) := by
    apply finite_prime_support_summable b (by linarith) (X := primeAt (2*L+2))
    intro p hp hbound
    obtain ⟨i, rfl⟩ := (show p ∈ Set.range primeAt by
      rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]; exact hp)
    have hi : 2*L+2 ≤ i := primeAt_strictMono.le_iff_le.mp hbound
    have hie : (i-2)+2 = i := by omega
    conv_lhs => rw [← hie]
    rw [primeWeight_primeAt_add_two, indexWeight, hb_zero _ (by omega)]
    simp [signValue]
  refine ⟨b,t,hb_early,ht,?_,hab⟩
  rw [← extension_eq b (show 1/2 < s.re by linarith) hab, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hfinite : (∑' j, pairLog b j s) = ∑ j ∈ range L, pairLog b j s := by
    apply tsum_eq_sum
    intro j hj
    have hj' : L ≤ j := by simpa only [Finset.mem_range, not_lt] using hj
    simp [pairLog, pairLinear, primeTerm, logLocal, hb_zero _ hj', signValue]
  have herror : -E ≤ ∑ j ∈ range L,
      ((logLocal (primeTerm b s (2*j))).re + (logLocal (primeTerm b s (2*j+1))).re) := by
    let g : ℕ → ℝ := fun i => (primeAt (i+2) : ℝ)^(-(7/4):ℝ)
    have hg : Summable g := (Real.summable_nat_rpow.mpr (by norm_num : (-(7/4):ℝ) < -1)).comp_injective
      (show Function.Injective (fun i : ℕ => primeAt (i+2)) from
        fun i j hij => Nat.add_right_cancel (primeAt_strictMono.injective hij))
    have hr (i : ℕ) : -g i ≤ (logLocal (primeTerm b s i)).re := by
      have h := logLocal_norm_le (d := 7/8) (by norm_num) hs.ge b i
      have he : (-2:ℝ)*(7/8) = -(7/4) := by norm_num
      rw [he] at h
      linarith [(abs_le.mp (Complex.abs_re_le_norm (logLocal (primeTerm b s i)))).1]
    have hsplit (N : ℕ) : (∑ j ∈ range N, (g (2*j) + g (2*j+1))) = ∑ i ∈ range (2*N), g i := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ, ih, show 2*(N+1)=2*N+1+1 by omega, sum_range_succ, sum_range_succ]
        ring
    have hsum := hg.sum_le_tsum (range (2*L)) (fun _ _ => by dsimp [g]; positivity)
    rw [← hsplit] at hsum
    have hh := sum_le_sum (s := range L) fun j _ => add_le_add (hr (2*j)) (hr (2*j+1))
    simp only [← neg_add, sum_neg_distrib] at hh
    rw [hE]
    exact (neg_le_neg hsum).trans hh
  have hlin : ((L-K : ℕ) : ℝ) * (X:ℝ)^(-(7/8):ℝ) / 8 - K ≤
      ∑ j ∈ range L, (pairLinear b j s).re := by
    have hc (j : ℕ) : -1 ≤ (pairLinear b j s).re := by
      rw [pairLinear, Complex.add_re]
      have h₁ := (abs_le.mp (Complex.abs_re_le_norm (primeTerm b s (2*j)))).1
      have h₂ := (abs_le.mp (Complex.abs_re_le_norm (primeTerm b s (2*j+1)))).1
      have h₃ := norm_primeTerm_le_half (b := b) (s := s) (by linarith) (2*j)
      have h₄ := norm_primeTerm_le_half (b := b) (s := s) (by linarith) (2*j+1)
      linarith
    have hstart : -(K:ℝ) ≤ ∑ j ∈ range K, (pairLinear b j s).re := by
      simpa using (sum_le_sum (s := range K) (fun j _ => hc j))
    have hmiddle : ∑ j ∈ Ico K L, (pairLinear b j s).re = ∑ j ∈ Ico K L, |pairAmplitude j t| := by
      apply sum_congr rfl
      intro j hj
      rw [show s = evaluationPoint t from rfl, pairLinear_re]
      obtain ⟨hjK,hjL⟩ := mem_Ico.mp hj
      by_cases hsign : 0 ≤ pairAmplitude j t
      · simp [b, not_lt_of_ge hjK, hjL, hsign, signValue, abs_of_nonneg hsign]
      · simp [b, not_lt_of_ge hjK, hjL, hsign, signValue, abs_of_neg (lt_of_not_ge hsign)]
    rw [← sum_range_add_sum_Ico _ hKL.le, hmiddle]
    linarith only [hstart, hmass]
  rw [hfinite, Complex.re_sum]
  simp only [pairLog, Complex.add_re]
  simp only [sum_add_distrib] at herror ⊢
  linarith

end OMA.Mo155778

open Complex Filter Set Finset MeasureTheory
open scoped Topology Interval

namespace OMA.Mo155778

theorem chebyshev_lower (m : ℕ) (hm : 32 ≤ m) :
    (m : ℝ) ≤ 4 * (m.primeCounting : ℝ) * Real.log m := by
  have large : (32 : ℝ) ≤ m := by exact_mod_cast hm
  have logpos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have cheb := (div_le_iff₀ logpos).mp (Chebyshev.pi_ge m)
  have small := Real.log_le_sub_one_of_pos (x := ((m:ℝ)+1)/8) (by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at small
  have log8 : Real.log 8 ≤ 3 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have half : (1/2 : ℝ) * m ≤ Real.log 2 * m :=
    mul_le_mul_of_nonneg_right (by linarith [Real.log_two_gt_d9]) (by positivity)
  nlinarith

theorem exists_large_pair_block (K M : ℕ) (E : ℝ) :
    ∃ (X L : ℕ), 2 ≤ X ∧ K < L ∧ 2*L+2 ≤ X.primeCounting ∧
      (M:ℝ)*(2+128*(X:ℝ)) <
        Real.exp ((((L-K : ℕ) : ℝ) * (X:ℝ)^(-(7/8):ℝ) / 8) - K - E) := by
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).bound
    (show (0:ℝ) < 1/256 by norm_num)
  have hpow₁ : Tendsto (fun X : ℕ => (X:ℝ)^(1/16:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp tendsto_natCast_atTop_atTop
  have hpow₂ : Tendsto (fun X : ℕ => (X:ℝ)^(15/16:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 15/16)).comp tendsto_natCast_atTop_atTop
  let A : ℝ := Real.log (130*((M:ℝ)+1)) + K + E
  obtain ⟨X,hX,hlogX,hlarge₁,hlarge₂⟩ := (show ∀ᶠ X : ℕ in atTop,
      32 ≤ X ∧ ‖Real.log (X:ℝ)‖ ≤ (1/256:ℝ)*‖(X:ℝ)^(1/16:ℝ)‖ ∧
        256*A < (X:ℝ)^(1/16:ℝ) ∧ 16*((K:ℝ)+2) ≤ (X:ℝ)^(15/16:ℝ) from by
        filter_upwards [eventually_ge_atTop (32:ℕ), tendsto_natCast_atTop_atTop.eventually hlog,
          hpow₁.eventually_gt_atTop (256*A), hpow₂.eventually_ge_atTop (16*((K:ℝ)+2))]
        with X h₁ h₂ h₃ h₄ using ⟨h₁,h₂,h₃,h₄⟩).exists
  let P := X.primeCounting
  let L := (P-2)/2
  have hX' : (32:ℝ) ≤ X := by exact_mod_cast hX
  have hXpos : (0:ℝ) < X := by linarith
  have hXone : (1:ℝ) ≤ X := by linarith
  rw [Real.norm_of_nonneg (Real.log_nonneg hXone), Real.norm_of_nonneg (by positivity)] at hlogX
  have hpower : (X:ℝ)^(15/16:ℝ)*(X:ℝ)^(1/16:ℝ) = X := by
    rw [← Real.rpow_add hXpos, show (15/16:ℝ)+1/16 = 1 by norm_num, Real.rpow_one]
  have hlpow : Real.log (X:ℝ) ≤ (X:ℝ)^(1/16:ℝ) :=
    hlogX.trans (mul_le_of_le_one_left (by positivity) (by norm_num))
  have hpcount : (X:ℝ)^(15/16:ℝ) ≤ 4*(P:ℝ) := by
    have hh : (X:ℝ)^(15/16:ℝ)*(X:ℝ)^(1/16:ℝ) ≤ (4*(P:ℝ))*(X:ℝ)^(1/16:ℝ) := by
      rw [hpower]
      exact (chebyshev_lower X hX).trans (mul_le_mul_of_nonneg_left hlpow (by positivity))
    exact le_of_mul_le_mul_right hh (Real.rpow_pos_of_pos hXpos _)
  have hPn : 4*(K+2) ≤ P := by
    exact_mod_cast (show 4*((K:ℝ)+2) ≤ (P:ℝ) by linarith)
  have hKL : K < L := by dsimp [L]; omega
  have hL : 2*L+2 ≤ P := by dsimp [L]; omega
  have hLK : P ≤ 4*(L-K) := by dsimp [L]; omega
  have hLK' : (P:ℝ) ≤ 4*((L-K:ℕ):ℝ) := by exact_mod_cast hLK
  have hprod : (X:ℝ)^(15/16:ℝ)*(X:ℝ)^(-(7/8):ℝ) = (X:ℝ)^(1/16:ℝ) := by
    rw [← Real.rpow_add hXpos, show (15/16:ℝ)+ -(7/8) = 1/16 by norm_num]
  have hmass : (X:ℝ)^(1/16:ℝ)/128 ≤ ((L-K:ℕ):ℝ)*(X:ℝ)^(-(7/8):ℝ)/8 := by
    have hh : (X:ℝ)^(15/16:ℝ) ≤ 16*((L-K:ℕ):ℝ) := by linarith
    have hm := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hXpos.le (-(7/8):ℝ))
    rw [hprod] at hm
    linarith
  have hApos : 0 < 130*((M:ℝ)+1) := by positivity
  have hupper : (M:ℝ)*(2+128*(X:ℝ)) ≤ (130*((M:ℝ)+1))*(X:ℝ) := by
    have hm : (0:ℝ) ≤ M := by positivity
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hXone)]
  refine ⟨X,L,by omega,hKL,hL,hupper.trans_lt ?_⟩
  rw [← Real.exp_log (mul_pos hApos hXpos), Real.exp_lt_exp, Real.log_mul hApos.ne' hXpos.ne']
  dsimp only [A] at hlarge₁
  linarith only [hlarge₁, hmass, hlogX]

theorem evaluation_growth_upper {b : ℕ → Fin 3} {X M : ℕ} {t : ℝ} (ht : t ∈ Icc 0 (8*(X:ℝ)))
    (hM : ∀ n, ‖OMA.S_mo_155778.partialSum (coeff b) (13/16 : ℂ) n‖ ≤ M)
    (hab : Summable (fun n => ‖term b (evaluationPoint t) n‖)) :
    ‖LSeries (fun n => (coeff b n : ℂ)) (evaluationPoint t)‖ ≤ (M:ℝ)*(2+128*(X:ℝ)) := by
  let s := evaluationPoint t
  have hreal : (s-(13/16:ℂ)).re = 1/16 := by
    rw [Complex.sub_re]
    change (evaluationPoint t).re - ((13:ℂ)/16).re = 1/16
    rw [evaluationPoint_re]
    norm_num [Complex.div_re, Complex.normSq_apply]
  have h := norm_LSeries_le_of_partialSum_le (s := s) (by rw [hreal]; norm_num) hM hab
  have hnorm : ‖s-(13/16:ℂ)‖ ≤ (1/16:ℝ)+t := by
    have he : s-(13/16:ℂ) = (1/16:ℂ) + (t:ℂ)*I := by unfold s evaluationPoint; ring
    rw [he]
    calc
      _ ≤ ‖(1/16:ℂ)‖ + ‖(t:ℂ)*I‖ := norm_add_le _ _
      _ = _ := by
        norm_num [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  apply h.trans
  rw [hreal]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [ht.2]

end OMA.Mo155778

open OMA.Mo155778

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155778.main) := by
  intro h
  have hb (b : ℕ → Fin 3) : ∃ M : ℕ, ∀ n,
      ‖OMA.S_mo_155778.partialSum (coeff b) (13/16 : ℂ) n‖ ≤ M := by
    have hprime : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ p ∈ Nat.primesLE N, coeff b p| ≤ C * (N:ℝ)^(1-1/2:ℝ) := by
      refine ⟨1, by norm_num, fun N hN => (prime_cancellation b N).trans ?_⟩
      rw [one_mul]
      exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
    obtain ⟨z,hz⟩ := h (1/2) (by norm_num) (coeff b) (coeff_one b) (coeff_mul b)
      (fun n _ => abs_coeff b n) hprime (continues b) (13/16) (by norm_num [Complex.div_re, Complex.normSq_apply])
    obtain ⟨A,hA⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hz)
    obtain ⟨M,hM⟩ := exists_nat_ge A
    exact ⟨M,fun n => (hA _ (Set.mem_range_self n)).trans hM⟩
  obtain ⟨M,K,b₀,hM⟩ := fixed_prefix_bound hb
  let E : ℝ := ∑' i : ℕ, (primeAt (i+2) : ℝ)^(-(7/4):ℝ)
  obtain ⟨X,L,hX,hKL,hL,hlarge⟩ := exists_large_pair_block K M E
  obtain ⟨b,t,hb',ht,hlower,hab⟩ := finite_extension_lower (b₀ := b₀) hX hKL hL (E := E) rfl
  exact (hlarge.trans_le hlower).not_ge (evaluation_growth_upper ht (hM b hb') hab)
