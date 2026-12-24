import OMAReductions.R_OeisA5258_conjecture_R3
import Mathlib

-- Step OeisA5258.conjecture.R3.H1: hypothesis H1 of reduction OeisA5258.conjecture.R3
-- Credit: @minimumnz
-- H1 := ∀ b : ℕ, 0 < b → ∃ p : ℕ, p.Prime ∧ 2 ^ b * 3 < p ∧ p ≤ 2 ^ b * 4

-- Classical Chebyshev weights, with explicit errors for this interval.
namespace IntervalPrime
section
open Nat hiding log
open Finset Real Chebyshev
open ArithmeticFunction hiding log id

lemma factorialLambda (m n : ℕ) (hm : m ≤ n) :
    log (m.factorial : ℝ) = ∑ d ∈ Ioc 0 n, ((m/d : ℕ) : ℝ) * Λ d := by
  have hlog : log (m.factorial : ℝ) = ∑ i ∈ range m, log ((i+1 : ℕ) : ℝ) := by
    clear hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity),
        ih,sum_range_succ,add_comm]
  rw [hlog]
  have hdiv (i : ℕ) (hi : i ∈ range m) :
      (i+1).divisors = (Ioc 0 n).filter (fun d => d ∣ i+1) := by
    ext d
    rw [mem_filter,mem_Ioc]
    constructor
    · intro h
      have hd := (Nat.mem_divisors.mp h).1
      exact ⟨⟨Nat.pos_of_mem_divisors h,
        (Nat.le_of_dvd (by omega) hd).trans ((mem_range.mp hi).trans_le hm)⟩,hd⟩
    · exact fun h => Nat.mem_divisors.mpr ⟨h.2,by omega⟩
  calc
    _ = ∑ i ∈ range m, ∑ d ∈ Ioc 0 n, if d ∣ i+1 then Λ d else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter,← hdiv i hi,vonMangoldt_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]

-- The floor combination has period 30, takes values 0 and 1, and is
-- identically 1 at 1,...,5. Thus it covers the entire interval (n/6,n].
lemma weight (q : ℕ) :
    let w := (q : ℝ) + ((q/30 : ℕ) : ℝ) -
      (((q/2 : ℕ) : ℝ) + ((q/3 : ℕ) : ℝ) + ((q/5 : ℕ) : ℝ))
    0 ≤ w ∧ w ≤ 1 ∧ (0 < q → q < 6 → w = 1) := by
  intro w
  have h1 : q/2+q/3+q/5 ≤ q+q/30 := by omega
  have h2 : q+q/30 ≤ q/2+q/3+q/5+1 := by omega
  have hl : (q:ℝ) / 1 + ((q/30:ℕ):ℝ) ≤
      ((q/2:ℕ):ℝ) + ((q/3:ℕ):ℝ) + ((q/5:ℕ):ℝ) + 1 := by
    rw [div_one]; exact_mod_cast h2
  unfold w
  refine ⟨sub_nonneg.mpr (by exact_mod_cast h1),by linarith,?_⟩
  intro hq h6
  interval_cases q <;> norm_num

lemma factorialWindow (n : ℕ) :
    let f := fun m : ℕ => log (m.factorial : ℝ)
    let t := f n + f (n/30) - (f (n/2) + f (n/3) + f (n/5))
    t ≤ ψ n ∧ ψ n ≤ t + ψ ((n/6 : ℕ) : ℝ) := by
  intro f t
  let W (d : ℕ) : ℝ := ((n/d : ℕ) : ℝ) + ((n/d/30 : ℕ) : ℝ) -
    (((n/d/2 : ℕ) : ℝ) + ((n/d/3 : ℕ) : ℝ) + ((n/d/5 : ℕ) : ℝ))
  have he : t = ∑ d ∈ Ioc 0 n, W d * Λ d := by
    unfold t f
    rw [factorialLambda n n le_rfl, factorialLambda _ n (Nat.div_le_self _ 30),
      factorialLambda _ n (Nat.div_le_self _ 2),factorialLambda _ n (Nat.div_le_self _ 3),
      factorialLambda _ n (Nat.div_le_self _ 5), ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    unfold W
    simp only [Nat.div_div_eq_div_mul,mul_comm d,sub_mul,add_mul]
  have hps : ψ (n : ℝ) = ∑ d ∈ Ioc 0 n, Λ d := by simp [psi]
  have hsmall : ψ ((n/6:ℕ):ℝ) = ∑ d ∈ Ioc 0 n, if d ≤ n/6 then Λ d else 0 := by
    rw [psi,Nat.floor_natCast,← sum_filter]
    congr 1
    ext d
    simp only [mem_filter,mem_Ioc]
    omega
  rw [he,hps,hsmall,← sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro d _
    exact mul_le_of_le_one_left vonMangoldt_nonneg (weight (n/d)).2.1
  · apply sum_le_sum
    intro d hd
    obtain ⟨hd,hdn⟩ := mem_Ioc.mp hd
    split_ifs with h
    · exact le_add_of_nonneg_left (mul_nonneg (weight (n/d)).1 vonMangoldt_nonneg)
    · have hh : n/d < 6 := by
        apply (Nat.div_lt_iff_lt_mul hd).mpr
        omega
      have hw : W d = 1 := (weight (n/d)).2.2 (Nat.div_pos hdn hd) hh
      rw [hw,one_mul,add_zero]

end
section
open Nat hiding log
open Real

lemma logDiff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * (log x - log y) ≤ x - y := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx hy)) hy.le
  rw [log_div hx.ne' hy.ne',mul_sub y (x/y),mul_div_cancel₀ _ hy.ne',mul_one] at h
  exact h

lemma elementaryStirling (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)*log n - n ≤ log (n.factorial : ℝ) ∧
    log (n.factorial : ℝ) ≤ (n:ℝ)*log n - n + log n + 1 := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (0:ℝ) < n := by positivity
    rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_succ]
    have ha := logDiff (x := (n:ℝ)+1) (by positivity) h
    have hb := logDiff (y := (n:ℝ)+1) h (by positivity)
    constructor <;> linarith

lemma floorStirling {x : ℝ} (hx : 1 ≤ x) :
    x*log x-x-log x ≤ log (⌊x⌋₊.factorial : ℝ) ∧
    log (⌊x⌋₊.factorial : ℝ) ≤ x*log x-x+log x+1 := by
  have h1 : 1 ≤ ⌊x⌋₊ := (Nat.le_floor (by simpa using hx))
  have hp : (0 : ℝ) < ⌊x⌋₊ := by positivity
  have hb := Nat.floor_le (by linarith : 0 ≤ x)
  have hlog := Real.log_le_log hp hb
  have hl := log_nonneg hx
  have hs := elementaryStirling _ h1
  have he := logDiff (x := x) (by linarith) hp
  have he' := logDiff (y := x) hp (by linarith)
  have hd : x < (⌊x⌋₊ : ℝ)+1 := Nat.lt_floor_add_one _
  have hle := log_nonneg (show (1:ℝ) ≤ ⌊x⌋₊ by exact_mod_cast h1)
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ (⌊x⌋₊:ℝ)+1-x by linarith) hl]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hb) hle]

lemma entropyBounds {n : ℕ} (hn : 30 ≤ n) :
    let f := fun m : ℕ => log (m.factorial : ℝ)
    let t := f n + f (n/30) - (f (n/2) + f (n/3) + f (n/5))
    let c := (14*log 2 + 9*log 3 + 5*log 5) / 30
    c*n - 5*log n - 3 ≤ t ∧ t ≤ c*n + 5*log n + 2 := by
  intro f t c
  let g := fun d : ℕ => (n:ℝ)/d * (log n - log d) - (n:ℝ)/d
  have approx (d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
      g d - log n ≤ f (n/d) ∧ f (n/d) ≤ g d + log n + 1 := by
    have hx : 1 ≤ (n:ℝ)/d := (one_le_div (by positivity)).mpr (by exact_mod_cast hdn)
    have h := floorStirling hx
    rw [Nat.floor_div_natCast,Nat.floor_natCast,Real.log_div (by positivity) (by positivity)] at h
    have h0 : 0 ≤ log (d:ℝ) := log_nonneg (by exact_mod_cast hd)
    unfold g f
    constructor <;> linarith
  have h1 := approx 1 le_rfl (by omega)
  rw [Nat.div_one] at h1
  have h2 := approx 2 (by decide) (by omega)
  have h3 := approx 3 (by decide) (by omega)
  have h5 := approx 5 (by decide) (by omega)
  have h30 := approx 30 (by decide) hn
  have main : g 1 + g 30 - (g 2 + g 3 + g 5) = c*n := by
    unfold g c
    norm_num
    rw [show (30:ℝ) = 2*3*5 by norm_num,log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
    ring
  unfold t
  constructor <;> linarith

end
section
open Nat hiding log
open Finset Real Chebyshev

lemma windowEstimate (n : ℕ) (hn : 30 ≤ n) :
    let c := (14*log 2 + 9*log 3 + 5*log 5) / 30
    c*n - 5*log n - 3 - 2 * √(n:ℝ) * log n ≤ θ n ∧
    θ n ≤ c*n + 5*log n + 2 + ψ ((n:ℝ)/6) := by
  intro c
  have h := factorialWindow n
  have h' := entropyBounds hn
  have h0 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have he := (le_abs_self _).trans (abs_psi_sub_theta_le_sqrt_mul_log h0)
  have hf : ψ ((n/6:ℕ):ℝ) ≤ ψ ((n:ℝ)/6) := by
    apply psi_mono
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (show n/6*6 ≤ n by omega)
  have hl := theta_le_psi n
  dsimp only at h h'
  unfold c
  constructor <;> linarith

lemma constLower :
    5/4 * log 2 ≤ (14*log 2 + 9*log 3 + 5*log 5) / 30 := by
  have h := log_le_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3 ≤ 3^2)
  have h' := log_le_log (by norm_num : (0:ℝ)<2^2) (by norm_num : (2:ℝ)^2 ≤ 5)
  rw [Real.log_pow,Real.log_pow] at h
  rw [Real.log_pow] at h'
  norm_num at h h'
  linarith

lemma thetaGap (m : ℕ) (hm : 30 ≤ m) :
    (log 2 / 4) * m - (6 * √(m:ℝ) + 10) * log ((m:ℝ)*4) - 5 ≤
      θ ((m*4:ℕ):ℝ) - θ ((m*3:ℕ):ℝ) := by
  have hp : (30:ℝ) ≤ m := by exact_mod_cast hm
  have h4 := (windowEstimate (m*4) (by omega)).1
  have h3 := (windowEstimate (m*3) (by omega)).2
  push_cast at h4 h3 ⊢
  rw [Real.sqrt_mul (by positivity),show √(4:ℝ)=2 by norm_num] at h4
  rw [show (m:ℝ)*3/6 = m/2 by ring] at h3
  have hpsi := psi_le (show 1 ≤ (m:ℝ)/2 by linarith)
  have hlog := log_le_log (by positivity : 0 < (m:ℝ)*3) (by linarith : (m:ℝ)*3 ≤ m*4)
  have hterm : 2 * √((m:ℝ)/2) * log ((m:ℝ)/2) ≤ 2 * √(m:ℝ) * log ((m:ℝ)*4) := by
    have : 0 ≤ log ((m:ℝ)/2) := log_nonneg (by linarith)
    gcongr <;> linarith
  have hlog4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
  rw [hlog4] at hpsi
  linarith only [h4,h3,hlog,hpsi,hterm,mul_le_mul_of_nonneg_right constLower (Nat.cast_nonneg (α := ℝ) m)]

end
section
open Finset Real Chebyshev

lemma exponential (b : ℕ) (hb : 22 ≤ b) : (64 * (b+2))^2 ≤ 2^b := by
  induction b,hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [pow_succ 2 b]
    nlinarith

lemma positiveGap (b : ℕ) (hb : 22 ≤ b) :
    θ ((2^b*3:ℕ):ℝ) < θ ((2^b*4:ℕ):ℝ) := by
  let m := 2^b
  have hpow : 2^22 ≤ m := Nat.pow_le_pow_right (by decide) hb
  have hm : 30 ≤ m := by omega
  let s := √(m:ℝ)
  have hs : 64*((b:ℝ)+2) ≤ s := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast exponential b hb
  have hs' : 128 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) b]
  have he : s^2 = (m:ℝ) := Real.sq_sqrt (by positivity)
  have hlog : log ((m:ℝ)*4) = ((b:ℝ)+2)*log 2 := by
    unfold m
    push_cast
    rw [log_mul (by positivity) (by norm_num),show (4:ℝ) = 2^2 by norm_num,
      Real.log_pow,Real.log_pow]
    push_cast
    ring
  have hmain : 10 ≤ (m:ℝ)/4 - (6*s+10)*((b:ℝ)+2) := by
    nlinarith only [he, mul_le_mul_of_nonneg_left hs (show 0 ≤ 6*s+10 by linarith),
      hs',sq_nonneg (s-128)]
  have hgap := mul_le_mul_of_nonneg_right hmain (show 0 ≤ log 2 by linarith [log_two_gt_d9])
  apply sub_pos.mp
  refine lt_of_lt_of_le ?_ (thetaGap m hm)
  rw [hlog]
  change 0 < log 2 / 4 * (m:ℝ) - (6*s+10) * (((b:ℝ)+2)*log 2) - 5
  linarith only [hgap,log_two_gt_d9]

lemma primeOfTheta {a b : ℕ} (h : θ a < θ b) :
    ∃ p : ℕ, p.Prime ∧ a < p ∧ p ≤ b := by
  by_contra! hn
  have hab : a ≤ b := le_of_not_gt fun h' => h.not_ge (theta_mono (by exact_mod_cast h'.le))
  unfold Chebyshev.theta at h
  rw [Nat.floor_natCast,Nat.floor_natCast] at h
  have he : ((Ioc 0 a).filter Nat.Prime) = ((Ioc 0 b).filter Nat.Prime) := by
    ext p
    simp only [mem_filter,mem_Ioc]
    exact ⟨fun h => ⟨⟨h.1.1,h.1.2.trans hab⟩,h.2⟩,fun h =>
      ⟨⟨h.1.1,le_of_not_gt fun hp => (hn p h.2 hp).not_ge h.1.2⟩,h.2⟩⟩
  rw [he] at h
  exact h.false

end
end IntervalPrime
theorem OMA.solution : OMA.R_OeisA5258_conjecture_R3.H1 := by
  intro b hb
  by_cases h : 22 ≤ b
  · exact IntervalPrime.primeOfTheta (IntervalPrime.positiveGap b h)
  interval_cases b
  · exact ⟨7,by norm_num,by decide,by decide⟩
  · exact ⟨13,by norm_num,by decide,by decide⟩
  · exact ⟨29,by norm_num,by decide,by decide⟩
  · exact ⟨53,by norm_num,by decide,by decide⟩
  · exact ⟨97,by norm_num,by decide,by decide⟩
  · exact ⟨193,by norm_num,by decide,by decide⟩
  · exact ⟨389,by norm_num,by decide,by decide⟩
  · exact ⟨769,by norm_num,by decide,by decide⟩
  · exact ⟨1543,by norm_num,by decide,by decide⟩
  · exact ⟨3079,by norm_num,by decide,by decide⟩
  · exact ⟨6151,by norm_num,by decide,by decide⟩
  · exact ⟨12289,by norm_num,by decide,by decide⟩
  · exact ⟨24593,by norm_num,by decide,by decide⟩
  · exact ⟨49157,by norm_num,by decide,by decide⟩
  · exact ⟨98317,by norm_num,by decide,by decide⟩
  · exact ⟨196613,by norm_num,by decide,by decide⟩
  · exact ⟨393241,by norm_num,by decide,by decide⟩
  · exact ⟨786433,by norm_num,by decide,by decide⟩
  · exact ⟨1572869,by norm_num,by decide,by decide⟩
  · exact ⟨3145739,by norm_num,by decide,by decide⟩
  · exact ⟨6291469,by norm_num,by decide,by decide⟩
