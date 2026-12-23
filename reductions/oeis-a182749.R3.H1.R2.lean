import OMAReductions.R_oeis_a182749_R3

-- Credit: @qtyan0721, with OpenAI Codex assistance.
-- Local interval criterion for A182749 using two distinct estimates for M.
-- H1 follows from Daval (arXiv:2308.10084, Theorem A).
-- H2 follows from Johnston, Leong and Tudzi (arXiv:2408.04143, Theorem A.1, (A.5)).
-- These two ranges use different published estimates. Both remain as goals.
-- Conversion from a theta rise follows R3 by @yantisj2.
-- Prime-power estimates adapt the argument in PR 306834.
namespace OMA.R_oeis_a182749_R3_H1_R2
open Finset Real
open scoped ArithmeticFunction ArithmeticFunction.Moebius

/-- Both input estimates are needed only on the indicated ranges. -/
def H1 : Prop := ∀ n : ℕ, 408 ≤ log n → log n ≤ 700 →
    |∑ i ∈ Ioc 0 n, (μ i:ℝ)| ≤ n / 160000

def H2 : Prop := ∀ n : ℕ, 700 ≤ log n →
    |∑ i ∈ Ioc 0 n, (μ i:ℝ)| ≤ 3*n/(log n)^2

theorem transpose_div (t : ℝ) (w : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 ⌊t⌋₊, ∑ d ∈ n.divisors, w d) =
    ∑ d ∈ Ioc 0 ⌊t⌋₊, w d * (⌊t / d⌋₊ : ℝ) := by
  let N := ⌊t⌋₊
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ d ∈ Ioc 0 N, if d ∣ n then w d else 0 := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨hn0,hnN⟩ := mem_Ioc.mp hn
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext d
      simp only [Nat.mem_divisors,mem_filter,mem_Ioc]
      exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn0,(Nat.le_of_dvd hn0 h.1).trans hnN⟩,h.1⟩,
        fun h => ⟨h.2,hn0.ne'⟩⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      have hset : {n ∈ Ioc 0 N | d ∣ n} = {n ∈ range N.succ | n ≠ 0 ∧ d ∣ n} := by
        ext n
        simp only [mem_filter,mem_range,mem_Ioc]
        omega
      rw [← sum_filter, hset,sum_const,Nat.card_multiples',nsmul_eq_mul,mul_comm,
        Nat.floor_div_natCast]

/-- Centered Moebius inversion for the von Mangoldt function. -/
theorem centered (t : ℝ) (ht : 1 ≤ t) (D : ℕ) :
    Chebyshev.psi t + log D =
    ∑ d ∈ Ioc 0 ⌊t⌋₊, ((μ d : ℝ) * (log D - log d)) * (⌊t / d⌋₊ : ℝ) := by
  rw [← transpose_div]
  have h : ∀ n : ℕ, (∑ d ∈ n.divisors, (μ d : ℝ) * (log D - log d)) =
      Λ n + (if n = 1 then log D else 0) := by
    intro n
    have hz : (∑ d ∈ n.divisors, (μ d : ℝ)) = if n = 1 then 1 else 0 := by
      have hm := congrArg (fun f : ArithmeticFunction ℤ => f n)
        ArithmeticFunction.moebius_mul_coe_zeta
      simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hm
      exact_mod_cast hm
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul,hz]
    have he := ArithmeticFunction.sum_moebius_mul_log_eq (n:=n)
    simp only [ArithmeticFunction.log_apply] at he
    rw [he]
    split <;> ring
  simp_rw [h]
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_Ioc.mpr ⟨Nat.zero_lt_one,Nat.floor_pos.mpr ht⟩)]
  unfold Chebyshev.psi
  ring

theorem log_step (n : ℕ) (hn : 0 < n) :
    (n:ℝ) * (log (n+1:ℝ) - log n) ≤ 1 := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← log_div (by positivity) h.ne']
  have a := log_le_sub_one_of_pos (show 0 < (n+1:ℝ) / n by positivity)
  calc
    _ ≤ (n:ℝ)*((n+1:ℝ) / n - 1) := mul_le_mul_of_nonneg_left a h.le
    _ = 1 := by field_simp; ring

theorem small_weight (D : ℕ) :
    ∑ d ∈ Ioc 0 D, (log D - log d) ≤ (D:ℝ) := by
  induction D with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n),sub_self,add_zero,Nat.cast_succ]
    have h : (n:ℝ) * (log (n+1:ℝ) - log n) ≤ 1 := by
      by_cases hn : n = 0
      · simp [hn]
      exact log_step n (by omega)
    simp only [sum_sub_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at ih ⊢
    linarith

theorem floor_cost (t : ℝ) (ht : 0 ≤ t) (D : ℕ) :
    |(∑ d ∈ Ioc 0 D, ((μ d : ℝ) * (log D - log d)) * (⌊t / d⌋₊ : ℝ)) -
      t * (∑ d ∈ Ioc 0 D, (μ d : ℝ) * (log D - log d) / d)| ≤ D := by
  rw [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (small_weight D))
  intro d hd
  obtain ⟨hd0,hdD⟩ := mem_Ioc.mp hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd0
  have hlog := sub_nonneg.mpr (log_le_log hd' (show (d:ℝ) ≤ D by exact_mod_cast hdD))
  have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
  have hf : |(⌊t/d⌋₊:ℝ) - t/d| ≤ 1 := abs_le.mpr
    ⟨by linarith [Nat.lt_floor_add_one (t/d)],by linarith [Nat.floor_le (div_nonneg ht hd'.le)]⟩
  rw [show t * ((μ d:ℝ) * (log D - log d) / d) =
      ((μ d:ℝ) * (log D - log d)) * (t/d) by ring,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hlog]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hμ hlog) hf (abs_nonneg _)
    (by positivity)).trans (by simp)

/-- Count the region D < d, kd ≤ t in two orders. -/
theorem reverse_tail {t : ℝ} {D : ℕ} (ht : 0 ≤ t) (hD : 0 < D) (w : ℕ → ℝ) :
    (∑ d ∈ Ioc D ⌊t⌋₊, w d * (⌊t/d⌋₊:ℝ)) =
    ∑ k ∈ Ioc 0 ⌊t/D⌋₊, ∑ d ∈ Ioc D ⌊t/k⌋₊, w d := by
  have h (d k : ℕ) (hd : 0 < d) (hk : 0 < k) :
      k ≤ ⌊t/d⌋₊ ↔ d ≤ ⌊t/k⌋₊ := by
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    rw [Nat.le_floor_iff (by positivity),Nat.le_floor_iff (by positivity),
        le_div_iff₀ hd',le_div_iff₀ hk',mul_comm]
  calc
    _ = ∑ d ∈ Ioc D ⌊t⌋₊, ∑ k ∈ Ioc 0 ⌊t/D⌋₊, if k ≤ ⌊t/d⌋₊ then w d else 0 := by
      apply sum_congr rfl
      intro d hd
      have hle : ⌊t/d⌋₊ ≤ ⌊t/D⌋₊ := Nat.floor_mono
        (div_le_div_of_nonneg_left ht (by positivity) (by exact_mod_cast (mem_Ioc.mp hd).1.le))
      have hs : {k ∈ Ioc 0 ⌊t/D⌋₊ | k ≤ ⌊t/d⌋₊} = Ioc 0 ⌊t/d⌋₊ := by
        ext k
        simp only [mem_filter,mem_Ioc]
        omega
      rw [← sum_filter,hs,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,mul_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      have hk0 := (mem_Ioc.mp hk).1
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext d
      simp only [mem_filter,mem_Ioc]
      have hu : ⌊t/k⌋₊ ≤ ⌊t⌋₊ := by rw [Nat.floor_div_natCast]; exact Nat.div_le_self _ _
      by_cases hd : D < d
      · rw [h d k (by omega) hk0]
        omega
      · simp [hd]

/-- Summation by parts on the integers. -/
theorem partial_cost {D : ℕ} (hD : 0 < D) {E : ℝ} (he : 0 ≤ E)
    {N : ℕ} (hN : D ≤ N)
    (hm : ∀ n : ℕ, D ≤ n → n ≤ N → |∑ i ∈ Ioc 0 n, (μ i:ℝ)| ≤ E*n) :
    |(∑ i ∈ Ioc D N, (μ i:ℝ) * (log D - log i)) -
      (∑ i ∈ Ioc 0 N, (μ i:ℝ)) * (log D - log N)| ≤ E * (N:ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp; positivity
  | succ n hn ih =>
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast hD.trans_le hn
    have hlog := sub_nonneg.mpr (log_le_log hn0 (show (n:ℝ) ≤ n+1 by linarith))
    specialize ih (fun i hi hi' => hm i hi (by omega))
    have h1 : |(∑ i ∈ Ioc 0 n, (μ i:ℝ)) * (log (n+1:ℝ) - log n)| ≤ E := by
      rw [abs_mul,abs_of_nonneg hlog]
      calc
        _ ≤ E * n * (log (n+1:ℝ) - log n) :=
          mul_le_mul_of_nonneg_right (hm n hn (by omega)) hlog
        _ ≤ E := by nlinarith only [mul_le_mul_of_nonneg_left (log_step n (by omega)) he]
    rw [sum_Ioc_succ_top hn,sum_Ioc_succ_top (Nat.zero_le n),Nat.cast_succ]
    rw [abs_le] at ih h1 ⊢
    constructor <;> linarith only [ih.1,ih.2,h1.1,h1.2]

theorem tail_cost {D : ℕ} (hD : 0 < D) {E t : ℝ} (he : 0 ≤ E) (hDt : (D:ℝ) ≤ t)
    (hm : ∀ n : ℕ, D ≤ n → (n:ℝ) ≤ t → |∑ i ∈ Ioc 0 n, (μ i:ℝ)| ≤ E*n) :
    |∑ d ∈ Ioc D ⌊t⌋₊, ((μ d:ℝ) * (log D - log d)) * (⌊t/d⌋₊:ℝ)| ≤
      E*t*(1+log (t/D))^2 := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have ht := hd.trans_le hDt
  have hr : 1 ≤ t/D := (one_le_div hd).mpr hDt
  have hr0 := log_nonneg hr
  rw [reverse_tail ht.le hD]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Ioc 0 ⌊t/D⌋₊, (E*t*(1+log (t/D))) * (k:ℝ)⁻¹ := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hk0,hk1⟩ := mem_Ioc.mp hk
      have hk' : 0 < (k:ℝ) := by exact_mod_cast hk0
      have hkt := (le_div_iff₀ hd).mp ((Nat.le_floor_iff (by positivity)).mp hk1)
      let n := ⌊t/k⌋₊
      have hdn : D ≤ n := Nat.le_floor ((le_div_iff₀ hk').mpr (by linarith))
      have hnk : (n:ℝ) ≤ t/k := Nat.floor_le (by positivity)
      have hnt : (n:ℝ) ≤ t := hnk.trans (div_le_self ht.le (by exact_mod_cast hk0))
      have hnd : (D:ℝ) ≤ n := by exact_mod_cast hdn
      have hp := partial_cost hD he hdn
        (fun i hi hi' => hm i hi (le_trans (by exact_mod_cast hi') hnt))
      have hh : |(∑ i ∈ Ioc 0 n, (μ i:ℝ)) * (log D - log n)| ≤ E*n*log (t/D) := by
        rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr (log_le_log hd hnd)),log_div ht.ne' hd.ne']
        exact mul_le_mul (hm n hdn hnt) (by linarith [log_le_log (hd.trans_le hnd) hnt])
          (by linarith [log_le_log hd hnd]) (by positivity)
      calc
        _ ≤ E*n + E*n*log (t/D) := by
          rw [abs_le] at hp hh ⊢
          constructor <;> linarith only [hp.1,hp.2,hh.1,hh.2]
        _ = E*(n:ℝ)*(1+log (t/D)) := by ring
        _ ≤ E*(t/k)*(1+log (t/D)) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnk he) (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum,pow_two,← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ha := harmonic_floor_le_one_add_log (t/D) hr
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at ha
      rwa [show Ioc 0 ⌊t/D⌋₊ = Icc 1 ⌊t/D⌋₊ by ext k; simp;omega]

/-- The local slope is independent of the endpoint. -/
theorem local_approx {D : ℕ} (hD : 0 < D) {E t : ℝ} (he : 0 ≤ E) (hDt : (D:ℝ) ≤ t)
    (hm : ∀ n : ℕ, D ≤ n → (n:ℝ) ≤ t → |∑ i ∈ Ioc 0 n, (μ i:ℝ)| ≤ E*n) :
    |Chebyshev.psi t + log D -
      t * (∑ d ∈ Ioc 0 D, (μ d : ℝ) * (log D - log d) / d)| ≤
      D + E*t*(1+log (t/D))^2 := by
  have h1 : 1 ≤ t := le_trans (by exact_mod_cast hD : (1:ℝ) ≤ D) hDt
  rw [centered t h1 D, ← sum_Ioc_consecutive _ (Nat.zero_le D) (Nat.le_floor hDt)]
  have a := floor_cost t (by linarith) D
  have b := tail_cost hD he hDt hm
  rw [abs_le] at a b ⊢
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem initial {x : ℝ} (hx : (2:ℝ)^626 ≤ x) : 430 ≤ log x := by
  have a := log_le_log (by positivity) hx
  rw [log_pow] at a
  norm_num at a
  linarith only [a,log_two_gt_d9]

theorem big_scale {x : ℝ} (hx : 0 < x) (hl : 430 ≤ log x) :
    1000 * log x ^ 2 ≤ x := by
  have h := pow_div_factorial_le_exp (log x) (by linarith) 4
  rw [exp_log hx] at h
  norm_num [Nat.factorial] at h
  have k := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 430) hl 2
  linarith only [h,mul_le_mul_of_nonneg_right k (sq_nonneg (log x)),sq_nonneg (log x)]

theorem cutoff_scale {x : ℝ} (hx : 0 < x) (hl : 430 ≤ log x) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) ≤ (x / log x) / 16 ∧
      x ≤ 18 * log x * D ∧ 19/20 * log x ≤ log D := by
  have hl0 : 0 < log x := by linarith
  have hb : 144 * log x ≤ x := by
    nlinarith only [big_scale hx hl, hl]
  let D := ⌊(x/log x)/16⌋₊
  have hd : (D:ℝ) ≤ (x/log x)/16 := Nat.floor_le (by positivity)
  have ha : (x/log x)/16 < (D:ℝ)+1 := Nat.lt_floor_add_one _
  have hd1 : 0 < D := Nat.floor_pos.mpr (by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ hl0]; linarith)
  have hd2 : 0 < (D:ℝ) := by exact_mod_cast hd1
  have he : x ≤ 18 * log x * D := by
    rw [div_lt_iff₀ (by norm_num),div_lt_iff₀ hl0] at ha
    linarith only [ha,hb]
  refine ⟨D,hd1,hd,he,?_⟩
  have ha1 := log_le_log hx he
  rw [log_mul (by positivity) hd2.ne'] at ha1
  have h1 : log (18 * log x) ≤ log x / 20 := by
    apply (log_le_iff_le_exp (by positivity)).mpr
    have h := pow_div_factorial_le_exp (log x / 20) (by linarith) 5
    norm_num [Nat.factorial] at h
    have b := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 430) hl 4) hl0.le
    linarith only [h,b,hl]
  linarith

theorem envelope {x : ℝ} (hl : 430 ≤ log x) {n : ℕ} (hn : 19/20 * log x ≤ log n)
    (h : |∑ i ∈ Ioc 0 n, (μ i:ℝ)| ≤
      n / (2 * log n * (1 + log (20 * log n))^2)) :
    |∑ i ∈ Ioc 0 n, (μ i:ℝ)| ≤
      (1 / (19/10 * log x * (1 + log (19 * log x))^2)) * n := by
  have hl0 : 0 < log x := by linarith
  have hg := log_nonneg (show 1 ≤ 19 * log x by linarith)
  rw [one_div,inv_mul_eq_div]
  refine h.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  have hs := log_le_log (show 0 < 19 * log x by linarith)
    (show 19 * log x ≤ 20 * log n by linarith)
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) _)
    (by positivity) (by linarith)

theorem uniform_cost {x t : ℝ} {D : ℕ} (hx : 0 < x) (hl : 430 ≤ log x)
    (hd : 0 < D) (hdt : (D:ℝ) ≤ t) (hdx : (D:ℝ) ≤ (x/log x)/16)
    (hd' : x ≤ 18 * log x * D) (ht : t ≤ 101/100*x) :
    (D:ℝ) + 1 / (19/10 * log x * (1 + log (19 * log x))^2) *
      t * (1+log (t/D))^2 ≤ 3/5 * (x/log x) := by
  have hl0 : 0 < log x := by linarith
  have hd0 : 0 < (D:ℝ) := by exact_mod_cast hd
  have ht0 := hd0.trans_le hdt
  have h1 := (one_le_div hd0).mpr hdt
  have h2 : t / D ≤ 19 * log x := (div_le_iff₀ hd0).mpr (by
    linarith only [ht,hd',hx])
  have hu := log_nonneg h1
  have hv := log_nonneg (h1.trans h2)
  have hw := log_le_log (by positivity) h2
  apply (add_le_add hdx (mul_le_mul
     (mul_le_mul_of_nonneg_left ht (by positivity))
     (pow_le_pow_left₀ (by linarith : 0 ≤ 1 + log (t/D)) (show 1 + log (t/D) ≤ 1 + log (19*log x) by linarith) 2)
     (by positivity) (by positivity))).trans
  have hp : 0 < 1 + log (19 * log x) := by linarith
  generalize 1 + log (19 * log x) = z at hp ⊢
  field_simp
  nlinarith

theorem base_lower {x : ℝ} (hx : 0 < x) (hl : 430 ≤ log x) :
    2/3 * x ≤ Chebyshev.psi x := by
  have hx2 : 2 ≤ x := by nlinarith only [big_scale hx hl,hl]
  have hl2 := log_le_log (show 0 < x+2 by linarith) (show x+2 ≤ 2*x by linarith)
  rw [log_mul (by norm_num) hx.ne'] at hl2
  apply le_trans _ (Chebyshev.psi_ge' hx.le)
  have h := mul_le_mul_of_nonneg_left log_two_gt_d9.le (show 0 ≤ x-1 by linarith)
  nlinarith only [hl2, h, big_scale hx hl,hl,log_two_lt_d9]

theorem sqrt_budget {x : ℝ} (hx : 0 < x) (hl : 400 ≤ Real.log x) :
    800 * (Real.log x)^2 < Real.sqrt x := by
  have ht := Real.pow_div_factorial_le_exp (Real.log x / 2) (by linarith) 5
  rw [Real.exp_half, Real.exp_log hx] at ht
  norm_num [Nat.factorial] at ht
  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 400) hl 3
  have hpos : (0:ℝ) < (Real.log x)^2 := pow_pos (by linarith) _
  have hh := mul_le_mul_of_nonneg_right h3 hpos.le
  linarith only [ht, hh, hpos]

theorem power_cost {x h : ℝ} (hx : 1 ≤ x) (hl : 400 ≤ Real.log x)
    (hw : x / Real.log x ≤ h) (hy : x + 2*h ≤ 81/80 * x) :
    2 * Real.sqrt (x+2*h) * Real.log (x+2*h) < h / 100 := by
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := by linarith
  have hh : 0 < h := lt_of_lt_of_le (by positivity) hw
  have hs := sqrt_budget hx0 hl
  have h1 : Real.sqrt (x+2*h) ≤ 2 * Real.sqrt x := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hx0.le]
    linarith
  have h2 : Real.log (x+2*h) ≤ 2 * Real.log x := by
    have ha := Real.log_le_log (by positivity : 0 < x+2*h) hy
    rw [Real.log_mul (by norm_num) hx0.ne'] at ha
    linarith only [ha, hl, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 81/80)]
  have h3 := mul_lt_mul_of_pos_left hs (Real.sqrt_pos.mpr hx0)
  rw [← sq, Real.sq_sqrt hx0.le] at h3
  calc
    _ ≤ 2 * (2 * Real.sqrt x) * (2 * Real.log x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
        (Real.log_nonneg (by linarith)) (by positivity)
    _ < (x / Real.log x) / 100 := by
      rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ hl0]
      linarith only [h3]
    _ ≤ _ := by linarith only [hw]


/-- Eliminate the unknown local slope using a lower bound at x. -/
theorem core_rise {x v c : ℝ} (hx : 0 < x) (hv : 0 < v) (hvs : 430*v ≤ x)
    (hbase : 2/3*x ≤ Chebyshev.psi x) (hc : 0 ≤ c)
    (A : ℝ) (ha : |Chebyshev.psi x + c - x*A| ≤ 3/5*v)
    (hb : |Chebyshev.psi (x+2*v) + c - (x+2*v)*A| ≤ 3/5*v) :
    3/25*v < Chebyshev.psi (x+2*v) - Chebyshev.psi x := by
  have ha' := (abs_le.mp ha).2
  have hb' := (abs_le.mp hb).1
  have hs : 133/200 ≤ A := by
    apply (mul_le_mul_iff_right₀ hx).mp
    linarith only [ha',hbase,hc,hvs,hv]
  linarith only [mul_le_mul_of_nonneg_left hs hv.le,ha',hb',hv]

/-- A local condition. No bound on the Mertens function outside this band is needed. -/
theorem band_rise {x : ℝ} (hx : (2:ℝ)^626 ≤ x)
    (hm : ∀ n : ℕ, x ≤ 18*log x*n → (n:ℝ) ≤ x*(1+2/log x) →
      |∑ i ∈ Ioc 0 n, (μ i:ℝ)| ≤ n / (2 * log n * (1 + log (20 * log n))^2)) :
    1/10*(x/log x) < Chebyshev.theta (x*(1+2/log x)) - Chebyshev.theta x := by
  have hl := initial hx
  have hx1 : 1 ≤ x := (one_le_pow₀ (by norm_num)).trans hx
  clear hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hl0 : 0 < log x := by linarith
  let v := x/log x
  have hv : 0 < v := by unfold v; positivity
  have hvs : 430*v ≤ x := by
    unfold v
    rw [← mul_div_assoc,div_le_iff₀ hl0]
    linarith only [mul_le_mul_of_nonneg_left hl hx0.le]
  have hy : x * (1+2/log x) = x+2*v := by unfold v; ring
  have hty : x+2*v ≤ 101/100*x := by linarith only [hvs,hv]
  obtain ⟨D,hd,hdv,hcut,hlog⟩ := cutoff_scale hx0 hl
  have hdv' : (D:ℝ) ≤ v/16 := hdv
  have hdx : (D:ℝ) ≤ x := by linarith only [hdv',hvs,hv]
  have hlogD : 0 ≤ log D := log_nonneg (by exact_mod_cast hd)
  let E := 1 / (19/10 * log x * (1 + log (19 * log x))^2)
  have he : 0 ≤ E := by unfold E; positivity
  let A := ∑ d ∈ Ioc 0 D, (μ d:ℝ) * (log D - log d) / d
  have step (t : ℝ) (hlt : x ≤ t) (htu : t ≤ x+2*v) :
      |Chebyshev.psi t + log D - t*A| ≤ 3/5*v := by
    apply le_trans _ (uniform_cost hx0 hl hd (hdx.trans hlt) hdv hcut (htu.trans hty))
    apply local_approx hd he (hdx.trans hlt)
    intro n hn hnt
    have hdn : (D:ℝ) ≤ n := by exact_mod_cast hn
    apply envelope hl (hlog.trans (log_le_log (by positivity) hdn))
    exact hm n (hcut.trans (mul_le_mul_of_nonneg_left hdn (by positivity)))
      ((hnt.trans htu).trans_eq hy.symm)
  have hxy : x ≤ x+2*v := by linarith
  have hr := core_rise hx0 hv hvs (base_lower hx0 hl) hlogD A
    (step x le_rfl hxy) (step (x+2*v) hxy le_rfl)
  have hp := power_cost hx1 (by linarith) (le_refl v) (by linarith only [hty,hx0])
  rw [hy]
  change 1/10*v < _
  linarith only [hr, hp, Chebyshev.psi_sub_theta_le (hx1.trans hxy),
    Chebyshev.theta_le_psi x,hv]

/-- A coarse upper bound with enough slack to switch estimates at 700. -/
theorem bridge_log : log 14000 ≤ 48/5 := by
  have h := log_le_sub_one_of_pos (show 0 < (14000:ℝ) / 2^14 by positivity)
  rw [log_div (by norm_num) (by positivity), log_pow] at h
  norm_num at h
  linarith only [h,log_two_lt_d9]

theorem bridge_high (u : ℝ) (hu : 700 ≤ u) :
    6 * (1 + log (20*u))^2 ≤ u := by
  have hr : 1 ≤ u / 700 := by linarith
  let s := Real.sqrt (u / 700)
  have hs : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt hr
  have hp : 0 < s := by linarith
  have he : s^2 = u/700 := Real.sq_sqrt (by linarith)
  have hid : 20*u = 14000*s^2 := by linarith only [he]
  have ha : 1 + log (20*u) ≤ 53/5*s := by
    rw [hid, log_mul (by norm_num) (by positivity), log_pow]
    norm_num
    linarith only [bridge_log,log_le_sub_one_of_pos hp,hs]
  have hb : 0 ≤ 1 + log (20*u) := by
    linarith [log_nonneg (show 1 ≤ 20*u by linarith)]
  have hc := pow_le_pow_left₀ hb ha 2
  linarith only [he, hu, hc]

theorem bridge_low (u : ℝ) (hu : 408 ≤ u) (hu' : u ≤ 700) :
    2 * u * (1 + log (20*u))^2 ≤ 160000 := by
  have ha : 1 + log (20*u) ≤ 53/5 := by
    linarith [log_le_log (show 0 < 20*u by linarith)
      (show 20*u ≤ 14000 by linarith), bridge_log]
  have hb : 0 ≤ 1 + log (20*u) := by
    linarith [log_nonneg (show 1 ≤ 20*u by linarith)]
  have hc := pow_le_pow_left₀ hb ha 2
  have hd := mul_le_mul_of_nonneg_right hu' (sq_nonneg (1 + log (20*u)))
  linarith only [hc,hd]

theorem from_pair (h1 : H1) (h2 : H2) (n : ℕ) (hu : 408 ≤ log n) :
    |∑ i ∈ Ioc 0 n, (μ i:ℝ)| ≤ n / (2 * log n * (1 + log (20 * log n))^2) := by
  have hpos : 0 < log n := by linarith
  have hpos' : 0 < 1 + log (20*log n) := by
    linarith [log_nonneg (show 1 ≤ 20*log n by linarith)]
  rcases le_total (log n) 700 with h|h
  · exact (h1 n hu h).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (bridge_low (log n) hu h))
  · apply (h2 n h).trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hc := mul_le_mul_of_nonneg_left (bridge_high (log n) h)
      (show 0 ≤ (n:ℝ)*log n by positivity)
    linarith only [hc]


theorem short_prime (h1 : H1) (h2 : H2) (x : ℝ) (hx : (2:ℝ)^626 ≤ x) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q:ℝ) ≤ x*(1+2/log x) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hl := initial hx
  have hl0 : 0 < log x := by linarith
  have hr := band_rise hx (by
    intro n hn _
    have hn0 : 0 < n := by
      by_contra! ha
      rw [show n = 0 by omega,Nat.cast_zero,mul_zero] at hn
      exact (not_le_of_gt hx0) hn
    have h1' := log_le_log hx0 hn
    rw [log_mul (by positivity) (by positivity)] at h1'
    have h2' := pow_div_factorial_le_exp (log x / 20) (by linarith) 5
    norm_num [Nat.factorial] at h2'
    have h3 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 430) hl 4) hl0.le
    have h4 : log (18*log x) ≤ log x / 20 :=
      (log_le_iff_le_exp (by positivity)).mpr (by linarith only [h2',h3,hl])
    exact from_pair h1 h2 n (by linarith))
  have hrise : Chebyshev.theta x < Chebyshev.theta (x*(1+2/log x)) := by
    apply sub_pos.mp
    exact lt_trans (by positivity) hr
  have hxy : x ≤ x*(1+2/log x) :=
    le_mul_of_one_le_right hx0.le (by simp; positivity)
  by_contra hnone
  have hx' := hx0.le
  have heq : Nat.primesLE ⌊x⌋₊ = Nat.primesLE ⌊x*(1+2/log x)⌋₊ := by
    ext p
    constructor
    · exact fun hp => Nat.primesLE_mono (Nat.floor_le_floor hxy) hp
    · intro hp
      obtain ⟨hp_le,hp_prime⟩ := Nat.mem_primesLE.mp hp
      have hpy := (Nat.le_floor_iff (hx'.trans hxy)).mp hp_le
      have hpx : (p:ℝ) ≤ x := le_of_not_gt fun ht => hnone ⟨p,hp_prime,ht,hpy⟩
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hx').mpr hpx,hp_prime⟩
  rw [Chebyshev.theta_eq_sum_primesLE x, Chebyshev.theta_eq_sum_primesLE _, heq] at hrise
  exact lt_irrefl _ hrise

theorem main : H1 → H2 → OMA.R_oeis_a182749_R3.H1 := by
  intro h1 h2 x hx _
  exact short_prime h1 h2 x hx

end OMA.R_oeis_a182749_R3_H1_R2
