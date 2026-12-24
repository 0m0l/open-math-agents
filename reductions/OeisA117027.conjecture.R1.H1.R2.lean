import OMAReductions.R_OeisA117027_conjecture_R1

-- Reduction OeisA117027.conjecture.R1.H1.R2 of step OeisA117027.conjecture.R1.H1
-- Credit: @TexanJimBo

/-!
# A moment criterion for a unit limiting determinant ratio

For the first and last gaps u and w of each four-prime block, normalize their
difference by their sum. Two separate problems are to rule out asymptotic
mass on the diagonal and to prove cancellation for each odd monomial.
Iterating the cubic z ↦ z(3-z²)/2 then detects the sign, even in the absence
of convergence of the even moments. The two inputs would imply a limit of
one and would therefore contradict the interval in the original conjecture.

The transfer between determinants and outer gap counts in the proof of
`ratio_one` is adapted from @anywheredoor's R1, LTS wiki declaration 2261977.
https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/OeisA117027.conjecture.R1.H1.R1.lean
For related heuristics see the discussion by @lucafranco1994pot-cloud in
https://github.com/google-deepmind/formal-conjectures/issues/8198
-/

namespace OMA.R_OeisA117027_conjecture_R1_H1_R2

open Filter OeisA117027
open scoped Topology Classical

/-- Odd moments of the normalized difference of outer prime gaps vanish in the limit. -/
def H1 : Prop :=
  let p (i : ℕ) : ℤ := Nat.nth Nat.Prime i
  let u (n : ℕ) : ℝ := (p (4*n+1) - p (4*n) : ℤ)
  let w (n : ℕ) : ℝ := (p (4*n+3) - p (4*n+2) : ℤ)
  let x (n : ℕ) := (w n - u n) / (w n + u n)
  ∀ j : ℕ, Tendsto (fun N : ℕ =>
    (∑ n ∈ Finset.range N, x n ^ (2*j+1)) / (N:ℝ)) atTop (𝓝 0)

/-- Arbitrarily thin relative neighborhoods of equality have arbitrarily small upper density. -/
def H2 : Prop :=
  let p (i : ℕ) : ℤ := Nat.nth Nat.Prime i
  let u (n : ℕ) : ℝ := (p (4*n+1) - p (4*n) : ℤ)
  let w (n : ℕ) : ℝ := (p (4*n+3) - p (4*n+2) : ℤ)
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ N : ℕ in atTop,
    (∑ n ∈ Finset.range N, if |w n-u n| ≤ δ * (w n+u n) then (1:ℝ) else 0) / (N:ℝ) < ε

/-- Multiplication by any power of the even weight preserves cancellation. -/
lemma weighted_moment {x : ℕ → ℝ}
    (hx : ∀ j : ℕ, Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.range N, x n ^ (2*j+1)) / (N : ℝ)) atTop (𝓝 0))
    (j t : ℕ) : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, x n ^ (2*j+1) * ((3 - x n ^ 2)/2)^t) / (N : ℝ))
        atTop (𝓝 0) := by
  induction t generalizing j with
  | zero => simpa using hx j
  | succ t ih =>
    have h := ((ih j).const_mul (3/2:ℝ)).sub ((ih (j+1)).const_mul (1/2:ℝ))
    rw [mul_zero, mul_zero, sub_zero] at h
    apply h.congr' (Eventually.of_forall (fun N => ?_))
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply congrArg (fun z : ℝ => z / N)
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega, pow_add, pow_succ ((3-x n^2)/2) t]
    ring

lemma iterate_moment {x : ℕ → ℝ}
    (hx : ∀ j : ℕ, Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.range N, x n ^ (2*j+1)) / (N : ℝ)) atTop (𝓝 0))
    (k j : ℕ) : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, ((fun z : ℝ => z*((3-z^2)/2))^[k] (x n)) ^ (2*j+1))
        / (N : ℝ)) atTop (𝓝 0) := by
  induction k generalizing j with
  | zero => exact hx j
  | succ k ih =>
    have h := weighted_moment (x := fun n => (fun z : ℝ => z*((3-z^2)/2))^[k] (x n))
      ih j (2*j+1)
    simpa only [Function.iterate_succ_apply', mul_pow] using h

/-- The cubic increases absolute value and contracts the distance to the nearest endpoint. -/
lemma step_control (x : ℝ) (hx : |x| ≤ 1) :
    |x| ≤ |x*((3-x^2)/2)| ∧ |x*((3-x^2)/2)| ≤ 1 ∧
    (0 < x*((3-x^2)/2) ↔ 0 < x) ∧
    1 - |x*((3-x^2)/2)| ≤ (1-|x|/2)*(1-|x|) := by
  have h0 := abs_nonneg x
  have hsq : x^2 ≤ 1 := by nlinarith [sq_abs x]
  have hp : 0 < (3-x^2)/2 := by linarith
  rw [abs_mul, abs_of_pos hp]
  refine ⟨le_mul_of_one_le_right h0 (by linarith), ?_, mul_pos_iff_of_pos_right hp, ?_⟩
  · have h := mul_nonneg (sq_nonneg (1-|x|)) (show 0 ≤ 2+|x| by positivity)
    rw [← sq_abs x]
    linarith only [h]
  · rw [← sq_abs x]
    linarith only [mul_nonneg (sq_nonneg |x|) (sub_nonneg.mpr hx)]

lemma iterate_control (x : ℝ) (hx : |x| ≤ 1) (k : ℕ) :
    let y := (fun z : ℝ => z*((3-z^2)/2))^[k] x
    |x| ≤ |y| ∧ |y| ≤ 1 ∧ (0 < y ↔ 0 < x) ∧ 1-|y| ≤ (1-|x|/2)^k := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero]
    exact ⟨le_rfl, hx, trivial, by linarith [abs_nonneg x]⟩
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    obtain ⟨h₁,h₂,h₃,h₄⟩ := step_control _ ih.2.1
    refine ⟨ih.1.trans h₁, h₂, h₃.trans ih.2.2.1, h₄.trans ?_⟩
    rw [pow_succ']
    exact mul_le_mul (by linarith only [ih.1]) ih.2.2.2 (sub_nonneg.mpr ih.2.1)
      (by linarith only [hx])

lemma sign_error (x : ℝ) (hx : |x| ≤ 1) (δ : ℝ) (hd : δ ≤ 1) (k : ℕ) :
    |(if 0 < x then (1:ℝ) else -1) - (fun z : ℝ => z*((3-z^2)/2))^[k] x| ≤
      (if |x| ≤ δ then (1:ℝ) else 0) + (1-δ/2)^k := by
  let y := (fun z : ℝ => z*((3-z^2)/2))^[k] x
  obtain ⟨_,h₁,h₂,h₃⟩ := iterate_control x hx k
  change |y| ≤ 1 at h₁
  change 0 < y ↔ 0 < x at h₂
  have he : |(if 0 < x then (1:ℝ) else -1) - y| = 1 - |y| := by
    obtain ⟨hl,hu⟩ := abs_le.mp h₁
    by_cases h : 0 < x
    · rw [if_pos h, abs_of_nonneg (sub_nonneg.mpr hu), abs_of_pos (h₂.mpr h)]
    · rw [if_neg h, abs_of_nonpos (sub_nonpos.mpr hl), abs_of_nonpos (le_of_not_gt (mt h₂.mp h))]
      ring
  rw [he]
  by_cases hd' : |x| ≤ δ
  · rw [if_pos hd']
    linarith [abs_nonneg y, pow_nonneg (show 0 ≤ 1-δ/2 by linarith) k]
  · rw [if_neg hd', zero_add]
    exact h₃.trans (pow_le_pow_left₀ (by linarith) (by linarith) k)

/-- From smooth odd moments to a discontinuous comparison, with ties counted as negative. -/
lemma sign_mean {x : ℕ → ℝ} (hbound : ∀ n, |x n| ≤ 1)
    (hx : ∀ j : ℕ, Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.range N, x n ^ (2*j+1)) / (N : ℝ)) atTop (𝓝 0))
    (hthin : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Finset.range N, if |x n| ≤ δ then (1:ℝ) else 0) / (N:ℝ) < ε) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, if 0 < x n then (1:ℝ) else -1) / (N:ℝ)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  have he' : 0 < ε/3 := by positivity
  obtain ⟨δ,hd,hd',hnear⟩ := hthin (ε/3) he'
  have hr : 0 ≤ 1-δ/2 := by linarith
  have hr' : 1-δ/2 < 1 := by linarith
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').eventually
    (gt_mem_nhds he')).exists
  change (1-δ/2)^k < ε/3 at hk
  let y (n : ℕ) := (fun z : ℝ => z*((3-z^2)/2))^[k] (x n)
  let s (n : ℕ) := if 0 < x n then (1:ℝ) else -1
  let b (n : ℕ) := if |x n| ≤ δ then (1:ℝ) else 0
  have hy : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, y n) / (N:ℝ)) atTop (𝓝 0) := by
    simpa only [y, Nat.mul_zero, Nat.zero_add, pow_one] using iterate_moment hx k 0
  filter_upwards [hnear, Metric.tendsto_nhds.mp hy (ε/3) he',
    eventually_gt_atTop (0:ℕ)] with N hb hm hN
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hdiff :
      |(∑ n ∈ Finset.range N, s n) - (∑ n ∈ Finset.range N, y n)| ≤
      (∑ n ∈ Finset.range N, b n) + (N:ℝ)*(1-δ/2)^k := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ n ∈ Finset.range N, |s n - y n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range N, (b n + (1-δ/2)^k) :=
        Finset.sum_le_sum (fun n _ => sign_error (x n) (hbound n) δ hd' k)
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have h := div_le_div_of_nonneg_right hdiff hN'.le
  rw [← abs_of_pos hN'] at h
  rw [← abs_div, sub_div, abs_of_pos hN', add_div, mul_div_cancel_left₀ _ hN'.ne'] at h
  change (∑ n ∈ Finset.range N, b n) / (N:ℝ) < ε/3 at hb
  rw [Real.dist_eq, sub_zero] at hm ⊢
  change |(∑ n ∈ Finset.range N, s n) / (N:ℝ)| < ε
  obtain ⟨hl,hu⟩ := abs_le.mp h
  obtain ⟨hl',hu'⟩ := abs_lt.mp hm
  exact abs_lt.mpr ⟨by linarith only [hl,hl',hb,hk], by linarith only [hu,hu',hb,hk]⟩

lemma half_of_sign_mean {x : ℕ → ℝ} (P : ℕ → Bool) (hp : ∀ n, 0 < x n ↔ P n = true)
    (hm : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, if 0 < x n then (1:ℝ) else -1) / (N:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (((List.range N).countP P : ℕ) : ℝ) / N) atTop (𝓝 (1/2)) := by
  have heq (N : ℕ) : (∑ n ∈ Finset.range N, if 0 < x n then (1:ℝ) else -1) =
      2 * (((List.range N).countP P : ℕ) : ℝ) - N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, List.range_succ, List.countP_append]
      cases h : P n <;> simp [hp n, h] <;> ring
  have h := (hm.add (tendsto_const_nhds (x := (1:ℝ)))).div_const 2
  rw [zero_add] at h
  refine h.congr' ((eventually_gt_atTop (0:ℕ)).mono (fun N hN => ?_))
  rw [heq]
  have hn : (N:ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Under the two hypotheses the limit can in fact be identified. -/
lemma ratio_one (moments : H1) (thin : H2) : Tendsto ratioSeq atTop (𝓝 1) := by
  classical
  -- Determinant comparison and Chebyshev estimate from @anywheredoor, cited above.
  let primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

  have primeAt_mono : Monotone primeAt :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone

  let primeInt (i : ℕ) : ℤ := primeAt i

  have primeInt_mono : Monotone primeInt := by
    intro x y h
    simp only [primeInt]
    exact_mod_cast primeAt_mono h

  let Longer (n : ℕ) : Prop :=
    primeInt (4*n+1) - primeInt (4*n) < primeInt (4*n+3) - primeInt (4*n+2)

  let longerCount (N : ℕ) : ℕ := by
    classical
    exact (List.range N).countP Longer

  have det_eq (n : ℕ) :
      a (n+1) = primeInt (4*n)*primeInt (4*n+3) - primeInt (4*n+1)*primeInt (4*n+2) := by
    have h0 : 4*(n+1)-4 = 4*n := by omega
    have h1 : 4*(n+1)-3 = 4*n+1 := by omega
    have h2 : 4*(n+1)-2 = 4*n+2 := by omega
    have h3 : 4*(n+1)-1 = 4*n+3 := by omega
    simp only [a, if_pos (Nat.succ_pos n), h0, h1, h2, h3, primeInt, primeAt]

  have positive_det_longer {p q r s : ℤ} (hp : 0 ≤ p) (hpq : p ≤ q)
      (hqr : q ≤ r) (hd : 0 < p*s-q*r) : q-p < s-r := by
    by_contra! h
    have h1 : 0 ≤ (q-p)*(r-p) := mul_nonneg (by omega) (by omega)
    have h2 : p*((s-r)-(q-p)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp (by omega)
    nlinarith only [h1, h2, hd]

  have mismatch_increment {p q r s t : ℤ} (hp : 1 ≤ p) (hpq : p ≤ q)
      (hqr : q ≤ r) (hrt : r ≤ t) (hgap : q-p < s-r) (hd : p*s-q*r ≤ 0) :
      1/3 ≤ Real.sqrt (t : ℝ) - Real.sqrt (p : ℝ) := by
    have hu : 1 ≤ (s-r)-(q-p) := by omega
    have h1 : p*1 ≤ p*((s-r)-(q-p)) := mul_le_mul_of_nonneg_left hu (by omega)
    have h2 : (q-p)*(r-p) ≤ (r-p)*(r-p) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hsq : p ≤ (r-p)^2 := by nlinarith only [h1,h2,hd]
    have hreal : (p : ℝ) ≤ ((r : ℝ) - (p : ℝ))^2 := by exact_mod_cast hsq
    have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hr' : (p : ℝ) ≤ (r : ℝ) := by exact_mod_cast hpq.trans hqr
    have hrt' : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hrt
    have hp0 : 0 ≤ (p : ℝ) := by linarith
    have hroot : Real.sqrt (p : ℝ) ≤ (r : ℝ) - (p : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr hr', hreal⟩
    have hone : 1 ≤ Real.sqrt (p : ℝ) :=
      Real.le_sqrt_of_sq_le (by simpa using hp')
    have hbig : (Real.sqrt (p : ℝ) + 1/3)^2 ≤ (t : ℝ) := by
      nlinarith only [Real.sq_sqrt hp0, hone, hroot, hrt']
    linarith only [Real.le_sqrt_of_sq_le hbig]

  let blockRoot (n : ℕ) : ℝ :=
    Real.sqrt (primeAt (4*n) : ℝ)

  have blockRoot_step (n : ℕ) : blockRoot n ≤ blockRoot (n+1) :=
    Real.sqrt_le_sqrt (by exact_mod_cast primeAt_mono (show 4*n ≤ 4*(n+1) by omega))

  have primeAt_one (n : ℕ) : 1 ≤ primeInt n := by
    have h := Nat.add_two_le_nth_prime n
    simp only [primeInt]
    exact_mod_cast (show 1 ≤ primeAt n from (show 1 ≤ n+2 by omega).trans h)

  have a_pos_longer (n : ℕ) (h : 0 < a (n+1)) : Longer n := by
    rw [det_eq] at h
    exact positive_det_longer ((zero_le_one : (0:ℤ) ≤ 1).trans (primeAt_one _))
      (primeInt_mono (by omega)) (primeInt_mono (by omega)) h

  have block_error (n : ℕ) (hL : Longer n) (hA : ¬ 0 < a (n+1)) :
      1/3 ≤ blockRoot (n+1) - blockRoot n := by
    rw [det_eq] at hA
    simpa [blockRoot, primeInt] using mismatch_increment (primeAt_one (4*n))
      (primeInt_mono (show 4*n ≤ 4*n+1 by omega))
      (primeInt_mono (show 4*n+1 ≤ 4*n+2 by omega))
      (primeInt_mono (show 4*n+2 ≤ 4*(n+1) by omega)) hL (le_of_not_gt hA)

  have count_error (N : ℕ) :
      (positiveCount N : ℝ) ≤ longerCount N ∧
        (longerCount N : ℝ) ≤ positiveCount N + 3 * (blockRoot N - blockRoot 0) := by
    classical
    induction N with
    | zero => simp [positiveCount, longerCount]
    | succ n ih =>
      have hnext := blockRoot_step n
      have hA : positiveCount (n+1) =
          positiveCount n + if 0 < a (n+1) then 1 else 0 := by
        unfold positiveCount
        rw [List.range_succ, List.countP_append]
        by_cases h : 0 < a (n+1) <;> simp [h]
      have hL : longerCount (n+1) = longerCount n + if Longer n then 1 else 0 := by
        simp only [longerCount]
        rw [List.range_succ, List.countP_append]
        by_cases h : Longer n <;> simp [h]
      rw [hA, hL]
      by_cases hpos : 0 < a (n+1)
      · have hlong := a_pos_longer n hpos
        rw [if_pos hpos, if_pos hlong]
        push_cast
        constructor <;> linarith only [ih.1, ih.2, hnext]
      · rw [if_neg hpos]
        by_cases hlong : Longer n
        · rw [if_pos hlong]
          push_cast
          have herror := block_error n hlong hpos
          constructor <;> linarith only [ih.1, ih.2, herror]
        · rw [if_neg hlong, add_zero, add_zero]
          exact ⟨ih.1, ih.2.trans (by linarith only [hnext])⟩

  have chebyshev_block (N : ℕ) (hN : 1 ≤ N) :
      blockRoot N / (N : ℝ) ≤
        (7 / Real.log 2) * (Real.log (primeAt (4*N) : ℝ) / blockRoot N) := by
    let p := primeAt (4*N)
    have hp : 2 ≤ p := (show 2 ≤ 4*N+2 by omega).trans (Nat.add_two_le_nth_prime _)
    have hp' : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
    have hp0 : 0 < (p:ℝ) := by linarith
    have hlog : 0 < Real.log (p:ℝ) := Real.log_pos (by linarith)
    have hln2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
    have hpcount : Nat.primeCounting p = 4*N+1 :=
      Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime (4*N)
    have hcount := Chebyshev.pi_ge p
    rw [hpcount] at hcount
    have hcount' := (div_le_iff₀ hlog).mp hcount
    have hlogp1 : Real.log ((p:ℝ)+1) ≤ 2 * Real.log (p:ℝ) := by
      rw [← show Real.log ((p:ℝ)^2) = 2 * Real.log (p:ℝ) by push_cast [Real.log_pow]; norm_num]
      exact Real.log_le_log (by positivity) (by nlinarith)
    have hNp : (0:ℝ) < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hcoef : (4*(N:ℝ)+3) ≤ 7*(N:ℝ) := by
      have : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
      linarith
    have hbound := mul_le_mul_of_nonneg_right hcoef hlog.le
    push_cast at hcount'
    have hfinal : (p:ℝ)*Real.log 2 ≤ 7*(N:ℝ)*Real.log (p:ℝ) := by
      nlinarith only [hcount', hlogp1, hbound]
    change Real.sqrt (p:ℝ) / (N:ℝ) ≤ (7 / Real.log 2) * (Real.log (p:ℝ) / Real.sqrt (p:ℝ))
    rw [div_mul_div_comm, div_le_div_iff₀ hNp
      (mul_pos hln2 (Real.sqrt_pos.mpr hp0))]
    calc
      _ = (Real.sqrt (p:ℝ))^2 * Real.log 2 := by ring
      _ = (p:ℝ) * Real.log 2 := by rw [Real.sq_sqrt hp0.le]
      _ ≤ 7*(N:ℝ)*Real.log (p:ℝ) := hfinal
      _ = _ := by ring

  have blockRoot_div_tendsto :
      Tendsto (fun n : ℕ => blockRoot n / (n:ℝ)) atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ => (primeAt (4*n) : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono (fun n : ℕ => ?_) tendsto_natCast_atTop_atTop
      exact_mod_cast (show n ≤ primeAt (4*n) from
        (show n ≤ 4*n+2 by omega).trans (Nat.add_two_le_nth_prime _))
    have hl : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
      simpa only [Real.sqrt_eq_rpow] using
        (isLittleO_log_rpow_atTop (by norm_num : 0 < (1/2:ℝ))).tendsto_div_nhds_zero
    have hupper : Tendsto (fun n : ℕ => (7 / Real.log 2) *
        (Real.log (primeAt (4*n) : ℝ) / blockRoot n)) atTop (𝓝 0) := by
      simpa [blockRoot] using (hl.comp hp).const_mul (7 / Real.log 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall (fun n => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg n)))
      ((eventually_ge_atTop 1).mono chebyshev_block)

  have normalized_count_error_tendsto :
      Tendsto (fun N : ℕ => ((longerCount N : ℝ) - positiveCount N) / N) atTop (𝓝 0) := by
    have hu : Tendsto (fun N : ℕ => 3 * (blockRoot N / (N : ℝ))) atTop (𝓝 0) := by
      simpa using blockRoot_div_tendsto.const_mul 3
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    · intro N
      exact div_nonneg (sub_nonneg.mpr (count_error N).1) (Nat.cast_nonneg _)
    · intro N
      dsimp only
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hh := (count_error N).2
      have h0 : 0 ≤ blockRoot 0 := Real.sqrt_nonneg _
      linarith

  have longer_proportion_tendsto_iff {L : ℝ} :
      Tendsto (fun N : ℕ => (longerCount N : ℝ) / N) atTop (𝓝 L) ↔
        Tendsto (fun N : ℕ => (positiveCount N : ℝ) / N) atTop (𝓝 L) := by
    constructor
    · intro h
      have hsub := h.sub normalized_count_error_tendsto
      rw [sub_zero] at hsub
      apply hsub.congr' (Eventually.of_forall (fun N => ?_))
      rw [← sub_div]
      congr 1
      ring
    · intro h
      have hadd := h.add normalized_count_error_tendsto
      rw [add_zero] at hadd
      apply hadd.congr' (Eventually.of_forall (fun N => ?_))
      rw [← add_div]
      congr 1
      ring

  have a_ne_zero (n : ℕ) : a (n+1) ≠ 0 := by
    intro hz
    rw [det_eq, sub_eq_zero] at hz
    have heq : primeAt (4*n)*primeAt (4*n+3) = primeAt (4*n+1)*primeAt (4*n+2) := by
      simp only [primeInt] at hz
      exact_mod_cast hz
    have hp : ∀ i, (primeAt i).Prime := Nat.prime_nth_prime
    have hmono : StrictMono primeAt := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have hdvd : primeAt (4*n) ∣ primeAt (4*n+1)*primeAt (4*n+2) := by
      rw [← heq]
      exact dvd_mul_right _ _
    rcases ((hp (4*n)).dvd_mul).mp hdvd with h | h
    · have he := (Nat.dvd_prime_two_le (hp (4*n+1)) (hp (4*n)).two_le).mp h
      exact (hmono (by omega : 4*n < 4*n+1)).ne he
    · have he := (Nat.dvd_prime_two_le (hp (4*n+2)) (hp (4*n)).two_le).mp h
      exact (hmono (by omega : 4*n < 4*n+2)).ne he

  have total_counts (N : ℕ) : positiveCount N + negativeCount N = N := by
    induction N with
    | zero => simp [positiveCount, negativeCount]
    | succ n ih =>
      have hn := a_ne_zero n
      unfold positiveCount negativeCount at ih ⊢
      rw [List.range_succ, List.countP_append, List.countP_append]
      by_cases hpos : 0 < a (n+1)
      · have hneg : ¬ a (n+1) < 0 := by omega
        simp [hpos,hneg]
        omega
      · have hneg : a (n+1) < 0 := by omega
        simp [hpos,hneg]
        omega

  have negativeCount_pos {N : ℕ} (hN : 0 < N) : 0 < negativeCount N := by
    unfold negativeCount
    exact List.countP_pos_iff.mpr ⟨0, List.mem_range.mpr hN, by simp [a_1]⟩

  have ratio_eq_proportion (N : ℕ) (hN : 0 < N) :
      ratioSeq N = ((positiveCount N : ℝ)/N) / (1 - (positiveCount N : ℝ)/N) := by
    have hN' : (N : ℝ) ≠ 0 := by positivity
    have htotal : (positiveCount N : ℝ) + (negativeCount N : ℝ) = (N : ℝ) := by
      exact_mod_cast total_counts N
    have hden : 1 - (positiveCount N : ℝ)/N = (negativeCount N : ℝ)/N := by
      field_simp
      linarith
    rw [hden, div_div_div_cancel_right₀ hN']
    simp [ratioSeq, (negativeCount_pos hN).ne']

  have ratio_limit_of_outer_proportion {L : ℝ} (hL : L < 1)
      (h : Tendsto (fun N : ℕ => (longerCount N : ℝ)/N) atTop (𝓝 L)) :
      Tendsto ratioSeq atTop (𝓝 (L/(1-L))) := by
    have hp := longer_proportion_tendsto_iff.mp h
    have hd : Tendsto (fun N : ℕ => 1 - (positiveCount N : ℝ)/N) atTop (𝓝 (1-L)) :=
      tendsto_const_nhds.sub hp
    exact (hp.div hd (by linarith)).congr' ((eventually_gt_atTop 0).mono
      (fun N hN => (ratio_eq_proportion N hN).symm))

  -- Apply the moment criterion to the outer gaps.
  let u (n : ℕ) : ℝ := (primeInt (4*n+1) - primeInt (4*n) : ℤ)
  let w (n : ℕ) : ℝ := (primeInt (4*n+3) - primeInt (4*n+2) : ℤ)
  let x (n : ℕ) := (w n - u n) / (w n + u n)
  have hmono : StrictMono primeInt := by
    intro i j hij
    have h : primeAt i < primeAt j := Nat.nth_strictMono Nat.infinite_setOfPred_prime hij
    simp only [primeInt]
    exact_mod_cast h
  have hu (n : ℕ) : 0 < u n := by
    exact Int.cast_pos.mpr (sub_pos.mpr (hmono (by omega : 4*n < 4*n+1)))
  have hw (n : ℕ) : 0 < w n := by
    exact Int.cast_pos.mpr (sub_pos.mpr (hmono (by omega : 4*n+2 < 4*n+3)))
  have hd (n : ℕ) : 0 < w n + u n := add_pos (hw n) (hu n)
  have hbound (n : ℕ) : |x n| ≤ 1 := by
    dsimp only [x]
    rw [abs_div, abs_of_pos (hd n), div_le_iff₀ (hd n), one_mul, abs_le]
    constructor <;> linarith only [hu n, hw n]
  have hsign (n : ℕ) : 0 < x n ↔ Longer n := by
    dsimp only [x]
    rw [div_pos_iff_of_pos_right (hd n), sub_pos]
    exact Int.cast_lt
  have hthin : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Finset.range N, if |x n| ≤ δ then (1:ℝ) else 0) / (N:ℝ) < ε := by
    intro ε hε
    obtain ⟨δ,hδ,hδ',he⟩ := thin ε hε
    refine ⟨δ,hδ,hδ',?_⟩
    have heq (n : ℕ) : |x n| ≤ δ ↔ |w n-u n| ≤ δ * (w n+u n) := by
      dsimp only [x]
      rw [abs_div, abs_of_pos (hd n), div_le_iff₀ (hd n)]
    simp only [heq]
    exact he
  have hm := sign_mean (x := x) hbound moments hthin
  have hp := half_of_sign_mean (x := x) (fun n => decide (Longer n))
    (fun n => by simp only [decide_eq_true_eq, hsign n]) hm
  have hr := ratio_limit_of_outer_proportion (L := 1/2) (by norm_num) hp
  norm_num at hr
  exact hr

theorem main : H1 → H2 → OMA.R_OeisA117027_conjecture_R1.H1 := by
  intro moments thin
  exact ⟨1, ratio_one moments thin⟩

end OMA.R_OeisA117027_conjecture_R1_H1_R2
