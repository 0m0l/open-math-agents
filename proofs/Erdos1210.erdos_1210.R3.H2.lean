import OMAReductions.R_Erdos1210_erdos_1210_R3

/-!
# Step `Erdos1210.erdos_1210.R3.H2`

The **middle rough range** of reduction `Erdos1210.erdos_1210.R3`, closed by a Selberg `Λ²`
upper-bound sieve. Write `m = n - a`. This step covers the `a ∈ A` with

* `√n < m < n / log n` (`n < m^2` and `m * log n < n`), and
* every prime factor `p` of `a` exceeds `√m` (`m < p^2`),

and proves that they contribute `O(1)` — uniformly in `n`. The remaining open case of the
problem is `R3.H1` (`m^2 ≤ n`), where the main term `∑_{p<n} 1/p` lives.

## Proof

The file proves the stronger statement `R3_H2_strong`: for every `n` and every `A` whose
`m = n - a` satisfy `m^2 > n` and have all prime factors of `a` exceeding `√m`, the sum
`∑ 1/(n-a)` is `O(1)` — with no coprimality hypothesis and no bound `m·log n < n`. Step
`R3.H2` follows by filtering, since the filter predicate is exactly the step's condition.
The method is the Selberg `Λ²` upper-bound sieve: `window_bound` (constant `C = 20`,
level `z = ⌊y^{1/5}⌋`) bounds one dyadic window of `m`, and the window indices are then
summed, using `m^2 > n` to place them all in `[s, 2s+1]`.

The Selberg `Λ²` machinery (`sieve_quadratic_upper`, `lcm_form_diag`, `selberg_weights`,
`rough_interval_count`, `window_bound`) and the dyadic-window summation (`window_le`,
`sum_inv_le_two`, `R3_H2_strong`, `R3_H2`) were proved for this problem by the owner's team
as the numbered next lemmas of the research plan for this claim (credit: @MBimrose), in
scratch files during those passes, and are reproduced here unchanged so that the step proof
is self-contained. The final bridge `OMA.solution` was written for this file.

Attribution of published ideas: the sieve design follows A. Mellendijk's `selbergSieve`
project, re-proved here from scratch. The device of sieving the rough part inside dyadic
windows (dyadic Brun-Titchmarsh) is the one recorded in @dsquirrel's note on the Erdős 1210
problem page (erdosproblems.com/1210) and used in E. Li, arXiv:2606.17955, Prop. 5.1 and
Lemma 2.2 (sieve on dyadic windows); the smooth/far split of reduction R3 is the one in the
same paper, Lemma 3.3 (bounded-cost dual certificate). Those are related work for the shape
of the argument; every lemma below is proved here from scratch on Mathlib's order and
arithmetic API, with no Mathlib analysis-of-sieves input.

No `sorry`, no `axiom`, no `native_decide`.
-/

/-
# NL6: `Erdos1210.window_bound`

A self-contained Selberg Λ² upper-bound sieve, used to bound the contribution of one dyadic
window `y < n - a ≤ 2y` of the rough range in Erdős Problem 1210.

Layout:
* `sieve_quadratic_upper` (NL1): `#rough ∩ (N, N+y] ≤ y · Σ w_d w_e / lcm(d,e) + (Σ |w_d|)²`.
* `lcm_form_diag` (NL2): the diagonal form of the quadratic bound.
* `selberg_weights` (NL3): the optimal weights, with `|w_d| ≤ d`.
* `sqfree_totient_recip_ge_log` (NL4): `log z ≤ 2 Σ_{k ≤ z squarefree} 1/φ(k)`.
* `rough_interval_count` (NL5): `#rough ∩ (N, N+y] ≤ 2y / log z + z⁴`.
* `window_bound` (NL6), with `z = ⌊y^{1/5}⌋` and constant `C = 20`.
The design follows A. Mellendijk's selbergSieve project, proved from scratch here.
-/

open Finset

namespace Erdos1210

/- ### NL2: the diagonal form of the quadratic bound -/

/-- For `1 ≤ d, e ≤ z`, the totients of the common divisors in `[1, z]` sum to `gcd d e`. -/
lemma sum_totient_common_div (z d e : ℕ) (hd : d ∈ Icc 1 z) (he : e ∈ Icc 1 z) :
    ∑ k ∈ (Icc 1 z).filter (fun k => k ∣ d ∧ k ∣ e), (k.totient : ℝ) = (Nat.gcd d e : ℝ) := by
  have hd' := mem_Icc.mp hd
  have he' := mem_Icc.mp he
  have hset : (Icc 1 z).filter (fun k => k ∣ d ∧ k ∣ e) = (Nat.gcd d e).divisors := by
    ext k
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨h, (Nat.gcd_pos_of_pos_left _ (by omega)).ne'⟩
    · rintro ⟨⟨h1, h2⟩, -⟩
      have := Nat.le_of_dvd (by omega) h1
      have := Nat.pos_of_dvd_of_pos h1 (by omega)
      exact ⟨⟨by omega, by omega⟩, h1, h2⟩
  rw [hset]
  exact_mod_cast Nat.sum_totient (Nat.gcd d e)

lemma inv_lcm_eq (d e : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e) :
    (1 : ℝ) / (Nat.lcm d e : ℝ) = (Nat.gcd d e : ℝ) / ((d : ℝ) * e) := by
  have h := Nat.gcd_mul_lcm d e
  have hl : (Nat.lcm d e : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.lcm_pos (by omega) (by omega)).ne'
  have hg : (Nat.gcd d e : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
  have h' : (Nat.gcd d e : ℝ) * (Nat.lcm d e : ℝ) = (d : ℝ) * e := by exact_mod_cast h
  rw [← h']
  field_simp

theorem lcm_form_diag (z : ℕ) (w : ℕ → ℝ) :
    ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, w d * w e / (Nat.lcm d e : ℝ) =
      ∑ k ∈ Icc 1 z, (k.totient : ℝ) * (∑ d ∈ (Icc 1 z).filter (k ∣ ·), w d / d)^2 := by
  symm
  calc ∑ k ∈ Icc 1 z, (k.totient : ℝ) * (∑ d ∈ (Icc 1 z).filter (k ∣ ·), w d / d)^2
      = ∑ k ∈ Icc 1 z, ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
          (if k ∣ d ∧ k ∣ e then (k.totient : ℝ) else 0) * (w d / d * (w e / e)) := by
        refine sum_congr rfl fun k _ => ?_
        rw [sq, sum_filter, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun d _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun e _ => ?_
        by_cases hd : k ∣ d <;> by_cases he : k ∣ e <;> simp [hd, he]
    _ = ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, ∑ k ∈ Icc 1 z,
          (if k ∣ d ∧ k ∣ e then (k.totient : ℝ) else 0) * (w d / d * (w e / e)) := by
        rw [sum_comm]
        refine sum_congr rfl fun d _ => ?_
        rw [sum_comm]
    _ = ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, w d * w e / (Nat.lcm d e : ℝ) := by
        refine sum_congr rfl fun d hd => ?_
        refine sum_congr rfl fun e he => ?_
        rw [← sum_mul, ← sum_filter, sum_totient_common_div z d e hd he]
        have hd1 := (mem_Icc.mp hd).1
        have he1 := (mem_Icc.mp he).1
        rw [div_eq_mul_one_div (w d * w e), inv_lcm_eq d e hd1 he1]
        have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
        have : (e : ℝ) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
        field_simp

/- ### NL3: Selberg's optimal weights -/

section Weights

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

lemma sum_divisors_moebius_real (t : ℕ) :
    ∑ s ∈ t.divisors, (μ s : ℝ) = if t = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f t) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at h
  have h' : ((∑ s ∈ t.divisors, μ s : ℤ) : ℝ) = ((if t = 1 then 1 else 0 : ℤ) : ℝ) := by
    rw [h]
  push_cast at h'
  rw [h']

/-- Restricted Möbius inversion kernel on the divisibility order of `[1, z]`. -/
lemma moebius_kernel (z k m : ℕ) (hk : k ∈ Icc 1 z) (hm : m ∈ Icc 1 z) :
    ∑ d ∈ (Icc 1 z).filter (fun d => k ∣ d ∧ d ∣ m), (μ (m / d) : ℝ) =
      if k = m then 1 else 0 := by
  have hk' := mem_Icc.mp hk
  have hm' := mem_Icc.mp hm
  by_cases hkm : k ∣ m
  · obtain ⟨t, rfl⟩ := hkm
    have ht : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · subst h; omega
      · exact h
    have hset : (Icc 1 z).filter (fun d => k ∣ d ∧ d ∣ k * t) = t.divisors.image (k * ·) := by
      ext d
      simp only [mem_filter, mem_Icc, mem_image, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨s, rfl⟩, h3⟩
        refine ⟨s, ⟨?_, ht.ne'⟩, rfl⟩
        exact (Nat.mul_dvd_mul_iff_left (by omega)).mp h3
      · rintro ⟨s, ⟨hs, -⟩, rfl⟩
        have hs0 : 0 < s := Nat.pos_of_dvd_of_pos hs ht
        have : k * s ≤ k * t := Nat.mul_le_mul_left _ (Nat.le_of_dvd ht hs)
        refine ⟨⟨?_, by omega⟩, dvd_mul_right _ _, Nat.mul_dvd_mul_left _ hs⟩
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    rw [hset, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
    have : ∀ s ∈ t.divisors, (μ (k * t / (k * s)) : ℝ) = μ (t / s) := by
      intro s _
      rw [Nat.mul_div_mul_left _ _ (by omega)]
    rw [sum_congr rfl this, Nat.sum_div_divisors t (fun s => (μ s : ℝ)),
      sum_divisors_moebius_real]
    by_cases h1 : t = 1
    · simp [h1]
    · have : k ≠ k * t := by
        intro h
        have : k * 1 = k * t := by simpa using h
        exact h1 (Nat.eq_of_mul_eq_mul_left (by omega) this).symm
      simp [h1, this]
  · have hset : (Icc 1 z).filter (fun d => k ∣ d ∧ d ∣ m) = ∅ := by
      ext d
      simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ h1 h2
      exact hkm (h1.trans h2)
    rw [hset, sum_empty]
    have : k ≠ m := fun h => hkm (h ▸ dvd_rfl)
    simp [this]

/-- `Gs z = ∑_{k ≤ z} μ(k)²/φ(k)`. -/
noncomputable def Gs (z : ℕ) : ℝ := ∑ k ∈ Icc 1 z, (μ k : ℝ) ^ 2 / (k.totient : ℝ)

lemma Gs_eq (z : ℕ) : Gs z = ∑ k ∈ (Icc 1 z).filter Squarefree, 1 / (k.totient : ℝ) := by
  rw [Gs, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  have h := (moebius_sq (n := k))
  have h' : ((μ k : ℤ) : ℝ) ^ 2 = ((if Squarefree k then 1 else 0 : ℤ) : ℝ) := by
    rw [← h]; push_cast; ring
  rw [h']
  split_ifs <;> simp

lemma Gs_pos (z : ℕ) (hz : 1 ≤ z) : 0 < Gs z := by
  rw [Gs]
  have h1 : (1 : ℕ) ∈ Icc 1 z := mem_Icc.mpr ⟨le_rfl, hz⟩
  have hnn : ∀ k ∈ Icc 1 z, 0 ≤ (μ k : ℝ) ^ 2 / (k.totient : ℝ) := fun k _ =>
    div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have := single_le_sum hnn h1
  simp at this
  linarith

/-- The diagonal variables `u_k = μ(k) / (φ(k) G)`. -/
noncomputable def uS (z k : ℕ) : ℝ := (μ k : ℝ) / ((k.totient : ℝ) * Gs z)

/-- The Selberg weights `w_d = d Σ_{d ∣ k ≤ z} μ(k/d) u_k`. -/
noncomputable def wS (z d : ℕ) : ℝ :=
  (d : ℝ) * ∑ k ∈ (Icc 1 z).filter (d ∣ ·), (μ (k / d) : ℝ) * uS z k

lemma abs_moebius_real (k : ℕ) : |(μ k : ℝ)| = (μ k : ℝ) ^ 2 := by
  have h1 := (abs_moebius (n := k))
  have h2 := (moebius_sq (n := k))
  have : |((μ k : ℤ) : ℝ)| = ((|μ k| : ℤ) : ℝ) := by push_cast; rfl
  rw [this, h1]
  have : ((μ k : ℤ) : ℝ) ^ 2 = ((μ k ^ 2 : ℤ) : ℝ) := by push_cast; rfl
  rw [this, h2]

lemma sum_abs_uS (z : ℕ) (hz : 1 ≤ z) : ∑ k ∈ Icc 1 z, |uS z k| = 1 := by
  have hG := Gs_pos z hz
  have : ∀ k ∈ Icc 1 z, |uS z k| = (μ k : ℝ) ^ 2 / (k.totient : ℝ) / Gs z := by
    intro k hk
    have hk1 := (mem_Icc.mp hk).1
    have hφ : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    rw [uS, abs_div, abs_moebius_real, abs_of_pos (mul_pos hφ hG)]
    field_simp
  rw [sum_congr rfl this, ← sum_div, ← Gs, div_self hG.ne']

lemma wS_one (z : ℕ) (hz : 1 ≤ z) : wS z 1 = 1 := by
  have hG := Gs_pos z hz
  rw [wS]
  simp only [Nat.cast_one, one_mul, one_dvd, Nat.div_one]
  rw [filter_true_of_mem (fun _ _ => trivial)]
  have : ∀ k ∈ Icc 1 z, (μ k : ℝ) * uS z k = (μ k : ℝ) ^ 2 / (k.totient : ℝ) / Gs z := by
    intro k hk
    have hk1 := (mem_Icc.mp hk).1
    have hφ : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    rw [uS]
    field_simp
  rw [sum_congr rfl this, ← sum_div, ← Gs, div_self hG.ne']

lemma abs_wS_le (z : ℕ) (hz : 1 ≤ z) (d : ℕ) : |wS z d| ≤ d := by
  rw [wS, abs_mul, Nat.abs_cast]
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have : |∑ k ∈ (Icc 1 z).filter (d ∣ ·), (μ (k / d) : ℝ) * uS z k| ≤ 1 := by
    calc |∑ k ∈ (Icc 1 z).filter (d ∣ ·), (μ (k / d) : ℝ) * uS z k|
        ≤ ∑ k ∈ (Icc 1 z).filter (d ∣ ·), |(μ (k / d) : ℝ) * uS z k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ (Icc 1 z).filter (d ∣ ·), |uS z k| := by
          refine sum_le_sum fun k _ => ?_
          rw [abs_mul]
          have h1 : |(μ (k / d) : ℝ)| ≤ 1 := by
            have := (abs_moebius_le_one (n := k / d))
            exact_mod_cast this
          exact mul_le_of_le_one_left (abs_nonneg _) h1
      _ ≤ ∑ k ∈ Icc 1 z, |uS z k| :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
      _ = 1 := sum_abs_uS z hz
  nlinarith

lemma wS_inv (z k : ℕ) (hk : k ∈ Icc 1 z) :
    ∑ d ∈ (Icc 1 z).filter (k ∣ ·), wS z d / d = uS z k := by
  have step1 : ∀ d ∈ (Icc 1 z).filter (k ∣ ·), wS z d / d =
      ∑ m ∈ Icc 1 z, if d ∣ m then (μ (m / d) : ℝ) * uS z m else 0 := by
    intro d hd
    have hd1 := (mem_Icc.mp (mem_filter.mp hd).1).1
    have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    rw [wS, mul_div_cancel_left₀ _ this, sum_filter]
  rw [sum_congr rfl step1, sum_comm]
  have step2 : ∀ m ∈ Icc 1 z,
      (∑ d ∈ (Icc 1 z).filter (k ∣ ·), if d ∣ m then (μ (m / d) : ℝ) * uS z m else 0) =
      (if k = m then 1 else 0) * uS z m := by
    intro m hm
    rw [← moebius_kernel z k m hk hm, sum_mul, sum_filter, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    by_cases h1 : k ∣ d <;> by_cases h2 : d ∣ m <;> simp [h1, h2]
  rw [sum_congr rfl step2]
  simp [ite_mul, hk]

/-- NL3. -/
lemma selberg_weights (z : ℕ) (hz : 1 ≤ z) :
    ∃ w : ℕ → ℝ, w 1 = 1 ∧ (∀ d, |w d| ≤ d) ∧
      ∑ k ∈ Icc 1 z, (k.totient : ℝ) * (∑ d ∈ (Icc 1 z).filter (k ∣ ·), w d / d)^2
        ≤ 1 / ∑ k ∈ (Icc 1 z).filter Squarefree, 1/(k.totient : ℝ) := by
  refine ⟨wS z, wS_one z hz, abs_wS_le z hz, le_of_eq ?_⟩
  have hG := Gs_pos z hz
  rw [← Gs_eq]
  have : ∀ k ∈ Icc 1 z, (k.totient : ℝ) * (∑ d ∈ (Icc 1 z).filter (k ∣ ·), wS z d / d)^2
      = (μ k : ℝ) ^ 2 / (k.totient : ℝ) / Gs z ^ 2 := by
    intro k hk
    have hk1 := (mem_Icc.mp hk).1
    have hφ : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    rw [wS_inv z k hk, uS]
    field_simp
  rw [sum_congr rfl this, ← sum_div, ← Gs]
  field_simp

end Weights

/- ### NL4: the lower bound for the Selberg denominator -/

lemma log_le_sum_inv (z : ℕ) : Real.log z ≤ ∑ m ∈ Icc 1 z, 1 / (m : ℝ) := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · simp
  have h1 := log_add_one_le_harmonic z
  have h2 : Real.log z ≤ Real.log ↑(z + 1) :=
    Real.log_le_log (by exact_mod_cast hz) (by push_cast; linarith)
  rw [harmonic_eq_sum_Icc] at h1
  push_cast at h1 h2
  simp only [one_div]
  linarith

lemma sum_inv_sq_le_two (z : ℕ) : ∑ r ∈ Icc 1 z, 1 / ((r : ℝ) ^ 2) ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (z + 1)
  have hs : Ioo 0 (z + 1) = Icc 1 z := by
    ext r; simp only [mem_Ioo, mem_Icc]; omega
  rw [hs] at h
  simp only [one_div]
  norm_num at h
  exact h

/-- NL4. Write `m = r² s` with `s` squarefree; then `Σ 1/m ≤ (Σ_s 1/s)(Σ_r 1/r²)`. -/
lemma sqfree_totient_recip_ge_log (z : ℕ) (_hz : 1 ≤ z) :
    Real.log z ≤ 2 * ∑ k ∈ (Icc 1 z).filter Squarefree, 1/(k.totient : ℝ) := by
  classical
  let S := (Icc 1 z).filter Squarefree
  let f : ℕ × ℕ → ℝ := fun x => 1 / (x.1 : ℝ) * (1 / ((x.2 : ℝ) ^ 2))
  have hspec := fun m => Classical.choose_spec (Classical.choose_spec (Nat.sq_mul_squarefree m))
  let sOf : ℕ → ℕ := fun m => Classical.choose (Nat.sq_mul_squarefree m)
  let rOf : ℕ → ℕ := fun m => Classical.choose (Classical.choose_spec (Nat.sq_mul_squarefree m))
  have hsr : ∀ m, rOf m ^ 2 * sOf m = m ∧ Squarefree (sOf m) := hspec
  let p : ℕ → ℕ × ℕ := fun m => (sOf m, rOf m)
  have hpinj : ∀ a ∈ Icc 1 z, ∀ b ∈ Icc 1 z, p a = p b → a = b := by
    intro a _ b _ h
    have h1 : sOf a = sOf b := congrArg Prod.fst h
    have h2 : rOf a = rOf b := congrArg Prod.snd h
    rw [← (hsr a).1, ← (hsr b).1, h1, h2]
  have hpmem : ∀ m ∈ Icc 1 z, p m ∈ S ×ˢ Icc 1 z := by
    intro m hm
    have hm' := mem_Icc.mp hm
    obtain ⟨he, hsq⟩ := hsr m
    have hs0 : sOf m ≠ 0 := by intro h; rw [h] at he; simp at he; omega
    have hr0 : rOf m ≠ 0 := by intro h; rw [h] at he; simp at he; omega
    have hs_le : sOf m ≤ m := by
      calc sOf m ≤ rOf m ^ 2 * sOf m :=
            Nat.le_mul_of_pos_left _ (pow_pos (Nat.pos_of_ne_zero hr0) 2)
        _ = m := he
    have hr_le : rOf m ≤ m := by
      calc rOf m ≤ rOf m ^ 2 := Nat.le_self_pow (by norm_num) _
        _ ≤ rOf m ^ 2 * sOf m := Nat.le_mul_of_pos_right _ (by omega)
        _ = m := he
    simp only [mem_product, S, mem_filter, mem_Icc, p]
    exact ⟨⟨⟨by omega, by omega⟩, hsq⟩, by omega, by omega⟩
  have hfp : ∀ m ∈ Icc 1 z, 1 / (m : ℝ) = f (p m) := by
    intro m _
    simp only [f, p]
    have he : ((rOf m : ℝ) ^ 2 * (sOf m : ℝ)) = m := by exact_mod_cast (hsr m).1
    rw [← he]
    field_simp
  have hf_nn : ∀ x, 0 ≤ f x := fun x => by positivity
  calc Real.log z ≤ ∑ m ∈ Icc 1 z, 1 / (m : ℝ) := log_le_sum_inv z
    _ = ∑ m ∈ Icc 1 z, f (p m) := sum_congr rfl hfp
    _ = ∑ x ∈ (Icc 1 z).image p, f x := (sum_image hpinj).symm
    _ ≤ ∑ x ∈ S ×ˢ Icc 1 z, f x := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hf_nn x)
        intro x hx
        obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
        exact hpmem m hm
    _ = ∑ s ∈ S, 1 / (s : ℝ) * ∑ r ∈ Icc 1 z, 1 / ((r : ℝ) ^ 2) := by
        rw [sum_product]
        refine sum_congr rfl fun s _ => ?_
        rw [mul_sum]
    _ ≤ ∑ s ∈ S, 1 / (s : ℝ) * 2 := by
        refine sum_le_sum fun s _ => ?_
        exact mul_le_mul_of_nonneg_left (sum_inv_sq_le_two z) (by positivity)
    _ ≤ ∑ s ∈ S, 1 / (s.totient : ℝ) * 2 := by
        refine sum_le_sum fun s hs => ?_
        have hs1 := (mem_Icc.mp (mem_filter.mp hs).1).1
        have hφ : (0 : ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
        have hle : (s.totient : ℝ) ≤ s := by exact_mod_cast Nat.totient_le s
        have : 1 / (s : ℝ) ≤ 1 / (s.totient : ℝ) := one_div_le_one_div_of_le hφ hle
        linarith
    _ = 2 * ∑ k ∈ (Icc 1 z).filter Squarefree, 1/(k.totient : ℝ) := by
        rw [← sum_mul, mul_comm]

/- ### NL1: the quadratic upper bound -/

/-- `x` has no prime factor `≤ z` (the standard notion of being `z`-rough). -/
def rough (z x : ℕ) : Prop := ∀ p, p.Prime → p ∣ x → z < p

lemma rough_dvd_eq_one {z x d : ℕ} (hx : rough z x) (hd : d ∈ Icc 1 z) (hdx : d ∣ x) :
    d = 1 := by
  by_contra h
  have hd' := mem_Icc.mp hd
  have hp := Nat.minFac_prime h
  have h1 := hx _ hp ((Nat.minFac_dvd d).trans hdx)
  have h2 := Nat.minFac_le (show 0 < d by omega)
  omega

lemma card_filter_dvd_Ioc (N y m : ℕ) :
    ((Ioc N (N + y)).filter (m ∣ ·)).card + N / m = (N + y) / m := by
  have hu : Ioc 0 N ∪ Ioc N (N + y) = Ioc 0 (N + y) :=
    Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.le_add_right _ _)
  have hdisj : Disjoint (Ioc 0 N) (Ioc N (N + y)) := by
    rw [disjoint_left]
    intro a ha hb
    simp only [mem_Ioc] at ha hb
    omega
  rw [← Nat.Ioc_filter_dvd_card_eq_div, ← Nat.Ioc_filter_dvd_card_eq_div, ← hu, filter_union,
    card_union_of_disjoint (disjoint_filter_filter hdisj), add_comm]

lemma abs_card_filter_dvd_sub (N y m : ℕ) (hm : 1 ≤ m) :
    |(((Ioc N (N + y)).filter (m ∣ ·)).card : ℝ) - (y : ℝ) / m| ≤ 1 := by
  have h := card_filter_dvd_Ioc N y m
  set c := ((Ioc N (N + y)).filter (m ∣ ·)).card
  have h1 := Nat.div_add_mod (N + y) m
  have h2 := Nat.div_add_mod N m
  have h3 := Nat.mod_lt (N + y) (show m > 0 by omega)
  have h4 := Nat.mod_lt N (show m > 0 by omega)
  set q1 := (N + y) / m
  set q0 := N / m
  set r1 := (N + y) % m
  set r0 := N % m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e1 : (m : ℝ) * q1 + r1 = N + y := by exact_mod_cast h1
  have e2 : (m : ℝ) * q0 + r0 = N := by exact_mod_cast h2
  have e3 : (c : ℝ) + q0 = q1 := by exact_mod_cast h
  have i1 : (r1 : ℝ) < m := by exact_mod_cast h3
  have i2 : (r0 : ℝ) < m := by exact_mod_cast h4
  have j1 : (0 : ℝ) ≤ r1 := Nat.cast_nonneg _
  have j2 : (0 : ℝ) ≤ r0 := Nat.cast_nonneg _
  have key : (c : ℝ) - y / m = (r0 - r1) / m := by
    field_simp
    nlinarith
  rw [key, abs_div, abs_of_pos hm', div_le_one hm', abs_le]
  constructor <;> linarith

open scoped Classical in
/-- NL1. -/
lemma sieve_quadratic_upper (N y z : ℕ) (w : ℕ → ℝ) (hw : w 1 = 1) (hz : 1 ≤ z) :
    (((Ioc N (N+y)).filter (rough z)).card : ℝ) ≤
      y * ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, w d * w e / (Nat.lcm d e : ℝ) +
        (∑ d ∈ Icc 1 z, |w d|)^2 := by
  set I := Ioc N (N + y)
  set D := Icc 1 z
  have h1 : (((I.filter (rough z)).card : ℝ)) ≤
      ∑ x ∈ I, (∑ d ∈ D, if d ∣ x then w d else 0) ^ 2 := by
    rw [card_filter]
    push_cast
    refine sum_le_sum fun x hx => ?_
    split_ifs with hr
    · have : (∑ d ∈ D, if d ∣ x then w d else 0) = w 1 := by
        rw [sum_eq_single (1 : ℕ)]
        · simp
        · intro d hd hd1
          rw [if_neg]
          intro hdx
          exact hd1 (rough_dvd_eq_one hr hd hdx)
        · intro h; exact absurd (mem_Icc.mpr ⟨le_rfl, hz⟩) h
      rw [this, hw]; norm_num
    · exact sq_nonneg _
  have h2 : ∑ x ∈ I, (∑ d ∈ D, if d ∣ x then w d else 0) ^ 2 =
      ∑ d ∈ D, ∑ e ∈ D, w d * w e * ((I.filter (Nat.lcm d e ∣ ·)).card : ℝ) := by
    have : ∀ x ∈ I, (∑ d ∈ D, if d ∣ x then w d else 0) ^ 2 =
        ∑ d ∈ D, ∑ e ∈ D, if Nat.lcm d e ∣ x then w d * w e else 0 := by
      intro x _
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
      by_cases hd : d ∣ x <;> by_cases he : e ∣ x <;> simp [hd, he, Nat.lcm_dvd_iff]
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have h3 : ∀ d ∈ D, ∀ e ∈ D, w d * w e * ((I.filter (Nat.lcm d e ∣ ·)).card : ℝ) ≤
      y * (w d * w e / (Nat.lcm d e : ℝ)) + |w d| * |w e| := by
    intro d hd e he
    have hd1 := (mem_Icc.mp hd).1
    have he1 := (mem_Icc.mp he).1
    have hl : 1 ≤ Nat.lcm d e := Nat.lcm_pos (by omega) (by omega)
    have hb := abs_card_filter_dvd_sub N y (Nat.lcm d e) hl
    set c := ((I.filter (Nat.lcm d e ∣ ·)).card : ℝ)
    set L := (Nat.lcm d e : ℝ)
    have : w d * w e * c = y * (w d * w e / L) + w d * w e * (c - y / L) := by ring
    rw [this]
    have : w d * w e * (c - y / L) ≤ |w d| * |w e| := by
      calc w d * w e * (c - y / L) ≤ |w d * w e * (c - y / L)| := le_abs_self _
        _ = |w d| * |w e| * |c - y / L| := by rw [abs_mul, abs_mul]
        _ ≤ |w d| * |w e| * 1 :=
            mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = |w d| * |w e| := mul_one _
    linarith
  calc (((I.filter (rough z)).card : ℝ)) ≤ _ := h1
    _ = _ := h2
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, (y * (w d * w e / (Nat.lcm d e : ℝ)) + |w d| * |w e|) :=
        sum_le_sum fun d hd => sum_le_sum fun e he => h3 d hd e he
    _ = y * ∑ d ∈ D, ∑ e ∈ D, w d * w e / (Nat.lcm d e : ℝ) + (∑ d ∈ D, |w d|)^2 := by
        rw [sq, sum_mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun d _ => ?_
        rw [mul_sum, ← sum_add_distrib]

/- ### NL5: the rough interval count -/

open scoped Classical in
/-- NL5. -/
theorem rough_interval_count (N y z : ℕ) (hz : 2 ≤ z) :
    (((Ioc N (N+y)).filter (rough z)).card : ℝ) ≤ 2*y / Real.log z + (z:ℝ)^4 := by
  obtain ⟨w, hw1, hwd, hQ⟩ := selberg_weights z (by omega)
  have h1 := sieve_quadratic_upper N y z w hw1 (by omega)
  rw [lcm_form_diag] at h1
  have hlog := sqfree_totient_recip_ge_log z (by omega)
  set G := ∑ k ∈ (Icc 1 z).filter Squarefree, 1/(k.totient : ℝ)
  have hlogz : 0 < Real.log z := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hG : 0 < G := by linarith
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  have hQ' : 1 / G ≤ 2 / Real.log z := by
    rw [div_le_div_iff₀ hG hlogz]; linarith
  have hmain : (y : ℝ) * ∑ k ∈ Icc 1 z, (k.totient : ℝ) *
      (∑ d ∈ (Icc 1 z).filter (k ∣ ·), w d / d)^2 ≤ 2 * y / Real.log z := by
    calc (y : ℝ) * ∑ k ∈ Icc 1 z, (k.totient : ℝ) *
          (∑ d ∈ (Icc 1 z).filter (k ∣ ·), w d / d)^2 ≤ y * (2 / Real.log z) :=
          mul_le_mul_of_nonneg_left (hQ.trans hQ') hy
      _ = 2 * y / Real.log z := by ring
  have hsumw : ∑ d ∈ Icc 1 z, |w d| ≤ (z : ℝ) * z := by
    calc ∑ d ∈ Icc 1 z, |w d| ≤ ∑ d ∈ Icc 1 z, (z : ℝ) := by
          refine sum_le_sum fun d hd => (hwd d).trans ?_
          exact_mod_cast (mem_Icc.mp hd).2
      _ = (z : ℝ) * z := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have hsq : (∑ d ∈ Icc 1 z, |w d|)^2 ≤ (z : ℝ)^4 := by
    have h0 : 0 ≤ ∑ d ∈ Icc 1 z, |w d| := sum_nonneg fun _ _ => abs_nonneg _
    calc (∑ d ∈ Icc 1 z, |w d|)^2 ≤ ((z : ℝ) * z)^2 := pow_le_pow_left₀ h0 hsumw 2
      _ = (z : ℝ)^4 := by ring
  linarith

/- ### NL6: one dyadic window -/

open scoped Classical in
/-- If the rough count bound holds, then the dyadic window bound holds (with `C = 20`). -/
theorem window_bound_of_count
    (hcount : ∀ N y z : ℕ, 2 ≤ z →
      (((Ioc N (N+y)).filter (rough z)).card : ℝ) ≤ 2*y / Real.log z + (z:ℝ)^4) :
    ∃ C : ℝ, ∀ n y : ℕ, 1024 ≤ y → ∀ A : Finset ℕ,
      (∀ a ∈ A, a < n ∧ y < n-a ∧ n-a ≤ 2*y ∧ ∀ p, p.Prime → p ∣ a → n-a < p^2) →
      ∑ a ∈ A, 1/((n:ℝ)-a) ≤ C / Real.log y + C * (y:ℝ)^(-(1/5:ℝ)) := by
  refine ⟨20, fun n y hy A hA => ?_⟩
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hy1024 : (1024 : ℝ) ≤ y := by exact_mod_cast hy
  set t : ℝ := (y : ℝ) ^ (1/5 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hy0 _
  have ht5 : t ^ 5 = y := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
    norm_num
  have ht4 : 4 ≤ t := by
    by_contra h
    push Not at h
    have : t ^ 5 < 4 ^ 5 := pow_lt_pow_left₀ h ht0.le (by norm_num)
    rw [ht5] at this
    norm_num at this
    linarith
  set z : ℕ := ⌊t⌋₊ with hz
  have hz_le : (z : ℝ) ≤ t := Nat.floor_le ht0.le
  have hz_gt : t < z + 1 := Nat.lt_floor_add_one t
  have hz4 : 4 ≤ z := Nat.le_floor (by exact_mod_cast ht4)
  have hz4r : (4 : ℝ) ≤ z := by exact_mod_cast hz4
  -- `z² ≤ y`, so every prime factor of an element of `A` exceeds `z`
  have hz2 : z ^ 2 ≤ y := by
    have : (z : ℝ) ^ 2 ≤ y := by
      rw [← ht5]
      calc (z : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) hz_le 2
        _ ≤ t ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact_mod_cast this
  set N := n - 2 * y - 1
  have hsub : A ⊆ (Ioc N (N + y)).filter (rough z) := by
    intro a ha
    obtain ⟨h1, h2, h3, h4⟩ := hA a ha
    have ha0 : a ≠ 0 := by
      intro h0
      have := h4 2 Nat.prime_two (by rw [h0]; exact dvd_zero 2)
      omega
    rw [mem_filter, mem_Ioc]
    refine ⟨⟨by omega, by omega⟩, fun p hp hpa => ?_⟩
    have hp2 := h4 p hp hpa
    by_contra hpz
    push Not at hpz
    have : p ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left hpz 2
    omega
  have hcard : (A.card : ℝ) ≤ 2 * y / Real.log z + (z : ℝ) ^ 4 := by
    have h1 := hcount N y z (by omega)
    have h2 : (A.card : ℝ) ≤ (((Ioc N (N + y)).filter (rough z)).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    linarith
  have hsum : ∑ a ∈ A, 1/((n:ℝ)-a) ≤ A.card / (y : ℝ) := by
    have : ∀ a ∈ A, 1/((n:ℝ)-a) ≤ 1 / (y : ℝ) := by
      intro a ha
      obtain ⟨h1, h2, -, -⟩ := hA a ha
      have : (n : ℝ) - a = ((n - a : ℕ) : ℝ) := by
        rw [Nat.cast_sub h1.le]
      rw [this]
      exact one_div_le_one_div_of_le hy0 (by exact_mod_cast h2.le)
    calc ∑ a ∈ A, 1/((n:ℝ)-a) ≤ ∑ a ∈ A, 1 / (y : ℝ) := sum_le_sum this
      _ = A.card / (y : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
  -- logarithms: `log y ≤ 10 log z`
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hlogy : Real.log y ≤ 10 * Real.log z := by
    have hzt : t ≤ (z : ℝ) ^ 2 := by nlinarith
    have e1 : Real.log y = 5 * Real.log t := by
      rw [← ht5, Real.log_pow]; norm_num
    have e2 : Real.log t ≤ 2 * Real.log z := by
      have := Real.log_le_log ht0 hzt
      rw [Real.log_pow] at this
      norm_num at this
      linarith
    linarith
  have hlogy0 : 0 < Real.log y := Real.log_pos (by linarith)
  have hA1 : 2 / Real.log z ≤ 20 / Real.log y := by
    rw [div_le_div_iff₀ hlogz hlogy0]
    linarith
  have hA2 : (z : ℝ) ^ 4 / y ≤ (y : ℝ) ^ (-(1/5 : ℝ)) := by
    rw [Real.rpow_neg hy0.le, ← ht, ← ht5]
    have : (z : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by positivity) hz_le 4
    rw [div_le_iff₀ (by positivity)]
    calc (z : ℝ) ^ 4 ≤ t ^ 4 := this
      _ = t⁻¹ * t ^ 5 := by field_simp
  calc ∑ a ∈ A, 1/((n:ℝ)-a) ≤ A.card / (y : ℝ) := hsum
    _ ≤ (2 * y / Real.log z + (z : ℝ) ^ 4) / y := div_le_div_of_nonneg_right hcard hy0.le
    _ = 2 / Real.log z + (z : ℝ) ^ 4 / y := by field_simp
    _ ≤ 20 / Real.log y + 20 * (y : ℝ) ^ (-(1/5 : ℝ)) := by
        have : 0 ≤ (y : ℝ) ^ (-(1/5 : ℝ)) := Real.rpow_nonneg hy0.le _
        linarith

/-- NL6: the single-window bound. -/
theorem window_bound :
    ∃ C : ℝ, ∀ n y : ℕ, 1024 ≤ y → ∀ A : Finset ℕ,
      (∀ a ∈ A, a < n ∧ y < n-a ∧ n-a ≤ 2*y ∧ ∀ p, p.Prime → p ∣ a → n-a < p^2) →
      ∑ a ∈ A, 1/((n:ℝ)-a) ≤ C / Real.log y + C * (y:ℝ)^(-(1/5:ℝ)) :=
  window_bound_of_count rough_interval_count

end Erdos1210

/-
# NL7 (`R3_H2`): the middle rough range of reduction R3, assuming NL6 `window_bound`

Terms with `m = n - a ≤ 1024` force `n < m^2 ≤ 2^20`, so they are bounded by `2^20`.
The remaining terms are split into dyadic windows `2^j < m ≤ 2^(j+1)` with `j ≥ 10`.
Each window costs `O(1/j)` by `window_bound`, and `m^2 > n ≥ m` forces all window
indices `j` to lie in `[s, 2s+1]`, where `s` is the smallest one, so the windows cost `O(1)`.
-/

open Finset

namespace Erdos1210

/-- The statement of NL6 `window_bound`. -/
def WindowBound : Prop :=
  ∃ C : ℝ, ∀ n y : ℕ, 1024 ≤ y → ∀ A : Finset ℕ,
    (∀ a ∈ A, a < n ∧ y < n-a ∧ n-a ≤ 2*y ∧ ∀ p, p.Prime → p ∣ a → n-a < p^2) →
    ∑ a ∈ A, 1/((n:ℝ)-a) ≤ C / Real.log y + C * (y:ℝ)^(-(1/5:ℝ))

/-- `y^(-1/5) ≤ 5 / log y` for `y > 1`. -/
lemma rpow_neg_fifth_le (y : ℝ) (hy : 1 < y) :
    y ^ (-(1/5:ℝ)) ≤ 5 / Real.log y := by
  have hy0 : 0 < y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos hy
  set t := y ^ (1/5:ℝ) with ht
  have htpos : 0 < t := Real.rpow_pos_of_pos hy0 _
  have hlt : Real.log t = (1/5) * Real.log y := Real.log_rpow hy0 _
  have h1 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos htpos
  rw [Real.rpow_neg hy0.le, ← ht, inv_eq_one_div, div_le_div_iff₀ htpos hlog]
  linarith

/-- One dyadic window costs at most `12 |C| / j`. -/
lemma window_le (C : ℝ)
    (hC : ∀ n y : ℕ, 1024 ≤ y → ∀ A : Finset ℕ,
      (∀ a ∈ A, a < n ∧ y < n-a ∧ n-a ≤ 2*y ∧ ∀ p, p.Prime → p ∣ a → n-a < p^2) →
      ∑ a ∈ A, 1/((n:ℝ)-a) ≤ C / Real.log y + C * (y:ℝ)^(-(1/5:ℝ)))
    (n j : ℕ) (hj : 10 ≤ j) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a < n ∧ 2^j < n-a ∧ n-a ≤ 2*2^j ∧
      ∀ p, p.Prime → p ∣ a → n-a < p^2) :
    ∑ a ∈ A, 1/((n:ℝ)-a) ≤ 12 * |C| / j := by
  have hy : 1024 ≤ 2^j := by
    calc 1024 = 2^10 := by norm_num
      _ ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hj
  have h := hC n (2^j) hy A hA
  have hjR : (10:ℝ) ≤ j := by exact_mod_cast hj
  have hyR : (1:ℝ) < ((2^j : ℕ) : ℝ) := by
    have : (1024:ℝ) ≤ ((2^j : ℕ) : ℝ) := by exact_mod_cast hy
    linarith
  have hlog_eq : Real.log ((2^j : ℕ) : ℝ) = j * Real.log 2 := by
    push_cast; rw [Real.log_pow]
  have hl2 := Real.log_two_gt_d9
  have hlog_ge : (j:ℝ) / 2 ≤ Real.log ((2^j : ℕ) : ℝ) := by
    rw [hlog_eq]; nlinarith
  have hlogpos : 0 < Real.log ((2^j : ℕ) : ℝ) := by linarith
  set L := Real.log ((2^j : ℕ) : ℝ)
  have hr := rpow_neg_fifth_le _ hyR
  have hr0 : 0 ≤ ((2^j : ℕ) : ℝ) ^ (-(1/5:ℝ)) := Real.rpow_nonneg (by positivity) _
  have hCa : 0 ≤ |C| := abs_nonneg C
  have e1 : C / L ≤ |C| / L := div_le_div_of_nonneg_right (le_abs_self C) hlogpos.le
  have e2 : C * ((2^j : ℕ) : ℝ) ^ (-(1/5:ℝ)) ≤ |C| * (5 / L) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) hr0).trans
      (mul_le_mul_of_nonneg_left hr hCa)
  have e3 : |C| / L + |C| * (5 / L) = 6 * |C| / L := by ring
  have e4 : 6 * |C| / L ≤ 12 * |C| / j := by
    rw [div_le_div_iff₀ hlogpos (by linarith)]
    nlinarith
  linarith

/-- A set of window indices, all `≥ 10` and pairwise within a factor about two, has
`∑ 1/j ≤ 2`. -/
lemma sum_inv_le_two (S : Finset ℕ) (h10 : ∀ j ∈ S, 10 ≤ j)
    (h2 : ∀ j ∈ S, ∀ k ∈ S, k ≤ 2*j+1) :
    ∑ j ∈ S, (1:ℝ)/j ≤ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  set s := S.min' hne
  have hs : s ∈ S := S.min'_mem hne
  have hs10 : 10 ≤ s := h10 s hs
  have hsub : S ⊆ Icc s (2*s+1) := by
    intro k hk
    exact mem_Icc.mpr ⟨S.min'_le k hk, h2 s hs k hk⟩
  have hcard : (S.card : ℝ) ≤ s + 2 := by
    have := card_le_card hsub
    simp only [Nat.card_Icc] at this
    have : S.card ≤ s + 2 := by omega
    exact_mod_cast this
  have hsR : (10:ℝ) ≤ s := by exact_mod_cast hs10
  calc ∑ j ∈ S, (1:ℝ)/j ≤ ∑ j ∈ S, (1:ℝ)/s := by
        apply sum_le_sum
        intro j hj
        have : (s:ℝ) ≤ j := by exact_mod_cast S.min'_le j hj
        exact one_div_le_one_div_of_le (by linarith) this
    _ = S.card / s := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith

/-- Strong form of `R3_H2`: no coprimality and no upper bound on `n - a` are needed,
only `n < (n-a)^2` and roughness. -/
theorem R3_H2_strong (hW : WindowBound) :
    ∃ K : ℝ, ∀ n : ℕ, ∀ A : Finset ℕ,
      (∀ a ∈ A, a < n ∧ n < (n-a)^2 ∧ ∀ p, p.Prime → p ∣ a → n-a < p^2) →
      ∑ a ∈ A, 1/((n:ℝ)-a) ≤ K := by
  obtain ⟨C, hC⟩ := hW
  refine ⟨2^20 + 24 * |C|, ?_⟩
  intro n A hA
  have hterm : ∀ a ∈ A, ((n:ℝ) - a) = ((n - a : ℕ) : ℝ) := by
    intro a ha
    rw [Nat.cast_sub (hA a ha).1.le]
  rw [← sum_filter_add_sum_filter_not A (fun a => n - a ≤ 1024)]
  -- small part
  have hsmall : ∑ a ∈ A.filter (fun a => n - a ≤ 1024), 1/((n:ℝ)-a) ≤ 2^20 := by
    have hsub : A.filter (fun a => n - a ≤ 1024) ⊆ range (2^20) := by
      intro a ha
      rw [mem_filter] at ha
      obtain ⟨h1, h2, _⟩ := hA a ha.1
      have : (n-a)^2 ≤ 1024^2 := Nat.pow_le_pow_left ha.2 2
      rw [mem_range]
      norm_num at this ⊢
      omega
    calc ∑ a ∈ A.filter (fun a => n - a ≤ 1024), 1/((n:ℝ)-a)
        ≤ ∑ a ∈ A.filter (fun a => n - a ≤ 1024), (1:ℝ) := by
          apply sum_le_sum
          intro a ha
          rw [mem_filter] at ha
          rw [hterm a ha.1]
          have : 1 ≤ n - a := by have := (hA a ha.1).1; omega
          have : (1:ℝ) ≤ ((n - a : ℕ) : ℝ) := by exact_mod_cast this
          rw [div_le_one (by linarith)]
          exact this
      _ = (A.filter (fun a => n - a ≤ 1024)).card := by simp
      _ ≤ ((range (2^20)).card : ℝ) := by exact_mod_cast card_le_card hsub
      _ = 2^20 := by norm_num
  -- big part
  set B := A.filter (fun a => ¬ n - a ≤ 1024) with hB
  set g : ℕ → ℕ := fun a => Nat.log 2 (n - a - 1) with hg
  have hwin : ∀ a ∈ B, 2^(g a) < n - a ∧ n - a ≤ 2 * 2^(g a) ∧ 10 ≤ g a := by
    intro a ha
    rw [hB, mem_filter] at ha
    have hm : 1024 < n - a := by omega
    have h1 : 2^(g a) ≤ n - a - 1 := Nat.pow_log_le_self 2 (by omega)
    have h2 : n - a - 1 < 2^(g a).succ := Nat.lt_pow_succ_log_self (by norm_num) _
    rw [pow_succ] at h2
    refine ⟨by omega, by omega, ?_⟩
    have h3 : 2^10 < 2^((g a) + 1) := by rw [pow_succ]; omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
    omega
  have hfib := sum_fiberwise_of_maps_to (s := B) (t := B.image g) (g := g)
    (f := fun a => 1/((n:ℝ)-a)) (fun a ha => mem_image_of_mem g ha)
  have hbig : ∑ a ∈ B, 1/((n:ℝ)-a) ≤ 24 * |C| := by
    rw [← hfib]
    have hS10 : ∀ j ∈ B.image g, 10 ≤ j := by
      intro j hj
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
      exact (hwin a ha).2.2
    have hS2 : ∀ j ∈ B.image g, ∀ k ∈ B.image g, k ≤ 2*j+1 := by
      intro j hj k hk
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hk
      obtain ⟨ha1, ha2, _⟩ := hwin a ha
      obtain ⟨hb1, _, _⟩ := hwin b hb
      have hAa := hA a (mem_filter.mp ha).1
      have hAb := hA b (mem_filter.mp hb).1
      have hnb : 2^(g b) < n := by omega
      have hsq : (n-a)^2 ≤ (2 * 2^(g a))^2 := Nat.pow_le_pow_left ha2 2
      have heq : (2 * 2^(g a))^2 = 2^(2 * g a + 2) := by ring
      have : 2^(g b) < 2^(2 * g a + 2) := by omega
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp this
      omega
    calc ∑ j ∈ B.image g, ∑ a ∈ B with g a = j, 1/((n:ℝ)-a)
        ≤ ∑ j ∈ B.image g, 12 * |C| * (1/(j:ℝ)) := by
          apply sum_le_sum
          intro j hj
          have := window_le C hC n j (hS10 j hj) (B.filter (fun a => g a = j)) (by
            intro a ha
            rw [mem_filter] at ha
            obtain ⟨w1, w2, _⟩ := hwin a ha.1
            have hAa := hA a (mem_filter.mp ha.1).1
            rw [← ha.2]
            exact ⟨hAa.1, w1, w2, hAa.2.2⟩)
          rw [mul_one_div]
          exact this
      _ = 12 * |C| * ∑ j ∈ B.image g, (1:ℝ)/j := by rw [mul_sum]
      _ ≤ 12 * |C| * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_le_two _ hS10 hS2) (by positivity)
      _ = 24 * |C| := by ring
  linarith

open Classical in
/-- `R3_H2` in the shape of reduction R3's hypothesis H2, i.e. the filtered sum over the
middle rough range (`n < m^2`, `m log n < n`, every prime
factor `p` of `a` has `m < p^2`, with `m = n - a`) is bounded. Coprimality is assumed only
to match the shape; it is not used. -/
theorem R3_H2
    (hW : ∃ C : ℝ, ∀ n y : ℕ, 1024 ≤ y → ∀ A : Finset ℕ,
      (∀ a ∈ A, a < n ∧ y < n-a ∧ n-a ≤ 2*y ∧ ∀ p, p.Prime → p ∣ a → n-a < p^2) →
      ∑ a ∈ A, 1/((n:ℝ)-a) ≤ C / Real.log y + C * (y:ℝ)^(-(1/5:ℝ))) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ A : Finset ℕ,
      (∀ a ∈ A, 1 ≤ a ∧ a < n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.Coprime b) →
      ∑ a ∈ A.filter (fun a : ℕ => n < (n - a)^2 ∧ ((n:ℝ) - a) * Real.log n < n ∧
          ∀ p, p.Prime → p ∣ a → n - a < p^2),
        1/((n:ℝ)-a) ≤ C := by
  obtain ⟨K, hK⟩ := R3_H2_strong hW
  refine ⟨K, fun n A hA _ => hK n _ ?_⟩
  intro a ha
  rw [mem_filter] at ha
  exact ⟨(hA a ha.1).2, ha.2.1, ha.2.2.2⟩

end Erdos1210

open Classical in
/-- Step `R3.H2`: the middle rough range of reduction `Erdos1210.erdos_1210.R3` costs `O(1)`. -/
theorem OMA.solution : OMA.R_Erdos1210_erdos_1210_R3.H2 := by
  obtain ⟨K, hK⟩ := Erdos1210.R3_H2 Erdos1210.window_bound
  refine ⟨K, ?_⟩
  intro n A hA hcop
  have hP : ∀ a ∈ A, n < (n - a) ^ 2 ∧ ((n : ℝ) - a) * Real.log n < n ∧
      ∀ p : ℕ, p.Prime → p ∣ a → n - a < p ^ 2 := by
    intro a ha
    obtain ⟨-, -, h1, h2, h3⟩ := hA a ha
    exact ⟨h1, h2, h3⟩
  have h := hK n A (fun a ha => ⟨(hA a ha).1, (hA a ha).2.1⟩) hcop
  rwa [Finset.filter_true_of_mem hP] at h
