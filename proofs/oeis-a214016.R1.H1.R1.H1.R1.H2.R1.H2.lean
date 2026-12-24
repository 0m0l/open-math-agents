import OMAReductions.R_oeis_a214016_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Proof of oeis-a214016.R1.H1.R1.H1.R1.H2.R1.H2
-- Credit: @Pampasgras

/-!
# Bombieri's large-sieve mean value over primitive characters

With `X = 2^(20k)`: for all large `k`,
`k^8 * sum_{k^16 < q < 2^(9k)} (1/phi(q)) * sum_{chi primitive mod q} |sum_{p < X} chi(p)| <= X`.

Plan of the proof (elementary, no complex analysis):
* `MultLargeSieve`: additive large sieve by duality and Schur's test, Farey spacing, Gauss sums
  of primitive characters, the multiplicative large sieve and its bilinear form.
* `PolyaVinogradov`: the Polya-Vinogradov inequality for primitive characters.
* `VaughanIdentity`: `Lambda = Lambda_{<=U} + mu_{<=V} * log - mu_{<=V} * Lambda_{<=U} * zeta
  + mu_{>V} * Lambda_{>U} * zeta` with `U = V = 2^(2k)`.
* `MV`: the cut `m n < y` of the bilinear term is exactly additive on the integer grid
  `floor (log_2 m^(3y))`, so a finite Fourier expansion removes it at the cost of a logarithm;
  the three other terms are handled by Polya-Vinogradov; dyadic blocks in `m` and dyadic ranges
  of conductors; Abel summation (in sum form, with a fixed cut-off `y`) passes from the von
  Mangoldt sums to the sums over primes.
-/

section
open Finset Real

namespace MultLargeSieve

/-- `e x = exp (2 π i x)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

lemma e_eq (x : ℝ) : e x = Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ)) := by
  unfold e
  congr 1
  push_cast
  ring

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e_eq, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

lemma e_mul_star (x y : ℝ) : e x * star (e y) = e (x - y) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

lemma e_natCast_mul (n : ℕ) (x : ℝ) : e (n * x) = e x ^ n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- A geometric sum of a unimodular `z ≠ 1` over an interval has norm at most `2/‖z - 1‖`. -/
lemma norm_geom_sum_le (z : ℂ) (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (M N : ℕ) :
    ‖∑ n ∈ Ico M (M + N), z ^ n‖ ≤ 2 / ‖z - 1‖ := by
  rw [Finset.sum_Ico_eq_sum_range, show M + N - M = N by omega]
  simp_rw [pow_add]
  rw [← Finset.mul_sum, geom_sum_eq hz1, norm_mul, norm_pow, hz, one_pow, one_mul, norm_div]
  have hz1' : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  refine div_le_div_of_nonneg_right ?_ hz1'.le
  calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num

/-- Jordan on the circle: for `0 < t < 1`, `2 min t (1 - t) ≤ sin (π t)`. -/
lemma sin_pi_ge (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 2 * min t (1 - t) ≤ Real.sin (π * t) := by
  rcases le_total t (1 / 2) with h | h
  · have hx1 : π * t ≤ π / 2 := by nlinarith [Real.pi_pos]
    have hs := Real.mul_le_sin (by positivity) hx1
    have hmin : min t (1 - t) ≤ t := min_le_left _ _
    calc 2 * min t (1 - t) ≤ 2 * t := by linarith
      _ = 2 / π * (π * t) := by field_simp
      _ ≤ _ := hs
  · have hx0 : 0 ≤ π * (1 - t) := by nlinarith [Real.pi_pos]
    have hx1 : π * (1 - t) ≤ π / 2 := by nlinarith [Real.pi_pos]
    have hs := Real.mul_le_sin hx0 hx1
    have hsym : Real.sin (π * t) = Real.sin (π * (1 - t)) := by
      rw [← Real.sin_pi_sub (π * (1 - t))]
      congr 1
      ring
    have hmin : min t (1 - t) ≤ 1 - t := min_le_right _ _
    rw [hsym]
    calc 2 * min t (1 - t) ≤ 2 * (1 - t) := by linarith
      _ = 2 / π * (π * (1 - t)) := by field_simp
      _ ≤ _ := hs

/-- The Gram kernel: for `0 < |θ| < 1`, `‖Σ_{n ∈ [M, M+N)} e(n θ)‖ ≤ 1 / (2 min |θ| (1 - |θ|))`. -/
lemma kernel_bound (θ : ℝ) (h0 : 0 < min |θ| (1 - |θ|)) (M N : ℕ) :
    ‖∑ n ∈ Ico M (M + N), e (n * θ)‖ ≤ 1 / (2 * min |θ| (1 - |θ|)) := by
  have hpow : ∀ n : ℕ, e (n * θ) = e θ ^ n := fun n => e_natCast_mul n θ
  simp_rw [hpow]
  have ht0 : 0 ≤ |θ| := abs_nonneg θ
  have ht1 : |θ| ≤ 1 := by
    have := min_le_right |θ| (1 - |θ|)
    linarith
  have hsin_abs : |Real.sin (π * θ)| = Real.sin (π * |θ|) := by
    rcases le_total 0 θ with h | h
    · have hθ1 : θ ≤ 1 := by rw [abs_of_nonneg h] at ht1; exact ht1
      rw [abs_of_nonneg h, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hθ1)])
    · have hθ1 : -θ ≤ 1 := by rw [abs_of_nonpos h] at ht1; exact ht1
      rw [abs_of_nonpos h, show π * θ = -(π * -θ) by ring, Real.sin_neg, abs_neg,
        abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (neg_nonneg.mpr h)])
        (by nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hθ1)])
  have hJ := sin_pi_ge |θ| ht0 ht1
  have hnorm1 : ‖e θ - 1‖ = 2 * Real.sin (π * |θ|) := by
    rw [e_eq, Complex.norm_exp_I_mul_ofReal_sub_one,
      show (2 * π * θ : ℝ) / 2 = π * θ by ring, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      hsin_abs]
    norm_num
  have hsinpos : 0 < Real.sin (π * |θ|) := by linarith
  have hz1 : e θ ≠ 1 := by
    intro h
    have h0' : ‖e θ - 1‖ = 0 := by rw [h, sub_self, norm_zero]
    rw [hnorm1] at h0'
    linarith
  calc ‖∑ n ∈ Ico M (M + N), e θ ^ n‖ ≤ 2 / ‖e θ - 1‖ := norm_geom_sum_le _ (norm_e θ) hz1 M N
    _ = 1 / Real.sin (π * |θ|) := by
        rw [hnorm1]
        field_simp
    _ ≤ 1 / (2 * min |θ| (1 - |θ|)) := one_div_le_one_div_of_le (by positivity) hJ

/-- Floor injectivity: separated values in `[δ, 1/2]` have `Σ 1/d ≤ H_K / δ`, `K = ⌊1/(2δ)⌋`. -/
lemma sum_inv_le_harmonic {ι : Type*} (G : Finset ι) (d : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hd : ∀ s ∈ G, δ ≤ d s ∧ d s ≤ 1 / 2)
    (hsep : ∀ s ∈ G, ∀ s' ∈ G, s ≠ s' → δ ≤ |d s - d s'|) :
    ∑ s ∈ G, 1 / d s ≤ (∑ k ∈ Icc 1 ⌊1 / (2 * δ)⌋₊, (1 : ℝ) / k) / δ := by
  have hk1 : ∀ s ∈ G, 1 ≤ ⌊d s / δ⌋₊ := by
    intro s hs
    rw [Nat.one_le_floor_iff, le_div_iff₀ hδ, one_mul]
    exact (hd s hs).1
  have hkK : ∀ s ∈ G, ⌊d s / δ⌋₊ ≤ ⌊1 / (2 * δ)⌋₊ := by
    intro s hs
    apply Nat.floor_le_floor
    rw [div_le_div_iff₀ hδ (by positivity)]
    nlinarith [(hd s hs).2]
  have hinj : ∀ s ∈ G, ∀ s' ∈ G, ⌊d s / δ⌋₊ = ⌊d s' / δ⌋₊ → s = s' := by
    intro s hs s' hs' h
    by_contra hne
    have hsep' := hsep s hs s' hs' hne
    have h1 := Nat.floor_le (div_nonneg (le_trans hδ.le (hd s hs).1) hδ.le)
    have h2 := Nat.lt_floor_add_one (d s / δ)
    have h3 := Nat.floor_le (div_nonneg (le_trans hδ.le (hd s' hs').1) hδ.le)
    have h4 := Nat.lt_floor_add_one (d s' / δ)
    rw [h] at h1 h2
    have h5 : |d s / δ - d s' / δ| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at h5
    linarith
  have hterm : ∀ s ∈ G, 1 / d s ≤ 1 / ((⌊d s / δ⌋₊ : ℝ) * δ) := by
    intro s hs
    have hk : (1 : ℝ) ≤ (⌊d s / δ⌋₊ : ℝ) := by exact_mod_cast hk1 s hs
    have hle : (⌊d s / δ⌋₊ : ℝ) * δ ≤ d s := by
      have := Nat.floor_le (div_nonneg (le_trans hδ.le (hd s hs).1) hδ.le)
      rwa [le_div_iff₀ hδ] at this
    exact one_div_le_one_div_of_le (by positivity) hle
  calc ∑ s ∈ G, 1 / d s ≤ ∑ s ∈ G, 1 / ((⌊d s / δ⌋₊ : ℝ) * δ) := Finset.sum_le_sum hterm
    _ = ∑ k ∈ G.image (fun s => ⌊d s / δ⌋₊), 1 / ((k : ℝ) * δ) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ k ∈ Icc 1 ⌊1 / (2 * δ)⌋₊, 1 / ((k : ℝ) * δ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rw [Finset.mem_image] at hk
          obtain ⟨s, hs, rfl⟩ := hk
          rw [Finset.mem_Icc]
          exact ⟨hk1 s hs, hkK s hs⟩
        · intro k _ _
          positivity
    _ = (∑ k ∈ Icc 1 ⌊1 / (2 * δ)⌋₊, (1 : ℝ) / k) / δ := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        rw [div_div]

lemma harmonic_floor_le (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∑ k ∈ Icc 1 ⌊1 / (2 * δ)⌋₊, (1 : ℝ) / k ≤ 1 + Real.log (1 / δ) := by
  have h := harmonic_le_one_add_log ⌊1 / (2 * δ)⌋₊
  have hh : (harmonic ⌊1 / (2 * δ)⌋₊ : ℝ) = ∑ k ∈ Icc 1 ⌊1 / (2 * δ)⌋₊, (1 : ℝ) / k := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp only [one_div]
  rw [← hh]
  have hlog : Real.log (⌊1 / (2 * δ)⌋₊ : ℝ) ≤ Real.log (1 / δ) := by
    rcases Nat.eq_zero_or_pos ⌊1 / (2 * δ)⌋₊ with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      apply Real.log_nonneg
      rw [le_div_iff₀ hδ, one_mul]
      linarith
    · have hK : (0 : ℝ) < (⌊1 / (2 * δ)⌋₊ : ℝ) := by exact_mod_cast h0
      apply Real.log_le_log hK
      calc (⌊1 / (2 * δ)⌋₊ : ℝ) ≤ 1 / (2 * δ) := Nat.floor_le (by positivity)
        _ ≤ 1 / δ := by
            apply one_div_le_one_div_of_le hδ
            linarith
  linarith

/-- Separation from every integer shift. -/
lemma int_shift_sep (D δ : ℝ) (h1 : δ ≤ |D|) (h2 : δ ≤ 1 - |D|) (m : ℤ) : δ ≤ |D - m| := by
  rcases lt_trichotomy m 0 with hm | hm | hm
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    have := neg_abs_le D
    calc δ ≤ 1 - |D| := h2
      _ ≤ D - m := by linarith
      _ ≤ |D - m| := le_abs_self _
  · rw [hm, Int.cast_zero, sub_zero]
    exact h1
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have := le_abs_self D
    calc δ ≤ 1 - |D| := h2
      _ ≤ m - D := by linarith
      _ ≤ |D - m| := by
          rw [abs_sub_comm]
          exact le_abs_self _

/-- Row sums of the Gram kernel bound. -/
lemma row_sum_le {ι : Type*} [DecidableEq ι] (R : Finset ι) (α : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hsep : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → δ ≤ |α r - α s| ∧ δ ≤ 1 - |α r - α s|)
    (r : ι) (hr : r ∈ R) :
    ∑ s ∈ R.erase r, 1 / min |α r - α s| (1 - |α r - α s|) ≤
      2 * ((1 + Real.log (1 / δ)) / δ) := by
  obtain ⟨x, hx⟩ : ∃ x : ι → ℝ, x = fun s => (α s - α r) - round (α s - α r) := ⟨_, rfl⟩
  have hmem : ∀ s ∈ R.erase r, s ∈ R ∧ s ≠ r := fun s hs =>
    ⟨Finset.mem_of_mem_erase hs, Finset.ne_of_mem_erase hs⟩
  have hsp : ∀ s ∈ R.erase r, δ ≤ |α s - α r| ∧ δ ≤ 1 - |α s - α r| := fun s hs =>
    hsep s (hmem s hs).1 r hr (hmem s hs).2
  have hxlo : ∀ s ∈ R.erase r, δ ≤ |x s| := by
    intro s hs
    rw [hx]
    exact int_shift_sep _ δ (hsp s hs).1 (hsp s hs).2 _
  have hxhi : ∀ s ∈ R.erase r, |x s| ≤ 1 / 2 := by
    intro s _
    rw [hx]
    exact abs_sub_round _
  have hxmin : ∀ s ∈ R.erase r, |x s| ≤ min |α r - α s| (1 - |α r - α s|) := by
    intro s hs
    have hlt : |α s - α r| < 1 := by linarith [(hsp s hs).2]
    rw [abs_sub_comm (α r), hx]
    refine le_min ?_ ?_
    · have := round_le (α s - α r) 0
      simpa using this
    · rcases le_total 0 (α s - α r) with h | h
      · have h1 := round_le (α s - α r) 1
        rw [abs_of_nonneg h]
        calc |α s - α r - (round (α s - α r) : ℝ)| ≤ |α s - α r - ((1 : ℤ) : ℝ)| := h1
          _ = 1 - (α s - α r) := by
              rw [Int.cast_one, abs_of_nonpos (by rw [abs_of_nonneg h] at hlt; linarith)]
              ring
      · have h1 := round_le (α s - α r) (-1)
        rw [abs_of_nonpos h]
        calc |α s - α r - (round (α s - α r) : ℝ)| ≤ |α s - α r - ((-1 : ℤ) : ℝ)| := h1
          _ = 1 - -(α s - α r) := by
              rw [Int.cast_neg, Int.cast_one,
                abs_of_nonneg (by rw [abs_of_nonpos h] at hlt; linarith)]
              ring
  have hxsep : ∀ s ∈ R.erase r, ∀ s' ∈ R.erase r, s ≠ s' → δ ≤ |x s - x s'| := by
    intro s hs s' hs' hne
    have h := hsep s (hmem s hs).1 s' (hmem s' hs').1 hne
    have := int_shift_sep (α s - α s') δ h.1 h.2 (round (α s - α r) - round (α s' - α r))
    rw [hx]
    convert this using 2
    push_cast
    ring
  have hsplit : ∑ s ∈ R.erase r, 1 / min |α r - α s| (1 - |α r - α s|) ≤
      ∑ s ∈ (R.erase r).filter (fun s => 0 < x s), 1 / x s +
      ∑ s ∈ (R.erase r).filter (fun s => ¬ 0 < x s), 1 / (-x s) := by
    rw [← Finset.sum_filter_add_sum_filter_not (R.erase r) (fun s => 0 < x s)]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro s hs
      obtain ⟨hs', hpos⟩ := Finset.mem_filter.mp hs
      have h1 := hxmin s hs'
      rw [abs_of_pos hpos] at h1
      exact one_div_le_one_div_of_le hpos h1
    · apply Finset.sum_le_sum
      intro s hs
      obtain ⟨hs', hneg⟩ := Finset.mem_filter.mp hs
      have hlt : x s < 0 := by
        have h0 := hxlo s hs'
        rcases lt_or_eq_of_le (not_lt.mp hneg) with h | h
        · exact h
        · rw [h, abs_zero] at h0
          linarith
      have h1 := hxmin s hs'
      rw [abs_of_neg hlt] at h1
      exact one_div_le_one_div_of_le (by linarith) h1
  have hP : ∑ s ∈ (R.erase r).filter (fun s => 0 < x s), 1 / x s ≤
      (∑ k ∈ Icc 1 ⌊1 / (2 * δ)⌋₊, (1 : ℝ) / k) / δ := by
    apply sum_inv_le_harmonic _ x δ hδ
    · intro s hs
      obtain ⟨hs', hpos⟩ := Finset.mem_filter.mp hs
      have h1 := hxlo s hs'
      have h2 := hxhi s hs'
      rw [abs_of_pos hpos] at h1 h2
      exact ⟨h1, h2⟩
    · intro s hs s' hs' hne
      exact hxsep s (Finset.mem_of_mem_filter s hs) s' (Finset.mem_of_mem_filter s' hs') hne
  have hN : ∑ s ∈ (R.erase r).filter (fun s => ¬ 0 < x s), 1 / (-x s) ≤
      (∑ k ∈ Icc 1 ⌊1 / (2 * δ)⌋₊, (1 : ℝ) / k) / δ := by
    apply sum_inv_le_harmonic _ (fun s => -x s) δ hδ
    · intro s hs
      obtain ⟨hs', hneg⟩ := Finset.mem_filter.mp hs
      have h1 := hxlo s hs'
      have h2 := hxhi s hs'
      have hlt : x s < 0 := by
        rcases lt_or_eq_of_le (not_lt.mp hneg) with h | h
        · exact h
        · rw [h, abs_zero] at h1
          linarith
      rw [abs_of_neg hlt] at h1 h2
      exact ⟨h1, h2⟩
    · intro s hs s' hs' hne
      have h := hxsep s (Finset.mem_of_mem_filter s hs) s' (Finset.mem_of_mem_filter s' hs') hne
      rw [show -x s - -x s' = -(x s - x s') by ring, abs_neg]
      exact h
  have hH := div_le_div_of_nonneg_right (harmonic_floor_le δ hδ hδ2) hδ.le
  linarith

/-- Duality and Schur's test. -/
lemma duality {ι : Type*} (R : Finset ι) (I : Finset ℕ) (φ : ι → ℕ → ℂ) (a : ℕ → ℂ) (B : ℝ)
    (hB0 : 0 ≤ B) (hB : ∀ r ∈ R, ∑ s ∈ R, ‖∑ n ∈ I, φ r n * star (φ s n)‖ ≤ B) :
    ∑ r ∈ R, ‖∑ n ∈ I, a n * φ r n‖ ^ 2 ≤ B * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  set S : ι → ℂ := fun r => ∑ n ∈ I, a n * φ r n with hS
  set T : ℝ := ∑ r ∈ R, ‖S r‖ ^ 2 with hT
  set A : ℝ := ∑ n ∈ I, ‖a n‖ ^ 2 with hA
  set D : ℕ → ℂ := fun n => ∑ r ∈ R, star (S r) * φ r n with hD
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun _ _ => by positivity)
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun _ _ => by positivity)
  -- T = Σ_n a n D n
  have hTD : (T : ℂ) = ∑ n ∈ I, a n * D n := by
    rw [hT]
    push_cast
    have : ∀ r, ((‖S r‖ : ℝ) : ℂ) ^ 2 = star (S r) * S r := by
      intro r
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    simp_rw [this, hS, Finset.mul_sum, hD]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  -- Σ_n ‖D n‖² ≤ B T
  have hDD : ∑ n ∈ I, ‖D n‖ ^ 2 ≤ B * T := by
    have hexp : ((∑ n ∈ I, ‖D n‖ ^ 2 : ℝ) : ℂ) =
        ∑ r ∈ R, ∑ s ∈ R, star (S r) * S s * ∑ n ∈ I, φ r n * star (φ s n) := by
      push_cast
      have : ∀ n, ((‖D n‖ : ℝ) : ℂ) ^ 2 = D n * star (D n) := by
        intro n
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        ring
      simp_rw [this, hD, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro n _
      ring
    have hnorm : ∑ n ∈ I, ‖D n‖ ^ 2 ≤
        ∑ r ∈ R, ∑ s ∈ R, ‖S r‖ * ‖S s‖ * ‖∑ n ∈ I, φ r n * star (φ s n)‖ := by
      have h1 : ∑ n ∈ I, ‖D n‖ ^ 2 = ‖((∑ n ∈ I, ‖D n‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
        exact Finset.sum_nonneg (fun _ _ => by positivity)
      rw [h1, hexp]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [norm_mul, norm_mul, norm_star]
    have hamgm : ∀ r ∈ R, ∀ s ∈ R, ‖S r‖ * ‖S s‖ * ‖∑ n ∈ I, φ r n * star (φ s n)‖ ≤
        (‖S r‖ ^ 2 / 2) * ‖∑ n ∈ I, φ r n * star (φ s n)‖ +
        (‖S s‖ ^ 2 / 2) * ‖∑ n ∈ I, φ s n * star (φ r n)‖ := by
      intro r _ s _
      have hsym : ‖∑ n ∈ I, φ s n * star (φ r n)‖ = ‖∑ n ∈ I, φ r n * star (φ s n)‖ := by
        rw [← norm_star, star_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro n _
        rw [star_mul, star_star, mul_comm]
      rw [hsym]
      have hk : 0 ≤ ‖∑ n ∈ I, φ r n * star (φ s n)‖ := norm_nonneg _
      have hsq : ‖S r‖ * ‖S s‖ ≤ ‖S r‖ ^ 2 / 2 + ‖S s‖ ^ 2 / 2 := by
        nlinarith [sq_nonneg (‖S r‖ - ‖S s‖)]
      nlinarith [mul_le_mul_of_nonneg_right hsq hk]
    calc ∑ n ∈ I, ‖D n‖ ^ 2
        ≤ ∑ r ∈ R, ∑ s ∈ R, ‖S r‖ * ‖S s‖ * ‖∑ n ∈ I, φ r n * star (φ s n)‖ := hnorm
      _ ≤ ∑ r ∈ R, ∑ s ∈ R, ((‖S r‖ ^ 2 / 2) * ‖∑ n ∈ I, φ r n * star (φ s n)‖ +
          (‖S s‖ ^ 2 / 2) * ‖∑ n ∈ I, φ s n * star (φ r n)‖) :=
          Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => hamgm r hr s hs
      _ = ∑ r ∈ R, (‖S r‖ ^ 2 / 2) * ∑ s ∈ R, ‖∑ n ∈ I, φ r n * star (φ s n)‖ +
          ∑ s ∈ R, (‖S s‖ ^ 2 / 2) * ∑ r ∈ R, ‖∑ n ∈ I, φ s n * star (φ r n)‖ := by
          rw [← Finset.sum_add_distrib]
          simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
          rw [Finset.sum_comm (s := R) (t := R)
            (f := fun r s => ‖S s‖ ^ 2 / 2 * ‖∑ n ∈ I, φ s n * star (φ r n)‖)]
      _ ≤ ∑ r ∈ R, (‖S r‖ ^ 2 / 2) * B + ∑ s ∈ R, (‖S s‖ ^ 2 / 2) * B := by
          gcongr with r hr s hs
          · exact hB r hr
          · exact hB s hs
      _ = B * T := by
          rw [hT, ← Finset.sum_add_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _
          ring
  -- Cauchy–Schwarz
  have hCS : T ^ 2 ≤ A * (B * T) := by
    have h1 : T ≤ ∑ n ∈ I, ‖a n‖ * ‖D n‖ := by
      have : T = ‖(T : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT0]
      rw [this, hTD]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro n _
      rw [norm_mul]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq I (fun n => ‖a n‖) (fun n => ‖D n‖)
    have h3 : T ^ 2 ≤ (∑ n ∈ I, ‖a n‖ * ‖D n‖) ^ 2 := by
      exact pow_le_pow_left₀ hT0 h1 2
    calc T ^ 2 ≤ (∑ n ∈ I, ‖a n‖ * ‖D n‖) ^ 2 := h3
      _ ≤ (∑ n ∈ I, ‖a n‖ ^ 2) * ∑ n ∈ I, ‖D n‖ ^ 2 := h2
      _ ≤ A * (B * T) := mul_le_mul_of_nonneg_left hDD hA0
  rcases eq_or_lt_of_le hT0 with h0 | hpos
  · rw [← h0]
    positivity
  · have h1 : T * T ≤ (B * A) * T := by nlinarith [hCS]
    have h2 := le_of_mul_le_mul_right h1 hpos
    linarith

/-- **Elementary additive large sieve** with a logarithmic loss. -/
theorem weak_large_sieve {ι : Type*} [DecidableEq ι] (R : Finset ι) (α : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2)
    (hsep : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → δ ≤ |α r - α s| ∧ δ ≤ 1 - |α r - α s|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ R, ‖∑ n ∈ Ico M (M + N), a n * e (n * α r)‖ ^ 2 ≤
      (N + (1 + Real.log (1 / δ)) / δ) * ∑ n ∈ Ico M (M + N), ‖a n‖ ^ 2 := by
  have hL0 : 0 ≤ (1 + Real.log (1 / δ)) / δ := by
    apply div_nonneg _ hδ.le
    have : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ, one_mul]; linarith)
    linarith
  refine duality R (Ico M (M + N)) (fun r n => e (n * α r)) a _ (by positivity) ?_
  intro r hr
  rw [← Finset.add_sum_erase R _ hr]
  have hdiag : ‖∑ n ∈ Ico M (M + N), e (n * α r) * star (e (n * α r))‖ = N := by
    have h1 : ∀ n : ℕ, e (n * α r) * star (e (n * α r)) = 1 := by
      intro n
      rw [e_mul_star, sub_self]
      unfold e
      simp
    rw [Finset.sum_congr rfl (fun n _ => h1 n), Finset.sum_const, Nat.card_Ico,
      Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one, Complex.norm_natCast]
  have hoff : ∑ s ∈ R.erase r, ‖∑ n ∈ Ico M (M + N), e (n * α r) * star (e (n * α s))‖ ≤
      (1 + Real.log (1 / δ)) / δ := by
    calc _ ≤ ∑ s ∈ R.erase r, 1 / (2 * min |α r - α s| (1 - |α r - α s|)) := by
          apply Finset.sum_le_sum
          intro s hs
          have hsR := Finset.mem_of_mem_erase hs
          have hsr := Finset.ne_of_mem_erase hs
          have hsp := hsep r hr s hsR (Ne.symm hsr)
          have hpos : 0 < min |α r - α s| (1 - |α r - α s|) :=
            lt_of_lt_of_le hδ (le_min hsp.1 hsp.2)
          have h1 : ∀ n : ℕ, e (n * α r) * star (e (n * α s)) = e (n * (α r - α s)) := by
            intro n
            rw [e_mul_star]
            congr 1
            ring
          rw [Finset.sum_congr rfl (fun n _ => h1 n)]
          exact kernel_bound (α r - α s) hpos M N
      _ = (1 / 2) * ∑ s ∈ R.erase r, 1 / min |α r - α s| (1 - |α r - α s|) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          rw [one_div_mul_one_div]
      _ ≤ (1 / 2) * (2 * ((1 + Real.log (1 / δ)) / δ)) := by
          gcongr
          exact row_sum_le R α δ hδ hδ2 hsep r hr
      _ = (1 + Real.log (1 / δ)) / δ := by ring
  change ‖∑ n ∈ Ico M (M + N), e (n * α r) * star (e (n * α r))‖ +
      ∑ s ∈ R.erase r, ‖∑ n ∈ Ico M (M + N), e (n * α r) * star (e (n * α s))‖ ≤ _
  linarith

theorem gaussSum_mul_gaussSum_inv {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (ψ : AddChar (ZMod q) ℂ) (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ * gaussSum χ⁻¹ ψ⁻¹ = q := by
  have hχ' : (χ⁻¹).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hχ
  have hsum : ∀ b : ZMod q, ∑ a : ZMod q, ψ (a * b) = if b = 0 then (q : ℂ) else 0 := by
    intro b
    rw [AddChar.sum_mulShift b hψ, ZMod.card]
    split_ifs <;> simp
  have key : ∑ a : ZMod q, gaussSum χ (ψ.mulShift a) * gaussSum χ⁻¹ (ψ⁻¹.mulShift a)
      = ∑ x : ZMod q, χ x * χ⁻¹ x * (q : ℂ) := by
    calc ∑ a : ZMod q, gaussSum χ (ψ.mulShift a) * gaussSum χ⁻¹ (ψ⁻¹.mulShift a)
        = ∑ x : ZMod q, ∑ y : ZMod q, ∑ a : ZMod q, χ x * χ⁻¹ y * ψ (a * (x - y)) := by
          simp only [gaussSum, AddChar.mulShift_apply, AddChar.inv_apply, Finset.sum_mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          apply Finset.sum_congr rfl
          intro a _
          rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
          ring
      _ = ∑ x : ZMod q, χ x * χ⁻¹ x * (q : ℂ) := by
          apply Finset.sum_congr rfl
          intro x _
          simp only [← Finset.mul_sum, hsum, sub_eq_zero, mul_ite, mul_zero]
          rw [Finset.sum_ite_eq]
          simp
  have hleft : ∑ a : ZMod q, gaussSum χ (ψ.mulShift a) * gaussSum χ⁻¹ (ψ⁻¹.mulShift a)
      = (gaussSum χ ψ * gaussSum χ⁻¹ ψ⁻¹) * ∑ x : ZMod q, χ x * χ⁻¹ x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [gaussSum_mulShift_of_isPrimitive ψ hχ a, gaussSum_mulShift_of_isPrimitive ψ⁻¹ hχ' a,
      inv_inv]
    ring
  have hunits : ∑ x : ZMod q, χ x * χ⁻¹ x = (q.totient : ℂ) := by
    have h1 : ∀ x : ZMod q, χ x * χ⁻¹ x = (1 : DirichletCharacter ℂ q) x := by
      intro x
      rw [mul_comm]
      exact congrArg (fun φ : DirichletCharacter ℂ q => φ x) (MulChar.inv_mul χ)
    simp only [h1]
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  rw [hleft, hunits] at key
  rw [← Finset.sum_mul, hunits, mul_comm (q.totient : ℂ)] at key
  exact mul_right_cancel₀ hφ key

theorem norm_gaussSum_sq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ (ZMod.stdAddChar (N := q))‖ ^ 2 = q := by
  have h := gaussSum_mul_gaussSum_inv hχ ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar q)
  rw [← star_gaussSum_eq] at h
  rw [RCLike.star_def, RCLike.mul_conj] at h
  have h3 : ((‖gaussSum χ (ZMod.stdAddChar (N := q))‖ ^ 2 : ℝ) : ℂ) = ((q : ℝ) : ℂ) := by
    push_cast
    exact h
  exact Complex.ofReal_injective h3

/-! ### The multiplicative large sieve -/

/-- `stdAddChar` in terms of `e`. -/
lemma stdAddChar_mul_eq_e (q : ℕ) [NeZero q] (n j : ℕ) :
    ZMod.stdAddChar ((n : ZMod q) * (j : ZMod q)) = e (n * ((j : ℝ) / q)) := by
  have h := ZMod.stdAddChar_coe (N := q) ((n * j : ℕ) : ℤ)
  push_cast at h
  rw [h, e]
  congr 1
  push_cast
  ring

lemma sum_zmod_eq_sum_range (q : ℕ) [NeZero q] (F : ZMod q → ℂ) :
    ∑ a : ZMod q, F a = ∑ j ∈ range q, F (j : ZMod q) := by
  symm
  refine Finset.sum_bij (fun (j : ℕ) (_ : j ∈ range q) => ((j : ℕ) : ZMod q)) ?_ ?_ ?_ ?_
  · intro j _
    exact mem_univ _
  · intro j1 h1 j2 h2 h
    rw [mem_range] at h1 h2
    have h' := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt h1, ZMod.val_cast_of_lt h2] at h'
  · intro a _
    exact ⟨a.val, mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
  · intro j _
    rfl

/-- Gauss expansion of a twisted sum by a primitive character. -/
lemma gauss_expand (q : ℕ) [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (M N : ℕ) (a : ℕ → ℂ) :
    (∑ n ∈ Ico M (M + N), a n * χ n) * gaussSum χ⁻¹ (ZMod.stdAddChar (N := q)) =
      ∑ j ∈ range q, χ⁻¹ (j : ZMod q) * ∑ n ∈ Ico M (M + N), a n * e (n * ((j : ℝ) / q)) := by
  have hχ' : (χ⁻¹).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hχ
  have hexp : ∀ n : ℕ, χ n * gaussSum χ⁻¹ (ZMod.stdAddChar (N := q)) =
      ∑ j ∈ range q, χ⁻¹ (j : ZMod q) * e (n * ((j : ℝ) / q)) := by
    intro n
    have h := gaussSum_mulShift_of_isPrimitive (ZMod.stdAddChar (N := q)) hχ' (n : ZMod q)
    rw [inv_inv] at h
    rw [← h, gaussSum, sum_zmod_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp only [AddChar.mulShift_apply, stdAddChar_mul_eq_e]
  rw [Finset.sum_mul]
  simp_rw [mul_assoc, hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro n _
  ring

lemma star_char_unit {q : ℕ} [NeZero q] {c : ZMod q} (hc : IsUnit c)
    (χ : DirichletCharacter ℂ q) : star (χ c) = χ c⁻¹ := by
  rw [MulChar.star_apply', MulChar.inv_apply]
  congr 1
  obtain ⟨u, rfl⟩ := hc
  rw [Ring.inverse_unit, ZMod.inv_coe_unit]

/-- Orthogonality of characters in the form `Σ_χ star(χ k) χ j`. -/
lemma char_orth (q : ℕ) [NeZero q] (j k : ℕ) (hj : j < q) (hk : k < q) :
    ∑ χ : DirichletCharacter ℂ q, star (χ (k : ZMod q)) * χ (j : ZMod q) =
      if Nat.Coprime k q ∧ j = k then (q.totient : ℂ) else 0 := by
  by_cases hk' : Nat.Coprime k q
  · have hu : IsUnit (k : ZMod q) := (ZMod.isUnit_iff_coprime k q).mpr hk'
    simp_rw [star_char_unit hu]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (j : ZMod q)]
    by_cases hjk : j = k
    · subst hjk
      simp [hk']
    · have hne : (k : ZMod q) ≠ (j : ZMod q) := by
        intro h
        have h' := congrArg ZMod.val h
        rw [ZMod.val_cast_of_lt hk, ZMod.val_cast_of_lt hj] at h'
        exact hjk h'.symm
      rw [if_neg hne, if_neg (fun h => hjk h.2)]
  · have hnu : ¬ IsUnit (k : ZMod q) := fun h => hk' ((ZMod.isUnit_iff_coprime k q).mp h)
    rw [if_neg (fun h => hk' h.1)]
    apply Finset.sum_eq_zero
    intro χ _
    rw [MulChar.map_nonunit χ hnu, star_zero, zero_mul]

/-- Parseval for Dirichlet characters, with residues represented in `[0, q)`. -/
lemma char_parseval (q : ℕ) [NeZero q] (f : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ j ∈ range q, χ (j : ZMod q) * f j‖ ^ 2 =
      (q.totient : ℝ) * ∑ j ∈ (range q).filter (fun j => Nat.Coprime j q), ‖f j‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hsq : ∀ z : ℂ, ((‖z‖ : ℝ) : ℂ) ^ 2 = star z * z := by
    intro z
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast <;> ring
  have hexpand : ∀ χ : DirichletCharacter ℂ q,
      star (∑ j ∈ range q, χ (j : ZMod q) * f j) * (∑ j ∈ range q, χ (j : ZMod q) * f j) =
        ∑ k ∈ range q, ∑ j ∈ range q,
          star (f k) * f j * (star (χ (k : ZMod q)) * χ (j : ZMod q)) := by
    intro χ
    rw [star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [star_mul']
    ring
  push_cast
  simp_rw [hsq, hexpand]
  rw [Finset.sum_comm]
  simp_rw [fun k => Finset.sum_comm (s := (univ : Finset (DirichletCharacter ℂ q))) (t := range q)
    (f := fun χ j => star (f k) * f j * (star (χ (k : ZMod q)) * χ (j : ZMod q)))]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_congr rfl (fun j hj => by
    rw [char_orth q j k (mem_range.mp hj) (mem_range.mp hk)])]
  by_cases hk' : Nat.Coprime k q
  · rw [if_pos hk', Finset.sum_eq_single k]
    · rw [if_pos ⟨hk', rfl⟩]
      ring
    · intro j _ hjk
      rw [if_neg (fun h => hjk h.2), mul_zero]
    · intro hk2
      exact absurd hk hk2
  · rw [if_neg hk', mul_zero]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg (fun h => hk' h.1), mul_zero]

/-- Gallagher's passage from additive to multiplicative characters, for one modulus. -/
lemma gallagher_q (q : ℕ) [NeZero q] (M N : ℕ) (a : ℕ → ℂ) :
    (q : ℝ) * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
        ‖∑ n ∈ Ico M (M + N), a n * χ n‖ ^ 2 ≤
      (q.totient : ℝ) * ∑ j ∈ (range q).filter (fun j => Nat.Coprime j q),
        ‖∑ n ∈ Ico M (M + N), a n * e (n * ((j : ℝ) / q))‖ ^ 2 := by
  set S : ℕ → ℂ := fun j => ∑ n ∈ Ico M (M + N), a n * e (n * ((j : ℝ) / q)) with hS
  have hprim : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
      (q : ℝ) * ‖∑ n ∈ Ico M (M + N), a n * χ n‖ ^ 2 =
        ‖∑ j ∈ range q, χ⁻¹ (j : ZMod q) * S j‖ ^ 2 := by
    intro χ hχ
    have hp : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
    rw [← gauss_expand q hp M N a, norm_mul, mul_pow, norm_gaussSum_sq ((by
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
      exact hp) : (χ⁻¹).IsPrimitive)]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl hprim]
  calc ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
        ‖∑ j ∈ range q, χ⁻¹ (j : ZMod q) * S j‖ ^ 2
      ≤ ∑ χ : DirichletCharacter ℂ q, ‖∑ j ∈ range q, χ⁻¹ (j : ZMod q) * S j‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ = ∑ χ : DirichletCharacter ℂ q, ‖∑ j ∈ range q, χ (j : ZMod q) * S j‖ ^ 2 :=
        Fintype.sum_equiv (Equiv.inv _) _ _ (fun χ => rfl)
    _ = (q.totient : ℝ) * ∑ j ∈ (range q).filter (fun j => Nat.Coprime j q), ‖S j‖ ^ 2 :=
        char_parseval q S

/-- Farey fractions `b/q` with `1 ≤ q ≤ Q`, `0 ≤ b < q`, `gcd(b, q) = 1`. -/
lemma farey_sep (Q : ℕ) :
    ∀ x ∈ ((Icc 1 Q) ×ˢ (range Q)).filter (fun p : ℕ × ℕ => p.2 < p.1 ∧ Nat.Coprime p.2 p.1),
    ∀ y ∈ ((Icc 1 Q) ×ˢ (range Q)).filter (fun p : ℕ × ℕ => p.2 < p.1 ∧ Nat.Coprime p.2 p.1),
    x ≠ y → (1 : ℝ) / (Q : ℝ) ^ 2 ≤ |(x.2 : ℝ) / x.1 - (y.2 : ℝ) / y.1| ∧
      (1 : ℝ) / (Q : ℝ) ^ 2 ≤ 1 - |(x.2 : ℝ) / x.1 - (y.2 : ℝ) / y.1| := by
  rintro ⟨q, b⟩ hx ⟨q', b'⟩ hy hne
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hx hy
  obtain ⟨⟨⟨hq1, hqQ⟩, _⟩, hbq, hcop⟩ := hx
  obtain ⟨⟨⟨hq1', hqQ'⟩, _⟩, hbq', hcop'⟩ := hy
  simp only
  -- t = b q' - b' q is a nonzero integer with |t| ≤ q q' - 1
  have ht0 : (b * q' : ℤ) - b' * q ≠ 0 := by
    intro h
    have h1 : b * q' = b' * q := by exact_mod_cast (sub_eq_zero.mp h)
    have hqq : q = q' := by
      apply Nat.dvd_antisymm
      · have : q ∣ b * q' := ⟨b', by rw [h1]; ring⟩
        exact (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left this
      · have : q' ∣ b' * q := ⟨b, by rw [← h1]; ring⟩
        exact (Nat.Coprime.symm hcop').dvd_of_dvd_mul_left this
    subst hqq
    have hbb : b = b' := Nat.eq_of_mul_eq_mul_right (by omega) h1
    exact hne (by rw [hbb])
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqR' : (1 : ℝ) ≤ q' := by exact_mod_cast hq1'
  have hbR : (b : ℝ) + 1 ≤ q := by exact_mod_cast hbq
  have hbR' : (b' : ℝ) + 1 ≤ q' := by exact_mod_cast hbq'
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have hb0' : (0 : ℝ) ≤ b' := by positivity
  set t : ℝ := (b : ℝ) * q' - (b' : ℝ) * q with htdef
  have ht1 : 1 ≤ |t| := by
    have h := Int.one_le_abs ht0
    have h' : ((|(b * q' : ℤ) - b' * q| : ℤ) : ℝ) = |t| := by
      rw [Int.cast_abs]
      push_cast
      rfl
    rw [← h']
    exact_mod_cast h
  have htup : |t| ≤ (q : ℝ) * q' - 1 := by
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right hbR' (by linarith : (0 : ℝ) ≤ q)]
    · nlinarith [mul_le_mul_of_nonneg_right hbR (by linarith : (0 : ℝ) ≤ q')]
  have hqq0 : (0 : ℝ) < (q : ℝ) * q' := by positivity
  have hdiff : (b : ℝ) / q - (b' : ℝ) / q' = t / ((q : ℝ) * q') := by
    rw [htdef]
    field_simp
  have hQ2 : (q : ℝ) * q' ≤ (Q : ℝ) ^ 2 := by
    have h1 : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have h2 : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
    nlinarith
  have hinv : (1 : ℝ) / (Q : ℝ) ^ 2 ≤ 1 / ((q : ℝ) * q') :=
    one_div_le_one_div_of_le hqq0 hQ2
  rw [hdiff, abs_div, abs_of_pos hqq0]
  constructor
  · calc (1 : ℝ) / (Q : ℝ) ^ 2 ≤ 1 / ((q : ℝ) * q') := hinv
      _ ≤ |t| / ((q : ℝ) * q') := div_le_div_of_nonneg_right ht1 hqq0.le
  · calc (1 : ℝ) / (Q : ℝ) ^ 2 ≤ 1 / ((q : ℝ) * q') := hinv
      _ ≤ 1 - |t| / ((q : ℝ) * q') := by
          rw [one_sub_div hqq0.ne']
          exact div_le_div_of_nonneg_right (by linarith) hqq0.le

/-- **Multiplicative large sieve** (with a logarithmic loss), for primitive characters. -/
theorem mult_large_sieve (Q : ℕ) (hQ : 2 ≤ Q) (M N : ℕ) (a : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
        ‖∑ n ∈ Ico M (M + N), a n * χ n‖ ^ 2 ≤
    (N + (1 + Real.log ((Q : ℝ) ^ 2)) * (Q : ℝ) ^ 2) * ∑ n ∈ Ico M (M + N), ‖a n‖ ^ 2 := by
  set F := ((Icc 1 Q) ×ˢ (range Q)).filter (fun p : ℕ × ℕ => p.2 < p.1 ∧ Nat.Coprime p.2 p.1)
    with hF
  have hQR : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hδ : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 := by positivity
  have hδ2 : (1 : ℝ) / (Q : ℝ) ^ 2 ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have hLS := weak_large_sieve F (fun p => (p.2 : ℝ) / p.1) (1 / (Q : ℝ) ^ 2) hδ hδ2
    (farey_sep Q) M N a
  have hinvδ : (1 : ℝ) / (1 / (Q : ℝ) ^ 2) = (Q : ℝ) ^ 2 := by field_simp
  rw [hinvδ, div_eq_mul_inv (1 + Real.log ((Q : ℝ) ^ 2)), one_div, inv_inv] at hLS
  refine le_trans ?_ hLS
  -- per modulus, then regroup the Farey sum
  have hper : ∀ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
        ‖∑ n ∈ Ico M (M + N), a n * χ n‖ ^ 2 ≤
      ∑ j ∈ (range q).filter (fun j => Nat.Coprime j q),
        ‖∑ n ∈ Ico M (M + N), a n * e (n * ((j : ℝ) / q))‖ ^ 2 := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have : NeZero q := ⟨by omega⟩
    have hφ : (0 : ℝ) < q.totient := by
      exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
    have h := gallagher_q q M N a
    rw [div_mul_eq_mul_div, div_le_iff₀ hφ]
    linarith
  refine (Finset.sum_le_sum hper).trans (le_of_eq ?_)
  rw [hF, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.mem_Icc] at hq
  rw [Finset.sum_filter]
  have hsub : range q ⊆ range Q := Finset.range_subset_range.mpr hq.2
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [hj, true_and]
  · intro j hjQ hjq
    rw [Finset.mem_range] at hjq
    simp only [hjq, false_and, if_false]

/-- **Bilinear large sieve** for primitive characters: Cauchy–Schwarz over `(q, χ)` and
`χ(m n) = χ(m) χ(n)` turn the multiplicative large sieve into a bound for bilinear forms. -/
theorem bilinear_large_sieve (Q : ℕ) (hQ : 2 ≤ Q) (M₁ N₁ M₂ N₂ : ℕ) (a b : ℕ → ℂ) :
    (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
        ‖∑ m ∈ Ico M₁ (M₁ + N₁), ∑ n ∈ Ico M₂ (M₂ + N₂), a m * b n * χ (m * n)‖) ^ 2 ≤
    ((N₁ + (1 + Real.log ((Q : ℝ) ^ 2)) * (Q : ℝ) ^ 2) * ∑ m ∈ Ico M₁ (M₁ + N₁), ‖a m‖ ^ 2) *
    ((N₂ + (1 + Real.log ((Q : ℝ) ^ 2)) * (Q : ℝ) ^ 2) * ∑ n ∈ Ico M₂ (M₂ + N₂), ‖b n‖ ^ 2) := by
  -- the bilinear form factors
  have hfac : ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q,
      ‖∑ m ∈ Ico M₁ (M₁ + N₁), ∑ n ∈ Ico M₂ (M₂ + N₂), a m * b n * χ (m * n)‖ =
        ‖∑ m ∈ Ico M₁ (M₁ + N₁), a m * χ m‖ * ‖∑ n ∈ Ico M₂ (M₂ + N₂), b n * χ n‖ := by
    intro q χ
    rw [← norm_mul, Finset.sum_mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    rw [map_mul]
    ring
  -- weights
  have hw : ∀ q ∈ Icc 1 Q, (0 : ℝ) ≤ (q : ℝ) / q.totient := fun q _ => by positivity
  -- Cauchy–Schwarz on the sigma type of pairs (q, χ)
  set T := (Icc 1 Q).sigma
    (fun q => (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q)) with hT
  have hflat : ∀ F : (q : ℕ) → DirichletCharacter ℂ q → ℝ,
      ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q), F q χ =
      ∑ x ∈ T, ((x.1 : ℝ) / x.1.totient) * F x.1 x.2 := by
    intro F
    rw [hT, Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.mul_sum]
  simp_rw [hfac]
  rw [hflat (fun q χ => ‖∑ m ∈ Ico M₁ (M₁ + N₁), a m * χ m‖ * ‖∑ n ∈ Ico M₂ (M₂ + N₂), b n * χ n‖)]
  have hA := mult_large_sieve Q hQ M₁ N₁ a
  have hB := mult_large_sieve Q hQ M₂ N₂ b
  rw [hflat (fun q χ => ‖∑ m ∈ Ico M₁ (M₁ + N₁), a m * χ m‖ ^ 2)] at hA
  rw [hflat (fun q χ => ‖∑ n ∈ Ico M₂ (M₂ + N₂), b n * χ n‖ ^ 2)] at hB
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq T
    (fun x => Real.sqrt ((x.1 : ℝ) / x.1.totient) * ‖∑ m ∈ Ico M₁ (M₁ + N₁), a m * x.2 m‖)
    (fun x => Real.sqrt ((x.1 : ℝ) / x.1.totient) * ‖∑ n ∈ Ico M₂ (M₂ + N₂), b n * x.2 n‖)
  have hsq : ∀ x ∈ T, Real.sqrt ((x.1 : ℝ) / x.1.totient) * Real.sqrt ((x.1 : ℝ) / x.1.totient) =
      (x.1 : ℝ) / x.1.totient := fun x _ => Real.mul_self_sqrt (by positivity)
  have e1 : ∑ x ∈ T, (Real.sqrt ((x.1 : ℝ) / x.1.totient) *
        ‖∑ m ∈ Ico M₁ (M₁ + N₁), a m * x.2 m‖) *
      (Real.sqrt ((x.1 : ℝ) / x.1.totient) * ‖∑ n ∈ Ico M₂ (M₂ + N₂), b n * x.2 n‖) =
      ∑ x ∈ T, ((x.1 : ℝ) / x.1.totient) *
        (‖∑ m ∈ Ico M₁ (M₁ + N₁), a m * x.2 m‖ * ‖∑ n ∈ Ico M₂ (M₂ + N₂), b n * x.2 n‖) := by
    apply Finset.sum_congr rfl
    intro x hx
    linear_combination (‖∑ m ∈ Ico M₁ (M₁ + N₁), a m * x.2 m‖ *
      ‖∑ n ∈ Ico M₂ (M₂ + N₂), b n * x.2 n‖) * hsq x hx
  have e2 : ∑ x ∈ T, (Real.sqrt ((x.1 : ℝ) / x.1.totient) *
        ‖∑ m ∈ Ico M₁ (M₁ + N₁), a m * x.2 m‖) ^ 2 =
      ∑ x ∈ T, ((x.1 : ℝ) / x.1.totient) * ‖∑ m ∈ Ico M₁ (M₁ + N₁), a m * x.2 m‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have e3 : ∑ x ∈ T, (Real.sqrt ((x.1 : ℝ) / x.1.totient) *
        ‖∑ n ∈ Ico M₂ (M₂ + N₂), b n * x.2 n‖) ^ 2 =
      ∑ x ∈ T, ((x.1 : ℝ) / x.1.totient) * ‖∑ n ∈ Ico M₂ (M₂ + N₂), b n * x.2 n‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [e1, e2, e3] at hCS
  refine hCS.trans ?_
  have hA0 : 0 ≤ ∑ x ∈ T, ((x.1 : ℝ) / x.1.totient) * ‖∑ m ∈ Ico M₁ (M₁ + N₁), a m * x.2 m‖ ^ 2 :=
    Finset.sum_nonneg (fun x _ => by positivity)
  have hB0 : 0 ≤ ∑ x ∈ T, ((x.1 : ℝ) / x.1.totient) * ‖∑ n ∈ Ico M₂ (M₂ + N₂), b n * x.2 n‖ ^ 2 :=
    Finset.sum_nonneg (fun x _ => by positivity)
  exact mul_le_mul hA hB hB0 (le_trans hA0 hA)

end MultLargeSieve

namespace PolyaVinogradov

lemma sum_range_inv_le (D : ℕ) : ∑ m ∈ range D, (1 : ℝ) / m ≤ 1 + Real.log D := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have hh : ∑ i ∈ range n, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) = (harmonic n : ℝ) := by
    simp only [harmonic]
    push_cast
    simp only [one_div]
  have h := harmonic_le_one_add_log n
  have hlog : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.log_le_log (by exact_mod_cast hn) (by push_cast; linarith)
  have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) = 0 := by simp
  rw [h0, add_zero, hh]
  linarith

/-- Jordan-type bound: for `0 < j < q`, `1/sin(π j/q) ≤ q/(2j) + q/(2(q-j))`. -/
lemma inv_sin_le (q j : ℕ) (hj : 0 < j) (hjq : j < q) :
    1 / Real.sin (π * j / q) ≤ q / (2 * j) + q / (2 * ((q - j : ℕ) : ℝ)) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hqjR : (0 : ℝ) < ((q - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - j)
  have hqj' : ((q - j : ℕ) : ℝ) = (q : ℝ) - j := by rw [Nat.cast_sub hjq.le]
  rcases le_total (2 * j) q with h | h
  · have hx0 : 0 ≤ π * j / q := by positivity
    have hx1 : π * j / q ≤ π / 2 := by
      rw [div_le_div_iff₀ hq (by norm_num)]
      have : (2 * j : ℝ) ≤ q := by exact_mod_cast h
      nlinarith [Real.pi_pos]
    have hs := Real.mul_le_sin hx0 hx1
    have hs' : 2 * j / q ≤ Real.sin (π * j / q) := by
      calc (2 : ℝ) * j / q = 2 / π * (π * j / q) := by field_simp
        _ ≤ _ := hs
    have hpos : 0 < (2 : ℝ) * j / q := by positivity
    calc 1 / Real.sin (π * j / q) ≤ 1 / (2 * j / q) := one_div_le_one_div_of_le hpos hs'
      _ = q / (2 * j) := by field_simp
      _ ≤ q / (2 * j) + q / (2 * ((q - j : ℕ) : ℝ)) := le_add_of_nonneg_right (by positivity)
  · have hsym : Real.sin (π * j / q) = Real.sin (π * ((q - j : ℕ) : ℝ) / q) := by
      rw [← Real.sin_pi_sub (π * ((q - j : ℕ) : ℝ) / q)]
      congr 1
      rw [hqj']
      field_simp
      ring
    have hx0 : 0 ≤ π * ((q - j : ℕ) : ℝ) / q := by positivity
    have hx1 : π * ((q - j : ℕ) : ℝ) / q ≤ π / 2 := by
      rw [div_le_div_iff₀ hq (by norm_num)]
      have : (2 * ((q - j : ℕ) : ℝ)) ≤ q := by
        have : 2 * (q - j) ≤ q := by omega
        exact_mod_cast this
      nlinarith [Real.pi_pos]
    have hs := Real.mul_le_sin hx0 hx1
    have hs' : 2 * ((q - j : ℕ) : ℝ) / q ≤ Real.sin (π * j / q) := by
      rw [hsym]
      calc (2 : ℝ) * ((q - j : ℕ) : ℝ) / q = 2 / π * (π * ((q - j : ℕ) : ℝ) / q) := by
            field_simp
        _ ≤ _ := hs
    have hpos : 0 < (2 : ℝ) * ((q - j : ℕ) : ℝ) / q := by positivity
    calc 1 / Real.sin (π * j / q) ≤ 1 / (2 * ((q - j : ℕ) : ℝ) / q) :=
          one_div_le_one_div_of_le hpos hs'
      _ = q / (2 * ((q - j : ℕ) : ℝ)) := by field_simp
      _ ≤ q / (2 * j) + q / (2 * ((q - j : ℕ) : ℝ)) := le_add_of_nonneg_left (by positivity)

/-- The exponential sums in the Gauss-sum expansion. -/
lemma geom_char_bound (q j : ℕ) [NeZero q] (hj : 0 < j) (hjq : j < q) (M N : ℕ) :
    ‖∑ n ∈ Ico M (M + N), ZMod.stdAddChar ((n : ZMod q) * (j : ZMod q))‖ ≤
      q / (2 * j) + q / (2 * ((q - j : ℕ) : ℝ)) := by
  obtain ⟨z, hzdef⟩ : ∃ z : ℂ, z = ZMod.stdAddChar (j : ZMod q) := ⟨_, rfl⟩
  have hpow : ∀ n : ℕ, ZMod.stdAddChar ((n : ZMod q) * (j : ZMod q)) = z ^ n := by
    intro n
    rw [hzdef, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  simp_rw [hpow]
  have hz : ‖z‖ = 1 := by
    rw [hzdef, ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hzexp : z = Complex.exp (Complex.I * ((2 * π * j / q : ℝ) : ℂ)) := by
    rw [hzdef]
    have h := ZMod.stdAddChar_coe (N := q) (j : ℤ)
    simp only [Int.cast_natCast] at h
    rw [h]
    congr 1
    push_cast
    ring
  have hsin : 0 < Real.sin (π * j / q) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : (0 : ℝ) < j := by exact_mod_cast hj
      positivity
    · rw [div_lt_iff₀ hq]
      have : (j : ℝ) < q := by exact_mod_cast hjq
      nlinarith [Real.pi_pos]
  have hnorm1 : ‖z - 1‖ = 2 * Real.sin (π * j / q) := by
    rw [hzexp, Complex.norm_exp_I_mul_ofReal_sub_one,
      show (2 * π * j / q : ℝ) / 2 = π * j / q by ring, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hz1 : z ≠ 1 := by
    intro h
    have h0 : ‖z - 1‖ = 0 := by rw [h, sub_self, norm_zero]
    rw [hnorm1] at h0
    linarith
  calc ‖∑ n ∈ Ico M (M + N), z ^ n‖ ≤ 2 / ‖z - 1‖ := MultLargeSieve.norm_geom_sum_le z hz hz1 M N
    _ = 1 / Real.sin (π * j / q) := by
        rw [hnorm1]
        field_simp
    _ ≤ _ := inv_sin_le q j hj hjq

/-- **Pólya–Vinogradov** for primitive characters of any modulus `q ≥ 2`. -/
theorem polya_vinogradov {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (M N : ℕ) :
    ‖∑ n ∈ Ico M (M + N), χ n‖ ≤ Real.sqrt q * (1 + Real.log q) := by
  have hχ' : (χ⁻¹).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hχ
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hτ : ‖gaussSum χ⁻¹ (ZMod.stdAddChar (N := q))‖ = Real.sqrt q := by
    rw [← MultLargeSieve.norm_gaussSum_sq hχ', Real.sqrt_sq (norm_nonneg _)]
  have hconv : ∀ F : ZMod q → ℂ, ∑ a : ZMod q, F a = ∑ j ∈ range q, F (j : ZMod q) := by
    intro F
    symm
    refine Finset.sum_bij (fun (j : ℕ) (_ : j ∈ range q) => ((j : ℕ) : ZMod q)) ?_ ?_ ?_ ?_
    · intro j _
      exact mem_univ _
    · intro j1 h1 j2 h2 h
      rw [mem_range] at h1 h2
      have h' := congrArg ZMod.val h
      rwa [ZMod.val_cast_of_lt h1, ZMod.val_cast_of_lt h2] at h'
    · intro a _
      exact ⟨a.val, mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
    · intro j _
      rfl
  have hexp : ∀ n : ℕ, χ n * gaussSum χ⁻¹ (ZMod.stdAddChar (N := q)) =
      ∑ j ∈ range q, χ⁻¹ (j : ZMod q) * ZMod.stdAddChar ((n : ZMod q) * (j : ZMod q)) := by
    intro n
    have h := gaussSum_mulShift_of_isPrimitive (ZMod.stdAddChar (N := q)) hχ' (n : ZMod q)
    rw [inv_inv] at h
    rw [← h]
    exact hconv _
  have hmain : (∑ n ∈ Ico M (M + N), χ n) * gaussSum χ⁻¹ (ZMod.stdAddChar (N := q)) =
      ∑ j ∈ range q, χ⁻¹ (j : ZMod q) *
        ∑ n ∈ Ico M (M + N), ZMod.stdAddChar ((n : ZMod q) * (j : ZMod q)) := by
    rw [Finset.sum_mul, Finset.sum_congr rfl (fun n _ => hexp n), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
  have hbound : ∀ j ∈ range q, ‖χ⁻¹ (j : ZMod q) *
      ∑ n ∈ Ico M (M + N), ZMod.stdAddChar ((n : ZMod q) * (j : ZMod q))‖ ≤
        q / (2 * j) + q / (2 * ((q - j : ℕ) : ℝ)) := by
    intro j hj
    rw [mem_range] at hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have h0 : χ⁻¹ ((0 : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_zero]
        have : Fact (1 < q) := ⟨by omega⟩
        exact MulChar.map_nonunit _ not_isUnit_zero
      rw [h0, zero_mul, norm_zero]
      positivity
    · rw [norm_mul]
      calc ‖χ⁻¹ (j : ZMod q)‖ * ‖∑ n ∈ Ico M (M + N),
            ZMod.stdAddChar ((n : ZMod q) * (j : ZMod q))‖
          ≤ 1 * ‖∑ n ∈ Ico M (M + N), ZMod.stdAddChar ((n : ZMod q) * (j : ZMod q))‖ :=
            mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (norm_nonneg _)
        _ ≤ q / (2 * j) + q / (2 * ((q - j : ℕ) : ℝ)) := by
            rw [one_mul]
            exact geom_char_bound q j hj0 hj M N
  have hsum1 : ∑ j ∈ range q, (q : ℝ) / (2 * j) = (q / 2) * ∑ j ∈ range q, (1 : ℝ) / j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  have hsum2 : ∑ j ∈ range q, (q : ℝ) / (2 * ((q - j : ℕ) : ℝ)) =
      (q / 2) * ∑ j ∈ range q, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_range_reflect (fun j => (q : ℝ) / (2 * ((q - j : ℕ) : ℝ))) q, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    have : q - (q - 1 - j) = j + 1 := by omega
    simp only [this]
    field_simp
  have hH1 := sum_range_inv_le q
  have hH2 : ∑ j ∈ range q, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ 1 + Real.log q := by
    have h := harmonic_le_one_add_log q
    have hh : ∑ i ∈ range q, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) = (harmonic q : ℝ) := by
      simp only [harmonic]
      push_cast
      simp only [one_div]
    rw [hh]
    exact h
  have htotal : ‖(∑ n ∈ Ico M (M + N), χ n) * gaussSum χ⁻¹ (ZMod.stdAddChar (N := q))‖ ≤
      q * (1 + Real.log q) := by
    rw [hmain]
    calc _ ≤ ∑ j ∈ range q, ‖χ⁻¹ (j : ZMod q) *
            ∑ n ∈ Ico M (M + N), ZMod.stdAddChar ((n : ZMod q) * (j : ZMod q))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ range q, ((q : ℝ) / (2 * j) + q / (2 * ((q - j : ℕ) : ℝ))) :=
          Finset.sum_le_sum hbound
      _ = (q / 2) * ∑ j ∈ range q, (1 : ℝ) / j +
            (q / 2) * ∑ j ∈ range q, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_add_distrib, hsum1, hsum2]
      _ ≤ (q / 2) * (1 + Real.log q) + (q / 2) * (1 + Real.log q) := by
          gcongr
      _ = q * (1 + Real.log q) := by ring
  rw [norm_mul, hτ] at htotal
  have hsq : (0 : ℝ) < Real.sqrt q := Real.sqrt_pos.mpr hqR
  have h3 : ‖∑ n ∈ Ico M (M + N), χ n‖ * Real.sqrt q ≤
      (Real.sqrt q * (1 + Real.log q)) * Real.sqrt q := by
    calc ‖∑ n ∈ Ico M (M + N), χ n‖ * Real.sqrt q ≤ q * (1 + Real.log q) := htotal
      _ = (Real.sqrt q * Real.sqrt q) * (1 + Real.log q) := by
          rw [Real.mul_self_sqrt hqR.le]
      _ = (Real.sqrt q * (1 + Real.log q)) * Real.sqrt q := by ring
  exact le_of_mul_le_mul_right h3 hsq

end PolyaVinogradov

end

section
open ArithmeticFunction

namespace VaughanIdentity

/-- The truncation of an arithmetic function to the arguments `n ≤ U`. -/
def lowPart (f : ArithmeticFunction ℝ) (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

@[simp] lemma lowPart_apply (f : ArithmeticFunction ℝ) (U n : ℕ) :
    lowPart f U n = if n ≤ U then f n else 0 := rfl

lemma sub_apply' (f g : ArithmeticFunction ℝ) (n : ℕ) : (f - g) n = f n - g n := by
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, ← sub_eq_add_neg]

/-- Vaughan's identity as an identity of arithmetic functions. -/
theorem vaughan_identity (U V : ℕ) :
    (vonMangoldt : ArithmeticFunction ℝ) =
      lowPart vonMangoldt U
      + lowPart (moebius : ArithmeticFunction ℝ) V * log
      - lowPart (moebius : ArithmeticFunction ℝ) V * lowPart vonMangoldt U
          * (zeta : ArithmeticFunction ℝ)
      + ((moebius : ArithmeticFunction ℝ) - lowPart (moebius : ArithmeticFunction ℝ) V)
          * (vonMangoldt - lowPart vonMangoldt U) * (zeta : ArithmeticFunction ℝ) := by
  have h1 : (vonMangoldt : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ) = log :=
    vonMangoldt_mul_zeta
  have h2 : (moebius : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ) = 1 :=
    coe_moebius_mul_coe_zeta
  linear_combination (lowPart (moebius : ArithmeticFunction ℝ) V) * h1
    - (vonMangoldt - lowPart vonMangoldt U) * h2

end VaughanIdentity

end

section
open Finset Real

namespace MV

/-! ## The cut `m n < y` on an integer logarithmic grid -/

/-- `gridT y = ⌊log₂ (y^(3y))⌋`. -/
def gridT (y : ℕ) : ℕ := Nat.log 2 (y ^ (3 * y))

/-- The capped grid coordinate of `m`. -/
def grid (y m : ℕ) : ℕ := min (Nat.log 2 (m ^ (3 * y))) (gridT y)

lemma four_mul_pred_pow_le (y : ℕ) (hy : 2 ≤ y) : 4 * (y - 1) ^ (3 * y) ≤ y ^ (3 * y) := by
  obtain ⟨w, rfl⟩ : ∃ w, y = w + 1 := ⟨y - 1, by omega⟩
  have hw : 1 ≤ w := by omega
  rw [Nat.add_sub_cancel]
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hinv : (0 : ℝ) ≤ 1 / w := by positivity
  have hb := one_add_mul_le_pow_of_sq_nonneg (sq_nonneg (1 / (w : ℝ)))
    (sq_nonneg (1 + 1 / (w : ℝ))) (by linarith) (3 * (w + 1))
  have h4 : (4 : ℝ) ≤ (1 + 1 / (w : ℝ)) ^ (3 * (w + 1)) := by
    refine le_trans ?_ hb
    push_cast
    have h3 : (3 * ((w : ℝ) + 1)) * (1 / w) = 3 + 3 * (1 / w) := by field_simp
    rw [h3]
    linarith
  have h5 : ((w : ℝ) + 1) ^ (3 * (w + 1)) =
      (w : ℝ) ^ (3 * (w + 1)) * (1 + 1 / w) ^ (3 * (w + 1)) := by
    rw [← mul_pow]
    congr 1
    field_simp
  have h6 : (4 : ℝ) * (w : ℝ) ^ (3 * (w + 1)) ≤ ((w : ℝ) + 1) ^ (3 * (w + 1)) := by
    rw [h5]
    have h7 : (0 : ℝ) ≤ (w : ℝ) ^ (3 * (w + 1)) := by positivity
    nlinarith
  exact_mod_cast h6

/-- **Exact separation of the hyperbolic cut**: on the capped grid `⌊log₂ m^(3y)⌋`, the condition
`m n < y` is the additive condition `grid m + grid n + 2 ≤ gridT`. -/
lemma mul_lt_iff_grid (y m n : ℕ) (hy : 2 ≤ y) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    m * n < y ↔ grid y m + grid y n + 2 ≤ gridT y := by
  have hm0 : m ^ (3 * y) ≠ 0 := by positivity
  have hn0 : n ^ (3 * y) ≠ 0 := by positivity
  have hy0 : y ^ (3 * y) ≠ 0 := by positivity
  have hm1 := Nat.pow_log_le_self 2 hm0
  have hn1 := Nat.pow_log_le_self 2 hn0
  have hm2 : m ^ (3 * y) < 2 ^ (Nat.log 2 (m ^ (3 * y)) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hn2 : n ^ (3 * y) < 2 ^ (Nat.log 2 (n ^ (3 * y)) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hy1 : 2 ^ gridT y ≤ y ^ (3 * y) := Nat.pow_log_le_self 2 hy0
  constructor
  · intro h
    have hle : grid y m + grid y n + 2 ≤
        Nat.log 2 (m ^ (3 * y)) + Nat.log 2 (n ^ (3 * y)) + 2 := by
      have h1 : grid y m ≤ Nat.log 2 (m ^ (3 * y)) := min_le_left _ _
      have h2 : grid y n ≤ Nat.log 2 (n ^ (3 * y)) := min_le_left _ _
      omega
    refine le_trans hle ?_
    apply Nat.le_log_of_pow_le (by norm_num)
    calc 2 ^ (Nat.log 2 (m ^ (3 * y)) + Nat.log 2 (n ^ (3 * y)) + 2)
        = 4 * (2 ^ Nat.log 2 (m ^ (3 * y)) * 2 ^ Nat.log 2 (n ^ (3 * y))) := by ring
      _ ≤ 4 * (m ^ (3 * y) * n ^ (3 * y)) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul hm1 hn1)
      _ = 4 * (m * n) ^ (3 * y) := by rw [mul_pow]
      _ ≤ 4 * (y - 1) ^ (3 * y) :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) _)
      _ ≤ y ^ (3 * y) := four_mul_pred_pow_le y hy
  · intro h
    have h1 : grid y m ≤ gridT y := min_le_right _ _
    have h2 : grid y n ≤ gridT y := min_le_right _ _
    have h3 : grid y m = Nat.log 2 (m ^ (3 * y)) := by
      unfold grid
      apply min_eq_left
      by_contra hc
      have h4 : grid y m = gridT y := by
        unfold grid
        exact min_eq_right (by omega)
      omega
    have h5 : grid y n = Nat.log 2 (n ^ (3 * y)) := by
      unfold grid
      apply min_eq_left
      by_contra hc
      have h4 : grid y n = gridT y := by
        unfold grid
        exact min_eq_right (by omega)
      omega
    rw [h3, h5] at h
    have hlt : (m * n) ^ (3 * y) < y ^ (3 * y) := by
      calc (m * n) ^ (3 * y) = m ^ (3 * y) * n ^ (3 * y) := mul_pow _ _ _
        _ < 2 ^ (Nat.log 2 (m ^ (3 * y)) + 1) * 2 ^ (Nat.log 2 (n ^ (3 * y)) + 1) :=
            Nat.mul_lt_mul'' hm2 hn2
        _ = 2 ^ (Nat.log 2 (m ^ (3 * y)) + Nat.log 2 (n ^ (3 * y)) + 2) := by ring
        _ ≤ 2 ^ gridT y := Nat.pow_le_pow_right (by norm_num) h
        _ ≤ y ^ (3 * y) := hy1
    exact lt_of_pow_lt_pow_left₀ _ (Nat.zero_le y) hlt

/-! ## Finite Fourier expansion of the cut -/

/-- The modulus of the finite Fourier expansion. -/
def cutH (y : ℕ) : ℕ := 2 * gridT y + 3

instance (y : ℕ) : NeZero (cutH y) := ⟨by unfold cutH; omega⟩

/-- Fourier coefficients of the indicator of `{s : s + 2 ≤ gridT y}` on `ZMod (cutH y)`. -/
noncomputable def cutCoeff (y : ℕ) (a : ZMod (cutH y)) : ℂ :=
  (1 / (cutH y : ℂ)) * ∑ t ∈ range (gridT y - 1), ZMod.stdAddChar (a * (t : ZMod (cutH y)))

/-- The unimodular twist attached to the grid coordinate of `m`. -/
noncomputable def cutTwist (y : ℕ) (a : ZMod (cutH y)) (m : ℕ) : ℂ :=
  ZMod.stdAddChar (-(a * (grid y m : ZMod (cutH y))))

lemma sum_stdAddChar_mul (H : ℕ) [NeZero H] (b : ZMod H) :
    ∑ a : ZMod H, ZMod.stdAddChar (N := H) (a * b) = if b = 0 then (H : ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar H), ZMod.card]
  split_ifs <;> simp

lemma cut_indicator (y s : ℕ) (hs : s < cutH y) :
    ∑ a : ZMod (cutH y), cutCoeff y a * ZMod.stdAddChar (-(a * (s : ZMod (cutH y)))) =
      if s + 2 ≤ gridT y then 1 else 0 := by
  have hH : (cutH y : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne (cutH y))
  have h1 : ∀ a : ZMod (cutH y),
      cutCoeff y a * ZMod.stdAddChar (-(a * (s : ZMod (cutH y)))) =
      (1 / (cutH y : ℂ)) * ∑ t ∈ range (gridT y - 1),
        ZMod.stdAddChar (a * ((t : ZMod (cutH y)) - (s : ZMod (cutH y)))) := by
    intro a
    unfold cutCoeff
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [sum_stdAddChar_mul]
  have h2 : ∀ t ∈ range (gridT y - 1),
      ((t : ZMod (cutH y)) - (s : ZMod (cutH y)) = 0 ↔ t = s) := by
    intro t ht
    rw [mem_range] at ht
    have htH : t < cutH y := by unfold cutH; omega
    rw [sub_eq_zero]
    constructor
    · intro h
      have h' := congrArg ZMod.val h
      rwa [ZMod.val_cast_of_lt htH, ZMod.val_cast_of_lt hs] at h'
    · intro h
      rw [h]
  have h3 : ∑ t ∈ range (gridT y - 1),
      (if (t : ZMod (cutH y)) - (s : ZMod (cutH y)) = 0 then (cutH y : ℂ) else 0) =
      ∑ t ∈ range (gridT y - 1), (if t = s then (cutH y : ℂ) else 0) := by
    apply Finset.sum_congr rfl
    intro t ht
    simp only [h2 t ht]
  rw [h3, Finset.sum_ite_eq']
  by_cases h : s + 2 ≤ gridT y
  · rw [if_pos h, if_pos (mem_range.mpr (by omega))]
    field_simp
  · rw [if_neg h, if_neg (by rw [mem_range]; omega)]
    simp

/-- The cut as a finite combination of products of unimodular twists. -/
lemma cut_eq (y m n : ℕ) (hy : 2 ≤ y) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (if m * n < y then (1 : ℂ) else 0) =
      ∑ a : ZMod (cutH y), cutCoeff y a * (cutTwist y a m * cutTwist y a n) := by
  have hs : grid y m + grid y n < cutH y := by
    have h1 : grid y m ≤ gridT y := min_le_right _ _
    have h2 : grid y n ≤ gridT y := min_le_right _ _
    unfold cutH
    omega
  have h := cut_indicator y (grid y m + grid y n) hs
  have h3 : ∀ a : ZMod (cutH y), cutTwist y a m * cutTwist y a n =
      ZMod.stdAddChar (-(a * ((grid y m + grid y n : ℕ) : ZMod (cutH y)))) := by
    intro a
    unfold cutTwist
    rw [← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring
  simp_rw [h3]
  rw [h]
  simp only [mul_lt_iff_grid y m n hy hm hn]

lemma cut_term (y m n : ℕ) (hy : 2 ≤ y) (hm : 1 ≤ m) (hn : 1 ≤ n) (z : ℂ) :
    (if m * n < y then z else 0) =
      ∑ a : ZMod (cutH y), cutCoeff y a * (cutTwist y a m * cutTwist y a n) * z := by
  rw [← Finset.sum_mul, ← cut_eq y m n hy hm hn]
  split_ifs <;> simp

lemma norm_cutTwist (y : ℕ) (a : ZMod (cutH y)) (m : ℕ) : ‖cutTwist y a m‖ = 1 := by
  unfold cutTwist
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma sum_zmod_eq_sum_range' {M : Type*} [AddCommMonoid M] (q : ℕ) [NeZero q] (F : ZMod q → M) :
    ∑ a : ZMod q, F a = ∑ j ∈ range q, F (j : ZMod q) := by
  symm
  refine Finset.sum_bij (fun (j : ℕ) (_ : j ∈ range q) => ((j : ℕ) : ZMod q)) ?_ ?_ ?_ ?_
  · intro j _
    exact mem_univ _
  · intro j1 h1 j2 h2 h
    rw [mem_range] at h1 h2
    have h' := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt h1, ZMod.val_cast_of_lt h2] at h'
  · intro a _
    exact ⟨a.val, mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
  · intro j _
    rfl

/-- The Fourier coefficients of the cut have `ℓ¹` norm at most `2 + log H`. -/
lemma sum_norm_cutCoeff_le (y : ℕ) :
    ∑ a : ZMod (cutH y), ‖cutCoeff y a‖ ≤ 2 + Real.log (cutH y) := by
  rw [sum_zmod_eq_sum_range']
  have hHpos : (0 : ℝ) < cutH y := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (cutH y))
  have hterm : ∀ j ∈ range (cutH y), ‖cutCoeff y (j : ZMod (cutH y))‖ ≤
      (if j = 0 then (1 : ℝ) else 0) + (1 / 2) * ((1 : ℝ) / j) +
        (1 / 2) * ((1 : ℝ) / ((cutH y - j : ℕ) : ℝ)) := by
    intro j hj
    rw [mem_range] at hj
    unfold cutCoeff
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have hsum : ∑ t ∈ range (gridT y - 1), ZMod.stdAddChar (N := cutH y)
          (((0 : ℕ) : ZMod (cutH y)) * (t : ZMod (cutH y))) = ((gridT y - 1 : ℕ) : ℂ) := by
        simp
      rw [hsum, Complex.norm_natCast]
      have hle : ((gridT y - 1 : ℕ) : ℝ) ≤ cutH y := by
        have : gridT y - 1 ≤ cutH y := by unfold cutH; omega
        exact_mod_cast this
      have h1 : (0 : ℝ) ≤ (1 : ℝ) / 2 * (1 / ((0 : ℕ) : ℝ)) := by simp
      have h2 : (0 : ℝ) ≤ (1 : ℝ) / 2 * (1 / ((cutH y - 0 : ℕ) : ℝ)) := by positivity
      have h3 : 1 / (cutH y : ℝ) * ((gridT y - 1 : ℕ) : ℝ) ≤ 1 := by
        rw [one_div, inv_mul_le_iff₀ hHpos, mul_one]
        exact hle
      rw [if_pos rfl]
      linarith
    · have hg := PolyaVinogradov.geom_char_bound (cutH y) j hj0 hj 0 (gridT y - 1)
      rw [zero_add, ← Finset.range_eq_Ico] at hg
      have hcomm : ∑ t ∈ range (gridT y - 1),
          ZMod.stdAddChar ((j : ZMod (cutH y)) * (t : ZMod (cutH y))) =
          ∑ n ∈ range (gridT y - 1),
            ZMod.stdAddChar ((n : ZMod (cutH y)) * (j : ZMod (cutH y))) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [mul_comm]
      have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
      have hHj : (0 : ℝ) < ((cutH y - j : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < cutH y - j)
      rw [hcomm, if_neg (by omega)]
      calc 1 / (cutH y : ℝ) * ‖∑ n ∈ range (gridT y - 1),
            ZMod.stdAddChar ((n : ZMod (cutH y)) * (j : ZMod (cutH y)))‖
          ≤ 1 / (cutH y : ℝ) * ((cutH y : ℝ) / (2 * j) +
              (cutH y : ℝ) / (2 * ((cutH y - j : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hg (by positivity)
        _ = 0 + (1 / 2) * ((1 : ℝ) / j) + (1 / 2) * ((1 : ℝ) / ((cutH y - j : ℕ) : ℝ)) := by
            field_simp
            ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hA : ∑ j ∈ range (cutH y), (if j = 0 then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> norm_num
  have hB := PolyaVinogradov.sum_range_inv_le (cutH y)
  have hC : ∑ j ∈ range (cutH y), (1 : ℝ) / ((cutH y - j : ℕ) : ℝ) ≤ 1 + Real.log (cutH y) := by
    have hrefl : ∑ j ∈ range (cutH y), (1 : ℝ) / ((cutH y - j : ℕ) : ℝ) =
        ∑ j ∈ range (cutH y), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      rw [← Finset.sum_range_reflect (fun j => (1 : ℝ) / ((cutH y - j : ℕ) : ℝ)) (cutH y)]
      apply Finset.sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      have : cutH y - (cutH y - 1 - j) = j + 1 := by omega
      simp only [this]
    have hh : ∑ i ∈ range (cutH y), (1 : ℝ) / ((i + 1 : ℕ) : ℝ) = (harmonic (cutH y) : ℝ) := by
      simp only [harmonic]
      push_cast
      simp only [one_div]
    rw [hrefl, hh]
    exact harmonic_le_one_add_log (cutH y)
  linarith

lemma gridT_le (y k : ℕ) (hy : y ≤ 2 ^ (20 * k)) : gridT y ≤ 60 * k * y := by
  unfold gridT
  calc Nat.log 2 (y ^ (3 * y)) ≤ Nat.log 2 ((2 ^ (20 * k)) ^ (3 * y)) :=
        Nat.log_mono_right (Nat.pow_le_pow_left hy _)
    _ = 20 * k * (3 * y) := by rw [← pow_mul, Nat.log_pow (by norm_num)]
    _ = 60 * k * y := by ring

lemma log_cutH_le (y k : ℕ) (hk : 1 ≤ k) (hy : y ≤ 2 ^ (20 * k)) :
    Real.log (cutH y) ≤ 28 * k := by
  have hT := gridT_le y k hy
  have hk2 : 120 * k + 3 ≤ 2 ^ (20 * k) := by
    have hk3 : k < 2 ^ k := Nat.lt_two_pow_self
    calc 120 * k + 3 ≤ 2 ^ 7 * 2 ^ k := by omega
      _ = 2 ^ (7 + k) := by rw [pow_add]
      _ ≤ 2 ^ (20 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : cutH y ≤ 2 ^ (40 * k) := by
    calc cutH y = 2 * gridT y + 3 := rfl
      _ ≤ (120 * k + 3) * 2 ^ (20 * k) := by
          have hX : 1 ≤ 2 ^ (20 * k) := Nat.one_le_two_pow
          nlinarith
      _ ≤ 2 ^ (20 * k) * 2 ^ (20 * k) := Nat.mul_le_mul_right _ hk2
      _ = 2 ^ (40 * k) := by rw [← pow_add]; congr 1; omega
  have hpos : (0 : ℝ) < cutH y := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (cutH y))
  have h2 : (cutH y : ℝ) ≤ (2 : ℝ) ^ (40 * k) := by exact_mod_cast h1
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  calc Real.log (cutH y) ≤ Real.log ((2 : ℝ) ^ (40 * k)) := Real.log_le_log hpos h2
    _ = ((40 * k : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ 28 * k := by
        push_cast
        nlinarith [Real.log_two_lt_d9, Real.log_two_gt_d9]

/-- **Bilinear large sieve with a hyperbolic cut** `m n < y`: the cut costs only the factor
`2 + log (cutH y)`, where `cutH y ≤ 120 y log₂ y + 3`. -/
theorem cut_bilinear_large_sieve (Q : ℕ) (hQ : 2 ≤ Q) (y : ℕ) (hy : 2 ≤ y)
    (M₁ N₁ M₂ N₂ : ℕ) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (a b : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
        ‖∑ m ∈ Ico M₁ (M₁ + N₁), ∑ n ∈ Ico M₂ (M₂ + N₂),
          if m * n < y then a m * b n * χ (m * n) else 0‖ ≤
    (2 + Real.log (cutH y)) * Real.sqrt (
      ((N₁ + (1 + Real.log ((Q : ℝ) ^ 2)) * (Q : ℝ) ^ 2) * ∑ m ∈ Ico M₁ (M₁ + N₁), ‖a m‖ ^ 2) *
      ((N₂ + (1 + Real.log ((Q : ℝ) ^ 2)) * (Q : ℝ) ^ 2) *
        ∑ n ∈ Ico M₂ (M₂ + N₂), ‖b n‖ ^ 2)) := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P =
      ((N₁ + (1 + Real.log ((Q : ℝ) ^ 2)) * (Q : ℝ) ^ 2) * ∑ m ∈ Ico M₁ (M₁ + N₁), ‖a m‖ ^ 2) *
      ((N₂ + (1 + Real.log ((Q : ℝ) ^ 2)) * (Q : ℝ) ^ 2) *
        ∑ n ∈ Ico M₂ (M₂ + N₂), ‖b n‖ ^ 2) := ⟨_, rfl⟩
  rw [← hP]
  -- pointwise expansion of the cut
  have hpt : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
      ‖∑ m ∈ Ico M₁ (M₁ + N₁), ∑ n ∈ Ico M₂ (M₂ + N₂),
          if m * n < y then a m * b n * χ (m * n) else 0‖ ≤
      ∑ c : ZMod (cutH y), ‖cutCoeff y c‖ *
        ‖∑ m ∈ Ico M₁ (M₁ + N₁), ∑ n ∈ Ico M₂ (M₂ + N₂),
          (a m * cutTwist y c m) * (b n * cutTwist y c n) * χ (m * n)‖ := by
    intro q χ
    have h1 : ∀ m ∈ Ico M₁ (M₁ + N₁), ∀ n ∈ Ico M₂ (M₂ + N₂),
        (if m * n < y then a m * b n * χ (m * n) else 0) =
        ∑ c : ZMod (cutH y), cutCoeff y c *
          ((a m * cutTwist y c m) * (b n * cutTwist y c n) * χ (m * n)) := by
      intro m hm n hn
      rw [Finset.mem_Ico] at hm hn
      rw [cut_term y m n hy (by omega) (by omega)]
      apply Finset.sum_congr rfl
      intro c _
      ring
    have h2 : (∑ m ∈ Ico M₁ (M₁ + N₁), ∑ n ∈ Ico M₂ (M₂ + N₂),
          if m * n < y then a m * b n * χ (m * n) else 0) =
        ∑ c : ZMod (cutH y), cutCoeff y c *
          ∑ m ∈ Ico M₁ (M₁ + N₁), ∑ n ∈ Ico M₂ (M₂ + N₂),
            (a m * cutTwist y c m) * (b n * cutTwist y c n) * χ (m * n) := by
      calc (∑ m ∈ Ico M₁ (M₁ + N₁), ∑ n ∈ Ico M₂ (M₂ + N₂),
            if m * n < y then a m * b n * χ (m * n) else 0)
          = ∑ m ∈ Ico M₁ (M₁ + N₁), ∑ n ∈ Ico M₂ (M₂ + N₂), ∑ c : ZMod (cutH y),
              cutCoeff y c * ((a m * cutTwist y c m) * (b n * cutTwist y c n) * χ (m * n)) :=
            Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun n hn => h1 m hm n hn))
        _ = ∑ m ∈ Ico M₁ (M₁ + N₁), ∑ c : ZMod (cutH y), ∑ n ∈ Ico M₂ (M₂ + N₂),
              cutCoeff y c * ((a m * cutTwist y c m) * (b n * cutTwist y c n) * χ (m * n)) :=
            Finset.sum_congr rfl (fun m _ => Finset.sum_comm)
        _ = ∑ c : ZMod (cutH y), ∑ m ∈ Ico M₁ (M₁ + N₁), ∑ n ∈ Ico M₂ (M₂ + N₂),
              cutCoeff y c * ((a m * cutTwist y c m) * (b n * cutTwist y c n) * χ (m * n)) :=
            Finset.sum_comm
        _ = ∑ c : ZMod (cutH y), cutCoeff y c *
              ∑ m ∈ Ico M₁ (M₁ + N₁), ∑ n ∈ Ico M₂ (M₂ + N₂),
                (a m * cutTwist y c m) * (b n * cutTwist y c n) * χ (m * n) := by
            simp_rw [Finset.mul_sum]
    rw [h2]
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro c _
    rw [norm_mul]
  -- each twisted form obeys the bilinear large sieve
  have hE : ∀ c : ZMod (cutH y),
      ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
          ‖∑ m ∈ Ico M₁ (M₁ + N₁), ∑ n ∈ Ico M₂ (M₂ + N₂),
            (a m * cutTwist y c m) * (b n * cutTwist y c n) * χ (m * n)‖ ≤ Real.sqrt P := by
    intro c
    have h := MultLargeSieve.bilinear_large_sieve Q hQ M₁ N₁ M₂ N₂
      (fun m => a m * cutTwist y c m) (fun n => b n * cutTwist y c n)
    simp only [norm_mul, norm_cutTwist, mul_one] at h
    rw [← hP] at h
    exact (le_abs_self _).trans (Real.abs_le_sqrt h)
  calc ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
          ‖∑ m ∈ Ico M₁ (M₁ + N₁), ∑ n ∈ Ico M₂ (M₂ + N₂),
            if m * n < y then a m * b n * χ (m * n) else 0‖
      ≤ ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
          ∑ c : ZMod (cutH y), ‖cutCoeff y c‖ *
            ‖∑ m ∈ Ico M₁ (M₁ + N₁), ∑ n ∈ Ico M₂ (M₂ + N₂),
              (a m * cutTwist y c m) * (b n * cutTwist y c n) * χ (m * n)‖ := by
        apply Finset.sum_le_sum
        intro q _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro χ _
        exact hpt q χ
    _ = ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
          ∑ c : ZMod (cutH y), ‖cutCoeff y c‖ *
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
              ‖∑ m ∈ Ico M₁ (M₁ + N₁), ∑ n ∈ Ico M₂ (M₂ + N₂),
                (a m * cutTwist y c m) * (b n * cutTwist y c n) * χ (m * n)‖ := by
        apply Finset.sum_congr rfl
        intro q _
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.mul_sum]
    _ = ∑ q ∈ Icc 1 Q, ∑ c : ZMod (cutH y), ‖cutCoeff y c‖ * (((q : ℝ) / q.totient) *
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
              ‖∑ m ∈ Ico M₁ (M₁ + N₁), ∑ n ∈ Ico M₂ (M₂ + N₂),
                (a m * cutTwist y c m) * (b n * cutTwist y c n) * χ (m * n)‖) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        ring
    _ = ∑ c : ZMod (cutH y), ∑ q ∈ Icc 1 Q, ‖cutCoeff y c‖ * (((q : ℝ) / q.totient) *
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
              ‖∑ m ∈ Ico M₁ (M₁ + N₁), ∑ n ∈ Ico M₂ (M₂ + N₂),
                (a m * cutTwist y c m) * (b n * cutTwist y c n) * χ (m * n)‖) :=
        Finset.sum_comm
    _ = ∑ c : ZMod (cutH y), ‖cutCoeff y c‖ * ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
              ‖∑ m ∈ Ico M₁ (M₁ + N₁), ∑ n ∈ Ico M₂ (M₂ + N₂),
                (a m * cutTwist y c m) * (b n * cutTwist y c n) * χ (m * n)‖ := by
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.mul_sum]
    _ ≤ ∑ c : ZMod (cutH y), ‖cutCoeff y c‖ * Real.sqrt P :=
        Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (hE c) (norm_nonneg _))
    _ = (∑ c : ZMod (cutH y), ‖cutCoeff y c‖) * Real.sqrt P := (Finset.sum_mul _ _ _).symm
    _ ≤ (2 + Real.log (cutH y)) * Real.sqrt P :=
        mul_le_mul_of_nonneg_right (sum_norm_cutCoeff_le y) (Real.sqrt_nonneg _)

end MV

end

namespace MV
open Finset

/-! ## Dirichlet convolutions as sums over the hyperbola -/

lemma sum_range_divisorsAntidiagonal {M : Type*} [AddCommMonoid M] (G : ℕ × ℕ → M) (y A B : ℕ)
    (hA : y ≤ A) (hB : y ≤ B) :
    ∑ n ∈ range y, ∑ x ∈ Nat.divisorsAntidiagonal n, G x =
      ∑ a ∈ Ico 1 A, ∑ b ∈ Ico 1 B, if a * b < y then G (a, b) else 0 := by
  have hR : (∑ a ∈ Ico 1 A, ∑ b ∈ Ico 1 B, if a * b < y then G (a, b) else 0) =
      ∑ x ∈ ((Ico 1 A) ×ˢ (Ico 1 B)).filter (fun x : ℕ × ℕ => x.1 * x.2 < y), G x := by
    rw [Finset.sum_filter, Finset.sum_product]
  have hmaps : ∀ x ∈ ((Ico 1 A) ×ˢ (Ico 1 B)).filter (fun x : ℕ × ℕ => x.1 * x.2 < y),
      x.1 * x.2 ∈ range y := by
    intro x hx
    rw [mem_filter] at hx
    exact mem_range.mpr hx.2
  rw [hR, ← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 * x.2) hmaps G]
  apply Finset.sum_congr rfl
  intro n hn
  rw [mem_range] at hn
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [mem_filter, mem_product, mem_Ico, Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨h3, h4⟩
    have hx1 : x.1 ≠ 0 := by
      rintro h
      rw [h, zero_mul] at h3
      exact h4 h3.symm
    have hx2 : x.2 ≠ 0 := by
      rintro h
      rw [h, mul_zero] at h3
      exact h4 h3.symm
    have hle1 : x.1 ≤ n := by
      rw [← h3]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hx2)
    have hle2 : x.2 ≤ n := by
      rw [← h3]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hx1)
    exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, h3⟩
  · rintro ⟨⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, _⟩, h3⟩
    refine ⟨h3, ?_⟩
    rw [← h3]
    exact Nat.mul_ne_zero (by omega) (by omega)

/-- A twisted sum of a Dirichlet convolution, as a sum over the lattice points under the
hyperbola `a b < y`. -/
lemma sum_conv (f g : ArithmeticFunction ℝ) (F : ℕ → ℂ) (y A B : ℕ) (hA : y ≤ A) (hB : y ≤ B) :
    ∑ n ∈ range y, (((f * g) n : ℝ) : ℂ) * F n =
      ∑ a ∈ Ico 1 A, ∑ b ∈ Ico 1 B,
        if a * b < y then ((f a : ℝ) : ℂ) * ((g b : ℝ) : ℂ) * F (a * b) else 0 := by
  refine Eq.trans ?_ (sum_range_divisorsAntidiagonal
    (fun x : ℕ × ℕ => ((f x.1 : ℝ) : ℂ) * ((g x.2 : ℝ) : ℂ) * F (x.1 * x.2)) y A B hA hB)
  apply Finset.sum_congr rfl
  intro n _
  rw [ArithmeticFunction.mul_apply]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]

lemma sum_abs_conv_le (f g : ArithmeticFunction ℝ) (y : ℕ) :
    ∑ d ∈ Ico 1 y, |(f * g) d| ≤ (∑ a ∈ Ico 1 y, |f a|) * (∑ b ∈ Ico 1 y, |g b|) := by
  have h1 : ∑ d ∈ Ico 1 y, |(f * g) d| ≤
      ∑ d ∈ range y, ∑ x ∈ Nat.divisorsAntidiagonal d, |f x.1| * |g x.2| := by
    calc ∑ d ∈ Ico 1 y, |(f * g) d| ≤ ∑ d ∈ range y, |(f * g) d| :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (by intro d hd; rw [mem_Ico] at hd; exact mem_range.mpr hd.2)
            (fun _ _ _ => abs_nonneg _)
      _ ≤ _ := by
          apply Finset.sum_le_sum
          intro d _
          rw [ArithmeticFunction.mul_apply]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          apply Finset.sum_le_sum
          intro x _
          rw [abs_mul]
  rw [sum_range_divisorsAntidiagonal (fun x : ℕ × ℕ => |f x.1| * |g x.2|) y y y le_rfl le_rfl]
    at h1
  refine h1.trans ?_
  rw [Finset.sum_mul_sum]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  split_ifs
  · exact le_rfl
  · positivity

lemma filter_mul_lt (y d : ℕ) (hd : 1 ≤ d) (hy : 1 ≤ y) :
    (Ico 1 y).filter (fun r => d * r < y) = Ico 1 ((y - 1) / d + 1) := by
  ext r
  simp only [mem_filter, mem_Ico]
  have hiff : d * r < y ↔ r ≤ (y - 1) / d := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < d), mul_comm]
    omega
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩
    have := hiff.mp h2
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    have h3 : d * r < y := hiff.mpr (by omega)
    refine ⟨⟨h1, ?_⟩, h3⟩
    calc r ≤ d * r := Nat.le_mul_of_pos_left r (by omega)
      _ < y := h3

/-- **Type I sums**: a convolution `f * g` twisted by a character is bounded by the `ℓ¹` norm
of `f` times a uniform bound for the twisted sums of `g` over initial segments. -/
lemma typeI_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ) (y : ℕ)
    (B : ℝ) (hg : ∀ N ≤ y, ‖∑ r ∈ Ico 1 N, ((g r : ℝ) : ℂ) * χ r‖ ≤ B) :
    ‖∑ n ∈ range y, (((f * g) n : ℝ) : ℂ) * χ n‖ ≤ (∑ d ∈ Ico 1 y, |f d|) * B := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  rw [sum_conv f g (fun n => χ n) y y y le_rfl le_rfl]
  have hinner : ∀ d ∈ Ico 1 y,
      (∑ b ∈ Ico 1 y, if d * b < y then
          ((f d : ℝ) : ℂ) * ((g b : ℝ) : ℂ) * χ ((d * b : ℕ) : ZMod q) else 0) =
      ((f d : ℝ) : ℂ) * χ d * ∑ r ∈ Ico 1 ((y - 1) / d + 1), ((g r : ℝ) : ℂ) * χ r := by
    intro d hd
    rw [mem_Ico] at hd
    rw [← Finset.sum_filter, filter_mul_lt y d hd.1 hy, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    push_cast
    rw [map_mul]
    ring
  rw [Finset.sum_congr rfl hinner]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d hd
  rw [mem_Ico] at hd
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hN : (y - 1) / d + 1 ≤ y := by
    have : (y - 1) / d ≤ y - 1 := Nat.div_le_self _ _
    omega
  have h1 : ‖χ (d : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  have h2 := hg _ hN
  have h3 : |f d| * ‖χ (d : ZMod q)‖ ≤ |f d| := by
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (f d))
    linarith
  calc |f d| * ‖χ (d : ZMod q)‖ * ‖∑ r ∈ Ico 1 ((y - 1) / d + 1), ((g r : ℝ) : ℂ) * χ r‖
      ≤ |f d| * ‖∑ r ∈ Ico 1 ((y - 1) / d + 1), ((g r : ℝ) : ℂ) * χ r‖ :=
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ ≤ |f d| * B := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

/-! ## Summation by parts -/

lemma abel_ineq (f : ℕ → ℝ) (g : ℕ → ℂ) (n : ℕ) :
    ‖∑ i ∈ range n, (f i : ℂ) * g i‖ ≤ |f (n - 1)| * ‖∑ i ∈ range n, g i‖ +
      ∑ i ∈ range (n - 1), |f (i + 1) - f i| * ‖∑ j ∈ range (i + 1), g j‖ := by
  have h := Finset.sum_range_by_parts f g n
  have h' : ∑ i ∈ range n, (f i : ℂ) * g i = ∑ i ∈ range n, f i • g i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.real_smul]
  rw [h', h]
  refine (norm_sub_le _ _).trans ?_
  refine add_le_add ?_ ?_
  · rw [norm_smul, Real.norm_eq_abs]
  · refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul, Real.norm_eq_abs]

lemma abel_bound_mono (f : ℕ → ℝ) (hf : Monotone f) (hf0 : 0 ≤ f 0) (g : ℕ → ℂ) (n : ℕ) (B : ℝ)
    (hB : ∀ m ≤ n, ‖∑ i ∈ range m, g i‖ ≤ B) :
    ‖∑ i ∈ range n, (f i : ℂ) * g i‖ ≤ 2 * f (n - 1) * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  refine (abel_ineq f g n).trans ?_
  have hfn : 0 ≤ f (n - 1) := hf0.trans (hf (Nat.zero_le _))
  have h1 : |f (n - 1)| * ‖∑ i ∈ range n, g i‖ ≤ f (n - 1) * B := by
    rw [abs_of_nonneg hfn]
    exact mul_le_mul_of_nonneg_left (hB n le_rfl) hfn
  have h2 : ∑ i ∈ range (n - 1), |f (i + 1) - f i| * ‖∑ j ∈ range (i + 1), g j‖ ≤
      ∑ i ∈ range (n - 1), (f (i + 1) - f i) * B := by
    apply Finset.sum_le_sum
    intro i hi
    rw [mem_range] at hi
    have hd : 0 ≤ f (i + 1) - f i := sub_nonneg.mpr (hf (Nat.le_succ i))
    rw [abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left (hB (i + 1) (by omega)) hd
  rw [← Finset.sum_mul, Finset.sum_range_sub] at h2
  nlinarith [mul_nonneg hf0 hB0]

/-! ## The three type I parts of Vaughan's identity -/

lemma pv_Ico {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (a b : ℕ) : ‖∑ n ∈ Ico a b, χ n‖ ≤ Real.sqrt q * (1 + Real.log q) := by
  rcases le_or_gt b a with h | h
  · rw [Finset.Ico_eq_empty (by omega)]
    have := Real.log_natCast_nonneg q
    simp only [Finset.sum_empty, norm_zero]
    positivity
  · have := PolyaVinogradov.polya_vinogradov hq hχ a (b - a)
    rwa [Nat.add_sub_cancel' h.le] at this

lemma sum_abs_lowPart_le (f : ArithmeticFunction ℝ) (U : ℕ) (s : Finset ℕ) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ n, 1 ≤ n → n ≤ U → |f n| ≤ c) :
    ∑ n ∈ s, |VaughanIdentity.lowPart f U n| ≤ U * c := by
  calc ∑ n ∈ s, |VaughanIdentity.lowPart f U n|
      ≤ ∑ n ∈ s, (if 1 ≤ n ∧ n ≤ U then c else 0) := by
        apply Finset.sum_le_sum
        intro n _
        rw [VaughanIdentity.lowPart_apply]
        by_cases h1 : 1 ≤ n
        · by_cases h2 : n ≤ U
          · rw [if_pos h2, if_pos ⟨h1, h2⟩]
            exact hc n h1 h2
          · rw [if_neg h2, if_neg (fun h => h2 h.2)]
            simp
        · obtain rfl : n = 0 := by omega
          simp
    _ = ((s.filter (fun n => 1 ≤ n ∧ n ≤ U)).card : ℝ) * c := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ U * c := by
        apply mul_le_mul_of_nonneg_right _ hc0
        have hsub : s.filter (fun n => 1 ≤ n ∧ n ≤ U) ⊆ Ico 1 (U + 1) := by
          intro n hn
          rw [mem_filter] at hn
          rw [mem_Ico]
          omega
        have := Finset.card_le_card hsub
        rw [Nat.card_Ico] at this
        exact_mod_cast (by omega : (s.filter (fun n => 1 ≤ n ∧ n ≤ U)).card ≤ U)

lemma abs_moebius_real_le (n : ℕ) :
    |(ArithmeticFunction.moebius : ArithmeticFunction ℝ) n| ≤ 1 := by
  rw [ArithmeticFunction.intCoe_apply]
  have h := ArithmeticFunction.abs_moebius_le_one (n := n)
  exact_mod_cast h

lemma abs_vonMangoldt_le (U n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ U) :
    |ArithmeticFunction.vonMangoldt n| ≤ Real.log U := by
  rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2))

lemma norm_T0_le {q : ℕ} (χ : DirichletCharacter ℂ q) (U y : ℕ) :
    ‖∑ n ∈ range y,
      ((VaughanIdentity.lowPart ArithmeticFunction.vonMangoldt U n : ℝ) : ℂ) * χ n‖ ≤
      U * Real.log U := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ range y,
        ‖((VaughanIdentity.lowPart ArithmeticFunction.vonMangoldt U n : ℝ) : ℂ) * χ n‖
      ≤ ∑ n ∈ range y, |VaughanIdentity.lowPart ArithmeticFunction.vonMangoldt U n| := by
        apply Finset.sum_le_sum
        intro n _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (DirichletCharacter.norm_le_one χ _)
    _ ≤ U * Real.log U :=
        sum_abs_lowPart_le _ U _ _ (Real.log_natCast_nonneg U) (abs_vonMangoldt_le U)

lemma norm_T1_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (V y : ℕ) :
    ‖∑ n ∈ range y,
      (((VaughanIdentity.lowPart (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V *
        ArithmeticFunction.log) n : ℝ) : ℂ) * χ n‖ ≤
      V * (2 * Real.log y * (Real.sqrt q * (1 + Real.log q))) := by
  have hlq := Real.log_natCast_nonneg q
  have hly := Real.log_natCast_nonneg y
  have hP : 0 ≤ Real.sqrt q * (1 + Real.log q) := by positivity
  have hg : ∀ N ≤ y, ‖∑ r ∈ Ico 1 N, ((ArithmeticFunction.log r : ℝ) : ℂ) * χ r‖ ≤
      2 * Real.log y * (Real.sqrt q * (1 + Real.log q)) := by
    intro N hN
    have h0 : ∑ r ∈ Ico 1 N, ((ArithmeticFunction.log r : ℝ) : ℂ) * χ r =
        ∑ r ∈ range N, ((Real.log r : ℝ) : ℂ) * χ r := by
      simp only [ArithmeticFunction.log_apply]
      rw [Finset.range_eq_Ico]
      apply Finset.sum_subset
      · intro r hr
        rw [mem_Ico] at hr ⊢
        omega
      · intro r hr hr'
        rw [mem_Ico] at hr hr'
        obtain rfl : r = 0 := by omega
        simp
    rw [h0]
    have hmono : Monotone (fun i : ℕ => Real.log (i : ℝ)) := by
      intro a b hab
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simpa using Real.log_natCast_nonneg b
      · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)
    have hab := abel_bound_mono (fun i : ℕ => Real.log (i : ℝ)) hmono (by simp)
      (fun i : ℕ => χ (i : ZMod q)) N (Real.sqrt q * (1 + Real.log q)) (fun m _ => by
        have := pv_Ico hq hχ 0 m
        rwa [← Finset.range_eq_Ico] at this)
    refine hab.trans ?_
    have hlog : Real.log ((N - 1 : ℕ) : ℝ) ≤ Real.log y := by
      rcases Nat.lt_or_ge N 2 with h | h
      · have h0 : N - 1 = 0 := by omega
        rw [h0]
        simpa using hly
      · exact Real.log_le_log (by exact_mod_cast (by omega : 0 < N - 1))
          (by exact_mod_cast (by omega : N - 1 ≤ y))
    have := mul_le_mul_of_nonneg_right hlog hP
    linarith
  refine (typeI_bound χ _ _ y _ hg).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have := sum_abs_lowPart_le (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V (Ico 1 y) 1
    zero_le_one (fun n _ _ => abs_moebius_real_le n)
  linarith

lemma norm_T2_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (U V y : ℕ) :
    ‖∑ n ∈ range y,
      (((VaughanIdentity.lowPart (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V *
        VaughanIdentity.lowPart ArithmeticFunction.vonMangoldt U *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ) * χ n‖ ≤
      (V * (U * Real.log U)) * (Real.sqrt q * (1 + Real.log q)) := by
  have hlq := Real.log_natCast_nonneg q
  have hlU := Real.log_natCast_nonneg U
  have hP : 0 ≤ Real.sqrt q * (1 + Real.log q) := by positivity
  have hg : ∀ N ≤ y, ‖∑ r ∈ Ico 1 N,
      (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) r : ℝ) : ℂ) * χ r‖ ≤
      Real.sqrt q * (1 + Real.log q) := by
    intro N _
    have h0 : ∑ r ∈ Ico 1 N, (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) r : ℝ) : ℂ) * χ r
        = ∑ r ∈ Ico 1 N, χ r := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [mem_Ico] at hr
      rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne (by omega)]
      simp
    rw [h0]
    exact pv_Ico hq hχ 1 N
  refine (typeI_bound χ _ _ y _ hg).trans ?_
  apply mul_le_mul_of_nonneg_right _ hP
  refine (sum_abs_conv_le _ _ y).trans ?_
  have h1 := sum_abs_lowPart_le (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V (Ico 1 y) 1
    zero_le_one (fun n _ _ => abs_moebius_real_le n)
  have h2 := sum_abs_lowPart_le ArithmeticFunction.vonMangoldt U (Ico 1 y) (Real.log U) hlU
    (abs_vonMangoldt_le U)
  calc (∑ a ∈ Ico 1 y, |VaughanIdentity.lowPart
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V a|) *
        (∑ b ∈ Ico 1 y, |VaughanIdentity.lowPart ArithmeticFunction.vonMangoldt U b|)
      ≤ ((V : ℝ) * 1) * (U * Real.log U) :=
        mul_le_mul h1 h2 (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
    _ = V * (U * Real.log U) := by ring

lemma pv_const_le (k q : ℕ) (hk : 1 ≤ k) (hq1 : 1 ≤ q) (hq2 : q < 2 ^ (9 * k)) :
    Real.sqrt q * (1 + Real.log q) ≤ (2 : ℝ) ^ (5 * k) * (8 * k) := by
  have hqR : (q : ℝ) ≤ (2 : ℝ) ^ (9 * k) := by exact_mod_cast hq2.le
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : Real.sqrt q ≤ (2 : ℝ) ^ (5 * k) := by
    rw [Real.sqrt_le_left (by positivity)]
    calc (q : ℝ) ≤ (2 : ℝ) ^ (9 * k) := hqR
      _ ≤ (2 : ℝ) ^ (10 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = ((2 : ℝ) ^ (5 * k)) ^ 2 := by
          rw [← pow_mul]
          congr 1
          ring
  have h2 : Real.log q ≤ 7 * k := by
    calc Real.log q ≤ Real.log ((2 : ℝ) ^ (9 * k)) :=
          Real.log_le_log (by exact_mod_cast hq1) hqR
      _ = ((9 * k : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ 7 * k := by
          push_cast
          have := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
            (by positivity : (0 : ℝ) ≤ 9 * k)
          linarith
  have h3 : 1 + Real.log q ≤ 8 * k := by linarith
  have h4 : 0 ≤ 1 + Real.log q := by
    have := Real.log_natCast_nonneg q
    linarith
  exact mul_le_mul h1 h3 h4 (by positivity)

/-- The three type I parts together, for a primitive character of conductor `q < 2^(9k)`,
`U = V = 2^(2k)` and `y ≤ 2^(20k)`. -/
lemma typeI_total (k q : ℕ) (hk : 1 ≤ k) [NeZero q] (hq1 : 2 ≤ q) (hq2 : q < 2 ^ (9 * k))
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (y : ℕ) (hy1 : 1 ≤ y)
    (hy : y ≤ 2 ^ (20 * k)) :
    ‖∑ n ∈ range y, ((VaughanIdentity.lowPart ArithmeticFunction.vonMangoldt (2 ^ (2 * k)) n : ℝ)
        : ℂ) * χ n‖ +
    ‖∑ n ∈ range y,
      (((VaughanIdentity.lowPart (ArithmeticFunction.moebius : ArithmeticFunction ℝ) (2 ^ (2 * k)) *
        ArithmeticFunction.log) n : ℝ) : ℂ) * χ n‖ +
    ‖∑ n ∈ range y,
      (((VaughanIdentity.lowPart (ArithmeticFunction.moebius : ArithmeticFunction ℝ) (2 ^ (2 * k)) *
        VaughanIdentity.lowPart ArithmeticFunction.vonMangoldt (2 ^ (2 * k)) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ) * χ n‖ ≤
    242 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (9 * k) := by
  have hP := pv_const_le k q hk (by omega) hq2
  have h0 := norm_T0_le χ (2 ^ (2 * k)) y
  have h1 := norm_T1_le hq1 hχ (2 ^ (2 * k)) y
  have h2 := norm_T2_le hq1 hχ (2 ^ (2 * k)) (2 ^ (2 * k)) y
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (2 : ℝ) ^ k := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by
    rw [ht]
    exact one_le_pow₀ (by norm_num)
  have hU : ((2 ^ (2 * k) : ℕ) : ℝ) = t ^ 2 := by
    push_cast
    rw [ht, ← pow_mul, mul_comm]
  have h5 : (2 : ℝ) ^ (5 * k) = t ^ 5 := by rw [ht, ← pow_mul, mul_comm]
  have h9 : (2 : ℝ) ^ (9 * k) = t ^ 9 := by rw [ht, ← pow_mul, mul_comm]
  have hlogU : Real.log ((2 ^ (2 * k) : ℕ) : ℝ) ≤ 2 * k := by
    push_cast
    rw [Real.log_pow]
    push_cast
    have := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by positivity : (0 : ℝ) ≤ 2 * k)
    linarith
  have hlogU0 := Real.log_natCast_nonneg (2 ^ (2 * k))
  have hlogy : Real.log (y : ℝ) ≤ 14 * k := by
    calc Real.log (y : ℝ) ≤ Real.log ((2 : ℝ) ^ (20 * k)) :=
          Real.log_le_log (by exact_mod_cast hy1) (by exact_mod_cast hy)
      _ = ((20 * k : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ 14 * k := by
          push_cast
          have := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
            (by positivity : (0 : ℝ) ≤ 20 * k)
          linarith
  have hlogy0 := Real.log_natCast_nonneg y
  have hlq := Real.log_natCast_nonneg q
  have hP0 : 0 ≤ Real.sqrt q * (1 + Real.log q) := by positivity
  rw [hU] at h0 h1 h2 hlogU hlogU0
  rw [h5] at hP
  rw [h9]
  have ht0 : 0 ≤ t := by linarith
  have e1 : t ^ 2 ≤ t ^ 9 := pow_le_pow_right₀ ht1 (by norm_num)
  have e2 : t ^ 7 ≤ t ^ 9 := pow_le_pow_right₀ ht1 (by norm_num)
  have e3 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have a1 : t ^ 2 * Real.log (t ^ 2) ≤ t ^ 2 * (2 * k) :=
    mul_le_mul_of_nonneg_left hlogU (by positivity)
  have b0 : t ^ 2 * (2 * (k : ℝ)) ≤ 2 * (k : ℝ) ^ 2 * t ^ 9 := by
    have := mul_le_mul e1 e3 (by positivity) (by positivity)
    linarith
  have a2 : Real.log (y : ℝ) * (Real.sqrt q * (1 + Real.log q)) ≤
      (14 * k) * (t ^ 5 * (8 * k)) := mul_le_mul hlogy hP hP0 (by positivity)
  have b1 : t ^ 2 * (2 * Real.log y * (Real.sqrt q * (1 + Real.log q))) ≤
      224 * (k : ℝ) ^ 2 * t ^ 9 := by
    have h := mul_le_mul_of_nonneg_left a2 (by positivity : (0 : ℝ) ≤ 2 * t ^ 2)
    have h' : 2 * t ^ 2 * ((14 * k) * (t ^ 5 * (8 * k))) = 224 * (k : ℝ) ^ 2 * t ^ 7 := by ring
    have h'' := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 224 * (k : ℝ) ^ 2)
    linarith
  have a3 : t ^ 2 * (t ^ 2 * Real.log (t ^ 2)) ≤ t ^ 2 * (t ^ 2 * (2 * k)) :=
    mul_le_mul_of_nonneg_left a1 (by positivity)
  have b2 : t ^ 2 * (t ^ 2 * Real.log (t ^ 2)) * (Real.sqrt q * (1 + Real.log q)) ≤
      16 * (k : ℝ) ^ 2 * t ^ 9 := by
    have h := mul_le_mul a3 hP hP0 (by positivity)
    have h' : t ^ 2 * (t ^ 2 * (2 * k)) * (t ^ 5 * (8 * k)) = 16 * (k : ℝ) ^ 2 * t ^ 9 := by ring
    linarith
  linarith [h0, h1, h2, a1, b0, b1, b2]

/-! ## The weighted sum over primitive characters -/

/-- The weighted sum over primitive characters of conductor `k^16 < q < 2^(9k)`. -/
noncomputable def W (k : ℕ) (F : (q : ℕ) → DirichletCharacter ℂ q → ℝ) : ℝ :=
  ∑ q ∈ (range (2 ^ (9 * k))).filter (fun q => k ^ 16 < q),
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q), F q χ) /
      (q.totient : ℝ)

lemma W_mono (k : ℕ) (F G : (q : ℕ) → DirichletCharacter ℂ q → ℝ)
    (h : ∀ q, k ^ 16 < q → q < 2 ^ (9 * k) → ∀ χ : DirichletCharacter ℂ q,
      χ.conductor = q → F q χ ≤ G q χ) : W k F ≤ W k G := by
  unfold W
  apply Finset.sum_le_sum
  intro q hq
  rw [mem_filter, mem_range] at hq
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro χ hχ
  exact h q hq.2 hq.1 χ (mem_filter.mp hχ).2

lemma W_add (k : ℕ) (F G : (q : ℕ) → DirichletCharacter ℂ q → ℝ) :
    W k (fun q χ => F q χ + G q χ) = W k F + W k G := by
  unfold W
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_add_distrib, add_div]

lemma W_const_mul (k : ℕ) (c : ℝ) (F : (q : ℕ) → DirichletCharacter ℂ q → ℝ) :
    W k (fun q χ => c * F q χ) = c * W k F := by
  unfold W
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Finset.mul_sum, mul_div_assoc]

lemma W_sum {ι : Type*} (s : Finset ι) (k : ℕ)
    (F : ι → (q : ℕ) → DirichletCharacter ℂ q → ℝ) :
    W k (fun q χ => ∑ i ∈ s, F i q χ) = ∑ i ∈ s, W k (F i) := by
  unfold W
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm, Finset.sum_div]

lemma card_prim_le (q : ℕ) [NeZero q] :
    (((univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q)).card : ℝ)
      ≤ q.totient := by
  have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [Nat.card_eq_fintype_card] at h
  have h2 : ((univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q)).card
      ≤ q.totient := by
    rw [← h, ← Finset.card_univ]
    exact Finset.card_filter_le _ _
  exact_mod_cast h2

lemma W_const_le (k : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    W k (fun _ _ => c) ≤ (2 : ℝ) ^ (9 * k) * c := by
  unfold W
  calc ∑ q ∈ (range (2 ^ (9 * k))).filter (fun q => k ^ 16 < q),
        (∑ _χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q), c) /
          (q.totient : ℝ)
      ≤ ∑ _q ∈ (range (2 ^ (9 * k))).filter (fun q => k ^ 16 < q), c := by
        apply Finset.sum_le_sum
        intro q hq
        rw [mem_filter, mem_range] at hq
        have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq.2
        have : NeZero q := ⟨hq0.ne'⟩
        rw [Finset.sum_const, nsmul_eq_mul]
        have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
        rw [div_le_iff₀ hφ]
        calc _ ≤ (q.totient : ℝ) * c := mul_le_mul_of_nonneg_right (card_prim_le q) hc
          _ = c * q.totient := mul_comm _ _
    _ = (((range (2 ^ (9 * k))).filter (fun q => k ^ 16 < q)).card : ℝ) * c := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (9 * k) * c := by
        apply mul_le_mul_of_nonneg_right _ hc
        have := Finset.card_filter_le (range (2 ^ (9 * k))) (fun q => k ^ 16 < q)
        rw [Finset.card_range] at this
        exact_mod_cast this

/-! ## From the von Mangoldt sums to the sums over primes -/

/-- The antitone weight `1 / log (max i 2)`. -/
noncomputable def invLog (i : ℕ) : ℝ := 1 / Real.log ((max i 2 : ℕ) : ℝ)

lemma log_max_pos (i : ℕ) : 0 < Real.log ((max i 2 : ℕ) : ℝ) := by
  have hmax : (2 : ℝ) ≤ ((max i 2 : ℕ) : ℝ) := by exact_mod_cast le_max_right i 2
  exact Real.log_pos (by linarith)

lemma invLog_nonneg (i : ℕ) : 0 ≤ invLog i := by
  unfold invLog
  exact (one_div_pos.mpr (log_max_pos i)).le

lemma invLog_antitone : Antitone invLog := by
  intro i j hij
  unfold invLog
  apply one_div_le_one_div_of_le (log_max_pos i)
  apply Real.log_le_log
  · have hmax : (2 : ℝ) ≤ ((max i 2 : ℕ) : ℝ) := by exact_mod_cast le_max_right i 2
    linarith
  · exact_mod_cast max_le_max hij le_rfl

lemma invLog_zero : invLog 0 = 1 / Real.log 2 := by
  unfold invLog
  simp

lemma invLog_mul_vonMangoldt_le (n : ℕ) : invLog n * ArithmeticFunction.vonMangoldt n ≤ 1 := by
  unfold invLog
  have hlogpos := log_max_pos n
  rw [one_div, inv_mul_le_iff₀ hlogpos, mul_one]
  calc ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    _ ≤ Real.log ((max n 2 : ℕ) : ℝ) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simpa using hlogpos.le
        · exact Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast le_max_left n 2)

lemma invLog_mul_vonMangoldt_prime {p : ℕ} (hp : p.Prime) :
    invLog p * ArithmeticFunction.vonMangoldt p = 1 := by
  unfold invLog
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp, max_eq_left hp.two_le]
  have hpos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  field_simp

lemma card_proper_prime_powers (k : ℕ) :
    ((range (2 ^ (20 * k))).filter
      (fun n => ArithmeticFunction.vonMangoldt n ≠ 0 ∧ ¬ n.Prime)).card ≤
      2 ^ (10 * k) * (20 * k) := by
  have hsub : (range (2 ^ (20 * k))).filter
      (fun n => ArithmeticFunction.vonMangoldt n ≠ 0 ∧ ¬ n.Prime) ⊆
      ((range (2 ^ (10 * k))) ×ˢ (range (20 * k))).image (fun x : ℕ × ℕ => x.1 ^ x.2) := by
    intro n hn
    rw [mem_filter, mem_range] at hn
    obtain ⟨hnX, hΛ, hnp⟩ := hn
    rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
    obtain ⟨p, j, hp, hj, rfl⟩ := hΛ
    have hj2 : 2 ≤ j := by
      by_contra h
      obtain rfl : j = 1 := by omega
      rw [pow_one] at hnp
      exact hnp hp
    rw [mem_image]
    refine ⟨(p, j), ?_, rfl⟩
    rw [mem_product, mem_range, mem_range]
    constructor
    · have h1 : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj2
      have h2 : p ^ 2 < (2 ^ (10 * k)) ^ 2 := by
        calc p ^ 2 ≤ p ^ j := h1
          _ < 2 ^ (20 * k) := hnX
          _ = (2 ^ (10 * k)) ^ 2 := by
              rw [← pow_mul]
              congr 1
              ring
      exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2
    · have h1 : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left hp.two_le j
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt h1 hnX)
  calc ((range (2 ^ (20 * k))).filter
        (fun n => ArithmeticFunction.vonMangoldt n ≠ 0 ∧ ¬ n.Prime)).card
      ≤ (((range (2 ^ (10 * k))) ×ˢ (range (20 * k))).image
          (fun x : ℕ × ℕ => x.1 ^ x.2)).card := Finset.card_le_card hsub
    _ ≤ ((range (2 ^ (10 * k))) ×ˢ (range (20 * k))).card := Finset.card_image_le
    _ = 2 ^ (10 * k) * (20 * k) := by
        rw [Finset.card_product, Finset.card_range, Finset.card_range]

lemma prime_sum_le {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) :
    ‖∑ p ∈ (range (2 ^ (20 * k))).filter Nat.Prime, χ p‖ ≤
      ‖∑ n ∈ range (2 ^ (20 * k)),
        (invLog n : ℂ) * (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n)‖ +
      (2 : ℝ) ^ (10 * k) * (20 * k) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = 2 ^ (20 * k) := ⟨_, rfl⟩
  rw [← hX]
  have hS : ∑ p ∈ (range X).filter Nat.Prime, χ p =
      ∑ n ∈ range X, (if n.Prime then (1 : ℂ) else 0) * χ n := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> simp
  have hsub : ‖(∑ n ∈ range X, (if n.Prime then (1 : ℂ) else 0) * χ n) -
      ∑ n ∈ range X, (invLog n : ℂ) * (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n)‖ ≤
      ∑ n ∈ range X,
        (if ArithmeticFunction.vonMangoldt n ≠ 0 ∧ ¬ n.Prime then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro n _
    have hχ1 : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    by_cases hp : n.Prime
    · have h1 : invLog n * ArithmeticFunction.vonMangoldt n = 1 :=
        invLog_mul_vonMangoldt_prime hp
      have h0 : (if n.Prime then (1 : ℂ) else 0) * χ n -
          (invLog n : ℂ) * (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n) = 0 := by
        rw [if_pos hp, ← mul_assoc, ← Complex.ofReal_mul, h1]
        simp
      rw [h0, norm_zero]
      split_ifs <;> norm_num
    · by_cases h0 : ArithmeticFunction.vonMangoldt n = 0
      · rw [if_neg hp, h0, if_neg (fun h => h.1 rfl)]
        simp
      · rw [if_neg hp, if_pos ⟨h0, hp⟩, zero_mul, zero_sub, norm_neg, ← mul_assoc,
          ← Complex.ofReal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 := invLog_mul_vonMangoldt_le n
        have h2 : 0 ≤ invLog n * ArithmeticFunction.vonMangoldt n :=
          mul_nonneg (invLog_nonneg n) ArithmeticFunction.vonMangoldt_nonneg
        rw [abs_of_nonneg h2]
        calc invLog n * ArithmeticFunction.vonMangoldt n * ‖χ (n : ZMod q)‖
            ≤ 1 * 1 := mul_le_mul h1 hχ1 (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
  have hcard : ∑ n ∈ range X,
      (if ArithmeticFunction.vonMangoldt n ≠ 0 ∧ ¬ n.Prime then (1 : ℝ) else 0) ≤
      (2 : ℝ) ^ (10 * k) * (20 * k) := by
    rw [Finset.sum_boole, hX]
    exact_mod_cast card_proper_prime_powers k
  rw [hS]
  calc ‖∑ n ∈ range X, (if n.Prime then (1 : ℂ) else 0) * χ n‖
      = ‖(∑ n ∈ range X, (invLog n : ℂ) *
            (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n)) +
          ((∑ n ∈ range X, (if n.Prime then (1 : ℂ) else 0) * χ n) -
            ∑ n ∈ range X, (invLog n : ℂ) *
              (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n))‖ := by
        congr 1
        ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (hsub.trans hcard))

/-- **Endgame**: a bound for the von Mangoldt sums at every fixed cut-off `y ≤ X` gives the
bound for the sums over primes (Abel summation in sum form, prime powers counted trivially). -/
theorem endgame (k : ℕ) (B : ℝ)
    (hB : ∀ y ≤ 2 ^ (20 * k), W k (fun q χ =>
      ‖∑ n ∈ range y, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n‖) ≤ B) :
    W k (fun q χ => ‖∑ p ∈ (range (2 ^ (20 * k))).filter Nat.Prime, χ p‖) ≤
      B / Real.log 2 + (2 : ℝ) ^ (9 * k) * ((2 : ℝ) ^ (10 * k) * (20 * k)) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = 2 ^ (20 * k) := ⟨_, rfl⟩
  rw [← hX] at hB ⊢
  have hpt : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
      ‖∑ p ∈ (range X).filter Nat.Prime, χ p‖ ≤
      (invLog (X - 1) * ‖∑ j ∈ range X, ((ArithmeticFunction.vonMangoldt j : ℝ) : ℂ) * χ j‖ +
        ∑ i ∈ range (X - 1), (invLog i - invLog (i + 1)) *
          ‖∑ j ∈ range (i + 1), ((ArithmeticFunction.vonMangoldt j : ℝ) : ℂ) * χ j‖) +
      (2 : ℝ) ^ (10 * k) * (20 * k) := by
    intro q χ
    have h1 := prime_sum_le χ k
    rw [← hX] at h1
    refine h1.trans (add_le_add ?_ le_rfl)
    have h := abel_ineq invLog
      (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n) X
    refine h.trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (invLog_nonneg _)]
    · apply Finset.sum_le_sum
      intro i _
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (invLog_antitone (Nat.le_succ i)))]
  have e1 : W k (fun q χ =>
      (invLog (X - 1) * ‖∑ j ∈ range X, ((ArithmeticFunction.vonMangoldt j : ℝ) : ℂ) * χ j‖ +
        ∑ i ∈ range (X - 1), (invLog i - invLog (i + 1)) *
          ‖∑ j ∈ range (i + 1), ((ArithmeticFunction.vonMangoldt j : ℝ) : ℂ) * χ j‖) +
      (2 : ℝ) ^ (10 * k) * (20 * k)) =
      (invLog (X - 1) * W k (fun q χ =>
          ‖∑ j ∈ range X, ((ArithmeticFunction.vonMangoldt j : ℝ) : ℂ) * χ j‖) +
        ∑ i ∈ range (X - 1), (invLog i - invLog (i + 1)) * W k (fun q χ =>
          ‖∑ j ∈ range (i + 1), ((ArithmeticFunction.vonMangoldt j : ℝ) : ℂ) * χ j‖)) +
      W k (fun _ _ => (2 : ℝ) ^ (10 * k) * (20 * k)) := by
    rw [W_add, W_add, W_const_mul, W_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [W_const_mul]
  have hB0 : 0 ≤ B := by
    have h := hB 0 (Nat.zero_le _)
    refine le_trans ?_ h
    unfold W
    simp
  calc W k (fun q χ => ‖∑ p ∈ (range X).filter Nat.Prime, χ p‖)
      ≤ W k (fun q χ =>
      (invLog (X - 1) * ‖∑ j ∈ range X, ((ArithmeticFunction.vonMangoldt j : ℝ) : ℂ) * χ j‖ +
        ∑ i ∈ range (X - 1), (invLog i - invLog (i + 1)) *
          ‖∑ j ∈ range (i + 1), ((ArithmeticFunction.vonMangoldt j : ℝ) : ℂ) * χ j‖) +
      (2 : ℝ) ^ (10 * k) * (20 * k)) := W_mono k _ _ (fun q _ _ χ _ => hpt q χ)
    _ = (invLog (X - 1) * W k (fun q χ =>
          ‖∑ j ∈ range X, ((ArithmeticFunction.vonMangoldt j : ℝ) : ℂ) * χ j‖) +
        ∑ i ∈ range (X - 1), (invLog i - invLog (i + 1)) * W k (fun q χ =>
          ‖∑ j ∈ range (i + 1), ((ArithmeticFunction.vonMangoldt j : ℝ) : ℂ) * χ j‖)) +
      W k (fun _ _ => (2 : ℝ) ^ (10 * k) * (20 * k)) := e1
    _ ≤ (invLog (X - 1) * B + ∑ i ∈ range (X - 1), (invLog i - invLog (i + 1)) * B) +
        (2 : ℝ) ^ (9 * k) * ((2 : ℝ) ^ (10 * k) * (20 * k)) := by
        refine add_le_add (add_le_add ?_ ?_) (W_const_le k _ (by positivity))
        · exact mul_le_mul_of_nonneg_left (hB X le_rfl) (invLog_nonneg _)
        · apply Finset.sum_le_sum
          intro i hi
          rw [mem_range] at hi
          exact mul_le_mul_of_nonneg_left (hB (i + 1) (by omega))
            (sub_nonneg.mpr (invLog_antitone (Nat.le_succ i)))
    _ = B / Real.log 2 + (2 : ℝ) ^ (9 * k) * ((2 : ℝ) ^ (10 * k) * (20 * k)) := by
        rw [← Finset.sum_mul, Finset.sum_range_sub', invLog_zero]
        ring

/-! ## Powers against exponentials -/

lemma pow_le_two_pow (n k : ℕ) (h : 4 * n ^ 2 ≤ k) : k ^ n ≤ 2 ^ k := by
  have hs1 : 2 * n ≤ Nat.sqrt k := by
    rw [Nat.le_sqrt']
    calc (2 * n) ^ 2 = 4 * n ^ 2 := by ring
      _ ≤ k := h
  have hs2 : k < (Nat.sqrt k + 1) ^ 2 := Nat.lt_succ_sqrt' k
  have hs3 : Nat.sqrt k ^ 2 ≤ k := Nat.sqrt_le' k
  have hs4 : Nat.sqrt k + 1 ≤ 2 ^ Nat.sqrt k := Nat.lt_two_pow_self
  calc k ^ n ≤ ((Nat.sqrt k + 1) ^ 2) ^ n := Nat.pow_le_pow_left hs2.le n
    _ = (Nat.sqrt k + 1) ^ (2 * n) := by rw [← pow_mul]
    _ ≤ (Nat.sqrt k + 1) ^ Nat.sqrt k := Nat.pow_le_pow_right (by omega) hs1
    _ ≤ (2 ^ Nat.sqrt k) ^ Nat.sqrt k := Nat.pow_le_pow_left hs4 _
    _ = 2 ^ (Nat.sqrt k ^ 2) := by rw [← pow_mul, sq]
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hs3

/-! ## The bilinear part of Vaughan's identity -/

/-- `μ` restricted to the arguments above `V`. -/
noncomputable def muHi (V : ℕ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.moebius : ArithmeticFunction ℝ) -
    VaughanIdentity.lowPart (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V

/-- `n ↦ Σ_{e ∣ n, e > U} Λ(e)`. -/
noncomputable def lamHiZ (U : ℕ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.vonMangoldt - VaughanIdentity.lowPart ArithmeticFunction.vonMangoldt U) *
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

lemma muHi_apply (V m : ℕ) : muHi V m =
    if m ≤ V then 0 else (ArithmeticFunction.moebius : ArithmeticFunction ℝ) m := by
  unfold muHi
  rw [VaughanIdentity.sub_apply', VaughanIdentity.lowPart_apply]
  split_ifs <;> simp

lemma abs_muHi_le (V m : ℕ) : |muHi V m| ≤ 1 := by
  rw [muHi_apply]
  split_ifs
  · simp
  · exact abs_moebius_real_le m

lemma muHi_eq_zero (V m : ℕ) (h : m ≤ V) : muHi V m = 0 := by
  rw [muHi_apply, if_pos h]

lemma lamHiZ_apply (U n : ℕ) : lamHiZ U n =
    ∑ i ∈ n.divisors, if i ≤ U then 0 else ArithmeticFunction.vonMangoldt i := by
  unfold lamHiZ
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [VaughanIdentity.sub_apply', VaughanIdentity.lowPart_apply]
  split_ifs <;> simp

lemma lamHiZ_nonneg (U n : ℕ) : 0 ≤ lamHiZ U n := by
  rw [lamHiZ_apply]
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

lemma lamHiZ_le_log (U n : ℕ) : lamHiZ U n ≤ Real.log n := by
  rw [lamHiZ_apply, ← ArithmeticFunction.vonMangoldt_sum]
  apply Finset.sum_le_sum
  intro i _
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

lemma lamHiZ_eq_zero (U n : ℕ) (h : n ≤ U) : lamHiZ U n = 0 := by
  rw [lamHiZ_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [if_pos ((Nat.divisor_le hi).trans h)]

lemma sum_sq_muHi_le (V M : ℕ) :
    ∑ m ∈ Ico M (M + M), ‖((muHi V m : ℝ) : ℂ)‖ ^ 2 ≤ M := by
  have h : ∀ m ∈ Ico M (M + M), ‖((muHi V m : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
    intro m _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_muHi_le V m)
  have := Finset.sum_le_card_nsmul _ _ _ h
  rw [Nat.card_Ico, nsmul_eq_mul, mul_one] at this
  refine this.trans (le_of_eq ?_)
  congr 1
  omega

lemma sum_sq_muHi_eq_zero (V M : ℕ) (h : M + M ≤ V + 1) :
    ∑ m ∈ Ico M (M + M), ‖((muHi V m : ℝ) : ℂ)‖ ^ 2 = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  rw [mem_Ico] at hm
  rw [muHi_eq_zero V m (by omega)]
  simp

lemma sum_sq_lamHiZ_le (U N : ℕ) (c : ℝ) (hc : ∀ n, 1 ≤ n → n ≤ N → Real.log n ≤ c) :
    ∑ n ∈ Ico 1 (1 + N), ‖((lamHiZ U n : ℝ) : ℂ)‖ ^ 2 ≤ N * c ^ 2 := by
  have h : ∀ n ∈ Ico 1 (1 + N), ‖((lamHiZ U n : ℝ) : ℂ)‖ ^ 2 ≤ c ^ 2 := by
    intro n hn
    rw [mem_Ico] at hn
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (lamHiZ_nonneg U n)]
    exact pow_le_pow_left₀ (lamHiZ_nonneg U n)
      ((lamHiZ_le_log U n).trans (hc n hn.1 (by omega))) 2
  have := Finset.sum_le_card_nsmul _ _ _ h
  rw [Nat.card_Ico, nsmul_eq_mul] at this
  refine this.trans (le_of_eq ?_)
  congr 2
  omega

lemma sum_sq_lamHiZ_eq_zero (U N : ℕ) (h : N ≤ U) :
    ∑ n ∈ Ico 1 (1 + N), ‖((lamHiZ U n : ℝ) : ℂ)‖ ^ 2 = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  rw [mem_Ico] at hn
  rw [lamHiZ_eq_zero U n (by omega)]
  simp

/-- The `j`-th dyadic block of the bilinear part, with the cut `m n < y`. -/
noncomputable def blk (k y j : ℕ) (q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m ∈ Ico (2 ^ j) (2 ^ j + 2 ^ j), ∑ n ∈ Ico 1 (1 + y / 2 ^ j),
    if m * n < y then
      ((muHi (2 ^ (2 * k)) m : ℝ) : ℂ) * ((lamHiZ (2 ^ (2 * k)) n : ℝ) : ℂ) * χ (m * n)
    else 0

lemma log_nat_le (n k : ℕ) (h1 : 1 ≤ n) (h : n ≤ 2 ^ (20 * k)) :
    Real.log (n : ℝ) ≤ 14 * k := by
  calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (20 * k)) :=
        Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h)
    _ = ((20 * k : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ 14 * k := by
        push_cast
        have := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
          (by positivity : (0 : ℝ) ≤ 20 * k)
        linarith

/-- The real inequality behind one block: `P ≤ Z²`. -/
lemma block_arith (t D C' Mr Nr Cr A Bs K : ℝ) (ht0 : 0 ≤ t) (hD0 : 0 ≤ D) (hC'0 : 0 ≤ C')
    (hDC : 0 ≤ D ^ 2 - 3 * C') (hMr0 : 0 ≤ Mr) (hNr0 : 0 ≤ Nr) (hA0 : 0 ≤ A) (hBs0 : 0 ≤ Bs)
    (hCr0 : 0 ≤ Cr) (hCle : Cr ≤ C') (hA1 : A ≤ Mr) (hB1 : Bs ≤ Nr * K ^ 2)
    (hMN : Mr * Nr ≤ t ^ 20) (hs : Mr + Nr ≤ 3 * t ^ 18) :
    ((Mr + Cr) * A) * ((Nr + Cr) * Bs) ≤ (K * (t ^ 20 + D * t ^ 19 + C' * t ^ 10)) ^ 2 := by
  have s1 : (Mr + Cr) * A ≤ (Mr + C') * Mr :=
    mul_le_mul (add_le_add le_rfl hCle) hA1 hA0 (add_nonneg hMr0 hC'0)
  have s2 : (Nr + Cr) * Bs ≤ (Nr + C') * (Nr * K ^ 2) :=
    mul_le_mul (add_le_add le_rfl hCle) hB1 hBs0 (add_nonneg hNr0 hC'0)
  have s3 : ((Mr + Cr) * A) * ((Nr + Cr) * Bs) ≤
      ((Mr + C') * Mr) * ((Nr + C') * (Nr * K ^ 2)) :=
    mul_le_mul s1 s2 (mul_nonneg (add_nonneg hNr0 hCr0) hBs0)
      (mul_nonneg (add_nonneg hMr0 hC'0) hMr0)
  have hp0 : 0 ≤ Mr * Nr := mul_nonneg hMr0 hNr0
  have c1 : (Mr * Nr) * (Mr * Nr) ≤ t ^ 20 * t ^ 20 :=
    mul_le_mul hMN hMN hp0 (pow_nonneg ht0 20)
  have c2 : C' * (Mr * Nr) * (Mr + Nr) ≤ C' * t ^ 20 * (3 * t ^ 18) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hMN hC'0) hs (add_nonneg hMr0 hNr0)
      (mul_nonneg hC'0 (pow_nonneg ht0 20))
  have c3 : C' ^ 2 * (Mr * Nr) ≤ C' ^ 2 * t ^ 20 :=
    mul_le_mul_of_nonneg_left hMN (sq_nonneg _)
  have s4 : ((Mr + C') * Mr) * ((Nr + C') * (Nr * K ^ 2)) =
      K ^ 2 * ((Mr * Nr) * (Mr * Nr) + C' * (Mr * Nr) * (Mr + Nr) + C' ^ 2 * (Mr * Nr)) := by
    ring
  have e : (t ^ 20 + D * t ^ 19 + C' * t ^ 10) ^ 2 -
      (t ^ 20 * t ^ 20 + C' * t ^ 20 * (3 * t ^ 18) + C' ^ 2 * t ^ 20) =
      (D ^ 2 - 3 * C') * t ^ 38 + 2 * D * t ^ 39 + 2 * C' * t ^ 30 +
        2 * (D * C') * t ^ 29 := by ring
  have h : 0 ≤ (D ^ 2 - 3 * C') * t ^ 38 + 2 * D * t ^ 39 + 2 * C' * t ^ 30 +
      2 * (D * C') * t ^ 29 := by
    have p1 := mul_nonneg hDC (pow_nonneg ht0 38)
    have p2 : 0 ≤ 2 * D * t ^ 39 :=
      mul_nonneg (mul_nonneg zero_le_two hD0) (pow_nonneg ht0 39)
    have p3 : 0 ≤ 2 * C' * t ^ 30 :=
      mul_nonneg (mul_nonneg zero_le_two hC'0) (pow_nonneg ht0 30)
    have p4 : 0 ≤ 2 * (D * C') * t ^ 29 :=
      mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hD0 hC'0)) (pow_nonneg ht0 29)
    exact add_nonneg (add_nonneg (add_nonneg p1 p2) p3) p4
  rw [← e] at h
  have s5 := sub_nonneg.mp h
  rw [mul_pow]
  calc ((Mr + Cr) * A) * ((Nr + Cr) * Bs)
      ≤ ((Mr + C') * Mr) * ((Nr + C') * (Nr * K ^ 2)) := s3
    _ = K ^ 2 * ((Mr * Nr) * (Mr * Nr) + C' * (Mr * Nr) * (Mr + Nr) +
          C' ^ 2 * (Mr * Nr)) := s4
    _ ≤ K ^ 2 * (t ^ 20 * t ^ 20 + C' * t ^ 20 * (3 * t ^ 18) + C' ^ 2 * t ^ 20) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add c1 c2) c3) (sq_nonneg _)
    _ ≤ K ^ 2 * (t ^ 20 + D * t ^ 19 + C' * t ^ 10) ^ 2 :=
        mul_le_mul_of_nonneg_left s5 (sq_nonneg _)

/-- One dyadic block and one dyadic range of conductors. -/
lemma block_bound (k : ℕ) (hk : 1 ≤ k) (R : ℕ) (hR1 : 1 ≤ R) (hR2 : 2 * R ≤ 2 ^ (10 * k))
    (y : ℕ) (hy2 : 2 ≤ y) (hy : y ≤ 2 ^ (20 * k)) (j : ℕ) :
    ∑ q ∈ Icc 1 (2 * R), ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
        ‖blk k y j q χ‖ ≤
    420 * (k : ℝ) ^ 2 * (((2 : ℝ) ^ k) ^ 20 + 14 * k * R * ((2 : ℝ) ^ k) ^ 19 +
      60 * k * (R : ℝ) ^ 2 * ((2 : ℝ) ^ k) ^ 10) := by
  have hcut := cut_bilinear_large_sieve (2 * R) (by omega) y hy2 (2 ^ j) (2 ^ j) 1 (y / 2 ^ j)
    Nat.one_le_two_pow le_rfl (fun m => ((muHi (2 ^ (2 * k)) m : ℝ) : ℂ))
    (fun n => ((lamHiZ (2 ^ (2 * k)) n : ℝ) : ℂ))
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (2 : ℝ) ^ k := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A =
      ∑ m ∈ Ico (2 ^ j) (2 ^ j + 2 ^ j), ‖((muHi (2 ^ (2 * k)) m : ℝ) : ℂ)‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Bs, hBs⟩ : ∃ Bs : ℝ, Bs =
      ∑ n ∈ Ico 1 (1 + y / 2 ^ j), ‖((lamHiZ (2 ^ (2 * k)) n : ℝ) : ℂ)‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Cr, hCr⟩ : ∃ Cr : ℝ, Cr =
      (1 + Real.log (((2 * R : ℕ) : ℝ) ^ 2)) * ((2 * R : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Mr, hMr⟩ : ∃ Mr : ℝ, Mr = ((2 ^ j : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Nr, hNr⟩ : ∃ Nr : ℝ, Nr = ((y / 2 ^ j : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hA, ← hBs, ← hCr, ← hMr, ← hNr] at hcut
  rw [← ht]
  unfold blk
  refine hcut.trans ?_
  clear hcut
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht1 : 1 ≤ t := by
    rw [ht]
    exact one_le_pow₀ (by norm_num)
  have ht0 : 0 ≤ t := le_trans zero_le_one ht1
  have hMr0 : 0 ≤ Mr := by rw [hMr]; exact Nat.cast_nonneg _
  have hNr0 : 0 ≤ Nr := by rw [hNr]; exact Nat.cast_nonneg _
  have hA0 : 0 ≤ A := by rw [hA]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hBs0 : 0 ≤ Bs := by rw [hBs]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hX : ((2 ^ (20 * k) : ℕ) : ℝ) = t ^ 20 := by
    push_cast
    rw [ht, ← pow_mul, mul_comm]
  have hUc : ((2 ^ (2 * k) : ℕ) : ℝ) = t ^ 2 := by
    push_cast
    rw [ht, ← pow_mul, mul_comm]
  have hQ2 : ((2 * R : ℕ) : ℝ) ^ 2 = 4 * (R : ℝ) ^ 2 := by
    push_cast
    ring
  have hQnat : (2 * R) ^ 2 ≤ 2 ^ (20 * k) := by
    calc (2 * R) ^ 2 ≤ (2 ^ (10 * k)) ^ 2 := Nat.pow_le_pow_left hR2 2
      _ = 2 ^ (20 * k) := by
          rw [← pow_mul]
          congr 1
          ring
  have hlogQ : Real.log (((2 * R : ℕ) : ℝ) ^ 2) ≤ 14 * k := by
    have := log_nat_le ((2 * R) ^ 2) k (Nat.one_le_pow _ _ (by omega)) hQnat
    rwa [Nat.cast_pow] at this
  have hlogQ0 : 0 ≤ Real.log (((2 * R : ℕ) : ℝ) ^ 2) := by
    apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ ((2 * R : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * R)
    exact one_le_pow₀ h1
  have hCr0 : 0 ≤ Cr := by
    rw [hCr]
    exact mul_nonneg (by linarith only [hlogQ0]) (sq_nonneg _)
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = 60 * k * (R : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 14 * k * (R : ℝ) := ⟨_, rfl⟩
  have hCle : Cr ≤ C' := by
    rw [hCr, hC']
    have h1 : 1 + Real.log (((2 * R : ℕ) : ℝ) ^ 2) ≤ 15 * k := by linarith only [hlogQ, hkR]
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ((2 * R : ℕ) : ℝ))
    rw [hQ2] at h2 ⊢
    linarith only [h2]
  have hC'0 : 0 ≤ C' := by rw [hC']; positivity
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hDC : 0 ≤ D ^ 2 - 3 * C' := by
    have h1 : D ^ 2 - 3 * C' = (R : ℝ) ^ 2 * k * (196 * k - 180) := by
      rw [hD, hC']
      ring
    rw [h1]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [hkR]))
      (by linarith only [hkR])
  have hA1 : A ≤ Mr := by
    rw [hA, hMr]
    exact sum_sq_muHi_le _ _
  have hB1 : Bs ≤ Nr * (14 * k) ^ 2 := by
    rw [hBs, hNr]
    exact sum_sq_lamHiZ_le _ _ _ (fun n hn1 hn2 =>
      log_nat_le n k hn1 ((hn2.trans (Nat.div_le_self _ _)).trans hy))
  have hMN : Mr * Nr ≤ t ^ 20 := by
    rw [hMr, hNr, ← hX]
    exact_mod_cast (Nat.mul_div_le y (2 ^ j)).trans hy
  have hP : ((Mr + Cr) * A) * ((Nr + Cr) * Bs) ≤
      ((14 * k) * (t ^ 20 + D * t ^ 19 + C' * t ^ 10)) ^ 2 := by
    by_cases hc1 : 2 ^ j + 2 ^ j ≤ 2 ^ (2 * k) + 1
    · have h0 : A = 0 := by
        rw [hA]
        exact sum_sq_muHi_eq_zero _ _ hc1
      rw [h0, mul_zero, zero_mul]
      exact sq_nonneg _
    by_cases hc2 : y / 2 ^ j ≤ 2 ^ (2 * k)
    · have h0 : Bs = 0 := by
        rw [hBs]
        exact sum_sq_lamHiZ_eq_zero _ _ hc2
      rw [h0, mul_zero, mul_zero]
      exact sq_nonneg _
    have hM2 : t ^ 2 + 2 ≤ 2 * Mr := by
      rw [hMr, ← hUc]
      have h1 : 2 ^ (2 * k) + 2 ≤ 2 * 2 ^ j := by omega
      exact_mod_cast h1
    have hN2 : t ^ 2 + 1 ≤ Nr := by
      rw [hNr, ← hUc]
      have h1 : 2 ^ (2 * k) + 1 ≤ y / 2 ^ j := by omega
      exact_mod_cast h1
    have ht2 : 0 < t ^ 2 := by positivity
    have hM18 : Mr ≤ t ^ 18 := by
      have h1 : Mr * t ^ 2 ≤ t ^ 18 * t ^ 2 := by
        calc Mr * t ^ 2 ≤ Mr * Nr :=
              mul_le_mul_of_nonneg_left (by linarith only [hN2]) hMr0
          _ ≤ t ^ 20 := hMN
          _ = t ^ 18 * t ^ 2 := by ring
      exact le_of_mul_le_mul_right h1 ht2
    have hN18 : Nr ≤ 2 * t ^ 18 := by
      have h1 : Nr * t ^ 2 ≤ (2 * t ^ 18) * t ^ 2 := by
        calc Nr * t ^ 2 ≤ Nr * (2 * Mr) :=
              mul_le_mul_of_nonneg_left (by linarith only [hM2]) hNr0
          _ = 2 * (Mr * Nr) := by ring
          _ ≤ 2 * t ^ 20 := by linarith only [hMN]
          _ = (2 * t ^ 18) * t ^ 2 := by ring
      exact le_of_mul_le_mul_right h1 ht2
    exact block_arith t D C' Mr Nr Cr A Bs (14 * k) ht0 hD0 hC'0 hDC hMr0 hNr0 hA0 hBs0 hCr0
      hCle hA1 hB1 hMN (by linarith only [hM18, hN18])
  have hZ0 : 0 ≤ (14 * k) * (t ^ 20 + D * t ^ 19 + C' * t ^ 10) := by positivity
  have hsqrt : Real.sqrt (((Mr + Cr) * A) * ((Nr + Cr) * Bs)) ≤
      (14 * k) * (t ^ 20 + D * t ^ 19 + C' * t ^ 10) := Real.sqrt_le_iff.mpr ⟨hZ0, hP⟩
  have hlogH := log_cutH_le y k hk hy
  have hfac : 2 + Real.log (cutH y) ≤ 30 * k := by linarith only [hlogH, hkR]
  calc (2 + Real.log (cutH y)) * Real.sqrt (((Mr + Cr) * A) * ((Nr + Cr) * Bs))
      ≤ (30 * k) * ((14 * k) * (t ^ 20 + D * t ^ 19 + C' * t ^ 10)) :=
        mul_le_mul hfac hsqrt (Real.sqrt_nonneg _) (by positivity)
    _ = 420 * (k : ℝ) ^ 2 * (t ^ 20 + 14 * k * R * t ^ 19 + 60 * k * (R : ℝ) ^ 2 * t ^ 10) := by
        rw [hD, hC']
        ring

/-! ## Dyadic ranges -/

lemma sum_Ioc_dyadic (R I : ℕ) (g : ℕ → ℝ) :
    ∑ q ∈ Ioc R (R * 2 ^ I), g q =
      ∑ i ∈ range I, ∑ q ∈ Ioc (R * 2 ^ i) (R * 2 ^ (i + 1)), g q := by
  induction I with
  | zero => simp
  | succ I ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (Finset.sum_Ioc_consecutive g (Nat.le_mul_of_pos_right R (by positivity))
      (Nat.mul_le_mul_left R (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ I)))).symm

lemma sum_Ico_dyadic {M : Type*} [AddCommMonoid M] (J : ℕ) (f : ℕ → M) :
    ∑ m ∈ Ico 1 (2 ^ J), f m = ∑ j ∈ range J, ∑ m ∈ Ico (2 ^ j) (2 ^ j + 2 ^ j), f m := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h2 : 2 ^ J + 2 ^ J = 2 ^ (J + 1) := by ring
    rw [Finset.sum_range_succ, ← ih, h2]
    exact (Finset.sum_Ico_consecutive f Nat.one_le_two_pow
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ J))).symm

lemma sum_char_swap {ι : Type*} (s : Finset ι) (Q : ℕ)
    (F : ι → (q : ℕ) → DirichletCharacter ℂ q → ℝ) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
        ∑ j ∈ s, F j q χ =
    ∑ j ∈ s, ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
        F j q χ := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm, Finset.mul_sum]

/-- The weight `1/φ(q)` on a dyadic range `(R, 2R]` is at most `(q/φ(q))/R`. -/
lemma W_le_dyadic (k : ℕ) (hk : 1 ≤ k) (F : (q : ℕ) → DirichletCharacter ℂ q → ℝ)
    (hF : ∀ q χ, 0 ≤ F q χ) :
    W k F ≤ ∑ i ∈ range (9 * k), (1 / ((k ^ 16 * 2 ^ i : ℕ) : ℝ)) *
      ∑ q ∈ Icc (1 : ℕ) (2 * (k ^ 16 * 2 ^ i)), ((q : ℝ) / q.totient) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
          F q χ := by
  have hS : ∀ q : ℕ, 0 ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ => χ.conductor = q), F q χ := fun q => Finset.sum_nonneg (fun χ _ => hF q χ)
  have hG : ∀ q : ℕ, 0 ≤ (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ => χ.conductor = q), F q χ) / (q.totient : ℝ) :=
    fun q => div_nonneg (hS q) (Nat.cast_nonneg _)
  unfold W
  calc ∑ q ∈ (range (2 ^ (9 * k))).filter (fun q => k ^ 16 < q),
        (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
          F q χ) / (q.totient : ℝ)
      ≤ ∑ q ∈ Ioc (k ^ 16) (k ^ 16 * 2 ^ (9 * k)),
        (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
          F q χ) / (q.totient : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          rw [mem_filter, mem_range] at hq
          rw [mem_Ioc]
          refine ⟨hq.2, ?_⟩
          calc q ≤ 2 ^ (9 * k) := hq.1.le
            _ ≤ k ^ 16 * 2 ^ (9 * k) := Nat.le_mul_of_pos_left _ (by positivity)
        · intro q _ _
          exact hG q
    _ = ∑ i ∈ range (9 * k), ∑ q ∈ Ioc (k ^ 16 * 2 ^ i) (k ^ 16 * 2 ^ (i + 1)),
        (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
          F q χ) / (q.totient : ℝ) := sum_Ioc_dyadic _ _ _
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        have hRi : 1 ≤ k ^ 16 * 2 ^ i := Nat.one_le_iff_ne_zero.mpr (by positivity)
        have hRiR : (0 : ℝ) < ((k ^ 16 * 2 ^ i : ℕ) : ℝ) := by exact_mod_cast hRi
        have h2 : k ^ 16 * 2 ^ (i + 1) = 2 * (k ^ 16 * 2 ^ i) := by ring
        rw [Finset.mul_sum, h2]
        calc ∑ q ∈ Ioc ((k ^ 16 * 2 ^ i : ℕ)) (2 * (k ^ 16 * 2 ^ i)),
              (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
                (fun χ => χ.conductor = q), F q χ) / (q.totient : ℝ)
            ≤ ∑ q ∈ Ioc ((k ^ 16 * 2 ^ i : ℕ)) (2 * (k ^ 16 * 2 ^ i)),
              (1 / ((k ^ 16 * 2 ^ i : ℕ) : ℝ)) * (((q : ℝ) / q.totient) *
                ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
                  (fun χ => χ.conductor = q), F q χ) := by
              apply Finset.sum_le_sum
              intro q hq
              rw [mem_Ioc] at hq
              have hqR : ((k ^ 16 * 2 ^ i : ℕ) : ℝ) ≤ q := by exact_mod_cast hq.1.le
              have h1 : (1 : ℝ) ≤ (q : ℝ) / ((k ^ 16 * 2 ^ i : ℕ) : ℝ) :=
                (one_le_div hRiR).mpr hqR
              have h3 : (1 / ((k ^ 16 * 2 ^ i : ℕ) : ℝ)) * (((q : ℝ) / q.totient) *
                  ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
                    (fun χ => χ.conductor = q), F q χ) =
                  ((q : ℝ) / ((k ^ 16 * 2 ^ i : ℕ) : ℝ)) *
                    ((∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
                      (fun χ => χ.conductor = q), F q χ) / (q.totient : ℝ)) := by
                ring
              rw [h3]
              exact le_mul_of_one_le_left (hG q) h1
          _ ≤ ∑ q ∈ Icc (1 : ℕ) (2 * (k ^ 16 * 2 ^ i)),
              (1 / ((k ^ 16 * 2 ^ i : ℕ) : ℝ)) * (((q : ℝ) / q.totient) *
                ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
                  (fun χ => χ.conductor = q), F q χ) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro q hq
                rw [mem_Ioc] at hq
                rw [mem_Icc]
                omega
              · intro q _ _
                exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hS q))

/-! ## The bilinear part, summed over blocks and conductor ranges -/

lemma typeII_arith (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ range (9 * k), (1 / ((k ^ 16 * 2 ^ i : ℕ) : ℝ)) * ∑ _j ∈ range (20 * k),
      (420 * (k : ℝ) ^ 2 * (((2 : ℝ) ^ k) ^ 20 +
        14 * k * ((k ^ 16 * 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ k) ^ 19 +
        60 * k * (((k ^ 16 * 2 ^ i : ℕ) : ℝ)) ^ 2 * ((2 : ℝ) ^ k) ^ 10)) ≤
    16800 * ((2 : ℝ) ^ k) ^ 20 / (k : ℝ) ^ 13 + 5594400 * (k : ℝ) ^ 21 * ((2 : ℝ) ^ k) ^ 19 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (2 : ℝ) ^ k := ⟨_, rfl⟩
  rw [← ht]
  have ht1 : 1 ≤ t := by
    rw [ht]
    exact one_le_pow₀ (by norm_num)
  have ht0 : 0 ≤ t := le_trans zero_le_one ht1
  have hterm : ∀ i ∈ range (9 * k), (1 / ((k ^ 16 * 2 ^ i : ℕ) : ℝ)) *
      ∑ _j ∈ range (20 * k), (420 * (k : ℝ) ^ 2 * (t ^ 20 +
        14 * k * ((k ^ 16 * 2 ^ i : ℕ) : ℝ) * t ^ 19 +
        60 * k * (((k ^ 16 * 2 ^ i : ℕ) : ℝ)) ^ 2 * t ^ 10)) ≤
      8400 * (k : ℝ) ^ 3 * (t ^ 20 / (k : ℝ) ^ 16) * (1 / 2) ^ i +
        8400 * (k : ℝ) ^ 3 * (14 * k * t ^ 19 + 60 * (k : ℝ) ^ 17 * t ^ 19) := by
    intro i hi
    rw [mem_range] at hi
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    have h2i : (2 : ℝ) ^ i ≤ t ^ 9 := by
      rw [ht, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have e2 : (2 : ℝ) ^ i * t ^ 10 ≤ t ^ 19 := by
      calc (2 : ℝ) ^ i * t ^ 10 ≤ t ^ 9 * t ^ 10 :=
            mul_le_mul_of_nonneg_right h2i (pow_nonneg ht0 10)
        _ = t ^ 19 := by ring
    have e3 := mul_le_mul_of_nonneg_left e2
      (by positivity : (0 : ℝ) ≤ 8400 * (k : ℝ) ^ 3 * (60 * (k : ℝ) ^ 17))
    calc _ = 8400 * (k : ℝ) ^ 3 * (t ^ 20 / (k : ℝ) ^ 16) * (1 / 2) ^ i +
          8400 * (k : ℝ) ^ 3 * (14 * k * t ^ 19 + 60 * (k : ℝ) ^ 17 * (2 ^ i * t ^ 10)) := by
          rw [one_div_pow]
          field_simp
          ring
      _ ≤ _ := by linarith only [e3]
  refine (Finset.sum_le_sum hterm).trans ?_
  have hsum1 : ∑ i ∈ range (9 * k), 8400 * (k : ℝ) ^ 3 * (t ^ 20 / (k : ℝ) ^ 16) * (1 / 2) ^ i =
      8400 * (k : ℝ) ^ 3 * (t ^ 20 / (k : ℝ) ^ 16) * ∑ i ∈ range (9 * k), ((1 : ℝ) / 2) ^ i := by
    rw [Finset.mul_sum]
  have hsum2 : ∑ _i ∈ range (9 * k),
      8400 * (k : ℝ) ^ 3 * (14 * k * t ^ 19 + 60 * (k : ℝ) ^ 17 * t ^ 19) =
      ((9 * k : ℕ) : ℝ) * (8400 * (k : ℝ) ^ 3 * (14 * k * t ^ 19 + 60 * (k : ℝ) ^ 17 * t ^ 19)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, hsum1, hsum2]
  have hgeo := sum_geometric_two_le (9 * k)
  have hc0 : 0 ≤ 8400 * (k : ℝ) ^ 3 * (t ^ 20 / (k : ℝ) ^ 16) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hgeo hc0
  have e4 : 8400 * (k : ℝ) ^ 3 * (t ^ 20 / (k : ℝ) ^ 16) * 2 = 16800 * t ^ 20 / (k : ℝ) ^ 13 := by
    field_simp
    ring
  have e5 : ((9 * k : ℕ) : ℝ) *
      (8400 * (k : ℝ) ^ 3 * (14 * k * t ^ 19 + 60 * (k : ℝ) ^ 17 * t ^ 19)) =
      1058400 * (k : ℝ) ^ 5 * t ^ 19 + 4536000 * (k : ℝ) ^ 21 * t ^ 19 := by
    push_cast
    ring
  have e6 : (k : ℝ) ^ 5 ≤ (k : ℝ) ^ 21 := pow_le_pow_right₀ hkR (by norm_num)
  have e7 := mul_le_mul_of_nonneg_right e6 (pow_nonneg ht0 19)
  rw [e5]
  rw [e4] at h1
  linarith only [h1, e7]

/-- **The bilinear part**: the type II term of Vaughan's identity with `U = V = 2^(2k)`, at a
fixed cut-off `y ≤ 2^(20k)`, summed over the primitive characters of conductor in
`(k^16, 2^(9k))` with weight `1/φ(q)`. -/
theorem typeII_total (k : ℕ) (hk : 1024 ≤ k) (y : ℕ) (hy2 : 2 ≤ y) (hy : y ≤ 2 ^ (20 * k)) :
    W k (fun q χ => ‖∑ n ∈ range y,
      (((muHi (2 ^ (2 * k)) * lamHiZ (2 ^ (2 * k))) n : ℝ) : ℂ) * χ n‖) ≤
    16800 * ((2 : ℝ) ^ k) ^ 20 / (k : ℝ) ^ 13 + 5594400 * (k : ℝ) ^ 21 * ((2 : ℝ) ^ k) ^ 19 := by
  have hk1 : 1 ≤ k := by omega
  have hpt : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
      ‖∑ n ∈ range y, (((muHi (2 ^ (2 * k)) * lamHiZ (2 ^ (2 * k))) n : ℝ) : ℂ) * χ n‖ ≤
        ∑ j ∈ range (20 * k), ‖blk k y j q χ‖ := by
    intro q χ
    rw [sum_conv (muHi (2 ^ (2 * k))) (lamHiZ (2 ^ (2 * k))) (fun n => χ n) y (2 ^ (20 * k))
      (y + 1) hy (Nat.le_succ y)]
    rw [sum_Ico_dyadic (20 * k)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => le_of_eq (congrArg norm ?_)))
    unfold blk
    apply Finset.sum_congr rfl
    intro m hm
    rw [mem_Ico] at hm
    have hsub : Ico 1 (1 + y / 2 ^ j) ⊆ Ico 1 (y + 1) := by
      intro n hn
      rw [mem_Ico] at hn ⊢
      have := Nat.div_le_self y (2 ^ j)
      omega
    symm
    refine Eq.trans (Finset.sum_congr rfl (fun n _ => ?_)) (Finset.sum_subset hsub ?_)
    · simp only [Nat.cast_mul]
    · intro n hn hn'
      rw [mem_Ico] at hn hn'
      have h1 : y < 2 ^ j * (y / 2 ^ j + 1) := Nat.lt_mul_div_succ y (by positivity)
      have h2 : ¬ (m * n < y) := by
        have h3 : 2 ^ j * (y / 2 ^ j + 1) ≤ m * n := Nat.mul_le_mul hm.1 (by omega)
        omega
      rw [if_neg h2]
  have hR2 : ∀ i ∈ range (9 * k), 2 * (k ^ 16 * 2 ^ i) ≤ 2 ^ (10 * k) := by
    intro i hi
    rw [mem_range] at hi
    have h16 : k ^ 16 ≤ 2 ^ k := pow_le_two_pow 16 k (by omega)
    calc 2 * (k ^ 16 * 2 ^ i) = k ^ 16 * 2 ^ (i + 1) := by ring
      _ ≤ 2 ^ k * 2 ^ (9 * k) :=
          Nat.mul_le_mul h16 (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 2 ^ (10 * k) := by
          rw [← pow_add]
          congr 1
          omega
  calc W k (fun q χ => ‖∑ n ∈ range y,
        (((muHi (2 ^ (2 * k)) * lamHiZ (2 ^ (2 * k))) n : ℝ) : ℂ) * χ n‖)
      ≤ W k (fun q χ => ∑ j ∈ range (20 * k), ‖blk k y j q χ‖) :=
        W_mono k _ _ (fun q _ _ χ _ => hpt q χ)
    _ ≤ ∑ i ∈ range (9 * k), (1 / ((k ^ 16 * 2 ^ i : ℕ) : ℝ)) *
          ∑ q ∈ Icc (1 : ℕ) (2 * (k ^ 16 * 2 ^ i)), ((q : ℝ) / q.totient) *
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
              ∑ j ∈ range (20 * k), ‖blk k y j q χ‖ :=
        W_le_dyadic k hk1 _ (fun q χ => Finset.sum_nonneg (fun j _ => norm_nonneg _))
    _ ≤ ∑ i ∈ range (9 * k), (1 / ((k ^ 16 * 2 ^ i : ℕ) : ℝ)) * ∑ _j ∈ range (20 * k),
          (420 * (k : ℝ) ^ 2 * (((2 : ℝ) ^ k) ^ 20 +
            14 * k * ((k ^ 16 * 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ k) ^ 19 +
            60 * k * (((k ^ 16 * 2 ^ i : ℕ) : ℝ)) ^ 2 * ((2 : ℝ) ^ k) ^ 10)) := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [sum_char_swap]
        apply Finset.sum_le_sum
        intro j _
        exact block_bound k hk1 (k ^ 16 * 2 ^ i) (Nat.one_le_iff_ne_zero.mpr (by positivity))
          (hR2 i hi) y hy2 hy j
    _ ≤ _ := typeII_arith k hk1

/-! ## Assembly -/

/-- Vaughan's identity at `n`, with the bilinear term written as `muHi * lamHiZ`. -/
lemma vaughan_split (U V n : ℕ) :
    ArithmeticFunction.vonMangoldt n =
      VaughanIdentity.lowPart ArithmeticFunction.vonMangoldt U n
      + (VaughanIdentity.lowPart (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V *
          ArithmeticFunction.log) n
      - (VaughanIdentity.lowPart (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V *
          VaughanIdentity.lowPart ArithmeticFunction.vonMangoldt U *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n
      + (muHi V * lamHiZ U) n := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (VaughanIdentity.vaughan_identity U V)
  simp only [ArithmeticFunction.add_apply, VaughanIdentity.sub_apply'] at h
  have hassoc : muHi V * lamHiZ U =
      ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) -
        VaughanIdentity.lowPart (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V) *
      (ArithmeticFunction.vonMangoldt - VaughanIdentity.lowPart ArithmeticFunction.vonMangoldt U) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
    unfold muHi lamHiZ
    exact (mul_assoc _ _ _).symm
  rw [hassoc]
  exact h

lemma norm_four_le (a b c d : ℂ) : ‖a + b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  calc ‖a + b - c + d‖ ≤ ‖a + b - c‖ + ‖d‖ := norm_add_le _ _
    _ ≤ (‖a + b‖ + ‖c‖) + ‖d‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ((‖a‖ + ‖b‖) + ‖c‖) + ‖d‖ :=
        add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl

/-- **The mean value at a fixed cut-off**: for every `y ≤ X = 2^(20k)`. -/
theorem mv_fixed (k : ℕ) (hk : 1024 ≤ k) (y : ℕ) (hy : y ≤ 2 ^ (20 * k)) :
    W k (fun q χ => ‖∑ n ∈ range y, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n‖) ≤
      16800 * ((2 : ℝ) ^ k) ^ 20 / (k : ℝ) ^ 13 +
        6000000 * (k : ℝ) ^ 21 * ((2 : ℝ) ^ k) ^ 19 := by
  have hk1 : 1 ≤ k := by omega
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  rcases Nat.lt_or_ge y 2 with hy2 | hy2
  · have h0 : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
        ‖∑ n ∈ range y, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n‖ = 0 := by
      intro q χ
      rw [norm_eq_zero]
      apply Finset.sum_eq_zero
      intro n hn
      rw [mem_range] at hn
      have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl <;> simp
    simp only [h0]
    have hW0 : W k (fun _ _ => (0 : ℝ)) = 0 := by
      unfold W
      simp
    rw [hW0]
    positivity
  have hpt : ∀ q, k ^ 16 < q → q < 2 ^ (9 * k) → ∀ χ : DirichletCharacter ℂ q,
      χ.conductor = q →
      ‖∑ n ∈ range y, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n‖ ≤
        242 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (9 * k) +
        ‖∑ n ∈ range y,
          (((muHi (2 ^ (2 * k)) * lamHiZ (2 ^ (2 * k))) n : ℝ) : ℂ) * χ n‖ := by
    intro q hq1 hq2 χ hχ
    have hq0 : 2 ≤ q := by
      have : 1 ≤ k ^ 16 := Nat.one_le_pow _ _ hk1
      omega
    have : NeZero q := ⟨by omega⟩
    have hprim : χ.IsPrimitive := (DirichletCharacter.isPrimitive_def χ).mpr hχ
    have hI := typeI_total k q hk1 hq0 hq2 hprim y (by omega) hy
    have hsplit : ∑ n ∈ range y, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n =
        ∑ n ∈ range y,
          (((VaughanIdentity.lowPart ArithmeticFunction.vonMangoldt (2 ^ (2 * k)) n : ℝ) : ℂ)
              * χ n +
            (((VaughanIdentity.lowPart (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
              (2 ^ (2 * k)) * ArithmeticFunction.log) n : ℝ) : ℂ) * χ n -
            (((VaughanIdentity.lowPart (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
              (2 ^ (2 * k)) * VaughanIdentity.lowPart ArithmeticFunction.vonMangoldt (2 ^ (2 * k)) *
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ) * χ n +
            (((muHi (2 ^ (2 * k)) * lamHiZ (2 ^ (2 * k))) n : ℝ) : ℂ) * χ n) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [vaughan_split (2 ^ (2 * k)) (2 ^ (2 * k)) n]
      push_cast
      ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    exact (norm_four_le _ _ _ _).trans (add_le_add hI le_rfl)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (2 : ℝ) ^ k := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by
    rw [ht]
    exact one_le_pow₀ (by norm_num)
  have ht0 : 0 ≤ t := le_trans zero_le_one ht1
  have h9 : (2 : ℝ) ^ (9 * k) = t ^ 9 := by rw [ht, ← pow_mul, mul_comm]
  have hII := typeII_total k hk y hy2 hy
  have hc := W_const_le k (242 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (9 * k)) (by positivity)
  rw [h9] at hc
  rw [← ht] at hII ⊢
  have e1 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 21 := pow_le_pow_right₀ hkR (by norm_num)
  have e2 : t ^ 18 ≤ t ^ 19 := pow_le_pow_right₀ ht1 (by norm_num)
  have e3 : (k : ℝ) ^ 2 * t ^ 18 ≤ (k : ℝ) ^ 21 * t ^ 19 :=
    mul_le_mul e1 e2 (pow_nonneg ht0 18) (by positivity)
  calc W k (fun q χ => ‖∑ n ∈ range y, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n‖)
      ≤ W k (fun q χ => 242 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (9 * k) +
        ‖∑ n ∈ range y,
          (((muHi (2 ^ (2 * k)) * lamHiZ (2 ^ (2 * k))) n : ℝ) : ℂ) * χ n‖) :=
        W_mono k _ _ hpt
    _ = W k (fun _ _ => 242 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (9 * k)) +
        W k (fun q χ => ‖∑ n ∈ range y,
          (((muHi (2 ^ (2 * k)) * lamHiZ (2 ^ (2 * k))) n : ℝ) : ℂ) * χ n‖) :=
        W_add k (fun _ _ => 242 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (9 * k))
          (fun q χ => ‖∑ n ∈ range y,
            (((muHi (2 ^ (2 * k)) * lamHiZ (2 ^ (2 * k))) n : ℝ) : ℂ) * χ n‖)
    _ ≤ t ^ 9 * (242 * (k : ℝ) ^ 2 * t ^ 9) +
        (16800 * t ^ 20 / (k : ℝ) ^ 13 + 5594400 * (k : ℝ) ^ 21 * t ^ 19) := by
        rw [h9]
        exact add_le_add hc hII
    _ ≤ 16800 * t ^ 20 / (k : ℝ) ^ 13 + 6000000 * (k : ℝ) ^ 21 * t ^ 19 := by
        have e4 : t ^ 9 * (242 * (k : ℝ) ^ 2 * t ^ 9) = 242 * ((k : ℝ) ^ 2 * t ^ 18) := by ring
        rw [e4]
        have e5 : 0 ≤ (k : ℝ) ^ 21 * t ^ 19 := by positivity
        linarith only [e3, e5]

/-- The final inequality in `k`. -/
lemma final_ineq (k : ℕ) (hk : 10000 ≤ k) :
    (k : ℝ) ^ 8 * ((16800 * ((2 : ℝ) ^ k) ^ 20 / (k : ℝ) ^ 13 +
        6000000 * (k : ℝ) ^ 21 * ((2 : ℝ) ^ k) ^ 19) / Real.log 2 +
      (2 : ℝ) ^ (9 * k) * ((2 : ℝ) ^ (10 * k) * (20 * k))) ≤ (2 : ℝ) ^ (20 * k) := by
  have hkR : (10000 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (2 : ℝ) ^ k := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (k : ℝ) := ⟨_, rfl⟩
  have h9 : (2 : ℝ) ^ (9 * k) = t ^ 9 := by rw [ht, ← pow_mul, mul_comm]
  have h10 : (2 : ℝ) ^ (10 * k) = t ^ 10 := by rw [ht, ← pow_mul, mul_comm]
  have h20 : (2 : ℝ) ^ (20 * k) = t ^ 20 := by rw [ht, ← pow_mul, mul_comm]
  have hpow : x ^ 31 ≤ t := by
    rw [hx, ht]
    exact_mod_cast pow_le_two_pow 31 k (by omega)
  rw [h9, h10, h20, ← ht, ← hx]
  rw [← hx] at hkR
  have ht0 : 0 < t := by
    rw [ht]
    positivity
  have hx0 : 0 < x := by linarith only [hkR]
  have hx1 : 1 ≤ x := by linarith only [hkR]
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 16800 * t ^ 20 / x ^ 13 := ⟨_, rfl⟩
  rw [← hd]
  have hd0 : 0 ≤ d := by
    rw [hd]
    positivity
  have hD : d * x ^ 13 = 16800 * t ^ 20 := by
    rw [hd]
    field_simp
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hB0 : 0 ≤ d + 6000000 * x ^ 21 * t ^ 19 := by positivity
  have hdiv : (d + 6000000 * x ^ 21 * t ^ 19) / Real.log 2 ≤
      1.45 * (d + 6000000 * x ^ 21 * t ^ 19) := by
    rw [div_le_iff₀ hlog]
    have h1 : (1 : ℝ) ≤ 1.45 * Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith only [this]
    have h2 := mul_le_mul_of_nonneg_right h1 hB0
    linarith only [h2]
  have h5 : (10 : ℝ) ^ 20 ≤ x ^ 5 := by
    calc (10 : ℝ) ^ 20 = (10000 : ℝ) ^ 5 := by norm_num
      _ ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hkR 5
  have f1 : x ^ 8 * d * 10 ^ 20 ≤ 16800 * t ^ 20 := by
    have h1 : x ^ 8 * d * x ^ 5 = 16800 * t ^ 20 := by
      rw [← hD]
      ring
    rw [← h1]
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  have hx29 : x ^ 9 ≤ x ^ 29 := pow_le_pow_right₀ hx1 (by norm_num)
  have hx2 : (10 : ℝ) ^ 8 ≤ x ^ 2 := by
    calc (10 : ℝ) ^ 8 = (10000 : ℝ) ^ 2 := by norm_num
      _ ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hkR 2
  have hx31 : (10 : ℝ) ^ 8 * x ^ 29 ≤ x ^ 31 := by
    have h1 := mul_le_mul_of_nonneg_right hx2 (pow_nonneg hx0.le 29)
    have h2 : x ^ 2 * x ^ 29 = x ^ 31 := by ring
    rw [h2] at h1
    exact h1
  have hx29' : 0 ≤ x ^ 29 := pow_nonneg hx0.le 29
  have g1 : 8700000 * x ^ 29 + 20 * x ^ 9 ≤ x ^ 31 / 2 := by
    norm_num at hx31
    linarith only [hx29, hx31, hx29']
  have f2 : (8700000 * x ^ 29 + 20 * x ^ 9) * t ^ 19 ≤ t ^ 20 / 2 := by
    calc (8700000 * x ^ 29 + 20 * x ^ 9) * t ^ 19 ≤ (x ^ 31 / 2) * t ^ 19 :=
          mul_le_mul_of_nonneg_right g1 (pow_nonneg ht0.le 19)
      _ ≤ (t / 2) * t ^ 19 :=
          mul_le_mul_of_nonneg_right (by linarith only [hpow]) (pow_nonneg ht0.le 19)
      _ = t ^ 20 / 2 := by ring
  have step1 : x ^ 8 * ((d + 6000000 * x ^ 21 * t ^ 19) / Real.log 2 +
      t ^ 9 * (t ^ 10 * (20 * x))) ≤
      x ^ 8 * (1.45 * (d + 6000000 * x ^ 21 * t ^ 19) + t ^ 9 * (t ^ 10 * (20 * x))) :=
    mul_le_mul_of_nonneg_left (by linarith only [hdiv]) (pow_nonneg hx0.le 8)
  have step2 : x ^ 8 * (1.45 * (d + 6000000 * x ^ 21 * t ^ 19) + t ^ 9 * (t ^ 10 * (20 * x))) =
      1.45 * (x ^ 8 * d) + (8700000 * x ^ 29 + 20 * x ^ 9) * t ^ 19 := by ring
  have ht20 : 0 ≤ t ^ 20 := pow_nonneg ht0.le 20
  rw [step2] at step1
  have f1' : x ^ 8 * d ≤ 16800 * t ^ 20 / 10 ^ 20 := by
    rw [le_div_iff₀ (by positivity)]
    exact f1
  refine step1.trans ?_
  have f3 : 1.45 * (x ^ 8 * d) ≤ t ^ 20 / 2 := by
    have h1 : 16800 * t ^ 20 / 10 ^ 20 ≤ t ^ 20 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [ht20]
    linarith only [f1', h1, ht20]
  linarith only [f2, f3]

end MV

theorem OMA.solution : OMA.R_oeis_a214016_R1_H1_R1_H1_R1_H2_R1.H2 := by
  refine ⟨10000, fun k hk => ?_⟩
  have h1 := MV.endgame k _ (fun y hy => MV.mv_fixed k (by omega) y hy)
  have h2 := MV.final_ineq k hk
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
