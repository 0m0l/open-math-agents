import OMAStatements.S_mo_515601

-- A numerical lipogram, MathOverflow 515601 by Dattier. Statement by @jarrettbranch.
-- Disproof by @IvanTrendafilov via Codex. The recurrence estimates are proved here.

namespace LipoRec
open Finset
noncomputable def phase (x : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * x) * Complex.I)
theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase, mul_add, add_mul, Complex.exp_add]
@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]
@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by simp [phase, Complex.norm_exp]
theorem phase_neg (x : ℝ) : phase (-x) = star (phase x) := by
  simp [phase, ← Complex.exp_conj, map_ofNat]
theorem phase_sub (x y : ℝ) : phase (x-y) = phase x * star (phase y) := by
  rw [sub_eq_add_neg, phase_add, phase_neg]
end LipoRec

namespace LipoRec
open Finset

/-- Distance to the nearest integer controls the chord of the unit circle. -/
theorem kernel_chord (x : ℝ) : 4 * |x - (round x : ℝ)| ≤ ‖phase x - 1‖ := by
  let y := x - (round x : ℝ)
  have hy : |y| ≤ (1 : ℝ) / 2 := abs_sub_round x
  have hphase : phase x = phase y := by
    have hi : phase (round x : ℝ) = 1 := by
      unfold phase
      push_cast
      rw [show 2 * (Real.pi : ℂ) * (round x : ℂ) * Complex.I =
          (round x : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I]
    calc
      phase x = phase (y + (round x : ℝ)) := congrArg phase (sub_add_cancel _ _).symm
      _ = phase y := by rw [phase_add, hi, mul_one]
  have harg : |Real.pi * y| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hy Real.pi_pos.le]
  change 4 * |y| ≤ _
  rw [hphase, phase, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * y / 2 = Real.pi * y by ring, Real.norm_eq_abs, abs_mul,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  calc
    _ = 2 * (2 / Real.pi * |Real.pi * y|) := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin harg) (by norm_num)

/-- A finite geometric sum estimate that also covers integral frequencies. -/
theorem geometric (x c : ℝ) (N : ℕ) :
    ∃ z : ℤ, |x-z| * ‖∑ n ∈ range N, phase (x*n+c)‖ ≤ 1 := by
  refine ⟨round x, ?_⟩
  let f : ℕ → ℂ := fun n => phase (x*n+c)
  have htel : (phase x - 1) * (∑ n ∈ range N, f n) = f N - f 0 := by
    rw [Finset.mul_sum, ← sum_range_sub f]
    apply sum_congr rfl
    intro n _
    dsimp [f]
    rw [sub_mul, one_mul, ← phase_add, Nat.cast_add, Nat.cast_one]
    ring_nf
  have hbound : 4 * |x - (round x : ℝ)| * ‖∑ n ∈ range N, f n‖ ≤ 2 := by
    calc
      _ ≤ ‖phase x - 1‖ * ‖∑ n ∈ range N, f n‖ :=
        mul_le_mul_of_nonneg_right (kernel_chord x) (norm_nonneg _)
      _ = ‖f N - f 0‖ := by rw [← norm_mul, htel]
      _ ≤ ‖f N‖ + ‖f 0‖ := norm_sub_le _ _
      _ = 2 := by simp [f]; norm_num
  change |x - (round x : ℝ)| * ‖∑ n ∈ range N, f n‖ ≤ 1
  linarith only [hbound]

/-- Expanding the norm square gives an ordered sum over all pairs. -/
theorem kernel_expand (t : ℝ) (H : ℕ) :
    ‖∑ a ∈ range H, phase (a*t)‖ ^ 2 =
      ∑ a ∈ range H, ∑ b ∈ range H, (phase (a*t-b*t)).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
    ← Complex.mul_conj, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, Complex.re_sum, phase_sub, Complex.star_def]

theorem kernel_small (R H : ℕ) (t : ℝ)
    (ht : ∀ z : ℤ, 1 < (R : ℝ) * |t-z|) :
    ‖∑ a ∈ range H, phase (a*t)‖ ^ 2 ≤ (R : ℝ)^2 := by
  obtain ⟨z, hz⟩ := geometric t 0 H
  simp only [add_zero, mul_comm t] at hz
  have h : ‖∑ a ∈ range H, phase (a*t)‖ ≤ (R : ℝ) := by
    calc
      _ = 1 * ‖∑ a ∈ range H, phase (a*t)‖ := (one_mul _).symm
      _ ≤ (R : ℝ) * |t-z| * ‖∑ a ∈ range H, phase (a*t)‖ :=
        mul_le_mul_of_nonneg_right (ht z).le (norm_nonneg _)
      _ ≤ (R : ℝ) * 1 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)
      _ = (R : ℝ) := mul_one _
  exact pow_le_pow_left₀ (norm_nonneg _) h _

theorem kernel_diff {H a b : ℕ} (ha : a ∈ range H) (hb : b ∈ range H)
    (hne : a ≠ b) :
    ∃ m : ℕ, 0 < m ∧ m ≤ H ∧ ∀ t : ℝ,
      (phase (a*t-b*t)).re = (phase (m*t)).re := by
  rw [mem_range] at ha hb
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨b-a, by omega, by omega, ?_⟩
    intro t
    rw [Nat.cast_sub h.le, sub_mul, ← neg_sub (b*t) (a*t), phase_neg,
      Complex.star_def, Complex.conj_re]
  · refine ⟨a-b, by omega, by omega, ?_⟩
    intro t
    rw [Nat.cast_sub h.le, sub_mul]

theorem kernel_pair_bound {N H a b : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (g : ℕ → ℝ)
    (hsmall : ∀ m : ℕ, 0 < m → m ≤ H →
      L * ‖∑ n ∈ range N, phase (m*g n)‖ < (N : ℝ))
    (ha : a ∈ range H) (hb : b ∈ range H) :
    (if a = b then L * (N : ℝ) else 0) - N ≤
      L * ∑ n ∈ range N, (phase (a*g n-b*g n)).re := by
  by_cases hab : a = b
  · subst b
    simp
  rw [if_neg hab, zero_sub]
  obtain ⟨m, hm, hmH, heq⟩ := kernel_diff ha hb hab
  simp_rw [heq]
  rw [← Complex.re_sum]
  have hreal := (abs_le.mp (Complex.abs_re_le_norm
    (∑ n ∈ range N, phase (m*g n)))).1
  linarith only [hsmall m hm hmH, mul_le_mul_of_nonneg_left hreal hL]

theorem kernel_lower {N H : ℕ} {L : ℝ} (hL : 0 ≤ L) (g : ℕ → ℝ)
    (hsmall : ∀ m : ℕ, 0 < m → m ≤ H →
      L * ‖∑ n ∈ range N, phase (m*g n)‖ < (N : ℝ)) :
    (H : ℝ) * (L*N - H*N) ≤
      L * ∑ n ∈ range N, ‖∑ a ∈ range H, phase (a*g n)‖ ^ 2 := by
  calc
    _ = ∑ a ∈ range H, ∑ b ∈ range H,
        ((if a = b then L * (N : ℝ) else 0) - N) := by
      symm
      trans ∑ _a ∈ range H, (L*N - (H : ℝ)*N)
      · apply sum_congr rfl
        intro a ha
        rw [sum_sub_distrib]
        simp [ha]
      · simp [mul_sub]
    _ ≤ ∑ a ∈ range H, ∑ b ∈ range H,
        L * ∑ n ∈ range N, (phase (a*g n-b*g n)).re := by
      exact sum_le_sum fun _ ha => sum_le_sum fun _ hb => kernel_pair_bound hL g hsmall ha hb
    _ = _ := by
      simp_rw [← Finset.mul_sum, kernel_expand]
      congr 1
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]

/-- If every point avoids the arc of radius 1/R, some small Fourier mode is large. -/
theorem detect : ∃ K : ℕ, ∀ (R N : ℕ), 2 ≤ R → 0 < N → ∀ g : ℕ → ℝ,
    (∀ n < N, ∀ z : ℤ, 1 < (R:ℝ) * |g n-z|) →
    ∃ m : ℕ, 0 < m ∧ m ≤ R^K ∧
      (N:ℝ) ≤ (R:ℝ)^K * ‖∑ n ∈ range N, phase (m*g n)‖ := by
  refine ⟨5, ?_⟩
  intro R N hR hN g hg
  by_contra! hsmall
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : 0 < R := by omega
  have hH : R^4 ≤ R^5 := Nat.pow_le_pow_right hR0 (by decide)
  have lo := kernel_lower (N := N) (H := R^4) (L := (R:ℝ)^5)
    (by positivity) g (fun m hm hmH => hsmall m hm (hmH.trans hH))
  have hi : (∑ n ∈ range N, ‖∑ a ∈ range (R^4), phase (a*g n)‖ ^ 2) ≤
      (N:ℝ) * (R:ℝ)^2 := by
    calc
      _ ≤ ∑ _n ∈ range N, (R:ℝ)^2 :=
        sum_le_sum fun n hn => kernel_small R _ _ (hg n (mem_range.mp hn))
      _ = _ := by simp
  have hgap : 0 < (R:ℝ)^2 - R - 1 := by nlinarith only [hR']
  have hcontr := lo.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  push_cast at hcontr
  linarith only [hcontr,
    mul_pos (show 0 < (N:ℝ) * (R:ℝ)^7 by positivity) hgap]

end LipoRec

/-!
A finite van der Corput step with no divisibility restriction on N.
The two translates in the conclusion are both summed on the full range.
-/

namespace LipoRec
open Finset

private lemma vdc_unit_sum (N : ℕ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1) :
    ‖∑ n ∈ range N, f n‖ ≤ (N : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp [hf]

/-- At most t terms are lost at each end of a translated interval. -/
private lemma vdc_translate (N t : ℕ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1) :
    ‖(∑ n ∈ range N, f n) - ∑ n ∈ range N, f (n+t)‖ ≤ 2 * (t : ℝ) := by
  have eq : (∑ n ∈ range N, f n) - (∑ n ∈ range N, f (n+t)) =
      (∑ n ∈ range t, f n) - ∑ n ∈ range t, f (N+n) := by
    have h := sum_range_add f N t
    rw [Nat.add_comm N t, sum_range_add f t N] at h
    simp_rw [Nat.add_comm t] at h
    exact sub_eq_sub_iff_add_eq_add.mpr h.symm
  rw [eq, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (vdc_unit_sum t f hf)
    (vdc_unit_sum t (fun n => f (N+n)) (fun _ => hf _)))

private lemma vdc_window (N H : ℕ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1) :
    (H : ℝ) * ‖∑ n ∈ range N, f n‖ - ‖∑ n ∈ range N, ∑ t ∈ range H, f (n+t)‖ ≤
      H * (2 * (H : ℝ)) := by
  have eq : (H : ℝ) * ‖∑ n ∈ range N, f n‖ =
      ‖∑ _t ∈ range H, ∑ n ∈ range N, f n‖ := by
    rw [sum_const,card_range,nsmul_eq_mul,norm_mul,Complex.norm_natCast]
  rw [sum_comm,eq]
  refine (norm_sub_norm_le _ _).trans ?_
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ range H, 2 * (H : ℝ) := by
      refine sum_le_sum fun t ht => (vdc_translate N t f hf).trans ?_
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_range.mp ht).le) (by norm_num)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

/-- Cauchy-Schwarz, with the energy expanded as a sum of correlations. -/
private lemma vdc_energy (N H : ℕ) (a : ℕ → ℕ → ℂ) :
    ‖∑ n ∈ range N, ∑ i ∈ range H, a n i‖ ^ 2 ≤
      (N : ℝ) * ∑ i ∈ range H, ∑ j ∈ range H, ‖∑ n ∈ range N, a n i * star (a n j)‖ := by
  let A (n : ℕ) := ∑ i ∈ range H, a n i
  have point (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  have expand : ((∑ n ∈ range N, ‖A n‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ range H, ∑ j ∈ range H, ∑ n ∈ range N, a n i * star (a n j) := by
    calc
      _ = ∑ n ∈ range N, ∑ i ∈ range H, ∑ j ∈ range H, a n i * star (a n j) := by
        rw [Complex.ofReal_sum]
        refine sum_congr rfl fun n _ => ?_
        rw [point]
        unfold A
        rw [star_sum, sum_mul]
        exact sum_congr rfl fun _ _ => mul_sum _ _ _
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
  calc
    _ ≤ (∑ n ∈ range N, ‖A n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ A) _
    _ ≤ (N : ℝ) * ∑ n ∈ range N, ‖A n‖ ^ 2 := by
      simpa only [card_range] using
        (sq_sum_le_card_mul_sum_sq (s := range N) (f := fun n => ‖A n‖))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      have pos : 0 ≤ ∑ n ∈ range N, ‖A n‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      rw [← Complex.norm_of_nonneg pos, expand]
      exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)

private lemma vdc_short {R N H : ℕ} (hR : 0 < R) (gap : 8 * R ^ 2 < H)
    (span : 4 * R * H ≤ N) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1)
    (large : (N : ℝ) ≤ R * ‖∑ n ∈ range N, f n‖) :
    ∃ u v : ℕ, v < u ∧ u < H ∧
      (N : ℝ) ≤ H * ‖∑ n ∈ range N, f (n+u) * star (f (n+v))‖ := by
  have hH : 0 < H := Nat.zero_lt_of_lt gap
  have hN : 0 < N := lt_of_lt_of_le (by positivity) span
  have span' : 4 * (R : ℝ) * H ≤ N := by exact_mod_cast span
  let A (n : ℕ) := ∑ i ∈ range H, f (n+i)
  have lower : (H : ℝ) * N ≤ 2 * R * ‖∑ n ∈ range N, A n‖ := by
    unfold A
    linarith only [
      mul_le_mul_of_nonneg_left large (Nat.cast_nonneg H : (0 : ℝ) ≤ H),
      mul_le_mul_of_nonneg_left (vdc_window N H f hf) (Nat.cast_nonneg R : (0 : ℝ) ≤ R),
      mul_le_mul_of_nonneg_left span' (Nat.cast_nonneg H : (0 : ℝ) ≤ H)]
  by_contra! no
  let c (i j : ℕ) := ∑ n ∈ range N, f (n+i) * star (f (n+j))
  have reflect (i j : ℕ) : ‖c i j‖ = ‖c j i‖ := by
    have h : star (c i j) = c j i := by simp only [c, star_sum, star_mul, star_star]
    rw [← h,norm_star]
  -- Each row contributes at most N on the diagonal and N in total off it.
  have row (i : ℕ) (hi : i ∈ range H) : (∑ j ∈ range H, ‖c i j‖) ≤ 2 * (N : ℝ) := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hH : (0 : ℝ) < H)
    rw [mul_sum]
    calc
      _ ≤ ∑ j ∈ range H, ((N : ℝ) + if i = j then (H : ℝ)*N else 0) := by
        apply sum_le_sum
        intro j hj
        by_cases eq : i = j
        · subst j
          rw [if_pos rfl]
          have diag : ‖c i i‖ ≤ (N : ℝ) := by
            apply vdc_unit_sum
            intro n
            rw [norm_mul, norm_star, hf, one_mul]
          exact (mul_le_mul_of_nonneg_left diag (Nat.cast_nonneg H)).trans
            (le_add_of_nonneg_left (Nat.cast_nonneg _))
        rw [if_neg eq,add_zero]
        rcases lt_or_gt_of_ne eq with l|l
        · rw [reflect]
          exact (no j i l (mem_range.mp hj)).le
        · exact (no i j l (mem_range.mp hi)).le
      _ = _ := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_ite_eq, if_pos hi]
        ring
  have upper : ‖∑ n ∈ range N, A n‖ ^ 2 ≤ (N : ℝ) * (H * (2 * N)) := by
    refine (vdc_energy N H (fun n i => f (n+i))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
    calc
      _ ≤ ∑ _i ∈ range H, 2 * (N : ℝ) := sum_le_sum row
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  have bound : (H : ℝ) * (H * (N : ℝ) ^ 2) ≤ 8 * (R : ℝ) ^ 2 * (H * (N : ℝ) ^ 2) := by
    calc
      _ = ((H : ℝ) * N) ^ 2 := by ring
      _ ≤ (2 * R * ‖∑ n ∈ range N, A n‖) ^ 2 := pow_le_pow_left₀ (by positivity) lower _
      _ = (2 * (R : ℝ)) ^ 2 * ‖∑ n ∈ range N, A n‖ ^ 2 := mul_pow _ _ _
      _ ≤ (2 * (R : ℝ)) ^ 2 * ((N : ℝ) * (H * (2 * N))) :=
        mul_le_mul_of_nonneg_left upper (sq_nonneg _)
      _ = _ := by ring
  exact bound.not_gt (mul_lt_mul_of_pos_right (by exact_mod_cast gap) (by positivity))

/-- A large exponential sum forces a large correlation of two distinct short shifts. -/
theorem vdc : ∃ K : ℕ, ∀ (R N : ℕ), 2 ≤ R → R^K ≤ N →
    ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ = 1) → (N:ℝ) ≤ R * ‖∑ n ∈ range N, f n‖ →
    ∃ u v : ℕ, v < u ∧ u ≤ R^K ∧
      (N:ℝ) ≤ (R:ℝ)^K * ‖∑ n ∈ range N, f (n+u) * star (f (n+v))‖ := by
  refine ⟨9, ?_⟩
  intro R N hR hN f hf large
  have pos : 0 < R := by omega
  have gap : 8 * R ^ 2 < R ^ 6 := by
    have h : 8 < R ^ 4 := lt_of_lt_of_le (by decide : 8 < 2 ^ 4) (Nat.pow_le_pow_left hR 4)
    exact (Nat.mul_lt_mul_of_pos_right h (by positivity : 0 < R ^ 2)).trans_eq (pow_add R 4 2).symm
  have span : 4 * R * R ^ 6 ≤ N := by
    calc
      _ ≤ R ^ 2 * R * R ^ 6 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hR 2))
      _ = R ^ 9 := by ring
      _ ≤ _ := hN
  obtain ⟨u,v,lt,hu,h⟩ := vdc_short pos gap span f hf large
  have le : R ^ 6 ≤ R ^ 9 := Nat.pow_le_pow_right pos (by decide)
  exact ⟨u,v,lt,hu.le.trans le,h.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast le) (norm_nonneg _))⟩

end LipoRec

namespace LipoRec

open Finset
open Polynomial

/-! A quantitative one-coefficient version of Weyl differencing.
The shift identity applies even when the displayed top coefficient vanishes. -/

private lemma mono_linear (p : ℝ[X]) (hp : p.natDegree ≤ 1) (t : ℝ) :
    p.eval t = p.coeff 1 * t + p.coeff 0 := by
  rw [eval_eq_sum_range' (show p.natDegree < 2 by omega) t, sum_range_succ, sum_range_succ]
  simp [add_comm]

private lemma mono_diff {d : ℕ} (p : ℝ[X]) (hp : p.natDegree ≤ d + 1)
    (u v : ℕ) (h : v ≤ u) :
    (taylor (u : ℝ) p - taylor (v : ℝ) p).natDegree ≤ d ∧
    (taylor (u : ℝ) p - taylor (v : ℝ) p).coeff d =
      (((d+1)*(u-v) : ℕ) : ℝ) * p.coeff (d+1) := by
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    have le : (hasseDeriv k p).natDegree ≤ 0 :=
      (natDegree_hasseDeriv_le p k).trans (by omega)
    rw [coeff_sub, taylor_coeff, taylor_coeff, eq_C_of_natDegree_le_zero le,
      eval_C, eval_C, sub_self]
  · have le : (hasseDeriv d p).natDegree ≤ 1 :=
      (natDegree_hasseDeriv_le p d).trans (by omega)
    rw [coeff_sub, taylor_coeff, taylor_coeff, mono_linear _ le, mono_linear _ le,
      hasseDeriv_coeff d p 1, Nat.add_comm 1 d, Nat.choose_succ_self_right,
      Nat.cast_mul, Nat.cast_sub h]
    ring

private lemma mono_correlate (p : ℝ[X]) (u v N : ℕ) :
    (∑ n ∈ range N, phase (p.eval ((n+u : ℕ) : ℝ)) * star (phase (p.eval ((n+v : ℕ) : ℝ)))) =
      ∑ n ∈ range N, phase ((taylor (u : ℝ) p - taylor (v : ℝ) p).eval (n : ℝ)) := by
  apply sum_congr rfl
  intro n _
  simp only [eval_sub, taylor_apply, eval_comp, eval_add, eval_X, eval_C, Nat.cast_add, phase_sub]

/-- A large exponential sum forces a small multiple of the leading
coefficient to lie within a controlled multiple of 1/N of an integer. -/
theorem mono_weyl (d : ℕ) (hd : 0 < d) :
    ∃ K : ℕ, ∀ (R N : ℕ), 2 ≤ R → R^K ≤ N →
    ∀ p : ℝ[X], p.natDegree ≤ d →
      (N : ℝ) ≤ R * ‖∑ n ∈ range N, phase (p.eval (n : ℝ))‖ →
      ∃ q : ℕ, 0 < q ∧ q ≤ R^K ∧ ∃ z : ℤ,
        |(q : ℝ) * p.coeff d - z| * N ≤ (R : ℝ)^K := by
  obtain ⟨J,corr⟩ := vdc
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases zero : d = 0
    · subst d
      refine ⟨1, ?_⟩
      intro R N hR _ p hp hsum
      obtain ⟨z,hz⟩ := geometric (p.coeff 1) (p.coeff 0) N
      refine ⟨1,one_pos,by simpa using (show 1 ≤ R by omega),z,?_⟩
      simp only [mono_linear p hp] at hsum
      rw [Nat.cast_one,one_mul,pow_one]
      calc
        _ ≤ |p.coeff 1 - z| *
            (R * ‖∑ n ∈ range N, phase (p.coeff 1*n+p.coeff 0)‖) :=
              mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
        _ ≤ R := by
          rw [mul_left_comm]
          exact mul_le_of_le_one_right (by positivity) hz
    obtain ⟨A,lower⟩ := ih (by omega)
    let B := J+1
    let K := B*A+((d+1)+B)
    refine ⟨K,?_⟩
    intro R N hR hN p hp hsum
    have rpos : 0 < R := by omega
    have jb : J ≤ B := Nat.le_succ _
    have jk : J ≤ K := by unfold K; omega
    have ak : B*A ≤ K := Nat.le_add_right _ _
    have rb : 2 ≤ R^B := hR.trans (Nat.le_self_pow (Nat.succ_ne_zero J) R)
    have nb : (R^B)^A ≤ N := by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right rpos ak).trans hN
    obtain ⟨u,v,lt,hu,large⟩ := corr R N hR ((Nat.pow_le_pow_right rpos jk).trans hN)
      (fun n => phase (p.eval (n : ℝ))) (fun _ => norm_phase _) hsum
    let P := taylor (u : ℝ) p - taylor (v : ℝ) p
    have next : (N : ℝ) ≤ ((R^B : ℕ) : ℝ) * ‖∑ n ∈ range N, phase (P.eval (n : ℝ))‖ := by
      rw [mono_correlate] at large
      refine large.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact_mod_cast Nat.pow_le_pow_right rpos jb
    obtain ⟨deg,coeff⟩ := mono_diff p hp u v lt.le
    obtain ⟨q,hq,bq,z,hz⟩ := lower (R^B) N rb nb P deg next
    rw [← pow_mul] at bq
    have diff : 0 < u - v := Nat.sub_pos_of_lt lt
    refine ⟨q*((d+1)*(u-v)),by positivity,?_,z,?_⟩
    · have dd : d+1 ≤ R^(d+1) :=
        Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hR _)
      have uv : u-v ≤ R^B := (Nat.sub_le _ _).trans (hu.trans (Nat.pow_le_pow_right rpos jb))
      rw [show K = B*A+((d+1)+B) from rfl, pow_add, pow_add R (d+1) B]
      exact Nat.mul_le_mul bq (Nat.mul_le_mul dd uv)
    · rw [Nat.cast_mul,mul_assoc,← coeff]
      refine hz.trans ?_
      rw [Nat.cast_pow,← pow_mul]
      exact_mod_cast Nat.pow_le_pow_right rpos ak

/-- If a small multiple of x is close enough to an integer, multiplying by
the remaining d-1 factors turns it into a monomial recurrence. -/
private lemma mono_rescale {d R r C H : ℕ} (hd : 0 < d) (hR : 0 < R) (hr : r ≤ R^C)
    (x : ℝ) (z : ℤ)
    (h : |(r : ℝ)*x-z| * (R:ℝ)^(1+C*(d-1)+H) ≤ (R:ℝ)^H) :
    ∃ w : ℤ, (R:ℝ) * |x*(r:ℝ)^d-w| ≤ 1 := by
  refine ⟨(r:ℤ)^(d-1)*z,?_⟩
  push_cast
  have poweq : (r:ℝ)^d = (r:ℝ)^(d-1) * (r:ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  have factor : x*(r:ℝ)^d - (r:ℝ)^(d-1)*z = (r:ℝ)^(d-1) * ((r:ℝ)*x-z) := by
    rw [poweq]
    ring
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (R:ℝ)^H)
  rw [factor, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)^(d-1)), one_mul]
  calc
    _ = |(r:ℝ)*x-z| * ((R:ℝ) * (r:ℝ)^(d-1) * (R:ℝ)^H) := by ring
    _ ≤ |(r:ℝ)*x-z| * ((R:ℝ) * ((R:ℝ)^C)^(d-1) * (R:ℝ)^H) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast hr) _) (by positivity)) (by positivity)) (abs_nonneg _)
    _ ≤ _ := by
      rwa [pow_add, pow_add, pow_one, pow_mul] at h

/-- Uniform quantitative return for any real multiple of a positive power. -/
theorem monomial (d : ℕ) (hd : 0 < d) :
    ∃ K : ℕ, ∀ R : ℕ, 2 ≤ R → ∀ x : ℝ, ∃ r : ℕ, 0 < r ∧ r ≤ R^K ∧
      ∃ z : ℤ, (R:ℝ) * |x*(r:ℝ)^d-z| ≤ 1 := by
  obtain ⟨A,weyl⟩ := mono_weyl d hd
  obtain ⟨J,fourier⟩ := detect
  let B := J+1
  let H := B*A
  let W := H+B
  let M := 1+W*(d-1)+H
  let K := M+W
  refine ⟨K,?_⟩
  intro R hR x
  have rpos : 0 < R := by omega
  let N := R^M
  have npos : 0 < N := Nat.pow_pos rpos
  have nle : N ≤ R^K := Nat.pow_le_pow_right rpos (Nat.le_add_right _ _)
  let g (n : ℕ) := x*((n:ℝ)+1)^d
  by_contra! bad
  have avoid : ∀ n < N, ∀ z : ℤ, 1 < (R:ℝ) * |g n-z| := by
    intro n hn z
    simpa [g] using bad (n+1) (Nat.succ_pos n) (hn.trans_le nle) z
  obtain ⟨m,hm,bm,large⟩ := fourier R N hR npos g avoid
  let P := C ((m:ℝ)*x) * (X + C (1:ℝ))^d
  have deg : P.natDegree ≤ d :=
    (natDegree_C_mul_le _ _).trans_eq (natDegree_pow_X_add_C d _)
  have coeff : P.coeff d = (m:ℝ)*x := by
    have top := ((monic_X_add_C (1:ℝ)).pow d).coeff_natDegree
    rw [natDegree_pow_X_add_C] at top
    rw [show P = _ from rfl, coeff_C_mul, top, mul_one]
  have jb : J ≤ B := Nat.le_succ _
  have rb : 2 ≤ R^B := hR.trans (Nat.le_self_pow (Nat.succ_ne_zero J) R)
  have nb : (R^B)^A ≤ N := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right rpos (Nat.le_add_left _ _)
  have phase_eq (n : ℕ) : (m:ℝ) * g n = P.eval (n:ℝ) := by
    simp [P,g,mul_assoc]
  have enough : (N : ℝ) ≤ ((R^B : ℕ) : ℝ) * ‖∑ n ∈ range N, phase (P.eval (n:ℝ))‖ := by
    simp only [phase_eq] at large
    refine large.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact_mod_cast Nat.pow_le_pow_right rpos jb
  obtain ⟨q,hq,bq,z,hz⟩ := weyl (R^B) N rb nb P deg enough
  rw [← pow_mul] at bq
  have rle : q*m ≤ R^W := by
    rw [show W = H+B from rfl,pow_add]
    exact Nat.mul_le_mul bq (bm.trans (Nat.pow_le_pow_right rpos jb))
  have small : |((q*m : ℕ):ℝ)*x-z| * (R:ℝ)^M ≤ (R:ℝ)^H := by
    rw [coeff,← mul_assoc,show N = R^M from rfl,Nat.cast_pow,Nat.cast_pow,← pow_mul] at hz
    rw [Nat.cast_mul]
    exact hz
  obtain ⟨w,hw⟩ := mono_rescale (H := H) hd rpos rle x z small
  exact hw.not_gt (bad (q*m) (Nat.mul_pos hq hm)
    (rle.trans (Nat.pow_le_pow_right rpos (Nat.le_add_left _ _))) w)

end LipoRec

namespace LipoRec

open Polynomial

private theorem poly_return_add {x t a b : ℝ} {d : ℕ}
    (hx : 2 ≤ x) (ht : 0 ≤ t) (htx : t ≤ x)
    (ha : x ^ 2 * |a| ≤ 1) (hb : x ^ (d + 2) * |b| ≤ 1) :
    x * |a + b * t ^ d| ≤ 1 := by
  have hx0 : 0 < x := by linarith
  apply le_of_mul_le_mul_left _ hx0
  calc
    x * (x * |a + b * t ^ d|) = x ^ 2 * |a + b * t ^ d| := by ring
    _ ≤ x ^ 2 * (|a| + |b * t ^ d|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)
    _ = x ^ 2 * |a| + (x ^ 2 * |b|) * t ^ d := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg ht d)]
      ring
    _ ≤ x ^ 2 * |a| + (x ^ 2 * |b|) * x ^ d :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htx d)
        (mul_nonneg (sq_nonneg _) (abs_nonneg _)))
    _ = x ^ 2 * |a| + x ^ (d + 2) * |b| := by rw [pow_add]; ring
    _ ≤ 1 + 1 := add_le_add ha hb
    _ ≤ x * 1 := by linarith

private theorem poly_return_drop_degree (D : ℕ) (H : Polynomial ℝ)
    (hd : H.natDegree ≤ D + 1) :
    (H - C (H.coeff (D + 1)) * X ^ (D + 1)).natDegree ≤ D := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_sub, coeff_C_mul_X_pow]
  by_cases he : i = D + 1
  · simp [he]
  · have hl : H.natDegree < i := by omega
    simp [he, coeff_eq_zero_of_natDegree_lt hl]

/-- A uniform monomial return bound gives a simultaneous approximation of the
nonconstant part of a polynomial on a whole interval of integer arguments. -/
theorem poly_return
    (monomial : ∀ d : ℕ, 0 < d → ∃ K : ℕ, ∀ R : ℕ, 2 ≤ R → ∀ x : ℝ,
      ∃ r : ℕ, 0 < r ∧ r ≤ R^K ∧ ∃ z : ℤ, (R : ℝ) * |x*(r : ℝ)^d-z| ≤ 1)
    (D : ℕ) : ∃ K : ℕ, ∀ X : ℕ, 2 ≤ X → ∀ H : Polynomial ℝ, H.natDegree ≤ D →
      ∃ r : ℕ, 0 < r ∧ r ≤ X^K ∧ ∃ B : Polynomial ℝ, B.natDegree ≤ D ∧
        (∀ t : ℕ, ∃ z : ℤ, B.eval (t : ℝ) = z) ∧
        (∀ t : ℕ, t ≤ X → (X : ℝ) * |H.eval (↑(r*t) : ℝ) - B.eval (t : ℝ) - H.eval 0| ≤ 1) := by
  induction D with
  | zero =>
    refine ⟨0, ?_⟩
    intro N _ H hH
    refine ⟨1, Nat.one_pos, by simp, 0, by simp, fun t => ⟨0, by simp⟩, ?_⟩
    intro t _
    rw [eq_C_of_natDegree_le_zero hH]
    simp
  | succ D ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨l, hl⟩ := monomial (D + 1) (Nat.succ_pos D)
    let e := (D + 1 + 2) * l
    refine ⟨(e + 2) * k + e, ?_⟩
    intro N hN H hH
    have hpos : 0 < N := by omega
    have hlarge (i : ℕ) (hi : 0 < i) : 2 ≤ N ^ i :=
      hN.trans (Nat.le_self_pow hi.ne' N)
    let c := H.coeff (D + 1)
    let G := H - C c * X ^ (D + 1)
    -- Reserve the whole possible second multiplier in the range of the first approximation.
    obtain ⟨u, hu, hub, P, hP, hPint, hPerr⟩ :=
      hk (N ^ (e + 2)) (hlarge _ (by omega)) G (poly_return_drop_degree D H hH)
    obtain ⟨v, hv, hvb, z, hz⟩ :=
      hl (N ^ (D + 1 + 2)) (hlarge _ (by omega)) (c * (u : ℝ) ^ (D + 1))
    have hvle : v ≤ N ^ e := by
      unfold e
      rw [pow_mul]
      exact hvb
    let B := P.comp (C (v : ℝ) * X) + C (z : ℝ) * X ^ (D + 1)
    refine ⟨u * v, Nat.mul_pos hu hv, ?_, B, ?_, ?_, ?_⟩
    · rw [pow_add, pow_mul]
      exact Nat.mul_le_mul hub hvle
    · apply natDegree_add_le_of_degree_le _ (natDegree_C_mul_X_pow_le _ _)
      refine natDegree_comp_le.trans ?_
      have hs : (C (v : ℝ) * X).natDegree ≤ 1 := by
        simpa using natDegree_C_mul_le (v : ℝ) (X : Polynomial ℝ)
      exact (Nat.mul_le_mul hP hs).trans (by omega)
    · intro t
      obtain ⟨w, hw⟩ := hPint (v*t)
      refine ⟨w + z * (t : ℤ) ^ (D + 1), ?_⟩
      simp only [B, eval_add, eval_comp, eval_mul, eval_C, eval_X, eval_pow,
        Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      rw [Nat.cast_mul] at hw
      rw [hw]
    · intro t ht
      have hvtr : v*t ≤ N ^ (e+2) := by
        calc
          v*t ≤ N^e * N := Nat.mul_le_mul hvle ht
          _ = N^(e+1) := (pow_succ _ _).symm
          _ ≤ N^(e+2) := Nat.pow_le_pow_right hpos (by omega)
      have harr := hPerr (v*t) hvtr
      have hsmall : (N : ℝ)^2 * |G.eval (↑(u*(v*t)) : ℝ) - P.eval (↑(v*t) : ℝ) - G.eval 0| ≤ 1 := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) harr
        exact_mod_cast Nat.pow_le_pow_right hpos (show 2 ≤ e + 2 by omega)
      rw [Nat.cast_pow] at hz
      have herr := poly_return_add (d := D+1) (by exact_mod_cast hN : (2 : ℝ) ≤ N)
        (Nat.cast_nonneg (α := ℝ) t) (by exact_mod_cast ht) hsmall hz
      convert herr using 3
      simp only [B, G, eval_add, eval_sub, eval_comp, eval_mul, eval_C, eval_X, eval_pow,
        Nat.cast_mul, zero_pow (Nat.succ_ne_zero D), mul_zero, sub_zero, mul_pow, mul_assoc]
      ring

end LipoRec

namespace Lipo
open Filter Polynomial

abbrev Seq := ℕ → ℝ

/-- Approximations at an attained point have a small error compared to q and a
separate, weaker return to the original value. -/
def Models (f : Seq) (a X q A D : ℕ) : Prop :=
  ∃ P : Polynomial ℝ, P.natDegree ≤ D ∧ P.eval 0 = f a ∧
    ∀ t : ℕ, t ≤ X →
      (q:ℝ)^A * |f (a+q*t) - P.eval (t:ℝ)| ≤ 1 ∧
      (X:ℝ) * |f (a+q*t) - f a| ≤ 1

structure Frame where
  S : Set ℕ
  C : Set Seq

def Ready (F : Frame) : Prop :=
  ∀ a ∈ F.S, ∀ A : ℕ, ∃ E D : ℕ, ∀ᶠ X : ℕ in atTop,
    ∃ q : ℕ, X ≤ q ∧ q ≤ X^E ∧
      (∀ t : ℕ, t ≤ X → a+q*t ∈ F.S) ∧ ∀ f ∈ F.C, Models f a X q A D

def Valid (F : Frame) : Prop := Ready F ∧ F.S.Nonempty

/-- G extends F by reducing the domain and adding coefficients. -/
def Refines (G F : Frame) : Prop := G.S ⊆ F.S ∧ F.C ⊆ G.C

theorem refines_refl (F : Frame) : Refines F F := ⟨Set.Subset.rfl, Set.Subset.rfl⟩
theorem Refines.trans {F G H : Frame} (hg : Refines G F) (hh : Refines F H) :
    Refines G H := ⟨hg.1.trans hh.1, hh.2.trans hg.2⟩

def adjoin (F : Frame) (f : Seq) : Frame := ⟨F.S, insert f F.C⟩

theorem refines_adjoin (F : Frame) (f : Seq) : Refines (adjoin F f) F :=
  ⟨Set.Subset.rfl, Set.subset_insert _ _⟩

def Nice (F : Frame) (f : Seq) : Prop :=
  ∀ G : Frame, Refines G F → Ready G → Ready (adjoin G f)

theorem Nice.mono {F G : Frame} {f : Seq} (hf : Nice F f) (hg : Refines G F) :
    Nice G f := fun H hh => hf H (hh.trans hg)

theorem Nice.adjoin_valid {F : Frame} {f : Seq} (hf : Nice F f) (hF : Valid F) :
    Valid (adjoin F f) := ⟨hf F (refines_refl F) hF.1,hF.2⟩

def OK (F : Frame) (P : Polynomial Seq) : Prop := ∀ j : ℕ, Nice F (P.coeff j)

theorem OK.mono {F G : Frame} {P : Polynomial Seq} (h : OK F P) (hg : Refines G F) :
    OK G P := fun j => (h j).mono hg

noncomputable def valP (P : Polynomial Seq) : Seq := P.eval (fun n : ℕ => (n:ℝ))

def Rat (F : Frame) (f : Seq) : Prop :=
  ∃ P Q : Polynomial Seq, OK F P ∧ OK F Q ∧
    (∀ n ∈ F.S, valP Q n ≠ 0) ∧ ∀ n ∈ F.S, f n = valP P n / valP Q n

theorem Rat.mono {F G : Frame} {f : Seq} (hf : Rat F f) (hg : Refines G F) :
    Rat G f := by
  obtain ⟨P,Q,p,q,h,e⟩ := hf
  exact ⟨P,Q,p.mono hg,q.mono hg,fun n h' => h n (hg.1 h'),fun n h' => e n (hg.1 h')⟩

def PolyReturn : Prop :=
  ∀ D : ℕ, ∃ K : ℕ, ∀ X : ℕ, 2 ≤ X → ∀ H : Polynomial ℝ, H.natDegree ≤ D →
    ∃ r : ℕ, 0 < r ∧ r ≤ X^K ∧ ∃ B : Polynomial ℝ, B.natDegree ≤ D ∧
      (∀ t : ℕ, ∃ z : ℤ, B.eval (t:ℝ) = z) ∧
      ∀ t : ℕ, t ≤ X → (X:ℝ)* |H.eval (↑(r*t):ℝ) - B.eval (t:ℝ) - H.eval 0| ≤ 1

end Lipo

namespace Lipo
open Filter Polynomial Topology

variable {F G : Frame} {a : ℕ} {f : Seq}

/-- Restrict to a tail. Index zero of each progression is the anchor itself. -/
theorem Valid.tail (h : Valid F) (N : ℕ) :
    Valid ⟨{n | n ∈ F.S ∧ N ≤ n}, F.C⟩ := by
  constructor
  · intro a ha A
    obtain ⟨ha,la⟩ := ha
    obtain ⟨E,D,he⟩ := h.1 a ha A
    refine ⟨E,D,?_⟩
    filter_upwards [he] with X hx
    obtain ⟨q,ql,qu,hs,m⟩ := hx
    exact ⟨q,ql,qu,fun t ht => ⟨hs t ht, la.trans (Nat.le_add_right _ _)⟩,m⟩
  · obtain ⟨a,ha⟩ := h.2
    obtain ⟨E,D,he⟩ := h.1 a ha 0
    obtain ⟨X,⟨q,ql,-,hs,-⟩,ux,x1⟩ :=
      (he.and ((eventually_ge_atTop N).and (eventually_ge_atTop 1))).exists
    exact ⟨a+q*1, hs 1 x1, by omega⟩

/-- A coefficient already recorded in the frame is available at every refinement. -/
theorem nice_mem (hf : f ∈ F.C) : Nice F f := by
  intro G hG h
  have e : adjoin G f = G := by simp [adjoin,Set.insert_eq_of_mem (hG.2 hf)]
  rwa [e]

/-- Restrict to a neighborhood in one coefficient. -/
theorem Valid.keep (h : Valid F) (hf : Nice F f)
    (U : Set ℝ) (uo : IsOpen U) (ha : a ∈ F.S) (hu : f a ∈ U) :
    Valid ⟨{n | n ∈ F.S ∧ f n ∈ U}, insert f F.C⟩ := by
  refine ⟨?_, a, ha, hu⟩
  intro b hb A
  obtain ⟨hb,ub⟩ := hb
  obtain ⟨ε,ep,eb⟩ := Metric.isOpen_iff.mp uo (f b) ub
  obtain ⟨M,hm⟩ := exists_nat_gt (1/ε)
  obtain ⟨E,D,he⟩ := (hf.adjoin_valid h).1 b hb A
  refine ⟨E,D,?_⟩
  filter_upwards [he,eventually_ge_atTop M] with X hx xm
  obtain ⟨q,ql,qu,hs,m⟩ := hx
  refine ⟨q,ql,qu,?_,m⟩
  intro t ht
  refine ⟨hs t ht,eb ?_⟩
  obtain ⟨P,-,-,err⟩ := m f (Set.mem_insert _ _)
  rw [Metric.mem_ball, Real.dist_eq]
  have xh : 1/ε < (X:ℝ) := hm.trans_le (by exact_mod_cast xm)
  have xp : (0:ℝ) < X := lt_trans (by positivity) xh
  exact lt_of_mul_lt_mul_left ((err t ht).2.trans_lt ((div_lt_iff₀ ep).mp xh)) xp.le

/-- Neighborhoods at infinity centered at an attained point. Every test must survive
arbitrary prior refinements that preserve the center. This makes them composable. -/
def near (F : Frame) (a : ℕ) : Filter ℕ where
  sets := {s | ∀ G, Refines G F → Valid G → a ∈ G.S →
    ∃ H, Refines H G ∧ Valid H ∧ a ∈ H.S ∧ ∃ N : ℕ, ∀ n ∈ H.S, N ≤ n → n ∈ s}
  univ_sets := fun G _ h ha => ⟨G,refines_refl G,h,ha,0,fun _ _ _ => trivial⟩
  sets_of_superset := by
    intro s t hs st G r h ha
    obtain ⟨H,j,k,l,N,m⟩ := hs G r h ha
    exact ⟨H,j,k,l,N,fun n hn u => st (m n hn u)⟩
  inter_sets := by
    intro s t hs ht G r h ha
    obtain ⟨H,j,k,l,N,m⟩ := hs G r h ha
    obtain ⟨J,u,v,w,M,g⟩ := ht H (j.trans r) k l
    exact ⟨J,u.trans j,v,w,max N M,fun n hn e =>
      ⟨m n (u.1 hn) (le_trans (le_max_left _ _) e),g n hn (le_trans (le_max_right _ _) e)⟩⟩

theorem near_S (F : Frame) (a : ℕ) : ∀ᶠ n in near F a, n ∈ F.S :=
  fun G r h ha => ⟨G,refines_refl G,h,ha,0,fun _ hn _ => r.1 hn⟩

theorem near_top (F : Frame) (a : ℕ) : near F a ≤ atTop := by
  intro s hs
  obtain ⟨N,hn⟩ := mem_atTop_sets.mp hs
  exact fun G _ h ha => ⟨G,refines_refl G,h,ha,N,fun n _ le => hn n le⟩

theorem near_large (F : Frame) (a : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)) (near F a) atTop :=
  tendsto_natCast_atTop_atTop.mono_left (near_top F a)

theorem Nice.limit (hf : Nice F f) (a : ℕ) : Tendsto f (near F a) (𝓝 (f a)) := by
  apply tendsto_nhds.mpr
  intro U uo hu G r h hg
  exact ⟨⟨{n | n ∈ G.S ∧ f n ∈ U},insert f G.C⟩,
    ⟨fun _ h => h.1,Set.subset_insert _ _⟩,h.keep (hf.mono r) U uo hg hu,⟨hg,hu⟩,0,
    fun _ e _ => e.2⟩

theorem Valid.realize (h : Valid F) (ha : a ∈ F.S) {P : ℕ → Prop}
    (ev : ∀ᶠ n in near F a, P n) :
    ∃ G, Refines G F ∧ Valid G ∧ ∀ n ∈ G.S, P n := by
  obtain ⟨H,r,k,-,N,m⟩ := ev F (refines_refl F) h ha
  exact ⟨⟨{n | n ∈ H.S ∧ N ≤ n},H.C⟩,⟨fun _ e => r.1 e.1,r.2⟩,
    k.tail N, fun n e => m n e.1 e.2⟩

end Lipo

namespace Lipo
open Filter Polynomial Topology Finset

variable {F G : Frame} {P Q : Polynomial Seq}

/-- Scale a polynomial by a sufficiently high power. Lower terms vanish along
the local filter and the last coefficient tends to its value at the center. -/
theorem OK.scaled (hp : OK F P) (a : ℕ) {m : ℕ} (hm : P.natDegree ≤ m) :
    Tendsto (fun n : ℕ => valP P n / (n:ℝ)^m) (near F a) (𝓝 (P.coeff m a)) := by
  have ht : Tendsto (fun n : ℕ => ∑ j ∈ range m, P.coeff j n / (n:ℝ)^(m-j))
      (near F a) (𝓝 (∑ _j ∈ range m, (0:ℝ))) := by
    refine tendsto_finsetSum _ fun j hj => ?_
    have lt := mem_range.mp hj
    exact ((hp j).limit a).div_atTop ((tendsto_pow_atTop (show m-j ≠ 0 by omega)).comp
      (near_large F a))
  have hl := ht.add ((hp m).limit a)
  rw [sum_const_zero, zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [(near_large F a).eventually (eventually_gt_atTop 0)] with n hn
  simp only [valP, eval_eq_sum_range' (show P.natDegree < m+1 by omega), Finset.sum_apply,
    Pi.mul_apply, Pi.pow_apply, sum_range_succ, add_div, Finset.sum_div]
  congr 1
  · apply sum_congr rfl
    intro j hj
    have le := (mem_range.mp hj).le
    rw [pow_sub₀ _ (ne_of_gt hn) le, ← div_eq_mul_inv, div_div_eq_mul_div]
  · rw [mul_div_cancel_right₀ _ (by positivity)]

theorem OK.leading (hp : OK F P) (a : ℕ) :
    Tendsto (fun n : ℕ => valP P n / (n:ℝ)^P.natDegree)
      (near F a) (𝓝 (P.leadingCoeff a)) :=
  hp.scaled a le_rfl

theorem OK.small {R : Polynomial Seq} (hr : OK F R) (hq : OK F Q)
    (lt : R = 0 ∨ R.natDegree < Q.natDegree)
    (a : ℕ) (nz : Q.leadingCoeff a ≠ 0) :
    Tendsto (fun n => valP R n / valP Q n) (near F a) (𝓝 0) := by
  rcases lt with z|lt
  · subst R
    simpa [valP] using (tendsto_const_nhds (x := (0:ℝ)) (f := near F a))
  have h := (hr.scaled a lt.le).div (hq.leading a) nz
  rw [coeff_eq_zero_of_natDegree_lt lt, Pi.zero_apply, zero_div] at h
  refine h.congr' ?_
  filter_upwards [(near_large F a).eventually (eventually_gt_atTop 0)] with n hn
  simp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ (by positivity) _ _

/-- A polynomial that has a nonzero leading coefficient at the center has a
constant strict sign in a neighborhood there at infinity. -/
theorem OK.sign (hp : OK F P) (a : ℕ) (nz : P.leadingCoeff a ≠ 0) :
    (∀ᶠ n in near F a, 0 < valP P n) ∨ (∀ᶠ n in near F a, valP P n < 0) := by
  rcases lt_or_gt_of_ne nz with h|h
  · right
    filter_upwards [(hp.leading a).eventually (gt_mem_nhds h),
        (near_large F a).eventually (eventually_gt_atTop 0)] with n hn pos
    have := (div_lt_iff₀ (by positivity : 0 < (n:ℝ)^P.natDegree)).mp hn
    rwa [zero_mul] at this
  · left
    filter_upwards [(hp.leading a).eventually (lt_mem_nhds h),
        (near_large F a).eventually (eventually_gt_atTop 0)] with n hn pos
    exact (div_pos_iff_of_pos_right (by positivity : 0 < (n:ℝ)^P.natDegree)).mp hn

end Lipo

/-!
# Algebra of simultaneous polynomial approximations

The old progression has length X². Restricting it to X terms gives room
for fixed constants in the error bounds while preserving all old models.
For a reciprocal we approximate by a geometric sum around the value at
the anchor. Its length depends on the power bound for the old step.
-/

namespace Lipo
open Filter Polynomial
variable {F : Frame} {f g : Seq}

private lemma nice_restrict {a X Y q A B d D : ℕ} (h : Models f a Y q B d)
    (len : X ≤ Y) (step : 1 ≤ q) (acc : A ≤ B) (deg : d ≤ D) :
    Models f a X q A D := by
  obtain ⟨P,hP,p0,approx⟩ := h
  refine ⟨P,hP.trans deg,p0,fun t ht => ?_⟩
  obtain ⟨err,ret⟩ := approx t (ht.trans len)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast step
  exact ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq acc) (abs_nonneg _)).trans err,
    (mul_le_mul_of_nonneg_right (by exact_mod_cast len : (X : ℝ) ≤ Y) (abs_nonneg _)).trans ret⟩

/-- All the old functions and the candidate use the same step. The new
degree and the threshold may depend on the old exponent and degree. -/
private lemma nice_extend {G H : Frame} (same : H.S = G.S) (sub : G.C ⊆ H.C)
    (base : Ready H)
    (make : ∀ a ∈ H.S, ∀ A E D : ℕ, ∃ d : ℕ, ∃ K : ℝ, ∀ X q : ℕ,
      2 ≤ (X : ℝ) → K ≤ X → (X : ℝ)^2 ≤ q → (q : ℝ) ≤ (X : ℝ)^(2*E) →
      (∀ k ∈ H.C, Models k a (X^2) q (A+1) D) → Models f a X q A d) :
    Ready (adjoin G f) := by
  intro a ha A
  have ha' : a ∈ H.S := same.symm ▸ (show a ∈ G.S from ha)
  obtain ⟨E,D,old⟩ := base a ha' (A+1)
  obtain ⟨d,K,build⟩ := make a ha' A E D
  obtain ⟨N,hN⟩ := exists_nat_ge K
  obtain ⟨Y,hY⟩ := eventually_atTop.1 old
  refine ⟨2*E,max d D,eventually_atTop.2 ⟨max 2 (max N Y),?_⟩⟩
  intro X hx
  have h2 : 2 ≤ X := by omega
  have hX : X ≤ X^2 := by nlinarith
  obtain ⟨q,low,high,dom,models⟩ := hY (X^2) (by omega)
  rw [← pow_mul] at high
  refine ⟨q,hX.trans low,high,fun t ht => ?_,fun k hk => ?_⟩
  · show a + q*t ∈ G.S
    rw [← same]
    exact dom t (ht.trans hX)
  · have step : 1 ≤ q := by omega
    rcases (show k = f ∨ k ∈ G.C from hk) with rfl | hk
    · have hnx : N ≤ X := by omega
      have new := build X q (by exact_mod_cast h2)
        (hN.trans (by exact_mod_cast hnx)) (by exact_mod_cast low)
        (by exact_mod_cast high) models
      exact nice_restrict new le_rfl step le_rfl (le_max_left _ _)
    · exact nice_restrict (models k (sub hk)) hX step (Nat.le_succ A) (le_max_right _ _)

/-- The extra factor X² absorbs the two scalar coefficients and still leaves
a factor of X. Take T=1 for the return bound or T=q^A for the error. -/
private lemma nice_pair {x T a b c d r : ℝ} (hx : 2 ≤ x) (hT : 0 ≤ T)
    (size : |c| + |d| ≤ x) (ha : x^2*T * |a| ≤ 1) (hb : x^2*T * |b| ≤ 1)
    (eq : r = c * a + d * b) : x*T * |r| ≤ 1 := by
  have pos : 0 < x := by linarith
  apply le_of_mul_le_mul_left _ pos
  rw [eq]
  calc
    _ ≤ x * (x*T * (|c*a| + |d*b|)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)) pos.le
    _ = |c| * (x^2*T * |a|) + |d| * (x^2*T * |b|) := by rw [abs_mul,abs_mul]; ring
    _ ≤ |c| * 1 + |d| * 1 := add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    _ ≤ x * 1 := by simpa using size

private lemma nice_drop {x T a : ℝ} (hx : 2 ≤ x) (hT : 0 ≤ T)
    (h : x*T * |a| ≤ 1) : T * |a| ≤ 1 :=
  (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hT (by linarith : 1 ≤ x))
    (abs_nonneg _)).trans h

private lemma nice_accuracy {X q A : ℕ} {a : ℝ} (low : (X : ℝ)^2 ≤ q)
    (h : (q : ℝ)^(A+1) * |a| ≤ 1) : (X : ℝ)^2 * q^A * |a| ≤ 1 := by
  rw [pow_succ', mul_assoc] at h
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right low (by positivity)).trans h

theorem nice_const (F : Frame) (c : ℝ) : Nice F (fun _ => c) := by
  intro G _ base
  apply nice_extend rfl Set.Subset.rfl base
  intro a _ A E D
  refine ⟨0,0,fun X q _ _ _ _ _ => ?_⟩
  exact ⟨C c,by simp,by simp,fun t _ => by simp⟩

theorem Nice.add (h : Nice F f) (k : Nice F g) : Nice F (f+g) := by
  intro G sub base
  have ready := k (adjoin G f) ((refines_adjoin G f).trans sub) (h G sub base)
  apply nice_extend (G := G) (H := adjoin (adjoin G f) g) rfl
    ((refines_adjoin G f).2.trans (refines_adjoin (adjoin G f) g).2) ready
  intro a _ A E D
  refine ⟨D,0,?_⟩
  intro X q hx _ low _ models
  obtain ⟨P,hP,p0,fp⟩ := models f (by simp [adjoin])
  obtain ⟨Q,hQ,q0,gq⟩ := models g (by simp [adjoin])
  refine ⟨P+Q,natDegree_add_le _ _ |>.trans (max_le hP hQ),by simp [p0,q0],?_⟩
  intro t ht
  have len : t ≤ X^2 := ht.trans (by
    have h2 : 2 ≤ X := by exact_mod_cast hx
    nlinarith)
  obtain ⟨ef,rf⟩ := fp t len
  obtain ⟨eg,rg⟩ := gq t len
  rw [Nat.cast_pow] at rf rg
  simp only [Pi.add_apply,eval_add]
  have size : |(1 : ℝ)| + |(1 : ℝ)| ≤ X := by rw [abs_one, one_add_one_eq_two]; exact hx
  constructor
  · exact nice_drop hx (by positivity)
      (nice_pair hx (by positivity) size (nice_accuracy low ef) (nice_accuracy low eg) (by ring))
  · simpa only [mul_one] using (nice_pair (T := 1) hx zero_le_one size
      (by simpa only [mul_one] using rf) (by simpa only [mul_one] using rg)
      (r := f (a+q*t) + g (a+q*t) - (f a + g a)) (by ring))

private lemma nice_grow {T x y : ℝ} (hT : 1 ≤ T) (h : T * |x-y| ≤ 1) :
    |x| ≤ |y| + 1 := by
  calc
    _ = |y + (x-y)| := by rw [add_sub_cancel]
    _ ≤ |y| + |x-y| := abs_add_le _ _
    _ ≤ _ := add_le_add le_rfl ((le_mul_of_one_le_left (abs_nonneg _) hT).trans h)

theorem Nice.mul (h : Nice F f) (k : Nice F g) : Nice F (f*g) := by
  intro G sub base
  have ready := k (adjoin G f) ((refines_adjoin G f).trans sub) (h G sub base)
  apply nice_extend (G := G) (H := adjoin (adjoin G f) g) rfl
    ((refines_adjoin G f).2.trans (refines_adjoin (adjoin G f) g).2) ready
  intro a _ A E D
  refine ⟨D+D, |f a| + |g a| + 3, ?_⟩
  intro X q hx large low _ models
  obtain ⟨P,hP,p0,fp⟩ := models f (by simp [adjoin])
  obtain ⟨Q,hQ,q0,gq⟩ := models g (by simp [adjoin])
  refine ⟨P*Q,natDegree_mul_le.trans (Nat.add_le_add hP hQ),by simp [p0,q0],?_⟩
  intro t ht
  have len : t ≤ X^2 := ht.trans (by
    have h2 : 2 ≤ X := by exact_mod_cast hx
    nlinarith)
  obtain ⟨ef,rf⟩ := fp t len
  obtain ⟨eg,rg⟩ := gq t len
  rw [Nat.cast_pow] at rf rg
  have one : 1 ≤ (X : ℝ)^2 := by nlinarith
  have u := nice_grow one rf
  have v := nice_grow one rg
  have up : |P.eval (t : ℝ)| ≤ |f (a+q*t)| + 1 := by
    apply nice_grow (one_le_pow₀ (one.trans low) (n := A+1))
    rw [abs_sub_comm]
    exact ef
  have size : |g (a+q*t)| + |P.eval (t : ℝ)| ≤ X := by linarith
  have size' : |g (a+q*t)| + |f a| ≤ X := by linarith
  simp only [Pi.mul_apply,eval_mul]
  constructor
  · exact nice_drop hx (by positivity)
      (nice_pair hx (by positivity) size (nice_accuracy low ef) (nice_accuracy low eg) (by ring))
  · simpa only [mul_one] using (nice_pair (T := 1) hx zero_le_one size'
      (by simpa only [mul_one] using rf) (by simpa only [mul_one] using rg)
      (r := f (a+q*t) * g (a+q*t) - f a * g a) (by ring))

theorem Nice.neg (h : Nice F f) : Nice F (-f) := by
  have eq : (fun _ : ℕ => (-1 : ℝ)) * f = -f := by ext n; simp
  rw [← eq]
  exact (nice_const F (-1)).mul h

/-- The constant term is exact. Computing the product with P avoids a separate
bound on the size of the finite geometric sum. -/
private lemma nice_geometric (P : Polynomial ℝ) {c : ℝ} (hc : c ≠ 0)
    (p0 : P.eval 0 = c) {D m : ℕ} (deg : P.natDegree ≤ D) (hm : m ≠ 0) :
    ∃ W : Polynomial ℝ, W.natDegree ≤ m*D ∧ W.eval 0 = c⁻¹ ∧
      ∀ t : ℝ, P.eval t * W.eval t = 1 - (1 - c⁻¹ * P.eval t)^m := by
  let R : Polynomial ℝ := 1 - C c⁻¹ * P
  let W : Polynomial ℝ := C c⁻¹ * ∑ i ∈ Finset.range m, R^i
  have identity (t : ℝ) : P.eval t * W.eval t = 1 - (1 - c⁻¹ * P.eval t)^m := by
    simp only [W,R,eval_mul,eval_C,eval_finsetSum,eval_pow,eval_sub,eval_one]
    rw [← geom_sum_mul_neg]
    ring
  refine ⟨W,?_,?_,identity⟩
  · have hR : R.natDegree ≤ D := (natDegree_sub_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans deg))
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact natDegree_pow_le.trans (Nat.mul_le_mul (Finset.mem_range.mp hi).le hR)
  · have eq := identity 0
    rw [p0,inv_mul_cancel₀ hc,sub_self,zero_pow hm,sub_zero] at eq
    exact mul_left_cancel₀ hc (eq.trans (mul_inv_cancel₀ hc).symm)

private lemma nice_inv_bound {x c z : ℝ} (hc : c ≠ 0) (hx : 2 ≤ x)
    (large : 4 / |c| ≤ x) (close : x^2 * |z-c| ≤ 2) :
    z ≠ 0 ∧ |z⁻¹| ≤ 2 / |c| ∧ x * |1 - c⁻¹ * z| ≤ 1 := by
  have pos := abs_pos.mpr hc
  have lo : 4 ≤ x * |c| := (div_le_iff₀ pos).mp large
  have near : x * |z-c| ≤ 2 :=
    (mul_le_mul_of_nonneg_right (by nlinarith : x ≤ x^2) (abs_nonneg _)).trans close
  have far : 2 * |z-c| ≤ |c| := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < x)
    linarith
  have tri : |c| ≤ |z-c| + |z| := by
    simpa [abs_sub_comm] using abs_sub_le c z (0 : ℝ)
  have hz : 0 < |z| := by linarith
  refine ⟨abs_pos.mp hz,?_,?_⟩
  · rw [abs_inv,← one_div,div_le_div_iff₀ hz pos]
    linarith
  · have eq : 1 - c⁻¹ * z = (c-z) / c := by field_simp
    rw [eq,abs_div,← mul_div_assoc,div_le_iff₀ pos,abs_sub_comm c z]
    apply le_of_mul_le_mul_left _ (by linarith : 0 < x)
    linarith

private lemma nice_tail {x q r : ℝ} {E A : ℕ} (hx : 2 ≤ x) (hq : 0 ≤ q)
    (high : q ≤ x^(2*E)) (h : x * |r| ≤ 1) :
    x^2 * q^A * |r^(2*E*A+2)| ≤ 1 := by
  have xp : 0 < x := by linarith
  have le : x^2 * q^A ≤ x^(2*E*A+2) := by
    rw [pow_add,pow_mul x (2*E) A,mul_comm (x^2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq high _) (sq_nonneg _)
  rw [abs_pow]
  refine (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ |r|^(2*E*A+2))).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) h

private lemma nice_inv_est {x q c u z w : ℝ} {A E : ℕ}
    (hc : c ≠ 0) (hx : 2 ≤ x) (low : x^2 ≤ q) (high : q ≤ x^(2*E))
    (large : 4 / |c| ≤ x) (large' : (2 / |c|)^2 + 2 / |c| ≤ x)
    (err : x^2 * q^A * |u-z| ≤ 1) (ret : x^2 * |u-c| ≤ 1)
    (id : z*w = 1 - (1 - c⁻¹ * z)^(2*E*A+2)) :
    q^A * |u⁻¹-w| ≤ 1 ∧ x * |u⁻¹-c⁻¹| ≤ 1 := by
  have one : 1 ≤ q^A := one_le_pow₀ (by nlinarith : 1 ≤ q)
  have znear : x^2 * |z-u| ≤ 1 := by
    rw [abs_sub_comm]
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) one)
      (abs_nonneg _)).trans err
  have close : x^2 * |z-c| ≤ 2 := by
    apply (mul_le_mul_of_nonneg_left (abs_sub_le z u c) (sq_nonneg x)).trans
    rw [mul_add]
    linarith
  obtain ⟨hu,bu,_⟩ := nice_inv_bound hc hx large (ret.trans (by norm_num : (1:ℝ) ≤ 2))
  obtain ⟨hz,bz,rho⟩ := nice_inv_bound hc hx large close
  have bc : |c⁻¹| ≤ 2 / |c| := by
    rw [abs_inv,← one_div]
    exact div_le_div_of_nonneg_right (by norm_num) (abs_nonneg _)
  have size (y : ℝ) (hy : |y⁻¹| ≤ 2 / |c|) : |u⁻¹*y⁻¹| + |y⁻¹| ≤ x := by
    rw [abs_mul]
    rw [pow_two] at large'
    exact (add_le_add (mul_le_mul bu hy (abs_nonneg _) ((abs_nonneg _).trans bu)) hy).trans large'
  constructor
  · have eq : u⁻¹ - w = u⁻¹ * z⁻¹ * (z-u) + z⁻¹ * (1 - z*w) := by
      field_simp
      ring
    rw [id,sub_sub_cancel] at eq
    have err' : x^2 * q^A * |z-u| ≤ 1 := by rw [abs_sub_comm]; exact err
    have tail := nice_tail (A := A) hx ((sq_nonneg _).trans low) high rho
    have hT := zero_le_one.trans one
    exact nice_drop hx hT (nice_pair hx hT (size z bz) err' tail eq)
  · have s0 : |u⁻¹*c⁻¹| + |(0 : ℝ)| ≤ x :=
      (add_le_add le_rfl (by simp : |(0 : ℝ)| ≤ |c⁻¹|)).trans (size c bc)
    have eq : u⁻¹ - c⁻¹ = u⁻¹ * c⁻¹ * (c-u) + 0*0 := by field_simp; ring
    simpa only [mul_one] using (nice_pair hx zero_le_one s0 (a := c-u) (b := 0)
      (by rw [mul_one,abs_sub_comm]; exact ret) (by simp) eq)

/-- The order of geometric truncation is chosen after obtaining the old bound
q ≤ X^(2E). Nonvanishing is needed only at the attained anchor. -/
theorem Nice.inv (h : Nice F f) (nz : ∀ a ∈ F.S, f a ≠ 0) : Nice F f⁻¹ := by
  intro G sub base
  apply nice_extend (G := G) (H := adjoin G f) rfl (refines_adjoin G f).2 (h G sub base)
  intro a ha A E D
  have hc := nz a (sub.1 ha)
  let m := 2*E*A+2
  refine ⟨m*D,max (4 / |f a|) ((2 / |f a|)^2 + 2 / |f a|),?_⟩
  intro X q hx large low high models
  obtain ⟨P,hP,p0,fp⟩ := models f (by simp [adjoin])
  obtain ⟨W,hW,w0,identity⟩ := nice_geometric P hc p0 hP (by unfold m; omega : m ≠ 0)
  refine ⟨W,hW,w0,?_⟩
  intro t ht
  have len : t ≤ X^2 := ht.trans (by
    have h2 : 2 ≤ X := by exact_mod_cast hx
    nlinarith)
  obtain ⟨err,ret⟩ := fp t len
  rw [Nat.cast_pow] at ret
  exact nice_inv_est hc hx low high (max_le_iff.mp large).1 (max_le_iff.mp large).2
    (nice_accuracy low err) ret (identity (t : ℝ))

end Lipo

namespace Lipo

open Polynomial

variable {F : Frame} {P Q : Polynomial Seq} {f g : Seq}

private theorem algebra_val_add (P Q : Polynomial Seq) (a : ℕ) :
    valP (P + Q) a = valP P a + valP Q a := by
  simp [valP]

private theorem algebra_val_mul (P Q : Polynomial Seq) (a : ℕ) :
    valP (P * Q) a = valP P a * valP Q a := by
  simp [valP]

private theorem algebra_val_lead (P : Polynomial Seq) (a : ℕ) :
    valP P a = valP P.eraseLead a + P.leadingCoeff a * (a : ℝ)^P.natDegree := by
  have he := congrArg (fun R : Polynomial Seq => valP R a) (eraseLead_add_C_mul_X_pow P)
  simpa only [valP, eval_add, eval_mul, eval_C, eval_pow, eval_X, Pi.add_apply,
    Pi.mul_apply, Pi.pow_apply] using he.symm

private theorem algebra_erase_coeff (P : Polynomial Seq) (n : ℕ) (h : P.natDegree ≤ n) :
    P.eraseLead.coeff n = 0 := by
  rw [eraseLead_coeff]
  split
  · rfl
  · apply coeff_eq_zero_of_natDegree_lt
    omega

private theorem algebra_drop_degree (P Q : Polynomial Seq) (c : Seq)
    (h : Q.natDegree ≤ P.natDegree) :
    let V := P.eraseLead - C c * Q.eraseLead * X ^ (P.natDegree - Q.natDegree)
    V = 0 ∨ V.natDegree < P.natDegree := by
  intro V
  by_cases hv : V = 0
  · exact Or.inl hv
  right
  by_contra! hle
  apply (leadingCoeff_ne_zero.mpr hv)
  rw [← coeff_natDegree]
  change (P.eraseLead - C c * Q.eraseLead * X ^ (P.natDegree - Q.natDegree)).coeff V.natDegree = 0
  rw [coeff_sub, algebra_erase_coeff P _ hle, coeff_mul_X_pow', if_pos (by omega),
    coeff_C_mul, algebra_erase_coeff Q _ (by omega), mul_zero, sub_zero]

private theorem algebra_ok_zero (F : Frame) : OK F 0 := by
  intro j
  rw [coeff_zero]
  exact nice_const F 0

private theorem algebra_ok_one (F : Frame) : OK F 1 := by
  intro j
  rw [coeff_one]
  split
  · exact nice_const F 1
  · exact nice_const F 0

private theorem algebra_ok_C (hf : Nice F f) : OK F (C f) := by
  intro j
  rw [coeff_C]
  split
  · exact hf
  · exact nice_const F 0

private theorem algebra_ok_X_pow (F : Frame) (n : ℕ) : OK F (X ^ n) := by
  intro j
  rw [coeff_X_pow]
  split
  · exact nice_const F 1
  · exact nice_const F 0

private theorem algebra_nice_sum {ι : Type*} (s : Finset ι) (u : ι → Seq)
    (h : ∀ i, Nice F (u i)) : Nice F (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact nice_const F 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a).add ih

theorem OK.add (hp : OK F P) (hq : OK F Q) : OK F (P + Q) := by
  intro j
  rw [coeff_add]
  exact (hp j).add (hq j)

theorem OK.neg (hp : OK F P) : OK F (-P) := by
  intro j
  rw [coeff_neg]
  exact (hp j).neg

theorem OK.mul (hp : OK F P) (hq : OK F Q) : OK F (P * Q) := by
  intro j
  rw [coeff_mul]
  exact algebra_nice_sum _ _ (fun i => (hp i.1).mul (hq i.2))

theorem OK.sub (hp : OK F P) (hq : OK F Q) : OK F (P - Q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem OK.eraseLead (hp : OK F P) : OK F P.eraseLead := by
  intro j
  rw [eraseLead_coeff]
  split
  · exact nice_const F 0
  · exact hp j

theorem OK.rat (hp : OK F P) : Rat F (valP P) := by
  refine ⟨P, 1, hp, algebra_ok_one F, ?_, ?_⟩
  · intro n _
    simp [valP]
  · intro n _
    simp [valP]

theorem Nice.rat (h : Nice F f) : Rat F f := by
  simpa only [valP, eval_C] using (algebra_ok_C h).rat

theorem rat_const (F : Frame) (c : ℝ) : Rat F (fun _ => c) :=
  (nice_const F c).rat

theorem rat_var (F : Frame) : Rat F (fun n => (n : ℝ)) := by
  simpa only [valP, pow_one, eval_X] using (algebra_ok_X_pow F 1).rat

theorem Rat.add (hf : Rat F f) (hg : Rat F g) : Rat F (f + g) := by
  obtain ⟨A,B,hA,hB,nB,ef⟩ := hf
  obtain ⟨U,V,hU,hV,nV,eg⟩ := hg
  refine ⟨A*V + B*U, B*V, (hA.mul hV).add (hB.mul hU), hB.mul hV, ?_, ?_⟩
  · intro n hn
    rw [algebra_val_mul]
    exact mul_ne_zero (nB n hn) (nV n hn)
  · intro n hn
    simp only [Pi.add_apply, ef n hn, eg n hn, algebra_val_add, algebra_val_mul]
    exact div_add_div _ _ (nB n hn) (nV n hn)

theorem Rat.mul (hf : Rat F f) (hg : Rat F g) : Rat F (f * g) := by
  obtain ⟨A,B,hA,hB,nB,ef⟩ := hf
  obtain ⟨U,V,hU,hV,nV,eg⟩ := hg
  refine ⟨A*U, B*V, hA.mul hU, hB.mul hV, ?_, ?_⟩
  · intro n hn
    rw [algebra_val_mul]
    exact mul_ne_zero (nB n hn) (nV n hn)
  · intro n hn
    simp only [Pi.mul_apply, ef n hn, eg n hn, algebra_val_mul]
    exact div_mul_div_comm _ _ _ _

theorem Rat.neg (hf : Rat F f) : Rat F (-f) := by
  obtain ⟨A,B,hA,hB,nB,ef⟩ := hf
  refine ⟨-A, B, hA.neg, hB, nB, ?_⟩
  intro n hn
  rw [Pi.neg_apply, ef n hn]
  simp only [valP, eval_neg, Pi.neg_apply, neg_div]

theorem Rat.inv (hf : Rat F f) (nz : ∀ n ∈ F.S, f n ≠ 0) : Rat F (fun n => 1 / f n) := by
  obtain ⟨A,B,hA,hB,_,ef⟩ := hf
  refine ⟨B, A, hB, hA, ?_, ?_⟩
  · intro n hn ha
    apply nz n hn
    rw [ef n hn, ha, zero_div]
  · intro n hn
    change 1 / f n = _
    rw [ef n hn, one_div, inv_div]

/-- Divide on the current set of inputs. Erasing both leading terms first makes
the degree drop valid even where the divisor's leading coefficient vanishes. -/
theorem OK.divide (hp : OK F P) (hq : OK F Q)
    (nz : ∀ a ∈ F.S, Q.leadingCoeff a ≠ 0) :
    ∃ T R : Polynomial Seq, OK F T ∧ OK F R ∧
      (R = 0 ∨ R.natDegree < Q.natDegree) ∧
      ∀ a ∈ F.S, valP P a = valP T a * valP Q a + valP R a := by
  generalize he : P.natDegree = n
  induction n using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases h : Q.natDegree ≤ P.natDegree
    · let c := P.leadingCoeff * Q.leadingCoeff⁻¹
      let d := P.natDegree - Q.natDegree
      let W := C c * X ^ d
      let V := P.eraseLead - C c * Q.eraseLead * X ^ d
      have hp' : Nice F P.leadingCoeff := hp P.natDegree
      have hq' : Nice F Q.leadingCoeff := hq Q.natDegree
      have hc : OK F (C c) := algebra_ok_C (hp'.mul (hq'.inv nz))
      have hw : OK F W := hc.mul (algebra_ok_X_pow F d)
      have hv : OK F V :=
        hp.eraseLead.sub ((hc.mul hq.eraseLead).mul (algebra_ok_X_pow F d))
      have first : ∀ a ∈ F.S, valP P a = valP W a * valP Q a + valP V a := by
        intro a ha
        have hprod : c a * Q.leadingCoeff a = P.leadingCoeff a := by
          change P.leadingCoeff a * (Q.leadingCoeff a)⁻¹ * Q.leadingCoeff a = _
          rw [mul_assoc, inv_mul_cancel₀ (nz a ha), mul_one]
        have hpow : (a : ℝ) ^ d * (a : ℝ) ^ Q.natDegree = (a : ℝ) ^ P.natDegree := by
          rw [← pow_add, Nat.sub_add_cancel h]
        rw [algebra_val_lead P a, algebra_val_lead Q a]
        simp only [V, W, valP, eval_sub, eval_mul, eval_C, eval_pow, eval_X,
          Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
        rw [← hprod, ← hpow]
        ring
      have drop : V = 0 ∨ V.natDegree < P.natDegree := algebra_drop_degree P Q c h
      rcases drop with hz | hl
      · exact ⟨W,V,hw,hv,Or.inl hz,first⟩
      · obtain ⟨T,R,hT,hR,hr,er⟩ := ih V.natDegree (hl.trans_eq he) hv rfl
        refine ⟨W+T, R, hw.add hT, hR, hr, ?_⟩
        intro a ha
        rw [first a ha, er a ha, algebra_val_add]
        ring
    · refine ⟨0, P, algebra_ok_zero F, hp, Or.inr (Nat.lt_of_not_ge h), ?_⟩
      intro a _
      simp [valP]

end Lipo

namespace Lipo
open Filter Polynomial

/-- Adjoining a finite list of coefficients leaves the set of starting points unchanged. -/
theorem approx_adjoin_coeffs {F : Frame} (hf : Ready F) {P : Polynomial Seq}
    (hp : OK F P) (s : Finset ℕ) :
    ∃ G : Frame, Refines G F ∧ G.S = F.S ∧ Ready G ∧ ∀ j ∈ s, P.coeff j ∈ G.C := by
  induction s using Finset.induction_on with
  | empty => exact ⟨F, refines_refl F, rfl, hf, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨G, hGF, he, hG, hs⟩ := ih
    refine ⟨adjoin G (P.coeff j), (refines_adjoin G _).trans hGF, he,
      hp j G hGF hG, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hs k hk)

theorem approx_coeff_sum (P : Polynomial Seq) (n : ℕ) :
    valP P n = ∑ j ∈ P.support, P.coeff j n * (n : ℝ)^j := by
  simp only [valP, Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_apply,
    Pi.mul_apply, Pi.pow_apply]

theorem approx_weaken {f : Seq} {a X q A A' D D' : ℕ}
    (hq : 1 ≤ q) (hA : A ≤ A') (hD : D ≤ D') (h : Models f a X q A' D) :
    Models f a X q A D' := by
  obtain ⟨B, hd, he, ht⟩ := h
  refine ⟨B, hd.trans hD, he, ?_⟩
  intro t htx
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  exact ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hqr hA)
    (abs_nonneg _)).trans (ht t htx).1, (ht t htx).2⟩

theorem approx_step_size {a q t : ℕ} (hq : 2 ≤ q) (ha : a ≤ q) (ht : t ≤ q) :
    a + q*t ≤ q^3 := by
  have h : 1 + t ≤ q^2 := by nlinarith
  calc
    _ ≤ q + q*t := Nat.add_le_add_right ha _
    _ = q * (1+t) := by ring
    _ ≤ q * q^2 := Nat.mul_le_mul_left _ h
    _ = _ := by ring

/-- Reserve a factor of q to pay for summation over the support. -/
theorem approx_term {q n j A d : ℕ} (hq : 1 ≤ q) (hn : n ≤ q^3)
    (hj : j ≤ d) (b : ℝ) (hb : (q : ℝ)^(A+3*d+2) * |b| ≤ 1) :
    (q : ℝ) * ((q : ℝ)^A * |b * (n : ℝ)^j|) ≤ 1 := by
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hnr : (n : ℝ) ≤ (q : ℝ)^3 := by exact_mod_cast hn
  have hp : (n : ℝ)^j ≤ (q : ℝ)^(3*d) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hnr j).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hqr (Nat.mul_le_mul_left _ hj)
  calc
    _ = ((q : ℝ)^(A+1) * (n : ℝ)^j) * |b| := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (n : ℝ)^j by positivity), pow_succ]
      ring
    _ ≤ ((q : ℝ)^(A+1) * (q : ℝ)^(3*d)) * |b| := by gcongr
    _ ≤ (q : ℝ)^(A+3*d+2) * |b| := by
      rw [← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hqr (by omega)) (abs_nonneg _)
    _ ≤ 1 := hb

theorem approx_error {q n A d : ℕ} (hq : 1 ≤ q) (hn : n ≤ q^3)
    (s : Finset ℕ) (hs : s.card ≤ q) (hd : ∀ j ∈ s, j ≤ d)
    (b : ℕ → ℝ) (hb : ∀ j ∈ s, (q : ℝ)^(A+3*d+2) * |b j| ≤ 1) :
    (q : ℝ)^A * |∑ j ∈ s, b j * (n : ℝ)^j| ≤ 1 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  apply le_of_mul_le_mul_left _ hqr
  calc
    _ ≤ (q : ℝ) * ((q : ℝ)^A * ∑ j ∈ s, |b j * (n : ℝ)^j|) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Finset.abs_sum_le_sum_abs _ _) (by positivity)) hqr.le
    _ = ∑ j ∈ s, (q : ℝ) * ((q : ℝ)^A * |b j * (n : ℝ)^j|) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ _j ∈ s, (1 : ℝ) :=
      Finset.sum_le_sum fun j hj => approx_term hq hn (hd j hj) (b j) (hb j hj)
    _ = (s.card : ℝ) := by simp
    _ ≤ (q : ℝ) * 1 := by rw [mul_one]; exact_mod_cast hs

/-- Substitute the affine parameter into the powers of the polynomial variable
and approximate each coefficient on the same progression. -/
theorem approx_assemble {P : Polynomial Seq} {a X q A D : ℕ}
    (ha : a ≤ X) (hX : 2 ≤ X) (hq : X ≤ q) (hs : P.support.card ≤ X)
    (hcoeff : ∀ j ∈ P.support, Models (P.coeff j) a X q (A+3*P.natDegree+2) D) :
    ∃ H : Polynomial ℝ, H.natDegree ≤ D + P.natDegree ∧
      H.eval 0 = valP P a ∧ ∀ t : ℕ, t ≤ X →
        (q:ℝ)^A * |valP P (a+q*t) - H.eval (t:ℝ)| ≤ 1 := by
  classical
  unfold Models at hcoeff
  choose! B hB using hcoeff
  let T : Polynomial ℝ := C (a : ℝ) + C (q : ℝ) * Polynomial.X
  have hT : T.natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · simp
    · exact natDegree_mul_le.trans (by simp)
  let H := ∑ j ∈ P.support, B j * T ^ j
  refine ⟨H, ?_, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le P.support
    intro j hj
    apply natDegree_mul_le_of_le (hB j hj).1
    exact (natDegree_pow_le_of_le j hT).trans
      (by simpa using le_natDegree_of_mem_supp j hj)
  · rw [approx_coeff_sum]
    dsimp [H]
    rw [eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j hj
    simp [T, (hB j hj).2.1]
  · intro t ht
    let n := a + q*t
    let b := fun j => P.coeff j n - (B j).eval (t:ℝ)
    have he : valP P n - H.eval (t:ℝ) = ∑ j ∈ P.support, b j * (n : ℝ)^j := by
      rw [approx_coeff_sum]
      dsimp [H]
      rw [eval_finsetSum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp [T, n, b, sub_mul]
    change (q:ℝ)^A * |valP P n - H.eval (t:ℝ)| ≤ 1
    rw [he]
    exact approx_error (by omega) (approx_step_size (hX.trans hq) (ha.trans hq)
      (ht.trans hq)) P.support (hs.trans hq) (fun j hj => le_natDegree_of_mem_supp j hj)
      b (fun j hj => ((hB j hj).2.2 t ht).1)

theorem approximate {F : Frame} (hf : Ready F) {P : Polynomial Seq} (hp : OK F P)
    (a : ℕ) (ha : a ∈ F.S) (A : ℕ) :
    ∃ E D : ℕ, ∀ᶠ X : ℕ in Filter.atTop, ∃ q : ℕ, X ≤ q ∧ q ≤ X^E ∧
      (∀ t : ℕ, t ≤ X → a+q*t ∈ F.S) ∧ (∀ f ∈ F.C, Models f a X q A D) ∧
      ∃ H : Polynomial ℝ, H.natDegree ≤ D ∧ H.eval 0 = valP P a ∧
        ∀ t : ℕ, t ≤ X → (q:ℝ)^A * |valP P (a+q*t) - H.eval (t:ℝ)| ≤ 1 := by
  obtain ⟨G, hGF, hS, hG, hcoef⟩ := approx_adjoin_coeffs hf hp P.support
  obtain ⟨E, D, hprog⟩ := hG a (by rwa [hS]) (A+3*P.natDegree+2)
  refine ⟨E, D+P.natDegree, ?_⟩
  filter_upwards [hprog, eventually_ge_atTop a, eventually_ge_atTop 2,
    eventually_ge_atTop P.support.card] with X h haX hX hs
  obtain ⟨q, hq, hu, hg, hm⟩ := h
  refine ⟨q, hq, hu, fun t ht => hGF.1 (hg t ht), ?_, ?_⟩
  · intro f hfc
    exact approx_weaken (by omega) (by omega) (by omega) (hm f (hGF.2 hfc))
  · exact approx_assemble haX hX hq hs fun j hj => hm _ (hcoef j hj)

end Lipo

namespace Lipo
open Filter Polynomial

noncomputable def fractP (P : Polynomial Seq) : Seq := fun n => Int.fract (valP P n)

private noncomputable def fracStretch (H : Polynomial ℝ) (r : ℕ) : Polynomial ℝ :=
  H.comp (C (r : ℝ) * Polynomial.X)

private lemma fracStretch_eval (H : Polynomial ℝ) (r t : ℕ) :
    (fracStretch H r).eval (t : ℝ) = H.eval (↑(r*t) : ℝ) := by
  simp [fracStretch,eval_comp]

private lemma fracStretch_zero (H : Polynomial ℝ) (r : ℕ) :
    (fracStretch H r).eval 0 = H.eval 0 := by
  simp [fracStretch,eval_comp]

private lemma fracStretch_degree (H : Polynomial ℝ) (r : ℕ) :
    (fracStretch H r).natDegree ≤ H.natDegree := by
  unfold fracStretch
  refine natDegree_comp_le.trans ?_
  have h := (natDegree_C_mul_le (r : ℝ) Polynomial.X).trans natDegree_X_le
  exact (Nat.mul_le_mul_left H.natDegree h).trans_eq (Nat.mul_one _)

/-- The old accuracy still suffices after multiplying the step by r. -/
private lemma frac_power {q r : ℕ} (A : ℕ) (hq : 1 ≤ q) (hr : r ≤ q) :
    (↑(q*r) : ℝ)^A ≤ (q : ℝ)^(2*A+4) := by
  have bound : (q*r)^A ≤ q^(2*A+4) := by
    calc
      _ ≤ (q^2)^A := Nat.pow_le_pow_left (by rw [sq]; exact Nat.mul_le_mul_left q hr) _
      _ = q^(2*A) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right hq (by omega)
  exact_mod_cast bound

private lemma frac_restrict {a X Y q r A D : ℕ} {f : Seq}
    (h : Models f a Y q (2*A+4) D) (hx : X ≤ Y) (hq : 1 ≤ q)
    (hr : r ≤ q) (hy : r*X ≤ Y) : Models f a X (q*r) A D := by
  obtain ⟨H,d,atZero,good⟩ := h
  refine ⟨fracStretch H r,(fracStretch_degree _ _).trans d,
    (fracStretch_zero _ _).trans atZero,?_⟩
  intro t ht
  obtain ⟨close,ret⟩ := good (r*t) ((Nat.mul_le_mul_left r ht).trans hy)
  rw [Nat.mul_assoc q r t,fracStretch_eval]
  exact ⟨(mul_le_mul_of_nonneg_right (frac_power A hq hr) (abs_nonneg _)).trans close,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) (abs_nonneg _)).trans ret⟩

/-- The two errors sum to at most 2/x². The anchor c has distance
more than 1/x from both endpoints of its unit interval. -/
private lemma frac_round {x L z y b c : ℝ} (hx : 2 ≤ x) (hL : x^2 ≤ L)
    (low : 1 < x * Int.fract c) (high : 1 < x * (1 - Int.fract c))
    (hb : ∃ k : ℤ, b = k) (app : L * |z - y| ≤ 1) (ret : x^2 * |y - b - c| ≤ 1) :
    b + (⌊c⌋ : ℝ) = (⌊z⌋ : ℝ) ∧ 0 < Int.fract z ∧ x * |Int.fract z - Int.fract c| ≤ 1 := by
  have pos : 0 < x := by linarith
  let d := z - (b + (⌊c⌋ : ℝ))
  have dev : x * |d - Int.fract c| ≤ 1 := by
    apply le_of_mul_le_mul_left _ pos
    rw [← mul_assoc, ← sq, mul_one]
    have eq : d - Int.fract c = z - y + (y - b - c) := by unfold d Int.fract; ring
    rw [eq]
    calc
      _ ≤ x^2 * (|z - y| + |y - b - c|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)
      _ ≤ x := by
        rw [mul_add]
        have h := (mul_le_mul_of_nonneg_right hL (abs_nonneg _)).trans app
        linarith only [h,ret,hx]
  have dlo : 0 < d := by
    apply lt_of_mul_lt_mul_left _ pos.le
    linarith only [low,dev,mul_le_mul_of_nonneg_left (neg_le_abs (d - Int.fract c)) pos.le]
  have dhi : d < 1 := by
    apply lt_of_mul_lt_mul_left _ pos.le
    linarith only [high,dev,mul_le_mul_of_nonneg_left (le_abs_self (d - Int.fract c)) pos.le]
  obtain ⟨k,bk⟩ := hb
  have eq : ⌊z⌋ = k + ⌊c⌋ := by
    rw [Int.floor_eq_iff,Int.cast_add,← bk]
    unfold d at dlo dhi
    constructor <;> linarith only [dlo,dhi]
  have floor : b + (⌊c⌋ : ℝ) = (⌊z⌋ : ℝ) := by rw [eq,Int.cast_add,bk]
  have fract : Int.fract z = d := by rw [Int.fract,← floor]
  rw [fract]
  exact ⟨floor,dlo,dev⟩

/-- On the shorter progression the integer-valued return polynomial,
shifted by the initial floor, is the exact floor at every point. -/
private lemma frac_models {P : Polynomial Seq} {a q r X A D : ℕ} {H B : Polynomial ℝ}
    (hx : 2 ≤ X) (hq : X^2 ≤ q) (hr : r ≤ q)
    (low : 1 < (X : ℝ) * fractP P a) (high : 1 < (X : ℝ) * (1 - fractP P a))
    (dH : H.natDegree ≤ D) (h0 : H.eval 0 = valP P a)
    (app : ∀ t : ℕ, t ≤ X →
      (q : ℝ)^(2*A+4) * |valP P (a + q*(r*t)) - H.eval (↑(r*t) : ℝ)| ≤ 1)
    (dB : B.natDegree ≤ D) (integ : ∀ t : ℕ, ∃ k : ℤ, B.eval (t : ℝ) = k)
    (ret : ∀ t : ℕ, t ≤ X^2 →
      (↑(X^2) : ℝ) * |H.eval (↑(r*t) : ℝ) - B.eval (t : ℝ) - H.eval 0| ≤ 1) :
    (∀ t : ℕ, t ≤ X → 0 < fractP P (a+q*r*t)) ∧ Models (fractP P) a X (q*r) A D ∧
    ∃ W : Polynomial ℝ, W.natDegree ≤ D ∧ ∀ t : ℕ, t ≤ X →
      W.eval (t : ℝ) = (⌊valP P (a+q*r*t)⌋ : ℝ) := by
  let W := B + C (⌊valP P a⌋ : ℝ)
  have dW : W.natDegree ≤ D := natDegree_add_le_of_degree_le dB (by simp)
  have xs : X ≤ X^2 := by nlinarith
  have pq : 1 ≤ q := (show 1 ≤ X by omega).trans (xs.trans hq)
  have cap : (X : ℝ)^2 ≤ (q : ℝ)^(2*A+4) := by
    have le : q^1 ≤ q^(2*A+4) := Nat.pow_le_pow_right pq (by omega)
    rw [pow_one] at le
    exact_mod_cast hq.trans le
  have exactAt (t : ℕ) (ht : t ≤ X) :
      W.eval (t : ℝ) = (⌊valP P (a+q*r*t)⌋ : ℝ) ∧
      0 < fractP P (a+q*r*t) ∧
      (X : ℝ) * |fractP P (a+q*r*t) - fractP P a| ≤ 1 := by
    have back := ret t (ht.trans xs)
    rw [Nat.cast_pow, h0] at back
    unfold W
    rw [Nat.mul_assoc q r t,eval_add,eval_C]
    exact frac_round (by exact_mod_cast hx) cap low high (integ t) (app t ht) back
  refine ⟨fun t ht => (exactAt t ht).2.1, ?_, W,dW,fun t ht => (exactAt t ht).1⟩
  refine ⟨fracStretch H r - W,
    (natDegree_sub_le _ _).trans (max_le ((fracStretch_degree _ _).trans dH) dW),?_,?_⟩
  · have atZero : W.eval 0 = (⌊valP P a⌋ : ℝ) := by simpa using (exactAt 0 (Nat.zero_le _)).1
    rw [eval_sub,fracStretch_zero,h0,atZero]
    rfl
  · intro t ht
    refine ⟨?_,(exactAt t ht).2.2⟩
    rw [eval_sub,fracStretch_eval,(exactAt t ht).1,fractP,Int.fract,sub_sub_sub_cancel_right,
      Nat.mul_assoc q r t]
    exact (mul_le_mul_of_nonneg_right (frac_power A pq hr) (abs_nonneg _)).trans (app t ht)

private lemma frac_margin {d : ℝ} (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, 1 < (X : ℝ)*d := by
  obtain ⟨M,hM⟩ := exists_nat_gt (1/d)
  filter_upwards [eventually_ge_atTop M] with X hX
  exact (div_lt_iff₀ hd).mp (hM.trans_le (Nat.cast_le.mpr hX))

/-- Choose a return for the whole family and an exact floor polynomial on
the same progression. The degree bound is independent of its length. -/
private theorem frac_return (pr : PolyReturn) {F : Frame} (hf : Ready F)
    {P : Polynomial Seq} (hp : OK F P) (a : ℕ) (ha : a ∈ F.S)
    (hpos : 0 < fractP P a) (A : ℕ) :
    ∃ E D : ℕ, ∀ᶠ X : ℕ in atTop,
      ∃ q : ℕ, X ≤ q ∧ q ≤ X^E ∧
        (∀ t : ℕ, t ≤ X → a+q*t ∈ F.S ∧ 0 < fractP P (a+q*t)) ∧
        (∀ f ∈ insert (fractP P) F.C, Models f a X q A D) ∧
        ∃ W : Polynomial ℝ, W.natDegree ≤ D ∧ ∀ t : ℕ, t ≤ X →
          W.eval (t : ℝ) = (⌊valP P (a+q*t)⌋ : ℝ) := by
  obtain ⟨E,D,approx⟩ := approximate hf hp a ha (2*A+4)
  obtain ⟨M,old⟩ := eventually_atTop.mp approx
  obtain ⟨K,chooseShift⟩ := pr D
  have room : 0 < 1 - fractP P a := sub_pos.mpr (Int.fract_lt_one _)
  refine ⟨2*(K+1)*(E+1),D,?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop M, frac_margin hpos,
    frac_margin room] with X hx hm low high
  let Y := (X^2)^(K+1)
  have xs : X ≤ X^2 := by nlinarith
  have sy : X^2 ≤ Y := by
    have le : (X^2)^1 ≤ (X^2)^(K+1) :=
      Nat.pow_le_pow_right ((show 1 ≤ X by omega).trans xs) (by omega)
    rw [pow_one] at le
    exact le
  have xy := xs.trans sy
  obtain ⟨q,hq,cap,inside,models,H,dH,h0,app⟩ := old Y (hm.trans xy)
  obtain ⟨r,prr,short,B,dB,integ,ret⟩ := chooseShift (X^2) (hx.trans xs) H dH
  have fit : r*X ≤ Y := (Nat.mul_le_mul short xs).trans_eq (pow_succ (X^2) K).symm
  have ry : r ≤ Y := (Nat.le_mul_of_pos_right r (by omega : 0 < X)).trans fit
  have xq : X ≤ q := xy.trans hq
  have lo : X ≤ q*r := xq.trans (Nat.le_mul_of_pos_right _ prr)
  have hi : q*r ≤ X^(2*(K+1)*(E+1)) := by
    calc
      _ ≤ Y^E * Y := Nat.mul_le_mul cap ry
      _ = Y^(E+1) := (pow_succ _ _).symm
      _ = _ := by rw [pow_mul X (2*(K+1)),pow_mul X 2]
  have sub (t : ℕ) (ht : t ≤ X) : r*t ≤ Y := (Nat.mul_le_mul_left r ht).trans fit
  obtain ⟨pos,newModel,floorPoly⟩ := frac_models (A := A) (P := P) (a := a)
    hx (sy.trans hq) (ry.trans hq) low high dH h0
    (fun t ht => app (r*t) (sub t ht)) dB integ ret
  refine ⟨q*r,lo,hi,?_,?_,floorPoly⟩
  · intro t ht
    refine ⟨?_,pos t ht⟩
    rw [Nat.mul_assoc]
    exact inside _ (sub t ht)
  · intro f h
    rcases Set.mem_insert_iff.mp h with rfl|prior
    · exact newModel
    · exact frac_restrict (models f prior) xy (by omega) (ry.trans hq) fit

/-- Adjoin a fractional part at every anchor where the new value is positive. -/
theorem fractional (pr : PolyReturn) {F : Frame} (hf : Ready F)
    {P : Polynomial Seq} (hp : OK F P) :
    Ready ⟨{n | n ∈ F.S ∧ 0 < fractP P n}, insert (fractP P) F.C⟩ := by
  intro a ha A
  obtain ⟨E,D,h⟩ := frac_return pr hf hp a ha.1 ha.2 A
  refine ⟨E,D,?_⟩
  filter_upwards [h] with X hx
  obtain ⟨q,lo,hi,inside,models,_⟩ := hx
  exact ⟨q,lo,hi,inside,models⟩

/-- There are arbitrarily long arithmetic progressions with a single
degree bound for the polynomials giving the floor exactly. -/
theorem floor_progressions (pr : PolyReturn) {F : Frame} (hf : Valid F)
    {P : Polynomial Seq} (hp : OK F P) (hpos : ∀ a ∈ F.S, 0 < fractP P a) :
    ∃ D : ℕ, ∀ L : ℕ, ∃ a q : ℕ, 0 < q ∧ (∀ t : ℕ, t ≤ L → a+q*t ∈ F.S) ∧
      ∃ B : Polynomial ℝ, B.natDegree ≤ D ∧
        ∀ t : ℕ, t ≤ L → B.eval (t:ℝ) = (⌊valP P (a+q*t)⌋ : ℝ) := by
  obtain ⟨a,ha⟩ := hf.2
  obtain ⟨_,D,h⟩ := frac_return pr hf.1 hp a ha (hpos a ha) 0
  refine ⟨D,fun L => ?_⟩
  obtain ⟨X,hx,long⟩ := (h.and (eventually_ge_atTop (L+1))).exists
  obtain ⟨q,lo,_,inside,_,W,dW,eval⟩ := hx
  have len : L ≤ X := by omega
  exact ⟨a,q,by omega,fun t ht => (inside t (ht.trans len)).1,
    W,dW,fun t ht => eval t (ht.trans len)⟩

end Lipo

namespace Lipo
open Filter Polynomial Topology

variable {F G : Frame} {f : Seq} {P Q : Polynomial Seq}

/-- Leading coefficients need to be tested on attained inputs only. We drop
any leading term that vanishes on the whole working domain. -/
theorem OK.visible (hp : OK F P) (some : ∃ n ∈ F.S, valP P n ≠ 0) :
    ∃ B : Polynomial Seq, OK F B ∧ (∀ n ∈ F.S, valP B n = valP P n) ∧
      ∃ a ∈ F.S, B.leadingCoeff a ≠ 0 := by
  generalize he : P.support.card = k
  induction k using Nat.strong_induction_on generalizing P with
  | h k ih =>
    by_cases good : ∃ a ∈ F.S, P.leadingCoeff a ≠ 0
    · exact ⟨P,hp,fun _ _ => rfl,good⟩
    push Not at good
    have eq (n : ℕ) (hn : n ∈ F.S) : valP P.eraseLead n = valP P n := by
      have e := congrArg (fun T => valP T n) (eraseLead_add_C_mul_X_pow P)
      simpa only [valP, eval_add, eval_mul, eval_C, eval_pow, eval_X, Pi.add_apply,
        Pi.mul_apply, Pi.pow_apply,good n hn,zero_mul,add_zero] using e
    obtain ⟨b,hb,ne⟩ := some
    have nz : P ≠ 0 := by intro h; simp [h,valP] at ne
    obtain ⟨B,hB,e,s⟩ := ih _ (he ▸ eraseLead_support_card_lt nz) hp.eraseLead
      ⟨b,hb,by rwa [eq b hb]⟩ rfl
    exact ⟨B,hB,fun n hn => (e n hn).trans (eq n hn),s⟩

/-- A polynomial main term after restricting the domain. The lower degree
remainder may have either sign and may vanish at every attained input. -/
theorem Rat.prepare (hf : Rat F f) (valid : Valid F) :
    ∃ G, Refines G F ∧ Valid G ∧ ∃ T R Q : Polynomial Seq,
      OK G T ∧ OK G R ∧ OK G Q ∧ (R = 0 ∨ R.natDegree < Q.natDegree) ∧
      (∀ a ∈ G.S, Q.leadingCoeff a ≠ 0) ∧
      ∀ a ∈ G.S, f a - valP T a = valP R a / valP Q a := by
  obtain ⟨P,Y,hp,hy,ny,fy⟩ := hf
  obtain ⟨b,hb⟩ := valid.2
  obtain ⟨Q,hq,eq,a,ha,la⟩ := hy.visible ⟨b,hb,ny b hb⟩
  let G : Frame := ⟨{n | n ∈ F.S ∧ Q.leadingCoeff n ∈ ({0} : Set ℝ)ᶜ},
    insert Q.leadingCoeff F.C⟩
  have ref : Refines G F := ⟨fun _ h => h.1,Set.subset_insert _ _⟩
  have lq : Nice F Q.leadingCoeff := hq _
  have ok : Valid G := valid.keep lq _ isClosed_singleton.isOpen_compl ha la
  have lt : ∀ a ∈ G.S, Q.leadingCoeff a ≠ 0 := fun _ h => h.2
  obtain ⟨T,R,ht,hr,small,div⟩ := (hp.mono ref).divide (hq.mono ref) lt
  refine ⟨G,ref,ok,T,R,Q,ht,hr,hq.mono ref,small,lt,?_⟩
  intro n hn
  have h := ref.1 hn
  have nz : valP Q n ≠ 0 := by rw [eq n h]; exact ny n h
  rw [fy n h, ←eq n h, div n hn, add_div, mul_div_cancel_right₀ _ nz]
  ring

/-- The error tends to zero locally at every attained point, including after
later restriction to a new frame. -/
theorem remainder_zero {T R : Polynomial Seq} (hr : OK F R) (hq : OK F Q)
    (lt : R = 0 ∨ R.natDegree < Q.natDegree)
    (lead : ∀ a ∈ F.S, Q.leadingCoeff a ≠ 0)
    (eq : ∀ a ∈ F.S, f a - valP T a = valP R a / valP Q a)
    (ref : Refines G F) (a : ℕ) (ha : a ∈ G.S) :
    Tendsto (fun n => f n - valP T n) (near G a) (𝓝 0) := by
  refine ((hr.mono ref).small (hq.mono ref) lt a (lead a (ref.1 ha))).congr' ?_
  exact (near_S G a).mono fun n hn => (eq n (ref.1 hn)).symm

/-- Fix the sign of a rational function on a further local neighborhood.
Zero at every attained input belongs to the nonnegative case. -/
theorem sign_choice (h : Valid F) (hp : OK F P) (hq : OK F Q)
    (lead : ∀ a ∈ F.S, Q.leadingCoeff a ≠ 0) :
    ∃ a ∈ F.S, (∀ᶠ n in near F a, 0 ≤ valP P n / valP Q n) ∨
      (∀ᶠ n in near F a, valP P n / valP Q n < 0) := by
  by_cases zero : ∀ n ∈ F.S, valP P n = 0
  · obtain ⟨a,ha⟩ := h.2
    exact ⟨a,ha,.inl ((near_S F a).mono fun n hn => by simp [zero n hn])⟩
  push Not at zero
  obtain ⟨B,hb,eq,a,ha,nz⟩ := hp.visible zero
  have e := (near_S F a).mono eq
  refine ⟨a,ha,?_⟩
  rcases hb.sign a nz with bp|bn <;> rcases hq.sign a (lead a ha) with qp|qn
  · left
    filter_upwards [e,bp,qp] with n he p q
    rw [← he]
    exact (div_pos p q).le
  · right
    filter_upwards [e,bp,qn] with n he p q
    rw [← he]
    exact div_neg_of_pos_of_neg p q
  · right
    filter_upwards [e,bn,qp] with n he p q
    rw [← he]
    exact div_neg_of_neg_of_pos p q
  · left
    filter_upwards [e,bn,qn] with n he p q
    rw [← he]
    exact (div_pos_of_neg_of_neg p q).le

end Lipo

namespace Lipo
open Filter Polynomial Topology OMA.S_mo_515601

variable {F G : Frame} {f g : Seq}

theorem Rat.replace (hf : Rat F f) (eq : ∀ a ∈ F.S, g a = f a) : Rat F g := by
  obtain ⟨P,Q,p,q,h,r⟩ := hf
  exact ⟨P,Q,p,q,h,fun n hn => (eq n hn).trans (r n hn)⟩

/-- At a nonintegral center the floor agrees with that of the main term.
At an integral boundary we first fix the sign of the remainder. -/
theorem Rat.take_floor (pr : PolyReturn) (hf : Rat F f) (valid : Valid F) :
    ∃ G, Refines G F ∧ Valid G ∧ Rat G (fun n => (⌊f n⌋ : ℝ)) := by
  obtain ⟨H,r,v,T,R,Q,ht,hr,hq,lt,lead,eq⟩ := hf.prepare valid
  by_cases some : ∃ a ∈ H.S, 0 < fractP T a
  · obtain ⟨a,ha,pa⟩ := some
    let J : Frame := ⟨{n | n ∈ H.S ∧ 0 < fractP T n},insert (fractP T) H.C⟩
    have s : Refines J H := ⟨fun _ h => h.1,Set.subset_insert _ _⟩
    have va : a ∈ J.S := ⟨ha,pa⟩
    have jv : Valid J := ⟨fractional pr v.1 ht,a,va⟩
    have nj : Nice J (fractP T) := nice_mem (Set.mem_insert _ _)
    have hlim := (remainder_zero hr hq lt lead eq s a va).add (nj.limit a)
    rw [zero_add] at hlim
    have floor_eq : ∀ᶠ n in near J a, ⌊f n⌋ = ⌊valP T n⌋ := by
      have u : fractP T a < 1 := Int.fract_lt_one _
      filter_upwards [hlim.eventually (Ioo_mem_nhds pa u)] with n en
      change f n - valP T n + Int.fract (valP T n) ∈ Set.Ioo (0:ℝ) 1 at en
      rw [Int.floor_eq_iff]
      constructor <;> linarith [en.1,en.2,Int.floor_add_fract (valP T n)]
    obtain ⟨G,ref,vg,ag⟩ := jv.realize va floor_eq
    refine ⟨G,ref.trans (s.trans r),vg,(((ht.mono s).rat.add nj.rat.neg).mono ref).replace ?_⟩
    intro n hn
    simp only [ag n hn, Pi.add_apply, Pi.neg_apply, fractP, ← sub_eq_add_neg, Int.self_sub_fract]
  · push Not at some
    have integral (a : ℕ) (ha : a ∈ H.S) : (⌊valP T a⌋ : ℝ) = valP T a := by
      have z : Int.fract (valP T a) = 0 := le_antisymm (some a ha) (Int.fract_nonneg _)
      simpa only [z,add_zero] using Int.floor_add_fract (valP T a)
    obtain ⟨a,ha,sgn⟩ := sign_choice v hr hq lead
    have hlim := remainder_zero hr hq lt lead eq (refines_refl H) a ha
    rcases sgn with pos|neg
    · have stay : ∀ᶠ n in near H a, (⌊f n⌋ : ℝ) = valP T n := by
        filter_upwards [near_S H a,pos,hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn pn upper
        have lower : 0 ≤ f n - valP T n := by rwa [eq n hn]
        have e : ⌊f n⌋ = ⌊valP T n⌋ := Int.floor_eq_iff.mpr (by
          rw [integral n hn]
          constructor <;> linarith)
        rw [e,integral n hn]
      obtain ⟨G,ref,vg,ag⟩ := v.realize ha stay
      exact ⟨G,ref.trans r,vg,(ht.rat.mono ref).replace ag⟩
    · have stay : ∀ᶠ n in near H a, (⌊f n⌋ : ℝ) = valP T n + -1 := by
        filter_upwards [near_S H a,neg,hlim.eventually (lt_mem_nhds (neg_lt_zero.mpr zero_lt_one))]
          with n hn pn lower
        have upper : f n - valP T n < 0 := by rwa [eq n hn]
        have e : ⌊f n⌋ = ⌊valP T n⌋ - 1 := Int.floor_eq_iff.mpr (by
          rw [Int.cast_sub,Int.cast_one,integral n hn]
          constructor <;> linarith)
        rw [e,Int.cast_sub,Int.cast_one,integral n hn,sub_eq_add_neg]
      obtain ⟨G,ref,vg,ag⟩ := v.realize ha stay
      exact ⟨G,ref.trans r,vg,((ht.rat.add (rat_const H (-1))).mono ref).replace ag⟩

/-- Process the expression from the inside out. Refinement never destroys
a rational representation established earlier. -/
theorem normalize (pr : PolyReturn) (h : InG f) (F : Frame) (valid : Valid F) :
    ∃ G, Refines G F ∧ Valid G ∧ Rat G f := by
  induction h generalizing F with
  | const c => exact ⟨F,refines_refl F,valid,rat_const F c⟩
  | id => exact ⟨F,refines_refl F,valid,rat_var F⟩
  | add _ _ u v =>
    obtain ⟨G,r,w,k⟩ := u F valid
    obtain ⟨H,s,y,l⟩ := v G w
    exact ⟨H,s.trans r,y,(k.mono s).add l⟩
  | mul _ _ u v =>
    obtain ⟨G,r,w,k⟩ := u F valid
    obtain ⟨H,s,y,l⟩ := v G w
    exact ⟨H,s.trans r,y,(k.mono s).mul l⟩
  | neg _ u =>
    obtain ⟨G,r,w,k⟩ := u F valid
    exact ⟨G,r,w,k.neg⟩
  | floor _ u =>
    obtain ⟨G,r,w,k⟩ := u F valid
    obtain ⟨H,s,y,l⟩ := k.take_floor pr w
    exact ⟨H,s.trans r,y,l⟩
  | inv _ nz u =>
    obtain ⟨G,r,w,k⟩ := u F valid
    exact ⟨G,r,w,k.inv (fun n _ => nz n)⟩

theorem initial : Valid ⟨Set.univ,∅⟩ := by
  refine ⟨?_,0,trivial⟩
  intro a _ A
  exact ⟨1,0,Eventually.of_forall fun X =>
    ⟨X,le_rfl,by simp,fun _ _ => trivial,fun _ e => False.elim e⟩⟩

/-- Every integer-valued expression agrees exactly with bounded-degree
polynomials on arbitrarily long arithmetic progressions. -/
theorem progressions (pr : PolyReturn) (h : InG f)
    (integer : ∀ n : ℕ, ∃ z : ℤ, f n = (z : ℝ)) :
    ∃ D : ℕ, ∀ L : ℕ, ∃ a q : ℕ, 0 < q ∧ ∃ P : Polynomial ℝ,
      P.natDegree ≤ D ∧ ∀ t : ℕ, t ≤ L → P.eval (t:ℝ) = f (a+q*t) := by
  obtain ⟨G,-,valid,p⟩ := normalize pr h _ initial
  have pf := p.add (rat_const G (1/2))
  obtain ⟨H,-,v,T,R,Q,ht,hr,hq,lt,lead,eq⟩ := pf.prepare valid
  obtain ⟨a,ha⟩ := v.2
  have hlim := remainder_zero hr hq lt lead eq (refines_refl H) a ha
  have stay : ∀ᶠ n in near H a, 0 < fractP T n ∧ (⌊valP T n⌋ : ℝ) = f n := by
    filter_upwards [hlim.eventually (Ioo_mem_nhds (by norm_num : (-1/2:ℝ) < 0)
      (by norm_num : (0:ℝ) < 1/2))] with n he
    change f n + 1/2 - valP T n ∈ Set.Ioo (-1/2:ℝ) (1/2) at he
    obtain ⟨z,hz⟩ := integer n
    have ez : ⌊valP T n⌋ = z := Int.floor_eq_iff.mpr (by
      constructor <;> linarith [he.1,he.2])
    rw [ez,hz]
    refine ⟨?_,rfl⟩
    unfold fractP
    have e := Int.floor_add_fract (valP T n)
    rw [ez] at e
    linarith [he.2]
  obtain ⟨J,s,jv,hj⟩ := v.realize ha stay
  obtain ⟨D,supply⟩ := floor_progressions pr jv (ht.mono s) (fun n hn => (hj n hn).1)
  refine ⟨D,fun L => ?_⟩
  obtain ⟨u,q,pq,inside,B,deg,poly⟩ := supply L
  exact ⟨u,q,pq,B,deg,fun t tl => (poly t tl).trans (hj _ (inside t tl)).2⟩

end Lipo

/-!
# Congruences from small samples of a real polynomial

For fixed degree D, integer values on the first D+1 nodes suffice to clear
the denominators of the polynomial using one positive integer. The product
of the absolute Lagrange denominators gives a uniform choice.
-/

namespace LipoInterp
open Polynomial Finset

private def den (s : Finset ℕ) (i : ℕ) : ℤ := ∏ j ∈ s.erase i, ((i : ℤ) - j)

private lemma den_ne_zero (s : Finset ℕ) (i : ℕ) : den s i ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp hj).1.symm)

/-- Clearing all denominators at once also works for arbitrary integer nodes
in the nonnegative half-line. The identity holds at every integer argument. -/
theorem clear_nodes (s : Finset ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (P : Polynomial ℝ) (f : ℕ → ℕ),
      P.degree < s.card → (∀ i ∈ s, P.eval (i : ℝ) = (f i : ℝ)) →
      ∃ Q : Polynomial ℤ, ∀ t : ℤ, ((Q.eval t : ℤ) : ℝ) = (M : ℝ) * P.eval (t : ℝ) := by
  let M := (∏ i ∈ s, den s i).natAbs
  have pos : 0 < M := Int.natAbs_pos.mpr (prod_ne_zero_iff.mpr (fun i _ => den_ne_zero s i))
  have mult (i : ℕ) (hi : i ∈ s) : ∃ c : ℤ, (M : ℤ) = den s i * c := by
    change den s i ∣ (M : ℤ)
    rw [show (M : ℤ) = |∏ i ∈ s, den s i| from Int.natCast_natAbs _,dvd_abs]
    exact dvd_prod_of_mem _ hi
  choose! c hc using mult
  refine ⟨M,pos,?_⟩
  intro P f deg samples
  let Q : Polynomial ℤ := ∑ i ∈ s, C (c i * (f i : ℤ)) * ∏ j ∈ s.erase i, (X - C (j : ℤ))
  refine ⟨Q,fun t => ?_⟩
  have inj : Set.InjOn (fun i : ℕ => (i : ℝ)) s :=
    fun _ _ _ _ h => Nat.cast_injective h
  have interp := Lagrange.eq_interpolate_of_eval_eq (fun i => (f i : ℝ)) inj deg samples
  simp only [Q,interp,Lagrange.interpolate_eq_sum,eval_finsetSum,Finset.mul_sum,Int.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  have pay : (M : ℝ) = (∏ j ∈ s.erase i, ((i : ℝ) - j)) * (c i : ℝ) := by
    simpa [den] using congrArg (fun z : ℤ => (z : ℝ)) (hc i hi)
  have nonzero : (∏ j ∈ s.erase i, ((i : ℝ) - j)) ≠ 0 := by
    simpa [den] using (show (den s i : ℝ) ≠ 0 by exact_mod_cast den_ne_zero s i)
  simp only [eval_mul,eval_C,eval_prod,eval_sub,eval_X,Int.cast_mul,Int.cast_natCast,
    Int.cast_prod,Int.cast_sub]
  rw [pay]
  field_simp

/-- The factor is independent of the sampled polynomial, the interval and the modulus. -/
theorem uniform (D : ℕ) : ∃ M : ℕ, 0 < M ∧ ∀ (P : Polynomial ℝ) (f : ℕ → ℕ) (L : ℕ),
    P.natDegree ≤ D → D ≤ L → (∀ t : ℕ, t ≤ L → P.eval (t : ℝ) = (f t : ℝ)) →
    ∀ u v : ℕ, u ≤ L → v ≤ L → ∀ m : ℕ, u ≡ v [MOD m] → M * f u ≡ M * f v [MOD m] := by
  obtain ⟨M,pos,hM⟩ := clear_nodes (range (D+1))
  refine ⟨M,pos,?_⟩
  intro P f L deg hD val u v hu hv m cong
  have lt : P.degree < (range (D+1)).card := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le deg)
  obtain ⟨Q,hQ⟩ := hM P f lt (fun i hi => val i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hD))
  have eq (t : ℕ) (ht : t ≤ L) : ((M * f t : ℕ) : ℤ) = Q.eval (t : ℤ) := by
    apply Int.cast_injective (α := ℝ)
    rw [hQ]
    simp [val t ht]
  rw [Nat.modEq_iff_dvd,eq v hv,eq u hu]
  exact dvd_trans (Nat.modEq_iff_dvd.mp cong) (sub_dvd_eval_sub _ _ Q)

end LipoInterp

namespace LipoDigit
open OMA.S_mo_515601

/- Removing sevens from a padded decimal block commutes with adjoining
a prefix. Each retained digit contributes one power of ten. -/
private theorem digit (b z : ℕ) (hb : b < 10) :
    d (b + 10*z) = if b = 7 then d z else b + 10*d z := by
  by_cases h : b ≠ 0 ∨ z ≠ 0
  · unfold d
    rw [Nat.digits_add 10 (by decide) b z hb h]
    by_cases h7 : b = 7 <;> simp [h7, Nat.ofDigits_cons]
  · push Not at h
    simp [h.1,h.2,d]

private theorem block (l b : ℕ) (hb : b < 10^l) :
    ∃ w ≤ l, ∀ z : ℕ, d (b + 10^l*z) = d b + 10^w*d z := by
  induction l generalizing b with
  | zero =>
    have : b = 0 := by simpa using hb
    exact ⟨0,le_rfl,fun _ => by simp [this,d]⟩
  | succ l ih =>
    have hl : b/10 < 10^l := (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
      (by rwa [← pow_succ])
    obtain ⟨w,hw,h⟩ := ih _ hl
    have low : b%10 < 10 := Nat.mod_lt _ (by decide)
    have expand (z : ℕ) : b + 10^(l+1)*z = b%10 + 10*(b/10 + 10^l*z) := by
      rw [pow_succ', mul_assoc, mul_add, ← add_assoc, Nat.mod_add_div]
    have first := digit (b%10) (b/10) low
    rw [Nat.mod_add_div] at first
    by_cases h7 : b%10 = 7
    · refine ⟨w,hw.trans (Nat.le_succ _),fun z => ?_⟩
      rw [expand,digit _ _ low,first,if_pos h7,if_pos h7,h]
    · refine ⟨w+1,Nat.succ_le_succ hw,fun z => ?_⟩
      rw [expand,digit _ _ low,first,if_neg h7,if_neg h7,h,pow_succ']
      ring

private theorem sevens (h : ℕ) :
    ∃ b < 10^h, ∀ z : ℕ, d (b + 10^h*z) = d z := by
  induction h with
  | zero => exact ⟨0,by simp,fun _ => by simp⟩
  | succ h ih =>
    obtain ⟨b,hb,e⟩ := ih
    refine ⟨7 + 10*b,by rw [pow_succ']; omega,fun z => ?_⟩
    rw [pow_succ',mul_assoc,add_assoc,← mul_add,digit _ _ (by decide),if_pos rfl,e]

/-- A progression with a step coprime to its modulus reaches all residues. -/
private theorem hit {m c : ℕ} (hm : 0 < m) (hc : Nat.Coprime m c) (a b : ℕ) :
    ∃ t < m, a + c*t ≡ b [MOD m] := by
  let f (t : Fin m) : Fin m := ⟨(a+c*t.val)%m,Nat.mod_lt _ hm⟩
  have inj : Function.Injective f := by
    intro i j e
    have h : a + c*i.val ≡ a + c*j.val [MOD m] := congrArg Fin.val e
    have pair := Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' _ h)
    exact Fin.ext (pair.eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨t,ht⟩ := inj.surjective_of_finite (Equiv.refl _) ⟨b%m,Nat.mod_lt _ hm⟩
  exact ⟨t.val,t.isLt,congrArg Fin.val ht⟩

/-- Step by multiples of R so the R residue is fixed. Modulo P this still
visits every residue. -/
private theorem progression {P R c : ℕ} (hp : 0 < P) (hr : 0 < R)
    (hpr : Nat.Coprime P R) (hc : Nat.Coprime P c)
    {a b : ℕ} (h : a ≡ b [MOD R]) :
    ∃ t < P*R, a + c*t ≡ b [MOD P*R] := by
  obtain ⟨u,hu,eq⟩ := hit hp (hc.mul_right hpr) a b
  refine ⟨R*u,by rw [mul_comm R]; exact Nat.mul_lt_mul_of_pos_right hu hr,?_⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul hpr).mp
  rw [← mul_assoc]
  exact ⟨eq,(Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).trans h⟩

/-- A discrepancy modulo a prime forces that prime's full power into
any multiplier clearing the discrepancy. -/
private theorem mismatch {p a b : ℕ} (hp : p.Prime) (hne : ¬ a ≡ b [MOD p])
    (k M : ℕ) (h : M*a ≡ M*b [MOD p^k]) : p^k ∣ M := by
  induction k generalizing M with
  | zero => simp
  | succ k ih =>
    by_cases hM : p ∣ M
    · obtain ⟨m,rfl⟩ := hM
      rw [mul_assoc,mul_assoc,pow_succ'] at h
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left _ (ih _ (Nat.ModEq.mul_left_cancel' hp.ne_zero h))
    · have h' := h.of_dvd (dvd_pow_self p (Nat.succ_ne_zero k))
      exact (hne (Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hM) h')).elim

private theorem lose_digits {p r s w M : ℕ} (hp : p.Prime) (pr : p*r = 10)
    (cop : Nat.Coprime p r) (hw : w + M ≤ s) (hM : 0 < M) (b x y : ℕ) :
    ¬ M * (b + 10^w*(0+10*x)) ≡ M * (b + 10^w*(r+10*y)) [MOD p^s] := by
  intro h
  have neq : ¬ 0 + 10*x ≡ r + 10*y [MOD p] := by
    intro same
    have div : p ∣ 10 := ⟨r,pr.symm⟩
    have left : 0+10*x ≡ 0 [MOD p] := Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left div x)
    have right : r+10*y ≡ r [MOD p] := Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left div y)
    exact (hp.coprime_iff_not_dvd.mp cop) (Nat.modEq_zero_iff_dvd.mp
      ((right.symm.trans same.symm).trans left))
  have small := h.of_dvd (pow_dvd_pow p hw)
  rw [mul_add M b,mul_add M b] at small
  have move := Nat.ModEq.add_left_cancel' _ small
  rw [mul_left_comm M (10^w),mul_left_comm M (10^w),← pr,mul_pow,pow_add] at move
  have hi := Nat.ModEq.mul_left_cancel' (pow_ne_zero w hp.ne_zero)
    (by simpa only [mul_assoc] using move :
      p^w * (r^w * (M * (0+p*r*x))) ≡ p^w * (r^w * (M * (r+p*r*y))) [MOD p^w*p^M])
  rw [pr] at hi
  have hd := mismatch hp neq M M (Nat.ModEq.cancel_left_of_coprime (cop.pow M w) hi)
  have low : M < p^M := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le M)
  exact low.not_ge (Nat.le_of_dvd hM hd)

/-- Lift the low decimal target J to a specified next digit j. Restricting
j to a multiple of r keeps the required residue modulo r^(s+1). -/
private theorem extend {p r c a J s j : ℕ} (hp : 0 < p) (hr : 0 < r)
    (pr : p*r = 10) (cop : Nat.Coprime p r) (hc : Nat.Coprime p c)
    (hJ : J < 10^s) (ha : a ≡ J [MOD r^(s+1)]) (hj : j < 10) (div : r ∣ j) :
    ∃ t < 10^(s+1), ∃ Z : ℕ, a + c*t = J + 10^s*(j+10*Z) := by
  have eq (k : ℕ) : 10^k = p^k*r^k := by rw [← mul_pow,pr]
  have div' : r^(s+1) ∣ 10^s*j := by
    rw [eq s,pow_succ]
    exact Nat.mul_dvd_mul (dvd_mul_left _ _) div
  have ha' := ha.trans (Nat.left_modEq_add_iff.mpr div')
  obtain ⟨t,ht,et⟩ := progression (pow_pos hp (s+1)) (pow_pos hr (s+1))
    (cop.pow _ _) (hc.pow_left _) ha'
  rw [← eq (s+1)] at ht et
  have small : J + 10^s*j < 10^(s+1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left (10^s) (show j+1 ≤ 10 from hj)
    rw [mul_add,mul_one] at this
    omega
  have le : J + 10^s*j ≤ a+c*t := et.symm.le_of_lt_add (small.trans_le (Nat.le_add_left _ _))
  obtain ⟨Z,hZ⟩ := (Nat.modEq_iff_exists_eq_add le).mp et.symm
  exact ⟨t,ht,Z,by rw [hZ,pow_succ]; ring⟩

private theorem form_digit {s h l a b x w c r p : ℕ} (hp : 0 < p) (hr : 0 < r)
    (pr : p*r = 10) (cop : Nat.Coprime p r) (hc : Nat.Coprime p c)
    (s_def : s = l+h) (hb : b < 10^l) (hx : x < 10^h)
    (xb : ∀ z : ℕ, d (b + 10^l*z) = d b + 10^w*d z)
    (xe : ∀ z : ℕ, d (x + 10^h*z) = d z)
    (ha : a ≡ b + 10^l*x [MOD r^(s+1)]) (j : ℕ) (hj : j < 10) (ne : j ≠ 7) (div : r ∣ j) :
    ∃ t < 10^(s+1), a + c*t ≡ b + 10^l*x [MOD 10^s] ∧
      ∃ z, d (a + c*t) = d b + 10^w*(j+10*z) := by
  have low : b + 10^l*x < 10^s := by
    rw [s_def,pow_add]
    have h' := Nat.mul_le_mul_left (10^l) (show x+1 ≤ 10^h from hx)
    rw [mul_add,mul_one] at h'
    omega
  obtain ⟨t,ht,Z,e⟩ := extend hp hr pr cop hc low ha hj div
  refine ⟨t,ht,?_,d Z,?_⟩
  · rw [e]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  · rw [e,s_def,pow_add,mul_assoc,add_assoc,← mul_add,xb,xe,digit _ _ hj,if_neg ne]

/-- For step c not divisible by ten, a pair of indices congruent
modulo p^s gives values that disagree even after clearing by M.
The prime p is either two or five. -/
private theorem bad_pair (M a c : ℕ) (hM : 0 < M) (hc : ¬ 10 ∣ c) :
    ∃ u < 10^(4*(M+2)), ∃ v < 10^(4*(M+2)), ∃ m : ℕ,
      u ≡ v [MOD m] ∧ ¬ M * d (a + c*u) ≡ M * d (a + c*v) [MOD m] := by
  obtain ⟨p,r,prime,hr,small,pr,cop,step⟩ :
      ∃ p r : ℕ, p.Prime ∧ 0 < r ∧ r ≤ 5 ∧ p*r = 10 ∧ Nat.Coprime p r ∧ Nat.Coprime p c := by
    by_cases h : 2 ∣ c
    · have h5 : ¬ 5 ∣ c := by omega
      exact ⟨5,2,by decide,by decide,by decide,rfl,by decide,
        (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h5⟩
    · exact ⟨2,5,by decide,by decide,by decide,rfl,by decide,
        Nat.prime_two.coprime_iff_not_dvd.mpr h⟩
  let l := 3*(M+2)
  let h := M+1
  let s := l+h
  have eq : s+1 = 4*(M+2) := by dsimp [s,l,h]; omega
  have len : r^(s+1) ≤ 10^l := by
    rw [eq,show l = 3*(M+2) from rfl,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left small 4).trans (by decide)) _
  obtain ⟨x,hx,xe⟩ := sevens h
  obtain ⟨b,hb,ab⟩ := hit (pow_pos hr (s+1)) (Nat.coprime_one_right _) (10^l*x) a
  rw [one_mul,add_comm (10^l*x) b] at ab
  have low := hb.trans_le len
  obtain ⟨w,hw,xb⟩ := block l b low
  have find := form_digit prime.pos hr pr cop step (show s = l+h from rfl) low hx xb xe ab.symm
  obtain ⟨u,hu,cu,z,zu⟩ := find 0 (by decide) (by decide) (dvd_zero _)
  obtain ⟨v,hv,cv,y,yv⟩ := find r (by omega) (by omega) (dvd_refl _)
  rw [← eq]
  refine ⟨u,hu,v,hv,p^s,?_,?_⟩
  · have hcv := Nat.ModEq.add_left_cancel' _ (cu.trans cv.symm)
    have div : p^s ∣ 10^s := pow_dvd_pow_of_dvd ⟨r,pr.symm⟩ _
    exact Nat.ModEq.cancel_left_of_coprime (step.pow_left s) (hcv.of_dvd div)
  · rw [zu,yv]
    exact lose_digits prime pr cop (by dsimp [s,h]; omega) hM (d b) z y

open Polynomial

/-- There is a common length, depending only on the degree, beyond which
no arithmetic progression of decimal lipogram values agrees with a real
polynomial. A factor of ten in the step contributes only an affine change
of the values, so it can be removed before applying the congruence test. -/
theorem obstruction (D : ℕ) : ∃ L : ℕ, ∀ a q : ℕ, 0 < q → ∀ P : Polynomial ℝ,
    P.natDegree ≤ D → ¬ ∀ t : ℕ, t ≤ L → P.eval (t:ℝ) = (d (a+q*t) : ℝ) := by
  obtain ⟨M,hM,test⟩ := LipoInterp.uniform D
  let L := max D (10^(4*(M+2)))
  refine ⟨L,?_⟩
  intro a q
  induction q using Nat.strong_induction_on generalizing a with
  | h q ih =>
    intro hq P deg ev
    by_cases h : 10 ∣ q
    · obtain ⟨c,hc⟩ := h
      obtain ⟨w,_,step⟩ := block 1 (a%10) (Nat.mod_lt _ (by decide : 0 < 10))
      rw [pow_one] at step
      let Q := (P-C (d (a%10) : ℝ)) * C ((10 : ℝ)^w)⁻¹
      have degQ : Q.natDegree ≤ D := by
        apply natDegree_mul_le.trans
        rw [natDegree_C,add_zero]
        exact (natDegree_sub_le _ _).trans (by simpa using deg)
      apply ih c (by omega) (a/10) (by omega) Q degQ
      intro t ht
      have split : a + q*t = a%10 + 10*(a/10+c*t) := by
        rw [mul_add,← add_assoc, Nat.mod_add_div,hc,mul_assoc]
      simp only [Q,eval_mul,eval_sub,eval_C,ev t ht,split,step,Nat.cast_add,Nat.cast_mul,
        Nat.cast_pow,Nat.cast_ofNat,add_sub_cancel_left]
      field_simp
    · obtain ⟨u,hu,v,hv,m,cong,ne⟩ := bad_pair M a q hM h
      exact ne (test P (fun t => d (a+q*t)) L deg (le_max_left _ _) ev u v
        (hu.le.trans (le_max_right _ _)) (hv.le.trans (le_max_right _ _)) m cong)

end LipoDigit

theorem Lipo.recurrence : Lipo.PolyReturn := LipoRec.poly_return LipoRec.monomial

theorem Lipo.delete_seven : ¬ OMA.S_mo_515601.InG (fun n => (OMA.S_mo_515601.d n : ℝ)) := by
  intro h
  obtain ⟨D,supply⟩ := Lipo.progressions Lipo.recurrence h
    (fun n => ⟨(OMA.S_mo_515601.d n : ℤ), by simp⟩)
  obtain ⟨L,impossible⟩ := LipoDigit.obstruction D
  obtain ⟨a,q,pq,P,deg,eq⟩ := supply L
  exact impossible a q pq P deg eq

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_515601.main) :=
  Lipo.delete_seven
