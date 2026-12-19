import OMAStatements.S_mse_1463216
import Mathlib.Tactic

-- Problem: mse-1463216 (statement written in this run, statements/mse-1463216.lean)
-- Credit: @julianibarz

open OMA.S_mse_1463216

namespace CardDrawingBounds

private def total (r b : ℕ) : ℝ := (r : ℝ) + (b : ℝ)
private def excess (r b : ℕ) : ℝ := (b : ℝ) - (r : ℝ)

private noncomputable def average (s d x y : ℝ) : ℝ :=
  ((s - d) * x + (s + d) * y) / (2 * s)

private lemma average_mono {s d x y x' y' : ℝ} (hs : 0 < s)
    (hm : d ≤ s) (hp : -s ≤ d) (hx : x ≤ x') (hy : y ≤ y') :
    average s d x y ≤ average s d x' y' := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left hx (by linarith))
    (mul_le_mul_of_nonneg_left hy (by linarith))

private lemma average_add {s d x y : ℝ} (hs : 0 < s) (c : ℝ) :
    average s d (c + x) (c + y) = c + average s d x y := by
  unfold average
  field_simp
  ring

private lemma total_nonneg (r b : ℕ) : 0 ≤ total r b := by
  unfold total
  positivity

private lemma excess_le_total (r b : ℕ) : excess r b ≤ total r b := by
  unfold excess total
  linarith [Nat.cast_nonneg (α := ℝ) r]

private lemma neg_total_le_excess (r b : ℕ) : -total r b ≤ excess r b := by
  unfold excess total
  linarith [Nat.cast_nonneg (α := ℝ) b]

private lemma total_red (r b : ℕ) :
    total r (b + 1) = total (r + 1) (b + 1) - 1 := by
  simp [total, Nat.cast_succ]
  ring

private lemma total_black (r b : ℕ) :
    total (r + 1) b = total (r + 1) (b + 1) - 1 := by
  simp [total, Nat.cast_succ]
  ring

private lemma excess_red (r b : ℕ) :
    excess r (b + 1) = excess (r + 1) (b + 1) + 1 := by
  simp [excess, Nat.cast_succ]
  ring

private lemma excess_black (r b : ℕ) :
    excess (r + 1) b = excess (r + 1) (b + 1) - 1 := by
  simp [excess, Nat.cast_succ]
  ring

private lemma f_zero_red (Δ : ℤ) (b : ℕ) : fDelta Δ 0 b = (b : ℝ) + Δ := by
  induction b with
  | zero => rw [fDelta]; simp
  | succ b ih =>
    rw [fDelta, ih, max_eq_left]
    · push_cast
      rfl
    · linarith

private lemma f_zero_black (Δ : ℤ) (r : ℕ) : fDelta Δ r 0 = (Δ : ℝ) := by
  induction r with
  | zero => rw [fDelta]
  | succ r ih =>
    rw [fDelta, ih, max_eq_right]
    linarith [Nat.cast_nonneg (α := ℝ) r]

private lemma f_step (Δ : ℤ) (r b : ℕ) :
    fDelta Δ (r + 1) (b + 1) =
      max (excess (r + 1) (b + 1) + Δ)
        (average (total (r + 1) (b + 1)) (excess (r + 1) (b + 1))
          (fDelta Δ r (b + 1)) (fDelta Δ (r + 1) b)) := by
  rw [fDelta]
  unfold excess total average
  push_cast
  congr 1
  have h : (0 : ℝ) < (r + 1) + (b + 1) := by positivity
  field_simp
  ring

private lemma f_ge_excess (Δ : ℤ) (r b : ℕ) :
    excess r b + Δ ≤ fDelta Δ r b := by
  cases r with
  | zero => simp [f_zero_red, excess]
  | succ r =>
    cases b with
    | zero =>
      rw [f_zero_black]
      simp [excess]
      linarith [Nat.cast_nonneg (α := ℝ) r]
    | succ b => rw [f_step]; exact le_max_left _ _

private lemma f_ge_delta (Δ : ℤ) (r b : ℕ) : (Δ : ℝ) ≤ fDelta Δ r b := by
  induction h : r + b using Nat.strong_induction_on generalizing r b with
  | h n ih =>
    cases r with
    | zero =>
      rw [f_zero_red]
      linarith [Nat.cast_nonneg (α := ℝ) b]
    | succ r =>
      cases b with
      | zero => rw [f_zero_black]
      | succ b =>
        rw [f_step]
        apply le_max_of_le_right
        have hs : 0 < total (r + 1) (b + 1) := by unfold total; push_cast; positivity
        have hc : average (total (r + 1) (b + 1)) (excess (r + 1) (b + 1)) Δ Δ = Δ := by
          simpa [average] using
            (average_add (d := excess (r + 1) (b + 1)) (x := 0) (y := 0) hs Δ)
        rw [← hc]
        exact average_mono hs (excess_le_total _ _) (neg_total_le_excess _ _)
          (ih (r + (b + 1)) (by omega) r (b + 1) rfl)
          (ih (r + 1 + b) (by omega) (r + 1) b rfl)

-- The weighted mean of the next squared bounds is at most the current squared bound.
private lemma sqrt_step {s d : ℝ} (hs : 1 ≤ s) (hm : d ≤ s) (hp : -s ≤ d) :
    average s d (Real.sqrt (s - 1 + (d + 1) ^ 2))
      (Real.sqrt (s - 1 + (d - 1) ^ 2)) ≤ Real.sqrt (s + d ^ 2) := by
  let x := Real.sqrt (s - 1 + (d + 1) ^ 2)
  let y := Real.sqrt (s - 1 + (d - 1) ^ 2)
  let z := Real.sqrt (s + d ^ 2)
  have hx : x ^ 2 = s - 1 + (d + 1) ^ 2 := Real.sq_sqrt (by positivity)
  have hy : y ^ 2 = s - 1 + (d - 1) ^ 2 := Real.sq_sqrt (by positivity)
  have hz : z ^ 2 = s + d ^ 2 := Real.sq_sqrt (by positivity)
  have hzpos : 0 < z := Real.sqrt_pos.mpr (by positivity)
  have hxz : 2 * z * x ≤ x ^ 2 + z ^ 2 := by nlinarith only [sq_nonneg (x - z)]
  have hyz : 2 * z * y ≤ y ^ 2 + z ^ 2 := by nlinarith only [sq_nonneg (y - z)]
  change average s d x y ≤ z
  unfold average
  apply (div_le_iff₀ (show 0 < 2 * s by positivity)).2
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * z by positivity)).1
  calc
    2 * z * ((s - d) * x + (s + d) * y) = (s - d) * (2 * z * x) + (s + d) * (2 * z * y) := by ring
    _ ≤ (s - d) * (x ^ 2 + z ^ 2) + (s + d) * (y ^ 2 + z ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hxz (by linarith))
        (mul_le_mul_of_nonneg_left hyz (by linarith))
    _ = 2 * z * (z * (2 * s)) - 4 * d ^ 2 := by rw [hx, hy]; ring_nf; rw [hz]; ring
    _ ≤ _ := by nlinarith only [sq_nonneg d]

private lemma f_upper (Δ : ℤ) (r b : ℕ) :
    fDelta Δ r b ≤ Δ + Real.sqrt (total r b + excess r b ^ 2) := by
  induction h : r + b using Nat.strong_induction_on generalizing r b with
  | h n ih =>
    have hstop : excess r b ≤ Real.sqrt (total r b + excess r b ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      linarith [total_nonneg r b]
    cases r with
    | zero =>
      rw [f_zero_red]
      have he : excess 0 b = (b : ℝ) := by simp [excess]
      rw [he] at hstop ⊢
      linarith
    | succ r =>
      cases b with
      | zero => rw [f_zero_black]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
      | succ b =>
        rw [f_step]
        apply max_le
        · linarith
        · have hs : 1 ≤ total (r + 1) (b + 1) := by
            unfold total
            push_cast
            linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) b]
          have hspos : 0 < total (r + 1) (b + 1) := by linarith
          have hm := excess_le_total (r + 1) (b + 1)
          have hp := neg_total_le_excess (r + 1) (b + 1)
          have h₁ := ih (r + (b + 1)) (by omega) r (b + 1) rfl
          have h₂ := ih (r + 1 + b) (by omega) (r + 1) b rfl
          rw [total_red, excess_red] at h₁
          rw [total_black, excess_black] at h₂
          refine (average_mono hspos hm hp h₁ h₂).trans ?_
          rw [average_add hspos]
          exact add_le_add_right (sqrt_step hs hm hp) _

private noncomputable def potential (t s d : ℝ) : ℝ :=
  (t * d / 2 + (s - t ^ 2) / 64 + d ^ 2) / t

-- At the edge of the strip, stopping or drawing the entire deck dominates the potential.
private lemma potential_boundary {t s d : ℝ} (ht : 0 < t) (hd : |d| ≤ t / 4)
    (hs : s ≤ 3 * t ^ 2) (hstop : s ≤ t ^ 2 ∨ t / 8 ≤ |d|) :
    potential t s d ≤ (d + |d|) / 2 := by
  have hsq : d ^ 2 ≤ t * |d| / 4 := by
    rw [← sq_abs d]
    nlinarith only [mul_nonneg (abs_nonneg d) (sub_nonneg.mpr hd)]
  have htime : (s - t ^ 2) / 64 ≤ t * |d| / 4 := by
    rcases hstop with hbase | hout
    · linarith [mul_nonneg ht.le (abs_nonneg d)]
    · nlinarith only [hs, mul_nonneg ht.le (sub_nonneg.mpr hout)]
  unfold potential
  apply (div_le_iff₀ ht).2
  linarith

-- In the inner strip, the expected gain in the quadratic term pays for one draw.
private lemma potential_step {t s d : ℝ} (ht : 0 < t) (hs : t ^ 2 < s)
    (hd : |d| ≤ t / 8) (c : ℝ) :
    c + potential t s d ≤ average s d
      (c + potential t (s - 1) (d + 1)) (c + potential t (s - 1) (d - 1)) := by
  have hspos : 0 < s := (sq_nonneg t).trans_lt hs
  rw [average_add hspos]
  apply add_le_add_right
  unfold average
  apply (le_div_iff₀ (show 0 < 2 * s by positivity)).2
  have heq : (s - d) * potential t (s - 1) (d + 1) + (s + d) * potential t (s - 1) (d - 1) -
      potential t s d * (2 * s) = (2 / t) * (63 / 64 * s - 2 * d ^ 2 - t * d / 2) := by
    unfold potential
    field_simp
    ring
  rw [← sub_nonneg, heq]
  apply mul_nonneg (by positivity)
  have hsq : d ^ 2 ≤ (t / 8) ^ 2 := by
    rw [← sq_abs d]
    exact (sq_le_sq₀ (abs_nonneg d) (by positivity)).2 hd
  have htd := mul_le_mul_of_nonneg_left ((le_abs_self d).trans hd) ht.le
  nlinarith only [hs, hsq, htd, sq_nonneg t]

private lemma f_lower (Δ : ℤ) (t : ℝ) (ht : 8 ≤ t) (r b : ℕ)
    (hs : total r b ≤ 3 * t ^ 2) (hd : |excess r b| ≤ t / 4) :
    Δ + potential t (total r b) (excess r b) ≤ fDelta Δ r b := by
  have htpos : 0 < t := by linarith
  induction h : r + b using Nat.strong_induction_on generalizing r b with
  | h n ih =>
    by_cases hstop : total r b ≤ t ^ 2 ∨ t / 8 ≤ |excess r b|
    · have hbound := potential_boundary htpos hd hs hstop
      rcases le_total 0 (excess r b) with hnonneg | hnonpos
      · rw [abs_of_nonneg hnonneg] at hbound
        linarith [f_ge_excess Δ r b]
      · rw [abs_of_nonpos hnonpos] at hbound
        linarith [f_ge_delta Δ r b]
    push Not at hstop
    obtain ⟨hslo, hdlo⟩ := hstop
    have htsq : t / 8 ≤ t ^ 2 := by
      nlinarith only [mul_nonneg htpos.le (show 0 ≤ t - 1 by linarith)]
    have hr : r ≠ 0 := by
      rintro rfl
      simp [total] at hslo
      simp [excess, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b)] at hdlo
      linarith
    have hb : b ≠ 0 := by
      rintro rfl
      simp [total] at hslo
      simp [excess, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)] at hdlo
      linarith
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
    have hspos : 0 < total (r + 1) (b + 1) := (sq_nonneg t).trans_lt hslo
    have hm := excess_le_total (r + 1) (b + 1)
    have hp := neg_total_le_excess (r + 1) (b + 1)
    have hex₁ : |excess (r + 1) (b + 1) + 1| ≤ t / 4 := by
      have htri := abs_add_le (excess (r + 1) (b + 1)) (1 : ℝ)
      rw [abs_one] at htri
      linarith
    have hex₂ : |excess (r + 1) (b + 1) - 1| ≤ t / 4 := by
      have htri := abs_add_le (excess (r + 1) (b + 1)) (-1 : ℝ)
      rw [abs_neg, abs_one, ← sub_eq_add_neg] at htri
      linarith
    have h₁ := ih (r + (b + 1)) (by omega) r (b + 1)
      (by rw [total_red]; linarith) (by rwa [excess_red]) rfl
    have h₂ := ih (r + 1 + b) (by omega) (r + 1) b
      (by rw [total_black]; linarith) (by rwa [excess_black]) rfl
    rw [total_red, excess_red] at h₁
    rw [total_black, excess_black] at h₂
    rw [f_step]
    exact le_max_of_le_right ((potential_step htpos hslo hdlo.le Δ).trans
      (average_mono hspos hm hp h₁ h₂))

end CardDrawingBounds

open CardDrawingBounds in
theorem OMA.solution : type_of% @OMA.S_mse_1463216.main := by
  intro Δ
  let δ : ℝ := Δ
  obtain ⟨N, hN⟩ := exists_nat_gt ((256 * (|δ| + 1)) ^ 2)
  refine ⟨1 / 256, 3, by norm_num, by norm_num, N, ?_⟩
  intro n hn hnΔ
  let r := ((n : ℤ) + Δ).toNat
  let t := Real.sqrt (n : ℝ)
  have hri : (r : ℤ) = (n : ℤ) + Δ := Int.toNat_of_nonneg hnΔ
  have hr : (r : ℝ) = (n : ℝ) + δ := by
    change (r : ℝ) = (n : ℝ) + (Δ : ℝ)
    exact_mod_cast hri
  have hΔr : (r : ℤ) - (n : ℤ) = Δ := by omega
  change (1 / 256 : ℝ) * t ≤ gameValue r n ∧ gameValue r n ≤ 3 * t
  unfold gameValue
  rw [hΔr]
  have ht2 : t ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have htlarge : 256 * (|δ| + 1) ≤ t := Real.le_sqrt_of_sq_le (hN.le.trans hNn)
  have habs : |δ| ≤ t / 256 := by linarith
  have ht : 8 ≤ t := by linarith [abs_nonneg δ]
  have htpos : 0 < t := by linarith
  have htd : t ≤ t ^ 2 := by
    nlinarith only [mul_nonneg htpos.le (show 0 ≤ t - 1 by linarith)]
  have htotal : total r n = 2 * t ^ 2 + δ := by
    unfold total
    rw [hr, ht2]
    ring
  have hexcess : excess r n = -δ := by
    unfold excess
    rw [hr]
    ring
  have hs : total r n ≤ 3 * t ^ 2 := by
    rw [htotal]
    linarith [le_abs_self δ]
  have hd : |excess r n| ≤ t / 4 := by
    rw [hexcess, abs_neg]
    linarith
  constructor
  · refine le_trans ?_ (f_lower Δ t ht r n hs hd)
    rw [htotal, hexcess]
    change (1 / 256 : ℝ) * t ≤ δ + potential t (2 * t ^ 2 + δ) (-δ)
    have hdelta : -t / 256 ≤ δ := by linarith [neg_abs_le δ]
    unfold potential
    rw [← sub_le_iff_le_add']
    apply (le_div_iff₀ htpos).2
    have htdelta : -(t ^ 2) / 256 ≤ t * δ := by
      nlinarith only [mul_le_mul_of_nonneg_left hdelta htpos.le]
    have htime : t ^ 2 / 2 ≤ t ^ 2 + δ := by linarith
    nlinarith only [htdelta, htime, sq_nonneg δ, sq_nonneg t]
  · refine (f_upper Δ r n).trans ?_
    have hδsq : δ ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs δ]
      exact (sq_le_sq₀ (abs_nonneg δ) htpos.le).2 (by linarith)
    have hsqrt : Real.sqrt (total r n + excess r n ^ 2) ≤ 2 * t := by
      apply (Real.sqrt_le_left (by positivity)).2
      rw [hexcess]
      nlinarith only [hs, hδsq]
    change δ + _ ≤ _
    linarith only [hsqrt, le_abs_self δ, habs, htpos]
