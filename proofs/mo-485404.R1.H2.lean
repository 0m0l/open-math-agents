import OMAReductions.R_mo_485404_R1
import Mathlib

section Mo485404H2

open OMA.S_mo_485404

private noncomputable def cTerm (m k : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ k * (z / 2) ^ (2 * k + m) / ((k.factorial : ℂ) * (k + m).factorial)

private noncomputable def iTerm (m k : ℕ) (y : ℝ) : ℝ :=
  (y / 2) ^ (2 * k + m) / ((k.factorial : ℝ) * (k + m).factorial)

private noncomputable def modI (m : ℕ) (y : ℝ) : ℝ :=
  ∑' k : ℕ, iTerm m k y

private noncomputable def maj (m : ℕ) (R : ℝ) (k : ℕ) : ℝ :=
  R ^ (2 * k + m) / k.factorial

private lemma summMaj (m : ℕ) (R : ℝ) : Summable (maj m R) := by
  unfold maj
  simpa [pow_add, pow_mul, div_mul_eq_mul_div] using
    (Real.summable_pow_div_factorial (R ^ 2)).mul_right (R ^ m)

private lemma sumI (m : ℕ) (y : ℝ) : Summable (fun k => iTerm m k y) := by
  refine Summable.of_norm_bounded (summMaj m |y|) fun k => ?_
  have hd : (1 : ℝ) ≤ (k + m).factorial := by exact_mod_cast Nat.factorial_pos (k + m)
  have hy : |y / 2| ≤ |y| := by rw [abs_div, abs_two]; linarith [abs_nonneg y]
  rw [iTerm, maj, Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k.factorial : ℝ) * (k + m).factorial)]
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hy _)
    (by positivity) (le_mul_of_one_le_right (by positivity) hd)

private lemma modI_nonneg (m : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ modI m y :=
  tsum_nonneg fun k => by unfold iTerm; positivity

private lemma termImag (m k : ℕ) (y : ℝ) :
    cTerm m k ((y : ℂ) * Complex.I) = Complex.I ^ m * (iTerm m k y : ℂ) := by
  simp only [cTerm, iTerm]; push_cast
  rw [show (y : ℂ) * Complex.I / 2 = (y / 2) * Complex.I by ring, mul_pow,
    pow_add Complex.I, pow_mul Complex.I, Complex.I_sq]
  rw [show (-1 : ℂ) ^ k * ((y / 2) ^ (2 * k + m) * ((-1) ^ k * Complex.I ^ m)) =
    ((-1 : ℂ) * (-1)) ^ k * ((y / 2) ^ (2 * k + m) * Complex.I ^ m) by rw [mul_pow]; ring]
  norm_num; ring

private lemma natImag (m : ℕ) (y : ℝ) :
    besselJNat m ((y : ℂ) * Complex.I) = Complex.I ^ m * (modI m y : ℂ) := by
  change (∑' k, cTerm m k ((y : ℂ) * Complex.I)) = _
  simp only [termImag, modI, Complex.ofReal_tsum, tsum_mul_left]

private lemma norm_bessel1_imag {y : ℝ} (hy : 0 ≤ y) :
    ‖besselJNat 1 ((y : ℂ) * Complex.I)‖ = modI 1 y := by
  rw [natImag, pow_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (modI_nonneg 1 hy)]

private lemma norm_bessel02_imag {y : ℝ} (hy : 0 ≤ y) :
    ‖(besselJNat 0 ((y : ℂ) * Complex.I) - besselJNat 2 ((y : ℂ) * Complex.I)) / 2‖ =
      (modI 0 y + modI 2 y) / 2 := by
  have h02 : 0 ≤ (modI 0 y + modI 2 y) / 2 := by
    linarith [modI_nonneg 0 hy, modI_nonneg 2 hy]
  have heq : (besselJNat 0 ((y : ℂ) * Complex.I) - besselJNat 2 ((y : ℂ) * Complex.I)) / 2 =
      (((modI 0 y + modI 2 y) / 2 : ℝ) : ℂ) := by
    rw [natImag 0 y, natImag 2 y, pow_zero, Complex.I_sq]
    push_cast; ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h02]

private noncomputable def prodC (m₁ m₂ n : ℕ) : ℝ :=
  ((2 * n + m₁ + m₂).factorial : ℝ) /
    ((n.factorial : ℝ) * (n + m₁ + m₂).factorial * (n + m₁).factorial * (n + m₂).factorial)

private lemma choose_le_two_pow : ∀ n k : ℕ, n.choose k ≤ 2 ^ n
  | 0, 0 => by simp
  | 0, k + 1 => by simp
  | n + 1, 0 => by simp [Nat.one_le_two_pow]
  | n + 1, k + 1 => by
    rw [Nat.choose_succ_succ, pow_succ]
    linarith [choose_le_two_pow n k, choose_le_two_pow n (k + 1)]

private lemma prodC_eq_choose (m₁ m₂ n : ℕ) :
    prodC m₁ m₂ n =
      ((2 * n + m₁ + m₂).choose n : ℝ) / (((n + m₁).factorial : ℝ) * (n + m₂).factorial) := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n + m₁ + m₂) (k := n) (by omega)
  rw [show 2 * n + m₁ + m₂ - n = n + m₁ + m₂ by omega] at h
  have hr : ((2 * n + m₁ + m₂).choose n : ℝ) * n.factorial * (n + m₁ + m₂).factorial =
      (2 * n + m₁ + m₂).factorial := by exact_mod_cast h
  unfold prodC
  rw [← hr]
  field_simp [Nat.factorial_ne_zero]

private lemma sumProdC (m₁ m₂ : ℕ) (y : ℝ) :
    Summable (fun n => prodC m₁ m₂ n * (y / 2) ^ (2 * n + m₁ + m₂)) := by
  refine Summable.of_norm_bounded (summMaj (m₁ + m₂) |y|) fun n => ?_
  rw [prodC_eq_choose, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_div, abs_two,
    abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + m₁).factorial : ℝ) * (n + m₂).factorial)]
  have hc : ((2 * n + m₁ + m₂).choose n : ℝ) ≤ 2 ^ (2 * n + m₁ + m₂) := by
    exact_mod_cast choose_le_two_pow (2 * n + m₁ + m₂) n
  have hf1 : (n.factorial : ℝ) ≤ (n + m₁).factorial := by
    exact_mod_cast Nat.factorial_le (by omega : n ≤ n + m₁)
  have hf2 : (1 : ℝ) ≤ (n + m₂).factorial := by
    exact_mod_cast Nat.factorial_pos (n + m₂)
  have hden : (n.factorial : ℝ) ≤ ((n + m₁).factorial : ℝ) * (n + m₂).factorial :=
    hf1.trans (le_mul_of_one_le_right (by positivity) hf2)
  calc
    ((2 * n + m₁ + m₂).choose n : ℝ) / (((n + m₁).factorial : ℝ) * (n + m₂).factorial) *
        (|y| / 2) ^ (2 * n + m₁ + m₂)
      ≤ (2 : ℝ) ^ (2 * n + m₁ + m₂) / n.factorial * (|y| / 2) ^ (2 * n + m₁ + m₂) := by
        gcongr
    _ = maj (m₁ + m₂) |y| n := by
        unfold maj
        rw [div_mul_eq_mul_div, ← mul_pow]
        congr 1
        ring

private lemma antidiag_iTerm_sum (m₁ m₂ n : ℕ) (y : ℝ) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, iTerm m₁ ij.1 y * iTerm m₂ ij.2 y) =
      prodC m₁ m₂ n * (y / 2) ^ (2 * n + m₁ + m₂) := by
  have hterm : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      iTerm m₁ ij.1 y * iTerm m₂ ij.2 y =
        (((n + m₂).choose ij.1 * (n + m₁).choose ij.2 : ℕ) : ℝ) *
          ((y / 2) ^ (2 * n + m₁ + m₂) / (((n + m₁).factorial : ℝ) * (n + m₂).factorial)) := by
    intro ij hij
    have hij' : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have h1 := Nat.choose_mul_factorial_mul_factorial (n := n + m₂) (k := ij.1) (by omega)
    rw [show n + m₂ - ij.1 = ij.2 + m₂ by omega] at h1
    have h2 := Nat.choose_mul_factorial_mul_factorial (n := n + m₁) (k := ij.2) (by omega)
    rw [show n + m₁ - ij.2 = ij.1 + m₁ by omega] at h2
    have hr1 : ((n + m₂).choose ij.1 : ℝ) * ij.1.factorial * (ij.2 + m₂).factorial =
        (n + m₂).factorial := by exact_mod_cast h1
    have hr2 : ((n + m₁).choose ij.2 : ℝ) * ij.2.factorial * (ij.1 + m₁).factorial =
        (n + m₁).factorial := by exact_mod_cast h2
    unfold iTerm
    rw [div_mul_div_comm, ← pow_add,
      show 2 * ij.1 + m₁ + (2 * ij.2 + m₂) = 2 * n + m₁ + m₂ by omega]
    push_cast
    field_simp [Nat.factorial_ne_zero]
    rw [← hr1, ← hr2]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum,
    ← Nat.add_choose_eq (n + m₂) (n + m₁) n,
    show n + m₂ + (n + m₁) = 2 * n + m₁ + m₂ by omega, prodC_eq_choose]
  ring

private lemma modI_mul (m₁ m₂ : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    modI m₁ y * modI m₂ y = ∑' n : ℕ, prodC m₁ m₂ n * (y / 2) ^ (2 * n + m₁ + m₂) := by
  have h1 := sumI m₁ y
  have h2 := sumI m₂ y
  have h12 : Summable (fun x : ℕ × ℕ => iTerm m₁ x.1 y * iTerm m₂ x.2 y) :=
    Summable.mul_of_nonneg h1 h2 (fun k => by unfold iTerm; positivity)
      (fun k => by unfold iTerm; positivity)
  unfold modI
  rw [h1.tsum_mul_tsum_eq_tsum_sum_antidiagonal h2 h12]
  congr 1
  ext n
  exact antidiag_iTerm_sum m₁ m₂ n y

private noncomputable def c22 : ℕ → ℝ
  | 0 => 0
  | r + 1 => prodC 2 2 r

private lemma coeff_turan_le (m : ℕ) :
    (prodC 0 0 (m + 1) + 2 * prodC 0 2 m + c22 m) / 4 ≤ prodC 1 1 m := by
  cases m with
  | zero =>
    norm_num [prodC, c22, Nat.factorial]
  | succ r =>
    dsimp [c22]
    let G : ℝ := ((2 * r + 4).factorial : ℝ) / (((r + 2).factorial : ℝ) ^ 4)
    have hG0 : 0 ≤ G := by dsimp [G]; positivity
    have h00 : prodC 0 0 (r + 2) = G := by
      unfold prodC G
      rw [show 2 * (r + 2) + 0 + 0 = 2 * r + 4 by omega]
      simp only [Nat.add_zero]
      ring
    have h02 : prodC 0 2 (r + 1) = G * (((r : ℝ) + 2) ^ 2 / ((r : ℝ) + 3) ^ 2) := by
      unfold prodC G
      rw [show 2 * (r + 1) + 0 + 2 = 2 * r + 4 by omega]
      simp only [Nat.add_zero]
      rw [show r + 1 + 2 = (r + 2) + 1 by omega, Nat.factorial_succ (r + 2),
        show r + 2 = (r + 1) + 1 by omega, Nat.factorial_succ (r + 1)]
      push_cast
      field_simp [Nat.factorial_ne_zero]
      ring
    have h22 : prodC 2 2 r = G * (((r : ℝ) + 1) * ((r : ℝ) + 2) / (((r : ℝ) + 3) * ((r : ℝ) + 4))) := by
      unfold prodC G
      rw [show 2 * r + 2 + 2 = 2 * r + 4 by omega,
        show r + 2 + 2 = (r + 2) + 2 by omega,
        Nat.factorial_succ ((r + 2) + 1), Nat.factorial_succ (r + 2),
        Nat.factorial_succ (r + 1), Nat.factorial_succ r]
      push_cast
      field_simp [Nat.factorial_ne_zero]
      ring
    have h11 : prodC 1 1 (r + 1) = G * (((r : ℝ) + 2) / ((r : ℝ) + 3)) := by
      unfold prodC G
      rw [show 2 * (r + 1) + 1 + 1 = 2 * r + 4 by omega,
        show r + 1 + 1 + 1 = (r + 2) + 1 by omega,
        show r + 1 + 1 = r + 2 by omega,
        Nat.factorial_succ (r + 2),
        show r + 2 = (r + 1) + 1 by omega, Nat.factorial_succ (r + 1)]
      push_cast
      field_simp [Nat.factorial_ne_zero]
      ring
    rw [h00, h02, h22, h11]
    have hrat :
        (1 + 2 * (((r : ℝ) + 2) ^ 2 / ((r : ℝ) + 3) ^ 2) +
            ((r : ℝ) + 1) * ((r : ℝ) + 2) / (((r : ℝ) + 3) * ((r : ℝ) + 4))) / 4 ≤
          ((r : ℝ) + 2) / ((r : ℝ) + 3) := by
      have hr3 : (0 : ℝ) < (r : ℝ) + 3 := by positivity
      have hr4 : (0 : ℝ) < (r : ℝ) + 4 := by positivity
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hr3]
      field_simp [hr3.ne', hr4.ne']
      nlinarith [Nat.cast_nonneg (α := ℝ) r, sq_nonneg (r : ℝ)]
    calc
      (G + 2 * (G * (((r : ℝ) + 2) ^ 2 / ((r : ℝ) + 3) ^ 2)) +
          G * (((r : ℝ) + 1) * ((r : ℝ) + 2) / (((r : ℝ) + 3) * ((r : ℝ) + 4)))) / 4
        = G * ((1 + 2 * (((r : ℝ) + 2) ^ 2 / ((r : ℝ) + 3) ^ 2) +
            ((r : ℝ) + 1) * ((r : ℝ) + 2) / (((r : ℝ) + 3) * ((r : ℝ) + 4))) / 4) := by ring
      _ ≤ G * (((r : ℝ) + 2) / ((r : ℝ) + 3)) := mul_le_mul_of_nonneg_left hrat hG0

private lemma modI_avg_sq_le {y : ℝ} (hy : 0 ≤ y) :
    ((modI 0 y + modI 2 y) / 2) ^ 2 ≤ 1 / 4 + (modI 1 y) ^ 2 := by
  have hs00 : Summable (fun m => prodC 0 0 (m + 1) * (y / 2) ^ (2 * m + 2)) := by
    have h := (summable_nat_add_iff 1).2 (sumProdC 0 0 y)
    simpa [show ∀ m, 2 * (m + 1) + 0 + 0 = 2 * m + 2 by omega] using h
  have hs02 : Summable (fun m => prodC 0 2 m * (y / 2) ^ (2 * m + 2)) := by
    simpa [show ∀ m, 2 * m + 0 + 2 = 2 * m + 2 by omega] using sumProdC 0 2 y
  have hs22_tail : Summable (fun r => prodC 2 2 r * (y / 2) ^ (2 * r + 4)) := by
    simpa [show ∀ r, 2 * r + 2 + 2 = 2 * r + 4 by omega] using sumProdC 2 2 y
  let f22 : ℕ → ℝ := fun m => c22 m * (y / 2) ^ (2 * m + 2)
  have hf22_succ : (fun r => f22 (r + 1)) = fun r => prodC 2 2 r * (y / 2) ^ (2 * r + 4) := by
    ext r; dsimp [f22, c22]; rw [show 2 * (r + 1) + 2 = 2 * r + 4 by omega]
  have hs22 : Summable f22 := (summable_nat_add_iff 1).1 (hf22_succ ▸ hs22_tail)
  have hs11 : Summable (fun m => prodC 1 1 m * (y / 2) ^ (2 * m + 2)) := by
    simpa [show ∀ m, 2 * m + 1 + 1 = 2 * m + 2 by omega] using sumProdC 1 1 y
  have eq00 : (modI 0 y) ^ 2 = 1 + ∑' m : ℕ, prodC 0 0 (m + 1) * (y / 2) ^ (2 * m + 2) := by
    rw [sq, modI_mul 0 0 hy, (sumProdC 0 0 y).tsum_eq_zero_add]
    have h0 : prodC 0 0 0 * (y / 2) ^ (2 * 0 + 0 + 0) = 1 := by norm_num [prodC, Nat.factorial]
    rw [h0]; rfl
  have eq02 : modI 0 y * modI 2 y = ∑' m : ℕ, prodC 0 2 m * (y / 2) ^ (2 * m + 2) := by
    rw [modI_mul 0 2 hy]
  have eq22 : (modI 2 y) ^ 2 = ∑' m : ℕ, f22 m := by
    rw [hs22.tsum_eq_zero_add]
    have hz : f22 0 = 0 := by simp [f22, c22]
    rw [hz, zero_add, hf22_succ, sq, modI_mul 2 2 hy]
  have eq11 : (modI 1 y) ^ 2 = ∑' m : ℕ, prodC 1 1 m * (y / 2) ^ (2 * m + 2) := by
    rw [sq, modI_mul 1 1 hy]
  have hcomb : ((modI 0 y + modI 2 y) / 2) ^ 2 =
      1 / 4 + ∑' m : ℕ, ((prodC 0 0 (m + 1) + 2 * prodC 0 2 m + c22 m) / 4) * (y / 2) ^ (2 * m + 2) := by
    have hexp : ((modI 0 y + modI 2 y) / 2) ^ 2 =
        ((modI 0 y) ^ 2 + 2 * (modI 0 y * modI 2 y) + (modI 2 y) ^ 2) / 4 := by ring
    rw [hexp, eq00, eq02, eq22]
    have hsum1 := hs00.tsum_add (hs02.mul_left 2)
    have hsum2 := (hs00.add (hs02.mul_left 2)).tsum_add hs22
    rw [← tsum_mul_left, add_assoc (1 : ℝ), ← hsum1, add_assoc (1 : ℝ), ← hsum2]
    have hmul :
        (∑' m : ℕ, (prodC 0 0 (m + 1) * (y / 2) ^ (2 * m + 2) +
          2 * (prodC 0 2 m * (y / 2) ^ (2 * m + 2)) + f22 m)) / 4 =
        ∑' m : ℕ, ((prodC 0 0 (m + 1) + 2 * prodC 0 2 m + c22 m) / 4) * (y / 2) ^ (2 * m + 2) := by
      rw [div_eq_mul_inv, ← tsum_mul_right]
      congr 1; ext m; dsimp [f22]; ring
    linarith [hmul]
  rw [hcomb, eq11]
  have hsum_lhs : Summable (fun m =>
      ((prodC 0 0 (m + 1) + 2 * prodC 0 2 m + c22 m) / 4) * (y / 2) ^ (2 * m + 2)) :=
    (((hs00.add (hs02.mul_left 2)).add hs22).mul_right (1 / 4 : ℝ)).congr fun m => by
      dsimp [f22]; ring
  have htsum_le :
      (∑' m : ℕ, ((prodC 0 0 (m + 1) + 2 * prodC 0 2 m + c22 m) / 4) * (y / 2) ^ (2 * m + 2)) ≤
        ∑' m : ℕ, prodC 1 1 m * (y / 2) ^ (2 * m + 2) :=
    hsum_lhs.tsum_le_tsum
      (fun m => mul_le_mul_of_nonneg_right (coeff_turan_le m) (by positivity)) hs11
  linarith

private lemma sinh_tsum (x : ℝ) :
    Real.sinh x = ∑' n : ℕ, x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
  let fp : ℕ → ℝ := fun k => x ^ k / (k.factorial : ℝ)
  let fn : ℕ → ℝ := fun k => (-x) ^ k / (k.factorial : ℝ)
  have hsp : Summable fp := Real.summable_pow_div_factorial x
  have hsn : Summable fn := Real.summable_pow_div_factorial (-x)
  have hspe : Summable (fun n => fp (2 * n)) := hsp.comp_injective fun _ _ h => by omega
  have hspo : Summable (fun n => fp (2 * n + 1)) := hsp.comp_injective fun _ _ h => by omega
  have hsne : Summable (fun n => fn (2 * n)) := hsn.comp_injective fun _ _ h => by omega
  have hsno : Summable (fun n => fn (2 * n + 1)) := hsn.comp_injective fun _ _ h => by omega
  have hexp1 : Real.exp x = ∑' k, fp k := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hexp2 : Real.exp (-x) = ∑' k, fn k := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have heven : (fun n => fn (2 * n)) = fun n => fp (2 * n) := by
    ext n; dsimp [fn, fp]; rw [pow_mul, neg_sq, ← pow_mul]
  have hodd : (fun n => fn (2 * n + 1)) = fun n => -fp (2 * n + 1) := by
    ext n; dsimp [fn, fp]; rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
  rw [Real.sinh_eq, hexp1, hexp2, ← tsum_even_add_odd hspe hspo, ← tsum_even_add_odd hsne hsno,
    heven, hodd, tsum_neg]
  dsimp [fp]
  linarith

private lemma wallis_coeff_le (m : ℕ) :
    Real.pi * prodC 1 1 m / (2 : ℝ) ^ (2 * m + 2) ≤
      (2 : ℝ) ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ) := by
  let k : ℕ := m + 1
  have hw := Real.Wallis.le_W k
  rw [Real.Wallis.W_eq_factorial_ratio k] at hw
  have hk2 : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
  have hk1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hfk : (0 : ℝ) < ((2 * k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * k)
  have hfk4 : (0 : ℝ) < (k.factorial : ℝ) ^ 4 := by positivity
  have hdenW : (0 : ℝ) < ((2 * k).factorial : ℝ) ^ 2 * (2 * (k : ℝ) + 1) := by positivity
  have hw' :
      Real.pi * (2 * (k : ℝ) + 1) ^ 2 * ((2 * k).factorial : ℝ) ^ 2 ≤
        (4 * (k : ℝ) + 4) * (2 : ℝ) ^ (4 * k) * (k.factorial : ℝ) ^ 4 := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by linarith : (0 : ℝ) < (2 * (k : ℝ) + 2) * 2) hdenW] at hw
    nlinarith
  have hstep :
      Real.pi * (2 * (k : ℝ)) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) ^ 2 ≤
        (4 * (k : ℝ) + 4) * (2 : ℝ) ^ (4 * k) * (k.factorial : ℝ) ^ 4 := by
    refine le_trans ?_ hw'
    have hle : 2 * (k : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith
    have hnonneg : 0 ≤ Real.pi * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) ^ 2 := by positivity
    nlinarith
  have hc11 : prodC 1 1 m =
      ((2 * k).factorial : ℝ) * (k : ℝ) / ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1)) := by
    unfold prodC
    dsimp [k]
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
      show m + 1 + 1 = (m + 1) + 1 by omega,
      Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    push_cast
    field_simp [Nat.factorial_ne_zero]
  have hf2k1 : ((2 * m + 3).factorial : ℝ) = (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
    rw [show 2 * m + 3 = 2 * k + 1 by dsimp [k]; omega, Nat.factorial_succ]
    push_cast; ring
  have hp1 : (2 : ℝ) ^ (2 * m + 2) = (2 : ℝ) ^ (2 * k) := by
    rw [show 2 * m + 2 = 2 * k by dsimp [k]; omega]
  have hp2 : (2 : ℝ) ^ (2 * m + 3) = 2 * (2 : ℝ) ^ (2 * k) := by
    rw [show 2 * m + 3 = 2 * k + 1 by dsimp [k]; omega, pow_succ]; ring
  have hp4 : (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ (4 * k) := by
    rw [← pow_add, show 2 * k + 2 * k = 4 * k by omega]
  rw [hc11, hf2k1, hp1, hp2]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    Real.pi * (((2 * k).factorial : ℝ) * (k : ℝ)) *
        ((2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ))
      = (Real.pi * (2 * (k : ℝ)) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) ^ 2) / 2 := by
        ring
    _ ≤ ((4 * (k : ℝ) + 4) * (2 : ℝ) ^ (4 * k) * (k.factorial : ℝ) ^ 4) / 2 := by
        linarith [hstep]
    _ = 2 * (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * k) *
        ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1)) := by
        rw [← hp4]; ring

private lemma pi_mul_modI1_sq_le {y : ℝ} (hy : 0 ≤ y) :
    Real.pi * y * (modI 1 y) ^ 2 ≤ Real.sinh (2 * y) - 2 * y := by
  have hs_sinh : Summable (fun n : ℕ => (2 * y) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) := by
    have h := Real.summable_pow_div_factorial (2 * y)
    exact h.comp_injective fun _ _ h' => by omega
  have hsinh_split : Real.sinh (2 * y) - 2 * y =
      ∑' m : ℕ, (2 * y) ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ) := by
    rw [sinh_tsum (2 * y), hs_sinh.tsum_eq_zero_add]
    have h0 : (2 * y) ^ (2 * 0 + 1) / ((2 * 0 + 1).factorial : ℝ) = 2 * y := by
      norm_num [Nat.factorial]
    rw [h0, add_sub_cancel_left]
    rfl
  have hs11 : Summable (fun m : ℕ => prodC 1 1 m * (y / 2) ^ (2 * m + 2)) := by
    simpa using sumProdC 1 1 y
  have hlhs : Real.pi * y * (modI 1 y) ^ 2 =
      ∑' m : ℕ, (Real.pi * prodC 1 1 m / (2 : ℝ) ^ (2 * m + 2)) * y ^ (2 * m + 3) := by
    rw [sq, modI_mul 1 1 hy, ← tsum_mul_left]
    congr 1; ext m
    change Real.pi * y * (prodC 1 1 m * (y / 2) ^ (2 * m + 2)) = _
    rw [div_pow, pow_succ y (2 * m + 2)]
    ring
  rw [hlhs, hsinh_split]
  have hsl : Summable (fun m : ℕ =>
      (Real.pi * prodC 1 1 m / (2 : ℝ) ^ (2 * m + 2)) * y ^ (2 * m + 3)) :=
    (hs11.mul_left (Real.pi * y)).congr fun m => by
      rw [div_pow, pow_succ y (2 * m + 2)]; ring
  have hsr : Summable (fun m : ℕ => (2 * y) ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ)) :=
    (summable_nat_add_iff 1).2 hs_sinh
  refine hsl.tsum_le_tsum (fun m => ?_) hsr
  calc
    (Real.pi * prodC 1 1 m / (2 : ℝ) ^ (2 * m + 2)) * y ^ (2 * m + 3)
      ≤ ((2 : ℝ) ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ)) * y ^ (2 * m + 3) :=
        mul_le_mul_of_nonneg_right (wallis_coeff_le m) (by positivity)
    _ = (2 * y) ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ) := by
        rw [mul_pow, div_mul_eq_mul_div]

private lemma sinh_sub_one_mul_cosh_le {t : ℝ} (ht : 0 ≤ t) :
    (Real.sinh t - 1) * Real.cosh t ≤ (Real.sinh t) ^ 2 := by
  rw [Real.sinh_eq, Real.cosh_eq]
  have hprod : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have hem0 : 0 ≤ Real.exp (-t) := (Real.exp_pos (-t)).le
  nlinarith [sq_nonneg (Real.exp (-t))]

end Mo485404H2

theorem OMA.solution : OMA.R_mo_485404_R1.H2 := by
  intro y hy
  have hy0 : 0 ≤ y := by linarith
  dsimp only []
  rw [norm_bessel1_imag hy0, norm_bessel02_imag hy0]
  have h1 : Real.pi * y * (modI 1 y) ^ 2 ≤ Real.sinh (2 * y) - 1 := by
    linarith [pi_mul_modI1_sq_le hy0]
  have h2 : Real.pi * y * ((modI 0 y + modI 2 y) / 2) ^ 2 ≤ Real.sinh (2 * y) - 1 := by
    have hmul : Real.pi * y * ((modI 0 y + modI 2 y) / 2) ^ 2 ≤
        Real.pi * y * (1 / 4 + (modI 1 y) ^ 2) :=
      mul_le_mul_of_nonneg_left (modI_avg_sq_le hy0) (by positivity)
    have hpi : Real.pi / 4 ≤ 1 := by linarith [Real.pi_lt_four]
    nlinarith [pi_mul_modI1_sq_le hy0]
  have hmax :
      Real.pi * y * (max (modI 1 y) ((modI 0 y + modI 2 y) / 2)) ^ 2 ≤
        Real.sinh (2 * y) - 1 := by
    rcases max_choice (modI 1 y) ((modI 0 y + modI 2 y) / 2) with h | h <;> rw [h]
    · exact h1
    · exact h2
  have hcosh : 0 ≤ Real.cosh (2 * y) := (Real.cosh_pos (2 * y)).le
  exact (mul_le_mul_of_nonneg_right hmax hcosh).trans
    (sinh_sub_one_mul_cosh_le (by linarith))
