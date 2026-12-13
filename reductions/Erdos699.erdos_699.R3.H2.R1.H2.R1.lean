import OMAReductions.R_Erdos699_erdos_699_R3_H2_R1

/-!
The difference D(n) = π(n) log n - θ(n) has a particularly simple increment.
The contribution of a new prime cancels, leaving π(n) log ((n+1)/n).
Starting at 2^16, the desired counting bound at n suffices to control this
increment by the increment of 1.2562 n / log n. This leaves 0.02 n / log n
for the one-sided error in θ. Below 2^16 we use only integer certificates.
-/

open Real Chebyshev

namespace OMA.R_Erdos699_erdos_699_R3_H2_R1_H2_R1

/-- A one-sided Chebyshev estimate at integer arguments. -/
def H1 : Prop := ∀ n : ℕ, 65536 ≤ n →
    theta n ≤ (n : ℝ) + 0.02 * (n / log n)

/-- Two integer bounds to start the induction on D. -/
def H2 : Prop := Nat.primeCounting 65536 ≤ 6542 ∧ 2 ^ 94000 ≤ primorial 65536

/-- Finite prime table. If k is the bit length of p^235 then 30k/10171
bounds log p from above. The inequality clears all denominators, using
1.2762 = 6381/5000. -/
def H3 : Prop := ∀ p : ℕ, p < 65536 → 8 ≤ p → p.Prime →
    let a := 30 * ((p ^ 235).log2 + 1)
    5000 * Nat.primeCounting p * a ^ 2 ≤ p * 10171 * (5000 * a + 6381 * 10171)

open Finset

private theorem start (base : H2) :
    (Nat.primeCounting 65536 : ℝ) * log 65536 ≤
      theta 65536 + 1.2562 * (65536 / log 65536) := by
  have pc : (Nat.primeCounting 65536 : ℝ) ≤ 6542 := by exact_mod_cast base.1
  have ht : 94000 * log 2 ≤ theta 65536 := by
    have hp : (2 : ℝ) ^ 94000 ≤ (primorial 65536 : ℝ) := by exact_mod_cast base.2
    have b := log_le_log (by positivity) hp
    rw [log_pow, Nat.cast_ofNat] at b
    rw [theta_eq_log_primorial, Nat.floor_ofNat]
    exact b
  have hl : log 65536 = 16 * log 2 := by
    rw [show (65536 : ℝ) = 2 ^ 16 by norm_num, log_pow, Nat.cast_ofNat]
  have l : 0 < log 65536 := log_pos (by norm_num)
  have h : (6542 : ℝ) * log 65536 - 94000 * log 2 ≤ 1.2562 * (65536 / log 65536) := by
    rw [← mul_div_assoc, le_div_iff₀ l, hl]
    nlinarith [sq_nonneg (log 2), log_two_gt_d9, log_two_lt_d9]
  linarith [mul_le_mul_of_nonneg_right pc l.le]

private theorem log_large {x : ℝ} (hx : 65536 ≤ x) : 11 ≤ log x := by
  have h : (2 : ℝ)^16 ≤ x := by norm_num; exact hx
  have b := log_le_log (by positivity) h
  rw [log_pow] at b
  norm_num at b
  linarith [log_two_gt_d9]

private theorem finish {x p : ℝ} (hx : 65536 ≤ x) (h : theta x ≤ x + 0.02 * (x / log x))
    (hp : p * log x ≤ theta x + 1.2562 * (x / log x)) :
    p ≤ x / log x * (1 + 1.2762 / log x) := by
  have hl : 0 < log x := by linarith [log_large hx]
  apply le_of_mul_le_mul_right _ hl
  calc
    _ ≤ x + 0.02 * (x / log x) + 1.2562 * (x / log x) := by linarith
    _ = _ := by field_simp; ring

-- Between consecutive integers the accumulated logarithmic deficit grows
-- by at most π(x) times the logarithmic increment.
private theorem advance {x y p : ℝ} (hx : 65536 ≤ x) (hxy : x ≤ y) (hy : y ≤ x + 1)
    (hb : p ≤ x / log x * (1 + 1.2762 / log x)) :
    p * (log y - log x) ≤ 1.2562 * (y / log y - x / log x) := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have lx := log_large hx
  have ly := log_large (hx.trans hxy)
  have u : 0 < log x := by linarith
  have v : 0 < log y := by linarith
  have d : log y - log x ≤ (y - x) / x := by
    rw [← log_div yp.ne' xp.ne', sub_div, div_self xp.ne']
    exact log_le_sub_one_of_pos (by positivity)
  have b : p ≤ x / log x * 1.12 := by
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : 1.2762 / log x ≤ 0.12 := (div_le_iff₀ u).2 (by linarith)
    linarith
  have c : y / log y * (log y - log x) ≤ 0.1 * (y - x) := by
    calc
      _ ≤ y / log y * ((y - x) / x) := mul_le_mul_of_nonneg_left d (by positivity)
      _ = (y / log y / x) * (y - x) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hxy)
        rw [div_le_iff₀ xp, div_le_iff₀ v]
        nlinarith
  have e : (y / log y - x / log x) * log x =
      y - x - y / log y * (log y - log x) := by field_simp; ring
  calc
    _ ≤ x / log x * 1.12 * ((y - x) / x) :=
      mul_le_mul b d (sub_nonneg.mpr (log_le_log xp hxy)) (by positivity)
    _ = 1.12 * (y - x) / log x := by field_simp
    _ ≤ _ := by rw [div_le_iff₀ u, mul_assoc, e]; linarith

private theorem deficit (h : H1) (base : H2) (n : ℕ) (hn : 65536 ≤ n) :
    (Nat.primeCounting n : ℝ) * log n ≤ theta n + 1.2562 * (n / log n) := by
  induction n, hn using Nat.le_induction with
  | base => exact_mod_cast start base
  | succ n hn ih =>
    have hx : (65536 : ℝ) ≤ n := by exact_mod_cast hn
    have inc := advance (y := ((n+1 : ℕ) : ℝ)) hx (by push_cast; linarith)
      (by push_cast; linarith) (finish hx (h n hn) ih)
    have aux : (Nat.primeCounting n : ℝ) * log (↑(n+1 : ℕ)) ≤
        theta n + 1.2562 * (↑(n+1 : ℕ) / log (↑(n+1 : ℕ))) := by linarith
    rw [← Nat.primesLE_card_eq_primeCounting, theta_eq_sum_primesLE_log] at aux ⊢
    rw [Nat.primesLE_succ]
    split
    · rw [card_insert_of_notMem (Nat.notMem_primesLE n),
        sum_insert (Nat.notMem_primesLE n), Nat.cast_add, Nat.cast_one]
      linarith
    · exact aux

-- Both x / log x and x / log² x increase beyond exp 2.
private theorem bound_mono {x y : ℝ} (hx : 8 ≤ x) (hxy : x ≤ y) :
    x / log x * (1 + 1.2762 / log x) ≤ y / log y * (1 + 1.2762 / log y) := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have lx : 0 < log x := log_pos (by linarith)
  have ly : 0 < log y := log_pos (by linarith)
  have e : exp 1 ≤ x := by linarith [exp_one_lt_three]
  have f : exp 2 ≤ x := by
    rw [← le_log_iff_exp_le xp]
    have h := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 3) (show (2 : ℝ) ^ 3 ≤ x by norm_num; exact hx)
    rw [log_pow, Nat.cast_ofNat] at h
    linarith [log_two_gt_d9]
  have a : log y / y ≤ log x / x :=
    log_div_self_antitoneOn e (e.trans hxy) hxy
  have b : log y / √y ≤ log x / √x :=
    log_div_sqrt_antitoneOn f (f.trans hxy) hxy
  have c := pow_le_pow_left₀ (by positivity) b 2
  rw [div_pow, div_pow, sq_sqrt xp.le, sq_sqrt yp.le] at c
  have u : x / log x ≤ y / log y := by
    rw [div_le_div_iff₀ lx ly]
    linarith [(div_le_div_iff₀ yp xp).mp a]
  have v : x / log x ^ 2 ≤ y / log y ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [(div_le_div_iff₀ yp xp).mp c]
  calc
    _ = x / log x + 1.2762 * (x / log x ^ 2) := by ring
    _ ≤ y / log y + 1.2762 * (y / log y ^ 2) := by gcongr
    _ = _ := by ring

-- Up to 8 there are at most four primes, and x / log x is at least exp 1.
private theorem small {x : ℝ} (hx : 1 < x) (h : x ≤ 8) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x / log x * (1 + 1.2762 / log x) := by
  have lp := log_pos hx
  have cnt : Nat.primeCounting ⌊x⌋₊ ≤ 4 :=
    (Nat.monotone_primeCounting (Nat.floor_le_of_le h)).trans (by decide)
  have a : 8 / 3 ≤ x / log x := by
    have b := log_le_sub_one_of_pos (show 0 < x / exp 1 by positivity)
    rw [log_div (by linarith) (exp_pos _).ne', log_exp] at b
    have c : log x ≤ x / exp 1 := by linarith
    rw [le_div_iff₀ lp]
    nlinarith [(le_div_iff₀ (exp_pos 1)).mp c, exp_one_gt_d9]
  have b : 1 / 2 ≤ 1.2762 / log x := by
    have c := log_le_log (by linarith : 0 < x) (show x ≤ 2 ^ 3 by norm_num; exact h)
    rw [log_pow, Nat.cast_ofNat] at c
    rw [le_div_iff₀ lp]
    linarith [log_two_lt_d9]
  calc
    _ ≤ (4 : ℝ) := by exact_mod_cast cnt
    _ = 8 / 3 * (1 + 1 / 2) := by norm_num
    _ ≤ _ := by gcongr

private theorem at_prime (table : H3) {p : ℕ} (hp : 8 ≤ p) (hu : p < 65536)
    (pr : p.Prime) :
    (Nat.primeCounting p : ℝ) ≤ p / log p * (1 + 1.2762 / log p) := by
  let k := (p ^ 235).log2 + 1
  let a := 30 * k
  have xp : 0 < (p : ℝ) := by exact_mod_cast pr.pos
  have lp : 0 < log p := log_pos (by exact_mod_cast pr.one_lt)
  have hl : log p ≤ (a : ℝ) / 10171 := by
    have h : (p : ℝ) ^ 235 < 2 ^ k := by
      exact_mod_cast (show p ^ 235 < 2 ^ k from Nat.lt_log2_self)
    have b := log_le_log (by positivity) h.le
    rw [log_pow, log_pow, Nat.cast_ofNat] at b
    have c : (k : ℝ) * log 2 ≤ k * (7050 / 10171 : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9]) (by positivity)
    dsimp only [a]
    push_cast
    linarith
  have t : (5000 : ℝ) * Nat.primeCounting p * (a : ℝ) ^ 2 ≤
      (p : ℝ) * 10171 * (5000 * a + 6381 * 10171) := by
    exact_mod_cast table p hu hp pr
  have pos := lp.trans_le hl
  calc
    _ ≤ (p : ℝ) / (a / 10171 : ℝ) * (1 + 1.2762 / (a / 10171 : ℝ)) := by
      have ap : 0 < (a : ℝ) := by linarith
      field_simp
      linarith
    _ ≤ _ := by gcongr

private theorem below (table : H3) (n : ℕ) (hn : 8 ≤ n) (hu : n < 65536) :
    (Nat.primeCounting n : ℝ) ≤ n / log n * (1 + 1.2762 / log n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := small (x := 8) (by norm_num) le_rfl
    simpa using h
  | succ n hn ih =>
    by_cases pr : (n + 1).Prime
    · exact at_prime table (by omega) hu pr
    · have eq : Nat.primeCounting (n+1) = Nat.primeCounting n := by
        rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_succ, if_neg pr,
          Nat.primesLE_card_eq_primeCounting]
      rw [eq]
      exact (ih (by omega)).trans (bound_mono (by exact_mod_cast hn) (by push_cast; linarith))

theorem main : H1 → H2 → H3 → OMA.R_Erdos699_erdos_699_R3_H2_R1.H2 := by
  intro h base table x hx
  by_cases xs : x ≤ 8
  · exact small hx xs
  let n := ⌊x⌋₊
  have hn : 8 ≤ n := Nat.le_floor (by push_cast; linarith)
  have lo : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  refine le_trans ?_ (bound_mono (by exact_mod_cast hn) lo)
  by_cases hu : n < 65536
  · exact below table n hn hu
  · have large := le_of_not_gt hu
    exact finish (by exact_mod_cast large) (h n large) (deficit h base n large)

end OMA.R_Erdos699_erdos_699_R3_H2_R1_H2_R1
