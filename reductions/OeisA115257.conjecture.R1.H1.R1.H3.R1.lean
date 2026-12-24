import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1
import Mathlib

-- Reduction OeisA115257.conjecture.R1.H1.R1.H3.R1
-- Credit: @neurofoo
-- Source: https://oeis.org/A115257
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/113305
-- The three-term inequality and the real factor argument are adapted from
-- even_index_real_pos and even_index_factor_degree in the merged parent.

open Polynomial OeisA115257

namespace OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R1

/-!
# A finite index range for odd-degree factors, conditional on root separation

Let −t be a real zero of P_n for odd n. The magnitudes
c_k = binom(2k,k)^2 t^k are convex. Group the second differences
starting at the odd indices.
This gives 2 P_n(−t) + c_1 + c_n ≤ 2, so (16t)^n ≤ 8n.

The first remaining lemma is independent of the index bound. Its expected
proof uses the monic integral reciprocal of P_n. The reciprocal roots have
modulus strictly below 16 by the successive coefficient ratios. Evaluating
a monic integral reciprocal factor at −16 gives a nonzero integer, and
each of the other d−1 roots contributes at most 32 in absolute value.
The second remaining lemma now has just finitely many n at each degree d.
-/

/-- Every odd degree rational polynomial admits a real zero. -/
lemma real_zero {g : ℚ[X]} (hg : Odd g.natDegree) :
    ∃ x : ℝ, (g.map (algebraMap ℚ ℝ)).eval x = 0 := by
  have real_even (P : ℝ[X]) : (∀ x : ℝ, P.eval x ≠ 0) → Even P.natDegree := by
    induction P using WfDvdMonoid.induction_on_irreducible with
    | zero => simp
    | unit u hu => simp [natDegree_eq_zero_of_isUnit hu]
    | mul a i ha hi ih =>
      intro h
      have ha' := ih (fun x hx => h x (by simp [hx]))
      have h1 : i.natDegree ≠ 1 := by
        intro hdeg
        obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one
          (show i.degree = 1 by rw [degree_eq_natDegree hi.ne_zero, hdeg]; rfl)
        exact h x (by simp [IsRoot.def.mp hx])
      have h2 := hi.natDegree_le_two
      have he : Even i.natDegree := by
        rcases (show i.natDegree = 0 ∨ i.natDegree = 2 by omega) with h₀ | h₂
        · simp [h₀]
        · simp [h₂]
      rw [natDegree_mul hi.ne_zero ha]
      exact he.add ha'
  by_contra! h
  apply Nat.not_even_iff_odd.mpr hg
  simpa using real_even (g.map (algebraMap ℚ ℝ)) h

lemma central_lower (n : ℕ) (hn : 1 ≤ n) :
    (16:ℝ)^n ≤ 4 * (n:ℝ) * (Nat.centralBinom n : ℝ)^2 := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      norm_num [show Nat.centralBinom 1 = 2 by decide]
    have prev := ih (by omega)
    have h : ((k:ℝ)+1) * (Nat.centralBinom (k+1) : ℝ) =
        2 * (2 * (k:ℝ)+1) * (Nat.centralBinom k : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hs : (((k:ℝ)+1) * (Nat.centralBinom (k+1) : ℝ))^2 =
        (2 * (2 * (k:ℝ)+1) * (Nat.centralBinom k : ℝ))^2 := congrArg (fun z : ℝ => z^2) h
    rw [pow_succ, Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (k:ℝ)+1 by positivity)
    calc
      _ ≤ ((k:ℝ)+1) * ((4 * (k:ℝ) * (Nat.centralBinom k : ℝ)^2) * 16) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right prev (by norm_num)) (by positivity)
      _ ≤ _ := by linarith only [hs, sq_nonneg (Nat.centralBinom k : ℝ)]

/-- For convex magnitudes the alternating sum ending with a minus sign
is bounded above by the two endpoint corrections. -/
lemma paired_bound (a : ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (convex : ∀ k : ℕ, 0 ≤ a k + 2 * a (k+1) * (-t) + a (k+2) * (-t)^2)
    (j : ℕ) :
    2 * (∑ k ∈ Finset.range (2*j+1+1), a k * (-t)^k) +
      a 1 * t + a (2*j+1) * t^(2*j+1) ≤ 2 * a 0 := by
  induction j with
  | zero =>
    norm_num [Finset.sum_range_succ]
    <;> linarith
  | succ j ih =>
    let k := 2*j+1
    have ho : Odd k := ⟨j, rfl⟩
    have hsign : (-t)^k = -(t^k) := ho.neg_pow t
    have hw := mul_nonneg (pow_nonneg ht k) (convex k)
    rw [show 2*(j+1)+1 = k+1+1 by dsimp [k] <;> omega,
      Finset.sum_range_succ, Finset.sum_range_succ,
      pow_succ (-t) (k+1), pow_succ (-t) k, hsign,
      pow_succ t (k+1), pow_succ t k]
    change 2 * (∑ i ∈ Finset.range (k+1), a i * (-t)^i) +
      a 1 * t + a k * t^k ≤ 2 * a 0 at ih
    change 0 ≤ t^k * (a k + 2 * a (k+1) * (-t) + a (k+1+1) * (-t)^2) at hw
    linarith only [hw, ih]

set_option maxHeartbeats 600000 in
lemma endpoint {n : ℕ} (hn : Odd n) {t : ℝ} (ht : 0 ≤ t)
    (he : ((polyP n).map (algebraMap ℚ ℝ)).eval (-t) = 0) :
    (Nat.centralBinom n : ℝ)^2 * t^n + 4*t ≤ 2 := by
  let x := -t
  let a (k : ℕ) : ℝ := (Nat.centralBinom k : ℝ) ^ 2
  let r (k : ℕ) : ℝ := ((4 : ℝ) - 2 / ((k : ℝ) + 1)) ^ 2
  have ha (k : ℕ) : 0 ≤ a k := sq_nonneg _
  have hr (k : ℕ) : a (k + 1) = r k * a k := by
    have h : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hn : (k : ℝ) + 1 ≠ 0 := by positivity
    have h' : (Nat.centralBinom (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) / ((k : ℝ) + 1) :=
      (eq_div_iff hn).mpr (by linarith only [h])
    dsimp only [a, r]
    rw [h']
    field_simp
    ring
  have hrmono (k : ℕ) : r k ≤ r (k + 1) := by
    dsimp only [r]
    push_cast
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
      (show (2 : ℝ) ≤ 4 * ((k : ℝ) + 1) by nlinarith [show (0 : ℝ) ≤ k by positivity])
    have h2 : (2 : ℝ) / ((k : ℝ) + 1 + 1) ≤ 2 / ((k : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    gcongr
  have htriple (k : ℕ) : 0 ≤ a k + 2 * a (k + 1) * x + a (k + 2) * x ^ 2 := by
    have h : 0 ≤ a k * (1 + r k * x) ^ 2 +
        ((r (k + 1) - r k) * a (k + 1)) * x ^ 2 :=
      add_nonneg (mul_nonneg (ha k) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hrmono k)) (ha _)) (sq_nonneg _))
    rw [hr (k + 1), hr k]
    rw [hr k] at h
    linarith only [h]
  have hz : (∑ k ∈ Finset.range (n+1), a k * (-t)^k) = 0 := by
    simpa [polyP, a] using he
  obtain ⟨j, hj⟩ := hn
  have h := paired_bound a t ht htriple j
  rw [← hj, hz] at h
  have h0 : a 0 = 1 := by norm_num [a, Nat.centralBinom]
  have h1 : a 1 = 4 := by norm_num [a, show Nat.centralBinom 1 = 2 by decide]
  rw [h0, h1] at h
  change a n * t^n + 4*t ≤ 2
  linarith only [h]

lemma negative_root {n : ℕ} {x : ℝ}
    (he : ((polyP n).map (algebraMap ℚ ℝ)).eval x = 0) : x < 0 := by
  by_contra! hx
  let a (k : ℕ) : ℝ := (Nat.centralBinom k : ℝ)^2 * x^k
  have hz : (∑ k ∈ Finset.range (n+1), a k) = 0 := by
    simpa [polyP, a] using he
  have ha : a 0 ≤ ∑ k ∈ Finset.range (n+1), a k :=
    Finset.single_le_sum (f := a) (fun k _ => mul_nonneg (sq_nonneg _) (pow_nonneg hx k))
      (Finset.mem_range.mpr (Nat.succ_pos n))
  rw [hz] at ha
  norm_num [a, Nat.centralBinom] at ha

lemma root_upper {n : ℕ} (hn : Odd n) (h1 : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t)
    (he : ((polyP n).map (algebraMap ℚ ℝ)).eval (-t) = 0) :
    (16*t)^n ≤ 8*(n:ℝ) := by
  have hc : (Nat.centralBinom n : ℝ)^2 * t^n ≤ 2 :=
    by linarith only [ht, endpoint hn ht he]
  calc
    (16*t)^n = (16:ℝ)^n * t^n := mul_pow _ _ _
    _ ≤ (4 * (n:ℝ) * (Nat.centralBinom n : ℝ)^2) * t^n :=
      mul_le_mul_of_nonneg_right (central_lower n h1) (pow_nonneg ht n)
    _ = 4 * (n:ℝ) * ((Nat.centralBinom n : ℝ)^2 * t^n) := by ring
    _ ≤ 4 * (n:ℝ) * 2 := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 8 * (n:ℝ) := by ring

lemma linear_growth (z : ℝ) (hz : 1 ≤ z) (k : ℕ) :
    1 + (k:ℝ) * (z-1) ≤ z^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have ha := mul_le_mul_of_nonneg_right ih (show 0 ≤ z by linarith)
    have hb := mul_nonneg (show 0 ≤ (k:ℝ) by positivity) (sq_nonneg (z-1))
    linarith only [ha, hb]

lemma dyadic_margin (d : ℕ) (hd : 1 ≤ d) :
    8 * (16*d*32^d) < (2:ℕ)^(16*d) := by
  have aux (j : ℕ) : j < 2^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  have hsmall := aux d
  calc
    8 * (16*d*32^d) = 2^7 * d * (2^5)^d := by rw [show (2:ℕ)^5 = 32 by decide]; ring
    _ < 2^7 * 2^d * (2^5)^d :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsmall (by decide)) (by positivity)
    _ = 2^(7+d+5*d) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2^(16*d) := Nat.pow_le_pow_right (by decide) (by omega)

set_option maxHeartbeats 500000 in
lemma cutoff {n d : ℕ} {z : ℝ} (hd : 1 ≤ d)
    (hsep : 1 + 1 / (32:ℝ)^d ≤ z) (hup : z^n ≤ 8*(n:ℝ)) :
    n < 16*d*32^d := by
  let B : ℕ := 32^d
  let N : ℕ := 16*d*B
  have hb : (0:ℝ) < B := by dsimp [B]; positivity
  have hz : 1 ≤ z := le_trans (le_add_of_nonneg_right (by positivity)) hsep
  have hunit : 1 ≤ (B:ℝ) * (z-1) := by
    have hh : 1 / (B:ℝ) ≤ z-1 := by
      dsimp [B]
      push_cast
      linarith only [hsep]
    rw [mul_comm]
    exact (div_le_iff₀ hb).mp hh
  have hB : 2 ≤ z^B := by linarith only [linear_growth z hz B, hunit]
  have hN : 8*(N:ℝ) < z^N := by
    calc
      8*(N:ℝ) < (2:ℝ)^(16*d) := by
        dsimp [N, B]
        exact_mod_cast dyadic_margin d hd
      _ ≤ (z^B)^(16*d) := pow_le_pow_left₀ (by norm_num) hB _
      _ = z^N := by dsimp only [N]; rw [← pow_mul, mul_comm B]
  have hNB : B ≤ N := by
    simpa [N] using Nat.mul_le_mul_right B (show 1 ≤ 16*d by omega)
  have hnext : 1 ≤ (N:ℝ) * (z-1) := hunit.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hNB) (sub_nonneg.mpr hz))
  by_contra! hlarge
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show N ≤ n from hlarge)
  have hzk : 0 < z^k := pow_pos (by linarith only [hz]) _
  apply hup.not_gt
  rw [hk, pow_add, Nat.cast_add]
  have hh := mul_le_mul_of_nonneg_left (linear_growth z hz k) (show 0 ≤ (N:ℝ) by positivity)
  have ht := mul_le_mul_of_nonneg_right hnext (show 0 ≤ (k:ℝ) by positivity)
  have hl := mul_lt_mul_of_pos_right hN hzk
  linarith only [hh, ht, hl]

/-- Integral separation at the rational point −1/16. The expected lower
bound from the reciprocal factor at −16 is stronger by a factor of two. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → ∀ g : ℚ[X], g.Monic → 3 ≤ g.natDegree →
    Odd g.natDegree → g ∣ polyP n →
    ∀ t : ℝ, 0 < t → (g.map (algebraMap ℚ ℝ)).eval (-t) = 0 →
      1 + 1 / (32:ℝ)^g.natDegree ≤ 16*t

/-- For each degree the index now runs over an explicit finite interval. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1 ≤ n → (¬ ∃ r : ℕ, n = 2 ^ r) →
    ∀ g : ℚ[X], g.Monic → 3 ≤ g.natDegree → g.natDegree ≤ (polyP n).natDegree / 2 →
      Odd g.natDegree → (∀ r : ℕ, 2 ^ r ≤ n →
        g.natDegree ≤ n - 2 ^ r ∨ 2 ^ r ≤ 2 * g.natDegree) →
      n < 16 * g.natDegree * 32^g.natDegree →
      (1 + 1 / (32:ℝ)^g.natDegree)^n ≤ 8*(n:ℝ) → ¬ g ∣ polyP n

theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1_H1_R1.H3 := by
  intro h1 h2 n hn hn1 hpow g hg hd hsize ho hgap hdiv
  obtain ⟨x, hx⟩ := real_zero ho
  have hp : ((polyP n).map (algebraMap ℚ ℝ)).eval x = 0 := by
    obtain ⟨f, hf⟩ := hdiv
    rw [hf, Polynomial.map_mul, Polynomial.eval_mul, hx, zero_mul]
  have ht : 0 < -x := neg_pos.mpr (negative_root hp)
  have hsep := h1 n hn g hg hd ho hdiv (-x) ht (by simpa only [neg_neg] using hx)
  have hup := root_upper hn hn1 ht.le (by simpa only [neg_neg] using hp)
  have bound := cutoff (by omega : 1 ≤ g.natDegree) hsep hup
  exact h2 n hn hn1 hpow g hg hd hsize ho hgap bound
    ((pow_le_pow_left₀ (by positivity) hsep n).trans hup) hdiv

end OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R1
