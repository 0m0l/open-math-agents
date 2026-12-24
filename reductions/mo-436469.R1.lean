import OMAStatements.S_mo_436469
import Mathlib

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_436469_R1

open Polynomial Filter
open scoped Topology

/-- Spacing for two integer quadratics at a nonreal point. -/
def H1 : Prop :=
  ∀ a : ℂ, a.im ≠ 0 → ∃ δ : ℝ, 0 < δ ∧
    ∀ (M : ℝ) (p q : Polynomial ℤ),
      p.natDegree = 2 → q.natDegree = 2 →
      (∀ i : ℕ, |(p.coeff i : ℝ)| ≤ M) → (∀ i : ℕ, |(q.coeff i : ℝ)| ≤ M) →
      M * ‖aeval a p‖ < δ → M * ‖aeval a q‖ < δ →
      C p.leadingCoeff * q = C q.leadingCoeff * p

/-- The exponent in the algebraic evaluation lower bound is independent of input degree. -/
def H2 : Prop :=
  ∀ a : ℂ, IsAlgebraic ℚ a → ∃ d : ℕ, ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (M : ℝ), 1 ≤ M → ∀ p : Polynomial ℤ, p.natDegree ≤ k →
      (∀ i : ℕ, |(p.coeff i : ℝ)| ≤ M) → 0 < ‖aeval a p‖ →
      c ≤ M ^ d * ‖aeval a p‖

/-- A nonzero difference of points of an integer coefficient box with small evaluation. -/
def H3 : Prop :=
  ∀ (a : ℂ), a.im = 0 → ∀ (k B : ℕ), 0 < B →
    ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ k ∧
      ‖aeval a p‖ ≤ (2 * max 1 ‖a‖) ^ k / (B : ℝ) ^ k ∧
      ∀ i : ℕ, |(p.coeff i : ℝ)| ≤ (B : ℝ)

/-
Proofs of the estimates:
* H1: Any nonzero integer polynomial of degree at most one has value of
  norm at least min(1, |a.im|). The leading terms cancel in the displayed
  difference, whose value has norm at most M times the sum of the two
  norms. Take δ = min(1, |a.im|)/2.
* H2: Let b be the positive absolute leading coefficient of a primitive
  integer minimal polynomial F of a, and let m = deg F. If p(a) ≠ 0,
  F and p have no common root. Their nonzero integer resultant has absolute
  value b^(deg p) times the product of |p(z)| over the m roots z of F.
  Each factor other than |p(a)| is at most M times ∑_{i=0}^k |z|^i.
  Replace b^(deg p) by b^k, take d = m-1, and invert the fixed factor.
* H3: Evaluate the (B+1)^(k+1) coefficient tuples in {0,…,B}^(k+1).
  Their real values lie in an interval of length at most
  B(k+1) max(1,‖a‖)^k. Two tuples either coincide in value or have
  successive values at distance at most that length divided by
  (B+1)^(k+1)-1 ≥ B^(k+1). Subtraction gives the polynomial, using
  k+1 ≤ 2^k. Repeated values require no injectivity assumption.
-/

section

private lemma rate (C : ℝ) (hC : 0 ≤ C) (r : ℕ) (hr : 0 < r)
    (b : ℝ) (hb : 0 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ b * (C / (n : ℝ) ^ r) ^ n < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C)
  have hlim : Tendsto (fun n : ℕ => b * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul b
  filter_upwards [eventually_ge_atTop (max N 1), hlim.eventually (gt_mem_nhds hε)] with n hn hsmall
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left N 1).trans hn
  have hpow : (n : ℝ) ≤ (n : ℝ) ^ r := by
    simpa only [pow_one] using pow_le_pow_right₀ hnR (show 1 ≤ r by omega)
  have hd : 0 < (n : ℝ) ^ r := by positivity
  have hbase : C / (n : ℝ) ^ r ≤ 1 / 2 := (div_le_iff₀ hd).2 (by linarith)
  refine ⟨by omega, lt_of_le_of_lt ?_ hsmall⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hC hd.le) hbase _) hb

private lemma height_next (D : ℝ) (hD : 1 ≤ D) (n : ℕ) (hn : 0 < n) :
    (D * ((n + 1 : ℕ) : ℝ)) ^ (n + 1) ≤ D * (4 * D * (n : ℝ)) ^ n := by
  have hnp (m : ℕ) : m + 1 ≤ 2 ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; omega
  have hnpR : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hnp n
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
  have hDb : (0 : ℝ) ≤ D := by linarith
  calc
    _ = (D * ((n + 1 : ℕ) : ℝ)) ^ n * (D * ((n + 1 : ℕ) : ℝ)) := pow_succ ..
    _ ≤ (D * (2 * (n : ℝ))) ^ n * (D * (2 : ℝ) ^ n) := by
      gcongr
    _ = D * ((D * (2 * (n : ℝ))) ^ n * (2 : ℝ) ^ n) := by ring
    _ = _ := by rw [← mul_pow, show D * (2 * (n : ℝ)) * 2 = 4 * D * (n : ℝ) by ring]

private lemma weighted_rate {D A : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A)
    {k d : ℕ} (hdk : d < k) {b ε : ℝ} (hb : 0 ≤ b) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧
      b * (((D * (n : ℝ)) ^ n) ^ d * (A / (n : ℝ) ^ k) ^ n) < ε := by
  filter_upwards [rate (D ^ d * A) (by positivity) (k - d) (by omega) b hb ε hε] with n hn
  refine ⟨hn.1, ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.1.ne'
  have hpow : (n : ℝ) ^ k = (n : ℝ) ^ d * (n : ℝ) ^ (k - d) := by
    rw [← pow_add, Nat.add_sub_of_le hdk.le]
  have heq : (D * (n : ℝ)) ^ d * (A / (n : ℝ) ^ k) = D ^ d * A / (n : ℝ) ^ (k - d) := by
    rw [mul_pow, hpow]
    field_simp
  rw [← pow_mul, Nat.mul_comm n d, pow_mul, ← mul_pow, heq]
  exact hn.2

private lemma norm_bound (a : ℂ) (k n : ℕ) (V : ℝ) :
    ((V * ‖a‖) ^ k / (n : ℝ) ^ k) ^ n =
      (V * ‖a‖) ^ (n * k) / (n : ℝ) ^ (k * n) := by
  rw [div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k n]

private lemma height_bound {U : ℝ} (hU : 0 ≤ U) {k n : ℕ} :
    U ^ (n * k) * (n : ℝ) ^ n ≤ (max 1 (U ^ k) * (n : ℝ)) ^ n := by
  rw [Nat.mul_comm n k, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) _

private lemma approximants_real (space : H1) {a : ℂ}
    (h : OMA.S_mo_436469.HasApproximants a) : a.im = 0 := by
  classical
  by_contra hi
  obtain ⟨δ, hδ, hs⟩ := space a hi
  obtain ⟨U, V, hU, hV, hp⟩ := h 2 (by decide)
  let D := max 1 (U ^ 2)
  let A := (V * ‖a‖) ^ 2
  have hD : 1 ≤ D := le_max_left ..
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hA : 0 ≤ A := by dsimp [A]; positivity
  choose p hpdeg hppos hpeval hpcoeff using fun n : ℕ => hp (n + 1) (by omega)
  have hc (n i : ℕ) : |((p n).coeff i : ℝ)| ≤ (D * ((n + 1 : ℕ) : ℝ)) ^ (n + 1) :=
    (hpcoeff n i).trans (height_bound hU.le)
  have he (n : ℕ) : ‖aeval a (p n)‖ ≤ (A / ((n + 1 : ℕ) : ℝ) ^ 2) ^ (n + 1) := by
    rw [norm_bound]; exact hpeval n
  have hsame := weighted_rate hD0 hA (k := 2) (d := 1) (by decide) (b := 1) zero_le_one hδ
  have hcross := weighted_rate (D := 4 * D) (by positivity) hA (k := 2) (d := 1)
    (by decide) (b := D) hD0 hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hsame.and hcross)
  have hpair (n : ℕ) (hn : N ≤ n) :
      C (p n).leadingCoeff * p (n + 1) = C (p (n + 1)).leadingCoeff * p n := by
    let M := (D * (((n + 1) + 1 : ℕ) : ℝ)) ^ ((n + 1) + 1)
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hbase : 1 ≤ D * ((n + 1 : ℕ) : ℝ) :=
      one_le_mul_of_one_le_of_one_le hD (by exact_mod_cast Nat.succ_pos n)
    have hheight : (D * ((n + 1 : ℕ) : ℝ)) ^ (n + 1) ≤ M := by
      dsimp [M]
      refine (pow_le_pow_right₀ hbase (show n + 1 ≤ (n + 1) + 1 by omega)).trans ?_
      gcongr; norm_num
    refine hs M _ _ (hpdeg n) (hpdeg (n + 1)) (fun i => (hc n i).trans hheight)
      (hc (n + 1)) ?_ ?_
    · have ht := (hN (n + 1) (show N ≤ n + 1 by omega)).2.2
      simp only [pow_one] at ht
      refine lt_of_le_of_lt ?_ ht
      calc
        M * ‖aeval a (p n)‖ ≤
            (D * (4 * D * ((n + 1 : ℕ) : ℝ)) ^ (n + 1)) *
              (A / ((n + 1 : ℕ) : ℝ) ^ 2) ^ (n + 1) :=
          mul_le_mul (height_next D hD (n + 1) (by omega)) (he n) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · have ht := (hN ((n + 1) + 1) (show N ≤ (n + 1) + 1 by omega)).1.2
      simp only [one_mul, pow_one] at ht
      exact (mul_le_mul_of_nonneg_left (he (n + 1)) hM).trans_lt ht
  let f (n : ℕ) := ‖aeval a (p n)‖ / |((p n).leadingCoeff : ℝ)|
  have hlc (n : ℕ) : (1 : ℝ) ≤ |((p n).leadingCoeff : ℝ)| := by
    have hz : p n ≠ 0 := by intro hzero; simpa [hzero] using hppos n
    exact_mod_cast (Int.one_le_abs (leadingCoeff_ne_zero.mpr hz))
  have hf (n : ℕ) (hn : N ≤ n) : f (n + 1) = f n := by
    have heq := congrArg (fun q : Polynomial ℤ => ‖aeval a q‖) (hpair n hn)
    simp only [map_mul, aeval_C, algebraMap_int_eq, Int.coe_castRingHom, norm_mul, Complex.norm_intCast] at heq
    dsimp [f]
    apply (div_eq_div_iff (by linarith [hlc (n + 1)]) (by linarith [hlc n])).2
    simpa only [mul_comm] using heq
  have hconst (j : ℕ) : f (N + j) = f N := by
    induction j with
    | zero => simp
    | succ j ih => exact (hf (N + j) (by omega)).trans ih
  have hfpos : 0 < f N := div_pos (hppos N) (by linarith [hlc N])
  obtain ⟨L, hL⟩ := eventually_atTop.1 (rate A hA 2 (by decide) 1 zero_le_one (f N) hfpos)
  have hlt : f (N + L) < f N := by
    have hsmall := (hL ((N + L) + 1) (show L ≤ (N + L) + 1 by omega)).2
    simp only [one_mul] at hsmall
    exact ((div_le_self (norm_nonneg _) (hlc (N + L))).trans (he (N + L))).trans_lt hsmall
  exact (ne_of_lt hlt) (hconst L)

private lemma approximants_transcendental (lower : H2) {a : ℂ}
    (h : OMA.S_mo_436469.HasApproximants a) : Transcendental ℚ a := by
  intro ha
  obtain ⟨d, hd⟩ := lower a ha
  let k := d + 2
  obtain ⟨c, hcp, hc⟩ := hd k
  obtain ⟨U, V, hU, hV, hp⟩ := h k (by dsimp [k]; omega)
  let D := max 1 (U ^ k)
  let A := (V * ‖a‖) ^ k
  have hD : 1 ≤ D := le_max_left ..
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨n, hn, hr⟩ := (weighted_rate (zero_le_one.trans hD) hA
    (d := d) (k := k) (by dsimp [k]; omega) zero_le_one hcp).exists
  obtain ⟨p, hdeg, hpos, hnorm, hcoeff⟩ := hp n hn
  have hbase : 1 ≤ D * (n : ℝ) :=
    one_le_mul_of_one_le_of_one_le hD (by exact_mod_cast hn)
  have hheight : 1 ≤ (D * (n : ℝ)) ^ n := one_le_pow₀ hbase
  have hlow := hc _ hheight p hdeg.le (fun i => (hcoeff i).trans (height_bound hU.le)) hpos
  rw [← norm_bound] at hnorm
  simp only [one_mul] at hr
  exact (not_lt_of_ge hlow) ((mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_lt hr)

private lemma integer_eval_ne_zero {a : ℂ} (ha : Transcendental ℚ a)
    {p : Polynomial ℤ} (hp : p ≠ 0) : aeval a p ≠ 0 := by
  have ht : Transcendental ℤ a := ha.restrictScalars (S := ℚ) (algebraMap ℤ ℚ).injective_int
  exact fun he => hp ((transcendental_iff_injective.mp ht) (he.trans (map_zero _).symm))

private lemma exact_degree (box : H3) {a : ℂ} (ha : a.im = 0) (ht : Transcendental ℚ a)
    (k B : ℕ) (hB : 0 < B) :
    ∃ p : Polynomial ℤ, p.natDegree = k ∧ 0 < ‖aeval a p‖ ∧
      ‖aeval a p‖ ≤ (2 * (max 1 ‖a‖) ^ 2) ^ k / (B : ℝ) ^ k ∧
      ∀ i : ℕ, |(p.coeff i : ℝ)| ≤ (B : ℝ) := by
  obtain ⟨p, hp, hdeg, he, hc⟩ := box a ha k B hB
  let j := k - p.natDegree
  let q := p * X ^ j
  have hq : q ≠ 0 := mul_ne_zero hp (pow_ne_zero _ X_ne_zero)
  refine ⟨q, ?_, norm_pos_iff.mpr (integer_eval_ne_zero ht hq), ?_, ?_⟩
  · dsimp [q, j]
    rw [natDegree_mul_X_pow _ hp, Nat.add_sub_of_le hdeg]
  · have hm : 1 ≤ max 1 ‖a‖ := le_max_left ..
    have hj : ‖a‖ ^ j ≤ (max 1 ‖a‖) ^ k :=
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) _).trans
        (pow_le_pow_right₀ hm (Nat.sub_le ..))
    simp only [q, map_mul, map_pow, aeval_X, norm_mul, norm_pow]
    calc
      _ ≤ ((2 * max 1 ‖a‖) ^ k / (B : ℝ) ^ k) * (max 1 ‖a‖) ^ k :=
        mul_le_mul he hj (by positivity) (by positivity)
      _ = _ := by rw [div_mul_eq_mul_div, ← mul_pow]; ring_nf
  · intro i
    by_cases hj : j ≤ i
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hj
      simpa [q, add_comm j s] using hc s
    · have hz : q.coeff i = 0 := by simp [q, coeff_mul_X_pow', hj]
      simp [hz]

private lemma use_box (box : H3) {a : ℂ} (ha : a.im = 0) (ht : Transcendental ℚ a)
    {W : ℝ} (hW : 2 * (max 1 ‖a‖) ^ 2 ≤ W * ‖a‖) (k n : ℕ) (hn : 0 < n) :
    ∃ p : Polynomial ℤ, p.natDegree = k ∧ 0 < ‖aeval a p‖ ∧
      ‖aeval a p‖ ≤ (W * ‖a‖) ^ (n * k) / (n : ℝ) ^ (k * n) ∧
      ∀ i : ℕ, |(p.coeff i : ℝ)| ≤ (n : ℝ) ^ n := by
  obtain ⟨p, hdeg, hpos, he, hc⟩ := exact_degree box ha ht k (n ^ n) (pow_pos hn _)
  push_cast at he hc
  rw [← pow_mul, Nat.mul_comm n k] at he
  refine ⟨p, hdeg, hpos, he.trans (div_le_div_of_nonneg_right ?_ (by positivity)), hc⟩
  have hbase : 1 ≤ W * ‖a‖ := by
    have hm : 1 ≤ max 1 ‖a‖ := le_max_left ..
    nlinarith
  exact (pow_le_pow_left₀ (by positivity) hW _).trans
    (pow_le_pow_right₀ hbase (by simpa using Nat.mul_le_mul_right k (show 1 ≤ n by omega)))

private lemma dense_trans : Dense {x : ℝ | Transcendental ℚ (x : ℂ)} := by
  have hc : Set.Countable {x : ℝ | IsAlgebraic ℚ x} := Algebraic.countable ℚ ℝ
  refine (hc.dense_compl ℝ).mono ?_
  intro x hx
  exact (transcendental_algebraMap_iff (R := ℚ) Complex.ofReal_injective).2 hx

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_436469.main := by
  intro h₁ h₂ h₃
  constructor
  · intro a
    constructor
    · intro hp
      exact ⟨approximants_real h₁ hp, approximants_transcendental h₂ hp⟩
    · rintro ⟨hr, ht⟩ k hk
      have ha0 : 0 < ‖a‖ := by
        apply norm_pos_iff.mpr
        exact fun hz => integer_eval_ne_zero ht (X_ne_zero (R := ℤ)) (by simpa using hz)
      let V := (2 * (max 1 ‖a‖) ^ 2) / ‖a‖
      have hv : V * ‖a‖ = 2 * (max 1 ‖a‖) ^ 2 := div_mul_cancel₀ _ ha0.ne'
      refine ⟨1, V, zero_lt_one, by dsimp [V]; positivity, ?_⟩
      intro n hn
      simpa only [one_pow, one_mul] using use_box h₃ hr ht hv.ge k n hn
  · intro q hq
    rintro ⟨c, hc, hbound⟩
    have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hqpos : 0 < (q : ℝ) := by linarith
    let r : ℝ := ((q : ℝ) - 1) / (q : ℝ)
    have hrlo : (1 : ℝ) / 2 ≤ r := (le_div_iff₀ hqpos).2 (by linarith)
    have hrhi : r < 1 := (div_lt_iff₀ hqpos).2 (by linarith)
    have hrq : (q : ℝ) * r = (q : ℝ) - 1 := by dsimp [r]; field_simp
    let u := min 1 (r + c / (q : ℝ))
    have hru : r < u := lt_min hrhi (lt_add_of_pos_right _ (div_pos hc hqpos))
    obtain ⟨x, hx, hxr, hxu⟩ := dense_trans.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hru)
    have hxlo := hrlo.trans_lt hxr
    have hxhi := hxu.trans_le (min_le_left ..)
    have hxn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hW : 2 * (max 1 ‖(x : ℂ)‖) ^ 2 ≤ 8 * ‖(x : ℂ)‖ := by
      rw [hxn, max_eq_left hxhi.le]; linarith
    have hcommon : OMA.S_mo_436469.HasCommonApproximants (x : ℂ) := by
      intro k hk n hn
      exact use_box h₃ (Complex.ofReal_im x) hx hW k n hn
    have hlow := hbound x hxlo hxhi hcommon
    have htest : aeval (x : ℂ) (OMA.S_mo_436469.testLinear q) =
        (((q : ℝ) * x - ((q : ℝ) - 1) : ℝ) : ℂ) := by
      simp [OMA.S_mo_436469.testLinear]
    rw [htest, Complex.norm_real, Real.norm_eq_abs, ← hrq, ← mul_sub,
      abs_of_pos (mul_pos hqpos (sub_pos.mpr hxr))] at hlow
    have htop : x - r < c / (q : ℝ) := by linarith [hxu.trans_le (min_le_right 1 (r + c / (q : ℝ)))]
    exact (not_lt_of_ge hlow) (by simpa only [mul_comm] using (lt_div_iff₀ hqpos).1 htop)

end

end OMA.R_mo_436469_R1
