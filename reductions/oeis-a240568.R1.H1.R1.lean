import OMAReductions.R_oeis_a240568_R1
import Mathlib

-- Credit: @MBimrose
-- Massias–Robin bound: J.-P. Massias and G. Robin, "Bornes effectives pour certaines fonctions concernant les nombres premiers", J. Théor. Nombres Bordeaux 8 (1996), no. 1, 215–242, DOI: 10.5802/jtnb.168, https://jtnb.centre-mersenne.org/item/JTNB_1996__8_1_215_0/.
-- Dusart 2016, Corollary 5.3, inequality (5.6): P. Dusart, "Explicit estimates of some functions over primes", Ramanujan J. 45 (2018), no. 1, 227–251 (published online 2016), DOI: 10.1007/s11139-016-9839-4, arXiv:1409.1780, https://arxiv.org/abs/1409.1780.

/-!
# Reduction `oeis-a240568.R1.H1.R1`: Massias–Robin bound from finite check + Dusart

This file proves
`OMA.R_oeis_a240568_R1.H1`,
i.e. for every `k ≥ 8602`,
`(prime k : ℝ) ≤ k * (log k + log (log k) - 9385 / 10000)`,
from two explicit hypotheses:

* `H1` — the same Massias–Robin inequality verified on the finite range
  `8602 ≤ k < 50000`;
* `H2` — the explicit lower bound for the prime counting function
  (Dusart 2016, Corollary 5.3, inequality (5.6)):
  `π(x) ≥ x / (log x - 1 - 1 / log x)` for every real `x ≥ 468049`.

For `k ≥ 50000`, `analytic_tail_comparison` shows that the test point
`x_k = k (log k + log log k - 0.9385)` satisfies `x_k ≥ 468049`, the denominator
above is positive, and
`log x_k - 1 - 1 / log x_k ≤ log k + log log k - 0.9385`.
The wrappers `nth_prime_le_of_primeCounting`, `prime_le_of_le_primeCounting`
and `tail_from_dusart` then yield the required bound.
-/

namespace OMA.R_oeis_a240568_R1_H1_R1

open OMA.S_oeis_a240568

/-- Finite part of the Massias–Robin inequality, `8602 ≤ k < 50000`. -/
def H1 : Prop :=
  ∀ k : ℕ, 8602 ≤ k → k < 50000 →
    (OMA.S_oeis_a240568.prime k : ℝ) ≤
      k * (Real.log k + Real.log (Real.log k) - 9385 / 10000)

/-- Explicit lower bound for the prime counting function (Dusart 2016,
Corollary 5.3, inequality (5.6)). -/
def H2 : Prop :=
  ∀ x : ℝ, 468049 ≤ x →
    x / (Real.log x - 1 - 1 / Real.log x) ≤
      (Nat.primeCounting ⌊x⌋₊ : ℝ)


lemma log_one_add_le_cubic {z : ℝ} (hz : 0 ≤ z) :
    Real.log (1 + z) ≤ z - z ^ 2 / 2 + z ^ 3 / 3 := by
  let g : ℝ → ℝ := fun x => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g (x ^ 3 / (1 + x)) x := by
    intro x hx
    have hx1 : (1 : ℝ) + x ≠ 0 := by have : (0 : ℝ) ≤ x := hx; positivity
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
      have h := (hasDerivAt_pow 2 x).div_const 2
      simpa [pow_one] using h
    have hcube : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x := by
      simpa using (hasDerivAt_pow 3 x).div_const 3
    have hpoly : HasDerivAt (fun y : ℝ => y - y ^ 2 / 2 + y ^ 3 / 3)
        (1 - x + x ^ 2) x := by
      have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
      have h := (h1.sub hsq).add hcube
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
      intro y
      simp [Pi.sub_apply]
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add (1 : ℝ)).log hx1
    have h := hpoly.sub hlog
    have hv : (1 - x + x ^ 2) - 1 / (1 + x) = x ^ 3 / (1 + x) := by
      field_simp [hx1]
      ring
    refine (h.congr_deriv hv).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
    intro y
    simp [g, Pi.sub_apply]
  have hcont : ContinuousOn g (Set.Ici (0 : ℝ)) := by
    intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Set.Ici (0 : ℝ))) := by
    intro x hx
    have hx' : (0 : ℝ) ≤ x := le_of_lt (by simpa using hx)
    exact (hderiv x hx').differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff
    intro x hx
    have hx' : (0 : ℝ) ≤ x := le_of_lt (by simpa using hx)
    rw [(hderiv x hx').deriv]
    have hxpos : (0 : ℝ) < 1 + x := by linarith
    positivity
  have h0z : g 0 ≤ g z := hmono (by simp) (by simpa using hz) hz
  have hg0 : g 0 = 0 := by simp [g]
  dsimp [g] at h0z hg0
  linarith

/-- The main analytic comparison for real `u ≥ 10`. -/
lemma analytic_tail_real (u : ℝ) (hu : 10 ≤ u) :
    0 < u + Real.log u - 9385 / 10000 ∧
    Real.log (Real.exp u * (u + Real.log u - 9385 / 10000)) - 1 -
        1 / Real.log (Real.exp u * (u + Real.log u - 9385 / 10000)) ≤
      u + Real.log u - 9385 / 10000 := by
  set t : ℝ := Real.log u with ht_def
  set L : ℝ := u + t - 9385 / 10000 with hL_def
  have hu_pos : 0 < u := by linarith
  have ht_ge : (2 : ℝ) ≤ t := by
    have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
      rw [show (10 : ℝ) = 2 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
    have h10le : Real.log 10 ≤ t := by
      rw [ht_def]
      exact Real.log_le_log (by norm_num : (0 : ℝ) < 10) hu
    rw [hlog10] at h10le
    nlinarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have ht_pos : 0 < t := by linarith
  have hL_pos : 0 < L := by dsimp [L]; linarith
  -- z ≥ 0
  set z : ℝ := (t - 9385 / 10000) / u with hz_def
  have hz_nonneg : 0 ≤ z := by
    apply div_nonneg _ hu_pos.le
    linarith
  -- tangent bound log u ≤ u/16 + 1773/1000
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have ht_le_T : t ≤ u / 16 + 1773 / 1000 := by
    have htang : Real.log u ≤ u / 16 + Real.log 16 - 1 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hu_pos (by norm_num : (0 : ℝ) < 16))
      have hdiv : Real.log (u / 16) = Real.log u - Real.log 16 := by
        rw [Real.log_div hu_pos.ne' (by norm_num)]
      rw [hdiv] at h
      linarith
    rw [hlog16] at htang
    rw [ht_def]
    nlinarith [Real.log_two_lt_d9]
  set T : ℝ := u / 16 + 1773 / 1000 with hT_def
  set Z : ℝ := 1 / 16 + 1669 / (2000 * u) with hZ_def
  have hZ_eq : Z = (T - 9385 / 10000) / u := by
    dsimp [Z, T]
    field_simp [hu_pos.ne']
    ring
  have hz_le_Z : z ≤ Z := by
    rw [hz_def, hZ_eq]
    apply div_le_div_of_nonneg_right _ hu_pos.le
    dsimp [T]
    linarith
  have hZ_le_one : Z ≤ 1 := by
    rw [hZ_def]
    have h1 : 1669 / (2000 * u) ≤ 1669 / (2000 * 10) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    have h2 : (1 : ℝ) / 16 + 1669 / (2000 * 10) ≤ 1 := by norm_num
    linarith
  have hZ_nonneg : 0 ≤ Z := by linarith [hz_nonneg, hz_le_Z]
  -- cubic bound and monotonicity of f(z) = z - z²/2 + z³/3
  have hcubic := log_one_add_le_cubic hz_nonneg
  have hf_mono : z - z ^ 2 / 2 + z ^ 3 / 3 ≤ Z - Z ^ 2 / 2 + Z ^ 3 / 3 := by
    have hfact : (Z - Z ^ 2 / 2 + Z ^ 3 / 3) - (z - z ^ 2 / 2 + z ^ 3 / 3)
        = (Z - z) * (1 - (Z + z) / 2 + (Z ^ 2 + Z * z + z ^ 2) / 3) := by ring
    rw [← sub_nonneg, hfact]
    apply mul_nonneg (by linarith)
    have hterm1 : 0 ≤ 1 - (Z + z) / 2 := by linarith
    have hterm2 : 0 ≤ (Z ^ 2 + Z * z + z ^ 2) / 3 := by positivity
    linarith
  have hlog1z_le_fZ : Real.log (1 + z) ≤ Z - Z ^ 2 / 2 + Z ^ 3 / 3 :=
    hcubic.trans hf_mono
  -- log x = u + t + log(1+z), since L = u(1+z)
  have hL_eq : L = u * (1 + z) := by
    rw [hz_def]
    dsimp [L, t]
    field_simp [hu_pos.ne']
    ring
  have h1z_pos : 0 < 1 + z := by linarith
  have hlogL : Real.log L = t + Real.log (1 + z) := by
    rw [hL_eq, Real.log_mul hu_pos.ne' h1z_pos.ne']
  have hlogx : Real.log (Real.exp u * L) = u + t + Real.log (1 + z) := by
    rw [Real.log_mul (Real.exp_pos u).ne' hL_pos.ne', Real.log_exp, hlogL]
    ring
  -- positivity of log x
  have hlogx_ge : 10 ≤ Real.log (Real.exp u * L) := by
    rw [hlogx]
    have hlog1z_nonneg : 0 ≤ Real.log (1 + z) := Real.log_nonneg (by linarith)
    linarith
  have hlogx_pos : 0 < Real.log (Real.exp u * L) := by linarith
  -- denominator comparison
  set D : ℝ := u + T + Z with hD_def
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hlogx_le_D : Real.log (Real.exp u * L) ≤ D := by
    rw [hlogx]
    have hlog_le_z : Real.log (1 + z) ≤ z := by
      have := Real.log_le_sub_one_of_pos h1z_pos
      linarith
    dsimp [D]
    linarith
  have hinv : 1 / D ≤ 1 / Real.log (Real.exp u * L) :=
    one_div_le_one_div_of_le hlogx_pos hlogx_le_D
  -- rational lower-bound expression E_T
  set E : ℝ := 123 / 2000 + 1 / D - (Z - Z ^ 2 / 2 + Z ^ 3 / 3) with hE_def
  have hZexpr : Z = (125 * u + 1669) / (2000 * u) := by
    rw [hZ_def]
    field_simp [hu_pos.ne']
    ring
  have hDexpr : D = (2125 * u ^ 2 + 3671 * u + 1669) / (2000 * u) := by
    rw [hD_def, hT_def, hZ_eq]
    field_simp [hu_pos.ne']
    ring
  have hden_pos : 0 < 24000000000 * u ^ 3 * (2125 * u ^ 2 + 3671 * u + 1669) := by
    have : 0 < 2125 * u ^ 2 + 3671 * u + 1669 := by positivity
    positivity
  have hP_pos :
      0 < 44458984375 * u ^ 5 + 8011024906250 * u ^ 4
        - 53641686078125 * u ^ 3 - 14504764322125 * u ^ 2
        - 4862959969214 * u - 7759350084721 := by
    have ht : 0 ≤ u - 10 := by linarith
    have hkey :
        44458984375 * u ^ 5 + 8011024906250 * u ^ 4
          - 53641686078125 * u ^ 3 - 14504764322125 * u ^ 2
          - 4862959969214 * u - 7759350084721
        = 44458984375 * (u - 10) ^ 5
          + 10233974125000 * (u - 10) ^ 4
          + 311258294546875 * (u - 10) ^ 3
          + 3627449440834125 * (u - 10) ^ 2
          + 17879584773900786 * (u - 10)
          + 29407596039885639 := by ring
    rw [hkey]
    positivity
  have hE_eq :
      E = (44458984375 * u ^ 5 + 8011024906250 * u ^ 4
          - 53641686078125 * u ^ 3 - 14504764322125 * u ^ 2
          - 4862959969214 * u - 7759350084721)
        / (24000000000 * u ^ 3 * (2125 * u ^ 2 + 3671 * u + 1669)) := by
    rw [hE_def, hDexpr, hZexpr]
    field_simp [hu_pos.ne']
    ring
  have hE_pos : 0 < E := by
    rw [hE_eq]
    exact div_pos hP_pos hden_pos
  -- conclude comparison
  have hM_nonneg :
      0 ≤ 123 / 2000 - Real.log (1 + z) + 1 / Real.log (Real.exp u * L) := by
    have h1 : 123 / 2000 - Real.log (1 + z) + 1 / Real.log (Real.exp u * L)
        ≥ 123 / 2000 - (Z - Z ^ 2 / 2 + Z ^ 3 / 3) + 1 / D := by
      linarith
    have hE' : E = 123 / 2000 - (Z - Z ^ 2 / 2 + Z ^ 3 / 3) + 1 / D := by
      rw [hE_def]; ring
    linarith
  constructor
  · exact hL_pos
  · have hdiff :
        L - (Real.log (Real.exp u * L) - 1 - 1 / Real.log (Real.exp u * L))
          = 123 / 2000 - Real.log (1 + z) + 1 / Real.log (Real.exp u * L) := by
      rw [hlogx]
      dsimp [L]
      ring
    linarith

/-- Transcendental comparison needed for the analytic tail. -/
lemma analytic_tail_comparison (k : ℕ) (hk : 50000 ≤ k) :
    468049 ≤ ((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000)) ∧
    0 < Real.log (((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000))) - 1 - 1 / Real.log (((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000))) ∧
    Real.log (((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000))) - 1 - 1 / Real.log (((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000))) ≤
      Real.log k + Real.log (Real.log k) - 9385 / 10000 := by
  have hk50000 : 50000 ≤ k := hk
  have hkpos_nat : 0 < k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos_nat
  have hk50000R : (50000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk50000
  -- lower bound u = log k ≥ 10.8
  have hlog50000 : Real.log (50000 : ℝ) = 4 * Real.log 2 + 5 * Real.log 5 := by
    rw [show (50000 : ℝ) = 2 ^ 4 * 5 ^ 5 by norm_num,
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    norm_num
  have hlog50000_gt : (10.8 : ℝ) < Real.log (50000 : ℝ) := by
    rw [hlog50000]
    nlinarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hu_ge : (10.8 : ℝ) ≤ Real.log (k : ℝ) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 50000) hk50000R
    linarith
  have hu10 : (10 : ℝ) ≤ Real.log (k : ℝ) := by linarith
  set u : ℝ := Real.log (k : ℝ) with hu_def
  set t : ℝ := Real.log u with ht_def
  set L : ℝ := u + t - 9385 / 10000 with hL_def
  have hu_pos : 0 < u := by linarith
  have ht_pos : 0 < t := Real.log_pos (by linarith)
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hL_ge : (9.8 : ℝ) ≤ L := by
    dsimp [L]
    linarith
  have hx_ge : (468049 : ℝ) ≤ ((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000)) := by
    rw [← hu_def, ← hL_def]
    have hprod : (50000 : ℝ) * (9.8 : ℝ) ≤ (k : ℝ) * L :=
      mul_le_mul hk50000R hL_ge (by norm_num) hkpos.le
    have hnum : (468049 : ℝ) ≤ 50000 * 9.8 := by norm_num
    linarith
  -- real analytic comparison at u
  have hreal := analytic_tail_real u hu10
  have hk_eq_exp : (k : ℝ) = Real.exp u := by
    rw [hu_def, Real.exp_log hkpos]
  have htest_eq : ((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000)) = Real.exp u * L := by
    rw [← hu_def, ← hL_def, hk_eq_exp]
  obtain ⟨hLpos', hcmp⟩ := hreal
  have hlog_ge : (10 : ℝ) ≤ Real.log (((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000))) := by
    have hlogL_nonneg : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    have htest_pos : 0 < ((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000)) := by
      rw [htest_eq]
      positivity
    have : Real.log (((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000))) = u + Real.log L := by
      rw [htest_eq, Real.log_mul (Real.exp_pos u).ne' hL_pos.ne', Real.log_exp]
    linarith
  have hden_pos : 0 < Real.log (((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000))) - 1 - 1 / Real.log (((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000))) := by
    have hlogpos : 0 < Real.log (((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000))) := by linarith
    have hinv_le : 1 / Real.log (((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000))) ≤ 1 / 10 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10) hlog_ge
    linarith
  refine ⟨hx_ge, hden_pos, ?_⟩
  rw [htest_eq]
  simpa [L, t, u] using hcmp


/-! ### Proved wrapper lemmas -/

/-- If `k ≤ π(N)` and `k ≥ 1`, then the `(k-1)`-th prime (i.e. `prime k`) is at
most `N`. This is the Galois connection between `Nat.count` and `Nat.nth`. -/
lemma nth_prime_le_of_primeCounting {k N : ℕ} (hk : 1 ≤ k)
    (h : k ≤ Nat.primeCounting N) : Nat.nth Nat.Prime (k - 1) ≤ N := by
  have hlt : k - 1 < Nat.count Nat.Prime (N + 1) := by
    have hc : Nat.primeCounting N = Nat.count Nat.Prime (N + 1) := rfl
    omega
  have h' := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime
    (p := Nat.Prime) (a := k - 1) (b := N + 1)).mp hlt
  omega

/-- If `k ≤ π(⌊x⌋₊)` and `0 ≤ x`, then `prime k ≤ x` in `ℝ`. -/
lemma prime_le_of_le_primeCounting {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hx : 0 ≤ x)
    (h : k ≤ Nat.primeCounting ⌊x⌋₊) : (prime k : ℝ) ≤ x := by
  have hN : Nat.nth Nat.Prime (k - 1) ≤ ⌊x⌋₊ :=
    nth_prime_le_of_primeCounting hk h
  have h1 : (Nat.nth Nat.Prime (k - 1) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hN
  have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hp : (prime k : ℝ) = (Nat.nth Nat.Prime (k - 1) : ℝ) := by rfl
  rw [hp]
  exact h1.trans h2

/-! ### Tail reduction -/

/-- Analytic tail: for `k ≥ 50000`, the explicit `π` lower bound `H2` combined
with `analytic_tail_comparison` gives `prime k ≤ ((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000))`. -/
lemma tail_from_dusart (hdus : H2) (k : ℕ) (hk : 50000 ≤ k) :
    (prime k : ℝ) ≤ ((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000)) := by
  obtain ⟨hx, hden, hcmp⟩ := analytic_tail_comparison k hk
  have hpi := hdus (((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000))) hx
  have hk50000 : 50000 ≤ k := hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (by omega : 0 < k)
  have hLpos : 0 < Real.log k + Real.log (Real.log k) - 9385 / 10000 :=
    lt_of_lt_of_le hden hcmp
  have hxkpos : 0 < ((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000)) := by
    exact mul_pos hkpos hLpos
  have hk_eq :
      (k : ℝ) =
        ((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000)) / (Real.log k + Real.log (Real.log k) - 9385 / 10000) := by
    rw [mul_div_cancel_right₀ _ (ne_of_gt hLpos)]
  have hdiv :
      (k : ℝ) ≤
        ((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000)) / (Real.log (((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000))) - 1 - 1 / Real.log (((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000)))) := by
    conv_lhs => rw [hk_eq]
    exact div_le_div_of_nonneg_left hxkpos.le hden hcmp
  have hcount_real : (k : ℝ) ≤ (Nat.primeCounting ⌊((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000))⌋₊ : ℝ) :=
    hdiv.trans hpi
  have hcount : k ≤ Nat.primeCounting ⌊((k : ℝ) * (Real.log k + Real.log (Real.log k) - 9385 / 10000))⌋₊ := by
    exact_mod_cast hcount_real
  have hk1 : 1 ≤ k := by omega
  exact prime_le_of_le_primeCounting hk1 hxkpos.le hcount

/-- Combine the finite verification `H1` (for `8602 ≤ k < 50000`) with the
analytic tail (for `k ≥ 50000`) to obtain the full Massias–Robin bound. -/
theorem main : H1 → H2 → OMA.R_oeis_a240568_R1.H1 := by
  intro hfin hdus k hk
  by_cases hlt : k < 50000
  · exact hfin k hk hlt
  · exact tail_from_dusart hdus k (by omega)

end OMA.R_oeis_a240568_R1_H1_R1
