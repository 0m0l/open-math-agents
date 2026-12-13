import OMAReductions.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H1_R1
import Mathlib
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

section

/-! Erdős 1095 H2 from the classical analytic inputs (combined file). -/

open Filter Real Finset Chebyshev

namespace OMA.E1095.H2


/-- The reduction's H2, verbatim. -/
def H2 : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop, ∃ U : Finset ℕ,
    d * (k : ℝ) ^ (3 / 4 : ℝ) ≤ U.card ∧
    ∀ u ∈ U, k < u ∧ (u : ℝ) ≤ k + (k : ℝ) ^ (3 / 4 : ℝ) ∧
      ∃ p w : ℕ, p.Prime ∧ p ≤ k ∧ 2 ≤ w ∧
        (w : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) ∧ u = w * p ∧ k / p + 1 = w

/-- Primes in short intervals: (x, x+y] with x^{37/50} ≤ y ≤ x holds ≫ y / log x primes. -/
def SP : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ y : ℝ, x ^ (37 / 50 : ℝ) ≤ y → y ≤ x →
    c * y / Real.log x ≤ (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ)

/-- K / w ≥ K^{39/40} when 1 ≤ w ≤ K^{1/40}. -/
lemma rpow_le_div {K w : ℝ} (hK : 1 ≤ K) (hw1 : 1 ≤ w) (hw : w ≤ K ^ (1 / 40 : ℝ)) :
    K ^ (39 / 40 : ℝ) ≤ K / w := by
  have hK0 : 0 < K := by linarith
  have h1 : K ^ (39 / 40 : ℝ) = K / K ^ (1 / 40 : ℝ) := by
    rw [show (39 / 40 : ℝ) = 1 - 1 / 40 by norm_num, Real.rpow_sub hK0, Real.rpow_one]
  rw [h1]
  exact div_le_div_of_nonneg_left hK0.le (by linarith) hw

/-- (K/w)^{37/50} ≤ K^{3/4}/w when 1 ≤ w ≤ K^{1/40}. -/
lemma pow_div_le {K w : ℝ} (hK : 1 ≤ K) (hw1 : 1 ≤ w) (hw : w ≤ K ^ (1 / 40 : ℝ)) :
    (K / w) ^ (37 / 50 : ℝ) ≤ K ^ (3 / 4 : ℝ) / w := by
  have hK0 : 0 < K := by linarith
  have hw0 : 0 < w := by linarith
  rw [Real.div_rpow hK0.le hw0.le, div_le_div_iff₀ (Real.rpow_pos_of_pos hw0 _) hw0]
  -- K^{37/50} * w ≤ K^{3/4} * w^{37/50}
  have hsplit : w = w ^ (37 / 50 : ℝ) * w ^ (13 / 50 : ℝ) := by
    rw [← Real.rpow_add hw0]; norm_num
  have hw13 : w ^ (13 / 50 : ℝ) ≤ K ^ (1 / 100 : ℝ) := by
    calc w ^ (13 / 50 : ℝ) ≤ (K ^ (1 / 40 : ℝ)) ^ (13 / 50 : ℝ) :=
          Real.rpow_le_rpow hw0.le hw (by norm_num)
      _ = K ^ (13 / 2000 : ℝ) := by rw [← Real.rpow_mul hK0.le]; norm_num
      _ ≤ K ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
  have hKs : K ^ (3 / 4 : ℝ) = K ^ (37 / 50 : ℝ) * K ^ (1 / 100 : ℝ) := by
    rw [← Real.rpow_add hK0]; norm_num
  have hA : 0 ≤ K ^ (37 / 50 : ℝ) := (Real.rpow_pos_of_pos hK0 _).le
  have hB : 0 ≤ w ^ (37 / 50 : ℝ) := (Real.rpow_pos_of_pos hw0 _).le
  calc K ^ (37 / 50 : ℝ) * w = K ^ (37 / 50 : ℝ) * (w ^ (37 / 50 : ℝ) * w ^ (13 / 50 : ℝ)) := by
        rw [← hsplit]
    _ ≤ K ^ (37 / 50 : ℝ) * (w ^ (37 / 50 : ℝ) * K ^ (1 / 100 : ℝ)) := by gcongr
    _ = K ^ (3 / 4 : ℝ) * w ^ (37 / 50 : ℝ) := by rw [hKs]; ring

/-- Σ_{2 ≤ w ≤ ⌊K^{1/40}⌋} 1/w ≥ log K / 80 once log K ≥ 80. -/
lemma harmonic_tail {K : ℝ} (hK : 1 ≤ K) (hlog : 80 ≤ Real.log K) :
    Real.log K / 80 ≤ ∑ w ∈ Icc 2 ⌊K ^ (1 / 40 : ℝ)⌋₊, ((w : ℝ))⁻¹ := by
  have hK0 : 0 < K := by linarith
  set W := ⌊K ^ (1 / 40 : ℝ)⌋₊ with hWdef
  have hpos : 0 ≤ K ^ (1 / 40 : ℝ) := (Real.rpow_pos_of_pos hK0 _).le
  have hH : Real.log (K ^ (1 / 40 : ℝ)) ≤ (harmonic W : ℝ) := log_le_harmonic_floor _ hpos
  rw [Real.log_rpow hK0, harmonic_eq_sum_Icc] at hH
  push_cast at hH
  have hW1 : 1 ≤ W := by
    rw [hWdef]; exact Nat.le_floor (by simpa using Real.one_le_rpow hK (by norm_num))
  have hins : Icc 1 W = insert 1 (Icc 2 W) := (Finset.insert_Icc_add_one_left_eq_Icc hW1).symm
  rw [hins, sum_insert (by simp)] at hH
  norm_num at hH
  linarith

theorem H2_of_SP (hSP : SP) : H2 := by
  obtain ⟨c, hc, X, hX⟩ := hSP
  refine ⟨c / 80, by positivity, ?_⟩
  have hev1 : ∀ᶠ k : ℕ in atTop, X ≤ (k : ℝ) ^ (39 / 40 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 39 / 40)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop X
  have hev2 : ∀ᶠ k : ℕ in atTop, Real.exp 80 ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hev1, hev2] with k hkX hk80
  set K : ℝ := (k : ℝ) with hKdef
  have hK1 : 1 ≤ K := le_trans (Real.one_le_exp (by norm_num)) hk80
  have hK0 : 0 < K := by linarith
  have hlog : 80 ≤ Real.log K := by
    rw [← Real.log_exp 80]; exact Real.log_le_log (Real.exp_pos _) hk80
  have hK1' : 1 < K := lt_of_lt_of_le (by
    have := Real.add_one_le_exp (80 : ℝ); linarith) hk80
  set h : ℝ := K ^ (3 / 4 : ℝ) with hhdef
  set W : ℕ := ⌊K ^ (1 / 40 : ℝ)⌋₊ with hWdef
  have hh0 : 0 < h := Real.rpow_pos_of_pos hK0 _
  have hhK : h ≤ K := by
    simpa using Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hh39 : h ≤ K ^ (39 / 40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
  have h140 : K ^ (1 / 40 : ℝ) < K ^ (39 / 40 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hK1' (by norm_num)
  -- the index set of pairs (w, p)
  let P : ℕ → Finset ℕ := fun w => (Ioc ⌊K / w⌋₊ ⌊K / w + h / w⌋₊).filter Nat.Prime
  let S : Finset (Σ _ : ℕ, ℕ) := (Icc 2 W).sigma P
  -- basic facts about a pair in S
  have hfact : ∀ w p, w ∈ Icc 2 W → p ∈ P w →
      2 ≤ w ∧ (w : ℝ) ≤ K ^ (1 / 40 : ℝ) ∧ p.Prime ∧ K < (w : ℝ) * p ∧
        (w : ℝ) * p ≤ K + h ∧ K ^ (39 / 40 : ℝ) < p := by
    intro w p hw hp
    obtain ⟨hw2, hwW⟩ := Finset.mem_Icc.mp hw
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hpI
    have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
    have hwK : (w : ℝ) ≤ K ^ (1 / 40 : ℝ) :=
      le_trans (by exact_mod_cast hwW) (Nat.floor_le (Real.rpow_pos_of_pos hK0 _).le)
    have hlo' : K / w < p := (Nat.floor_lt (by positivity)).mp hlo
    have hhi' : (p : ℝ) ≤ K / w + h / w := (Nat.le_floor_iff (by positivity)).mp hhi
    refine ⟨hw2, hwK, hpp, ?_, ?_, ?_⟩
    · have := mul_lt_mul_of_pos_left hlo' hw0
      rwa [mul_div_cancel₀ _ hw0.ne'] at this
    · have := mul_le_mul_of_nonneg_left hhi' hw0.le
      rwa [mul_add, mul_div_cancel₀ _ hw0.ne', mul_div_cancel₀ _ hw0.ne'] at this
    · exact lt_of_le_of_lt (rpow_le_div hK1 hw1 hwK) hlo'
  -- injectivity of (w, p) ↦ w * p on S
  have hinj : Set.InjOn (fun x : (Σ _ : ℕ, ℕ) => x.1 * x.2) S := by
    rintro ⟨w1, p1⟩ h1 ⟨w2, p2⟩ h2 heq
    obtain ⟨hw1, hp1⟩ := Finset.mem_sigma.mp h1
    obtain ⟨hw2, hp2⟩ := Finset.mem_sigma.mp h2
    obtain ⟨hw12, hw1K, hpp1, -, -, hp1big⟩ := hfact w1 p1 hw1 hp1
    obtain ⟨hw22, hw2K, hpp2, -, -, hp2big⟩ := hfact w2 p2 hw2 hp2
    simp only at heq
    have hbig : ∀ (w : ℕ) (p : ℕ), (w : ℝ) ≤ K ^ (1 / 40 : ℝ) → K ^ (39 / 40 : ℝ) < p → w < p :=
      fun w p hw hp => by exact_mod_cast (lt_of_le_of_lt hw (lt_trans h140 hp))
    have hp12 : p1 = p2 := by
      have hd : p1 ∣ w2 * p2 := ⟨w1, by rw [← heq, mul_comm]⟩
      rcases (Nat.Prime.dvd_mul hpp1).mp hd with hdw | hdp
      · exfalso
        have := Nat.le_of_dvd (by omega) hdw
        have := hbig w2 p1 hw2K hp1big
        omega
      · exact (Nat.prime_dvd_prime_iff_eq hpp1 hpp2).mp hdp
    subst hp12
    have hw : w1 = w2 := Nat.eq_of_mul_eq_mul_right hpp1.pos heq
    subst hw
    rfl
  refine ⟨S.image (fun x => x.1 * x.2), ?_, ?_⟩
  · -- the counting bound
    rw [card_image_of_injOn hinj, card_sigma]
    push_cast
    have hterm : ∀ w ∈ Icc 2 W, c * h / Real.log K * ((w : ℝ))⁻¹ ≤ ((P w).card : ℝ) := by
      intro w hw
      obtain ⟨hw2, hwW⟩ := Finset.mem_Icc.mp hw
      have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
      have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
      have hwK : (w : ℝ) ≤ K ^ (1 / 40 : ℝ) :=
        le_trans (by exact_mod_cast hwW) (Nat.floor_le (Real.rpow_pos_of_pos hK0 _).le)
      have hx : K ^ (39 / 40 : ℝ) ≤ K / w := rpow_le_div hK1 hw1 hwK
      have hxX : X ≤ K / w := le_trans hkX hx
      have hy1 : (K / w) ^ (37 / 50 : ℝ) ≤ h / w := pow_div_le hK1 hw1 hwK
      have hy2 : h / w ≤ K / w := div_le_div_of_nonneg_right hhK hw0.le
      have key := hX (K / w) hxX (h / w) hy1 hy2
      have hxgt1 : 1 < K / w := lt_of_lt_of_le
        (Real.one_lt_rpow hK1' (by norm_num)) hx
      have hlogpos : 0 < Real.log (K / w) := Real.log_pos hxgt1
      have hlogle : Real.log (K / w) ≤ Real.log K :=
        Real.log_le_log (by positivity) (div_le_self hK0.le hw1)
      calc c * h / Real.log K * ((w : ℝ))⁻¹ = c * (h / w) / Real.log K := by ring
        _ ≤ c * (h / w) / Real.log (K / w) :=
          div_le_div_of_nonneg_left (by positivity) hlogpos hlogle
        _ ≤ _ := key
    have hsum := sum_le_sum hterm
    rw [← mul_sum] at hsum
    have hharm := harmonic_tail hK1 hlog
    have hlogK : 0 < Real.log K := by linarith
    have hcoef : 0 ≤ c * h / Real.log K := by positivity
    calc c / 80 * K ^ (3 / 4 : ℝ) = c * h / Real.log K * (Real.log K / 80) := by
          rw [← hhdef]; field_simp
      _ ≤ c * h / Real.log K * ∑ w ∈ Icc 2 W, ((w : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hharm hcoef
      _ ≤ _ := hsum
  · -- each element satisfies the conditions of H2
    intro u hu
    obtain ⟨⟨w, p⟩, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hwmem, hpmem⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hw2, hwK, hpp, hlo, hhi, hpbig⟩ := hfact w p hwmem hpmem
    simp only
    have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    have hhp : h ≤ (p : ℝ) := le_trans hh39 hpbig.le
    have hloN : k < w * p := by
      have : (k : ℝ) < ((w * p : ℕ) : ℝ) := by push_cast; rw [← hKdef]; exact hlo
      exact_mod_cast this
    refine ⟨hloN, by push_cast; linarith, p, w, hpp, ?_, hw2, hwK, rfl, ?_⟩
    · -- p ≤ k
      have hw2r : (2 : ℝ) ≤ w := by exact_mod_cast hw2
      have hp0 : (0 : ℝ) ≤ p := by positivity
      have h2p : (2 : ℝ) * p ≤ K + h := le_trans (mul_le_mul_of_nonneg_right hw2r hp0) hhi
      have hpK : (p : ℝ) ≤ (k : ℝ) := by rw [← hKdef]; linarith
      exact_mod_cast hpK
    · -- k / p + 1 = w
      have hdiv : k / p = w - 1 := by
        apply Nat.div_eq_of_lt_le
        · -- (w - 1) * p ≤ k
          have hcast : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; simp
          have hle : ((w - 1 : ℕ) : ℝ) * p ≤ (k : ℝ) := by
            rw [hcast, ← hKdef]; nlinarith
          exact_mod_cast hle
        · rw [Nat.sub_add_cancel (by omega)]
          exact hloN
      omega

/-! ## From Chebyshev's ψ in short intervals to primes in short intervals -/

open Chebyshev in
/-- ψ in short intervals: ψ(x+y) − ψ(x) ≥ c·y for x^{37/50} ≤ y ≤ x. -/
def PsiSP : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ y : ℝ, x ^ (37 / 50 : ℝ) ≤ y → y ≤ x →
    c * y ≤ ψ (x + y) - ψ x

open Chebyshev in
/-- θ(b) = θ(a) + Σ_{a < p ≤ b} log p. -/
lemma theta_split {a b : ℕ} (hab : a ≤ b) :
    ∑ p ∈ Icc 0 b with p.Prime, Real.log p =
      ∑ p ∈ Icc 0 a with p.Prime, Real.log p + ∑ p ∈ Ioc a b with p.Prime, Real.log p := by
  have hU : Icc 0 b = Icc 0 a ∪ Ioc a b := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hU, Finset.filter_union, Finset.sum_union]
  exact Finset.disjoint_filter_filter (Finset.disjoint_left.mpr fun x hx hx' => by
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx hx'; omega)

open Chebyshev in
theorem SP_of_PsiSP (hP : PsiSP) : SP := by
  obtain ⟨c, hc, X, hX⟩ := hP
  have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 6 / 25)).bound
    (by positivity : (0 : ℝ) < c / 12)
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp hlo
  refine ⟨c / 4, by positivity, max (max X X1) 2, ?_⟩
  intro x hx y hy1 hy2
  have hxX : X ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxX1 : X1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hy0 : 0 ≤ y := le_trans (Real.rpow_pos_of_pos hx0 _).le hy1
  have key := hX x hxX y hy1 hy2
  have t1 : θ x ≤ ψ x := theta_le_psi x
  have t2 : ψ (x + y) - θ (x + y) ≤ 2 * √(x + y) * Real.log (x + y) :=
    psi_sub_theta_le (by linarith)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlxy : Real.log (x + y) ≤ 2 * Real.log x := by
    have : Real.log (x + y) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hx0.ne'] at this; linarith
  have hsq : √(x + y) ≤ 3 / 2 * √x := by
    have h1 : √(x + y) ≤ √(2 * x) := Real.sqrt_le_sqrt (by linarith)
    have h2 : √(2 * x) = √2 * √x := Real.sqrt_mul (by norm_num) x
    have h3 : √2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have : 0 ≤ √x := Real.sqrt_nonneg x
    nlinarith
  have hlogxy0 : 0 ≤ Real.log (x + y) := Real.log_nonneg (by linarith)
  have hdiff : ψ (x + y) - θ (x + y) ≤ 6 * (√x * Real.log x) := by
    have : 2 * √(x + y) * Real.log (x + y) ≤ 2 * (3 / 2 * √x) * (2 * Real.log x) := by
      have := Real.sqrt_nonneg (x + y)
      gcongr
    linarith
  have hsmall : √x * Real.log x ≤ c / 12 * y := by
    have hb := hX1 x hxX1
    rw [Real.norm_of_nonneg hlogx.le, Real.norm_of_nonneg (Real.rpow_pos_of_pos hx0 _).le] at hb
    have hsx : √x * x ^ (6 / 25 : ℝ) = x ^ (37 / 50 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]; norm_num
    calc √x * Real.log x ≤ √x * (c / 12 * x ^ (6 / 25 : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg x)
      _ = c / 12 * x ^ (37 / 50 : ℝ) := by rw [← hsx]; ring
      _ ≤ c / 12 * y := by gcongr
  -- θ(x + y) − θ(x) is the sum of log p over the primes in the interval
  have hfl : ⌊x⌋₊ ≤ ⌊x + y⌋₊ := Nat.floor_le_floor (by linarith)
  have hth : θ (x + y) - θ x = ∑ p ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ with p.Prime, Real.log p := by
    rw [theta_eq_sum_Icc, theta_eq_sum_Icc, theta_split hfl]; ring
  have hcard : ∑ p ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊ with p.Prime, Real.log p ≤
      (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ) * Real.log (x + y) := by
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro p hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
    have hpb : p ≤ ⌊x + y⌋₊ := (Finset.mem_Ioc.mp hpI).2
    have : (p : ℝ) ≤ x + y := le_trans (by exact_mod_cast hpb) (Nat.floor_le (by linarith))
    exact Real.log_le_log (by exact_mod_cast hpp.pos) this
  set N : ℝ := (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ)
  have hN0 : 0 ≤ N := by positivity
  have hmain : c / 2 * y ≤ N * (2 * Real.log x) := by
    have : N * Real.log (x + y) ≤ N * (2 * Real.log x) := mul_le_mul_of_nonneg_left hlxy hN0
    linarith
  rw [div_le_iff₀ hlogx]
  nlinarith

/-- H2 from the ψ-form short-interval prime theorem (exponent 37/50). -/
theorem H2_of_PsiSP (hP : PsiSP) : H2 := H2_of_SP (SP_of_PsiSP hP)


section Ingham



/-- The classical inputs (explicit formula, zero density with A ≤ 18/5, Vinogradov–Korobov type zero-free region). -/
def ClassicalInputs : Prop :=
  ∃ (Zf : ℝ → Finset ℂ) (m : ℂ → ℕ),
    (∀ T : ℝ, ∀ ρ ∈ Zf T, 0 < ρ.re ∧ ρ.re < 1) ∧
    (∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ T : ℝ, 2 ≤ T → T ≤ x →
      ‖(((ψ x - x : ℝ)) : ℂ) + ∑ ρ ∈ Zf T, (m ρ : ℂ) * (((x : ℝ) : ℂ) ^ ρ / ρ)‖ ≤
        C * x * Real.log x ^ 2 / T) ∧
    (∃ (A : ℝ) (B : ℕ) (C : ℝ), A ≤ 18 / 5 ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
      ∑ ρ ∈ (Zf T).filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ) ≤
        C * T ^ (A * (1 - σ)) * Real.log T ^ B) ∧
    (∀ M : ℝ, ∀ᶠ T : ℝ in atTop, ∀ ρ ∈ Zf T,
      ρ.re ≤ 1 - M * Real.log (Real.log T) / Real.log T)

/-- One zero's contribution to a short interval. -/
theorem zero_term_le {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) {ρ : ℂ} (hρ0 : 0 < ρ.re)
    (hρ1 : ρ.re ≤ 1) :
    ‖(((x + y : ℝ) : ℂ) ^ ρ - ((x : ℝ) : ℂ) ^ ρ) / ρ‖ ≤ y * x ^ (ρ.re - 1) := by
  have hint : ∫ t in x..(x + y), ((t : ℂ) ^ (ρ - 1)) =
      (((x + y : ℝ) : ℂ) ^ ρ - ((x : ℝ) : ℂ) ^ ρ) / ρ := by
    have h := integral_cpow (a := x) (b := x + y) (r := ρ - 1) (Or.inl (by simp; linarith))
    simpa using h
  rw [← hint]
  have hbound : ∀ t ∈ Set.uIoc x (x + y), ‖((t : ℂ) ^ (ρ - 1))‖ ≤ x ^ (ρ.re - 1) := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    have ht0 : 0 < t := lt_trans hx ht.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [Complex.sub_re, Complex.one_re]
    exact Real.rpow_le_rpow_of_nonpos hx ht.1.le (by linarith)
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  calc ‖∫ t in x..(x + y), ((t : ℂ) ^ (ρ - 1))‖ ≤ x ^ (ρ.re - 1) * |x + y - x| := this
    _ = y * x ^ (ρ.re - 1) := by
      rw [show x + y - x = y by ring, abs_of_nonneg hy]; ring

/-- Bucket bound: x^{β−1} ≤ e·x^{⌊βJ⌋/J − 1} when log x ≤ J. -/
lemma bucket_le {x β : ℝ} {J : ℕ} (hx : 1 ≤ x) (hJ : 1 ≤ J) (hJx : Real.log x ≤ J)
    (hβ0 : 0 ≤ β) :
    x ^ (β - 1) ≤ Real.exp 1 * x ^ ((⌊β * J⌋₊ : ℝ) / J - 1) := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hx0 : 0 < x := by linarith
  have hlt : β * J < ⌊β * J⌋₊ + 1 := Nat.lt_floor_add_one _
  have hβ : β ≤ ((⌊β * J⌋₊ : ℝ) + 1) / J := by
    rw [le_div_iff₀ hJ0]; linarith
  have h1 : x ^ (β - 1) ≤ x ^ (((⌊β * J⌋₊ : ℝ) + 1) / J - 1) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h2 : x ^ (((⌊β * J⌋₊ : ℝ) + 1) / J - 1) =
      x ^ ((1 : ℝ) / J) * x ^ ((⌊β * J⌋₊ : ℝ) / J - 1) := by
    rw [← Real.rpow_add hx0]; congr 1; field_simp; ring
  have h3 : x ^ ((1 : ℝ) / J) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hx0, Real.exp_le_exp]
    rw [mul_one_div, div_le_one hJ0]; exact hJx
  rw [h2] at h1
  calc x ^ (β - 1) ≤ x ^ ((1 : ℝ) / J) * x ^ ((⌊β * J⌋₊ : ℝ) / J - 1) := h1
    _ ≤ Real.exp 1 * x ^ ((⌊β * J⌋₊ : ℝ) / J - 1) := by
      gcongr

/-- Layer-cake bound for Σ m·x^{β−1} over a finite zero set obeying a density bound. -/
lemma zero_sum_le (Z : Finset ℂ) (m : ℂ → ℕ) {x T A D τ η : ℝ} {J : ℕ}
    (hx : 1 ≤ x) (hJ : 1 ≤ J) (hJx : Real.log x ≤ J) (hT : T = x ^ τ) (hτ : 0 ≤ τ)
    (hD : 0 ≤ D) (hη : 0 ≤ η) (hδ : 0 < 1 - τ * A)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1) (hfree : ∀ ρ ∈ Z, ρ.re ≤ 1 - η)
    (hdens : ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
      ∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ) ≤ D * T ^ (A * (1 - σ))) :
    ∑ ρ ∈ Z, (m ρ : ℝ) * x ^ (ρ.re - 1) ≤
      (J + 1) * (Real.exp 1 * D * x ^ (-((1 - τ * A) * η))) := by
  have hx0 : 0 < x := by linarith
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  set δ := 1 - τ * A with hδdef
  let g : ℂ → ℕ := fun ρ => ⌊ρ.re * J⌋₊
  -- step 1: bucket each term
  have hstep1 : ∑ ρ ∈ Z, (m ρ : ℝ) * x ^ (ρ.re - 1) ≤
      ∑ ρ ∈ Z, (m ρ : ℝ) * (Real.exp 1 * x ^ ((g ρ : ℝ) / J - 1)) := by
    apply sum_le_sum; intro ρ hρ
    exact mul_le_mul_of_nonneg_left (bucket_le hx hJ hJx (hZ ρ hρ).1.le) (by positivity)
  -- step 2: regroup by bucket
  have hmaps : ∀ ρ ∈ Z, g ρ ∈ range (J + 1) := by
    intro ρ hρ
    rw [mem_range, Nat.lt_succ_iff]
    apply Nat.floor_le_of_le
    have := (hZ ρ hρ).2
    nlinarith
  -- step 3: bound each bucket
  have hbucket : ∀ j ∈ range (J + 1),
      ∑ ρ ∈ Z with g ρ = j, (m ρ : ℝ) * (Real.exp 1 * x ^ ((g ρ : ℝ) / J - 1)) ≤
        Real.exp 1 * D * x ^ (-(δ * η)) := by
    intro j _
    have hrw : ∑ ρ ∈ Z with g ρ = j, (m ρ : ℝ) * (Real.exp 1 * x ^ ((g ρ : ℝ) / J - 1)) =
        Real.exp 1 * x ^ ((j : ℝ) / J - 1) * ∑ ρ ∈ Z with g ρ = j, (m ρ : ℝ) := by
      rw [mul_sum]; apply sum_congr rfl; intro ρ hρ
      rw [(mem_filter.mp hρ).2]; ring
    rw [hrw]
    by_cases hne : (Z.filter (fun ρ => g ρ = j)).Nonempty
    · obtain ⟨ρ0, hρ0⟩ := hne
      obtain ⟨hρ0Z, hgj⟩ := mem_filter.mp hρ0
      set s : ℝ := (j : ℝ) / J with hsdef
      have hs0 : 0 ≤ s := by positivity
      have hsβ : s ≤ ρ0.re := by
        rw [hsdef, div_le_iff₀ hJ0, ← hgj]
        exact Nat.floor_le (by have := (hZ ρ0 hρ0Z).1; positivity)
      have hs1 : s ≤ 1 - η := le_trans hsβ (hfree ρ0 hρ0Z)
      have hs1' : s ≤ 1 := by linarith
      have hsub : ∑ ρ ∈ Z with g ρ = j, (m ρ : ℝ) ≤
          ∑ ρ ∈ Z.filter (fun ρ => s ≤ ρ.re), (m ρ : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro ρ hρ
          obtain ⟨hρZ, hg⟩ := mem_filter.mp hρ
          refine mem_filter.mpr ⟨hρZ, ?_⟩
          rw [hsdef, div_le_iff₀ hJ0, ← hg]
          exact Nat.floor_le (by have := (hZ ρ hρZ).1; positivity)
        · intros; positivity
      have hN := le_trans hsub (hdens s hs0 hs1')
      have hpow : x ^ (s - 1) * T ^ (A * (1 - s)) = x ^ (-(δ * (1 - s))) := by
        rw [hT, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]; congr 1; rw [hδdef]; ring
      have hmono : x ^ (-(δ * (1 - s))) ≤ x ^ (-(δ * η)) :=
        Real.rpow_le_rpow_of_exponent_le hx (by nlinarith)
      calc Real.exp 1 * x ^ (s - 1) * ∑ ρ ∈ Z with g ρ = j, (m ρ : ℝ)
          ≤ Real.exp 1 * x ^ (s - 1) * (D * T ^ (A * (1 - s))) :=
            mul_le_mul_of_nonneg_left hN (by positivity)
        _ = Real.exp 1 * D * (x ^ (s - 1) * T ^ (A * (1 - s))) := by ring
        _ = Real.exp 1 * D * x ^ (-(δ * (1 - s))) := by rw [hpow]
        _ ≤ Real.exp 1 * D * x ^ (-(δ * η)) := by gcongr
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, mul_zero]
      positivity
  calc ∑ ρ ∈ Z, (m ρ : ℝ) * x ^ (ρ.re - 1)
      ≤ ∑ j ∈ range (J + 1), ∑ ρ ∈ Z with g ρ = j,
          (m ρ : ℝ) * (Real.exp 1 * x ^ ((g ρ : ℝ) / J - 1)) :=
        le_trans hstep1 (le_of_eq (sum_fiberwise_of_maps_to hmaps _).symm)
    _ ≤ ∑ j ∈ range (J + 1), Real.exp 1 * D * x ^ (-(δ * η)) := sum_le_sum hbucket
    _ = (J + 1) * (Real.exp 1 * D * x ^ (-(δ * η))) := by
      rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- The explicit formula at x and x+y, plus a small zero sum, give ψ(x+y) − ψ(x) ≥ y/4. -/
lemma core_step (Z : Finset ℂ) (m : ℂ → ℕ) {x y E0 E1 : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1)
    (h1 : ‖(((ψ (x + y) - (x + y) : ℝ)) : ℂ) +
      ∑ ρ ∈ Z, (m ρ : ℂ) * ((((x + y : ℝ)) : ℂ) ^ ρ / ρ)‖ ≤ E1)
    (h0 : ‖(((ψ x - x : ℝ)) : ℂ) + ∑ ρ ∈ Z, (m ρ : ℂ) * (((x : ℝ) : ℂ) ^ ρ / ρ)‖ ≤ E0)
    (hE : E1 + E0 ≤ y / 2) (hS : ∑ ρ ∈ Z, (m ρ : ℝ) * x ^ (ρ.re - 1) ≤ 1 / 4) :
    y / 4 ≤ ψ (x + y) - ψ x := by
  set S1 := ∑ ρ ∈ Z, (m ρ : ℂ) * ((((x + y : ℝ)) : ℂ) ^ ρ / ρ) with hS1
  set S0 := ∑ ρ ∈ Z, (m ρ : ℂ) * (((x : ℝ) : ℂ) ^ ρ / ρ) with hS0
  have hD : ‖S1 - S0‖ ≤ y * ∑ ρ ∈ Z, (m ρ : ℝ) * x ^ (ρ.re - 1) := by
    rw [hS1, hS0, ← sum_sub_distrib, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun ρ hρ => ?_)
    rw [← mul_sub, ← sub_div, norm_mul, Complex.norm_natCast]
    have := zero_term_le hx hy (hZ ρ hρ).1 (hZ ρ hρ).2.le
    calc (m ρ : ℝ) * ‖(((x + y : ℝ) : ℂ) ^ ρ - ((x : ℝ) : ℂ) ^ ρ) / ρ‖
        ≤ (m ρ : ℝ) * (y * x ^ (ρ.re - 1)) := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      _ = y * ((m ρ : ℝ) * x ^ (ρ.re - 1)) := by ring
  have hid : (((ψ (x + y) - ψ x - y : ℝ)) : ℂ) =
      ((((ψ (x + y) - (x + y) : ℝ)) : ℂ) + S1) - ((((ψ x - x : ℝ)) : ℂ) + S0) - (S1 - S0) := by
    push_cast; ring
  have habs : |ψ (x + y) - ψ x - y| ≤ E1 + E0 + y * (1 / 4) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hid]
    have hyS := mul_le_mul_of_nonneg_left hS hy
    calc _ ≤ ‖((((ψ (x + y) - (x + y) : ℝ)) : ℂ) + S1) - ((((ψ x - x : ℝ)) : ℂ) + S0)‖ +
          ‖S1 - S0‖ := norm_sub_le _ _
      _ ≤ ‖(((ψ (x + y) - (x + y) : ℝ)) : ℂ) + S1‖ + ‖(((ψ x - x : ℝ)) : ℂ) + S0‖ +
          ‖S1 - S0‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ E1 + E0 + y * (1 / 4) := by linarith
  linarith [neg_abs_le (ψ (x + y) - ψ x - y)]

/-- J'·e·C·L^B / L^{B+3} ≤ 1/4 once L ≥ 72·C + 1 and J' ≤ 6L. -/
lemma zero_tail_le {L C J' : ℝ} (B : ℕ) (hL : 1 ≤ L) (hC : 0 ≤ C) (hJ : J' ≤ 6 * L)
    (hJ0 : 0 ≤ J') (hLC : 72 * C + 1 ≤ L) :
    J' * (Real.exp 1 * (C * L ^ B) * (L ^ (B + 3))⁻¹) ≤ 1 / 4 := by
  have hL0 : 0 < L := by linarith
  have hLB : 0 < L ^ B := pow_pos hL0 B
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; norm_num at this; linarith
  have heq : J' * (Real.exp 1 * (C * L ^ B) * (L ^ (B + 3))⁻¹) = J' * Real.exp 1 * C / L ^ 3 := by
    rw [pow_add, mul_inv]
    calc J' * (Real.exp 1 * (C * L ^ B) * ((L ^ B)⁻¹ * (L ^ 3)⁻¹))
        = J' * Real.exp 1 * C * (L ^ 3)⁻¹ * (L ^ B * (L ^ B)⁻¹) := by ring
      _ = J' * Real.exp 1 * C / L ^ 3 := by rw [mul_inv_cancel₀ hLB.ne', mul_one, div_eq_mul_inv]
  rw [heq, div_le_iff₀ (by positivity)]
  have h1 : J' * Real.exp 1 ≤ 6 * L * 3 := mul_le_mul hJ he (Real.exp_pos 1).le (by linarith)
  have h2 : J' * Real.exp 1 * C ≤ 6 * L * 3 * C := mul_le_mul_of_nonneg_right h1 hC
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have h3 : 72 * C ≤ L ^ 2 := by linarith
  have h4 : L * (72 * C) ≤ L * L ^ 2 := mul_le_mul_of_nonneg_left h3 hL0.le
  have h5 : L ^ 3 = L * L ^ 2 := by ring
  nlinarith

/-- Ingham-type short-interval theorem (exponent 37/50) from the classical inputs. -/
theorem PsiSP_of_classical (h : ClassicalInputs) : PsiSP := by
  obtain ⟨Zf, m, hZ, ⟨C1, hEF⟩, ⟨A, B, C2, hA, hZD⟩, hZFR⟩ := h
  obtain ⟨C1', hC1'⟩ : ∃ C : ℝ, C = max C1 0 := ⟨_, rfl⟩
  obtain ⟨C2', hC2'⟩ : ∃ C : ℝ, C = max C2 0 := ⟨_, rfl⟩
  have hC1a : C1 ≤ C1' := hC1' ▸ le_max_left _ _
  have hC1b : 0 ≤ C1' := hC1' ▸ le_max_right _ _
  have hC2a : C2 ≤ C2' := hC2' ▸ le_max_left _ _
  have hC2b : 0 ≤ C2' := hC2' ▸ le_max_right _ _
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 135 * ((B : ℝ) + 3) / 14 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hTt : Tendsto (fun x : ℝ => x ^ (27 / 100 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have ev1 : ∀ᶠ x : ℝ in atTop, 2 ≤ x := eventually_ge_atTop 2
  have ev2 : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ (27 / 100 : ℝ) := hTt.eventually_ge_atTop 2
  have ev3 := hTt.eventually (hZFR M)
  have ev4 : ∀ᶠ x : ℝ in atTop, 72 * C2' + 1 ≤ Real.log (x ^ (27 / 100 : ℝ)) :=
    (tendsto_log_atTop.comp hTt).eventually_ge_atTop _
  have ev5 : ∀ᶠ x : ℝ in atTop,
      ‖Real.log x ^ (2 : ℝ)‖ ≤ (1 / (32 * C1' + 1)) * ‖x ^ (1 / 100 : ℝ)‖ :=
    (isLittleO_log_rpow_rpow_atTop 2 (by norm_num)).bound (by positivity)
  obtain ⟨X, hX⟩ := eventually_atTop.mp (ev1.and (ev2.and (ev3.and (ev4.and ev5))))
  refine ⟨1 / 4, by norm_num, X, ?_⟩
  intro x hxX y hy1 hy2
  obtain ⟨hx2, hT2, hfree, hLbig, hlog2⟩ := hX x hxX
  set T := x ^ (27 / 100 : ℝ) with hTdef
  set L := Real.log T with hLdef
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hT0 : 0 < T := by linarith
  have hy0 : 0 ≤ y := le_trans (Real.rpow_pos_of_pos hx0 _).le hy1
  have hTx : T ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (27 / 100 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hLx : L = 27 / 100 * Real.log x := by rw [hLdef, hTdef, Real.log_rpow hx0]
  have hL1 : 1 ≤ L := le_trans (by linarith) hLbig
  -- the explicit-formula error
  have hlog2' : Real.log x ^ 2 ≤ 1 / (32 * C1' + 1) * x ^ (1 / 100 : ℝ) := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogx.le _),
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hx0 _).le, Real.rpow_two] at hlog2
    exact hlog2
  have hxT : x / T = x ^ (73 / 100 : ℝ) := by
    rw [div_eq_iff hT0.ne', hTdef, ← Real.rpow_add hx0]; norm_num
  have hy74 : x ^ (73 / 100 : ℝ) * x ^ (1 / 100 : ℝ) ≤ y := by
    have : (73 / 100 : ℝ) + 1 / 100 = 37 / 50 := by norm_num
    rw [← Real.rpow_add hx0, this]; exact hy1
  have hlxy0 : 0 ≤ Real.log (x + y) := Real.log_nonneg (by linarith)
  have hlxy : Real.log (x + y) ≤ 2 * Real.log x := by
    have : Real.log (x + y) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hx0.ne'] at this
    have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
    linarith
  have hQ1 : (x + y) * Real.log (x + y) ^ 2 / T ≤ 8 * (x / T) * Real.log x ^ 2 := by
    have hsq : Real.log (x + y) ^ 2 ≤ (2 * Real.log x) ^ 2 := pow_le_pow_left₀ hlxy0 hlxy 2
    have : (x + y) * Real.log (x + y) ^ 2 ≤ 8 * x * Real.log x ^ 2 := by
      calc (x + y) * Real.log (x + y) ^ 2 ≤ (2 * x) * (2 * Real.log x) ^ 2 :=
            mul_le_mul (by linarith) hsq (by positivity) (by linarith)
        _ = 8 * x * Real.log x ^ 2 := by ring
    calc (x + y) * Real.log (x + y) ^ 2 / T ≤ 8 * x * Real.log x ^ 2 / T :=
          div_le_div_of_nonneg_right this hT0.le
      _ = 8 * (x / T) * Real.log x ^ 2 := by ring
  have hQ0 : x * Real.log x ^ 2 / T ≤ 8 * (x / T) * Real.log x ^ 2 := by
    rw [show x * Real.log x ^ 2 / T = (x / T) * Real.log x ^ 2 by ring]
    have : 0 ≤ (x / T) * Real.log x ^ 2 := by positivity
    linarith
  have hE : C1 * (x + y) * Real.log (x + y) ^ 2 / T + C1 * x * Real.log x ^ 2 / T ≤ y / 2 := by
    have e1 : C1 * (x + y) * Real.log (x + y) ^ 2 / T ≤ C1' * (8 * (x / T) * Real.log x ^ 2) := by
      rw [show C1 * (x + y) * Real.log (x + y) ^ 2 / T =
        C1 * ((x + y) * Real.log (x + y) ^ 2 / T) by ring]
      calc _ ≤ C1' * ((x + y) * Real.log (x + y) ^ 2 / T) :=
            mul_le_mul_of_nonneg_right hC1a (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hQ1 hC1b
    have e0 : C1 * x * Real.log x ^ 2 / T ≤ C1' * (8 * (x / T) * Real.log x ^ 2) := by
      rw [show C1 * x * Real.log x ^ 2 / T = C1 * (x * Real.log x ^ 2 / T) by ring]
      calc _ ≤ C1' * (x * Real.log x ^ 2 / T) := mul_le_mul_of_nonneg_right hC1a (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hQ0 hC1b
    have key : 16 * C1' * (x / T) * Real.log x ^ 2 ≤ y / 2 := by
      rw [hxT]
      have hpos : 0 < 32 * C1' + 1 := by linarith
      have h1 : 16 * C1' * x ^ (73 / 100 : ℝ) * Real.log x ^ 2 ≤
          16 * C1' * x ^ (73 / 100 : ℝ) * (1 / (32 * C1' + 1) * x ^ (1 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog2' (by positivity)
      have h2 : 16 * C1' * (1 / (32 * C1' + 1)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ hpos]; linarith
      have h3 : 16 * C1' * x ^ (73 / 100 : ℝ) * (1 / (32 * C1' + 1) * x ^ (1 / 100 : ℝ)) =
          (16 * C1' * (1 / (32 * C1' + 1))) * (x ^ (73 / 100 : ℝ) * x ^ (1 / 100 : ℝ)) := by ring
      have h4 : (16 * C1' * (1 / (32 * C1' + 1))) * (x ^ (73 / 100 : ℝ) * x ^ (1 / 100 : ℝ)) ≤
          1 / 2 * y := mul_le_mul h2 hy74 (by positivity) (by norm_num)
      linarith
    linarith
  -- the zero sum
  set J := ⌈Real.log x⌉₊ with hJdef
  have hJ1 : 1 ≤ J := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hlogx)
  have hJx : Real.log x ≤ J := Nat.le_ceil _
  have hJlt : (J : ℝ) < Real.log x + 1 := Nat.ceil_lt_add_one hlogx.le
  have hη : 0 ≤ M * Real.log L / L := div_nonneg (mul_nonneg hM0 (Real.log_nonneg hL1)) (by linarith)
  have hδ : 0 < 1 - 27 / 100 * A := by linarith
  have hdens : ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
      ∑ ρ ∈ (Zf T).filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ) ≤ C2' * L ^ B * T ^ (A * (1 - σ)) := by
    intro σ h0 h1
    have hz := hZD T hT2 σ h0 h1
    have hnn : 0 ≤ T ^ (A * (1 - σ)) * L ^ B :=
      mul_nonneg (Real.rpow_nonneg hT0.le _) (pow_nonneg (by linarith) B)
    have := mul_le_mul_of_nonneg_right hC2a hnn
    calc _ ≤ C2 * T ^ (A * (1 - σ)) * Real.log T ^ B := hz
      _ = C2 * (T ^ (A * (1 - σ)) * L ^ B) := by rw [hLdef]; ring
      _ ≤ C2' * (T ^ (A * (1 - σ)) * L ^ B) := this
      _ = C2' * L ^ B * T ^ (A * (1 - σ)) := by ring
  have hS := zero_sum_le (Zf T) m (x := x) (T := T) (A := A) (D := C2' * L ^ B)
    (τ := 27 / 100) (η := M * Real.log L / L) (J := J) hx1 hJ1 hJx hTdef (by norm_num)
    (mul_nonneg hC2b (pow_nonneg (by linarith) B)) hη hδ (fun ρ hρ => hZ T ρ hρ) hfree hdens
  have hstepa : x ^ (-((1 - 27 / 100 * A) * (M * Real.log L / L))) ≤
      x ^ (-((7 / 250 : ℝ) * (M * Real.log L / L))) := by
    apply Real.rpow_le_rpow_of_exponent_le hx1
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 27 / 100 * A - 7 / 250) hη
    linarith
  have hstepb : x ^ (-((7 / 250 : ℝ) * (M * Real.log L / L))) = (L ^ (B + 3))⁻¹ := by
    have hlx : Real.log x = 100 / 27 * L := by linarith
    have hL0 : 0 < L := by linarith
    rw [Real.rpow_def_of_pos hx0]
    have harg : Real.log x * (-((7 / 250 : ℝ) * (M * Real.log L / L))) =
        -(((B + 3 : ℕ) : ℝ) * Real.log L) := by
      rw [hlx, hM]; push_cast; field_simp; ring
    rw [harg, Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
  have hzero : ∑ ρ ∈ Zf T, (m ρ : ℝ) * x ^ (ρ.re - 1) ≤ 1 / 4 := by
    have hJ0 : (0 : ℝ) ≤ (J : ℝ) + 1 := by positivity
    have hcoef : 0 ≤ Real.exp 1 * (C2' * L ^ B) :=
      mul_nonneg (Real.exp_pos 1).le (mul_nonneg hC2b (pow_nonneg (by linarith) B))
    calc _ ≤ ((J : ℝ) + 1) * (Real.exp 1 * (C2' * L ^ B) *
          x ^ (-((1 - 27 / 100 * A) * (M * Real.log L / L)))) := hS
      _ ≤ ((J : ℝ) + 1) * (Real.exp 1 * (C2' * L ^ B) * (L ^ (B + 3))⁻¹) := by
          rw [← hstepb]; gcongr
      _ ≤ 1 / 4 := zero_tail_le B hL1 hC2b (by linarith) hJ0 hLbig
  have hcore := core_step (Zf T) m hx0 hy0 (fun ρ hρ => hZ T ρ hρ)
    (hEF (x + y) (by linarith) T hT2 (by linarith)) (hEF x hx2 T hT2 hTx) hE hzero
  linarith


end Ingham

/-- H2 rests exactly on `ClassicalInputs`. -/
theorem H2_of_classical (h : ClassicalInputs) : H2 := H2_of_PsiSP (PsiSP_of_classical h)

end OMA.E1095.H2
end

section

/-!
# Split of `ClassicalInputs` into four independent statements about the zeros of ζ

This file is meant to be appended after `H2All.lean` (it uses `ClassicalInputs` from there).

The zero family is fixed concretely: `Zf T` is the (finite) set of nontrivial zeros of `riemannZeta` with
`|Im ρ| ≤ T`, and `zmult ρ` is the analytic order of `riemannZeta` at `ρ`. `Zf` is defined with a dite on finiteness
so that it is a `Finset` without first proving finiteness; every piece below is proved with the true finiteness.

Pieces:
* `PieceEF`  truncated explicit formula (Riemann–von Mangoldt), error `C·x·log²x/T` for `2 ≤ T ≤ x`;
* `PieceNT`  total count `N(T) ≤ C·T·log T`;
* `PieceZD`  zero density `N(σ, T) ≤ C·T^{A(1−σ)}·log^B T` for `1/2 ≤ σ ≤ 1`, with `A ≤ 18/5`;
* `PieceZFR` zero-free region `β ≤ 1 − M·log log|γ|/log|γ|` for every `M`, for `|γ|` large (Chudakov/VK).
-/

open Filter Real Finset Chebyshev

namespace OMA.E1095.H2

/-- Nontrivial zeros of ζ with `|Im ρ| ≤ T`. -/
def zeroSet (T : ℝ) : Set ℂ :=
  {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}

open Classical in
/-- `zeroSet T` as a `Finset` (empty if it were infinite, which does not happen). -/
noncomputable def Zf (T : ℝ) : Finset ℂ :=
  if h : (zeroSet T).Finite then h.toFinset else ∅

/-- Multiplicity of a zero of ζ. -/
noncomputable def zmult (ρ : ℂ) : ℕ := (analyticOrderAt riemannZeta ρ).toNat

/-- Truncated explicit formula. -/
def PieceEF : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ T : ℝ, 2 ≤ T → T ≤ x →
    ‖(((ψ x - x : ℝ)) : ℂ) + ∑ ρ ∈ Zf T, (zmult ρ : ℂ) * (((x : ℝ) : ℂ) ^ ρ / ρ)‖ ≤
      C * x * Real.log x ^ 2 / T

/-- Total zero count `N(T) ≪ T log T`. -/
def PieceNT : Prop :=
  ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∑ ρ ∈ Zf T, (zmult ρ : ℝ) ≤ C * T * Real.log T

/-- Zero density on `1/2 ≤ σ ≤ 1` with exponent `A ≤ 18/5` (Ingham: `A = 3`). -/
def PieceZD : Prop :=
  ∃ (A : ℝ) (B : ℕ) (C : ℝ), A ≤ 18 / 5 ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
    ∑ ρ ∈ (Zf T).filter (fun ρ => σ ≤ ρ.re), (zmult ρ : ℝ) ≤
      C * T ^ (A * (1 - σ)) * Real.log T ^ B

/-- Zero-free region beating every multiple of `log log t / log t` (Chudakov; implied by Vinogradov–Korobov). -/
def PieceZFR : Prop :=
  ∀ M : ℝ, ∃ T0 : ℝ, ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → T0 ≤ |ρ.im| →
    ρ.re ≤ 1 - M * Real.log (Real.log |ρ.im|) / Real.log |ρ.im|

lemma mem_zeroSet_of_mem_Zf {T : ℝ} {ρ : ℂ} (h : ρ ∈ Zf T) : ρ ∈ zeroSet T := by
  unfold Zf at h
  split_ifs at h with hf
  · exact hf.mem_toFinset.mp h
  · simp at h

lemma Zf_eq_empty {T : ℝ} (h : ¬ (zeroSet T).Finite) : Zf T = ∅ := by
  unfold Zf; simp [h]

lemma zeroSet_mono {T T' : ℝ} (h : T ≤ T') : zeroSet T ⊆ zeroSet T' := by
  intro ρ ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, h4.trans h⟩

/-- `L^b ≤ 2^B·L^B` for `L ≥ 1/2`, `b ≤ B`. -/
lemma pow_le_two_pow_mul {L : ℝ} (hL : 1 / 2 ≤ L) {b B : ℕ} (hb : b ≤ B) :
    L ^ b ≤ 2 ^ B * L ^ B := by
  rcases le_or_gt 1 L with h1 | h1
  · calc L ^ b ≤ L ^ B := pow_le_pow_right₀ h1 hb
      _ ≤ 2 ^ B * L ^ B := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  · have h0 : 0 ≤ L := by linarith
    have hLb : L ^ b ≤ 1 := pow_le_one₀ h0 h1.le
    have : 1 ≤ 2 ^ B * L ^ B := by
      rw [← mul_pow]; exact one_le_pow₀ (by linarith)
    linarith

lemma ZD_full (hNT : PieceNT) (hZD : PieceZD) :
    ∃ (A : ℝ) (B : ℕ) (C : ℝ), A ≤ 18 / 5 ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
      ∑ ρ ∈ (Zf T).filter (fun ρ => σ ≤ ρ.re), (zmult ρ : ℝ) ≤
        C * T ^ (A * (1 - σ)) * Real.log T ^ B := by
  obtain ⟨C1, hC1⟩ := hNT
  obtain ⟨A, B, C, hA, hC⟩ := hZD
  refine ⟨max A 2, max B 1, (|C| + |C1|) * 2 ^ (max B 1), max_le hA (by norm_num), ?_⟩
  intro T hT σ hσ0 hσ1
  set B' := max B 1
  set A' := max A 2
  have hT1 : 1 ≤ T := by linarith
  have hL : 1 / 2 ≤ Real.log T := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    linarith
  have hL0 : 0 ≤ Real.log T := by linarith
  have hS0 : 0 ≤ ∑ ρ ∈ (Zf T).filter (fun ρ => σ ≤ ρ.re), (zmult ρ : ℝ) :=
    sum_nonneg (fun _ _ => by positivity)
  have hP0 : 0 ≤ T ^ (A' * (1 - σ)) := by positivity
  have hQ0 : 0 ≤ 2 ^ B' * Real.log T ^ B' := by positivity
  rcases le_or_gt (1 / 2) σ with hσ | hσ
  · have h1 := hC T hT σ hσ hσ1
    have hpow : T ^ (A * (1 - σ)) ≤ T ^ (A' * (1 - σ)) :=
      Real.rpow_le_rpow_of_exponent_le hT1 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    have hlog : Real.log T ^ B ≤ 2 ^ B' * Real.log T ^ B' := pow_le_two_pow_mul hL (le_max_left _ _)
    calc _ ≤ C * T ^ (A * (1 - σ)) * Real.log T ^ B := h1
      _ ≤ |C| * (T ^ (A * (1 - σ)) * Real.log T ^ B) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (T ^ (A' * (1 - σ)) * (2 ^ B' * Real.log T ^ B')) := by
          gcongr
      _ ≤ (|C| + |C1|) * 2 ^ B' * T ^ (A' * (1 - σ)) * Real.log T ^ B' := by
          have : |C| * (T ^ (A' * (1 - σ)) * (2 ^ B' * Real.log T ^ B')) =
              |C| * 2 ^ B' * T ^ (A' * (1 - σ)) * Real.log T ^ B' := by ring
          rw [this]
          have : 0 ≤ |C1| * 2 ^ B' * T ^ (A' * (1 - σ)) * Real.log T ^ B' := by positivity
          nlinarith
  · have hsub : ∑ ρ ∈ (Zf T).filter (fun ρ => σ ≤ ρ.re), (zmult ρ : ℝ) ≤
        ∑ ρ ∈ Zf T, (zmult ρ : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    have h1 := hC1 T hT
    have hpow : T ≤ T ^ (A' * (1 - σ)) := by
      conv_lhs => rw [← Real.rpow_one T]
      apply Real.rpow_le_rpow_of_exponent_le hT1
      have : (2 : ℝ) ≤ A' := le_max_right _ _
      nlinarith
    have hlog : Real.log T ^ 1 ≤ 2 ^ B' * Real.log T ^ B' :=
      pow_le_two_pow_mul hL (le_max_right _ _)
    rw [pow_one] at hlog
    calc _ ≤ C1 * T * Real.log T := hsub.trans h1
      _ ≤ |C1| * (T * Real.log T) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self C1) (by positivity)
      _ ≤ |C1| * (T ^ (A' * (1 - σ)) * (2 ^ B' * Real.log T ^ B')) := by
          gcongr
      _ ≤ (|C| + |C1|) * 2 ^ B' * T ^ (A' * (1 - σ)) * Real.log T ^ B' := by
          have : |C1| * (T ^ (A' * (1 - σ)) * (2 ^ B' * Real.log T ^ B')) =
              |C1| * 2 ^ B' * T ^ (A' * (1 - σ)) * Real.log T ^ B' := by ring
          rw [this]
          have : 0 ≤ |C| * 2 ^ B' * T ^ (A' * (1 - σ)) * Real.log T ^ B' := by positivity
          nlinarith

/-- `log log u / log u` is antitone on `[e^e, ∞)`. -/
lemma loglog_div_antitone {u v : ℝ} (hu : Real.exp (Real.exp 1) ≤ u) (huv : u ≤ v) :
    Real.log (Real.log v) / Real.log v ≤ Real.log (Real.log u) / Real.log u := by
  have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu
  have hlu : Real.exp 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]; exact hu
  have hlv : Real.log u ≤ Real.log v := Real.log_le_log hu0 huv
  exact Real.log_div_self_antitoneOn (Set.mem_Ici.mpr hlu)
    (Set.mem_Ici.mpr (hlu.trans hlv)) hlv

lemma loglog_div_nonneg {u : ℝ} (hu : Real.exp (Real.exp 1) ≤ u) :
    0 ≤ Real.log (Real.log u) / Real.log u := by
  have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu
  have hlu : Real.exp 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]; exact hu
  have h1 : 1 ≤ Real.log u := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hlu
  apply div_nonneg _ (by linarith)
  exact Real.log_nonneg h1

lemma loglog_div_tendsto :
    Tendsto (fun T : ℝ => Real.log (Real.log T) / Real.log T) atTop (nhds 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h
  exact h.comp Real.tendsto_log_atTop

lemma ZFR_family (hZ : PieceZFR) : ∀ M : ℝ, ∀ᶠ T : ℝ in atTop, ∀ ρ ∈ Zf T,
    ρ.re ≤ 1 - M * Real.log (Real.log T) / Real.log T := by
  intro M
  set M' := max M 0
  obtain ⟨T0, hT0⟩ := hZ M'
  set T1 := max T0 (Real.exp (Real.exp 1))
  have hT1e : Real.exp (Real.exp 1) ≤ T1 := le_max_right _ _
  -- reduce `M` to `M' ≥ 0`
  have hMM : ∀ T : ℝ, Real.exp (Real.exp 1) ≤ T →
      1 - M' * Real.log (Real.log T) / Real.log T ≤ 1 - M * Real.log (Real.log T) / Real.log T := by
    intro T hT
    have h0 := loglog_div_nonneg hT
    rw [mul_div_assoc, mul_div_assoc]
    have : M * (Real.log (Real.log T) / Real.log T) ≤ M' * (Real.log (Real.log T) / Real.log T) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    linarith
  by_cases hfin : (zeroSet T1).Finite
  · -- low zeros: a uniform gap ε from the line 1
    obtain ⟨ε, hε, hεS⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ zeroSet T1, ρ.re ≤ 1 - ε := by
      rcases (hfin.toFinset).eq_empty_or_nonempty with he | hne
      · refine ⟨1, one_pos, fun ρ hρ => ?_⟩
        have : ρ ∈ hfin.toFinset := hfin.mem_toFinset.mpr hρ
        rw [he] at this; simp at this
      · obtain ⟨ρ0, hρ0, hmax⟩ := hfin.toFinset.exists_max_image (fun ρ => ρ.re) hne
        have h0 := hfin.mem_toFinset.mp hρ0
        refine ⟨1 - ρ0.re, by linarith [h0.2.2.1], fun ρ hρ => ?_⟩
        have := hmax ρ (hfin.mem_toFinset.mpr hρ)
        linarith
    have hev : ∀ᶠ T : ℝ in atTop, M' * (Real.log (Real.log T) / Real.log T) < ε := by
      have h := loglog_div_tendsto.const_mul M'
      rw [mul_zero] at h
      exact h.eventually (gt_mem_nhds hε)
    filter_upwards [hev, eventually_ge_atTop T1] with T hTε hT ρ hρ
    have hTe : Real.exp (Real.exp 1) ≤ T := hT1e.trans hT
    refine le_trans ?_ (hMM T hTe)
    obtain ⟨hz, hre0, hre1, him⟩ := mem_zeroSet_of_mem_Zf hρ
    rcases le_or_gt |ρ.im| T1 with hlow | hhigh
    · have := hεS ρ ⟨hz, hre0, hre1, hlow⟩
      rw [mul_div_assoc]; linarith
    · have hT0' : T0 ≤ |ρ.im| := (le_max_left _ _).trans hhigh.le
      have h1 := hT0 ρ hz hre0 hre1 hT0'
      have hγe : Real.exp (Real.exp 1) ≤ |ρ.im| := hT1e.trans hhigh.le
      have hmono := loglog_div_antitone hγe him
      have hM0 : 0 ≤ M' := le_max_right _ _
      rw [mul_div_assoc] at h1 ⊢
      have : M' * (Real.log (Real.log T) / Real.log T) ≤
          M' * (Real.log (Real.log |ρ.im|) / Real.log |ρ.im|) :=
        mul_le_mul_of_nonneg_left hmono hM0
      linarith
  · -- if `zeroSet T1` were infinite, `Zf T` is empty for `T ≥ T1`
    filter_upwards [eventually_ge_atTop T1] with T hT ρ hρ
    have hinf : ¬ (zeroSet T).Finite := fun h => hfin (h.subset (zeroSet_mono hT))
    rw [Zf_eq_empty hinf] at hρ
    simp at hρ

/-- The glue: the four pieces give `ClassicalInputs` (hence `H2` via `H2_of_classical`). -/
theorem classical_of_pieces (hEF : PieceEF) (hNT : PieceNT) (hZD : PieceZD) (hZFR : PieceZFR) :
    ClassicalInputs := by
  refine ⟨Zf, zmult, ?_, hEF, ZD_full hNT hZD, ZFR_family hZFR⟩
  intro T ρ hρ
  obtain ⟨_, h1, h2, _⟩ := mem_zeroSet_of_mem_Zf hρ
  exact ⟨h1, h2⟩

theorem H2_of_pieces (hEF : PieceEF) (hNT : PieceNT) (hZD : PieceZD) (hZFR : PieceZFR) : H2 :=
  H2_of_classical (classical_of_pieces hEF hNT hZD hZFR)

end OMA.E1095.H2
end

section
/- Zero count N(T) <= C T log T. Lines below up to the marker are copied verbatim (Apache-2.0) from
   /home/km12/lefttosolve/open-math-agents/proofs/DensityHypothesis.guth_maynard_zero_density.R2.H1.lean
   (import line dropped, final OMA-reduction section dropped); the tail is new. -/
/-
Local zero count adapted from the dependency closure of Zeta23.RvM.LocalCount at
https://github.com/anthropics/zeta-23-lean/tree/3635e74826a4c1fcece7d1cd2b6fa75e43a00510.
The original modules have been combined and unused declarations omitted.
Reflection preserves multiplicities and reduces the count to the right half-strip,
where a disk estimate controls the number of zeros. The final argument covers
the required absolute-height interval by three half-open counting windows.
Zeta23 — a Lean 4 formalization of critical-line zero-proportion theorems
Copyright 2026 Anthropic, PBC

This product is licensed under the Apache License, Version 2.0 (see LICENSE).

This product includes software derived from PrimeNumberTheoremAnd
(https://github.com/AlexKontorovich/PrimeNumberTheoremAnd),
Copyright the PrimeNumberTheoremAnd contributors, licensed under the Apache License, Version 2.0.
The derived files are the ones under Zeta23/FromPNTPlus/; each carries its upstream notice
(source file, upstream commit, original copyright line) and a description of the local modifications.
Some of those files in turn derive from mathlib (https://github.com/leanprover-community/mathlib4),
Copyright the mathlib contributors, Apache License, Version 2.0; their original headers are preserved.

This product depends on, but does not include, Lean 4 (https://github.com/leanprover/lean4) and
mathlib4 with its standard dependency set — fetched by the build tool from their public repositories at the
revisions pinned in lake-manifest.json: batteries, aesop, Qq, ProofWidgets4, import-graph, LeanSearchClient and
plausible are released under the Apache License, Version 2.0; Cli (leanprover/lean4-cli) is released under the
MIT License (Copyright (c) 2021 Marc Huisinga). None of these dependencies is included in this repository.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      'License' shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      'Licensor' shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      'Legal Entity' shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      'control' means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      'You' (or 'Your') shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      'Source' form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      'Object' form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      'Work' shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      'Derivative Works' shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      'Contribution' shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, 'submitted'
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as 'Not a Contribution.'

      'Contributor' shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a 'NOTICE' text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an 'AS IS' BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets '[]'
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same 'printed page' as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the 'License');
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an 'AS IS' BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/


/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
section
open scoped BigOperators ArithmeticFunction

open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

def reflect (ρ : ℂ) : ℂ := 1 - (starRingEnd ℂ) ρ

structure ZeroConfig where
  
  carrier : Set ℂ
  
  mult : ℂ → ℕ
  one_le_mult : ∀ ρ ∈ carrier, 1 ≤ mult ρ
  strip : ∀ ρ ∈ carrier, 0 ≤ ρ.re ∧ ρ.re ≤ 1
  reflect_mem : ∀ ρ ∈ carrier, reflect ρ ∈ carrier
  mult_reflect : ∀ ρ ∈ carrier, mult (reflect ρ) = mult ρ
  
  finite_window : ∀ T₁ T₂ : ℝ, (carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite

namespace ZeroConfig

variable (Z : ZeroConfig)

def window (T₁ T₂ : ℝ) : Set ℂ := Z.carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}

def N (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ Z.window T₁ T₂, Z.mult ρ

end ZeroConfig

namespace Params

end Params

namespace ZeroConfig

end ZeroConfig

end Zeta23

end
end

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
section
open Set

noncomputable section

namespace Zeta23.ZeroConfig

variable (Z : ZeroConfig) (T₁ T₂ : ℝ)

lemma window_finite : (Z.window T₁ T₂).Finite := Z.finite_window T₁ T₂

lemma finsum_mult_mono {s t : Set ℂ} (hst : s ⊆ t) (ht : t ⊆ Z.window T₁ T₂) :
    ∑ᶠ ρ ∈ s, Z.mult ρ ≤ ∑ᶠ ρ ∈ t, Z.mult ρ := by
  have htf : t.Finite := (Z.window_finite T₁ T₂).subset ht
  have hsf : s.Finite := htf.subset hst
  rw [finsum_mem_eq_finite_toFinset_sum _ hsf, finsum_mem_eq_finite_toFinset_sum _ htf]
  apply Finset.sum_le_sum_of_subset
  exact Set.Finite.toFinset_subset_toFinset.mpr hst

end Zeta23.ZeroConfig

end
end

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
section
open scoped BigOperators ComplexConjugate

open Complex Set

noncomputable section

namespace Zeta23

def IsNontrivialZero (ρ : ℂ) : Prop := riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

def zeroMult (ρ : ℂ) : ℕ := (analyticOrderAt riemannZeta ρ).toNat

def zerosIn (T₁ T₂ : ℝ) : Set ℂ := {ρ | IsNontrivialZero ρ ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂}

def Ncount (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ zerosIn T₁ T₂, zeroMult ρ

structure ZetaSeam : Prop where
  
  one_le_mult : ∀ ρ, IsNontrivialZero ρ → 1 ≤ zeroMult ρ
  
  reflect_zero : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ)
  
  mult_reflect : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ
  
  finite_window : ∀ T₁ T₂ : ℝ, ({ρ | IsNontrivialZero ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite

def zetaZeros (hs : ZetaSeam) : ZeroConfig where
  carrier := {ρ | IsNontrivialZero ρ}
  mult := zeroMult
  one_le_mult := hs.one_le_mult
  strip := fun _ h => ⟨h.2.1.le, h.2.2.le⟩
  reflect_mem := hs.reflect_zero
  mult_reflect := hs.mult_reflect
  finite_window := hs.finite_window

section seam_rfl

variable (hs : ZetaSeam) (T₁ T₂ : ℝ)

@[simp] lemma zetaZeros_carrier : (zetaZeros hs).carrier = {ρ | IsNontrivialZero ρ} := rfl

@[simp] lemma zetaZeros_mult : (zetaZeros hs).mult = zeroMult := rfl

lemma zetaZeros_window : (zetaZeros hs).window T₁ T₂ = zerosIn T₁ T₂ := by
  ext ρ; simp [ZeroConfig.window, zerosIn]

@[simp] lemma zetaZeros_N : (zetaZeros hs).N T₁ T₂ = Ncount T₁ T₂ := by
  simp [ZeroConfig.N, Ncount, zetaZeros_window]

end seam_rfl

lemma IsNontrivialZero.not_trivial {ρ : ℂ} (h : IsNontrivialZero ρ) :
    (¬∃ n : ℕ, ρ = -2 * (n + 1)) ∧ ρ ≠ 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl⟩
    have := h.2.1
    simp at this
    linarith
  · rintro rfl
    simpa using h.2.2

end Zeta23

end
end

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
section
open Complex Set Filter Topology

noncomputable section

namespace Zeta23

lemma riemannZeta_analyticOnNhd_compl_one : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
  intro s hs
  exact (differentiableAt_riemannZeta hs).differentiableWithinAt

lemma isConnected_compl_one : IsConnected ({1}ᶜ : Set ℂ) :=
  isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 1

lemma analyticOrderAt_riemannZeta_ne_top {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt riemannZeta s ≠ ⊤ := by
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  refine riemannZeta_analyticOnNhd_compl_one.analyticOrderAt_ne_top_of_isPreconnected
    isConnected_compl_one.isPreconnected h2 hs ?_
  rw [(riemannZeta_analyticOnNhd_compl_one 2 h2).analyticOrderAt_eq_zero.mpr
    (riemannZeta_ne_zero_of_one_lt_re (by norm_num))]
  exact ENat.zero_ne_top

theorem ZetaSeam.one_le_mult_holds : ∀ ρ, IsNontrivialZero ρ → 1 ≤ zeroMult ρ := by
  intro ρ h
  have hρ1 : ρ ≠ 1 := h.not_trivial.2
  have han : AnalyticAt ℂ riemannZeta ρ := riemannZeta_analyticOnNhd_compl_one ρ hρ1
  have hne0 : analyticOrderAt riemannZeta ρ ≠ 0 := han.analyticOrderAt_ne_zero.mpr h.1
  have hnetop := analyticOrderAt_riemannZeta_ne_top hρ1
  unfold zeroMult
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnetop
  rw [← hn] at hne0 ⊢
  simp only [ENat.toNat_coe, ne_eq, Nat.cast_eq_zero] at hne0 ⊢
  omega

lemma riemannZeta_zeros_locallyFinite (z : ℂ) :
    ∃ t ∈ 𝓝 z, (t ∩ {ρ : ℂ | ρ ≠ 1 ∧ riemannZeta ρ = 0}).Finite := by
  by_cases hz : z = 1
  · 
    subst hz
    have hres := riemannZeta_residue_one
    have hev : ∀ᶠ s in 𝓝[≠] (1 : ℂ), riemannZeta s ≠ 0 := by
      have : ∀ᶠ s in 𝓝[≠] (1 : ℂ), (s - 1) * riemannZeta s ≠ 0 :=
        hres.eventually_ne one_ne_zero
      exact this.mono fun s hs h => hs (by simp [h])
    rw [eventually_nhdsWithin_iff] at hev
    refine ⟨{s | s ∈ ({1}ᶜ : Set ℂ) → riemannZeta s ≠ 0}, hev, ?_⟩
    refine (Set.finite_empty).subset ?_
    rintro s ⟨hs, hs1, hz⟩
    exact hs hs1 hz
  · have hcod := (riemannZeta_analyticOnNhd_compl_one).eqOn_zero_or_eventually_ne_zero_of_preconnected
      isConnected_compl_one.isPreconnected
    rcases hcod with hzero | hcod
    · exfalso
      have : riemannZeta 2 = 0 := hzero (by norm_num : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ))
      exact riemannZeta_ne_zero_of_one_lt_re (by norm_num) this
    · rw [Filter.Eventually, codiscreteWithin_iff_locallyFiniteComplementWithin] at hcod
      obtain ⟨t, ht, hfin⟩ := hcod z hz
      refine ⟨t, ht, hfin.subset ?_⟩
      rintro s ⟨hst, hs1, hs0⟩
      exact ⟨hst, hs1, by simpa using hs0⟩

theorem ZetaSeam.finite_window_holds (T₁ T₂ : ℝ) :
    ({ρ | IsNontrivialZero ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite := by
  set K : Set ℂ := (Icc 0 1) ×ℂ (Icc T₁ T₂) with hK
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  choose t ht hfin using riemannZeta_zeros_locallyFinite
  obtain ⟨I, -, hcover⟩ := hKc.elim_nhds_subcover t (fun z _ => ht z)
  have hfinU : (⋃ z ∈ I, (t z ∩ {ρ : ℂ | ρ ≠ 1 ∧ riemannZeta ρ = 0})).Finite :=
    I.finite_toSet.biUnion fun z _ => hfin z
  refine hfinU.subset ?_
  rintro ρ ⟨hρ, hT₁, hT₂⟩
  have hρK : ρ ∈ K := by
    refine ⟨⟨hρ.2.1.le, hρ.2.2.le⟩, ⟨hT₁.le, hT₂⟩⟩
  obtain ⟨z, hzI, hρz⟩ := mem_iUnion₂.mp (hcover hρK)
  exact mem_iUnion₂.mpr ⟨z, hzI, hρz, hρ.not_trivial.2, hρ.1⟩

theorem ZetaSeam.of_reflect
    (h₁ : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ))
    (h₂ : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ) : ZetaSeam :=
  ⟨ZetaSeam.one_le_mult_holds, h₁, h₂, ZetaSeam.finite_window_holds⟩

end Zeta23

end
end

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
section
open Complex

open scoped ComplexConjugate

namespace Zeta23

private lemma zeta_conj_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    conj (riemannZeta (conj s)) = riemannZeta s := by
  have hs' : (1 : ℝ) < (conj s).re := by rwa [Complex.conj_re]
  rw [zeta_eq_tsum_one_div_nat_cpow hs', zeta_eq_tsum_one_div_nat_cpow hs]
  have hstar : star (∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ (conj s))
      = ∑' (n : ℕ), star ((1 : ℂ) / (n : ℂ) ^ (conj s)) := tsum_star
  calc conj (∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ (conj s))
      = ∑' (n : ℕ), star ((1 : ℂ) / (n : ℂ) ^ (conj s)) := hstar
    _ = ∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ s := by
        congr 1
        funext n
        have harg : ((n : ℂ)).arg ≠ Real.pi := by
          rw [Complex.natCast_arg]
          exact Ne.symm Real.pi_ne_zero
        have hpow : (n : ℂ) ^ (conj s) = conj ((n : ℂ) ^ s) := by
          have h := Complex.cpow_conj (n : ℂ) s harg
          rwa [Complex.conj_natCast] at h
        show star ((1 : ℂ) / (n : ℂ) ^ (conj s)) = 1 / (n : ℂ) ^ s
        rw [star_div₀, star_one, hpow]
        simp

theorem riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    riemannZeta (conj s) = conj (riemannZeta s) := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hU_conn : IsPreconnected ({(1 : ℂ)}ᶜ) :=
    (isPathConnected_compl_singleton_of_one_lt_rank hrank 1).isConnected.isPreconnected
  have hζ : AnalyticOnNhd ℂ riemannZeta ({(1 : ℂ)}ᶜ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
    exact (differentiableAt_riemannZeta (by simpa using hz)).differentiableWithinAt
  have hζt : AnalyticOnNhd ℂ (fun z => conj (riemannZeta (conj z))) ({(1 : ℂ)}ᶜ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
    have hz1 : conj z ≠ 1 := by
      intro h
      have h2 := congrArg (starRingEnd ℂ) h
      simp only [Complex.conj_conj, map_one] at h2
      exact (by simpa using hz : z ≠ 1) h2
    have hd : DifferentiableAt ℂ riemannZeta (conj z) := differentiableAt_riemannZeta hz1
    have h3 := hd.conj_conj
    rw [Complex.conj_conj] at h3
    exact h3.differentiableWithinAt
  have h2mem : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hagree : (fun z => conj (riemannZeta (conj z))) =ᶠ[nhds (2 : ℂ)] riemannZeta := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by
      simp only [Set.mem_setOf_eq]
      norm_num
    filter_upwards [hopen.mem_nhds h2] with z hz
    exact zeta_conj_of_one_lt_re hz
  have heq := hζt.eqOn_of_preconnected_of_eventuallyEq hζ hU_conn h2mem hagree
  have h3 : conj (riemannZeta (conj s)) = riemannZeta s := heq (by simpa using hs)
  calc riemannZeta (conj s) = conj (conj (riemannZeta (conj s))) := (Complex.conj_conj _).symm
    _ = conj (riemannZeta s) := by rw [h3]

private lemma tendsto_conj_nhds (w : ℂ) :
    Filter.Tendsto (fun z => conj z) (nhds (conj w)) (nhds w) := by
  have h := (Complex.continuous_conj).tendsto (conj w)
  rwa [Complex.conj_conj] at h

private lemma analyticAt_conj_conj {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
  rw [analyticAt_iff_eventually_differentiableAt] at hf ⊢
  filter_upwards [(tendsto_conj_nhds w).eventually hf] with z hz
  have h2 := hz.conj_conj
  rw [Complex.conj_conj] at h2
  exact h2

theorem analyticOrderAt_conj_conj (f : ℂ → ℂ) (w : ℂ) :
    analyticOrderAt (fun z => conj (f (conj z))) (conj w) = analyticOrderAt f w := by
  by_cases hf : AnalyticAt ℂ f w
  · by_cases htop : analyticOrderAt f w = ⊤
    · rw [htop, analyticOrderAt_eq_top]
      filter_upwards [(tendsto_conj_nhds w).eventually (analyticOrderAt_eq_top.mp htop)] with z hz
      simp [hz]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hn]
      rw [Eq.comm, hf.analyticOrderAt_eq_natCast] at hn
      obtain ⟨g, hg, hgne, hfg⟩ := hn
      rw [(analyticAt_conj_conj hf).analyticOrderAt_eq_natCast]
      refine ⟨fun z => conj (g (conj z)), analyticAt_conj_conj hg, by simpa using hgne, ?_⟩
      filter_upwards [(tendsto_conj_nhds w).eventually hfg] with z hz
      have : conj (f (conj z)) = conj ((conj z - w) ^ n * g (conj z)) := by rw [hz]; rfl
      rw [this]
      simp only [map_mul, map_pow, map_sub, Complex.conj_conj]
      rfl
  · have hf' : ¬ AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
      intro hcon
      apply hf
      have h2 := analyticAt_conj_conj hcon
      rw [Complex.conj_conj] at h2
      exact h2.congr (Filter.Eventually.of_forall fun u => by
        simp only [Complex.conj_conj])
    rw [analyticOrderAt_of_not_analyticAt hf, analyticOrderAt_of_not_analyticAt hf']

theorem analyticOrderAt_zeta_conj {w : ℂ} (hw : w ≠ 1) :
    analyticOrderAt riemannZeta (conj w) = analyticOrderAt riemannZeta w := by
  have hne : conj w ≠ 1 := by
    intro h
    have h2 := congrArg (starRingEnd ℂ) h
    simp only [Complex.conj_conj, map_one] at h2
    exact hw h2
  have hcong : (fun z => conj (riemannZeta (conj z))) =ᶠ[nhds (conj w)] riemannZeta := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hne :
      conj w ∈ ({(1 : ℂ)}ᶜ))] with z hz
    rw [riemannZeta_conj (by simpa using hz), Complex.conj_conj]
  calc analyticOrderAt riemannZeta (conj w)
      = analyticOrderAt (fun z => conj (riemannZeta (conj z))) (conj w) :=
        (analyticOrderAt_congr hcong).symm
    _ = analyticOrderAt riemannZeta w := analyticOrderAt_conj_conj _ _

private noncomputable def Efac (s : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2)

private lemma two_pi_ne_zero' : (2 * (Real.pi : ℂ)) ≠ 0 := by
  simp only [ne_eq, mul_eq_zero, not_or]
  exact ⟨two_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero⟩

private lemma Efac_ne_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : Efac s ≠ 0 := by
  have hsne : ∀ m : ℕ, s ≠ -m := by
    intro m h
    rw [h] at h0
    simp only [Complex.neg_re, Complex.natCast_re] at h0
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) h0
  have hcpow : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero two_pi_ne_zero']
    exact Complex.exp_ne_zero _
  have hcos : Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := by
    intro hc
    rw [Complex.cos_eq_zero_iff] at hc
    obtain ⟨k, hk⟩ := hc
    have hπ : ((Real.pi : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2 : (Real.pi : ℂ) * s = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
      linear_combination (2 : ℂ) * hk
    have hs_eq : s = ((2 * k + 1 : ℤ) : ℂ) := by
      have h3 := mul_left_cancel₀ hπ h2
      rw [h3]
      push_cast
      ring
    rw [hs_eq, Complex.intCast_re] at h0 h1
    have h0' : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast h0
    have h1' : (2 * k + 1 : ℤ) < 1 := by exact_mod_cast h1
    omega
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hsne
  unfold Efac
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hcpow) hΓ) hcos

private lemma analyticAt_Efac {s : ℂ} (h0 : 0 < s.re) : AnalyticAt ℂ Efac s := by
  have h1 : AnalyticAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) s := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards with z
    exact (differentiableAt_id.neg).const_cpow (Or.inl two_pi_ne_zero')
  have h2 : AnalyticAt ℂ Complex.Gamma s := by
    rw [analyticAt_iff_eventually_differentiableAt]
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds h0] with z hz
    refine Complex.differentiableAt_Gamma z fun m => ?_
    intro h
    rw [h] at hz
    simp only [Complex.neg_re, Complex.natCast_re] at hz
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) hz
  have h3 : AnalyticAt ℂ (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) s := by
    have hlin : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) * z / 2) s := by
      apply AnalyticAt.div_const
      exact analyticAt_const.mul analyticAt_id
    exact Complex.analyticAt_cos.comp hlin
  have h4 : AnalyticAt ℂ (fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z)) s :=
    analyticAt_const.mul h1
  exact (h4.mul h2).mul h3

theorem analyticOrderAt_zeta_one_sub {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    analyticOrderAt riemannZeta (1 - w) = analyticOrderAt riemannZeta w := by
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hev : (riemannZeta ∘ (fun z : ℂ => 1 - z)) =ᶠ[nhds w]
      (Efac * riemannZeta) := by
    filter_upwards [hopen.mem_nhds ⟨h0, h1⟩] with z hz
    have hzne : ∀ n : ℕ, z ≠ -n := by
      intro n h
      rw [h] at hz
      simp only [Complex.neg_re, Complex.natCast_re] at hz
      exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))) hz.1
    have hzne1 : z ≠ 1 := by
      intro h
      rw [h] at hz
      simp only [Complex.one_re] at hz
      exact lt_irrefl 1 hz.2
    show riemannZeta (1 - z) = Efac z * riemannZeta z
    rw [riemannZeta_one_sub hzne hzne1]
    unfold Efac
    ring
  have hg : AnalyticAt ℂ (fun z : ℂ => 1 - z) w := analyticAt_const.sub analyticAt_id
  have hg' : deriv (fun z : ℂ => 1 - z) w ≠ 0 := by
    have : deriv (fun z : ℂ => 1 - z) w = -1 := by
      rw [deriv_const_sub]
      simp
    rw [this]
    simp
  have hEfac := analyticAt_Efac h0
  have hEord : analyticOrderAt Efac w = 0 :=
    hEfac.analyticOrderAt_eq_zero.mpr (Efac_ne_zero h0 h1)
  calc analyticOrderAt riemannZeta (1 - w)
      = analyticOrderAt (riemannZeta ∘ (fun z : ℂ => 1 - z)) w := by
        rw [analyticOrderAt_comp_of_deriv_ne_zero hg hg']
    _ = analyticOrderAt (Efac * riemannZeta) w := analyticOrderAt_congr hev
    _ = analyticOrderAt Efac w + analyticOrderAt riemannZeta w := by
        by_cases hζw : AnalyticAt ℂ riemannZeta w
        · exact analyticOrderAt_mul hEfac hζw
        · exfalso
          exact hζw (by
            rw [analyticAt_iff_eventually_differentiableAt]
            have hne1 : w ≠ 1 := by
              intro h
              rw [h] at h1
              simp at h1
            filter_upwards [isOpen_compl_singleton.mem_nhds
              (by simpa using hne1 : w ∈ ({(1 : ℂ)}ᶜ))] with z hz
            exact differentiableAt_riemannZeta (by simpa using hz))
    _ = analyticOrderAt riemannZeta w := by rw [hEord, zero_add]

theorem zeta_reflect_zero : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ) := by
  rintro ρ ⟨hzero, h0, h1⟩
  have hρne : ∀ n : ℕ, ρ ≠ -n := by
    intro n h
    rw [h] at h0
    simp only [Complex.neg_re, Complex.natCast_re] at h0
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))) h0
  have hρne1 : ρ ≠ 1 := by
    intro h
    rw [h] at h1
    simp at h1
  have h1subne : (1 : ℂ) - ρ ≠ 1 := by
    intro h
    have : ρ = 0 := by
      have := congrArg (fun z => (1 : ℂ) - z) h
      simpa using this
    rw [this] at h0
    simp at h0
  have hrefl_eq : reflect ρ = conj (1 - ρ) := by
    unfold reflect
    rw [map_sub, map_one]
  constructor
  · 
    rw [hrefl_eq, riemannZeta_conj h1subne, riemannZeta_one_sub hρne hρne1, hzero]
    simp
  constructor
  · 
    unfold reflect
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  · 
    unfold reflect
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith

theorem zeta_mult_reflect : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ := by
  rintro ρ ⟨_, h0, h1⟩
  have h1subne : (1 : ℂ) - ρ ≠ 1 := by
    intro h
    have hρ0 : ρ = 0 := by
      have := congrArg (fun z => (1 : ℂ) - z) h
      simpa using this
    rw [hρ0] at h0
    simp at h0
  have hrefl_eq : reflect ρ = conj (1 - ρ) := by
    unfold reflect
    rw [map_sub, map_one]
  unfold zeroMult
  rw [hrefl_eq, analyticOrderAt_zeta_conj h1subne, analyticOrderAt_zeta_one_sub h0 h1]

end Zeta23

end

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
section
noncomputable section

namespace Zeta23

theorem zetaSeam : ZetaSeam := ZetaSeam.of_reflect zeta_reflect_zero zeta_mult_reflect

def zetaZeroConfig : ZeroConfig := zetaZeros zetaSeam

@[simp] lemma zetaZeroConfig_carrier : zetaZeroConfig.carrier = {ρ | IsNontrivialZero ρ} := rfl

@[simp] lemma zetaZeroConfig_mult : zetaZeroConfig.mult = zeroMult := rfl

@[simp] lemma zetaZeroConfig_N (T₁ T₂ : ℝ) : zetaZeroConfig.N T₁ T₂ = Ncount T₁ T₂ :=
  zetaZeros_N _ _ _

theorem zerosIn_finite (T₁ T₂ : ℝ) : (zerosIn T₁ T₂).Finite := by
  simpa [zetaZeros_window] using (zetaZeros zetaSeam).window_finite T₁ T₂

end Zeta23

end
end

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/StrongPNT.lean (sorry-free prefix, truncated before JBlaschke/ZeroInequality).
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: kept only a prefix of the file (through `ZerosBound`: the Blaschke-factor /
Borel–Carathéodory bound on zeros in a disk; the remainder of StrongPNT.lean is not ported),
removed the Architect blueprint tooling (import Architect, blueprint_comment blocks,
@[blueprint ...] attributes), dropped the intra-project import of MediumPNT together with the
local notations and the `open ArithmeticFunction` that only the unported remainder used (the two Mathlib
imports previously reached through MediumPNT are imported directly), and added
`import Zeta23.Prelude.InstancePriorities` (this project's instance-priority settings).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/
section
open Nat Filter Set Function Complex Real ComplexConjugate MeasureTheory

lemma AnalyticOn.norm_le_of_norm_le_on_sphere {C r R : ℝ} {f : ℂ → ℂ} {w : ℂ}
    (hyp_r : r ≤ R)
    (analytic : AnalyticOn ℂ f (Metric.closedBall 0 R))
    (cond : ∀ z ∈ Metric.sphere 0 r, ‖f z‖ ≤ C)
    (wInS : w ∈ Metric.closedBall 0 r) :
    ‖f w‖ ≤ C := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := Metric.closedBall 0 r) Metric.isBounded_closedBall
  · apply DifferentiableOn.diffContOnCl
    rw [Metric.closure_closedBall]
    exact AnalyticOn.differentiableOn
      (AnalyticOn.mono analytic
        (Metric.closedBall_subset_closedBall hyp_r))
  · rw [frontier_closedBall']
    exact cond
  · rw [Metric.closure_closedBall]
    exact wInS

def SetOfZeros (R : ℝ) (f : ℂ → ℂ) : Set ℂ := {ρ : ℂ | ‖ρ‖ ≤ R ∧ f ρ = 0}

lemma finiteSetOfZeros_mono {r : ℝ} {f : ℂ → ℂ}
    (r_lt_one : r < 1)
    (finiteZeros : (SetOfZeros 1 f).Finite) :
    (SetOfZeros r f).Finite := by
  apply Set.Finite.subset finiteZeros
  unfold SetOfZeros
  refine setOf_subset_setOf.mpr ?_
  intro z hz
  exact ⟨by linarith, hz.2⟩

open Classical

noncomputable def ZeroFactor (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if h1 : AnalyticAt ℂ f z then
    if h2 : analyticOrderAt f z ≠ ⊤ then
      (h1.analyticOrderAt_ne_top.mp h2).choose z
    else 0
  else 0

lemma ZeroFactorization {R : ℝ} {f : ℂ → ℂ} {ρ : ℂ}
    (RleOne : R < 1)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf_neq_zero_at_zero : f 0 ≠ 0)
    (hρ : ρ ∈ SetOfZeros R f) :
    ∃ h_ρ : ℂ → ℂ, AnalyticAt ℂ h_ρ ρ ∧ h_ρ ρ ≠ 0 ∧ ZeroFactor f ρ = h_ρ ρ ∧
      f =ᶠ[nhds ρ] fun z ↦ (z - ρ) ^ analyticOrderNatAt f ρ * h_ρ z := by
  have zero_mem_closedBall : 0 ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw[mem_closedBall_iff_norm, sub_zero, norm_zero]
    exact zero_le_one
  have ρ_mem_closedBall : ρ ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw[mem_closedBall_iff_norm, sub_zero]
    linarith[hρ.1]
  have orderAtZeroIsZero : analyticOrderAt f 0 = 0 := by
    rw[analyticOrderAt_eq_zero]
    exact Or.symm (Decidable.not_or_of_imp fun a a_1 ↦ hf_neq_zero_at_zero a)
  have finiteOrder : analyticOrderAt f ρ ≠ ⊤ := by
    refine AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hfAnalytic (Metric.isPreconnected_closedBall) zero_mem_closedBall ρ_mem_closedBall (lt_top_iff_ne_top.mp ?_)
    rw[orderAtZeroIsZero]
    exact ENat.top_pos
  have AnalyticAt_ρ : AnalyticAt ℂ f ρ := by exact (hfAnalytic ρ ρ_mem_closedBall)
  obtain ⟨h_ρ, h_ρ_neq_zero_at_zero, f_eq⟩ := (AnalyticAt_ρ.analyticOrderAt_ne_top.mp finiteOrder).choose_spec
  set g := (AnalyticAt_ρ.analyticOrderAt_ne_top.mp finiteOrder).choose
  refine ⟨g, h_ρ, h_ρ_neq_zero_at_zero, ?_, f_eq⟩
  simp only [ZeroFactor, AnalyticAt_ρ, ↓reduceDIte, ne_eq, finiteOrder, not_false_eq_true,
    smul_eq_mul, g]

noncomputable def Cf (r : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if finite_zeros_mono : (SetOfZeros r f).Finite then
    if _ : z ∈ SetOfZeros r f then
      ZeroFactor f z / ∏ ρ ∈ (finite_zeros_mono.toFinset \ {z}), (z - ρ) ^ (analyticOrderNatAt f ρ)
    else
      f z / ∏ ρ ∈ (finite_zeros_mono.toFinset), (z - ρ) ^ (analyticOrderNatAt f ρ)
  else 1

lemma analyticAt_finset_prod_sub_pow (s : Finset ℂ) (g : ℂ → ℕ) (w : ℂ) :
    AnalyticAt ℂ (fun z => ∏ ρ ∈ s, (z - ρ) ^ g ρ) w := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact analyticAt_const
  | @insert a s' hne ih =>
    have : (fun z => ∏ ρ ∈ insert a s', (z - ρ) ^ g ρ) = fun z => (z - a) ^ g a * ∏ ρ ∈ s', (z - ρ) ^ g ρ :=
      funext fun z => Finset.prod_insert hne
    rw [this]
    exact ((analyticAt_id.sub analyticAt_const).pow _).mul ih

lemma CfAnalytic {r R : ℝ} {f : ℂ → ℂ}
    (r_lt_R : r < R) (R_lt_one : R < 1)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf_neq_zero_at_zero : f 0 ≠ 0) :
    AnalyticOnNhd ℂ (Cf r f) (Metric.closedBall (0 : ℂ) R) := by
  intro w hw
  unfold Cf
  by_cases finite_zeros_mono : (SetOfZeros r f).Finite
  · simp only [finite_zeros_mono, ↓reduceDIte]
    by_cases w_in_zeros : w ∈ SetOfZeros r f
    · obtain ⟨h_w, hh_w_analytic, hh_w_w_ne_zero, hh_w_eq⟩ := ZeroFactorization (by linarith) (hfAnalytic.mono (Metric.closedBall_subset_closedBall (by linarith))) hf_neq_zero_at_zero w_in_zeros;
      have h_eq : ∀ᶠ z in nhds w, (if h : z ∈ SetOfZeros r f then ZeroFactor f z / ∏ ρ ∈ finite_zeros_mono.toFinset \ {z}, (z - ρ) ^ analyticOrderNatAt f ρ else f z / ∏ ρ ∈ finite_zeros_mono.toFinset, (z - ρ) ^ analyticOrderNatAt f ρ) = h_w z / ∏ ρ ∈ finite_zeros_mono.toFinset \ {w}, (z - ρ) ^ analyticOrderNatAt f ρ := by
        filter_upwards [ hh_w_eq.2, hh_w_analytic.continuousAt.eventually_ne hh_w_w_ne_zero ] with z hz hz';
        by_cases h : z = w
        · subst h
          rw [dif_pos w_in_zeros]
          congr 1
          exact hh_w_eq.1
        · have z_not_in : z ∉ SetOfZeros r f := by
            intro hmem
            have hfz : f z = 0 := hmem.2
            rw [hz] at hfz
            exact absurd hfz (mul_ne_zero (pow_ne_zero _ (sub_ne_zero_of_ne h)) hz')
          rw [dif_neg z_not_in, hz]
          have hw_mem : w ∈ finite_zeros_mono.toFinset := finite_zeros_mono.mem_toFinset.mpr w_in_zeros
          rw [Finset.prod_eq_prod_sdiff_singleton_mul hw_mem (fun ρ => (z - ρ) ^ analyticOrderNatAt f ρ)]
          rw [mul_comm ((z - w) ^ analyticOrderNatAt f w) (h_w z)]
          rw [mul_div_mul_right _ _ (pow_ne_zero _ (sub_ne_zero_of_ne h))]
      apply hh_w_analytic.div _ _ |> fun h => h.congr _;
      · use fun z => ∏ ρ ∈ finite_zeros_mono.toFinset \ { w }, ( z - ρ ) ^ analyticOrderNatAt f ρ;
      · exact analyticAt_finset_prod_sub_pow _ _ _
      · simp only [Finset.prod_eq_zero_iff, ne_eq, pow_eq_zero_iff', Finset.mem_sdiff, Finite.mem_toFinset, Finset.mem_singleton, not_exists, not_and,
          Decidable.not_not, and_imp]
        intro x _ h_ne_w
        exact fun h_eq_w => absurd (sub_eq_zero.mp h_eq_w).symm h_ne_w
      · filter_upwards [ h_eq ] with z hz using hz.symm
    · apply AnalyticAt.congr _ _
      · exact fun z => f z / ∏ ρ ∈ finite_zeros_mono.toFinset, ( z - ρ ) ^ analyticOrderNatAt f ρ
      · refine AnalyticAt.div ?_ ?_ ?_
        · exact hfAnalytic w ( Metric.mem_closedBall.mpr <| le_trans hw.out <| by linarith )
        · exact analyticAt_finset_prod_sub_pow _ _ _
        · simp only [ ne_eq, Finset.prod_eq_zero_iff, Finite.mem_toFinset, pow_eq_zero_iff',
          sub_eq_zero, ↓existsAndEq, true_and, not_and, Decidable.not_not]
          exact fun h => absurd h w_in_zeros
      · filter_upwards [ IsOpen.mem_nhds ( isOpen_compl_iff.mpr finite_zeros_mono.isClosed ) w_in_zeros ] with z hz
        split_ifs with h
        · exact absurd h hz
        · rfl
  · simp only [finite_zeros_mono, ↓reduceDIte]
    exact analyticAt_const

noncomputable def BlaschkeB (r R : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if finite_zeros_mono : (SetOfZeros r f).Finite then
    (Cf r f) z * (∏ ρ ∈ finite_zeros_mono.toFinset, (R - z * (conj ρ) / R) ^ (analyticOrderNatAt f ρ))
  else 1

lemma BlaschkeAnalytic {r R : ℝ} {f : ℂ → ℂ}
    (r_pos : 0 < r) (r_lt_R : r < R) (R_lt_one : R < 1)
    (finiteZeros : (SetOfZeros 1 f).Finite)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf_neq_zero_at_zero : f 0 ≠ 0) :
    AnalyticOnNhd ℂ (BlaschkeB r R f) (Metric.closedBall (0 : ℂ) R) := by
  have R_pos : 0 < R := lt_trans r_pos r_lt_R
  have r_lt_one : r < 1 := lt_trans r_lt_R R_lt_one
  unfold BlaschkeB
  by_cases finite_zeros_mono : (SetOfZeros r f).Finite
  · simp only [finite_zeros_mono, ↓reduceDIte]
    refine AnalyticOnNhd.mul (CfAnalytic r_lt_R R_lt_one hfAnalytic hf_neq_zero_at_zero) (Finset.analyticOnNhd_fun_prod (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset ?_)
    intro w hw
    refine AnalyticOnNhd.fun_pow (AnalyticOnNhd.sub (analyticOnNhd_const) (AnalyticOnNhd.div (AnalyticOnNhd.mul (analyticOnNhd_id) (analyticOnNhd_const)) (analyticOnNhd_const) ?_)) (analyticOrderAt f w).toNat
    intro w' hw'
    exact_mod_cast ne_of_gt R_pos
  · simp only [finite_zeros_mono, ↓reduceDIte]
    exact analyticOnNhd_const

lemma BlaschkeOfZero {r R : ℝ} {f : ℂ → ℂ}
    (r_pos : 0 < r) (r_lt_one : r < 1) (r_lt_R : r < R)
    (finiteZeros : (SetOfZeros 1 f).Finite)
    (hf_neq_zero_at_zero : f 0 ≠ 0) :
    ‖BlaschkeB r R f 0‖ =
      ‖f 0‖ * (∏ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset, (R / ‖ρ‖) ^ (analyticOrderNatAt f ρ)) := by
  have zero_not_zero : ¬(0 ∈ SetOfZeros r f) := by
    apply notMem_setOf_iff.mpr
    simp only [norm_zero, not_and]
    intro r
    exact mem_support.mp hf_neq_zero_at_zero
  unfold BlaschkeB Cf
  simp only [finiteSetOfZeros_mono r_lt_one finiteZeros, zero_not_zero, ↓reduceDIte, zero_sub, zero_mul, zero_div, sub_zero,
    Complex.norm_mul, Complex.norm_div, norm_prod, norm_pow, norm_neg, norm_real, norm_eq_abs]
  rw[div_eq_mul_inv, mul_assoc, abs_of_pos (by linarith)]
  refine (mul_right_inj' (norm_ne_zero_iff.mpr hf_neq_zero_at_zero)).mpr ?_
  rw[← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  simp only [div_eq_inv_mul, mul_pow, inv_pow]

lemma DiskBound {B r R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (r_pos : 0 < r) (r_lt_R : r < R) (R_lt_one : R < 1)
    (finiteZeros : (SetOfZeros 1 f).Finite)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf_neq_zero_at_zero : f 0 ≠ 0) (fz_bound : ∀ (z : ℂ), ‖z‖ ≤ R → ‖f z‖ ≤ B)
    (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    ‖BlaschkeB r R f z‖ ≤ B := by
  have r_lt_one : r < 1 := lt_trans r_lt_R R_lt_one
  have R_pos : 0 < R := lt_trans r_pos r_lt_R
  refine AnalyticOn.norm_le_of_norm_le_on_sphere (Std.IsPreorder.le_refl R) (AnalyticOnNhd.analyticOn (BlaschkeAnalytic r_pos r_lt_R R_lt_one finiteZeros hfAnalytic hf_neq_zero_at_zero)) ?_ hz
  intro w hw
  rw[mem_sphere_iff_norm, sub_zero] at hw
  have hw_not_in : ¬(w ∈ SetOfZeros r f) := by
    apply notMem_setOf_iff.mpr
    intro le_r
    linarith
  have Bf_eq_f_at_w : ‖BlaschkeB r R f w‖ = ‖f w‖ := by
    unfold BlaschkeB Cf
    simp only [finiteSetOfZeros_mono r_lt_one finiteZeros, hw_not_in, ↓reduceDIte, Complex.norm_mul, Complex.norm_div, norm_prod, norm_pow]
    rw[div_eq_mul_inv, mul_assoc, mul_right_eq_self₀]
    by_cases fw_normZero : ‖f w‖ = 0
    · exact Or.inr fw_normZero
    · apply Or.inl
      rw[← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro w' hw'_in
      have hfact : (R : ℂ) - w * starRingEnd ℂ w' / R = (conj w - conj w') * w / R := by
        rw[sub_mul, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hw, ofReal_pow]
        field_simp
      rw [hfact, norm_div, norm_mul, ← map_sub, norm_conj, Complex.norm_real, hw, Real.norm_of_nonneg (le_of_lt R_pos)]
      field_simp
      rw[← div_pow, div_self, one_pow]
      rw[Set.Finite.mem_toFinset] at hw'_in
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hw_not_in (h ▸ hw'_in)))
  rw[Bf_eq_f_at_w]
  exact fz_bound w (le_of_eq hw)

theorem ZerosBound {B r R : ℝ} {f : ℂ → ℂ}
    (r_pos : 0 < r) (r_lt_one : r < 1) (r_lt_R : r < R) (R_lt_one : R < 1)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1)) (hf0_eq_one : f 0 = 1)
    (finiteZeros : (SetOfZeros 1 f).Finite) (fz_bound : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B) :
    ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset, analyticOrderNatAt f ρ ≤
      1 / Real.log (R / r) * Real.log B := by
  have R_pos : 0 < R := lt_trans r_pos r_lt_R
  have hf0_ne_zero : f 0 ≠ 0 := by rw [hf0_eq_one]; exact one_ne_zero
  have blaschke_eq := BlaschkeOfZero r_pos r_lt_one r_lt_R finiteZeros hf0_ne_zero
  rw[hf0_eq_one, norm_one, one_mul] at blaschke_eq
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (Real.log_pos (by simp only [lt_div_iff₀ r_pos, one_mul, r_lt_R])), ← Real.log_pow]
  refine Real.log_le_log (pow_pos (div_pos R_pos r_pos) _) ?_
  calc (R / r) ^ ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset, analyticOrderNatAt f ρ
      = ∏ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset, (R / r) ^ analyticOrderNatAt f ρ := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset, (R / ‖ρ‖) ^ analyticOrderNatAt f ρ := by
      apply Finset.prod_le_prod
      · intro ρ _
        exact pow_nonneg (div_nonneg (le_of_lt R_pos) (le_of_lt r_pos)) _
      · intro ρ hρ
        have hρ_mem := (finiteSetOfZeros_mono r_lt_one finiteZeros).mem_toFinset.mp hρ
        refine pow_le_pow_left₀ (div_nonneg (le_of_lt R_pos) (le_of_lt r_pos)) ?_ _
        refine div_le_div_of_nonneg_left (le_of_lt R_pos) (norm_pos_iff.mpr ?_) (hρ_mem.1)
        rintro rfl
        exact hf0_ne_zero hρ_mem.2
    _ ≤ B := by
      rw[← blaschke_eq]
      exact DiskBound r_pos r_lt_R R_lt_one finiteZeros hfAnalytic
        hf0_ne_zero fz_bound (Metric.mem_closedBall_self (le_of_lt R_pos))

end

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Auxiliary.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none besides this header (upstream has no blueprint annotations
or intra-project imports in this file).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/
section
namespace Complex

end Complex

lemma DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt

lemma deriv.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    deriv (fun x : ℝ ↦ e x) z = deriv e z :=
  hf.hasDerivAt.comp_ofReal.deriv

lemma Differentiable.comp_ofReal {e : ℂ → ℂ} (h : Differentiable ℂ e) :
    Differentiable ℝ (fun x : ℝ ↦ e x) :=
  fun _ ↦ h.differentiableAt.comp_ofReal

end
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ResidueCalcOnRectangles.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes) and redirected intra-project
imports to Zeta23.FromPNTPlus.*.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

abbrev HolomorphicOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (s : Set ℂ) := DifferentiableOn ℂ f s

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/EulerMaclaurin.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none (verbatim copy).
New in the v4.32.2 port set: upstream split this file's content (the first-order
Euler–Maclaurin section: B1 ... sum_eq_integral_add_integral_deriv) out of
PrimeNumberTheoremAnd/Mertens.lean, where our original v4.29.0 port carried it
inside Zeta23/FromPNTPlus/Mertens.lean; that file now imports this one instead.
Added when the project moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/
section
open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2

lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]

lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp

lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by unfold B1; fun_prop) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)

lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]

theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring

end

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ZetaBounds.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes), redirected intra-project
imports to Zeta23.FromPNTPlus.*, and added a (name := ...) tag to the local notation.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/
section
open Complex Topology Filter Interval Set Asymptotics

lemma div_cpow_eq_cpow_neg (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, cpow_neg]

lemma div_rpow_eq_rpow_neg (a x s : ℝ) (hx : 0 ≤ x) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, Real.rpow_neg hx]

noncomputable def riemannZeta0 (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
  (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)

lemma riemannZeta0_apply (N : ℕ) (s : ℂ) : riemannZeta0 N s =
    (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) := by
  simp_rw [riemannZeta0, div_cpow_eq_cpow_neg]; ring

lemma Real.differentiableAt_cpow_const_of_ne (s : ℂ) {x : ℝ} (xpos : 0 < x) :
    DifferentiableAt ℝ (fun (x : ℝ) ↦ (x : ℂ) ^ s) x := by
  apply DifferentiableAt.comp_ofReal (e := fun z ↦ z ^ s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])

lemma Complex.one_div_cpow_eq {s : ℂ} {x : ℝ} (x_ne : x ≠ 0) :
    1 / (x : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [← cpow_add _ _ <| mod_cast x_ne, neg_add_cancel, cpow_zero]

lemma sum_eq_int_deriv {φ : ℝ → ℂ} {a b : ℝ} (apos : 0 ≤ a) (a_lt_b : a < b)
    (φDiff : ∀ x ∈ [[a, b]], HasDerivAt φ (deriv φ x) x)
    (derivφCont : ContinuousOn (deriv φ) [[a, b]]) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, φ n =
      (∫ x in a..b, φ x) + (⌊b⌋₊ + 1 / 2 - b) * φ b - (⌊a⌋₊ + 1 / 2 - a) * φ a
        - ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * deriv φ x := by
  rw [uIcc_of_le a_lt_b.le] at φDiff
  convert sum_eq_integral_add_integral_deriv apos a_lt_b.le (fun t ht ↦ (φDiff t ht).differentiableAt) derivφCont using 1
  unfold B1
  push_cast
  suffices ∫ (x : ℝ) in a..b, (↑⌊x⌋ + 1 / 2 - ↑x) * deriv φ x = -∫ (t : ℝ) in a..b, deriv φ t * (↑t - ↑⌊t⌋₊ - 1 / 2) by
    rw [this]
    ring_nf!
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le a_lt_b.le, mem_Icc] at hx
  rw [← Int.natCast_floor_eq_floor (by linarith)]
  norm_cast
  push_cast
  ring

lemma xpos_of_uIcc {a b : ℕ} (ha : a ∈ Ioo 0 b) {x : ℝ} (x_in : x ∈ [[(a : ℝ), b]]) :
    0 < x := by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le), mem_Icc] at x_in
  linarith [(by exact_mod_cast ha.1 : (0 : ℝ) < a)]

lemma ZetaSum_aux1₁ {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (ha : a ∈ Ioo 0 b) :
    (∫ (x : ℝ) in a..b, 1 / (x : ℂ) ^ s) =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
  convert integral_cpow (a := a) (b := b) (r := -s) ?_ using 1
  · refine intervalIntegral.integral_congr fun x hx ↦ one_div_cpow_eq ?_
    exact (xpos_of_uIcc ha hx).ne'
  · norm_cast; ring_nf
  · right; refine ⟨(by grind), ?_⟩
    exact fun hx ↦ (lt_self_iff_false 0).mp <| xpos_of_uIcc ha hx

lemma ZetaSum_aux1φDiff {s : ℂ} {x : ℝ} (xpos : 0 < x) :
    HasDerivAt (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x) x := by
  exact hasDerivAt_deriv_iff.mpr <|
    DifferentiableAt.div (differentiableAt_const _)
      (Real.differentiableAt_cpow_const_of_ne s xpos) (by simp [cpow_eq_zero_iff, xpos.ne'])

lemma ZetaSum_aux1φderiv {s : ℂ} (s_ne_zero : s ≠ 0) {x : ℝ} (xpos : 0 < x) :
    deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x = (fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))) x := by
  let r := -s - 1
  have r_add1_ne_zero : r + 1 ≠ 0 := fun hr ↦ by simp [neg_ne_zero.mpr s_ne_zero, r] at hr
  have r_ne_neg1 : r ≠ -1 := fun hr ↦ (hr ▸ r_add1_ne_zero) <| by norm_num
  have hasDeriv := hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
  have := hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
  convert! this using 2
  · ext y
    by_cases y_zero : (y : ℂ) = 0
    · simp only [y_zero, ne_eq, s_ne_zero, not_false_eq_true, zero_cpow, div_zero,
      r_add1_ne_zero, zero_div, mul_zero]
    · have : (y : ℂ) ^ s ≠ 0 := fun hy ↦ y_zero ((cpow_eq_zero_iff _ _).mp hy).1
      simp only [one_div, sub_add_cancel, cpow_neg, neg_mul, r]
      field_simp
  · simp only [r]
    ring_nf

lemma ZetaSum_aux1derivφCont {s : ℂ} (s_ne_zero : s ≠ 0) {a b : ℕ} (ha : a ∈ Ioo 0 b) :
    ContinuousOn (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s)) [[a, b]] := by
  have : EqOn _ (fun (t : ℝ) ↦ -s * (t : ℂ) ^ (-(s + 1))) [[a, b]] :=
    fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero <| xpos_of_uIcc ha hx
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c := -s) |>.congr this
  exact fun x hx ↦ ofReal_mem_slitPlane.mpr <| xpos_of_uIcc ha hx

lemma ZetaSum_aux1 {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (s_ne_zero : s ≠ 0) (ha : a ∈ Ioo 0 b) :
    ∑ n ∈ Finset.Ioc a b, 1 / (n : ℂ) ^ s =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) + 1 / 2 * (1 / b ^ (s)) - 1 / 2 * (1 / a ^ s)
      + s * ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  let φ := fun (x : ℝ) ↦ 1 / (x : ℂ) ^ s
  let φ' := fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))
  have xpos : ∀ x ∈ [[(a : ℝ), b]], 0 < x := fun x hx ↦ xpos_of_uIcc ha hx
  have φDiff : ∀ x ∈ [[(a : ℝ), b]], HasDerivAt φ (deriv φ x) x :=
    fun x hx ↦ ZetaSum_aux1φDiff (xpos x hx)
  have φderiv : ∀ x ∈ [[(a : ℝ), b]], deriv φ x = φ' x := by
    exact fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero (xpos x hx)
  have derivφCont : ContinuousOn (deriv φ) [[a, b]] := ZetaSum_aux1derivφCont s_ne_zero ha
  convert sum_eq_int_deriv (by linarith) (by exact_mod_cast ha.2) φDiff derivφCont using 1
  · congr <;> simp only [Nat.floor_natCast]
  · rw [Nat.floor_natCast, Nat.floor_natCast, ← intervalIntegral.integral_const_mul]
    simp_rw [mul_div, ← mul_div, φ, ZetaSum_aux1₁ s_ne_one ha]
    conv => rhs; rw [sub_eq_add_neg]
    congr; any_goals norm_cast; simp only [one_div, add_sub_cancel_left]
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr]
    simp only [φ, one_div] at φderiv
    intro x hx; simp_rw [φderiv x hx, φ']; ring_nf

lemma ZetaSum_aux1_1' {a b x : ℝ} (apos : 0 < a) (hx : x ∈ Icc a b) : 0 < x :=
  lt_of_lt_of_le apos hx.1

lemma ZetaSum_aux1_1 {a b x : ℝ} (apos : 0 < a) (a_lt_b : a < b) (hx : x ∈ [[a, b]]) : 0 < x :=
  lt_of_lt_of_le apos (uIcc_of_le a_lt_b.le ▸ hx).1

lemma ZetaSum_aux1_2 {a b : ℝ} {c : ℝ} (apos : 0 < a) (a_lt_b : a < b)
    (h : c ≠ 0 ∧ 0 ∉ [[a, b]]) :
    ∫ (x : ℝ) in a..b, 1 / x ^ (c+1) = (a ^ (-c) - b ^ (-c)) / c := by
  rw [(by ring : (a ^ (-c) - b ^ (-c)) / c = (b ^ (-c) - a ^ (-c)) / (-c))]
  have := integral_rpow (a := a) (b := b) (r := -c-1) (Or.inr ⟨by simp [h.1], h.2⟩)
  simp only [sub_add_cancel] at this
  rw [← this]
  apply intervalIntegral.integral_congr
  intro x hx
  have : 0 ≤ x := (ZetaSum_aux1_1 apos a_lt_b hx).le
  simp [div_rpow_eq_rpow_neg _ _ _ this, sub_eq_add_neg, add_comm]

lemma ZetaSum_aux1_3 (x : ℝ) : ‖(⌊x⌋ + 1/2 - x)‖ ≤ 1/2 :=
  abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]), (by linarith [Int.floor_le x])⟩

lemma ZetaSum_aux1_4' (x : ℝ) (hx : 0 < x) (s : ℂ) :
      ‖(⌊x⌋ + 1 / 2 - (x : ℝ)) / (x : ℂ) ^ (s + 1)‖ =
      ‖⌊x⌋ + 1 / 2 - x‖ / x ^ ((s + 1).re) := by
  simp_rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, ← norm_real]
  simp

lemma ZetaSum_aux1_4 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} :
  ∫ (x : ℝ) in a..b, ‖(↑⌊x⌋ + (1 : ℝ) / 2 - ↑x) / (x : ℂ) ^ (s + 1)‖ =
    ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s + 1).re := by
  apply intervalIntegral.integral_congr
  exact fun x hx ↦ ZetaSum_aux1_4' x (ZetaSum_aux1_1 apos a_lt_b hx) s

lemma ZetaSum_aux1_5a {a b : ℝ} (apos : 0 < a) {s : ℂ} (x : ℝ)
  (h : x ∈ Icc a b) : |↑⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤ 1 / x ^ (s.re + 1) := by
  apply div_le_div_of_nonneg_right _ _
  · exact le_trans (ZetaSum_aux1_3 x) (by norm_num)
  · apply Real.rpow_nonneg <| le_of_lt (ZetaSum_aux1_1' apos h)

lemma ZetaSum_aux1_5b {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ 1 / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  refine continuousOn_const.div ?_ ?_ |>.intervalIntegrable_of_Icc (le_of_lt a_lt_b)
  · exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt <| ZetaSum_aux1_1' apos hx)
  · exact fun x hx h ↦ by rw [Real.rpow_eq_zero] at h <;> linarith [ZetaSum_aux1_1' apos hx]

open MeasureTheory

lemma measurable_floor_add_half_sub : Measurable fun (u : ℝ) ↦ ↑⌊u⌋ + 1 / 2 - u := by
  refine Measurable.add ?_ measurable_const |>.sub measurable_id
  exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor

open MeasureTheory

lemma ZetaSum_aux1_5c {a b : ℝ} {s : ℂ} :
    let g : ℝ → ℝ := fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1);
    AEStronglyMeasurable g
      (Measure.restrict volume (Ι a b)) := by
  intro
  refine (Measurable.div ?_ <| measurable_id.pow_const _).aestronglyMeasurable
  exact _root_.continuous_abs.measurable.comp measurable_floor_add_half_sub

lemma ZetaSum_aux1_5d {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  set g : ℝ → ℝ := (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1))
  apply ZetaSum_aux1_5b apos a_lt_b σpos |>.mono_fun ZetaSum_aux1_5c ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, one_div, norm_inv, abs_div, _root_.abs_abs]
  conv => rw [div_eq_mul_inv, ← one_div]; rhs; rw [← one_mul |x ^ (s.re + 1)|⁻¹]
  refine mul_le_mul ?_ (le_refl _) (by simp) <| by norm_num
  exact le_trans (ZetaSum_aux1_3 x) <| by norm_num

lemma ZetaSum_aux1_5 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤
    ∫ (x : ℝ) in a..b, 1 / x ^ (s.re + 1) := by
  apply intervalIntegral.integral_mono_on (le_of_lt a_lt_b) ?_ ?_
  · exact ZetaSum_aux1_5a apos
  · exact ZetaSum_aux1_5d apos a_lt_b σpos
  · exact ZetaSum_aux1_5b apos a_lt_b σpos

lemma ZetaBnd_aux1a {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
    ∫ x in a..b, ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ ≤
      (a ^ (-s.re) - b ^ (-s.re)) / s.re := by
  calc
    _ = ∫ x in a..b, |(⌊x⌋ + 1 / 2 - x)| / x ^ (s+1).re := ZetaSum_aux1_4 apos a_lt_b
    _ ≤ ∫ x in a..b, 1 / x ^ (s.re + 1) := ZetaSum_aux1_5 apos a_lt_b σpos
    _ = (a ^ (-s.re) - b ^ (-s.re)) / s.re := ?_
  refine ZetaSum_aux1_2 (c := s.re) apos a_lt_b ⟨ne_of_gt σpos, ?_⟩
  exact fun h ↦ (lt_self_iff_false 0).mp <| ZetaSum_aux1_1 apos a_lt_b h

lemma Finset.Ioc_eq_Ico (M N : ℕ) : Finset.Ioc N M = Finset.Ico (N + 1) (M + 1) := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega

lemma finsetSum_tendsto_tsum {N : ℕ} {f : ℕ → ℂ} (hf : Summable f) :
    Tendsto (fun (k : ℕ) ↦ ∑ n ∈ Finset.Ico N k, f n) atTop (𝓝 (∑' (n : ℕ), f (n + N))) := by
  have := Summable.hasSum_iff_tendsto_nat hf (m := ∑' (n : ℕ), f n) |>.mp hf.hasSum
  have const := tendsto_const_nhds (α := ℕ) (x := ∑ i ∈ Finset.range N, f i) (f := atTop)
  have := Filter.Tendsto.sub this const
  rw [← hf.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [Filter.mem_atTop (N + 1)]
  intro M hM
  rw [Finset.sum_Ico_eq_sub]
  linarith

lemma Complex.cpow_tendsto {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun (x : ℕ) ↦ (x : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  have one_sub_s_re_ne : (1 - s).re ≠ 0 := by simp only [sub_re, one_re]; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
  rw [(by simp only [sub_re, one_re, neg_sub] : (1 - s).re = - (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop; simp [s_re_gt]

lemma Complex.cpow_inv_tendsto {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun (x : ℕ) ↦ ((x : ℂ) ^ s)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, Complex.norm_natCast_cpow_of_re_ne_zero _ <| ne_of_gt hs]
  apply Filter.Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop

lemma ZetaSum_aux2a : ∃ C, ∀ (x : ℝ), ‖⌊x⌋ + 1 / 2 - x‖ ≤ C := by
  use 1 / 2; exact ZetaSum_aux1_3

lemma ZetaSum_aux3 {N : ℕ} {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun k ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) atTop
    (𝓝 (∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s)) := by
  let f := fun (n : ℕ) ↦ 1 / (n : ℂ) ^ s
  have hf := summable_one_div_nat_cpow.mpr s_re_gt
  simp_rw [Finset.Ioc_eq_Ico]
  convert finsetSum_tendsto_tsum (f := fun n ↦ f (n + 1)) (N := N) ?_ using 1
  · ext k
    rw [Finset.sum_Ico_add']
  · congr; ext n; simp only [one_div, Nat.cast_add, Nat.cast_one, f]
  · rwa [summable_nat_add_iff (k := 1)]

lemma integrableOn_of_Zeta0_fun {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) (Ioi N)
    MeasureTheory.volume := by
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply MeasureTheory.Integrable.bdd_mul (c := c) ?_ ?_
  · apply MeasureTheory.ae_of_all
    convert hc; simp only [← Complex.norm_real]; simp
  · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [s_re_gt])
  · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor

lemma ZetaSum_aux2 {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 1 < s.re) :
    ∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  have s_ne_zero : s ≠ 0 := fun hs ↦ by linarith [zero_re ▸ hs ▸ s_re_gt]
  have s_ne_one : s ≠ 1 := fun hs ↦ (lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
  apply tendsto_nhds_unique (X := ℂ) (Y := ℕ) (l := atTop)
    (f := fun k ↦ ((k : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) +
      1 / 2 * (1 / ↑k ^ s) - 1 / 2 * (1 / ↑N ^ s)
      + s * ∫ (x : ℝ) in (N : ℝ)..k, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
    (b := (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
  · apply Filter.Tendsto.congr'
      (f₁ := fun (k : ℕ) ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) (l₁ := atTop)
    · apply Filter.eventually_atTop.mpr
      use N + 1
      intro k hk
      exact ZetaSum_aux1 (a := N) (b := k) s_ne_one s_ne_zero ⟨N_pos, hk⟩
    · exact ZetaSum_aux3 s_re_gt
  · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    · rw [(by ring : -↑N ^ (1 - s) / (1 - s) = (0 - ↑N ^ (1 - s)) / (1 - s) + 0)]
      apply cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div, one_mul, one_div, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
      apply Tendsto.div_const <| cpow_inv_tendsto (by positivity)
    · simp_rw [mul_comm_div, one_mul, one_div, cpow_neg]; exact tendsto_const_nhds
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := N)
        (b := (fun (n : ℕ) ↦ (n : ℝ)))
        (integrableOn_of_Zeta0_fun N_pos <| by positivity) tendsto_natCast_atTop_atTop

open MeasureTheory

lemma ZetaBnd_aux1b (N : ℕ) (Npos : 1 ≤ N) {σ t : ℝ} (σpos : 0 < σ) :
    ‖∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖
    ≤ N ^ (-σ) / σ := by
  apply le_trans (by apply norm_integral_le_integral_norm)
  apply le_of_tendsto (x := atTop (α := ℝ)) (f := fun (t : ℝ) ↦ ∫ (x : ℝ) in N..t,
    ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) ?_ ?_
  · apply intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop) (b := id)
      (f := fun (x : ℝ) ↦ ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) N ?_ ?_ |>.congr' ?_
    · filter_upwards [Filter.mem_atTop ((N : ℝ))]
      intro u hu
      simp only [id_eq, intervalIntegral.integral_of_le hu, norm_div]
      apply setIntegral_congr_fun (by simp)
      intro x hx; beta_reduce
      iterate 2 (rw [norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1])])
      simp
    · apply IntegrableOn.integrable ?_ |>.norm
      convert! integrableOn_of_Zeta0_fun (s := σ + t * I) Npos (by simp [σpos]) using 1
      simp_rw [div_eq_mul_inv, cpow_neg]
    · exact fun ⦃_⦄ a ↦ a
  · filter_upwards [mem_atTop (N + 1 : ℝ)] with t ht
    have : (N ^ (-σ) - t ^ (-σ)) / σ ≤ N ^ (-σ) / σ :=
      div_le_div_iff_of_pos_right σpos |>.mpr (by simp [Real.rpow_nonneg (by linarith)])
    apply le_trans ?_ this
    convert! ZetaBnd_aux1a (a := N) (b := t) (by positivity) (by linarith) ?_ <;> simp [σpos]

lemma isOpen_aux : IsOpen {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  refine IsOpen.inter isOpen_ne ?_
  exact isOpen_lt (g := fun (z : ℂ) ↦ z.re) (by continuity) (by continuity)

open MeasureTheory

lemma integrable_log_over_pow {r : ℝ} (rneg : r < 0) {N : ℕ} (Npos : 0 < N) :
    IntegrableOn (fun (x : ℝ) ↦ ‖x ^ (r - 1)‖ * ‖Real.log x‖) <| Ioi N := by
  apply IntegrableOn.mono_set (hst := Set.Ioi_subset_Ici <| le_refl (N : ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := fun x ↦ x ^ (r / 2 - 1))
  · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx; left; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
    · apply continuous_id.continuousOn.log ?_ |>.abs
      intro x hx; simp only [id_eq]; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
  · have := isLittleO_log_rpow_atTop (r := -r / 2) (by linarith) |>.isBigO
    rw [Asymptotics.isBigO_iff_eventually, Filter.eventually_atTop] at this
    obtain ⟨C, hC⟩ := this
    have hh := hC C (by simp)
    rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
    have := Filter.eventually_atTop.mp hh
    obtain ⟨x₀, hx₀ ⟩ := this
    filter_upwards [hh, Filter.mem_atTop x₀, Filter.mem_atTop 1]
    intro x hx x_gt x_pos
    use C
    intro y hy
    simp only [norm_mul, Real.norm_eq_abs, _root_.abs_abs]
    simp only [Real.norm_eq_abs] at hx
    have y_pos : 0 < y := by linarith
    have : y ^ (r / 2 - 1) = y ^ (r - 1) * y ^ (-r / 2) := by
      rw [← Real.rpow_add y_pos]; ring_nf
    rw [this, abs_mul]
    have y_gt : y ≥ x₀ := by linarith
    have := hx₀ y y_gt
    simp only [Real.norm_eq_abs] at this
    rw [← mul_assoc, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbc := this) (a := |y ^ (r - 1)|) (ha := by simp)
  · have := integrableOn_Ioi_rpow_iff (s := r / 2 - 1) (t := N) (by simp [Npos]) |>.mpr
      (by linarith [rneg])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1

open MeasureTheory

lemma integrableOn_of_Zeta0_fun_log {N : ℕ} (Npos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) * (-Real.log x)) (Ioi N)
    volume := by
  simp_rw [mul_assoc]
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply Integrable.bdd_mul (c := c) ?_ ?_ ?_
  · simp only [neg_add_rev, mul_neg, add_comm, ← sub_eq_add_neg]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      · intro x hx
        apply ContinuousWithinAt.cpow ?_ continuous_const.continuousWithinAt ?_
        · exact RCLike.continuous_ofReal.continuousWithinAt
        · simp only [ofReal_mem_slitPlane]; linarith [mem_Ioi.mp hx]
      · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx; simp only [id_eq]; linarith [mem_Ioi.mp hx]
    · simp only [norm_mul, norm_real]
      have := integrable_log_over_pow (r := -s.re) (by linarith) Npos
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp only [mul_eq_mul_right_iff, norm_eq_zero, Real.log_eq_zero]
      left
      have xpos : 0 < x := by linarith [mem_Ioi.mp hx]
      simp [norm_cpow_eq_rpow_re_of_pos xpos, Real.abs_rpow_of_nonneg xpos.le,
        abs_eq_self.mpr xpos.le]
  · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (fun _ _ ↦ trivial) Int.measurable_floor
  · apply MeasureTheory.ae_of_all
    convert hc with _ x; simp only [← Complex.norm_real]; simp

open MeasureTheory

lemma hasDerivAt_Zeta0Integral {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : s ∈ {s | 0 < s.re}) :
  HasDerivAt (fun z ↦ ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-z - 1))
    (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x)) s := by
  simp only [mem_setOf_eq] at hs
  set f : ℝ → ℂ := fun x ↦ (⌊x⌋ : ℂ) + 1 / 2 - x
  set F : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * f x
  set F' : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * (- Real.log x) * f x
  set ε := s.re / 2
  have ε_pos : 0 < ε := by aesop
  set bound : ℝ → ℝ := fun x ↦ |x ^ (- s.re / 2 - 1)| * |Real.log x|
  let μ : Measure ℝ := volume.restrict (Ioi (N : ℝ))
  have hF_meas : ∀ᶠ (z : ℂ) in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    have : {z : ℂ | 0 < z.re} ∈ 𝓝 s := by
      rw [mem_nhds_iff]
      refine ⟨{z | 0 < z.re}, fun ⦃a⦄ a ↦ a, isOpen_lt continuous_const Complex.continuous_re, hs⟩
    filter_upwards [this] with z hz
    convert! integrableOn_of_Zeta0_fun Npos hz |>.aestronglyMeasurable using 1
    simp only [F, f]; ext x; ring_nf
  have hF_int : Integrable (F s) μ := by
    convert! integrableOn_of_Zeta0_fun Npos hs |>.integrable using 1
    simp only [F, f]; ext x; ring_nf
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    convert! integrableOn_of_Zeta0_fun_log Npos hs |>.aestronglyMeasurable using 1
    simp only [F', f]; ext x; ring_nf
  have IoiSubIoi1 : (Ioi (N : ℝ)) ⊆ {x | 1 < x} :=
      fun x hx ↦ lt_of_le_of_lt (by simp only [Nat.one_le_cast]; omega) <| mem_Ioi.mp hx
  have measSetIoi1 : MeasurableSet {x : ℝ | 1 < x} := (isOpen_lt' 1).measurableSet
  have h_bound1 :
    ∀ᵐ (x : ℝ) ∂volume.restrict {x | 1 < x}, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
    intro z hz
    simp only [F', f, bound]
    calc _ = ‖(x : ℂ) ^ (-z - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := by
            simp only [mul_neg, one_div, neg_mul, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
              ← (by simp : (((⌊x⌋ + 2⁻¹ - x) : ℝ) : ℂ) = (⌊x⌋ : ℂ) + 2⁻¹ - ↑x),
              Complex.norm_real]
         _ = ‖x ^ (-z.re - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := ?_
         _ = |x ^ (-z.re - 1)| * |(Real.log x)| * |(⌊x⌋ + 1 / 2 - x)| := by simp
         _ ≤ _ := ?_
    · congr! 2
      simp only [Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith),
        sub_re, neg_re, one_re]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    · rw [mul_comm, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ <| abs_nonneg _
      simp only [Metric.mem_ball, ε, Complex.dist_eq] at hz
      apply le_trans (b := 1 * |x ^ (-z.re - 1)|)
      · apply mul_le_mul_of_nonneg_right (le_trans (ZetaSum_aux1_3 _) (by norm_num)) <| abs_nonneg _
      · simp_rw [one_mul, Real.abs_rpow_of_nonneg (by linarith : 0 ≤ x)]
        apply Real.rpow_le_rpow_of_exponent_le <| le_abs.mpr (by left; exact hx.le)
        have := abs_le.mp <| le_trans (abs_re_le_norm (z-s)) hz.le
        simp only [sub_re, neg_le_sub_iff_le_add, tsub_le_iff_right] at this
        linarith [this.1]
  have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    exact h_bound1
  have bound_integrable : Integrable bound μ := by
    simp only [bound]
    convert! integrable_log_over_pow (r := -s.re / 2) (by linarith) Npos using 0
  have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    simp only [F, F', f]
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    filter_upwards [h_bound1, self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
    intro z hz
    convert! HasDerivAt.mul_const (c := fun (w : ℂ) ↦ (x : ℂ) ^ (-w-1))
      (c' := (x : ℂ) ^ (-z-1) * -Real.log x) (d := (⌊x⌋ : ℝ) + 1 / 2 - x) ?_ using 1
    convert! HasDerivAt.comp (h := fun w ↦ -w-1) (h' := -1) (h₂ := fun w ↦ x ^ w)
      (h₂' := x ^ (-z-1) * Real.log x) (x := z) ?_ ?_ using 0
    · simp only [mul_neg, mul_one]; congr! 2
    · convert! HasDerivAt.const_cpow (c := (x : ℂ)) (f := fun w ↦ w) (f' := 1) (x := -z-1)
        (hasDerivAt_id _) ?_ using 1
      · simp only [mul_one, mul_eq_mul_left_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq]
        left
        rw [Complex.ofReal_log]
        linarith
      · right
        intro h
        simp only [Metric.mem_ball, ε, Complex.dist_eq,
          neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
        have := (abs_le.mp <| le_trans (abs_re_le_norm (-1-s)) hz.le).1
        simp only [sub_re, neg_re, one_re, neg_le_sub_iff_le_add, le_neg_add_iff_add_le] at this
        linarith
    · apply hasDerivAt_id _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := s)
    (s := Metric.ball s ε) (bound := bound) (μ := μ) (Metric.ball_mem_nhds s ε_pos)
    hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
  · ext a; simp only [one_div, F, f]; ring_nf
  · simp only [one_div, mul_neg, neg_mul, neg_inj, F', f]; ring_nf

noncomputable def riemannZeta0' (N : ℕ) (s : ℂ) : ℂ :=
    ∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * Real.log n +
    (-N ^ (1 - s) / (1 - s) ^ 2 + Real.log N * N ^ (1 - s) / (1 - s)) +
    Real.log N * N ^ (-s) / 2 +
    (1 * (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1)) +
    s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x))

lemma HasDerivAt_neg_cpow_over2 {N : ℕ} (Npos : 0 < N) (s : ℂ) :
    HasDerivAt (fun x : ℂ ↦ -(N : ℂ) ^ (-x) / 2) (-((- Real.log N) * (N : ℂ) ^ (-s)) / 2) s := by
  convert! hasDerivAt_neg' s |>.const_cpow (c := N) (by aesop) |>.neg |>.div_const _ using 1
  simp [mul_comm]

lemma HasDerivAt_cpow_over_var (N : ℕ) {z : ℂ} (z_ne_zero : z ≠ 0) :
    HasDerivAt (fun z ↦ -(N : ℂ) ^ z / z)
      (((N : ℂ) ^ z / z ^ 2) - (Real.log N * N ^ z / z)) z := by
  simp_rw [div_eq_mul_inv]
  convert! HasDerivAt.mul (c := fun z ↦ - (N : ℂ) ^ z) (d := fun z ↦ z⁻¹)
    (c' := - (N : ℂ) ^ z * Real.log N)
    (d' := - (z ^ 2)⁻¹) ?_ ?_ using 1
  · simp only [natCast_log, neg_mul, mul_neg, neg_neg]
    ring_nf
  · simp only [natCast_log, neg_mul]
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c := (N : ℂ)) (f := id) (f' := 1) (x := z) (hasDerivAt_id z)
      (by simp [z_ne_zero]) using 1
    simp only [id_eq, mul_one]
  · exact hasDerivAt_inv z_ne_zero

lemma HasDerivAtZeta0 {N : ℕ} (Npos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    HasDerivAt (riemannZeta0 N) (riemannZeta0' N s) s := by
  unfold riemannZeta0 riemannZeta0'
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c := n) (by aesop) using 1
    all_goals (ring_nf; simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂ := fun z ↦ -(N : ℂ) ^ z / z) (h := fun z ↦ 1 - z) (h' := -1)
      (h₂' := ((N : ℂ) ^ (1 - s) / (1 - s) ^ 2 - Real.log (N : ℝ) * (N : ℂ) ^ (1 - s) / (1 - s)))
      (x := s) ?_ ?_ using 1
    · ring_nf
    · exact HasDerivAt_cpow_over_var N (by rw [sub_ne_zero]; exact s_ne_one.symm)
    · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1; simp
  · convert! HasDerivAt_neg_cpow_over2 Npos s using 1; simp only [natCast_log, neg_mul, neg_neg]
  · simp_rw [div_cpow_eq_cpow_neg, neg_add, ← sub_eq_add_neg]
    convert! hasDerivAt_id s |>.mul <| hasDerivAt_Zeta0Integral Npos reS_pos using 1

lemma HolomorphicOn_riemannZeta0 {N : ℕ} (N_pos : 0 < N) :
    HolomorphicOn (riemannZeta0 N) {s : ℂ | s ≠ 1 ∧ 0 < s.re} :=
  fun _ ⟨hs₁, hs₂⟩ ↦ (HasDerivAtZeta0 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt

lemma HolomorphicOn_riemannZeta :
    HolomorphicOn riemannZeta {s : ℂ | s ≠ 1} := by
  intro z hz
  simp only [mem_setOf_eq] at hz
  exact (differentiableAt_riemannZeta hz).differentiableWithinAt

lemma isPathConnected_aux : IsPathConnected {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  use (2 : ℂ)
  constructor
  · simp
  intro w hw; simp only [ne_eq, mem_setOf_eq] at hw
  by_cases w_im : w.im = 0
  · apply JoinedIn.trans (y := 1 + I)
    · let f : ℝ → ℂ := fun t ↦ (1 + I) * t + 2 * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re, one_re,
        I_re, add_zero, ofReal_re, one_mul, add_im, one_im, I_im, zero_add, ofReal_im, mul_zero,
        sub_zero, re_ofNat, sub_re, im_ofNat, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      refine ⟨?_, by linarith⟩
      intro h
      rw [Complex.ext_iff] at h; simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · let f : ℝ → ℂ := fun t ↦ w * t + (1 + I) * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re,
        ofReal_re, ofReal_im, mul_zero, sub_zero, one_re, I_re, add_zero, sub_re, one_mul, add_im,
        one_im, I_im, zero_add, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      simp only [mem_setOf_eq]
      constructor
      · intro h
        refine hw.1 ?_
        rw [Complex.ext_iff] at h
        have : x = 1 := by linarith [(by apply And.right; simpa [w_im] using h : 1 - x = 0)]
        rw [Complex.ext_iff, one_re, one_im]; exact ⟨by simpa [this, w_im] using h, w_im⟩
      · by_cases hxx : x = 0
        · simp only [hxx]; linarith
        · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
          have : 0 ≤ 1 - x := by linarith
          have := hw.2
          positivity
  · let f : ℝ → ℂ := fun t ↦ w * t + 2 * (1 - t)
    have cont : Continuous f := by continuity
    apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
    simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re, ofReal_re,
      ofReal_im, mul_zero, sub_zero, re_ofNat, sub_re, one_re, im_ofNat, sub_im, one_im, sub_self,
      f]
    intro x hx; simp only [mem_Icc] at hx
    constructor
    · intro h
      rw [Complex.ext_iff] at h;
      simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · by_cases hxx : x = 0
      · simp only [hxx]; linarith
      · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
        have : 0 ≤ 1 - x := by linarith
        have := hw.2
        positivity

lemma Zeta0EqZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    riemannZeta0 N s = riemannZeta s := by
  let f := riemannZeta
  let g := riemannZeta0 N
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have f_an : AnalyticOnNhd ℂ f U := by
    apply (HolomorphicOn_riemannZeta.analyticOnNhd isOpen_ne).mono
    simp only [ne_eq, setOf_subset_setOf, and_imp, U]
    exact fun a ha _ ↦ ha
  have g_an : AnalyticOnNhd ℂ g U := (HolomorphicOn_riemannZeta0 N_pos).analyticOnNhd isOpen_aux
  have preconU : IsPreconnected U := by
    apply IsConnected.isPreconnected
    apply (IsOpen.isConnected_iff_isPathConnected isOpen_aux).mpr isPathConnected_aux
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have s_mem : s ∈ U := by simp [U, reS_pos, s_ne_one]
  convert (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
  have u_mem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := by
    apply mem_nhds_iff.mpr
    use {z : ℂ | 1 < z.re}
    simp only [setOf_subset_setOf, imp_self, forall_const, mem_setOf_eq, re_ofNat,
      Nat.one_lt_ofNat, and_true, true_and]
    exact isOpen_lt (by continuity) (by continuity)
  filter_upwards [u_mem]
  intro z hz
  simp only [f,g, zeta_eq_tsum_one_div_nat_cpow hz, riemannZeta0_apply]
  nth_rewrite 2 [neg_div]
  rw [← sub_eq_add_neg, ← ZetaSum_aux2 N_pos hz,
    ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N + 1)]
  norm_cast

open MeasureTheory

open MeasureTheory

open MeasureTheory

open MeasureTheory

end

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
section
open Complex Set MeasureTheory Real

noncomputable section

namespace Zeta23

namespace RvM

theorem norm_riemannZeta_le_of_re_pos {s : ℂ} (hσ : 0 < s.re) (hs : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ / s.re := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hσ
  have hint := ZetaBnd_aux1b 1 le_rfl (σ := s.re) (t := s.im) hσ
  rw [re_add_im] at hint
  simp only [Nat.cast_one, Real.one_rpow] at hint
  rw [← Zeta0EqZeta (N := 1) one_pos hσ hs]
  simp only [riemannZeta0, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
    Complex.zero_cpow hs0, Nat.cast_one, Complex.one_cpow, div_one, div_zero, zero_add]
  set J := ∫ x in Ioi (1 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) / (x : ℂ) ^ (s + 1) with hJ
  calc ‖(1 : ℂ) + -1 / (1 - s) + -1 / 2 + s * J‖
      = ‖(1 / 2 : ℂ) + -(1 / (1 - s)) + s * J‖ := by ring_nf
    _ ≤ ‖(1 / 2 : ℂ)‖ + ‖-(1 / (1 - s))‖ + ‖s * J‖ := norm_add₃_le
    _ = 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ * ‖J‖ := by
        simp [norm_neg]
    _ ≤ 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ * (1 / s.re) := by gcongr
    _ = 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ / s.re := by ring

theorem zeta_growth_right_at (s : ℂ) (hσ : (0.15 : ℝ) ≤ s.re) (h1 : 1 ≤ ‖s - 1‖) :
    ‖riemannZeta s‖ ≤ 20 / 3 * (|s.im| + 3) ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  have hσpos : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at h1
  have h := norm_riemannZeta_le_of_re_pos hσpos hs1
  have h1' : 1 / ‖1 - s‖ ≤ 1 := by
    rw [norm_sub_rev] at h1
    rw [div_le_one (by linarith)]
    exact h1
  have hσ' : (3 : ℝ) / 20 ≤ s.re := by
    have := hσ; norm_num at this ⊢; linarith
  have h2 : ‖s‖ / s.re ≤ 1 + 20 / 3 * |s.im| := by
    have hn : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hσpos] at hn
    calc ‖s‖ / s.re ≤ (s.re + |s.im|) / s.re := by gcongr
      _ = 1 + |s.im| / s.re := by field_simp
      _ ≤ 1 + |s.im| / (3 / 20) := by gcongr
      _ = 1 + 20 / 3 * |s.im| := by ring
  have ht : 0 ≤ |s.im| := abs_nonneg _
  linarith [h, h1', h2, ht]

theorem zeta_growth_right :
    ∃ A C : ℝ, 0 < C ∧ ∀ s : ℂ, (0.15 : ℝ) ≤ s.re → 1 ≤ ‖s - 1‖ →
      ‖riemannZeta s‖ ≤ C * (|s.im| + 3) ^ A :=
  ⟨1, 20 / 3, by norm_num, zeta_growth_right_at⟩

theorem norm_riemannZeta_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
  have hs1 : 1 < s.re := by linarith
  
  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with hf
  have hsum : Summable f := by
    have h0 := Complex.summable_one_div_nat_cpow.mpr hs1
    have := (summable_nat_add_iff 1).mpr h0
    simpa [f] using this
  have hzeta : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_add_one_cpow hs1
  have hf0 : f 0 = 1 := by simp [f]
  have hsplit : riemannZeta s - 1 = ∑' n, f (n + 1) := by
    rw [hzeta, hsum.tsum_eq_zero_add, hf0]; ring
  
  have hle : ∀ n : ℕ, ‖f (n + 1)‖ ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
    intro n
    have hpos : 0 < n + 2 := by omega
    have hf1 : f (n + 1) = 1 / ((n + 2 : ℕ) : ℂ) ^ s := by
      simp only [f]
      congr 2
      push_cast
      ring
    rw [hf1, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hpos]
    have hbase : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hpos
    have hpow : ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le hbase hs
    rw [Real.rpow_two] at hpow
    have h2pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ 2 := by positivity
    calc 1 / ((n + 2 : ℕ) : ℝ) ^ s.re ≤ 1 / ((n + 2 : ℕ) : ℝ) ^ 2 :=
          one_div_le_one_div_of_le h2pos hpow
      _ = 1 / ((n : ℝ) + 2) ^ 2 := by push_cast; ring
  have htwo : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    norm_num [Finset.sum_range_succ] at h
    exact h.congr_fun fun n => by ring
  rw [hsplit]
  have hsum' : Summable (fun n => f (n + 1)) := (summable_nat_add_iff 1).mpr hsum
  calc ‖∑' n, f (n + 1)‖ ≤ ∑' n, ‖f (n + 1)‖ := norm_tsum_le_tsum_norm hsum'.norm
    _ ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ 2 := hsum'.norm.tsum_le_tsum hle htwo.summable
    _ = Real.pi ^ 2 / 6 - 1 := htwo.tsum_eq

theorem norm_riemannZeta_ge_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    2 - Real.pi ^ 2 / 6 ≤ ‖riemannZeta s‖ := by
  have h := norm_riemannZeta_sub_one_le hs
  have h' : ‖(1 : ℂ)‖ - ‖1 - riemannZeta s‖ ≤ ‖riemannZeta s‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) (1 - riemannZeta s)
  rw [norm_sub_rev] at h'
  simp only [norm_one] at h'
  linarith

lemma one_third_lt_two_sub_pi_sq_div_six : (1 / 3 : ℝ) < 2 - Real.pi ^ 2 / 6 := by
  have := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

theorem zeta_lower_bound_two : ∀ t : ℝ, (1 / 3 : ℝ) ≤ ‖riemannZeta (2 + t * I)‖ := by
  intro t
  have h := norm_riemannZeta_ge_of_two_le_re (s := 2 + t * I) (by simp)
  linarith [one_third_lt_two_sub_pi_sq_div_six]

end RvM

end Zeta23

end
end

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
section
open Set

noncomputable section

namespace Zeta23

@[simp] lemma reflect_re (ρ : ℂ) : (reflect ρ).re = 1 - ρ.re := by simp [reflect]

@[simp] lemma reflect_im (ρ : ℂ) : (reflect ρ).im = ρ.im := by simp [reflect]

@[simp] lemma reflect_reflect (ρ : ℂ) : reflect (reflect ρ) = ρ := by
  simp [reflect]

lemma reflect_injective : Function.Injective reflect :=
  Function.LeftInverse.injective reflect_reflect

namespace ZeroConfig

variable (Z : ZeroConfig) (T₁ T₂ : ℝ)

lemma reflect_mem_window {ρ : ℂ} (h : ρ ∈ Z.window T₁ T₂) : reflect ρ ∈ Z.window T₁ T₂ :=
  ⟨Z.reflect_mem ρ h.1, by simpa [reflect_im] using h.2⟩

theorem N_le_two_mul_half :
    (Z.N T₁ T₂ : ℝ) ≤ 2 * ∑ᶠ ρ ∈ Z.window T₁ T₂ ∩ {ρ | 1 / 2 ≤ ρ.re}, (Z.mult ρ : ℝ) := by
  have hW : (Z.window T₁ T₂).Finite := Z.window_finite T₁ T₂
  set A := Z.window T₁ T₂ ∩ {ρ | ρ.re < 1 / 2} with hAdef
  set B := Z.window T₁ T₂ ∩ {ρ | 1 / 2 ≤ ρ.re} with hBdef
  have hA : A.Finite := hW.subset inter_subset_left
  have hB : B.Finite := hW.subset inter_subset_left
  have hWAB : Z.window T₁ T₂ = A ∪ B := by
    ext ρ
    simp only [hAdef, hBdef, mem_union, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro h
      rcases lt_or_ge ρ.re (1 / 2) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro ρ ⟨_, h1⟩ ⟨_, h2⟩
    simp only [mem_setOf_eq] at h1 h2
    linarith
  have hN : Z.N T₁ T₂ = ∑ᶠ ρ ∈ A, Z.mult ρ + ∑ᶠ ρ ∈ B, Z.mult ρ := by
    unfold ZeroConfig.N
    rw [hWAB, finsum_mem_union hdisj hA hB]
  have himage : reflect '' A ⊆ B := by
    rintro _ ⟨ρ, ⟨hρW, hlt⟩, rfl⟩
    refine ⟨Z.reflect_mem_window T₁ T₂ hρW, ?_⟩
    simp only [mem_setOf_eq, reflect_re] at hlt ⊢
    linarith
  have hAB : ∑ᶠ ρ ∈ A, Z.mult ρ ≤ ∑ᶠ ρ ∈ B, Z.mult ρ := by
    calc ∑ᶠ ρ ∈ A, Z.mult ρ = ∑ᶠ ρ ∈ A, Z.mult (reflect ρ) :=
          finsum_mem_congr rfl (fun ρ hρ => (Z.mult_reflect ρ hρ.1.1).symm)
      _ = ∑ᶠ σ ∈ reflect '' A, Z.mult σ := (finsum_mem_image reflect_injective.injOn).symm
      _ ≤ ∑ᶠ σ ∈ B, Z.mult σ := Z.finsum_mult_mono T₁ T₂ himage inter_subset_left
  have hcast : (∑ᶠ ρ ∈ B, (Z.mult ρ : ℝ)) = ((∑ᶠ ρ ∈ B, Z.mult ρ : ℕ) : ℝ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hB, finsum_mem_eq_finite_toFinset_sum _ hB,
      Nat.cast_sum]
  rw [hcast, hN]
  have hAB' : ((∑ᶠ ρ ∈ A, Z.mult ρ : ℕ) : ℝ) ≤ ((∑ᶠ ρ ∈ B, Z.mult ρ : ℕ) : ℝ) := by
    exact_mod_cast hAB
  push_cast
  linarith

end ZeroConfig

end Zeta23

end
end

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
section
open Complex Set Filter Topology Metric

noncomputable section

namespace Zeta23.RvM

theorem riemannZeta_zeros_finite_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    (K ∩ {ρ : ℂ | ρ ≠ 1 ∧ riemannZeta ρ = 0}).Finite := by
  choose t ht hfin using riemannZeta_zeros_locallyFinite
  obtain ⟨I, -, hcover⟩ := hK.elim_nhds_subcover t (fun z _ => ht z)
  refine (I.finite_toSet.biUnion fun z _ => hfin z).subset ?_
  rintro ρ ⟨hρK, hρ⟩
  obtain ⟨z, hzI, hρz⟩ := mem_iUnion₂.mp (hcover hρK)
  exact mem_iUnion₂.mpr ⟨z, hzI, hρz, hρ⟩

def gfun (s₀ c u : ℂ) (z : ℂ) : ℂ := riemannZeta (s₀ + c * z) * u

lemma comp_affine_analyticAt {s₀ c z : ℂ} (h : s₀ + c * z ≠ 1) :
    AnalyticAt ℂ (fun z : ℂ => riemannZeta (s₀ + c * z)) z := by
  have hζ : AnalyticAt ℂ riemannZeta (s₀ + c * z) := riemannZeta_analyticOnNhd_compl_one _ h
  have haff : AnalyticAt ℂ (fun z : ℂ => s₀ + c * z) z := by fun_prop
  exact hζ.comp_of_eq haff rfl

lemma gfun_analyticAt {s₀ c u z : ℂ} (h : s₀ + c * z ≠ 1) : AnalyticAt ℂ (gfun s₀ c u) z := by
  have h1 := comp_affine_analyticAt h
  have h2 : AnalyticAt ℂ (fun _ : ℂ => u) z := analyticAt_const
  have := h1.mul h2
  exact this

lemma analyticOrderNatAt_gfun {s₀ c u w : ℂ} (hc : c ≠ 0) (hu : u ≠ 0) (h : s₀ + c * w ≠ 1) :
    analyticOrderNatAt (gfun s₀ c u) w = zeroMult (s₀ + c * w) := by
  unfold analyticOrderNatAt zeroMult gfun
  congr 1
  have haff : AnalyticAt ℂ (fun z : ℂ => s₀ + c * z) w := by fun_prop
  have hcomp : AnalyticAt ℂ (fun z => riemannZeta (s₀ + c * z)) w := comp_affine_analyticAt h
  have hmul : (fun z ↦ riemannZeta (s₀ + c * z) * u) =
      (fun z => riemannZeta (s₀ + c * z)) * fun _ => u := rfl
  rw [hmul, analyticOrderAt_mul hcomp analyticAt_const]
  have hconst : analyticOrderAt (fun _ : ℂ => u) w = 0 :=
    (analyticAt_const).analyticOrderAt_eq_zero.mpr hu
  rw [hconst, add_zero]
  have hderiv : deriv (fun z : ℂ => s₀ + c * z) w ≠ 0 := by
    rw [deriv_const_add, deriv_const_mul _ differentiableAt_id, deriv_id'']; simpa using hc
  have := analyticOrderAt_comp_of_deriv_ne_zero (f := riemannZeta) haff hderiv
  simpa [Function.comp_def] using this

def NhalfR (t : ℝ) : ℝ := ∑ᶠ ρ ∈ zetaZeroConfig.window t (t + 1) ∩ {ρ | 1/2 ≤ ρ.re}, (zeroMult ρ : ℝ)

theorem half_count_large :
    ∃ A₁ : ℝ, ∀ t : ℝ, 4 ≤ |t| → NhalfR t ≤ A₁ * Real.log (|t| + 3) := by
  obtain ⟨A, C, hC, hgrowth⟩ := zeta_growth_right
  have hL := zeta_lower_bound_two
  set A' : ℝ := max A 0 with hA'
  have hA'0 : 0 ≤ A' := le_max_right _ _
  
  set r : ℝ := 0.84 with hr
  set R : ℝ := 0.95 with hR
  have hlogRr : 0 < Real.log (R / r) := Real.log_pos (by norm_num [hr, hR])
  refine ⟨1 / Real.log (R / r) * (|Real.log (3 * C)| + 2 * A'), fun t ht => ?_⟩
  
  set c₀ : ℂ := 2 + (t + 1/2 : ℝ) * I with hc₀
  set κ : ℂ := ((19/10 : ℝ) : ℂ) with hκ
  have hκ0 : κ ≠ 0 := by simp [hκ]
  have hnormκ : ‖κ‖ = 1.9 := by simp [hκ]; norm_num
  have hζc₀ : (1/3 : ℝ) ≤ ‖riemannZeta c₀‖ := by simpa [hc₀] using hL (t + 1/2)
  have hζc₀ne : riemannZeta c₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at hζc₀; norm_num at hζc₀
  set u : ℂ := (riemannZeta c₀)⁻¹ with hu
  have hu0 : u ≠ 0 := inv_ne_zero hζc₀ne
  have hnu : ‖u‖ ≤ 3 := by
    rw [hu, norm_inv]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  set g : ℂ → ℂ := gfun c₀ κ u with hg
  
  have hc₀1 : |t + 1/2| ≤ ‖c₀ - 1‖ := by
    have : (c₀ - 1).im = t + 1/2 := by simp [hc₀]
    rw [← this]; exact Complex.abs_im_le_norm _
  have ht' : 3.5 ≤ |t + 1/2| := by
    rcases le_abs'.mp ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hdist : ∀ z : ℂ, ‖z‖ ≤ 1 → |t + 1/2| - 1.9 * ‖z‖ ≤ ‖c₀ + κ * z - 1‖ := by
    intro z hz
    have h1 : ‖c₀ - 1‖ - ‖κ * z‖ ≤ ‖c₀ + κ * z - 1‖ := by
      have := norm_sub_norm_le (c₀ - 1) (-(κ * z))
      rw [norm_neg] at this
      have e : c₀ - 1 - -(κ * z) = c₀ + κ * z - 1 := by ring
      rw [e] at this; linarith
    rw [norm_mul, hnormκ] at h1; linarith
  have hne1 : ∀ z : ℂ, ‖z‖ ≤ 1 → c₀ + κ * z ≠ 1 := by
    intro z hz h
    have := hdist z hz
    rw [h, sub_self, norm_zero] at this
    nlinarith
  
  have hfAnalytic : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact gfun_analyticAt (hne1 z hz)
  have hg0 : g 0 = 1 := by simp [hg, gfun, hu, hζc₀ne]
  have hfin : (SetOfZeros 1 g).Finite := by
    have hK := riemannZeta_zeros_finite_of_isCompact (isCompact_closedBall c₀ (1.9 : ℝ))
    refine (hK.image fun ρ => (ρ - c₀) / κ).subset ?_
    rintro z ⟨hz, hgz⟩
    refine ⟨c₀ + κ * z, ⟨?_, hne1 z hz, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, hnormκ]; nlinarith [norm_nonneg z]
    · simpa [hg, gfun, hu0] using hgz
    · show (c₀ + κ * z - c₀) / κ = z
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hκ0]
  set B : ℝ := 3 * C * (|t| + 6) ^ A' with hB
  have hBpos : 0 < B := by positivity
  have hfz : ∀ z : ℂ, ‖z‖ ≤ R → ‖g z‖ ≤ B := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := hz.trans (by norm_num [hR])
    set s : ℂ := c₀ + κ * z with hs
    have hsre : (0.15:ℝ) ≤ s.re := by
      have : s.re = 2 + 1.9 * z.re := by norm_num [hs, hc₀, hκ]
      rw [this]
      obtain ⟨h1, -⟩ := abs_le.mp ((abs_re_le_norm z).trans hz)
      rw [hR] at h1; nlinarith
    have hs1 : 1 ≤ ‖s - 1‖ := by have := hdist z hz1; rw [hR] at hz; nlinarith
    have hsim : |s.im| + 3 ≤ |t| + 6 := by
      have : s.im = t + 1/2 + 1.9 * z.im := by norm_num [hs, hc₀, hκ]
      rw [this]
      have hzi := (abs_im_le_norm z).trans hz; rw [hR] at hzi
      have h1 := abs_add_le (t + 1/2) (1.9 * z.im)
      have h2 : |1.9 * z.im| ≤ 1.9 * 0.95 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1.9)]; nlinarith
      have h3 : |t + 1/2| ≤ |t| + 1/2 := by simpa using abs_add_le t (1/2)
      linarith
    have h1 : ‖riemannZeta s‖ ≤ C * (|s.im| + 3) ^ A := hgrowth s hsre hs1
    have hbase : 1 ≤ |s.im| + 3 := by linarith [abs_nonneg s.im]
    have h2 : (|s.im| + 3) ^ A ≤ (|s.im| + 3) ^ A' := Real.rpow_le_rpow_of_exponent_le hbase (le_max_left _ _)
    have h3 : (|s.im| + 3) ^ A' ≤ (|t| + 6) ^ A' := Real.rpow_le_rpow (by linarith [abs_nonneg s.im]) hsim hA'0
    calc ‖g z‖ = ‖riemannZeta s‖ * ‖u‖ := by simp [hg, gfun, hs]
      _ ≤ (C * (|t| + 6) ^ A') * 3 := by
          apply mul_le_mul (h1.trans ((mul_le_mul_of_nonneg_left (h2.trans h3) hC.le))) hnu (norm_nonneg _)
          positivity
      _ = B := by rw [hB]; ring
  have hZ := ZerosBound (B := B) (r := r) (R := R) (by norm_num [hr]) (by norm_num [hr])
    (by norm_num [hr, hR]) (by norm_num [hR]) hfAnalytic hg0 hfin hfz
  
  set W : Set ℂ := zetaZeroConfig.window t (t + 1) ∩ {ρ | 1/2 ≤ ρ.re} with hW
  have hWfin : W.Finite := (zetaZeroConfig.window_finite t (t + 1)).subset inter_subset_left
  set φ : ℂ → ℂ := fun ρ => (ρ - c₀) / κ with hφ
  have hφinj : Function.Injective φ := by
    intro a b h; simp only [hφ] at h
    have := congrArg (fun w => c₀ + κ * w) h
    simpa [mul_div_cancel₀ _ hκ0] using this
  have hφinv : ∀ ρ, c₀ + κ * φ ρ = ρ := by intro ρ; simp only [hφ]; field_simp; ring
  have hmemS : ∀ ρ ∈ W, φ ρ ∈ (finiteSetOfZeros_mono (by norm_num [hr] : r < 1) hfin).toFinset := by
    rintro ρ ⟨⟨hρZ, hρt, hρt1⟩, hρre⟩
    simp only [Set.Finite.mem_toFinset]
    have hρ : IsNontrivialZero ρ := hρZ
    refine ⟨?_, ?_⟩
    · 
      simp only [hφ, norm_div, hnormκ]
      rw [div_le_iff₀ (by norm_num), hr]
      have hre : (ρ - c₀).re = ρ.re - 2 := by simp [hc₀]
      have him : (ρ - c₀).im = ρ.im - (t + 1/2) := by simp [hc₀]
      have hsq : ‖ρ - c₀‖ ^ 2 ≤ (0.84 * 1.9) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
        have := hρ.2.2; have := hρre.out
        nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp hsq
    · show g (φ ρ) = 0
      simp only [hg, gfun, hφinv]; rw [hρ.1, zero_mul]
  have hmult : ∀ ρ ∈ W, (zeroMult ρ : ℝ) = (analyticOrderNatAt g (φ ρ) : ℝ) := by
    rintro ρ ⟨⟨hρZ, -, -⟩, -⟩
    have hρ : IsNontrivialZero ρ := hρZ
    rw [analyticOrderNatAt_gfun hκ0 hu0 (by rw [hφinv]; exact hρ.not_trivial.2), hφinv]
  
  have hsum : NhalfR t ≤ ((∑ ρ' ∈ (finiteSetOfZeros_mono (by norm_num [hr] : r < 1) hfin).toFinset,
      analyticOrderNatAt g ρ' : ℕ) : ℝ) := by
    unfold NhalfR
    rw [← hW, finsum_mem_eq_finite_toFinset_sum _ hWfin,
      Finset.sum_congr rfl (fun ρ hρ => hmult ρ (hWfin.mem_toFinset.mp hρ)),
      ← Finset.sum_image (f := fun w => (analyticOrderNatAt g w : ℝ))
        (fun a _ b _ h => hφinj h)]
    push_cast
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro w hw
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hw
      exact hmemS ρ (hWfin.mem_toFinset.mp hρ)
    · intros; positivity
  
  have hlog3 : 1 ≤ Real.log (|t| + 3) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9; linarith [abs_nonneg t]
  have hlog6 : Real.log (|t| + 6) ≤ 2 * Real.log (|t| + 3) := by
    rw [← Real.log_rpow (by positivity), Real.rpow_two]
    apply Real.log_le_log (by positivity); nlinarith [abs_nonneg t]
  have hlogB : Real.log B ≤ (|Real.log (3 * C)| + 2 * A') * Real.log (|t| + 3) := by
    rw [hB, Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)]
    have h1 := le_abs_self (Real.log (3 * C))
    have h2 : |Real.log (3 * C)| ≤ |Real.log (3 * C)| * Real.log (|t| + 3) :=
      le_mul_of_one_le_right (abs_nonneg _) hlog3
    have h3 : A' * Real.log (|t| + 6) ≤ A' * (2 * Real.log (|t| + 3)) :=
      mul_le_mul_of_nonneg_left hlog6 hA'0
    linarith
  calc NhalfR t ≤ _ := hsum
    _ ≤ 1 / Real.log (R / r) * Real.log B := by exact_mod_cast hZ
    _ ≤ 1 / Real.log (R / r) * ((|Real.log (3 * C)| + 2 * A') * Real.log (|t| + 3)) :=
        mul_le_mul_of_nonneg_left hlogB (by positivity)
    _ = _ := by ring

theorem count_small (t : ℝ) (ht : |t| ≤ 4) : (Ncount t (t + 1) : ℝ) ≤ Ncount (-4) 5 := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  have hsub : zetaZeroConfig.window t (t + 1) ⊆ zetaZeroConfig.window (-4) 5 := by
    rintro ρ ⟨hρ, ha, hb⟩; exact ⟨hρ, by linarith, by linarith⟩
  have h' : zetaZeroConfig.N t (t + 1) ≤ zetaZeroConfig.N (-4) 5 :=
    zetaZeroConfig.finsum_mult_mono (-4) 5 hsub subset_rfl
  rw [zetaZeroConfig_N, zetaZeroConfig_N] at h'
  exact_mod_cast h'

theorem zeta_local_zero_count : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ,
    (Ncount t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3) := by
  obtain ⟨A₁, hA₁⟩ := half_count_large
  set K : ℝ := (Ncount (-4) 5 : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max 1 (max (2 * A₁) K), le_max_left _ _, fun t => ?_⟩
  have hlog3 : 1 ≤ Real.log (|t| + 3) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9; linarith [abs_nonneg t]
  have hhalf : (Ncount t (t + 1) : ℝ) ≤ 2 * NhalfR t := by
    have := zetaZeroConfig.N_le_two_mul_half t (t + 1)
    simpa [NhalfR, zetaZeroConfig_N] using this
  rcases le_or_gt 4 |t| with ht | ht
  · calc (Ncount t (t + 1) : ℝ) ≤ 2 * NhalfR t := hhalf
      _ ≤ 2 * (A₁ * Real.log (|t| + 3)) := by
          have := hA₁ t ht; nlinarith
      _ = (2 * A₁) * Real.log (|t| + 3) := by ring
      _ ≤ max 1 (max (2 * A₁) K) * Real.log (|t| + 3) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact le_trans (le_max_left _ _) (le_max_right _ _)
  · calc (Ncount t (t + 1) : ℝ) ≤ K := count_small t ht.le
      _ ≤ K * Real.log (|t| + 3) := le_mul_of_one_le_right hK0 hlog3
      _ ≤ max 1 (max (2 * A₁) K) * Real.log (|t| + 3) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact le_trans (le_max_right _ _) (le_max_right _ _)

end Zeta23.RvM

end
end

/- ===== new part: summing unit windows ===== -/

open Filter Real Finset Chebyshev

namespace OMA.E1095.H2

lemma zeroSet_subset_windows (T : ℝ) :
    zeroSet T ⊆ ⋃ k ∈ Finset.Ico (-⌈T⌉ - 1) ⌈T⌉, Zeta23.zerosIn (k : ℝ) ((k : ℝ) + 1) := by
  intro ρ ⟨hz, h0, h1, him⟩
  obtain ⟨hl, hu⟩ := abs_le.mp him
  simp only [Set.mem_iUnion]
  refine ⟨⌈ρ.im⌉ - 1, ?_, ⟨⟨hz, h0, h1⟩, ?_, ?_⟩⟩
  · rw [Finset.mem_Ico]
    constructor
    · have h2 : ((-⌈T⌉ : ℤ) : ℝ) ≤ ρ.im := by
        push_cast; linarith [Int.le_ceil T]
      have h3 := Int.ceil_le_ceil h2
      rw [Int.ceil_intCast] at h3
      omega
    · have : ⌈ρ.im⌉ ≤ ⌈T⌉ := Int.ceil_le_ceil hu
      omega
  · push_cast; linarith [Int.ceil_lt_add_one ρ.im, Int.le_ceil ρ.im]
  · push_cast; linarith [Int.le_ceil ρ.im]

lemma zeroSet_finite (T : ℝ) : (zeroSet T).Finite :=
  (Set.Finite.biUnion (Finset.finite_toSet _) (fun k _ => Zeta23.zerosIn_finite _ _)).subset
    (zeroSet_subset_windows T)

lemma fiber_le (T : ℝ) (k : ℤ) :
    ∑ ρ ∈ (Zf T).filter (fun ρ => ⌈ρ.im⌉ - 1 = k), (zmult ρ : ℝ) ≤
      (Zeta23.Ncount (k : ℝ) ((k : ℝ) + 1) : ℝ) := by
  have hfin := Zeta23.zerosIn_finite (k : ℝ) ((k : ℝ) + 1)
  unfold Zeta23.Ncount
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  push_cast
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hρ, hk⟩ := hρ
    obtain ⟨hz, h0, h1, _⟩ := mem_zeroSet_of_mem_Zf hρ
    rw [Set.Finite.mem_toFinset]
    refine ⟨⟨hz, h0, h1⟩, ?_, ?_⟩
    · have := Int.ceil_lt_add_one ρ.im
      have h : ((⌈ρ.im⌉ - 1 : ℤ) : ℝ) = k := by rw [hk]
      push_cast at h; linarith
    · have := Int.le_ceil ρ.im
      have h : ((⌈ρ.im⌉ - 1 : ℤ) : ℝ) = k := by rw [hk]
      push_cast at h; linarith
  · intros; positivity

theorem pieceNT_proof : PieceNT := by
  obtain ⟨A, hA1, hA⟩ := Zeta23.RvM.zeta_local_zero_count
  refine ⟨12 * A, fun T hT => ?_⟩
  have hfin := zeroSet_finite T
  have hZf : Zf T = hfin.toFinset := by unfold Zf; rw [dif_pos hfin]
  set N : ℤ := ⌈T⌉ with hN
  have hNT : (N : ℝ) < T + 1 := Int.ceil_lt_add_one T
  have hTN : T ≤ N := Int.le_ceil T
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hstep : ∑ ρ ∈ Zf T, (zmult ρ : ℝ) =
      ∑ k ∈ Finset.Ico (-N - 1) N, ∑ ρ ∈ (Zf T).filter (fun ρ => ⌈ρ.im⌉ - 1 = k), (zmult ρ : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ρ : ℂ => ⌈ρ.im⌉ - 1) (t := Finset.Ico (-N - 1) N)]
    intro ρ hρ
    obtain ⟨hz, h0, h1, him⟩ := mem_zeroSet_of_mem_Zf hρ
    have := zeroSet_subset_windows T ⟨hz, h0, h1, him⟩
    simp only [Set.mem_iUnion] at this
    obtain ⟨k, hk, ⟨_, hk1, hk2⟩⟩ := this
    have e : ⌈ρ.im⌉ - 1 = k := by
      have a : ⌈ρ.im⌉ ≤ k + 1 := Int.ceil_le.mpr (by push_cast; linarith)
      have b : k < ⌈ρ.im⌉ := Int.lt_ceil.mpr hk1
      omega
    rw [e]; exact hk
  have hbound : ∀ k ∈ Finset.Ico (-N - 1) N,
      ∑ ρ ∈ (Zf T).filter (fun ρ => ⌈ρ.im⌉ - 1 = k), (zmult ρ : ℝ) ≤ A * (3 * Real.log T) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    refine (fiber_le T k).trans ((hA k).trans ?_)
    have hkabs : |(k : ℝ)| + 3 ≤ T ^ 3 := by
      have h1 : (-(N : ℝ)) - 1 ≤ k := by exact_mod_cast hk.1
      have h2 : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk.2
      have : |(k : ℝ)| ≤ T + 2 := by rw [abs_le]; constructor <;> linarith
      nlinarith [sq_nonneg (T - 2), sq_nonneg T]
    have hl : Real.log (|(k : ℝ)| + 3) ≤ 3 * Real.log T := by
      have e3 : Real.log (T ^ 3) = 3 * Real.log T := by simpa using Real.log_pow 3 T
      rw [← e3]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hkabs)
    exact mul_le_mul_of_nonneg_left hl (by linarith)
  rw [hstep]
  refine (Finset.sum_le_card_nsmul _ _ _ hbound).trans ?_
  rw [Int.card_Ico, nsmul_eq_mul]
  have hc : (((N - (-N - 1)).toNat : ℕ) : ℝ) ≤ 4 * T := by
    have hN0 : 0 ≤ N := by have : (0:ℝ) ≤ N := by linarith
                           exact_mod_cast this
    have : ((N - (-N - 1)).toNat : ℤ) = 2 * N + 1 := by omega
    have h : (((N - (-N - 1)).toNat : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by exact_mod_cast this
    rw [h]; linarith
  have hAl : 0 ≤ A * (3 * Real.log T) := by positivity
  calc _ ≤ 4 * T * (A * (3 * Real.log T)) := mul_le_mul_of_nonneg_right hc hAl
    _ = 12 * A * T * Real.log T := by ring


end OMA.E1095.H2
end

section

/-!
# Smoothed explicit formula (EFw): statements and first lemmas

Appended after `H2All.lean` and `Split.lean` (uses `Zf`, `zmult`, `zero_term_le`).

The weight `gw` and its Mellin transform `Wk` are copied from
proofs/Erdos32.erdos_32.variants.log_squared.lean (namespace OMAHoheisel), where `perron_trunc`
(Perron with kernel `Wk`, error `C·x·log x/T`) is proved.

* `PieceEFw` : the smoothed explicit formula with all nontrivial zeros up to height `T`.
* `PieceLeftLine`, `PieceLocal` : the two new analytic inputs for `PieceEFw`.
* `Wk_factor`, `Wk_le_main` (proved here): `‖Wk(ρ)‖ ≤ Wk(1)·x^{β−1}`, the weighted analogue of `zero_term_le`.
-/

open Filter Real Finset Chebyshev Complex

namespace OMA.E1095.H2

/-- `log⁺` (copied from Erdos32 `OMAHoheisel.lp`). -/
noncomputable def lp (y : ℝ) : ℝ := max (Real.log y) 0

/-- Trapezoid-in-log weight supported on `(x, x(1+δ)^4)` (copied from Erdos32 `OMAHoheisel.gw`). -/
noncomputable def gw (x δ u : ℝ) : ℝ :=
  lp (x * (1 + δ) ^ 4 / u) - lp (x * (1 + δ) ^ 3 / u) - lp (x * (1 + δ) / u) + lp (x / u)

/-- Mellin transform of `gw` (copied from Erdos32 `OMAHoheisel.Wk`). -/
noncomputable def Wk (x δ : ℝ) (s : ℂ) : ℂ :=
  (((x * (1 + δ) ^ 4 : ℝ) : ℂ) ^ s - ((x * (1 + δ) ^ 3 : ℝ) : ℂ) ^ s -
    ((x * (1 + δ) : ℝ) : ℂ) ^ s + ((x : ℝ) : ℂ) ^ s) / s ^ 2

/-- Smoothed truncated explicit formula: Σ Λ(n)·gw(n) = Wk(1) − Σ_{|γ|≤T} m·Wk(ρ) + O(x log²x / T). -/
def PieceEFw : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 → ∀ T : ℝ, 3 ≤ T → T ≤ x →
    ‖(((∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) * gw x δ n) -
        δ * x * ((1 + δ) ^ 3 - 1) : ℝ) : ℂ) + ∑ ρ ∈ Zf T, (zmult ρ : ℂ) * Wk x δ ρ‖ ≤
      C * x * Real.log x ^ 2 / T

/-- `ζ′/ζ(−1+it) ≪ |t|+3` (functional equation + digamma series; a linear bound suffices because the
kernel `Wk` decays like `1/|s|²` and `T ≤ x`). -/
def PieceLeftLine : Prop :=
  ∃ C : ℝ, ∀ t : ℝ,
    ‖deriv riemannZeta (-1 + t * I) / riemannZeta (-1 + t * I)‖ ≤ C * (|t| + 3)

/-- Local formula on `−1 ≤ σ ≤ 2`, `|t| ≥ 2`: `ζ′/ζ(s) = Σ_{ρ∈F} w(ρ)/(s−ρ) + O(|t|+3)` for some
finite set `F` of nontrivial zeros with `|γ−t| ≤ 1` and weights of total size `O(log |t|)`. -/
def PieceLocal : Prop :=
  ∃ C : ℝ, ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| → riemannZeta s ≠ 0 →
    ∃ (F : Finset ℂ) (w : ℂ → ℕ), F ⊆ (Zf (|s.im| + 1)).filter (fun ρ => |ρ.im - s.im| ≤ 1) ∧
      (∑ ρ ∈ F, (w ρ : ℝ)) ≤ C * Real.log (|s.im| + 3) ∧
      ‖deriv riemannZeta s / riemannZeta s - ∑ ρ ∈ F, (w ρ : ℂ) / (s - ρ)‖ ≤ C * (|s.im| + 3)

/-- `Wk = ((1+δ)^{3s} − 1)·(x₁^s − x₀^s)/s²`. -/
lemma Wk_factor {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) (s : ℂ) :
    Wk x δ s = ((((1 + δ) ^ 3 : ℝ) : ℂ) ^ s - 1) * (((x * (1 + δ) : ℝ) : ℂ) ^ s - ((x : ℝ) : ℂ) ^ s) /
      s ^ 2 := by
  have ha : (0 : ℝ) ≤ (1 + δ) ^ 3 := by positivity
  have hx1 : (0 : ℝ) ≤ x * (1 + δ) := by positivity
  have e4 : ((x * (1 + δ) ^ 4 : ℝ) : ℂ) ^ s =
      (((1 + δ) ^ 3 : ℝ) : ℂ) ^ s * ((x * (1 + δ) : ℝ) : ℂ) ^ s := by
    rw [show x * (1 + δ) ^ 4 = (1 + δ) ^ 3 * (x * (1 + δ)) by ring, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg ha hx1]
  have e3 : ((x * (1 + δ) ^ 3 : ℝ) : ℂ) ^ s = (((1 + δ) ^ 3 : ℝ) : ℂ) ^ s * ((x : ℝ) : ℂ) ^ s := by
    rw [show x * (1 + δ) ^ 3 = (1 + δ) ^ 3 * x by ring, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg ha hx]
  unfold Wk
  rw [e4, e3]
  ring

/-- `‖Wk(ρ)‖ ≤ Wk(1)·x^{β−1}` for `0 < β ≤ 1`. -/
theorem Wk_le_main {x δ : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re ≤ 1) :
    ‖Wk x δ ρ‖ ≤ δ * x * ((1 + δ) ^ 3 - 1) * x ^ (ρ.re - 1) := by
  have hρ : ρ ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have ha1 : (0 : ℝ) ≤ (1 + δ) ^ 3 - 1 := by
    have : (1 : ℝ) ≤ (1 + δ) ^ 3 := one_le_pow₀ (by linarith)
    linarith
  rw [Wk_factor hx.le hδ, pow_two, mul_div_mul_comm, norm_mul]
  -- first factor: ((1 + ((1+δ)^3 − 1))^ρ − 1^ρ)/ρ
  have hA := zero_term_le (x := 1) (y := (1 + δ) ^ 3 - 1) one_pos ha1 h0 h1
  rw [show (1 : ℝ) + ((1 + δ) ^ 3 - 1) = (1 + δ) ^ 3 by ring, Real.one_rpow, mul_one] at hA
  simp only [Complex.ofReal_one, Complex.one_cpow] at hA
  -- second factor: ((x + δx)^ρ − x^ρ)/ρ
  have hB := zero_term_le (x := x) (y := δ * x) hx (by positivity) h0 h1
  rw [show x + δ * x = x * (1 + δ) by ring] at hB
  have hxp : 0 ≤ x ^ (ρ.re - 1) := (Real.rpow_pos_of_pos hx _).le
  calc ‖((((1 + δ) ^ 3 : ℝ) : ℂ) ^ ρ - 1) / ρ‖ *
        ‖(((x * (1 + δ) : ℝ) : ℂ) ^ ρ - ((x : ℝ) : ℂ) ^ ρ) / ρ‖
      ≤ ((1 + δ) ^ 3 - 1) * (δ * x * x ^ (ρ.re - 1)) :=
        mul_le_mul hA hB (norm_nonneg _) ha1
    _ = δ * x * ((1 + δ) ^ 3 - 1) * x ^ (ρ.re - 1) := by ring

end OMA.E1095.H2
end

section

/-! Digamma series: lines 2378-2852 copied verbatim from proofs/RiemannHypothesis.li_criterion.R1.H2.lean (Zeta23.DigammaSeries). -/

section
noncomputable section

namespace Zeta23

namespace DigammaSeries

open Complex Filter Topology

def wTerm (n : ℕ) (z : ℂ) : ℂ := (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1

set_option maxHeartbeats 1600000 in
lemma one_add_wTerm (n : ℕ) (z : ℂ) :
    1 + wTerm n z = (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) := by
  unfold wTerm
  ring

set_option maxHeartbeats 1600000 in
lemma norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]

set_option maxHeartbeats 1600000 in
lemma norm_wTerm_le {z : ℂ} {n : ℕ} (h : ‖z‖ ≤ (n : ℝ) + 1) :
    ‖wTerm n z‖ ≤ 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by
  set w : ℂ := z / ((n : ℂ) + 1) with hwdef
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hwnorm : ‖w‖ = ‖z‖ / ((n : ℝ) + 1) := by
    rw [hwdef, norm_div, norm_natCast_add_one]
  have hwn : ‖w‖ ≤ 1 := by
    rw [hwnorm, div_le_one hn1]
    exact h
  have hr : ‖Complex.exp (-w) - 1 + w‖ ≤ ‖w‖ ^ 2 := by
    have hx : ‖(-w : ℂ)‖ ≤ 1 := by rwa [norm_neg]
    have h2 := norm_exp_sub_one_sub_id_le hx
    rw [norm_neg] at h2
    calc ‖Complex.exp (-w) - 1 + w‖ = ‖Complex.exp (-w) - 1 - (-w)‖ := by ring_nf
      _ ≤ ‖w‖ ^ 2 := h2
  have hident : wTerm n z = (Complex.exp (-w) - 1 + w) - w ^ 2
      + w * (Complex.exp (-w) - 1 + w) := by
    unfold wTerm
    ring
  have hnw2 : ‖(w : ℂ) ^ 2‖ = ‖w‖ ^ 2 := norm_pow _ _
  calc ‖wTerm n z‖
      ≤ ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖ + ‖w * (Complex.exp (-w) - 1 + w)‖ := by
        rw [hident]
        exact norm_add_le _ _
    _ ≤ (‖w‖ ^ 2 + ‖w‖ ^ 2) + ‖w‖ * ‖w‖ ^ 2 := by
        have h1 : ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖ ≤ ‖w‖ ^ 2 + ‖w‖ ^ 2 := by
          calc ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖
              ≤ ‖Complex.exp (-w) - 1 + w‖ + ‖(w : ℂ) ^ 2‖ := norm_sub_le _ _
            _ ≤ ‖w‖ ^ 2 + ‖w‖ ^ 2 := by
                rw [hnw2]
                exact add_le_add hr le_rfl

        have h2 : ‖w * (Complex.exp (-w) - 1 + w)‖ ≤ ‖w‖ * ‖w‖ ^ 2 := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)
        linarith
    _ ≤ 3 * ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, hwn, sq_nonneg ‖w‖]
    _ = 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by rw [hwnorm]

set_option maxHeartbeats 1600000 in
lemma summable_wBound (R : ℝ) : Summable (fun n : ℕ => 3 * (R / ((n : ℝ) + 1)) ^ 2) := by
  have h1 : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) := by
      have := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
        funext n
        rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rwa [heq] at this
    have := (summable_nat_add_iff 1).mpr h2
    simpa [add_comm] using this
  have h3 : (fun n : ℕ => 3 * (R / ((n : ℝ) + 1)) ^ 2)
      = fun n : ℕ => (3 * R ^ 2) * ((((n : ℝ) + 1) ^ 2)⁻¹) := by
    funext n
    rw [div_pow]
    ring
  rw [h3]
  exact h1.mul_left _

set_option maxHeartbeats 1600000 in
lemma summable_norm_wTerm (z : ℂ) : Summable (fun n => ‖wTerm n z‖) := by
  refine (summable_wBound ‖z‖).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  refine norm_wTerm_le ?_
  calc ‖z‖ ≤ (⌈‖z‖⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ (n : ℝ) := by exact_mod_cast hn
    _ ≤ (n : ℝ) + 1 := by linarith

set_option maxHeartbeats 1600000 in
lemma multipliable_one_add_wTerm (z : ℂ) : Multipliable fun n => 1 + wTerm n z :=
  Complex.multipliable_one_add_of_summable ((summable_norm_wTerm z).of_norm)

set_option maxHeartbeats 1600000 in
lemma harmonic_cast_eq (N : ℕ) :
    ((harmonic N : ℚ) : ℝ) = ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) := by
  rw [harmonic]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_div]

set_option maxHeartbeats 1600000 in
lemma inv_gammaSeq_eq {z : ℂ} (_hz : z ∈ Complex.integerComplement) {N : ℕ} (hN : 1 ≤ N) :
    (Complex.GammaSeq z N)⁻¹
      = z * Complex.exp ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1))
            - Real.log N : ℝ) : ℂ) * z)
          * ∏ n ∈ Finset.range N, (1 + wTerm n z) := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  
  have hprod : ∏ n ∈ Finset.range N, (1 + wTerm n z)
      = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
          * Complex.exp (-(∑ m ∈ Finset.range N, z / ((m : ℂ) + 1))) := by
    calc ∏ n ∈ Finset.range N, (1 + wTerm n z)
        = ∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
            * Complex.exp (-(z / ((n : ℂ) + 1))) :=
          Finset.prod_congr rfl fun n _ => one_add_wTerm n z
      _ = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
            * ∏ n ∈ Finset.range N, Complex.exp (-(z / ((n : ℂ) + 1))) :=
          Finset.prod_mul_distrib
      _ = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
            * Complex.exp (∑ n ∈ Finset.range N, -(z / ((n : ℂ) + 1))) := by
          rw [Complex.exp_sum]
      _ = _ := by rw [← Finset.sum_neg_distrib]
  
  have hfact_ne : ((N.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hNz : ((N : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcpow : (N : ℂ) ^ z = Complex.exp (((Real.log N : ℝ) : ℂ) * z) := by
    rw [Complex.cpow_def_of_ne_zero hNz]
    congr 2
    rw [show ((N : ℂ)) = (((N : ℝ) : ℝ) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_log hNR.le).symm
  have hdenom : ∏ j ∈ Finset.range (N + 1), (z + (j : ℂ))
      = z * ∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1)) := by
    rw [Finset.prod_range_succ']
    rw [Nat.cast_zero, add_zero, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun n _ => ?_
    push_cast
    ring
  have hfactprod : ((N.factorial : ℕ) : ℂ) = ∏ n ∈ Finset.range N, ((n : ℂ) + 1) := by
    rw [show N.factorial = ∏ n ∈ Finset.range N, (n + 1) from
      (Finset.prod_range_add_one_eq_factorial N).symm]
    push_cast
    rfl
  have hfrac : ∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
      = (∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1))) / ((N.factorial : ℕ) : ℂ) := by
    have h1 : ∀ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
        = (z + ((n : ℂ) + 1)) / ((n : ℂ) + 1) := by
      intro n _
      have hne : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
      field_simp
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, hfactprod]
  have hsumcast : (((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ)
      = ∑ m ∈ Finset.range N, 1 / ((m : ℂ) + 1) := by
    push_cast
    rfl
  have hzsum : ∑ m ∈ Finset.range N, z / ((m : ℂ) + 1)
      = z * ∑ m ∈ Finset.range N, 1 / ((m : ℂ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  
  rw [Complex.GammaSeq, hprod, hfrac, hdenom, hcpow, hzsum, ← hsumcast]
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
  set A : ℂ := ∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1)) with hA
  set E1 : ℂ := Complex.exp ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ) * z)
    with hE1
  set E2 : ℂ := Complex.exp (((Real.log N : ℝ) : ℂ) * z) with hE2
  have hE1ne : E1 ≠ 0 := Complex.exp_ne_zero _
  have hE2ne : E2 ≠ 0 := Complex.exp_ne_zero _
  have hexpneg : Complex.exp (-(z * (((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ)))
      = E1⁻¹ := by
    rw [hE1, ← Complex.exp_neg]
    congr 1
    ring
  rw [hexpneg]
  field_simp

set_option maxHeartbeats 1600000 in
theorem inv_gamma_eq_prod {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    (Complex.Gamma z)⁻¹
      = z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)
          * ∏' n : ℕ, (1 + wTerm n z) := by
  have hzero : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m h
    exact hz ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hL : Tendsto (fun N => (Complex.GammaSeq z N)⁻¹) atTop (𝓝 ((Complex.Gamma z)⁻¹)) :=
    (Complex.GammaSeq_tendsto_Gamma z).inv₀ (Complex.Gamma_ne_zero hzero)
  have hhar : Tendsto (fun N : ℕ =>
      ((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    refine Real.tendsto_harmonic_sub_log.congr fun n => ?_
    rw [harmonic_cast_eq]
  have hexp : Tendsto (fun N : ℕ => Complex.exp
      ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z))
      atTop (𝓝 (Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z))) := by
    have h2 : Tendsto (fun N : ℕ =>
        ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ)))
        atTop (𝓝 ((Real.eulerMascheroniConstant : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hhar
    exact (Complex.continuous_exp.tendsto _).comp (h2.mul_const z)
  have hP : Tendsto (fun N => ∏ n ∈ Finset.range N, (1 + wTerm n z)) atTop
      (𝓝 (∏' n : ℕ, (1 + wTerm n z))) :=
    (multipliable_one_add_wTerm z).hasProd.tendsto_prod_nat
  have hRHS : Tendsto (fun N : ℕ => z * Complex.exp
      ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z)
      * ∏ n ∈ Finset.range N, (1 + wTerm n z)) atTop
      (𝓝 (z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)
        * ∏' n : ℕ, (1 + wTerm n z))) :=
    (tendsto_const_nhds.mul hexp).mul hP
  have heq : ∀ᶠ N in atTop, (Complex.GammaSeq z N)⁻¹
      = z * Complex.exp
        ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z)
      * ∏ n ∈ Finset.range N, (1 + wTerm n z) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact inv_gammaSeq_eq hz hN
  exact tendsto_nhds_unique (hL.congr' heq) hRHS

set_option maxHeartbeats 1600000 in
lemma logDeriv_one_add_wTerm {z : ℂ} (hz : z ∈ Complex.integerComplement) (n : ℕ) :
    logDeriv (fun s => 1 + wTerm n s) z = 1 / (z + n + 1) - 1 / ((n : ℂ) + 1) := by
  have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
    have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
    push_cast at this ⊢
    convert this using 2
  have hzn' : z + (n : ℂ) + 1 ≠ 0 := by
    rw [add_assoc]
    exact hzn
  have hfun : (fun s => 1 + wTerm n s)
      = fun s : ℂ => (1 + s / ((n : ℂ) + 1)) * Complex.exp (-(s / ((n : ℂ) + 1))) := by
    funext s
    exact one_add_wTerm n s
  rw [hfun]
  have h1z : (1 + z / ((n : ℂ) + 1)) ≠ 0 := by
    intro h
    apply hzn
    have h2 := congrArg (fun t => t * ((n : ℂ) + 1)) h
    simp only [add_mul, one_mul, zero_mul] at h2
    rw [div_mul_cancel₀ _ hn1] at h2
    rw [← h2]
    ring
  have hd1 : HasDerivAt (fun s : ℂ => 1 + s / ((n : ℂ) + 1)) (1 / ((n : ℂ) + 1)) z := by
    have h3 := ((hasDerivAt_id z).div_const ((n : ℂ) + 1)).const_add 1
    simpa [one_div] using h3
  have hd2 : HasDerivAt (fun s : ℂ => Complex.exp (-(s / ((n : ℂ) + 1))))
      (-(1 / ((n : ℂ) + 1)) * Complex.exp (-(z / ((n : ℂ) + 1)))) z := by
    have hlin : HasDerivAt (fun s : ℂ => -(s / ((n : ℂ) + 1))) (-(1 / ((n : ℂ) + 1))) z := by
      exact ((hasDerivAt_id z).div_const ((n : ℂ) + 1)).neg
    have h5 := hlin.cexp
    simpa [mul_comm] using h5
  have hprod : HasDerivAt
      (fun s : ℂ => (1 + s / ((n : ℂ) + 1)) * Complex.exp (-(s / ((n : ℂ) + 1))))
      (1 / ((n : ℂ) + 1) * Complex.exp (-(z / ((n : ℂ) + 1)))
        + (1 + z / ((n : ℂ) + 1)) * (-(1 / ((n : ℂ) + 1)) * Complex.exp (-(z / ((n : ℂ) + 1))))) z :=
    hd1.mul hd2
  unfold logDeriv
  rw [Pi.div_apply, hprod.deriv]
  have hexpne : Complex.exp (-(z / ((n : ℂ) + 1))) ≠ 0 := Complex.exp_ne_zero _
  have h3 : (1 : ℂ) + (n : ℂ) + z ≠ 0 := by
    intro h
    apply hzn'
    linear_combination h
  field_simp [h3]
  have h4 : ((1 : ℂ) + (n : ℂ) + z) * ((1 + (n : ℂ) + z)⁻¹) = 1 := mul_inv_cancel₀ h3
  linear_combination (-z) * h4

set_option maxHeartbeats 1600000 in
theorem summable_digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
  refine Summable.of_norm ?_
  refine Summable.of_norm_bounded_eventually
    (g := fun n : ℕ => 2 * ‖z‖ * ((((n : ℝ) + 1) ^ 2)⁻¹)) ?_ ?_
  · have h1 : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
      have h2 : Summable (fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) := by
        have h3 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
        have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
          funext n
          rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rwa [heq] at h3
      have h4 := (summable_nat_add_iff 1).mpr h2
      simpa [add_comm] using h4
    exact h1.mul_left _
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop ⌈2 * ‖z‖⌉₊] with n hn
    have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
      have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
      push_cast at this ⊢
      convert this using 2
    have hzn' : z + (n : ℂ) + 1 ≠ 0 := by
      rw [add_assoc]
      exact hzn
    have hident : 1 / ((n : ℂ) + 1) - 1 / (z + n + 1)
        = z / (((n : ℂ) + 1) * (z + n + 1)) := by
      field_simp
      ring
    have h2n : 2 * ‖z‖ ≤ (n : ℝ) := by
      calc 2 * ‖z‖ ≤ (⌈2 * ‖z‖⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast hn
    have hlow : ((n : ℝ) + 1) / 2 ≤ ‖z + (n : ℂ) + 1‖ := by
      have h1 : ‖((n : ℂ) + 1)‖ - ‖z‖ ≤ ‖z + (n : ℂ) + 1‖ := by
        have h2 := norm_sub_le (z + (n : ℂ) + 1) z
        have h3 : (z + (n : ℂ) + 1) - z = ((n : ℂ) + 1) := by ring
        rw [h3] at h2
        linarith
      rw [norm_natCast_add_one] at h1
      linarith [norm_nonneg z]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hident, norm_div, norm_mul,
      norm_natCast_add_one]
    calc ‖z‖ / (((n : ℝ) + 1) * ‖z + (n : ℂ) + 1‖)
        ≤ ‖z‖ / (((n : ℝ) + 1) * (((n : ℝ) + 1) / 2)) := by
          gcongr
      _ = 2 * ‖z‖ * ((((n : ℝ) + 1) ^ 2)⁻¹) := by
          field_simp

set_option maxHeartbeats 1600000 in
theorem hasSum_digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1))
      (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1 / z) := by
  set γc : ℂ := ((Real.eulerMascheroniConstant : ℝ) : ℂ) with hγc
  have hz0 : z ≠ 0 := Complex.integerComplement.ne_zero hz
  have hzero : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m h
    exact hz ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hΓne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hzero
  have hopenZ : IsOpen Complex.integerComplement := isOpen_compl_range_intCast
  set U : Set ℂ := Metric.ball (0 : ℂ) (‖z‖ + 1) with hU
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := by
    rw [hU, Metric.mem_ball, dist_zero_right]
    linarith [norm_nonneg z]
  have htend : MultipliableLocallyUniformlyOn (fun n (s : ℂ) => 1 + wTerm n s) U := by
    refine Summable.multipliableLocallyUniformlyOn_nat_one_add hUopen
      (summable_wBound (‖z‖ + 1)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop ⌈‖z‖ + 1⌉₊] with n hn x hx
      have hx1 : ‖x‖ ≤ ‖z‖ + 1 := by
        rw [hU, Metric.mem_ball, dist_zero_right] at hx
        linarith
      have hn1 : ‖z‖ + 1 ≤ (n : ℝ) + 1 := by
        calc ‖z‖ + 1 ≤ (⌈‖z‖ + 1⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (n : ℝ) := by exact_mod_cast hn
          _ ≤ (n : ℝ) + 1 := by linarith
      calc ‖wTerm n x‖ ≤ 3 * (‖x‖ / ((n : ℝ) + 1)) ^ 2 :=
            norm_wTerm_le (le_trans hx1 hn1)
        _ ≤ 3 * ((‖z‖ + 1) / ((n : ℝ) + 1)) ^ 2 := by
            gcongr
    · intro n
      have hc : Continuous (wTerm n) := by
        unfold wTerm
        fun_prop
      exact hc.continuousOn
  have hfne : ∀ n : ℕ, (fun s : ℂ => 1 + wTerm n s) z ≠ 0 := by
    intro n
    have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
      have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
      push_cast at this ⊢
      convert this using 2
    simp only [one_add_wTerm]
    apply mul_ne_zero _ (Complex.exp_ne_zero _)
    intro h
    apply hzn
    have h2 := congrArg (fun t => t * ((n : ℂ) + 1)) h
    simp only [add_mul, one_mul, zero_mul] at h2
    rw [div_mul_cancel₀ _ hn1] at h2
    rw [← h2]
    ring
  have hgne : z * Complex.exp (γc * z) ≠ 0 := mul_ne_zero hz0 (Complex.exp_ne_zero _)
  have hPne : (∏' n : ℕ, (1 + wTerm n z)) ≠ 0 := by
    intro h
    have h2 := inv_gamma_eq_prod hz
    rw [← hγc, h, mul_zero] at h2
    exact inv_ne_zero hΓne h2
  have hsummable : Summable fun n : ℕ => logDeriv (fun s => 1 + wTerm n s) z := by
    have hcongr : (fun n : ℕ => logDeriv (fun s => 1 + wTerm n s) z)
        = fun n : ℕ => -(1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
      funext n
      rw [logDeriv_one_add_wTerm hz n]
      ring
    rw [hcongr]
    exact (summable_digamma_series hz).neg
  have hlogP : logDeriv (fun s => ∏' n : ℕ, (1 + wTerm n s)) z
      = ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z := by
    refine logDeriv_tprod_eq_tsum hUopen hzU hfne ?_ hsummable htend hPne
    intro n
    have hd : Differentiable ℂ fun s : ℂ => 1 + wTerm n s := by
      unfold wTerm
      fun_prop
    exact hd.differentiableOn
  have hgdiff : Differentiable ℂ fun s : ℂ => s * Complex.exp (γc * s) := by
    fun_prop
  have hPdiff : DifferentiableAt ℂ (fun s => ∏' n : ℕ, (1 + wTerm n s)) z := by
    have hev : (fun s : ℂ => (Complex.Gamma s)⁻¹ / (s * Complex.exp (γc * s)))
        =ᶠ[nhds z] (fun s => ∏' n : ℕ, (1 + wTerm n s)) := by
      filter_upwards [hopenZ.mem_nhds hz] with s hs
      have h2 := inv_gamma_eq_prod hs
      rw [← hγc] at h2
      have hsne : s * Complex.exp (γc * s) ≠ 0 :=
        mul_ne_zero (Complex.integerComplement.ne_zero hs) (Complex.exp_ne_zero _)
      rw [h2]
      exact mul_div_cancel_left₀ _ hsne
    have hd : DifferentiableAt ℂ
        (fun s : ℂ => (Complex.Gamma s)⁻¹ / (s * Complex.exp (γc * s))) z := by
      refine DifferentiableAt.div ?_ (hgdiff z) hgne
      exact Complex.differentiable_one_div_Gamma z
    exact hd.congr_of_eventuallyEq hev.symm
  have hldinv : logDeriv (fun s => (Complex.Gamma s)⁻¹) z = -Complex.digamma z := by
    have h1 : logDeriv ((·⁻¹) ∘ Complex.Gamma) z
        = logDeriv (·⁻¹) (Complex.Gamma z) * deriv Complex.Gamma z := by
      refine logDeriv_comp ?_ (Complex.differentiableAt_Gamma z hzero)
      exact differentiableAt_inv hΓne
    rw [show (fun s => (Complex.Gamma s)⁻¹) = (·⁻¹) ∘ Complex.Gamma from rfl, h1, logDeriv_inv]
    rw [Complex.digamma_def, logDeriv_apply]
    field_simp
  have hev2 : (fun s => (Complex.Gamma s)⁻¹)
      =ᶠ[nhds z] fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s) := by
    filter_upwards [hopenZ.mem_nhds hz] with s hs
    have h2 := inv_gamma_eq_prod hs
    rw [← hγc] at h2
    rw [h2]
  have hlogeq : logDeriv (fun s => (Complex.Gamma s)⁻¹) z
      = logDeriv (fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s)) z := by
    unfold logDeriv
    rw [Pi.div_apply, Pi.div_apply, hev2.deriv_eq, hev2.eq_of_nhds]
  have hmul : logDeriv (fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s)) z
      = logDeriv (fun s : ℂ => s * Complex.exp (γc * s)) z
        + logDeriv (fun s => ∏' n : ℕ, (1 + wTerm n s)) z :=
    logDeriv_mul z hgne hPne (hgdiff z) hPdiff
  have hldg : logDeriv (fun s : ℂ => s * Complex.exp (γc * s)) z = 1 / z + γc := by
    have hder : HasDerivAt (fun s : ℂ => s * Complex.exp (γc * s))
        (1 * Complex.exp (γc * z) + z * (γc * Complex.exp (γc * z))) z := by
      have h1 : HasDerivAt (fun s : ℂ => Complex.exp (γc * s)) (γc * Complex.exp (γc * z)) z := by
        have hlin : HasDerivAt (fun s : ℂ => γc * s) γc z := by
          simpa using (hasDerivAt_id z).const_mul γc
        have h5 := hlin.cexp
        simpa [mul_comm] using h5
      exact (hasDerivAt_id z).mul h1
    unfold logDeriv
    rw [Pi.div_apply, hder.deriv]
    have he : Complex.exp (γc * z) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  have hmain : -Complex.digamma z
      = (1 / z + γc) + ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z := by
    rw [← hldinv, hlogeq, hmul, hldg, hlogP]
  have htsum : ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1))
      = Complex.digamma z + γc + 1 / z := by
    have h1 : ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z
        = ∑' n : ℕ, -(1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
      congr 1
      funext n
      rw [logDeriv_one_add_wTerm hz n]
      ring
    rw [h1, tsum_neg] at hmain
    linear_combination hmain
  have h := (summable_digamma_series hz).hasSum
  rwa [htsum] at h

set_option maxHeartbeats 1600000 in
theorem digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Complex.digamma z = -(Real.eulerMascheroniConstant : ℂ) - 1 / z
      + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
  rw [(hasSum_digamma_series hz).tsum_eq]
  ring

end DigammaSeries

end Zeta23

end
end

/-! ## ζ′/ζ on the line Re s = −1, and no zeros in −1 ≤ Re s ≤ 0 -/

namespace OMA.E1095.H2

open Complex Filter Topology

/-- ζ has no zeros with `−1 ≤ Re w ≤ 0`. -/
lemma zeta_ne_zero_left {w : ℂ} (h1 : -1 ≤ w.re) (h2 : w.re ≤ 0) : riemannZeta w ≠ 0 := by
  by_cases hw0 : w = 0
  · subst hw0; rw [riemannZeta_zero]; norm_num
  set s := 1 - w with hs
  have hsre : s.re = 1 - w.re := by simp [hs]
  have hsn : ∀ n : ℕ, s ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    simp at this; rw [hsre] at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hs1 : s ≠ 1 := by
    intro h; apply hw0
    have e : w = 1 - s := by rw [hs]; ring
    rw [e, h]; ring
  have hFE := riemannZeta_one_sub hsn hs1
  rw [show 1 - s = w by rw [hs]; ring] at hFE
  rw [hFE]
  have hG : Gamma s ≠ 0 := Complex.Gamma_ne_zero hsn
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hsre]; linarith)
  have hc : Complex.cos (Real.pi * s / 2) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hsk : s = 2 * k + 1 := by
      have := hk; field_simp at this; linear_combination this
    have hre := congrArg Complex.re hsk
    have him := congrArg Complex.im hsk
    simp at hre him
    rw [hsre] at hre
    -- 1 ≤ s.re ≤ 2 forces k = 0, i.e. s = 1
    have hk0 : (k : ℝ) = 0 := by
      have a1 : (0 : ℝ) ≤ 2 * k := by linarith
      have a2 : (2 : ℝ) * k ≤ 1 := by linarith
      have b1 : (0 : ℤ) ≤ k := by
        have : (0 : ℝ) ≤ k := by linarith
        exact_mod_cast this
      have b2 : k ≤ 0 := by
        have : (k : ℝ) < 1 := by linarith
        have : k < 1 := by exact_mod_cast this
        omega
      have : k = 0 := le_antisymm b2 b1
      simp [this]
    apply hs1
    rw [hsk, show (k : ℂ) = ((k : ℝ) : ℂ) by simp, hk0]; simp
  have h2pi : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    apply (Complex.cpow_ne_zero_iff_of_exponent_ne_zero _).mpr
    · exact mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
    · intro h; apply hs1; rw [neg_eq_zero] at h; rw [h] at hsre; simp at hsre; linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h2pi) hG) hc) hz

/-- `Σ 1/(n+1)²`. -/
noncomputable def S2 : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2

lemma summable_S2 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine h.congr (fun n => ?_)
  push_cast; ring

/-- A crude digamma bound for `Re z = 2`. -/
lemma digamma_le {z : ℂ} (hz : z.re = 2) (him : z.im ≠ 0) :
    ‖Complex.digamma z‖ ≤ |Real.eulerMascheroniConstant| + 1 + ‖z‖ * S2 := by
  have hzc : z ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    apply him; rw [← hk]; simp
  rw [Zeta23.DigammaSeries.digamma_series hzc]
  have hz0 : 1 ≤ ‖z‖ := le_trans (by linarith) (hz ▸ Complex.re_le_norm z)
  have hterm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) - 1 / (z + n + 1)‖ ≤ ‖z‖ * (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    have hn0 : ((n : ℂ) + 1) ≠ 0 := by
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hre : (z + n + 1).re = 2 + n + 1 := by simp [hz]
    have hzn : ((n : ℝ) + 1) ≤ ‖z + n + 1‖ := le_trans (by linarith) (hre ▸ Complex.re_le_norm _)
    have hzn0 : z + n + 1 ≠ 0 := by
      intro h; rw [h] at hzn; simp at hzn; linarith
    have e : 1 / ((n : ℂ) + 1) - 1 / (z + n + 1) = z / (((n : ℂ) + 1) * (z + n + 1)) := by
      field_simp; ring
    rw [e, norm_div, norm_mul]
    have hn1 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hn1]
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_iff₀ (by positivity)]
    calc ‖z‖ = ‖z‖ * (1 / ((n : ℝ) + 1) ^ 2) * (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by
          field_simp
      _ ≤ ‖z‖ * (1 / ((n : ℝ) + 1) ^ 2) * (((n : ℝ) + 1) * ‖z + n + 1‖) := by gcongr
  have hsum : ‖∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1))‖ ≤ ‖z‖ * S2 :=
    tsum_of_norm_bounded (summable_S2.hasSum.mul_left ‖z‖) hterm
  have hinv : ‖1 / z‖ ≤ 1 := by
    rw [norm_div, norm_one]; exact div_le_one_of_le₀ hz0 (by linarith)
  have hγ : ‖-((Real.eulerMascheroniConstant : ℝ) : ℂ)‖ = |Real.eulerMascheroniConstant| := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  calc ‖-((Real.eulerMascheroniConstant : ℝ) : ℂ) - 1 / z +
        ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1))‖
      ≤ ‖-((Real.eulerMascheroniConstant : ℝ) : ℂ)‖ + ‖1 / z‖ +
        ‖∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1))‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
    _ ≤ _ := by rw [hγ]; linarith

/-- `Σ ‖Λ(n)/n²‖`. -/
noncomputable def KL : ℝ := ∑' n : ℕ, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖

lemma norm_LSeries_vonMangoldt_le {s : ℂ} (hs : s.re = 2) :
    ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s‖ ≤ KL := by
  have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hsum2 : Summable (fun n : ℕ =>
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖) :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt h2)
  have heq : ∀ n : ℕ, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ =
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖ := by
    intro n; rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hs]; norm_num
  unfold LSeries
  calc _ ≤ ∑' n : ℕ, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm (by simpa [heq] using hsum2)
    _ = KL := by unfold KL; congr 1; ext n; exact heq n

/-- `|sin| ≤ |cos|` at `π − iu`. -/
lemma norm_sin_le_cos (u : ℝ) :
    ‖Complex.sin (Real.pi - u * I)‖ ≤ ‖Complex.cos (Real.pi - u * I)‖ := by
  rw [Complex.sin_pi_sub, Complex.cos_pi_sub, Complex.sin_mul_I, Complex.cos_mul_I,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, norm_neg, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos u)]
  have h := Real.cosh_sq u
  have hc := Real.cosh_pos u
  by_contra hlt
  push_neg at hlt
  nlinarith [sq_abs (Real.sinh u)]

/-- `ζ′/ζ(−1+it)` via the functional equation, `t ≠ 0`. -/
lemma logDeriv_zeta_left_le (t : ℝ) (ht : t ≠ 0) :
    ‖deriv riemannZeta (-1 + t * I) / riemannZeta (-1 + t * I)‖ ≤
      ‖Complex.log (2 * Real.pi)‖ + (|Real.eulerMascheroniConstant| + 1 + ‖(2 : ℂ) - t * I‖ * S2) +
        Real.pi / 2 + KL := by
  set w0 : ℂ := -1 + t * I with hw0
  set s0 : ℂ := 2 - t * I with hs0def
  have hs0 : s0 = 1 - w0 := by rw [hs0def, hw0]; ring
  have hs0re : s0.re = 2 := by simp [hs0def]
  have hs0im : s0.im ≠ 0 := by simp [hs0def]; exact ht
  let A : ℂ → ℂ := fun s => (2 * (Real.pi : ℂ)) ^ (-s)
  let Cf : ℂ → ℂ := fun s => Complex.cos (Real.pi * s / 2)
  let G : ℂ → ℂ := fun s => 2 * A s * Gamma s * Cf s * riemannZeta s
  have hcond : ∀ s : ℂ, 1 < s.re → (∀ n : ℕ, s ≠ -n) ∧ s ≠ 1 := by
    intro s hs; refine ⟨fun n h => ?_, fun h => ?_⟩
    · have := congrArg Complex.re h; simp at this
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    · rw [h] at hs; simp at hs
  have hev : riemannZeta =ᶠ[𝓝 w0] fun w => G (1 - w) := by
    have hopen : IsOpen {w : ℂ | w.re < 0} := isOpen_lt Complex.continuous_re continuous_const
    have hmem : w0 ∈ {w : ℂ | w.re < 0} := by simp [hw0]
    filter_upwards [hopen.mem_nhds hmem] with w hw
    have hw' : 1 < (1 - w).re := by simp at hw ⊢; linarith
    obtain ⟨h1, h2⟩ := hcond _ hw'
    have := riemannZeta_one_sub h1 h2
    rw [show 1 - (1 - w) = w by ring] at this
    exact this
  obtain ⟨hn, h1⟩ := hcond s0 (by rw [hs0re]; norm_num)
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  have hA0 : A s0 ≠ 0 := by
    intro h; rw [Complex.cpow_eq_zero_iff] at h; exact h2pi h.1
  have hG0 : Gamma s0 ≠ 0 := Complex.Gamma_ne_zero hn
  have harg : (Real.pi : ℂ) * s0 / 2 = Real.pi - ((Real.pi * t / 2 : ℝ) : ℂ) * I := by
    rw [hs0def]; push_cast; ring
  have hC0 : Cf s0 ≠ 0 := by
    show Complex.cos (Real.pi * s0 / 2) ≠ 0
    rw [harg, Complex.cos_pi_sub, Complex.cos_mul_I, ← Complex.ofReal_cosh, neg_ne_zero]
    exact_mod_cast (Real.cosh_pos _).ne'
  have hz0 : riemannZeta s0 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by rw [hs0re]; norm_num)
  have hAd : HasDerivAt A (A s0 * Complex.log (2 * Real.pi) * (-1)) s0 :=
    (hasDerivAt_neg s0).const_cpow (Or.inl h2pi)
  have hCd : HasDerivAt Cf (-Complex.sin (Real.pi * s0 / 2) * (Real.pi / 2)) s0 := by
    have h := ((hasDerivAt_id s0).const_mul (Real.pi : ℂ)).div_const 2
    have h2 := (Complex.hasDerivAt_cos _).comp s0 h
    simp only [Function.comp_def, id] at h2
    exact h2.congr_deriv (by ring)
  have hGd : DifferentiableAt ℂ Gamma s0 := Complex.differentiableAt_Gamma s0 hn
  have hzd : DifferentiableAt ℂ riemannZeta s0 := differentiableAt_riemannZeta h1
  have hd2A : DifferentiableAt ℂ (fun s => 2 * A s) s0 :=
    (differentiableAt_const _).mul hAd.differentiableAt
  have hd3 : DifferentiableAt ℂ (fun s => 2 * A s * Gamma s) s0 := hd2A.mul hGd
  have hd4 : DifferentiableAt ℂ (fun s => 2 * A s * Gamma s * Cf s) s0 :=
    hd3.mul hCd.differentiableAt
  have hLG : logDeriv G s0 = -Complex.log (2 * Real.pi) + Complex.digamma s0 +
      -(Complex.sin (Real.pi * s0 / 2) * (Real.pi / 2)) / Cf s0 +
        deriv riemannZeta s0 / riemannZeta s0 := by
    have e1 : logDeriv G s0 = logDeriv (fun s => 2 * A s * Gamma s * Cf s) s0 +
        logDeriv riemannZeta s0 :=
      logDeriv_mul (f := fun s => 2 * A s * Gamma s * Cf s) (g := riemannZeta) s0
        (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hA0) hG0) hC0) hz0 hd4 hzd
    have e2 : logDeriv (fun s => 2 * A s * Gamma s * Cf s) s0 =
        logDeriv (fun s => 2 * A s * Gamma s) s0 + logDeriv Cf s0 :=
      logDeriv_mul (f := fun s => 2 * A s * Gamma s) (g := Cf) s0
        (mul_ne_zero (mul_ne_zero two_ne_zero hA0) hG0) hC0 hd3 hCd.differentiableAt
    have e3 : logDeriv (fun s => 2 * A s * Gamma s) s0 =
        logDeriv (fun s => 2 * A s) s0 + logDeriv Gamma s0 :=
      logDeriv_mul (f := fun s => 2 * A s) (g := Gamma) s0
        (mul_ne_zero two_ne_zero hA0) hG0 hd2A hGd
    have e4 : logDeriv (fun s => 2 * A s) s0 = logDeriv A s0 :=
      logDeriv_const_mul s0 2 two_ne_zero
    have e5 : logDeriv A s0 = -Complex.log (2 * Real.pi) := by
      rw [logDeriv_apply, hAd.deriv]; field_simp
    have e6 : logDeriv Cf s0 = -(Complex.sin (Real.pi * s0 / 2) * (Real.pi / 2)) / Cf s0 := by
      rw [logDeriv_apply, hCd.deriv]; ring
    rw [e1, e2, e3, e4, e5, e6, logDeriv_apply riemannZeta, ← Complex.digamma_def]
  have hder : deriv (fun w : ℂ => 1 - w) w0 = -1 := by
    have := ((hasDerivAt_id w0).const_sub 1).deriv
    simpa using this
  have hGdiff : DifferentiableAt ℂ G (1 - w0) := by rw [← hs0]; exact hd4.mul hzd
  have hgd : DifferentiableAt ℂ (fun w : ℂ => 1 - w) w0 := by fun_prop
  have hcomp : logDeriv riemannZeta w0 = logDeriv G s0 * (-1) := by
    have := logDeriv_comp (f := G) (g := fun w => 1 - w) hGdiff hgd
    calc logDeriv riemannZeta w0 = logDeriv (G ∘ fun w => 1 - w) w0 := by
          rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]; rfl
      _ = logDeriv G (1 - w0) * deriv (fun w : ℂ => 1 - w) w0 := this
      _ = logDeriv G s0 * (-1) := by rw [hder, ← hs0]
  have key : deriv riemannZeta w0 / riemannZeta w0 = logDeriv riemannZeta w0 := rfl
  -- the four bounds
  have b2 := digamma_le hs0re hs0im
  have b3 : ‖-(Complex.sin (Real.pi * s0 / 2) * (Real.pi / 2)) / Cf s0‖ ≤ Real.pi / 2 := by
    show ‖-(Complex.sin (Real.pi * s0 / 2) * (Real.pi / 2)) / Complex.cos (Real.pi * s0 / 2)‖ ≤ _
    rw [harg, norm_div, norm_neg, norm_mul]
    have hs := norm_sin_le_cos (Real.pi * t / 2)
    have hc : 0 < ‖Complex.cos (Real.pi - ((Real.pi * t / 2 : ℝ) : ℂ) * I)‖ := by
      rw [← harg]; exact norm_pos_iff.mpr hC0
    have hpi : ‖((Real.pi : ℂ) / 2)‖ = Real.pi / 2 := by
      rw [show ((Real.pi : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hpi, div_le_iff₀ hc]
    nlinarith [Real.pi_pos]
  have b4 : ‖deriv riemannZeta s0 / riemannZeta s0‖ ≤ KL := by
    have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := s0) (by rw [hs0re]; norm_num)
    have : deriv riemannZeta s0 / riemannZeta s0 =
        -LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s0 := by
      rw [h, neg_div, neg_neg]
    rw [this, norm_neg]
    exact norm_LSeries_vonMangoldt_le hs0re
  rw [key, hcomp, norm_mul, norm_neg, norm_one, mul_one, hLG]
  have hn1 : ‖-Complex.log (2 * Real.pi)‖ = ‖Complex.log (2 * Real.pi)‖ := norm_neg _
  calc _ ≤ ‖-Complex.log (2 * Real.pi)‖ + ‖Complex.digamma s0‖ +
        ‖-(Complex.sin (Real.pi * s0 / 2) * (Real.pi / 2)) / Cf s0‖ +
          ‖deriv riemannZeta s0 / riemannZeta s0‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ _ := by rw [hn1]; linarith

/-- `PieceLeftLine` (defined in EFw.lean): ζ′/ζ(−1+it) ≪ |t| + 3. -/
theorem pieceLeftLine_proof : PieceLeftLine := by
  set v0 := ‖deriv riemannZeta (-1 + ((0 : ℝ) : ℂ) * I) / riemannZeta (-1 + ((0 : ℝ) : ℂ) * I)‖
  have hS2 : 0 ≤ S2 := tsum_nonneg (fun n => by positivity)
  have hKL : 0 ≤ KL := tsum_nonneg (fun n => norm_nonneg _)
  set C0 := ‖Complex.log (2 * Real.pi)‖ + |Real.eulerMascheroniConstant| + 1 + Real.pi / 2 + KL
  have hC0 : 0 ≤ C0 := by positivity
  refine ⟨C0 + S2 + v0, fun t => ?_⟩
  have hv0 : 0 ≤ v0 := norm_nonneg _
  have ht3 : (1 : ℝ) ≤ |t| + 3 := by linarith [abs_nonneg t]
  by_cases ht : t = 0
  · subst ht
    have : v0 ≤ (C0 + S2 + v0) * (|(0 : ℝ)| + 3) := by
      simp only [abs_zero, zero_add]; nlinarith
    exact this
  · have h := logDeriv_zeta_left_le t ht
    have hn : ‖(2 : ℂ) - t * I‖ ≤ |t| + 3 := by
      calc ‖(2 : ℂ) - t * I‖ ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_sub_le _ _
        _ = 2 + |t| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs]; norm_num
        _ ≤ |t| + 3 := by linarith
    have h2 : ‖(2 : ℂ) - t * I‖ * S2 ≤ (|t| + 3) * S2 := mul_le_mul_of_nonneg_right hn hS2
    have hC03 : C0 ≤ C0 * (|t| + 3) := le_mul_of_one_le_right hC0 ht3
    have e : ‖Complex.log (2 * Real.pi)‖ + (|Real.eulerMascheroniConstant| + 1 +
        ‖(2 : ℂ) - t * I‖ * S2) + Real.pi / 2 + KL = C0 + ‖(2 : ℂ) - t * I‖ * S2 := by
      simp only [C0]; ring
    calc _ ≤ _ := h
      _ = C0 + ‖(2 : ℂ) - t * I‖ * S2 := e
      _ ≤ C0 * (|t| + 3) + S2 * (|t| + 3) := by linarith
      _ ≤ (C0 + S2 + v0) * (|t| + 3) := by nlinarith

end OMA.E1095.H2
end

section

/- Pruned analytic core of /home/km12/lefttosolve/open-math-agents/proofs/Erdos32.erdos_32.variants.log_squared.lean (Apache-2.0), lines 1-7105, namespace OMAHoheisel. -/


open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace OMAHoheisel

abbrev Z : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1

theorem Z_diff : Differentiable ℂ Z := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1

theorem Z_eq {s : ℂ} (hs : s ≠ 1) : Z s = (s - 1) * riemannZeta s := by
  simp [Z, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
    DirichletCharacter.LFunctionTrivChar]

theorem Z_one : Z 1 = 1 := by
  simp [Z, DirichletCharacter.LFunctionTrivChar₁]

def mult (ρ : ℂ) : ℕ := analyticOrderNatAt Z ρ

/-! ### Zeros of `Z` -/

theorem Z_zero_iff {s : ℂ} : Z s = 0 ↔ s ≠ 1 ∧ riemannZeta s = 0 := by
  by_cases hs : s = 1
  · subst hs; simp
  · rw [Z_eq hs]; simp [hs, sub_eq_zero]

theorem Z_re_lt_one {s : ℂ} (h : Z s = 0) : s.re < 1 := by
  by_contra h1
  push Not at h1
  exact riemannZeta_ne_zero_of_one_le_re h1 (Z_zero_iff.1 h).2

theorem Z_order_ne_top (u : ℂ) : analyticOrderAt Z u ≠ ⊤ := by
  have h1 : analyticOrderAt Z 1 ≠ ⊤ := by
    rw [(analyticOrderAt_eq_zero).2 (Or.inr (by rw [Z_one]; exact one_ne_zero))]
    exact ENat.zero_ne_top
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
    (fun z _ => Z_diff.analyticAt z) isPreconnected_univ (mem_univ 1) (mem_univ u) h1

theorem Z_zeros_finite {K : Set ℂ} (hK : IsCompact K) : {s : ℂ | Z s = 0 ∧ s ∈ K}.Finite := by
  apply (hK.inter_riemannZetaZeros_finite).subset
  intro s hs
  exact ⟨hs.2, (Z_zero_iff.1 hs.1).2⟩

/-! ### Factoring out finitely many zeros -/

theorem div_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) (n : ℕ)
    (hn : analyticOrderAt f a = n) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g a ≠ 0 ∧ ∀ s, f s = (s - a) ^ n * g s := by
  obtain ⟨h, hh, hha, hev⟩ := ((hf.analyticAt a).analyticOrderAt_eq_natCast).1 hn
  refine ⟨fun s => if s = a then h a else f s / (s - a) ^ n, ?_, by simpa using hha, ?_⟩
  · intro s
    by_cases hs : s = a
    · rw [hs]
      have : (fun s => if s = a then h a else f s / (s - a) ^ n) =ᶠ[𝓝 a] h := by
        filter_upwards [hev] with w hw
        by_cases hwa : w = a
        · simp [hwa]
        · simp only [hwa, if_false]
          rw [hw, smul_eq_mul]
          have : (w - a) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hwa)
          field_simp
      exact (hh.differentiableAt).congr_of_eventuallyEq this
    · have : (fun s => if s = a then h a else f s / (s - a) ^ n) =ᶠ[𝓝 s]
          (fun s => f s / (s - a) ^ n) := by
        filter_upwards [isOpen_ne.mem_nhds hs] with w hw
        simp [hw]
      apply DifferentiableAt.congr_of_eventuallyEq _ this
      exact (hf s).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 hs))
  · intro s
    by_cases hs : s = a
    · rw [hs]
      have := hev.self_of_nhds
      simpa using this
    · simp only [hs, if_false]
      have : (s - a) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hs)
      field_simp

theorem order_mul_unit {g : ℂ → ℂ} (hg : Differentiable ℂ g) {a u : ℂ} (hua : u ≠ a) (n : ℕ) :
    analyticOrderAt (fun s => (s - a) ^ n * g s) u = analyticOrderAt g u := by
  have h1 : AnalyticAt ℂ (fun s : ℂ => (s - a) ^ n) u := by fun_prop
  have h2 := analyticOrderAt_mul h1 (hg.analyticAt u)
  have h3 : analyticOrderAt (fun s : ℂ => (s - a) ^ n) u = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (pow_ne_zero _ (sub_ne_zero.2 hua)))
  rw [h3, zero_add] at h2
  exact h2

/-- Factor `f = (∏_{u ∈ F} (s - u)^{ord_u f}) g` with `g` entire and nonzero on `F`. -/
theorem factor (F : Finset ℂ) : ∀ f : ℂ → ℂ, Differentiable ℂ f →
    (∀ u ∈ F, analyticOrderAt f u ≠ ⊤) →
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ u ∈ F, g u ≠ 0) ∧
      ∀ s, f s = (∏ u ∈ F, (s - u) ^ analyticOrderNatAt f u) * g s := by
  induction F using Finset.induction_on with
  | empty => intro f hf _; exact ⟨f, hf, by simp, by simp⟩
  | insert a F haF ih =>
    intro f hf hfin
    have ha := hfin a (Finset.mem_insert_self a F)
    obtain ⟨g1, hg1, hg1a, hfg1⟩ := div_zero hf a (analyticOrderNatAt f a)
      (Nat.cast_analyticOrderNatAt ha).symm
    have hord : ∀ u ∈ F, analyticOrderAt g1 u = analyticOrderAt f u := by
      intro u hu
      have hua : u ≠ a := fun h => haF (h ▸ hu)
      have : f = fun s => (s - a) ^ analyticOrderNatAt f a * g1 s := funext hfg1
      rw [this, order_mul_unit hg1 hua]
    obtain ⟨g, hg, hgF, hg1g⟩ := ih g1 hg1 (fun u hu => by
      rw [hord u hu]; exact hfin u (Finset.mem_insert_of_mem hu))
    refine ⟨g, hg, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · intro h0
        apply hg1a
        rw [hg1g, h0, mul_zero]
      · exact hgF u hu
    · intro s
      rw [hfg1, hg1g, Finset.prod_insert haF]
      have : ∀ u ∈ F, analyticOrderNatAt g1 u = analyticOrderNatAt f u := by
        intro u hu; unfold analyticOrderNatAt; rw [hord u hu]
      rw [Finset.prod_congr rfl (fun u hu => by rw [this u hu])]
      ring

/-! ### Polynomial growth of `Z` on `Re s ≥ 1/20` -/

/-- Euler–Maclaurin term: `(s-1) n^{-s} + (n+1)^{1-s} - n^{1-s}`. -/
def En (n : ℕ) (s : ℂ) : ℂ :=
  (s - 1) * (n : ℂ) ^ (-s) + ((n : ℂ) + 1) ^ (1 - s) - (n : ℂ) ^ (1 - s)

theorem En_differentiable (n : ℕ) (hn : 0 < n) : Differentiable ℂ (En n) := by
  have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  intro s
  unfold En
  apply DifferentiableAt.sub
  · apply DifferentiableAt.add
    · exact (differentiableAt_id.sub_const 1).mul
        ((differentiableAt_id.neg).const_cpow (Or.inl h1))
    · exact ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl h2)
  · exact ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl h1)

theorem En_bound (n : ℕ) (hn : 0 < n) (s : ℂ) (hs : 0 < s.re) :
    ‖En n s‖ ≤ ‖s - 1‖ * ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hs1 : s = 1
  · subst hs1; simp [En]
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
  have hns : -s ≠ 0 := neg_ne_zero.2 hs0
  -- f u = u^(1-s), f' u = (1-s) u^(-s), f'' u = (1-s)(-s) u^(-s-1)
  set f' : ℝ → ℂ := fun u => (1 - s) * (u : ℂ) ^ (-s) with hf'
  have hderf : ∀ u : ℝ, 0 < u → HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s)) (f' u) u := by
    intro u hu
    have := hasDerivAt_ofReal_cpow_const hu.ne' h1s
    simpa [hf', sub_sub, add_comm] using this
  have hderf' : ∀ u : ℝ, 0 < u →
      HasDerivAt f' ((1 - s) * (-s * (u : ℂ) ^ (-s - 1))) u := by
    intro u hu
    exact (hasDerivAt_ofReal_cpow_const hu.ne' hns).const_mul (1 - s)
  have hbd2 : ∀ u ∈ Ico (n : ℝ) (n + 1), ‖(1 - s) * (-s * (u : ℂ) ^ (-s - 1))‖ ≤
      ‖s - 1‖ * ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
    intro u hu
    have hu0 : 0 < u := hn0.trans_le hu.1
    rw [norm_mul, norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hu0, norm_sub_rev]
    have : u ^ (-s - 1).re ≤ (n : ℝ) ^ (-s.re - 1) := by
      simp only [sub_re, neg_re, one_re]
      exact Real.rpow_le_rpow_of_nonpos hn0 hu.1 (by linarith)
    rw [mul_assoc]
    gcongr
  -- step 1: ‖f' u - f' n‖ ≤ K (u - n)
  set K := ‖s - 1‖ * ‖s‖ * (n : ℝ) ^ (-s.re - 1) with hK
  have step1 : ∀ u ∈ Icc (n : ℝ) (n + 1), ‖f' u - f' n‖ ≤ K * (u - n) := by
    apply norm_image_sub_le_of_norm_deriv_le_segment' _ hbd2
    intro u hu
    exact (hderf' u (hn0.trans_le hu.1)).hasDerivWithinAt
  -- step 2: g u = u^(1-s) - f' n * u
  have step2 := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u : ℝ => (u : ℂ) ^ (1 - s) - f' n * u) (f' := fun u => f' u - f' n) (C := K)
    (a := n) (b := n + 1) (fun u hu => by
      have h := (hderf u (hn0.trans_le hu.1)).sub ((hasDerivAt_id u).ofReal_comp.const_mul (f' n))
      convert h.hasDerivWithinAt using 1
      · funext y; simp
      · simp)
    (fun u hu => (step1 u (Ico_subset_Icc_self hu)).trans (by
      have : u - n ≤ 1 := by linarith [hu.2]
      have hK0 : 0 ≤ K := by positivity
      nlinarith [hu.1]))
    (n + 1) ⟨by linarith, le_refl _⟩
  have e : En n s = ((((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s) - f' n * (((n : ℝ) + 1 : ℝ) : ℂ)) -
      ((((n : ℝ)) : ℂ) ^ (1 - s) - f' n * ((n : ℝ) : ℂ)) := by
    simp only [En, hf']
    push_cast
    ring
  rw [e]
  simpa using step2

theorem summable_shift_rpow {p : ℝ} (hp : p < -1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 hp)
  simpa using h

/-- The Euler–Maclaurin series. -/
def Sser (s : ℂ) : ℂ := ∑' n : ℕ, En (n + 1) s

theorem En_bound' (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖En (n + 1) s‖ ≤ ‖s - 1‖ * ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := by
  have := En_bound (n + 1) (Nat.succ_pos n) s hs
  simpa using this

theorem En_summable (s : ℂ) (hs : 0 < s.re) : Summable (fun n : ℕ => ‖En (n + 1) s‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => En_bound' n s hs)
    ((summable_shift_rpow (by linarith : -s.re - 1 < -1)).mul_left _)

theorem En_sum_partial (s : ℂ) (N : ℕ) : ∑ n ∈ Finset.range N, En (n + 1) s =
    (s - 1) * ∑ n ∈ Finset.range N, ((n : ℂ) + 1) ^ (-s) + ((N : ℂ) + 1) ^ (1 - s) - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [En]
    push_cast
    ring

theorem Sser_eq (s : ℂ) (hs : 1 < s.re) : Sser s = (s - 1) * riemannZeta s - 1 := by
  have hsum := (En_summable s (by linarith)).of_norm.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n : ℂ) + 1) ^ (-s)) atTop
      (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hs' : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
      have := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
      simpa using this
    have := hs'.hasSum.tendsto_sum_nat
    simpa [cpow_neg, one_div] using this
  have h3 : Tendsto (fun N : ℕ => ((N : ℂ) + 1) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : (fun N : ℕ => ‖((N : ℂ) + 1) ^ (1 - s)‖) = fun N : ℕ => ((N : ℝ) + 1) ^ (1 - s.re) := by
      funext N
      have : ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp
    rw [this]
    have := (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine this.congr (fun N => ?_)
    simp only [Function.comp]
    ring_nf
  have h4 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, En (n + 1) s) atTop
      (𝓝 ((s - 1) * riemannZeta s + 0 - 1)) := by
    simp_rw [En_sum_partial]
    exact ((h2.const_mul _).add h3).sub_const 1
  rw [Sser]
  rw [tendsto_nhds_unique hsum h4]
  ring

theorem Sser_diffOn {a K : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ Sser ({s : ℂ | a < s.re} ∩ ball 0 K) := by
  have hU : IsOpen ({s : ℂ | a < s.re} ∩ ball 0 K) :=
    (isOpen_lt continuous_const continuous_re).inter isOpen_ball
  refine differentiableOn_tsum_of_summable_norm
    ((summable_shift_rpow (by linarith : -a - 1 < -1)).mul_left ((K + 1) * K))
    (fun n => (En_differentiable (n + 1) (Nat.succ_pos n)).differentiableOn) hU ?_
  intro n w hw
  have hw1 : a < w.re := hw.1
  have hw2 : ‖w‖ < K := by simpa using hw.2
  refine (En_bound' n w (by linarith)).trans ?_
  have h1 : ‖w - 1‖ ≤ K + 1 := by
    calc ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ K + 1 := by simp; linarith
  have h2 : ((n : ℝ) + 1) ^ (-w.re - 1) ≤ ((n : ℝ) + 1) ^ (-a - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) (by linarith)
  have h3 : 0 ≤ ((n : ℝ) + 1) ^ (-w.re - 1) := by positivity
  calc ‖w - 1‖ * ‖w‖ * ((n : ℝ) + 1) ^ (-w.re - 1) ≤ (K + 1) * K * ((n : ℝ) + 1) ^ (-a - 1) := by
        have hK : 0 < K := lt_of_le_of_lt (norm_nonneg w) hw2
        gcongr

theorem Z_eq_series {s : ℂ} (hs : 0 < s.re) : Z s = 1 + Sser s := by
  set a := min (s.re / 2) 1
  set K := ‖s‖ + 3
  have ha : 0 < a := lt_min (by positivity) one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  have has : a < s.re := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set V := {s : ℂ | a < s.re} ∩ ball 0 K
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_re).inter isOpen_ball
  have hVc : IsPreconnected V :=
    ((convex_halfSpace_re_gt a).inter (convex_ball 0 K)).isPreconnected
  have h2V : (2 : ℂ) ∈ V := by
    refine ⟨?_, ?_⟩
    · show a < (2 : ℂ).re
      simp only [re_ofNat]
      linarith
    · simp [K]; linarith [norm_nonneg s]
  have hsV : s ∈ V := ⟨has, by simp [K]⟩
  have hf : AnalyticOnNhd ℂ Z V := fun z _ => Z_diff.analyticAt z
  have hg : AnalyticOnNhd ℂ (fun s => 1 + Sser s) V :=
    ((differentiableOn_const 1).add (Sser_diffOn ha)).analyticOnNhd hV
  have heq : Z =ᶠ[𝓝 (2 : ℂ)] (fun s => 1 + Sser s) := by
    have : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
    filter_upwards [this] with w hw
    have hw1 : w ≠ 1 := fun h => by rw [h] at hw; simp at hw
    rw [Z_eq hw1, Sser_eq w hw]; ring
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hVc h2V heq hsV

theorem Z_bound : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 20 ≤ s.re → ‖Z s‖ ≤ C * (‖s‖ + 1) ^ 2 := by
  set C0 := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(21 / 20 : ℝ))
  have hC0 : 0 ≤ C0 := tsum_nonneg fun n => by positivity
  refine ⟨C0 + 1, by linarith, fun s hs => ?_⟩
  have hs0 : 0 < s.re := by linarith
  rw [Z_eq_series hs0, Sser]
  have hsum := En_summable s hs0
  have hb : ∑' n : ℕ, ‖En (n + 1) s‖ ≤ ‖s - 1‖ * ‖s‖ * C0 := by
    rw [← tsum_mul_left]
    refine hsum.tsum_le_tsum (fun n => (En_bound' n s hs0).trans ?_)
      ((summable_shift_rpow (by norm_num)).mul_left _)
    gcongr
    · linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    · linarith
  have h1 : ‖s - 1‖ ≤ ‖s‖ + 1 := by
    calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖s‖ + 1 := by simp
  calc ‖1 + ∑' n : ℕ, En (n + 1) s‖ ≤ 1 + ‖s - 1‖ * ‖s‖ * C0 := by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_one]
        gcongr
        exact (norm_tsum_le_tsum_norm hsum).trans hb
    _ ≤ (C0 + 1) * (‖s‖ + 1) ^ 2 := by
        have : ‖s - 1‖ * ‖s‖ ≤ (‖s‖ + 1) ^ 2 := by nlinarith [norm_nonneg s, norm_nonneg (s - 1)]
        nlinarith [norm_nonneg s]

theorem zeta_lower : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 6 / 5 ≤ s.re → c ≤ ‖riemannZeta s‖ := by

  have hsum : Summable (fun n => ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (6 / 5 : ℂ) n‖) := by
    have h := (ArithmeticFunction.LSeriesSummable_moebius_iff (s := (6 / 5 : ℂ))).2 (by norm_num)
    exact h.norm
  set C1 := ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (6 / 5 : ℂ) n‖
  have hC1 : 0 ≤ C1 := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨1 / (C1 + 1), by positivity, fun s hs => ?_⟩
  have hs1 : 1 < s.re := by linarith
  have hprod := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs1
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs1] at hprod
  have hle : ‖LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s‖ ≤ C1 := by
    have hb : ∀ n, ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) s n‖ ≤
        ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (6 / 5 : ℂ) n‖ := fun n =>
      LSeries.norm_term_le_of_re_le_re _ (by simpa using hs) n
    have hs' : Summable (fun n => ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) s n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
    exact (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum hb hsum)
  have h1 : 1 = ‖riemannZeta s‖ * ‖LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s‖ := by
    rw [← norm_mul, hprod]; simp
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (riemannZeta s), norm_nonneg (LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s)]

/-! ### Landau's local expansion of `Z'/Z` -/

/-- Centres `6/5 + i t`. -/
def ctr (t : ℝ) : ℂ := 6 / 5 + t * I

/-- Zeros of `Z` in the closed disc of radius `11/20` about `c`. -/
def zball (c : ℂ) : Finset ℂ := (Z_zeros_finite (isCompact_closedBall c (11 / 20))).toFinset

theorem mem_zball {c u : ℂ} : u ∈ zball c ↔ Z u = 0 ∧ u ∈ closedBall c (11 / 20) := by
  simp [zball]

theorem ctr_re (t : ℝ) : (ctr t).re = 6 / 5 := by simp [ctr]
theorem ctr_im (t : ℝ) : (ctr t).im = t := by simp [ctr]

theorem norm_ctr_le (t : ℝ) : ‖ctr t‖ ≤ |t| + 6 / 5 := by
  unfold ctr
  calc ‖(6 / 5 : ℂ) + t * I‖ ≤ ‖(6 / 5 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
    _ = |t| + 6 / 5 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      norm_num; ring

/-- The log-derivative of a factorization. -/
theorem logDeriv_factor {g : ℂ → ℂ} (hg : Differentiable ℂ g) (F : Finset ℂ) (m : ℂ → ℕ)
    {s : ℂ} (hsF : ∀ u ∈ F, s ≠ u) (hgs : g s ≠ 0) :
    logDeriv (fun z => (∏ u ∈ F, (z - u) ^ m u) * g z) s =
      ∑ u ∈ F, (m u : ℂ) / (s - u) + deriv g s / g s := by
  have hP : (∏ u ∈ F, (s - u) ^ m u) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hsF u hu))
  rw [logDeriv_mul s hP hgs (by fun_prop) (hg s)]
  rw [logDeriv_prod (f := fun u z => (z - u) ^ m u) (x := s)
    (fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hsF u hu))) (fun u _ => by fun_prop)]
  rw [logDeriv_apply g s]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [logDeriv_fun_pow (by fun_prop), logDeriv_apply]
  have : deriv (fun z : ℂ => z - u) s = 1 := by simp
  rw [this]
  field_simp

theorem bc_at {h : ℂ → ℂ} {c : ℂ} {R Λ : ℝ} (hR : 0 < R) (hΛ : 0 < Λ)
    (hd : DifferentiableOn ℂ h (ball c R)) (hre : ∀ w ∈ ball c R, (h w).re ≤ Λ) (h0 : h c = 0)
    {w : ℂ} (hw : w ∈ ball c R) : ‖h w‖ ≤ 2 * Λ * ‖w - c‖ / (R - ‖w - c‖) := by
  have hmaps : ∀ z ∈ ball (0 : ℂ) R, c + z ∈ ball c R := by
    intro z hz; simpa [dist_eq_norm] using hz
  have hd' : DifferentiableOn ℂ (fun z => h (c + z)) (ball 0 R) :=
    hd.comp (by fun_prop) hmaps
  have := Complex.borelCaratheodory_zero (f := fun z => h (c + z)) (z := w - c) hΛ hd'
    (fun z hz => hre _ (hmaps z hz)) hR (by simpa [dist_eq_norm] using hw) (by simpa using h0)
  simpa using this

/-- Primitive of `g'/g` on a disc where `g ≠ 0`, with `g = g(c) exp(h)`. -/
theorem log_on_ball {g : ℂ → ℂ} (hg : Differentiable ℂ g) {c : ℂ} {R : ℝ}
    (hne : ∀ w ∈ ball c R, g w ≠ 0) (hc : c ∈ ball c R) :
    ∃ h : ℂ → ℂ, h c = 0 ∧ (∀ w ∈ ball c R, HasDerivAt h (deriv g w / g w) w) ∧
      ∀ w ∈ ball c R, g w = g c * Complex.exp (h w) := by
  have hdg : Differentiable ℂ (deriv g) := fun w => ((hg.analyticAt w).deriv).differentiableAt
  have hdiff : DifferentiableOn ℂ (fun w => deriv g w / g w) (ball c R) :=
    fun w hw => ((hdg w).div (hg w) (hne w hw)).differentiableWithinAt
  obtain ⟨H, hH0, hH⟩ := (hdiff.isExactOn_ball).with_val_at c 0
  refine ⟨H, hH0, hH, ?_⟩
  have hφd : ∀ w ∈ ball c R, HasDerivAt (fun w => g w * Complex.exp (-H w)) 0 w := by
    intro w hw
    have h1 := (hg w).hasDerivAt
    have h2 := ((hH w hw).neg).cexp
    have h3 := h1.mul h2
    refine h3.congr_deriv ?_
    have := hne w hw
    field_simp
    ring
  intro w hw
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
    (f := fun w => g w * Complex.exp (-H w))
    (fun z hz => (hφd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hφd z hz).deriv) hw hc
  simp only [hH0, neg_zero, Complex.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Complex.exp_add]
  simp

theorem log_ratio_bound (A0 : ℝ) (t : ℝ) (CZ m0 : ℝ) (hCZ : 0 < CZ) (hm0 : 0 < m0)
    (hA0 : |Real.log (CZ / m0)| ≤ A0) :
    Real.log (CZ * (|t| + 4) ^ 2 / m0) ≤ (A0 + 4) * Real.log (|t| + 3) := by
  have ht : 0 ≤ |t| := abs_nonneg t
  have hL : 1 ≤ Real.log (|t| + 3) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; linarith
  have h1 : Real.log (CZ * (|t| + 4) ^ 2 / m0) = Real.log (CZ / m0) + 2 * Real.log (|t| + 4) := by
    rw [show CZ * (|t| + 4) ^ 2 / m0 = CZ / m0 * (|t| + 4) ^ 2 by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have h2 : Real.log (|t| + 4) ≤ 2 * Real.log (|t| + 3) := by
    rw [← Real.log_rpow (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [show ((|t| + 3) ^ (2 : ℝ)) = (|t| + 3) * (|t| + 3) by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.rpow_add (by positivity)]; simp]
    nlinarith
  have h3 : Real.log (CZ / m0) ≤ A0 := (le_abs_self _).trans hA0
  have hA0' : 0 ≤ A0 := (abs_nonneg _).trans hA0
  nlinarith

/-! ### `-ζ'/ζ` and the zero-free region -/


theorem landauG : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
    (∑ u ∈ zball (ctr t), (mult u : ℝ)) ≤ C * Real.log (|t| + 3) ∧
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (ctr t) (11 / 20)) ∧
      (∀ s : ℂ, ‖s - ctr t‖ ≤ 1 / 2 → ‖G s‖ ≤ C * Real.log (|t| + 3)) ∧
      ∀ s ∈ ball (ctr t) (11 / 20), Z s ≠ 0 →
        deriv Z s / Z s = ∑ u ∈ zball (ctr t), (mult u : ℂ) / (s - u) + G s := by
  obtain ⟨CZ, hCZ, hZb⟩ := Z_bound
  obtain ⟨cz, hcz, hzl⟩ := zeta_lower
  set m0 := cz / 5 with hm0def
  have hm0 : 0 < m0 := by positivity
  set A0 := |Real.log (CZ / m0)|
  have hl12 : 0 < Real.log (12 / 11) := Real.log_pos (by norm_num)
  refine ⟨(A0 + 5) * (1680 + 1 / Real.log (12 / 11)), by positivity, fun t => ?_⟩
  set c := ctr t with hc
  set F := zball c with hF
  set L := Real.log (|t| + 3) with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; linarith [abs_nonneg t]
  set M := CZ * (|t| + 4) ^ 2 with hMdef
  have hM0 : 0 < M := by positivity
  set Λ := Real.log (M / m0) with hΛdef
  have hΛ : Λ ≤ (A0 + 4) * L := log_ratio_bound A0 t CZ m0 hCZ hm0 le_rfl
  obtain ⟨g, hg, hgF, hZg⟩ := factor F Z Z_diff (fun u _ => Z_order_ne_top u)
  set n := ∑ u ∈ F, mult u with hn
  have hmult : ∀ u, analyticOrderNatAt Z u = mult u := fun u => rfl
  simp only [hmult] at hZg
  -- bound of `Z` near the centre
  have hZbd : ∀ z ∈ closedBall c (23 / 20), ‖Z z‖ ≤ M := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hre : 1 / 20 ≤ z.re := by
      have := Complex.abs_re_le_norm (z - c)
      rw [sub_re, hc, ctr_re] at this
      have := neg_abs_le (z.re - 6 / 5); linarith
    refine (hZb z hre).trans ?_
    have hz' : ‖z‖ ≤ |t| + 47 / 20 := by
      calc ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by simpa using norm_add_le (z - c) c
        _ ≤ 23 / 20 + (|t| + 6 / 5) := add_le_add hz (norm_ctr_le t)
        _ = |t| + 47 / 20 := by ring
    have : (‖z‖ + 1) ^ 2 ≤ (|t| + 4) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [hMdef]; exact mul_le_mul_of_nonneg_left this hCZ.le
  -- lower bound at the centre
  have hZc : m0 ≤ ‖Z c‖ := by
    have hc1 : c ≠ 1 := fun h => by
      have := congrArg Complex.re h; rw [hc, ctr_re] at this; norm_num at this
    rw [Z_eq hc1, norm_mul]
    have h1 : 1 / 5 ≤ ‖c - 1‖ := by
      have := Complex.abs_re_le_norm (c - 1)
      rw [sub_re, hc, ctr_re] at this; norm_num at this ⊢; linarith
    have h2 := hzl c (by rw [hc, ctr_re])
    rw [hm0def]
    calc cz / 5 = 1 / 5 * cz := by ring
      _ ≤ ‖c - 1‖ * ‖riemannZeta c‖ := by gcongr
  -- the product is large on the sphere and small at the centre
  have hPsph : ∀ z ∈ sphere c (23 / 20), (3 / 5 : ℝ) ^ n ≤ ‖∏ u ∈ F, (z - u) ^ mult u‖ := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    rw [norm_prod, hn, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro u hu
    rw [norm_pow]
    apply pow_le_pow_left₀ (by norm_num)
    have hu' := (mem_zball.1 hu).2
    rw [mem_closedBall, dist_eq_norm] at hu'
    have := norm_sub_norm_le (z - c) (u - c)
    rw [show z - c - (u - c) = z - u by ring] at this
    linarith
  have hPc : ‖∏ u ∈ F, (c - u) ^ mult u‖ ≤ (11 / 20 : ℝ) ^ n := by
    rw [norm_prod, hn, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro u hu
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hu' := (mem_zball.1 hu).2
    rw [mem_closedBall, dist_eq_norm] at hu'
    rw [norm_sub_rev]; exact hu'
  -- `g` on the big disc
  have hgsph : ∀ z ∈ frontier (ball c (23 / 20)), ‖g z‖ ≤ M / (3 / 5) ^ n := by
    intro z hz
    rw [frontier_ball c (by norm_num)] at hz
    have h1 := hPsph z hz
    have h2 := hZbd z (sphere_subset_closedBall hz)
    rw [hZg z, norm_mul] at h2
    rw [le_div_iff₀ (by positivity)]
    calc ‖g z‖ * (3 / 5) ^ n ≤ ‖g z‖ * ‖∏ u ∈ F, (z - u) ^ mult u‖ := by gcongr
      _ = ‖∏ u ∈ F, (z - u) ^ mult u‖ * ‖g z‖ := by ring
      _ ≤ M := h2
  have hgball : ∀ w ∈ closedBall c (23 / 20), ‖g w‖ ≤ M / (3 / 5) ^ n := by
    intro w hw
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hg.diffContOnCl hgsph
    rwa [closure_ball c (by norm_num)]
  have hgc : m0 / (11 / 20) ^ n ≤ ‖g c‖ := by
    rw [div_le_iff₀ (by positivity)]
    calc m0 ≤ ‖Z c‖ := hZc
      _ = ‖∏ u ∈ F, (c - u) ^ mult u‖ * ‖g c‖ := by rw [hZg c, norm_mul]
      _ ≤ (11 / 20) ^ n * ‖g c‖ := by gcongr
      _ = ‖g c‖ * (11 / 20) ^ n := by ring
  -- zero count
  have hcount : (n : ℝ) * Real.log (12 / 11) ≤ Λ := by
    have h1 := hgball c (mem_closedBall_self (by norm_num))
    have h2 : m0 / (11 / 20) ^ n ≤ M / (3 / 5) ^ n := hgc.trans h1
    have h3 : (12 / 11 : ℝ) ^ n ≤ M / m0 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at h2
      rw [le_div_iff₀ hm0]
      have e : (12 / 11 : ℝ) ^ n * (11 / 20) ^ n = (3 / 5) ^ n := by
        rw [← mul_pow]; norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 11 / 20) n]
    have := Real.log_le_log (by positivity) h3
    rw [Real.log_pow] at this
    exact this
  have hΛ0 : 0 ≤ Λ := le_trans (by positivity) hcount
  refine ⟨?_, ?_⟩
  · -- count bound
    have : (n : ℝ) ≤ Λ / Real.log (12 / 11) := by rw [le_div_iff₀ hl12]; exact hcount
    have hsum : (∑ u ∈ F, (mult u : ℝ)) = n := by rw [hn]; push_cast; rfl
    rw [hsum]
    calc (n : ℝ) ≤ Λ / Real.log (12 / 11) := this
      _ ≤ (A0 + 4) * L / Real.log (12 / 11) := by gcongr
      _ ≤ (A0 + 5) * (1680 + 1 / Real.log (12 / 11)) * L := by
          have hA0 : 0 ≤ A0 := abs_nonneg _
          rw [div_le_iff₀ hl12]
          have : 0 ≤ (A0 + 5) * 1680 * L * Real.log (12 / 11) := by positivity
          have e : (A0 + 5) * (1680 + 1 / Real.log (12 / 11)) * L * Real.log (12 / 11) =
              (A0 + 5) * 1680 * L * Real.log (12 / 11) + (A0 + 5) * L := by field_simp
          rw [e]; nlinarith
  · -- the remainder `G = g′/g`
    -- `g` does not vanish on the small disc
    have hgne : ∀ w ∈ ball c (11 / 20), g w ≠ 0 := by
      intro w hw hgw
      by_cases hwF : w ∈ F
      · exact hgF w hwF hgw
      · apply hwF
        rw [hF, mem_zball]
        refine ⟨by rw [hZg w, hgw, mul_zero], ball_subset_closedBall hw⟩
    obtain ⟨h, hh0, hhd, hhg⟩ := log_on_ball hg hgne (mem_ball_self (by norm_num))
    -- real part bound
    have hre : ∀ w ∈ ball c (11 / 20), (h w).re ≤ Λ + 1 := by
      intro w hw
      have h1 := hgball w (ball_subset_closedBall (ball_subset_ball (by norm_num) hw))
      have h2 : ‖g w‖ = ‖g c‖ * Real.exp (h w).re := by
        rw [hhg w hw, norm_mul, Complex.norm_exp]
      have hgc0 : 0 < ‖g c‖ := lt_of_lt_of_le (by positivity) hgc
      have h3 : Real.exp (h w).re ≤ M / m0 := by
        have h4 : ‖g c‖ * Real.exp (h w).re ≤ M / (3 / 5) ^ n := h2 ▸ h1
        have h5 : M / (3 / 5) ^ n ≤ (M / m0) * ‖g c‖ := by
          have h7 : M / (3 / 5) ^ n ≤ M / (11 / 20) ^ n :=
            div_le_div_of_nonneg_left hM0.le (by positivity)
              (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
          have h6 : (M / m0) * (m0 / (11 / 20) ^ n) ≤ (M / m0) * ‖g c‖ := by gcongr
          have e : (M / m0) * (m0 / (11 / 20) ^ n) = M / (11 / 20) ^ n := by field_simp
          rw [e] at h6
          exact h7.trans h6
        have := h4.trans h5
        nlinarith
      have := (Real.le_log_iff_exp_le (by positivity)).2 h3
      linarith
    have hdiffh : DifferentiableOn ℂ h (ball c (11 / 20)) :=
      fun w hw => (hhd w hw).differentiableAt.differentiableWithinAt
    have hdg : Differentiable ℂ (deriv g) := fun w => ((hg.analyticAt w).deriv).differentiableAt
    refine ⟨fun w => deriv g w / g w,
      fun w hw => ((hdg w).div (hg w) (hgne w hw)).differentiableWithinAt,
      fun s hs => ?_, fun s hs' hZs => ?_⟩
    · -- Cauchy estimate at `s`
      have hsball : s ∈ ball c (11 / 20) := by
        rw [mem_ball, dist_eq_norm]; linarith
      have hsub : closedBall s (1 / 40) ⊆ ball c (11 / 20) := by
        intro z hz
        rw [mem_closedBall, dist_eq_norm] at hz
        rw [mem_ball, dist_eq_norm]
        calc ‖z - c‖ ≤ ‖z - s‖ + ‖s - c‖ := by simpa using norm_add_le (z - s) (s - c)
          _ < 11 / 20 := by linarith
      have hcauchy : ‖deriv h s‖ ≤ 42 * (Λ + 1) / (1 / 40) := by
        apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
        · exact DifferentiableOn.diffContOnCl
            (hdiffh.mono (closure_ball s (by norm_num : (1 / 40 : ℝ) ≠ 0) ▸ hsub))
        · intro z hz
          have hz' : z ∈ ball c (11 / 20) := hsub (sphere_subset_closedBall hz)
          have hzc : ‖z - c‖ ≤ 21 / 40 := by
            rw [mem_sphere, dist_eq_norm] at hz
            calc ‖z - c‖ ≤ ‖z - s‖ + ‖s - c‖ := by simpa using norm_add_le (z - s) (s - c)
              _ ≤ 21 / 40 := by linarith
          have hbc := bc_at (by norm_num) (by linarith) hdiffh hre hh0 hz'
          refine hbc.trans ?_
          rw [div_le_iff₀ (by linarith)]
          nlinarith [norm_nonneg (z - c)]
      have hderiv : deriv h s = deriv g s / g s := (hhd s hsball).deriv
      show ‖deriv g s / g s‖ ≤ _
      rw [← hderiv]
      calc ‖deriv h s‖ ≤ 42 * (Λ + 1) / (1 / 40) := hcauchy
        _ = 1680 * (Λ + 1) := by ring
        _ ≤ (A0 + 5) * (1680 + 1 / Real.log (12 / 11)) * L := by
            have hA0 : 0 ≤ A0 := abs_nonneg _
            have h1 : Λ + 1 ≤ (A0 + 5) * L := by nlinarith
            have h2 : 0 ≤ (A0 + 5) * (1 / Real.log (12 / 11)) * L := by positivity
            nlinarith
    · have hsball : s ∈ ball c (11 / 20) := hs'
      have hsF : ∀ u ∈ F, s ≠ u := by
        intro u hu hsu
        exact hZs (hsu ▸ (mem_zball.1 hu).1)
      have hlog : deriv Z s / Z s = ∑ u ∈ F, (mult u : ℂ) / (s - u) + deriv g s / g s := by
        have hfun : Z = fun z => (∏ u ∈ F, (z - u) ^ mult u) * g z := funext hZg
        rw [← logDeriv_apply, hfun]
        exact logDeriv_factor hg F mult hsF (hgne s hsball)
      exact hlog
/-- `-ζ'/ζ` expressed through `Z`. -/
def Lf (s : ℂ) : ℂ := -deriv Z s / Z s + 1 / (s - 1)

theorem trivChar_one_eq : DirichletCharacter.LFunctionTrivChar 1 = riemannZeta := by
  funext s; simp [DirichletCharacter.LFunctionTrivChar]

theorem deriv_Z {s : ℂ} (hs : s ≠ 1) :
    deriv Z s = (s - 1) * deriv riemannZeta s + riemannZeta s := by
  have := DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs
  rw [trivChar_one_eq] at this
  exact this

theorem Lf_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    Lf s = LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have h1 : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, Lf, deriv_Z hs1,
    Z_eq hs1]
  field_simp
  ring

/-! ### Total zero count -/

theorem zset_finite (σ T : ℝ) : {s : ℂ | Z s = 0 ∧ σ ≤ s.re ∧ |s.im| ≤ T}.Finite := by
  have hK : IsCompact ((Icc σ 1) ×ℂ (Icc (-T) T)) := isCompact_Icc.reProdIm isCompact_Icc
  apply (Z_zeros_finite hK).subset
  intro s ⟨hz, hσ, hT⟩
  refine ⟨hz, ?_⟩
  rw [mem_reProdIm]
  exact ⟨⟨hσ, (Z_re_lt_one hz).le⟩, abs_le.1 hT⟩

/-- Zeros of `Z` with `Re ≥ σ` and `|Im| ≤ T`. -/
def zbox (σ T : ℝ) : Finset ℂ := (zset_finite σ T).toFinset

theorem mem_zbox {σ T : ℝ} {s : ℂ} : s ∈ zbox σ T ↔ Z s = 0 ∧ σ ≤ s.re ∧ |s.im| ≤ T := by
  simp [zbox]

/-! ## Rectangle integrals -/
/-- Boundary integral of `f` over the rectangle `[x0,x1] × [y0,y1]` (counterclockwise). -/
noncomputable def RI (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))

theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this

theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => Real.arctan (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, Real.arctan_neg]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity

theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h3 : ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + b ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((x : ℂ) + (-b : ℝ) * I) * ((x : ℂ) + b * I) = (x : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [inv_sub_inv h1 h2, hp, div_eq_iff h3]
  push_cast
  field_simp
  ring

theorem inv_sub_inv_vert (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h1 : ((a : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((y : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((a : ℂ) + y * I) * (((-a : ℝ) : ℂ) + y * I) = -((y : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [← mul_sub, inv_sub_inv h1 h2, hp]
  push_cast
  field_simp
  ring

theorem ii_inv_horiz {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.im h; simp at this; exact hc this)

theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.re h; simp at this; exact hc this)

theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ii_inv_horiz (by linarith) _ _)
      (ii_inv_horiz hb.ne' _ _)]
    simp_rw [inv_sub_inv_horiz _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii_inv_vert ha.ne' _ _).const_mul _)
        ((ii_inv_vert (by linarith) _ _).const_mul _)]
    simp_rw [inv_sub_inv_vert _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq ha]
  have hsplit : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [hsplit, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Real.arctan_inv_of_pos (div_pos ha hb)]
  push_cast
  ring

/-- Integrability of `f` on the four sides of a rectangle. -/
def RIable (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 y1 ∧
  IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 y1

theorem RI_add {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring

theorem RI_sub {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z - g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 - RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_sub hf.1 hg.1, intervalIntegral.integral_sub hf.2.1 hg.2.1,
    intervalIntegral.integral_sub hf.2.2.1 hg.2.2.1, intervalIntegral.integral_sub hf.2.2.2 hg.2.2.2]
  ring

theorem RI_const_mul (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1 := by
  unfold RI
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem RI_split {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

/-! ### General rectangles -/

/-- `z` lies on the boundary of `[x0,x1] × [y0,y1]`. -/
def OnBdry (z : ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  (z.re ∈ [[x0, x1]] ∧ (z.im = y0 ∨ z.im = y1)) ∨ (z.im ∈ [[y0, y1]] ∧ (z.re = x0 ∨ z.re = x1))

theorem RIable_of_bdry {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ∀ z, OnBdry z x0 x1 y0 y1 → ContinuousAt f z) : RIable f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;> intro t ht <;>
    apply ContinuousAt.continuousWithinAt <;> apply ContinuousAt.comp _ (by fun_prop) <;>
    apply hf <;> simp [OnBdry, ht]

theorem RI_congr_bdry {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (h : ∀ z, OnBdry z x0 x1 y0 y1 → f z = g z) : RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1 := by
  unfold RI
  have e1 : ∫ x : ℝ in x0..x1, f (x + y0 * I) = ∫ x : ℝ in x0..x1, g (x + y0 * I) :=
    intervalIntegral.integral_congr fun t ht => h _ (by simp [OnBdry, ht])
  have e2 : ∫ x : ℝ in x0..x1, f (x + y1 * I) = ∫ x : ℝ in x0..x1, g (x + y1 * I) :=
    intervalIntegral.integral_congr fun t ht => h _ (by simp [OnBdry, ht])
  have e3 : ∫ y : ℝ in y0..y1, f (x1 + y * I) = ∫ y : ℝ in y0..y1, g (x1 + y * I) :=
    intervalIntegral.integral_congr fun t ht => h _ (by simp [OnBdry, ht])
  have e4 : ∫ y : ℝ in y0..y1, f (x0 + y * I) = ∫ y : ℝ in y0..y1, g (x0 + y * I) :=
    intervalIntegral.integral_congr fun t ht => h _ (by simp [OnBdry, ht])
  rw [e1, e2, e3, e4]

theorem RI_splitY {f : ℂ → ℂ} {x0 x1 y0 m y1 : ℝ}
    (h1 : IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 m)
    (h2 : IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume m y1)
    (h3 : IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 m)
    (h4 : IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume m y1) :
    RI f x0 x1 y0 y1 = RI f x0 x1 y0 m + RI f x0 x1 m y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

theorem RI_translate (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) (u : ℂ) :
    RI f x0 x1 y0 y1 =
      RI (fun z => f (z + u)) (x0 - u.re) (x1 - u.re) (y0 - u.im) (y1 - u.im) := by
  unfold RI
  have hx : ∀ c : ℝ, (∫ x : ℝ in (x0 - u.re)..(x1 - u.re), f (x + (c - u.im) * I + u)) =
      ∫ x : ℝ in x0..x1, f (x + c * I) := by
    intro c
    rw [← intervalIntegral.integral_comp_sub_right (fun x : ℝ => f (x + (c - u.im) * I + u)) u.re]
    congr 1; funext x
    congr 1
    apply Complex.ext <;> simp
  have hy : ∀ c : ℝ, (∫ y : ℝ in (y0 - u.im)..(y1 - u.im), f ((c - u.re : ℝ) + y * I + u)) =
      ∫ y : ℝ in y0..y1, f (c + y * I) := by
    intro c
    rw [← intervalIntegral.integral_comp_sub_right (fun y : ℝ => f ((c - u.re : ℝ) + y * I + u)) u.im]
    congr 1; funext y
    congr 1
    apply Complex.ext <;> simp
  have hx' := hx y0
  have hx'' := hx y1
  have hy' := hy x0
  have hy'' := hy x1
  push_cast at hx' hx'' hy' hy'' ⊢
  rw [hx', hx'', hy', hy'']

theorem RI_inv_gen {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    RI (fun z => z⁻¹) (-a) c (-b) d = 2 * Real.pi * I := by
  set e := min (min a c) (min b d) with he
  have he0 : 0 < e := lt_min (lt_min ha hc) (lt_min hb hd)
  have hea : e ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hec : e ≤ c := (min_le_left _ _).trans (min_le_right _ _)
  have heb : e ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hed : e ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  have hdiff : ∀ {p q r s : ℝ}, (0 ∉ [[p, q]] ×ℂ [[r, s]]) →
      RI (fun z => z⁻¹) p q r s = 0 := by
    intro p q r s h0
    apply RI_eq_zero
    intro z hz
    exact (differentiableAt_inv (fun h => h0 (h ▸ hz))).differentiableWithinAt
  have hH : ∀ y : ℝ, y ≠ 0 → ∀ p q : ℝ,
      IntervalIntegrable (fun x : ℝ => ((x : ℂ) + y * I)⁻¹) volume p q :=
    fun y hy p q => ii_inv_horiz hy p q
  have hV : ∀ x : ℝ, x ≠ 0 → ∀ p q : ℝ,
      IntervalIntegrable (fun y : ℝ => ((x : ℂ) + y * I)⁻¹) volume p q :=
    fun x hx p q => ii_inv_vert hx p q
  have hb0 : (-b) ≠ 0 := by linarith
  have hd0 : d ≠ 0 := by linarith
  have he0' : e ≠ 0 := he0.ne'
  have hme0 : (-e) ≠ 0 := by linarith
  rw [RI_split (m := -e) (hH _ hb0 _ _) (hH _ hb0 _ _) (hH _ hd0 _ _) (hH _ hd0 _ _),
    RI_split (x0 := -e) (m := e) (hH _ hb0 _ _) (hH _ hb0 _ _) (hH _ hd0 _ _) (hH _ hd0 _ _),
    RI_splitY (m := -e) (hV _ he0' _ _) (hV _ he0' _ _) (hV _ hme0 _ _) (hV _ hme0 _ _),
    RI_splitY (y0 := -e) (m := e) (hV _ he0' _ _) (hV _ he0' _ _) (hV _ hme0 _ _)
      (hV _ hme0 _ _),
    RI_inv_sym he0 he0]
  have z1 : RI (fun z => z⁻¹) (-a) (-e) (-b) d = 0 := hdiff (by
    intro h; rw [mem_reProdIm] at h; simp [uIcc_of_le (by linarith : -a ≤ -e)] at h; linarith)
  have z2 : RI (fun z => z⁻¹) e c (-b) d = 0 := hdiff (by
    intro h; rw [mem_reProdIm] at h; simp [uIcc_of_le hec] at h; linarith)
  have z3 : RI (fun z => z⁻¹) (-e) e (-b) (-e) = 0 := hdiff (by
    intro h; rw [mem_reProdIm] at h; simp [uIcc_of_le (by linarith : -b ≤ -e)] at h; linarith)
  have z4 : RI (fun z => z⁻¹) (-e) e e d = 0 := hdiff (by
    intro h; rw [mem_reProdIm] at h; simp [uIcc_of_le hed] at h; linarith)
  rw [z1, z2, z3, z4]
  ring

theorem RI_pole_gen {H : ℂ → ℂ} {V : Set ℂ} {x0 x1 y0 y1 : ℝ} {u : ℂ}
    (hx0 : x0 < u.re) (hx1 : u.re < x1) (hy0 : y0 < u.im) (hy1 : u.im < y1)
    (hV : IsOpen V) (hR : [[x0, x1]] ×ℂ [[y0, y1]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / (z - u)) x0 x1 y0 y1 = 2 * Real.pi * I * H u := by
  have huV : u ∈ V := hR (by
    rw [mem_reProdIm]
    exact ⟨mem_uIcc.2 (Or.inl ⟨hx0.le, hx1.le⟩), mem_uIcc.2 (Or.inl ⟨hy0.le, hy1.le⟩)⟩)
  have hg : DifferentiableOn ℂ (dslope H u) V :=
    (differentiableOn_dslope (hV.mem_nhds huV)).2 hH
  have hne : ∀ z, OnBdry z x0 x1 y0 y1 → z ≠ u := by
    intro z hz hzu
    subst hzu
    rcases hz with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> linarith
  have hcongr : RI (fun z => H z / (z - u)) x0 x1 y0 y1 =
      RI (fun z => dslope H u z + H u * (z - u)⁻¹) x0 x1 y0 y1 := by
    apply RI_congr_bdry
    intro z hz
    have h1 : z - u ≠ 0 := sub_ne_zero.2 (hne z hz)
    rw [dslope_of_ne _ (hne z hz), slope_def_field]
    field_simp
    ring
  have hR1 : RIable (dslope H u) x0 x1 y0 y1 := RIable_of_bdry fun z hz => by
    have : z ∈ V := hR (by
      rw [mem_reProdIm]
      rcases hz with ⟨h1, h | h⟩ | ⟨h1, h | h⟩ <;> simp_all [left_mem_uIcc, right_mem_uIcc])
    exact (hg.differentiableAt (hV.mem_nhds this)).continuousAt
  have hR2 : RIable (fun z => H u * (z - u)⁻¹) x0 x1 y0 y1 := RIable_of_bdry fun z hz =>
    (continuousAt_const.mul ((continuous_id.sub continuous_const).continuousAt.inv₀
      (sub_ne_zero.2 (hne z hz))))
  rw [hcongr, RI_add hR1 hR2, RI_eq_zero (hg.mono hR), RI_const_mul, zero_add]
  rw [RI_translate (fun z => (z - u)⁻¹) x0 x1 y0 y1 u]
  simp only [add_sub_cancel_right]
  have := RI_inv_gen (a := u.re - x0) (b := u.im - y0) (c := x1 - u.re) (d := y1 - u.im)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [neg_sub, neg_sub] at this
  rw [this]
  ring

/-! ## Shared definitions for the explicit formula -/

/-- `log⁺`. -/
def lp (y : ℝ) : ℝ := max (Real.log y) 0

/-- Trapezoid-in-log weight supported on `(x, x(1+δ)^4)`. -/
def gw (x δ u : ℝ) : ℝ :=
  lp (x * (1 + δ) ^ 4 / u) - lp (x * (1 + δ) ^ 3 / u) - lp (x * (1 + δ) / u) + lp (x / u)

/-- The Mellin transform of `gw`: `(x₃^s - x₂^s - x₁^s + x₀^s)/s²`. -/
def Wk (x δ : ℝ) (s : ℂ) : ℂ :=
  (((x * (1 + δ) ^ 4 : ℝ) : ℂ) ^ s - ((x * (1 + δ) ^ 3 : ℝ) : ℂ) ^ s -
    ((x * (1 + δ) : ℝ) : ℂ) ^ s + ((x : ℝ) : ℂ) ^ s) / s ^ 2

-- ===== from HT.lean =====


namespace HT

open Polynomial

/-! ### Node lemma -/

/-! ### Coefficient bound -/

/-! ### The circle integral -/

/-! ### Assembly -/

end HT

-- ===== from HM.lean =====


namespace HM

open Finset


/-- `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-! ### Counting separated points -/

/-! ### The dual inequality -/

/-! ### Montgomery's lemma and the arithmetic large sieve -/

/-- The local sieve factor `h(p) = ω(p)/(p - ω(p))`. -/
noncomputable def hfac (Ω : ℕ → Finset ℕ) (p : ℕ) : ℝ := ((Ω p).card : ℝ) / (p - (Ω p).card)

/-! ### Brun–Titchmarsh for `Λ` from the arithmetic large sieve -/

/-! ### Mertens-type bound `∑ Λ(n)/n ≤ C log N` -/

/-! ### The Schur row bound -/

/-! ### Gaussian-weighted mean value -/

/-! ### Derivatives of Dirichlet polynomials -/

/-! ### Gallagher's lemma -/

/-! ### Assembly -/

end HM

-- ===== from EM.lean =====


namespace EM

/-! ### Complex powers of positive reals -/

theorem cpow_exp {a : ℝ} (ha : 0 < a) (s : ℂ) :
    ((a : ℝ) : ℂ) ^ s = Complex.exp ((Real.log a : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'), Complex.ofReal_log ha.le]

theorem cpow_div' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    ((a / b : ℝ) : ℂ) ^ s = ((a : ℝ) : ℂ) ^ s / ((b : ℝ) : ℂ) ^ s := by
  rw [cpow_exp (div_pos ha hb), cpow_exp ha, cpow_exp hb, Real.log_div ha.ne' hb.ne',
    ← Complex.exp_sub]
  congr 1
  push_cast
  ring

theorem inv_cpow_neg {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ((y⁻¹ : ℝ) : ℂ) ^ (-s) = ((y : ℝ) : ℂ) ^ s := by
  rw [cpow_exp (inv_pos.mpr hy), cpow_exp hy, Real.log_inv]
  congr 1
  push_cast
  ring

/-! ### The bound for `Wk` -/

end EM

namespace EM

/-! ### Mellin transform of `log⁺(1/u)` -/

/-- indicator of `(0,1]`. -/
def f1 : ℝ → ℂ := Set.indicator (Set.Ioc 0 1) (fun _ => (1 : ℂ))

/-- `u ↦ log⁺ (1/u)`. -/
def gl : ℝ → ℂ := fun t => ((lp t⁻¹ : ℝ) : ℂ)

theorem mellin_log_f1 {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun t => Real.log t • f1 t) s ∧
      mellin (fun t => Real.log t • f1 t) s = -(s ^ 2)⁻¹ := by
  have hint : Integrable f1 :=
    (integrableOn_const (s := Set.Ioc (0:ℝ) 1) (C := (1:ℂ)) measure_Ioc_lt_top.ne).integrable_indicator
      measurableSet_Ioc
  have hloc : LocallyIntegrableOn f1 (Set.Ioi 0) := hint.locallyIntegrable.locallyIntegrableOn _
  have hzero : ∀ t : ℝ, 1 < t → f1 t = 0 := fun t ht =>
    Set.indicator_of_notMem (fun h => by linarith [h.2]) _
  have hle : ∀ t, ‖f1 t‖ ≤ 1 := by
    intro t
    unfold f1
    by_cases h : t ∈ Set.Ioc (0:ℝ) 1 <;> simp [h]
  have hf_top : f1 =O[atTop] (fun t : ℝ => t ^ (-(s.re + 1))) := by
    refine (Asymptotics.isBigO_zero _ _).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 1] with t ht
    exact (hzero t ht).symm
  have hf_bot : f1 =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(0:ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun t => ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact hle t
  obtain ⟨hconv, hder⟩ := mellin_hasDerivAt_of_isBigO_rpow hloc hf_top (by linarith) hf_bot hs
  refine ⟨hconv, ?_⟩
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    exact lt_irrefl _ hs
  have hev : (fun z : ℂ => z⁻¹) =ᶠ[𝓝 s] mellin f1 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    have := (hasMellin_one_Ioc hz).2
    rw [one_div] at this
    exact this.symm
  exact (hder.congr_of_eventuallyEq hev).unique (hasDerivAt_inv hs0)

theorem gl_eq {t : ℝ} (ht : 0 < t) : gl t = -(Real.log t • f1 t) := by
  unfold gl f1 lp
  by_cases h : t ≤ 1
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioc (0:ℝ) 1 from ⟨ht, h⟩), Real.log_inv,
      max_eq_left (by linarith [Real.log_nonpos ht.le h])]
    simp
  · push Not at h
    rw [Set.indicator_of_notMem (fun hh => by linarith [hh.2]), Real.log_inv,
      max_eq_right (by linarith [Real.log_pos h])]
    simp

theorem mellin_gl {s : ℂ} (hs : 0 < s.re) : MellinConvergent gl s ∧ mellin gl s = 1 / s ^ 2 := by
  obtain ⟨hc, hm⟩ := mellin_log_f1 hs
  constructor
  · unfold MellinConvergent at hc ⊢
    refine hc.neg.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [Pi.neg_apply, gl_eq ht, smul_neg]
  · have h1 : mellin gl s = mellin (fun t => -(Real.log t • f1 t)) s := by
      unfold mellin
      exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by simp only [gl_eq ht])
    have h2 : mellin (fun t => -(Real.log t • f1 t)) s = -mellin (fun t => Real.log t • f1 t) s := by
      unfold mellin
      simp only [smul_neg, integral_neg]
    rw [h1, h2, hm, neg_neg, one_div]

/-! ### The kernel `y^s / s^2` on a vertical line -/

/-- `y^(c+it) / (c+it)^2`. -/
def K (y c t : ℝ) : ℂ := ((y : ℝ) : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I) ^ 2

theorem normSq_s (c t : ℝ) : ‖(c : ℂ) + t * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_add_mul_I]

theorem s_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : (c : ℂ) + t * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

theorem norm_K {y : ℝ} (c : ℝ) (hy : 0 < y) (t : ℝ) : ‖K y c t‖ = y ^ c / (c ^ 2 + t ^ 2) := by
  unfold K
  rw [norm_div, norm_pow, normSq_s, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp

theorem K_cont {y c : ℝ} (hy : 0 < y) (hc : 0 < c) : Continuous (K y c) := by
  unfold K
  refine Continuous.div ?_ (by fun_prop) (fun t => pow_ne_zero 2 (s_ne_zero hc t))
  exact Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hy.ne'))

theorem int_inv (a : ℝ) (ha : 0 < a) :
    Integrable (fun t : ℝ => (a ^ 2 + t ^ 2)⁻¹) ∧ ∫ t : ℝ, (a ^ 2 + t ^ 2)⁻¹ = Real.pi / a := by
  have heq : (fun t : ℝ => (a ^ 2 + t ^ 2)⁻¹) = fun t => (a ^ 2)⁻¹ * (1 + (t / a) ^ 2)⁻¹ := by
    funext t
    field_simp
  rw [heq]
  refine ⟨(integrable_inv_one_add_sq.comp_div ha.ne').const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_div (fun t : ℝ => (1 + t ^ 2)⁻¹) a,
    integral_univ_inv_one_add_sq, abs_of_pos ha, smul_eq_mul]
  field_simp

theorem K_int {y c : ℝ} (hy : 0 < y) (hc : 0 < c) : Integrable (K y c) := by
  refine Integrable.mono' ((int_inv c hc).1.const_mul (y ^ c)) (K_cont hy hc).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_K c hy]
  exact le_of_eq (div_eq_mul_inv _ _)

theorem K_integral {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    ∫ t : ℝ, K y c t = ((2 * Real.pi * lp y : ℝ) : ℂ) := by
  have hcs : 0 < ((c : ℂ)).re := by simpa using hc
  obtain ⟨hconv, -⟩ := mellin_gl hcs
  have hvert : Complex.VerticalIntegrable (mellin gl) c := by
    unfold Complex.VerticalIntegrable
    refine (K_int one_pos hc).congr (Filter.Eventually.of_forall fun t => ?_)
    have hre : 0 < ((c : ℂ) + t * I).re := by simpa using hc
    show K 1 c t = mellin gl ((c : ℂ) + t * I)
    rw [(mellin_gl hre).2]
    unfold K
    rw [Complex.ofReal_one, Complex.one_cpow]
  have hcont : ContinuousAt gl y⁻¹ := by
    unfold gl lp
    have hy' : y⁻¹ ≠ 0 := inv_ne_zero hy.ne'
    have : ContinuousAt (fun t : ℝ => max (Real.log t⁻¹) 0) y⁻¹ :=
      ((Real.continuousAt_log (inv_ne_zero hy')).comp (continuousAt_inv₀ hy')).max
        continuousAt_const
    exact Complex.continuous_ofReal.continuousAt.comp this
  have h := mellinInv_mellin_eq c gl (inv_pos.mpr hy) hconv hvert hcont
  unfold mellinInv at h
  have hint : (∫ t : ℝ, ((y⁻¹ : ℝ) : ℂ) ^ (-((c : ℂ) + t * I)) • mellin gl ((c : ℂ) + t * I)) =
      ∫ t : ℝ, K y c t := by
    congr 1
    funext t
    have hre : 0 < ((c : ℂ) + t * I).re := by simpa using hc
    rw [(mellin_gl hre).2, inv_cpow_neg hy, smul_eq_mul]
    unfold K
    ring
  rw [hint] at h
  have hgl : gl y⁻¹ = ((lp y : ℝ) : ℂ) := by
    unfold gl
    rw [inv_inv]
  rw [hgl, Complex.real_smul] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast at h ⊢
  rw [← h]
  field_simp

theorem K4_integral {a b d e c : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (hc : 0 < c) :
    Integrable (fun t => K a c t - K b c t - K d c t + K e c t) ∧
      ∫ t : ℝ, (K a c t - K b c t - K d c t + K e c t) =
        ((2 * Real.pi * (lp a - lp b - lp d + lp e) : ℝ) : ℂ) := by
  have ia := K_int ha hc
  have ib := K_int hb hc
  have id := K_int hd hc
  have ie := K_int he hc
  have i1 : Integrable (fun t => K a c t - K b c t) := ia.sub ib
  have i2 : Integrable (fun t => K a c t - K b c t - K d c t) := i1.sub id
  refine ⟨i2.add ie, ?_⟩
  rw [integral_add i2 ie, integral_sub i1 id, integral_sub ia ib, K_integral ha hc,
    K_integral hb hc, K_integral hd hc, K_integral he hc]
  push_cast
  ring

theorem Wk_K (x δ c t : ℝ) : Wk x δ ((c : ℂ) + t * I) =
    K (x * (1 + δ) ^ 4) c t - K (x * (1 + δ) ^ 3) c t - K (x * (1 + δ)) c t + K x c t := by
  unfold Wk K
  ring

theorem norm_Wk_le {x δ c : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hc : 0 < c) (t : ℝ) :
    ‖Wk x δ ((c : ℂ) + t * I)‖ ≤ 4 * (x * (1 + δ) ^ 4) ^ c / (c ^ 2 + t ^ 2) := by
  have h1 : (1:ℝ) ≤ 1 + δ := by linarith
  have l1 : x ≤ x * (1 + δ) := le_mul_of_one_le_right hx.le h1
  have l2 : x * (1 + δ) ≤ x * (1 + δ) ^ 3 :=
    mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 3)) hx.le
  have l3 : x * (1 + δ) ^ 3 ≤ x * (1 + δ) ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by norm_num)) hx.le
  have hD : 0 < c ^ 2 + t ^ 2 := by positivity
  have b : ∀ y : ℝ, 0 < y → y ≤ x * (1 + δ) ^ 4 →
      ‖K y c t‖ ≤ (x * (1 + δ) ^ 4) ^ c / (c ^ 2 + t ^ 2) := by
    intro y hy hyx
    rw [norm_K c hy]
    gcongr
  rw [Wk_K]
  have n1 := norm_add_le (K (x * (1 + δ) ^ 4) c t - K (x * (1 + δ) ^ 3) c t - K (x * (1 + δ)) c t)
    (K x c t)
  have n2 := norm_sub_le (K (x * (1 + δ) ^ 4) c t - K (x * (1 + δ) ^ 3) c t) (K (x * (1 + δ)) c t)
  have n3 := norm_sub_le (K (x * (1 + δ) ^ 4) c t) (K (x * (1 + δ) ^ 3) c t)
  have b3 := b (x * (1 + δ) ^ 4) (by positivity) le_rfl
  have b2 := b (x * (1 + δ) ^ 3) (by positivity) l3
  have b1 := b (x * (1 + δ)) (by positivity) (l2.trans l3)
  have b0 := b x hx (l1.trans (l2.trans l3))
  have : 4 * (x * (1 + δ) ^ 4) ^ c / (c ^ 2 + t ^ 2) =
      4 * ((x * (1 + δ) ^ 4) ^ c / (c ^ 2 + t ^ 2)) := by ring
  rw [this]
  linarith

end EM

namespace EM

/-! ### Summation over `n` -/

theorem term_n_eq (x δ c : ℝ) (hx : 0 < x) (hδ : 0 < δ) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    Wk x δ ((c : ℂ) + t * I) *
        LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) n =
      (ArithmeticFunction.vonMangoldt n : ℂ) *
        (K (x * (1 + δ) ^ 4 / n) c t - K (x * (1 + δ) ^ 3 / n) c t
          - K (x * (1 + δ) / n) c t + K (x / n) c t) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [LSeries.term_of_ne_zero hn]
  unfold K Wk
  rw [cpow_div' (by positivity) hn', cpow_div' (by positivity) hn', cpow_div' (by positivity) hn',
    cpow_div' hx hn', Complex.ofReal_natCast]
  ring

theorem F_integral (x δ c : ℝ) (hx : 0 < x) (hδ : 0 < δ) (hc : 0 < c) (n : ℕ) :
    Integrable (fun t : ℝ => Wk x δ ((c : ℂ) + t * I) *
        LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) n) ∧
    ∫ t : ℝ, Wk x δ ((c : ℂ) + t * I) *
        LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) n =
      ((2 * Real.pi * ((ArithmeticFunction.vonMangoldt n : ℝ) * gw x δ n) : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have e : (fun t : ℝ => Wk x δ ((c : ℂ) + t * I) *
        LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) n) =
      fun t => (ArithmeticFunction.vonMangoldt n : ℂ) *
        (K (x * (1 + δ) ^ 4 / n) c t - K (x * (1 + δ) ^ 3 / n) c t
          - K (x * (1 + δ) / n) c t + K (x / n) c t) :=
    funext (term_n_eq x δ c hx hδ hn)
  obtain ⟨hi, hv⟩ := K4_integral (a := x * (1 + δ) ^ 4 / n) (b := x * (1 + δ) ^ 3 / n)
    (d := x * (1 + δ) / n) (e := x / n) (by positivity) (by positivity) (by positivity)
    (by positivity) hc
  rw [e]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, hv]
  unfold gw
  push_cast
  ring

theorem gw_zero (x δ : ℝ) (hx : 0 < x) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10) (u : ℝ) (hu : 2 * x < u) :
    gw x δ u = 0 := by
  have hu0 : 0 < u := by linarith
  have h4 : (1 + δ) ^ 4 ≤ 2 := by
    have : (1 + δ) ^ 4 ≤ (1 + 1 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    linarith [show (1 + 1 / 10 : ℝ) ^ 4 ≤ 2 by norm_num]
  have h1 : (1:ℝ) ≤ 1 + δ := by linarith
  have key : ∀ a : ℝ, 0 < a → a ≤ 2 * x → lp (a / u) = 0 := by
    intro a ha hax
    unfold lp
    apply max_eq_right
    apply Real.log_nonpos (div_pos ha hu0).le
    rw [div_le_one hu0]
    linarith
  have l3 : x * (1 + δ) ^ 3 ≤ x * (1 + δ) ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by norm_num)) hx.le
  have l2 : x * (1 + δ) ≤ x * (1 + δ) ^ 3 :=
    mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 3)) hx.le
  have l1 : x ≤ x * (1 + δ) := le_mul_of_one_le_right hx.le h1
  have hb : x * (1 + δ) ^ 4 ≤ 2 * x := by nlinarith
  unfold gw
  rw [key _ (by positivity) hb, key _ (by positivity) (l3.trans hb),
    key _ (by positivity) (l2.trans (l3.trans hb)), key _ hx (l1.trans (l2.trans (l3.trans hb)))]
  ring

theorem sum_identity (x δ : ℝ) (hx : 0 < x) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10) (c : ℝ) (hc : 1 < c) :
    ∫ t : ℝ, Wk x δ ((c : ℂ) + t * I) *
        LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) =
      ((2 * Real.pi * ∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1),
        (ArithmeticFunction.vonMangoldt n : ℝ) * gw x δ n : ℝ) : ℂ) := by
  have hc0 : 0 < c := by linarith
  have hF := fun n => F_integral x δ c hx hδ hc0 n
  have hW : Integrable (fun t : ℝ => Wk x δ ((c : ℂ) + t * I)) := by
    have := (K4_integral (a := x * (1 + δ) ^ 4) (b := x * (1 + δ) ^ 3) (d := x * (1 + δ)) (e := x)
      (by positivity) (by positivity) (by positivity) hx hc0).1
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Wk_K]
  have hnorm : ∀ n : ℕ, (fun t : ℝ => ‖Wk x δ ((c : ℂ) + t * I) *
        LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) n‖) =
      fun t : ℝ => ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖ *
        ‖Wk x δ ((c : ℂ) + t * I)‖ := by
    intro n
    funext t
    rw [norm_mul, mul_comm, LSeries.norm_term_eq, LSeries.norm_term_eq]
    simp
  have hsumm : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc)
  have hsum : Summable (fun n : ℕ => ∫ t : ℝ, ‖Wk x δ ((c : ℂ) + t * I) *
        LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) n‖) := by
    refine ((summable_norm_iff.mpr hsumm).mul_right (∫ t : ℝ, ‖Wk x δ ((c : ℂ) + t * I)‖)).congr
      (fun n => ?_)
    rw [hnorm n, integral_const_mul]
  have key := integral_tsum_of_summable_integral_norm (fun n => (hF n).1) hsum
  have hG : (fun t : ℝ => Wk x δ ((c : ℂ) + t * I) *
        LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)) =
      fun t : ℝ => ∑' n : ℕ, Wk x δ ((c : ℂ) + t * I) *
        LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) n := by
    funext t
    rw [LSeries, tsum_mul_left]
  rw [hG, ← key, tsum_congr (fun n => (hF n).2)]
  rw [tsum_eq_sum (s := Finset.range (⌊2 * x⌋₊ + 1)) (fun n hn => ?_)]
  · push_cast
    rw [Finset.mul_sum]
  · have hn2 : 2 * x < n := by
      rw [Finset.mem_range, not_lt] at hn
      exact Nat.lt_of_floor_lt (Nat.lt_of_succ_le hn)
    rw [gw_zero x δ hx hδ hδ1 n hn2]
    simp

/-! ### Bounds near `s = 1` -/

theorem Mbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ σ : ℝ, 1 ≤ σ → σ ≤ 3 →
    ‖deriv Z (σ : ℂ) / Z (σ : ℂ)‖ ≤ M := by
  have hZ : ∀ σ : ℝ, 1 ≤ σ → Z (σ : ℂ) ≠ 0 := by
    intro σ hσ
    rcases eq_or_lt_of_le hσ with h | h
    · rw [← h, Complex.ofReal_one, Z_one]
      exact one_ne_zero
    · have hne : (σ : ℂ) ≠ 1 := by
        intro h'
        have := congrArg Complex.re h'
        simp at this
        linarith
      rw [Z_eq hne]
      refine mul_ne_zero (sub_ne_zero.mpr hne) (riemannZeta_ne_zero_of_one_le_re ?_)
      simp
      linarith
  have hd : Continuous (deriv Z) := (Z_diff.contDiff (n := 1)).continuous_deriv le_rfl
  have hcont : ContinuousOn (fun σ : ℝ => deriv Z (σ : ℂ) / Z (σ : ℂ)) (Set.Icc 1 3) :=
    ((hd.comp Complex.continuous_ofReal).continuousOn).div
      ((Z_diff.continuous.comp Complex.continuous_ofReal).continuousOn)
      (fun σ hσ => hZ σ hσ.1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  exact ⟨max M 0, le_max_right _ _, fun σ h1 h3 => (hM σ ⟨h1, h3⟩).trans (le_max_left _ _)⟩

theorem term_real (c : ℝ) (n : ℕ) :
    LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n =
      ((‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖ : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have e : LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n =
      (((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ c : ℝ) : ℂ) := by
    rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div,
      Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  rw [e, Complex.norm_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))]

theorem R_bound {M : ℝ} (hM : ∀ σ : ℝ, 1 ≤ σ → σ ≤ 3 → ‖deriv Z (σ : ℂ) / Z (σ : ℂ)‖ ≤ M)
    {c : ℝ} (hc : 1 < c) (hc3 : c ≤ 3) :
    ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖ ≤
      M + 1 / (c - 1) := by
  have hLf := Lf_eq_LSeries (s := (c : ℂ)) (by simpa using hc)
  have hLS : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) =
      ((∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold LSeries
    exact tsum_congr (fun n => term_real c n)
  have hR0 : 0 ≤ ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖ :=
    tsum_nonneg (fun n => norm_nonneg _)
  have h1 : ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ)‖ =
      ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖ := by
    rw [hLS, Complex.norm_of_nonneg hR0]
  rw [← h1, ← hLf]
  unfold Lf
  have hc1 : 0 < c - 1 := by linarith
  have e : (1 : ℂ) / ((c : ℂ) - 1) = ((1 / (c - 1) : ℝ) : ℂ) := by push_cast; ring
  calc ‖-deriv Z (c : ℂ) / Z (c : ℂ) + 1 / ((c : ℂ) - 1)‖
      ≤ ‖-deriv Z (c : ℂ) / Z (c : ℂ)‖ + ‖1 / ((c : ℂ) - 1)‖ := norm_add_le _ _
    _ ≤ M + 1 / (c - 1) := by
      apply add_le_add
      · rw [neg_div, norm_neg]
        exact hM c hc.le hc3
      · rw [e, Complex.norm_of_nonneg (by positivity)]

theorem X3_pow (x δ : ℝ) (hx : 2 ≤ x) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10) :
    (x * (1 + δ) ^ 4) ^ (1 + 1 / Real.log x) ≤ 18 * x := by
  have hx0 : 0 < x := by linarith
  have hX : 0 < x * (1 + δ) ^ 4 := by positivity
  have h4 : (1 + δ) ^ 4 ≤ 2 := by
    have : (1 + δ) ^ 4 ≤ (1 + 1 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    linarith [show (1 + 1 / 10 : ℝ) ^ 4 ≤ 2 by norm_num]
  have hb : x * (1 + δ) ^ 4 ≤ 2 * x := by nlinarith
  have hl2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlx : 0 < Real.log x := lt_of_lt_of_le (Real.log_pos (by norm_num)) hl2
  have hlog : Real.log (x * (1 + δ) ^ 4) ≤ 2 * Real.log x := by
    calc Real.log (x * (1 + δ) ^ 4) ≤ Real.log (2 * x) := Real.log_le_log hX hb
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
      _ ≤ 2 * Real.log x := by linarith
  rw [Real.rpow_add hX, Real.rpow_one, Real.rpow_def_of_pos hX]
  have he : Real.exp (Real.log (x * (1 + δ) ^ 4) * (1 / Real.log x)) ≤ 9 := by
    have h2 : Real.log (x * (1 + δ) ^ 4) * (1 / Real.log x) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ hlx]
      linarith
    calc Real.exp (Real.log (x * (1 + δ) ^ 4) * (1 / Real.log x)) ≤ Real.exp 2 :=
          Real.exp_le_exp.mpr h2
      _ = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 9 := by
          have := Real.exp_one_lt_d9
          nlinarith [Real.exp_pos 1]
  calc x * (1 + δ) ^ 4 * Real.exp (Real.log (x * (1 + δ) ^ 4) * (1 / Real.log x))
      ≤ (2 * x) * 9 := mul_le_mul hb he (Real.exp_pos _).le (by positivity)
    _ = 18 * x := by ring

end EM

namespace EM

theorem LS_cont {c : ℝ} (hc : 1 < c) :
    Continuous (fun t : ℝ => LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
      ((c : ℂ) + t * I)) := by
  have habs : LSeries.abscissaOfAbsConv (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ≤
      ((1 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun y hy => ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hy))
  refine (LSeries_differentiableOn _).continuousOn.comp_continuous (by fun_prop) (fun t => ?_)
  have hre : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
  show LSeries.abscissaOfAbsConv _ < (((c : ℂ) + (t : ℂ) * I).re : EReal)
  rw [hre]
  exact habs.trans_lt (by exact_mod_cast hc)

theorem LS_bound {c : ℝ} (hc : 1 < c) (t : ℝ) :
    ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)‖ ≤
      ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖ := by
  have hsumm : Summable (fun n =>
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖) :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc))
  have heq : (fun n =>
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) n‖) =
      fun n => ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖ := by
    funext n
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    simp
  unfold LSeries
  calc ‖∑' n, LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) n‖
      ≤ ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
          ((c : ℂ) + t * I) n‖ := norm_tsum_le_tsum_norm (by rw [heq]; exact hsumm)
    _ = _ := by rw [heq]

end EM

theorem perron_trunc : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 → ∀ T : ℝ, 1 ≤ T →
    ‖((∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1),
        (ArithmeticFunction.vonMangoldt n : ℝ) * gw x δ n : ℝ) : ℂ) -
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ in (-T)..T,
        Wk x δ (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I) *
          LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
            (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)‖ ≤ C * x * Real.log x / T := by
  obtain ⟨M, hM0, hM⟩ := EM.Mbound
  refine ⟨72 * (M / Real.log 2 + 1), ?_⟩
  intro x hx δ hδ hδ1 T hT
  have hx0 : 0 < x := by linarith
  have hl2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlog2 : 1 / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlx : 0 < Real.log x := by linarith
  have hT0 : 0 < T := by linarith
  have hXc : (x * (1 + δ) ^ 4) ^ (1 + 1 / Real.log x) ≤ 18 * x := EM.X3_pow x δ hx hδ hδ1
  have hfull := EM.sum_identity x δ hx0 hδ hδ1 (1 + 1 / Real.log x)
    (by have : 0 < 1 / Real.log x := by positivity
        linarith)
  have hRb := EM.R_bound hM (c := 1 + 1 / Real.log x)
    (by have : 0 < 1 / Real.log x := by positivity
        linarith)
    (by have : 1 / Real.log x ≤ 2 := by rw [div_le_iff₀ hlx]; linarith
        linarith)
  have hcont := EM.LS_cont (c := 1 + 1 / Real.log x)
    (by have : 0 < 1 / Real.log x := by positivity
        linarith)
  have hLSb := EM.LS_bound (c := 1 + 1 / Real.log x)
    (by have : 0 < 1 / Real.log x := by positivity
        linarith)
  generalize hc : 1 + 1 / Real.log x = c at hXc hfull hRb hcont hLSb ⊢
  have hc1 : 1 < c := by
    rw [← hc]
    have : 0 < 1 / Real.log x := by positivity
    linarith
  have hc0 : 0 < c := by linarith
  have e1 : 1 / (c - 1) = Real.log x := by rw [← hc, add_sub_cancel_left, one_div_one_div]
  rw [e1] at hRb
  generalize hR : ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
    (c : ℂ) n‖ = R at hRb hLSb
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) (hLSb 0)
  generalize hS : (∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1),
    (ArithmeticFunction.vonMangoldt n : ℝ) * gw x δ n) = S at hfull ⊢
  generalize hX : x * (1 + δ) ^ 4 = X at hXc
  have hX0 : 0 < X := by rw [← hX]; positivity
  -- continuity and bounds of the integrand
  have hWc : Continuous (fun t : ℝ => Wk x δ ((c : ℂ) + t * I)) := by
    have : (fun t : ℝ => Wk x δ ((c : ℂ) + t * I)) = fun t => EM.K (x * (1 + δ) ^ 4) c t -
        EM.K (x * (1 + δ) ^ 3) c t - EM.K (x * (1 + δ)) c t + EM.K x c t :=
      funext (fun t => EM.Wk_K x δ c t)
    rw [this]
    exact (((EM.K_cont (by positivity) hc0).sub (EM.K_cont (by positivity) hc0)).sub
      (EM.K_cont (by positivity) hc0)).add (EM.K_cont hx0 hc0)
  have hGc : Continuous (fun t : ℝ => Wk x δ ((c : ℂ) + t * I) *
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)) :=
    hWc.mul hcont
  have hGb : ∀ t : ℝ, ‖Wk x δ ((c : ℂ) + t * I) *
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)‖ ≤
      4 * X ^ c * R * (c ^ 2 + t ^ 2)⁻¹ := by
    intro t
    rw [norm_mul]
    have h1 := EM.norm_Wk_le hx0 hδ hc0 t
    rw [hX] at h1
    calc ‖Wk x δ ((c : ℂ) + t * I)‖ *
          ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)‖
        ≤ 4 * X ^ c / (c ^ 2 + t ^ 2) * R :=
          mul_le_mul h1 (hLSb t) (norm_nonneg _) (by positivity)
      _ = 4 * X ^ c * R * (c ^ 2 + t ^ 2)⁻¹ := by ring
  have hGint : Integrable (fun t : ℝ => Wk x δ ((c : ℂ) + t * I) *
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)) :=
    Integrable.mono' ((EM.int_inv c hc0).1.const_mul (4 * X ^ c * R)) hGc.aestronglyMeasurable
      (Filter.Eventually.of_forall hGb)
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hsplit := integral_add_compl (measurableSet_Ioc (a := -T) (b := T)) hGint
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have key : ((S : ℝ) : ℂ) - ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ in Set.Ioc (-T) T, Wk x δ ((c : ℂ) + t * I) *
        LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ in (Set.Ioc (-T) T)ᶜ, Wk x δ ((c : ℂ) + t * I) *
        LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) := by
    rw [← hsplit] at hfull
    have hS' : ((S : ℝ) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ((∫ t : ℝ in Set.Ioc (-T) T, Wk x δ ((c : ℂ) + t * I) *
          LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)) +
        ∫ t : ℝ in (Set.Ioc (-T) T)ᶜ, Wk x δ ((c : ℂ) + t * I) *
          LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)) := by
      rw [hfull]
      push_cast
      field_simp
    rw [hS']
    ring
  rw [key, norm_mul, Complex.norm_of_nonneg (by positivity)]
  have hBint := (EM.int_inv T hT0).1.const_mul (8 * X ^ c * R)
  have hB : ‖∫ t : ℝ in (Set.Ioc (-T) T)ᶜ, Wk x δ ((c : ℂ) + t * I) *
        LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)‖ ≤
      8 * X ^ c * R * (Real.pi / T) := by
    calc _ ≤ ∫ t : ℝ in (Set.Ioc (-T) T)ᶜ, ‖Wk x δ ((c : ℂ) + t * I) *
          LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ in (Set.Ioc (-T) T)ᶜ, 8 * X ^ c * R * (T ^ 2 + t ^ 2)⁻¹ := by
          refine setIntegral_mono_on hGint.norm.integrableOn hBint.integrableOn
            measurableSet_Ioc.compl (fun t ht => ?_)
          have ht2 : T ^ 2 ≤ t ^ 2 := by
            simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
            rcases ht with h | h <;> nlinarith
          have hi : (c ^ 2 + t ^ 2)⁻¹ ≤ 2 * (T ^ 2 + t ^ 2)⁻¹ := by
            have := inv_anti₀ (by positivity : 0 < (T ^ 2 + t ^ 2) / 2)
              (by nlinarith : (T ^ 2 + t ^ 2) / 2 ≤ c ^ 2 + t ^ 2)
            rwa [inv_div, div_eq_mul_inv] at this
          have hA : 0 ≤ 4 * X ^ c * R := by positivity
          calc _ ≤ 4 * X ^ c * R * (c ^ 2 + t ^ 2)⁻¹ := hGb t
            _ ≤ 4 * X ^ c * R * (2 * (T ^ 2 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hi hA
            _ = 8 * X ^ c * R * (T ^ 2 + t ^ 2)⁻¹ := by ring
      _ ≤ ∫ t : ℝ, 8 * X ^ c * R * (T ^ 2 + t ^ 2)⁻¹ :=
          setIntegral_le_integral hBint (Filter.Eventually.of_forall fun t => by positivity)
      _ = 8 * X ^ c * R * (Real.pi / T) := by
          rw [integral_const_mul, (EM.int_inv T hT0).2]
  have hR' : R ≤ (M / Real.log 2 + 1) * Real.log x := by
    have : M ≤ M / Real.log 2 * Real.log x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left hl2 hM0
    linarith
  have hpi0 : 0 < Real.pi := Real.pi_pos
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ in (Set.Ioc (-T) T)ᶜ, Wk x δ ((c : ℂ) + t * I) *
        LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)‖
      ≤ 1 / (2 * Real.pi) * (8 * X ^ c * R * (Real.pi / T)) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = 4 * X ^ c * R / T := by
        field_simp
        ring
    _ ≤ 4 * (18 * x) * ((M / Real.log 2 + 1) * Real.log x) / T := by
        gcongr
    _ = 72 * (M / Real.log 2 + 1) * x * Real.log x / T := by ring


-- ===== from ER.lean =====


namespace ER

theorem bdry_mem {z : ℂ} {x0 x1 y0 y1 : ℝ} (hz : OnBdry z x0 x1 y0 y1) :
    z ∈ [[x0, x1]] ×ℂ [[y0, y1]] := by
  rw [mem_reProdIm]
  rcases hz with ⟨h1, h | h⟩ | ⟨h1, h | h⟩ <;> simp_all [left_mem_uIcc, right_mem_uIcc]

theorem RI_sum {ι : Type*} (F : Finset ι) (f : ι → ℂ → ℂ) {x0 x1 y0 y1 : ℝ}
    (h : ∀ i ∈ F, RIable (f i) x0 x1 y0 y1) :
    RI (fun z => ∑ i ∈ F, f i z) x0 x1 y0 y1 = ∑ i ∈ F, RI (f i) x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_finsetSum (fun i hi => (h i hi).1),
    intervalIntegral.integral_finsetSum (fun i hi => (h i hi).2.1),
    intervalIntegral.integral_finsetSum (fun i hi => (h i hi).2.2.1),
    intervalIntegral.integral_finsetSum (fun i hi => (h i hi).2.2.2),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]

theorem RIable_add' {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) : RIable (fun z => f z + g z) x0 x1 y0 y1 :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.1.add hg.2.2.1, hf.2.2.2.add hg.2.2.2⟩

theorem contAt_sum {ι : Type*} (F : Finset ι) (f : ι → ℂ → ℂ) {z : ℂ}
    (h : ∀ i ∈ F, ContinuousAt (f i) z) : ContinuousAt (fun w => ∑ i ∈ F, f i w) z :=
  tendsto_finsetSum F h

/-- Zeros in `zbox` lie strictly inside the rectangle. -/
theorem zbox_inside {σ1 c T' : ℝ} (hc : 1 < c)
    (hbd : ∀ z, OnBdry z σ1 c (-T') T' → Z z ≠ 0) {u : ℂ} (hu : u ∈ zbox σ1 T') :
    σ1 < u.re ∧ u.re < c ∧ -T' < u.im ∧ u.im < T' := by
  obtain ⟨hZ, hre, him⟩ := mem_zbox.1 hu
  have hlt := Z_re_lt_one hZ
  have hT : -T' ≤ u.im ∧ u.im ≤ T' := abs_le.1 him
  refine ⟨?_, by linarith, ?_, ?_⟩
  · rcases hre.lt_or_eq with h | h
    · exact h
    · exact absurd hZ (hbd u (Or.inr ⟨mem_uIcc.2 (Or.inl hT), Or.inl h.symm⟩))
  · rcases hT.1.lt_or_eq with h | h
    · exact h
    · exact absurd hZ (hbd u (Or.inl ⟨mem_uIcc.2 (Or.inl ⟨hre, by linarith⟩), Or.inl h.symm⟩))
  · rcases hT.2.lt_or_eq with h | h
    · exact h
    · exact absurd hZ (hbd u (Or.inl ⟨mem_uIcc.2 (Or.inl ⟨hre, by linarith⟩), Or.inr h⟩))

end ER

theorem rect_residue : ∀ (H : ℂ → ℂ) (V : Set ℂ), IsOpen V → ∀ σ1 c T' : ℝ, σ1 < 1 → 1 < c →
    0 < T' → [[σ1, c]] ×ℂ [[-T', T']] ⊆ V → DifferentiableOn ℂ H V →
    (∀ z, OnBdry z σ1 c (-T') T' → Z z ≠ 0) →
    RI (fun s => H s * Lf s) σ1 c (-T') T' =
      2 * Real.pi * I * (H 1 - ∑ ρ ∈ zbox σ1 T', (mult ρ : ℂ) * H ρ) := by
  intro H V hV σ1 c T' hσ1 hc hT hRV hH hbd
  set F := zbox σ1 T' with hF
  obtain ⟨g, hg, hgF, hfac⟩ := factor F Z Z_diff (fun u _ => Z_order_ne_top u)
  have hZ : (fun z => (∏ u ∈ F, (z - u) ^ mult u) * g z) = Z := funext fun s => (hfac s).symm
  -- g ≠ 0 on the closed rectangle
  have hgR : ∀ s ∈ [[σ1, c]] ×ℂ [[-T', T']], g s ≠ 0 := by
    intro s hs hgs
    rw [mem_reProdIm, uIcc_of_le (by linarith : σ1 ≤ c), uIcc_of_le (by linarith : -T' ≤ T')]
      at hs
    have hZs : Z s = 0 := by rw [hfac s, hgs, mul_zero]
    have hsF : s ∈ F := mem_zbox.2 ⟨hZs, hs.1.1, abs_le.2 hs.2⟩
    exact hgF s hsF hgs
  have hdg : Differentiable ℂ (deriv g) := fun z => ((hg.analyticAt z).deriv).differentiableAt
  have hHat : ∀ z ∈ [[σ1, c]] ×ℂ [[-T', T']], DifferentiableAt ℂ H z :=
    fun z hz => hH.differentiableAt (hV.mem_nhds (hRV hz))
  -- boundary facts
  have hneu : ∀ z, OnBdry z σ1 c (-T') T' → ∀ u ∈ F, z ≠ u := by
    intro z hz u hu hzu
    exact hbd z hz (hzu ▸ (mem_zbox.1 hu).1)
  have hne1 : ∀ z, OnBdry z σ1 c (-T') T' → z ≠ 1 := by
    intro z hz hz1
    subst hz1
    rcases hz with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> simp at h <;> linarith
  -- pointwise identity on the boundary
  set G : ℂ → ℂ := fun z => H z / (z - 1) -
    ((∑ u ∈ F, (mult u : ℂ) * (H z / (z - u))) + H z * (deriv g z / g z)) with hG
  have hpt : ∀ z, OnBdry z σ1 c (-T') T' → H z * Lf z = G z := by
    intro z hz
    have hl := logDeriv_factor hg F mult (hneu z hz) (hgR z (ER.bdry_mem hz))
    rw [hZ, logDeriv_apply] at hl
    have hs : ∑ u ∈ F, (mult u : ℂ) * (H z / (z - u)) = H z * ∑ u ∈ F, (mult u : ℂ) / (z - u) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    simp only [hG, Lf]
    rw [hs, neg_div, hl]
    ring
  -- integrability
  have hHc : ∀ z, OnBdry z σ1 c (-T') T' → ContinuousAt H z :=
    fun z hz => (hHat z (ER.bdry_mem hz)).continuousAt
  have hpole : ∀ u : ℂ, (∀ z, OnBdry z σ1 c (-T') T' → z ≠ u) →
      RIable (fun z => H z / (z - u)) σ1 c (-T') T' := fun u hu =>
    RIable_of_bdry fun z hz =>
      (hHc z hz).div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 (hu z hz))
  have hRu : ∀ u ∈ F, RIable (fun z => (mult u : ℂ) * (H z / (z - u))) σ1 c (-T') T' :=
    fun u hu => RIable_of_bdry fun z hz =>
      continuousAt_const.mul ((hHc z hz).div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.2 (hneu z hz u hu)))
  have hRsum : RIable (fun z => ∑ u ∈ F, (mult u : ℂ) * (H z / (z - u))) σ1 c (-T') T' :=
    RIable_of_bdry fun z hz => ER.contAt_sum F _ fun u hu =>
      continuousAt_const.mul ((hHc z hz).div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.2 (hneu z hz u hu)))
  have hRg : RIable (fun z => H z * (deriv g z / g z)) σ1 c (-T') T' :=
    RIable_of_bdry fun z hz => (hHc z hz).mul ((hdg z).continuousAt.div
      (hg z).continuousAt (hgR z (ER.bdry_mem hz)))
  -- holomorphic part integrates to zero
  have hzero : RI (fun z => H z * (deriv g z / g z)) σ1 c (-T') T' = 0 := by
    apply RI_eq_zero
    intro z hz
    exact ((hHat z hz).mul ((hdg z).div (hg z) (hgR z hz))).differentiableWithinAt
  -- residues
  have h1 : RI (fun z => H z / (z - 1)) σ1 c (-T') T' = 2 * Real.pi * I * H 1 :=
    RI_pole_gen (by simpa using hσ1) (by simpa using hc) (by simpa using hT)
      (by simpa using hT) hV hRV hH
  have hu : ∀ u ∈ F, RI (fun z => (mult u : ℂ) * (H z / (z - u))) σ1 c (-T') T' =
      (mult u : ℂ) * (2 * Real.pi * I * H u) := by
    intro u huF
    obtain ⟨a1, a2, a3, a4⟩ := ER.zbox_inside hc hbd huF
    rw [RI_const_mul, RI_pole_gen a1 a2 a3 a4 hV hRV hH]
  rw [RI_congr_bdry hpt, hG, RI_sub (hpole 1 hne1) (ER.RIable_add' hRsum hRg), RI_add hRsum hRg,
    ER.RI_sum F _ hRu, Finset.sum_congr rfl hu, h1, hzero, add_zero, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun u _ => by ring



-- ===== from HD1.lean =====


namespace HD1

open ArithmeticFunction

end HD1

namespace HD1

open ArithmeticFunction

end HD1

namespace HD1

open ArithmeticFunction

end HD1

namespace HD1

open ArithmeticFunction

end HD1

namespace HD1

open ArithmeticFunction

end HD1

namespace HD1

open ArithmeticFunction

end HD1

namespace HD1

end HD1

-- ===== from HD2.lean =====


namespace HD2

end HD2


-- ===== from EB.lean =====


namespace EB

/-! ### Avoidance (pigeonhole) -/

theorem avoid (S : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ y, a ≤ y ∧ y ≤ b ∧ ∀ s ∈ S, (b - a) / (2 * ((S.card : ℝ) + 1)) ≤ |y - s| := by
  set n := S.card with hn
  set d := (b - a) / (2 * ((n : ℝ) + 1)) with hd
  have hn0 : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hd0 : 0 < d := div_pos (by linarith) hn0
  have hdn : 2 * ((n : ℝ) + 1) * d = b - a := by rw [hd]; field_simp
  let y : ℕ → ℝ := fun j => a + (2 * (j : ℝ) + 1) * d
  set B := (Finset.range (n + 1)).filter (fun j => ∃ s ∈ S, |y j - s| < d) with hB
  have hBsub : B ⊆ S.biUnion (fun s => (Finset.range (n + 1)).filter (fun j => |y j - s| < d)) := by
    intro j hj
    rw [hB, Finset.mem_filter] at hj
    obtain ⟨hj, s, hs, hjs⟩ := hj
    exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨hj, hjs⟩⟩
  have hcard1 : ∀ s ∈ S,
      ((Finset.range (n + 1)).filter (fun j => |y j - s| < d)).card ≤ 1 := by
    intro s _
    apply Finset.card_le_one.2
    intro i hi j hj
    rw [Finset.mem_filter] at hi hj
    have h1 := hi.2
    have h2 := hj.2
    have h3 : |y i - y j| < 2 * d := by
      calc |y i - y j| = |(y i - s) - (y j - s)| := by ring_nf
        _ ≤ |y i - s| + |y j - s| := abs_sub _ _
        _ < 2 * d := by linarith
    have hyij : y i - y j = 2 * d * ((i : ℝ) - j) := by simp only [y]; ring
    rw [hyij, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * d)] at h3
    by_contra hne
    have hz : ((i : ℤ) - j) ≠ 0 := by omega
    have h4 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      have := Int.one_le_abs hz
      exact_mod_cast this
    nlinarith
  have hBcard : B.card ≤ n := by
    calc B.card ≤ (S.biUnion (fun s => (Finset.range (n + 1)).filter
          (fun j => |y j - s| < d))).card := Finset.card_le_card hBsub
      _ ≤ ∑ s ∈ S, ((Finset.range (n + 1)).filter (fun j => |y j - s| < d)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ s ∈ S, 1 := Finset.sum_le_sum hcard1
      _ = n := by simp [hn]
  have hlt : B.card < (Finset.range (n + 1)).card := by rw [Finset.card_range]; omega
  obtain ⟨j, hj, hjB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hjn : (j : ℝ) ≤ n := by
    have := Finset.mem_range.1 hj
    exact_mod_cast Nat.lt_succ_iff.1 this
  refine ⟨y j, ?_, ?_, ?_⟩
  · simp only [y]; have : (0 : ℝ) ≤ (2 * (j : ℝ) + 1) * d := by positivity
    linarith
  · simp only [y]
    have : (2 * (j : ℝ) + 1) * d ≤ 2 * ((n : ℝ) + 1) * d := by
      apply mul_le_mul_of_nonneg_right _ hd0.le; linarith
    linarith
  · intro s hs
    by_contra hlt'
    push Not at hlt'
    exact hjB (Finset.mem_filter.2 ⟨hj, s, hs, hlt'⟩)

/-! ### Counting -/

/-- Zeros with `Re ≥ 7/10` and `T - 1 ≤ |Im| ≤ T + 2`. -/
def G (T : ℝ) : Finset ℂ := (zbox (7 / 10) (T + 2)).filter (fun u => T - 1 ≤ |u.im|)

/-! ### Pointwise bounds for `Z'/Z` and `Lf` -/

theorem Lf_norm_le (s : ℂ) : ‖Lf s‖ ≤ ‖deriv Z s / Z s‖ + 1 / ‖s - 1‖ := by
  unfold Lf
  calc ‖-deriv Z s / Z s + 1 / (s - 1)‖ ≤ ‖-deriv Z s / Z s‖ + ‖1 / (s - 1)‖ := norm_add_le _ _
    _ = ‖deriv Z s / Z s‖ + 1 / ‖s - 1‖ := by rw [neg_div, norm_neg, one_div, one_div, norm_inv]

/-! ### Bounds for the Mellin weight `Wk` -/

theorem norm4 (a b c d : ℂ) : ‖a - b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have h1 := norm_add_le (a - b - c) d
  have h2 := norm_sub_le (a - b) c
  have h3 := norm_sub_le a b
  linarith

theorem Wk_norm_le {x δ : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖Wk x δ s‖ ≤ 4 * (x * (1 + δ) ^ 4) ^ s.re / ‖s‖ ^ 2 := by
  have h1 : (1 : ℝ) ≤ 1 + δ := by linarith
  have p4 : 1 ≤ (1 + δ) ^ 4 := one_le_pow₀ h1
  have e0 : x ≤ x * (1 + δ) ^ 4 := le_mul_of_one_le_right hx.le p4
  have e1 : x * (1 + δ) ≤ x * (1 + δ) ^ 4 := by
    apply mul_le_mul_of_nonneg_left _ hx.le
    calc 1 + δ = (1 + δ) ^ 1 := (pow_one _).symm
      _ ≤ (1 + δ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have e3 : x * (1 + δ) ^ 3 ≤ x * (1 + δ) ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by norm_num)) hx.le
  have key : ∀ r : ℝ, 0 < r → r ≤ x * (1 + δ) ^ 4 →
      ‖((r : ℝ) : ℂ) ^ s‖ ≤ (x * (1 + δ) ^ 4) ^ s.re := by
    intro r hr hle
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hr]
    exact Real.rpow_le_rpow hr.le hle hs
  have hpos1 : 0 < x * (1 + δ) := by positivity
  have hpos3 : 0 < x * (1 + δ) ^ 3 := by positivity
  have hpos4 : 0 < x * (1 + δ) ^ 4 := by positivity
  unfold Wk
  rw [norm_div, norm_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have k4 := key _ hpos4 le_rfl
  have k3 := key _ hpos3 e3
  have k1 := key _ hpos1 e1
  have k0 := key _ hx e0
  linarith [norm4 (((x * (1 + δ) ^ 4 : ℝ) : ℂ) ^ s) (((x * (1 + δ) ^ 3 : ℝ) : ℂ) ^ s)
    (((x * (1 + δ) : ℝ) : ℂ) ^ s) (((x : ℝ) : ℂ) ^ s)]

/-! ### Edge integrals -/

/-! ### Residue bookkeeping -/

end EB

end OMAHoheisel
end

end

section

/-!
# `PieceEFw` from `PieceLeftLine` (proved, LeftLine.lean) and `PieceLocal`

Appended after H2All, Split, NT, EFw, LeftLine, E32Core. The contour argument follows
`explicit_ineq` of proofs/Erdos32.erdos_32.variants.log_squared.lean (shift to `Re s = −1`).
-/

open Filter Real Finset Complex Topology

namespace OMA.E1095.H2

lemma Wk_eq_core : OMAHoheisel.Wk = Wk := rfl
lemma gw_eq_core : OMAHoheisel.gw = gw := rfl

lemma Lf_eq_neg {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    OMAHoheisel.Lf s = -(deriv riemannZeta s / riemannZeta s) := by
  have h1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  unfold OMAHoheisel.Lf
  rw [OMAHoheisel.deriv_Z hs, OMAHoheisel.Z_eq hs]
  field_simp
  ring

lemma Zf_eq_toFinset (R : ℝ) : Zf R = (zeroSet_finite R).toFinset := by
  unfold Zf; rw [dif_pos (zeroSet_finite R)]

lemma mem_Zf_iff {R : ℝ} {ρ : ℂ} : ρ ∈ Zf R ↔ ρ ∈ zeroSet R := by
  rw [Zf_eq_toFinset, Set.Finite.mem_toFinset]

/-- Nontrivial zeros are exactly the zeros of `Z = (s−1)ζ` with `Re ≥ −1`. -/
lemma mem_zbox_iff {R : ℝ} {ρ : ℂ} : ρ ∈ OMAHoheisel.zbox (-1) R ↔ ρ ∈ Zf R := by
  rw [OMAHoheisel.mem_zbox, mem_Zf_iff, OMAHoheisel.Z_zero_iff]
  constructor
  · rintro ⟨⟨h1, hz⟩, hre, him⟩
    have hlt : ρ.re < 1 := OMAHoheisel.Z_re_lt_one (OMAHoheisel.Z_zero_iff.mpr ⟨h1, hz⟩)
    have hpos : 0 < ρ.re := by
      by_contra h; push_neg at h; exact zeta_ne_zero_left hre h hz
    exact ⟨hz, hpos, hlt, him⟩
  · rintro ⟨hz, h0, h1, him⟩
    refine ⟨⟨fun h => ?_, hz⟩, by linarith, him⟩
    rw [h] at h1; simp at h1

lemma mult_eq_zmult {ρ : ℂ} (hρ : ρ ≠ 1) : OMAHoheisel.mult ρ = zmult ρ := by
  unfold OMAHoheisel.mult zmult analyticOrderNatAt
  congr 1
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hmem : ({1}ᶜ : Set ℂ) ∈ 𝓝 ρ := hopen.mem_nhds hρ
  have hev : OMAHoheisel.Z =ᶠ[𝓝 ρ] (fun s => s - 1) * riemannZeta := by
    filter_upwards [hmem] with s hs
    exact OMAHoheisel.Z_eq hs
  have hζ : AnalyticAt ℂ riemannZeta ρ := by
    have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
      fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
    exact hd.analyticAt hmem
  have hl : AnalyticAt ℂ (fun s : ℂ => s - 1) ρ := by fun_prop
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hl hζ]
  have h0 : analyticOrderAt (fun s : ℂ => s - 1) ρ = 0 :=
    hl.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hρ)
  rw [h0, zero_add]

/-- Sums over `zbox (−1) R` with `mult` equal sums over `Zf R` with `zmult`. -/
lemma sum_zbox_eq {R : ℝ} (f : ℂ → ℂ) :
    ∑ ρ ∈ OMAHoheisel.zbox (-1) R, (OMAHoheisel.mult ρ : ℂ) * f ρ =
      ∑ ρ ∈ Zf R, (zmult ρ : ℂ) * f ρ := by
  have hset : OMAHoheisel.zbox (-1) R = Zf R := by
    ext ρ; exact mem_zbox_iff
  rw [hset]
  apply sum_congr rfl
  intro ρ hρ
  obtain ⟨_, _, h1, _⟩ := mem_zeroSet_of_mem_Zf hρ
  have hne : ρ ≠ 1 := by intro h; rw [h] at h1; simp at h1
  rw [mult_eq_zmult hne]

lemma one_le_zmult {ρ : ℂ} {R : ℝ} (hρ : ρ ∈ Zf R) : 1 ≤ zmult ρ := by
  obtain ⟨hz, h0, h1, _⟩ := mem_zeroSet_of_mem_Zf hρ
  exact Zeta23.ZetaSeam.one_le_mult_holds ρ ⟨hz, h0, h1⟩

/-- Local zero count: zeros with `|γ − τ| ≤ 1`. -/
lemma local_count : ∃ A : ℝ, 0 ≤ A ∧ ∀ R τ : ℝ,
    ∑ ρ ∈ (Zf R).filter (fun ρ => |ρ.im - τ| ≤ 1), (zmult ρ : ℝ) ≤
      A * Real.log (|τ| + 6) := by
  obtain ⟨A, hA1, hA⟩ := Zeta23.RvM.zeta_local_zero_count
  refine ⟨4 * A, by linarith, fun R τ => ?_⟩
  set N : ℤ := ⌈τ⌉ with hN
  have hmaps : ∀ ρ ∈ (Zf R).filter (fun ρ => |ρ.im - τ| ≤ 1),
      ⌈ρ.im⌉ - 1 ∈ Finset.Icc (N - 3) N := by
    intro ρ hρ
    obtain ⟨_, h⟩ := mem_filter.mp hρ
    obtain ⟨hl, hu⟩ := abs_le.mp h
    rw [Finset.mem_Icc]
    constructor
    · have : ⌈τ⌉ - 2 ≤ ⌈ρ.im⌉ := by
        have h2 : τ - 1 ≤ ρ.im := by linarith
        have := Int.ceil_le_ceil h2
        have e : ⌈τ - 1⌉ = ⌈τ⌉ - 1 := by
          exact Int.ceil_sub_one τ
        omega
      omega
    · have : ⌈ρ.im⌉ ≤ ⌈τ⌉ + 1 := by
        have h2 : ρ.im ≤ τ + 1 := by linarith
        have := Int.ceil_le_ceil h2
        have e : ⌈τ + 1⌉ = ⌈τ⌉ + 1 := by
          exact Int.ceil_add_one τ
        omega
      omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hb : ∀ k ∈ Finset.Icc (N - 3) N,
      ∑ ρ ∈ ((Zf R).filter (fun ρ => |ρ.im - τ| ≤ 1)).filter (fun ρ => ⌈ρ.im⌉ - 1 = k),
        (zmult ρ : ℝ) ≤ A * Real.log (|τ| + 6) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hsub : ((Zf R).filter (fun ρ => |ρ.im - τ| ≤ 1)).filter (fun ρ => ⌈ρ.im⌉ - 1 = k) ⊆
        (Zf R).filter (fun ρ => ⌈ρ.im⌉ - 1 = k) := by
      intro ρ hρ
      simp only [mem_filter] at hρ ⊢
      exact ⟨hρ.1.1, hρ.2⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    refine (fiber_le R k).trans ((hA k).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply Real.log_le_log (by positivity)
    have h1 : ((N : ℝ)) - 3 ≤ k := by exact_mod_cast hk.1
    have h2 : (k : ℝ) ≤ N := by exact_mod_cast hk.2
    have h3 : (N : ℝ) < τ + 1 := Int.ceil_lt_add_one τ
    have h4 : τ ≤ N := Int.le_ceil τ
    have : |(k : ℝ)| ≤ |τ| + 3 := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le τ, le_abs_self τ]
    linarith
  refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
  rw [Int.card_Icc, nsmul_eq_mul]
  have hc : (((N + 1 - (N - 3)).toNat : ℕ) : ℝ) = 4 := by
    rw [show N + 1 - (N - 3) = 4 by ring]; rfl
  rw [hc]
  have : 0 ≤ Real.log (|τ| + 6) := Real.log_nonneg (by linarith [abs_nonneg τ])
  nlinarith

/-- `Wk` with its removable singularity at 0 filled in. -/
noncomputable def Hk (x δ : ℝ) (s : ℂ) : ℂ :=
  dslope (fun s : ℂ => ((((1 + δ) ^ 3 : ℝ)) : ℂ) ^ s) 0 s *
    dslope (fun s : ℂ => (((x * (1 + δ) : ℝ)) : ℂ) ^ s - ((x : ℝ) : ℂ) ^ s) 0 s

lemma Hk_eq {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) {s : ℂ} (hs : s ≠ 0) : Hk x δ s = Wk x δ s := by
  unfold Hk
  rw [dslope_of_ne _ hs, dslope_of_ne _ hs, slope_def_field, slope_def_field, Wk_factor hx hδ]
  simp only [Complex.cpow_zero, sub_zero, sub_self]
  field_simp

lemma Hk_diff {x δ : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) : Differentiable ℂ (Hk x δ) := by
  have hc : ∀ r : ℝ, 0 < r → Differentiable ℂ (fun s : ℂ => ((r : ℝ) : ℂ) ^ s) :=
    fun r hr s => differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hr.ne'))
  have h1 : Differentiable ℂ (dslope (fun s : ℂ => ((((1 + δ) ^ 3 : ℝ)) : ℂ) ^ s) 0) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
      (hc _ (by positivity)).differentiableOn
  have h2 : Differentiable ℂ
      (dslope (fun s : ℂ => (((x * (1 + δ) : ℝ)) : ℂ) ^ s - ((x : ℝ) : ℂ) ^ s) 0) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
      ((hc _ (by positivity)).sub (hc _ hx)).differentiableOn
  exact h1.mul h2

/-- `‖Wk(s)‖ ≤ 4M/‖s‖²` when `r^{Re s} ≤ M` on `[x, x(1+δ)^4]`. -/
lemma Wk_norm_gen {x δ M : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) {s : ℂ}
    (hM : ∀ r : ℝ, x ≤ r → r ≤ x * (1 + δ) ^ 4 → r ^ s.re ≤ M) :
    ‖Wk x δ s‖ ≤ 4 * M / ‖s‖ ^ 2 := by
  have h1 : (1 : ℝ) ≤ 1 + δ := by linarith
  have p1 : 1 + δ ≤ (1 + δ) ^ 4 := by
    calc 1 + δ = (1 + δ) ^ 1 := (pow_one _).symm
      _ ≤ (1 + δ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have p3 : (1 + δ) ^ 3 ≤ (1 + δ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have q1 : x ≤ x * (1 + δ) := le_mul_of_one_le_right hx.le h1
  have q3 : x ≤ x * (1 + δ) ^ 3 := le_mul_of_one_le_right hx.le (one_le_pow₀ h1)
  have q4 : x ≤ x * (1 + δ) ^ 4 := le_mul_of_one_le_right hx.le (one_le_pow₀ h1)
  have key : ∀ r : ℝ, x ≤ r → r ≤ x * (1 + δ) ^ 4 → ‖((r : ℝ) : ℂ) ^ s‖ ≤ M := by
    intro r h1 h2
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact hM r h1 h2
  unfold Wk
  rw [norm_div, norm_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have k4 := key _ q4 le_rfl
  have k3 := key _ q3 (mul_le_mul_of_nonneg_left p3 hx.le)
  have k1 := key _ q1 (mul_le_mul_of_nonneg_left p1 hx.le)
  have k0 := key _ le_rfl q4
  linarith [OMAHoheisel.EB.norm4 (((x * (1 + δ) ^ 4 : ℝ) : ℂ) ^ s) (((x * (1 + δ) ^ 3 : ℝ) : ℂ) ^ s)
    (((x * (1 + δ) : ℝ) : ℂ) ^ s) (((x : ℝ) : ℂ) ^ s)]

/-- `r^σ ≤ 16x` for `x ≤ r ≤ 2x`, `σ ≤ 1 + 1/log x`, `x ≥ 2`. -/
lemma rpow_le_16x {x r σ : ℝ} (hx : 2 ≤ x) (h1 : x ≤ r) (h2 : r ≤ 2 * x)
    (hσ : σ ≤ 1 + 1 / Real.log x) : r ^ σ ≤ 16 * x := by
  have hx0 : 0 < x := by linarith
  have hr1 : 1 ≤ r := by linarith
  rcases le_or_gt σ 0 with h0 | h0
  · have := Real.rpow_le_one_of_one_le_of_nonpos hr1 h0
    linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hexp : Real.exp 2 ≤ 8 := by
    have he := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith [Real.exp_pos 1]
  have hpow : (x ^ 2) ^ (1 / Real.log x) = Real.exp 2 := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
    congr 1
    push_cast
    field_simp
  calc r ^ σ ≤ (2 * x) ^ σ := Real.rpow_le_rpow (by linarith) h2 h0.le
    _ ≤ (2 * x) ^ (1 + 1 / Real.log x) := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ
    _ = (2 * x) * (2 * x) ^ (1 / Real.log x) := by
        rw [Real.rpow_add (by linarith), Real.rpow_one]
    _ ≤ (2 * x) * (x ^ 2) ^ (1 / Real.log x) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact Real.rpow_le_rpow (by linarith) (by nlinarith) (by positivity)
    _ = (2 * x) * Real.exp 2 := by rw [hpow]
    _ ≤ 16 * x := by nlinarith

lemma x4_le {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 10) : x * (1 + δ) ^ 4 ≤ 2 * x := by
  have h : (1 + δ) ^ 4 ≤ (11 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have := mul_le_mul_of_nonneg_left h hx
  nlinarith

/-- Kernel bound on the strip `−1 ≤ σ ≤ c`. -/
lemma Wk_strip {x δ : ℝ} (hx : 2 ≤ x) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 10) {s : ℂ}
    (hs : s.re ≤ 1 + 1 / Real.log x) : ‖Wk x δ s‖ ≤ 4 * (16 * x) / ‖s‖ ^ 2 :=
  Wk_norm_gen (by linarith) hδ (fun r h1 h2 =>
    rpow_le_16x hx h1 (h2.trans (x4_le (by linarith) hδ hδ')) hs)

/-- Kernel bound on `Re s = −1`. -/
lemma Wk_left {x δ : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) {s : ℂ} (hs : s.re = -1) :
    ‖Wk x δ s‖ ≤ 4 * x ^ (-1 : ℝ) / ‖s‖ ^ 2 :=
  Wk_norm_gen hx hδ (fun r h1 _ => by
    rw [hs]; exact Real.rpow_le_rpow_of_nonpos hx h1 (by norm_num))

/-- `Lf = −ζ′/ζ` on a horizontal segment avoiding the zeros' ordinates by `d`. -/
lemma Lf_horiz_bd {C : ℝ}
    (hLoc : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| → riemannZeta s ≠ 0 →
      ∃ (F : Finset ℂ) (w : ℂ → ℕ), F ⊆ (Zf (|s.im| + 1)).filter (fun ρ => |ρ.im - s.im| ≤ 1) ∧
        (∑ ρ ∈ F, (w ρ : ℝ)) ≤ C * Real.log (|s.im| + 3) ∧
        ‖deriv riemannZeta s / riemannZeta s - ∑ ρ ∈ F, (w ρ : ℂ) / (s - ρ)‖ ≤ C * (|s.im| + 3))
    {τ d : ℝ} (hτ : 2 ≤ |τ|) (hd : 0 < d)
    (hav : ∀ ρ ∈ (Zf (|τ| + 1)).filter (fun ρ => |ρ.im - τ| ≤ 1), d ≤ |τ - ρ.im|)
    {σ : ℝ} (h1 : -1 ≤ σ) (h2 : σ ≤ 2) :
    riemannZeta ((σ : ℂ) + τ * I) ≠ 0 ∧
      ‖OMAHoheisel.Lf ((σ : ℂ) + τ * I)‖ ≤ C * (|τ| + 3) + C * Real.log (|τ| + 3) / d := by
  set s : ℂ := (σ : ℂ) + τ * I with hsdef
  have hre : s.re = σ := by simp [hsdef]
  have him : s.im = τ := by simp [hsdef]
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg Complex.im h; rw [him] at this; simp at this
    rw [this] at hτ; simp at hτ; linarith
  have hz : riemannZeta s ≠ 0 := by
    intro hz
    rcases le_or_gt σ 0 with h | h
    · exact zeta_ne_zero_left (by rw [hre]; exact h1) (by rw [hre]; exact h) hz
    rcases le_or_gt 1 σ with h' | h'
    · exact riemannZeta_ne_zero_of_one_le_re (by rw [hre]; exact h') hz
    have hmem : s ∈ (Zf (|τ| + 1)).filter (fun ρ => |ρ.im - τ| ≤ 1) := by
      refine mem_filter.mpr ⟨mem_Zf_iff.mpr ⟨hz, by rw [hre]; exact h, by rw [hre]; exact h',
        by rw [him]; linarith⟩, by rw [him]; simp⟩
    have := hav s hmem
    rw [him, sub_self, abs_zero] at this; linarith
  refine ⟨hz, ?_⟩
  rw [Lf_eq_neg hs1 hz, norm_neg]
  obtain ⟨F, w, hF, hw, hl⟩ :=
    hLoc s (by rw [hre]; exact h1) (by rw [hre]; exact h2) (by rw [him]; exact hτ) hz
  rw [him] at hF hw hl
  have hsum : ‖∑ ρ ∈ F, (w ρ : ℂ) / (s - ρ)‖ ≤ C * Real.log (|τ| + 3) / d := by
    calc _ ≤ ∑ ρ ∈ F, ‖(w ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ F, (w ρ : ℝ) / d := by
          apply sum_le_sum; intro ρ hρ
          rw [norm_div, Complex.norm_natCast]
          have hdρ := hav ρ (hF hρ)
          have hle : d ≤ ‖s - ρ‖ := by
            refine hdρ.trans ?_
            have := Complex.abs_im_le_norm (s - ρ)
            rw [Complex.sub_im, him] at this
            exact this
          exact div_le_div_of_nonneg_left (by positivity) hd hle
      _ = (∑ ρ ∈ F, (w ρ : ℝ)) / d := by rw [sum_div]
      _ ≤ C * Real.log (|τ| + 3) / d := div_le_div_of_nonneg_right hw hd.le
  calc ‖deriv riemannZeta s / riemannZeta s‖
      ≤ ‖deriv riemannZeta s / riemannZeta s - ∑ ρ ∈ F, (w ρ : ℂ) / (s - ρ)‖ +
        ‖∑ ρ ∈ F, (w ρ : ℂ) / (s - ρ)‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := add_le_add hl hsum

/-- Left edge `Re s = −1`. -/
lemma left_int2 {x δ T' K : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) (hT' : 0 ≤ T') (hK : 0 ≤ K)
    (hL : ∀ y : ℝ, |y| ≤ T' → ‖OMAHoheisel.Lf (((-1 : ℝ) : ℂ) + y * I)‖ ≤ K) :
    ‖∫ y : ℝ in (-T')..T', Hk x δ (((-1 : ℝ) : ℂ) + y * I) *
        OMAHoheisel.Lf (((-1 : ℝ) : ℂ) + y * I)‖ ≤ 4 * Real.pi * x ^ (-1 : ℝ) * K := by
  set Q := 4 * x ^ (-1 : ℝ) * K with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hpt : ∀ y : ℝ, |y| ≤ T' →
      ‖Hk x δ (((-1 : ℝ) : ℂ) + y * I) * OMAHoheisel.Lf (((-1 : ℝ) : ℂ) + y * I)‖ ≤
        Q * (1 / (y ^ 2 + 1 ^ 2)) := by
    intro y hy
    have hre : (((-1 : ℝ) : ℂ) + y * I).re = -1 := by simp
    have hne : ((-1 : ℝ) : ℂ) + y * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; rw [hre] at this; simp at this
    have hn : ‖((-1 : ℝ) : ℂ) + y * I‖ ^ 2 = y ^ 2 + 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [norm_mul, Hk_eq hx.le hδ hne]
    have hW := Wk_left hx hδ hre
    rw [hn] at hW
    have hpos : 0 < y ^ 2 + 1 ^ 2 := by positivity
    calc ‖Wk x δ (((-1 : ℝ) : ℂ) + y * I)‖ * ‖OMAHoheisel.Lf (((-1 : ℝ) : ℂ) + y * I)‖
        ≤ (4 * x ^ (-1 : ℝ) / (y ^ 2 + 1 ^ 2)) * K :=
          mul_le_mul hW (hL y hy) (norm_nonneg _) (by positivity)
      _ = Q * (1 / (y ^ 2 + 1 ^ 2)) := by rw [hQ]; field_simp
  have hint : ∫ y : ℝ in (-T')..T', Q * (1 / (y ^ 2 + 1 ^ 2)) = Q * (2 * Real.arctan (T' / 1)) := by
    rw [intervalIntegral.integral_const_mul, OMAHoheisel.integral_b_div_sq_add_sq one_pos]
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (g := fun y : ℝ => Q * (1 / (y ^ 2 + 1 ^ 2))) (by linarith : -T' ≤ T')
    (Filter.Eventually.of_forall (fun y hy => hpt y (by rw [abs_le]; exact ⟨hy.1.le, hy.2⟩)))
    (by
      apply Continuous.intervalIntegrable
      apply Continuous.mul continuous_const
      apply Continuous.div continuous_const (by fun_prop)
      intro y; positivity)
  beta_reduce at hle
  rw [hint] at hle
  have harc := Real.arctan_lt_pi_div_two (T' / 1)
  calc _ ≤ Q * (2 * Real.arctan (T' / 1)) := hle
    _ ≤ Q * Real.pi := by apply mul_le_mul_of_nonneg_left _ hQ0; linarith
    _ = 4 * Real.pi * x ^ (-1 : ℝ) * K := by rw [hQ]; ring

/-- Horizontal edges. -/
lemma horiz_int2 {x δ τ T Lh : ℝ} (hx : 2 ≤ x) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 10) (hT : 1 ≤ T)
    (hτ : T ≤ |τ|) (hL : 0 ≤ Lh)
    (hLf : ∀ σ : ℝ, -1 ≤ σ → σ ≤ 1 + 1 / Real.log x → ‖OMAHoheisel.Lf (σ + τ * I)‖ ≤ Lh) :
    ‖∫ σ : ℝ in (-1 : ℝ)..(1 + 1 / Real.log x), Hk x δ (σ + τ * I) * OMAHoheisel.Lf (σ + τ * I)‖ ≤
      4 * (64 * x * Lh / T ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hl2 : 1 / 2 < Real.log x := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    linarith
  have hinv : 1 / Real.log x ≤ 2 := by
    rw [div_le_iff₀ hlog]; linarith
  have hinv0 : 0 < 1 / Real.log x := by positivity
  have hc1 : (-1 : ℝ) ≤ 1 + 1 / Real.log x := by linarith
  have hT0 : 0 < T := by linarith
  have hpt : ∀ σ ∈ Set.uIoc (-1 : ℝ) (1 + 1 / Real.log x),
      ‖Hk x δ (σ + τ * I) * OMAHoheisel.Lf (σ + τ * I)‖ ≤ 64 * x * Lh / T ^ 2 := by
    intro σ hσ
    rw [Set.uIoc_of_le hc1] at hσ
    have hre : ((σ : ℂ) + τ * I).re = σ := by simp
    have him : ((σ : ℂ) + τ * I).im = τ := by simp
    have hne : (σ : ℂ) + τ * I ≠ 0 := by
      intro h; have := congrArg Complex.im h; rw [him] at this; simp at this
      rw [this] at hτ; simp at hτ; linarith
    have hn : T ^ 2 ≤ ‖(σ : ℂ) + τ * I‖ ^ 2 := by
      have := Complex.abs_im_le_norm ((σ : ℂ) + τ * I)
      rw [him] at this
      exact pow_le_pow_left₀ hT0.le (hτ.trans this) 2
    have hW := Wk_strip hx hδ hδ' (s := σ + τ * I) (by rw [hre]; exact hσ.2)
    rw [norm_mul, Hk_eq hx0.le hδ hne]
    calc ‖Wk x δ (σ + τ * I)‖ * ‖OMAHoheisel.Lf (σ + τ * I)‖ ≤ (64 * x / T ^ 2) * Lh := by
          apply mul_le_mul _ (hLf σ hσ.1.le hσ.2) (norm_nonneg _) (by positivity)
          calc _ ≤ 4 * (16 * x) / ‖(σ : ℂ) + τ * I‖ ^ 2 := hW
            _ ≤ 4 * (16 * x) / T ^ 2 := by gcongr
            _ = 64 * x / T ^ 2 := by ring
      _ = _ := by ring
  have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have habs : |1 + 1 / Real.log x - (-1)| ≤ 4 := by rw [abs_le]; constructor <;> linarith
  calc _ ≤ 64 * x * Lh / T ^ 2 * |1 + 1 / Real.log x - (-1)| := this
    _ ≤ 64 * x * Lh / T ^ 2 * 4 := mul_le_mul_of_nonneg_left habs (by positivity)
    _ = _ := by ring

-- copied from proofs/Erdos32.erdos_32.variants.log_squared.lean (`Wk_one`)
theorem Wk_one (x δ : ℝ) : Wk x δ 1 = ((δ * x * ((1 + δ) ^ 3 - 1) : ℝ) : ℂ) := by
  unfold Wk
  simp only [Complex.cpow_one, one_pow, div_one]
  push_cast
  ring

/-- `‖Lf‖` is bounded on `Re s ≥ 2`. -/
lemma Lf_ge2 : ∃ B : ℝ, 0 ≤ B ∧ ∀ σ τ : ℝ, 2 ≤ σ → ‖OMAHoheisel.Lf ((σ : ℂ) + τ * I)‖ ≤ B := by
  set g := fun n : ℕ => ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 : ℂ) n‖
  have hg : Summable g := summable_norm_iff.mpr
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num))
  refine ⟨∑' n, g n, tsum_nonneg (fun _ => norm_nonneg _), fun σ τ hσ => ?_⟩
  rw [OMAHoheisel.Lf_eq_LSeries (by simp; linarith)]
  refine (OMAHoheisel.EM.LS_bound (by linarith) τ).trans ?_
  have hle : ∀ n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n‖ ≤
      g n := by
    intro n
    simp only [g]
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    split_ifs with hn
    · exact le_rfl
    · apply div_le_div_of_nonneg_left (norm_nonneg _)
      · apply Real.rpow_pos_of_pos; exact_mod_cast Nat.pos_of_ne_zero hn
      · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        simp only [Complex.ofReal_re]
        have : ((2 : ℂ)).re = 2 := by norm_num
        rw [this]
        exact Real.rpow_le_rpow_of_exponent_le h1 hσ
  have hs : Summable (fun n =>
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hg
  exact hs.tsum_le_tsum hle hg

lemma card_le_sum_zmult {R : ℝ} {F : Finset ℂ} (hF : F ⊆ Zf R) :
    (F.card : ℝ) ≤ ∑ ρ ∈ F, (zmult ρ : ℝ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  apply sum_le_sum; intro ρ hρ
  have := one_le_zmult (hF hρ)
  push_cast; exact_mod_cast this

/-- Two-window count. -/
lemma count_two {A R : ℝ} (hA : ∀ R τ : ℝ, ∑ ρ ∈ (Zf R).filter (fun ρ => |ρ.im - τ| ≤ 1),
      (zmult ρ : ℝ) ≤ A * Real.log (|τ| + 6))
    {F : Finset ℂ} (hF : F ⊆ Zf R) (τ1 τ2 : ℝ)
    (hw : ∀ ρ ∈ F, |ρ.im - τ1| ≤ 1 ∨ |ρ.im - τ2| ≤ 1) :
    ∑ ρ ∈ F, (zmult ρ : ℝ) ≤ A * Real.log (|τ1| + 6) + A * Real.log (|τ2| + 6) := by
  set F1 := (Zf R).filter (fun ρ => |ρ.im - τ1| ≤ 1)
  set F2 := (Zf R).filter (fun ρ => |ρ.im - τ2| ≤ 1)
  have hsub : F ⊆ F1 ∪ F2 := by
    intro ρ hρ
    rcases hw ρ hρ with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hF hρ, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hF hρ, h⟩)
  have h1 := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    (f := fun ρ => (zmult ρ : ℝ))
  have h2 := sum_union_inter (s₁ := F1) (s₂ := F2) (f := fun ρ => (zmult ρ : ℝ))
  have h3 : 0 ≤ ∑ ρ ∈ F1 ∩ F2, (zmult ρ : ℝ) := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  linarith [hA R τ1, hA R τ2]

lemma Zf_mono {R R' : ℝ} (h : R ≤ R') : Zf R ⊆ Zf R' := by
  intro ρ hρ
  rw [mem_Zf_iff] at hρ ⊢
  obtain ⟨a, b, c, d⟩ := hρ
  exact ⟨a, b, c, d.trans h⟩

/-- Contour identity (adapted from `explicit_ineq`, proofs/Erdos32.erdos_32.variants.log_squared.lean,
with the left edge moved to `Re s = −1` and the patched kernel `Hk`). -/
lemma ef_identity {x δ T T' Cp : ℝ} (hx : 2 ≤ x) (hδ : 0 < δ) (hT : 3 ≤ T)
    (hT1 : T ≤ T')
    (hbd : ∀ z, OMAHoheisel.OnBdry z (-1) (1 + 1 / Real.log x) (-T') T' → OMAHoheisel.Z z ≠ 0)
    (hP : ‖(((∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1),
        (ArithmeticFunction.vonMangoldt n : ℝ) * gw x δ n : ℝ)) : ℂ) -
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ in (-T')..T',
        Wk x δ (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I) *
          LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
            (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)‖ ≤ Cp * x * Real.log x / T') :
    ‖(((∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) * gw x δ n) -
        δ * x * ((1 + δ) ^ 3 - 1) : ℝ) : ℂ) + ∑ ρ ∈ Zf T, (zmult ρ : ℂ) * Wk x δ ρ‖ ≤
      Cp * x * Real.log x / T' +
      (‖∫ σ : ℝ in (-1 : ℝ)..(1 + 1 / Real.log x),
          Hk x δ (σ + ((T' : ℝ) : ℂ) * I) * OMAHoheisel.Lf (σ + ((T' : ℝ) : ℂ) * I)‖ +
        ‖∫ σ : ℝ in (-1 : ℝ)..(1 + 1 / Real.log x),
          Hk x δ (σ + ((-T' : ℝ) : ℂ) * I) * OMAHoheisel.Lf (σ + ((-T' : ℝ) : ℂ) * I)‖ +
        ‖∫ y : ℝ in (-T')..T', Hk x δ (((-1 : ℝ) : ℂ) + y * I) *
          OMAHoheisel.Lf (((-1 : ℝ) : ℂ) + y * I)‖) +
      ‖∑ ρ ∈ Zf T' \ Zf T, (zmult ρ : ℂ) * Wk x δ ρ‖ := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  set c := 1 + 1 / Real.log x with hc
  have hc1 : 1 < c := by rw [hc]; have : 0 < 1 / Real.log x := by positivity
                         linarith
  set Bt := ∫ σ : ℝ in (-1 : ℝ)..c, Hk x δ (σ + ((-T' : ℝ) : ℂ) * I) *
    OMAHoheisel.Lf (σ + ((-T' : ℝ) : ℂ) * I) with hBt
  set Tt := ∫ σ : ℝ in (-1 : ℝ)..c, Hk x δ (σ + ((T' : ℝ) : ℂ) * I) *
    OMAHoheisel.Lf (σ + ((T' : ℝ) : ℂ) * I) with hTt
  set Rt := ∫ y : ℝ in (-T')..T', Hk x δ (c + y * I) * OMAHoheisel.Lf (c + y * I) with hRt
  set Lt := ∫ y : ℝ in (-T')..T', Hk x δ (((-1 : ℝ) : ℂ) + y * I) *
    OMAHoheisel.Lf (((-1 : ℝ) : ℂ) + y * I) with hLt
  have hres := OMAHoheisel.rect_residue (Hk x δ) Set.univ isOpen_univ (-1) c T' (by norm_num)
    hc1 (by linarith) (Set.subset_univ _) (Hk_diff hx0 hδ.le).differentiableOn hbd
  have hRI : OMAHoheisel.RI (fun s => Hk x δ s * OMAHoheisel.Lf s) (-1) c (-T') T' =
      Bt - Tt + I * Rt - I * Lt := rfl
  rw [hRI] at hres
  have hsum1 : ∑ ρ ∈ OMAHoheisel.zbox (-1) T', (OMAHoheisel.mult ρ : ℂ) * Hk x δ ρ =
      ∑ ρ ∈ Zf T', (zmult ρ : ℂ) * Wk x δ ρ := by
    rw [sum_zbox_eq]
    apply sum_congr rfl
    intro ρ hρ
    obtain ⟨_, h0, _, _⟩ := mem_zeroSet_of_mem_Zf hρ
    have hne : ρ ≠ 0 := by intro h; rw [h] at h0; simp at h0
    rw [Hk_eq hx0.le hδ.le hne]
  rw [hsum1, Hk_eq hx0.le hδ.le one_ne_zero, Wk_one] at hres
  have hRP : Rt = ∫ t : ℝ in (-T')..T', Wk x δ (c + t * I) *
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c + t * I) := by
    apply intervalIntegral.integral_congr
    intro t _
    have hne : (c : ℂ) + t * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    simp only []
    rw [Hk_eq hx0.le hδ.le hne, OMAHoheisel.Lf_eq_LSeries (by simp; linarith)]
  rw [← hRP] at hP
  set Sc := ∑ ρ ∈ Zf T', (zmult ρ : ℂ) * Wk x δ ρ with hSc
  set A := δ * x * ((1 + δ) ^ 3 - 1) with hA
  have hRt' : Rt = 2 * Real.pi * ((A : ℂ) - Sc) - I * (Tt - Bt) + Lt := by
    linear_combination (-I) * hres + (Rt - Lt - 2 * Real.pi * ((A : ℂ) - Sc)) * I_mul_I
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set E := ((1 / (2 * Real.pi) : ℝ) : ℂ) * (-I * (Tt - Bt) + Lt) with hE
  have hQ : ((1 / (2 * Real.pi) : ℝ) : ℂ) * Rt = (A : ℂ) - Sc + E := by
    rw [hRt', hE]
    have : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    push_cast at this ⊢
    field_simp
    ring
  have hEb : ‖E‖ ≤ ‖Tt‖ + ‖Bt‖ + ‖Lt‖ := by
    rw [hE, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 : ‖-I * (Tt - Bt) + Lt‖ ≤ ‖Tt‖ + ‖Bt‖ + ‖Lt‖ := by
      calc _ ≤ ‖-I * (Tt - Bt)‖ + ‖Lt‖ := norm_add_le _ _
        _ = ‖Tt - Bt‖ + ‖Lt‖ := by rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
        _ ≤ _ := by linarith [norm_sub_le Tt Bt]
    have h2pi : 1 / (2 * Real.pi) ≤ 1 := by
      rw [div_le_one hpi]; linarith [Real.pi_gt_three]
    calc 1 / (2 * Real.pi) * ‖-I * (Tt - Bt) + Lt‖ ≤ 1 * ‖-I * (Tt - Bt) + Lt‖ :=
          mul_le_mul_of_nonneg_right h2pi (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h1
  set D := ∑ ρ ∈ Zf T' \ Zf T, (zmult ρ : ℂ) * Wk x δ ρ with hD
  have hsplit : ∑ ρ ∈ Zf T, (zmult ρ : ℂ) * Wk x δ ρ = Sc - D := by
    rw [hSc, hD, ← sum_sdiff (Zf_mono hT1)]; ring
  set S := ∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) * gw x δ n
    with hS
  have hG : (((S - A : ℝ)) : ℂ) + ∑ ρ ∈ Zf T, (zmult ρ : ℂ) * Wk x δ ρ =
      ((S : ℂ) - ((1 / (2 * Real.pi) : ℝ) : ℂ) * Rt) + E - D := by
    rw [hsplit, hQ]; push_cast; ring
  rw [hG]
  calc _ ≤ ‖(S : ℂ) - ((1 / (2 * Real.pi) : ℝ) : ℂ) * Rt‖ + ‖E‖ + ‖D‖ := by
        refine (norm_sub_le _ _).trans ?_
        linarith [norm_add_le ((S : ℂ) - ((1 / (2 * Real.pi) : ℝ) : ℂ) * Rt) E]
    _ ≤ _ := by linarith

lemma log_add6_le {T : ℝ} (h0 : 0 ≤ T) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2) :
    Real.log (|T + a| + 6) ≤ Real.log (T + 8) := by
  rw [abs_of_nonneg (by linarith)]
  exact Real.log_le_log (by linarith) (by linarith)

/-- Choice of the horizontal height `T' ∈ [T, T+1]` away from all zero ordinates. -/
lemma avoid_T {A : ℝ} (hA : ∀ R τ : ℝ, ∑ ρ ∈ (Zf R).filter (fun ρ => |ρ.im - τ| ≤ 1),
      (zmult ρ : ℝ) ≤ A * Real.log (|τ| + 6)) {T : ℝ} (hT : 3 ≤ T) :
    ∃ T' d : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧ 0 < d ∧ 1 / d ≤ 2 * (4 * A * Real.log (T + 8) + 1) ∧
      ∀ τ : ℝ, |τ| = T' → ∀ ρ ∈ (Zf (|τ| + 1)).filter (fun ρ => |ρ.im - τ| ≤ 1),
        d ≤ |τ - ρ.im| := by
  set F := (Zf (T + 2)).filter (fun ρ => T - 1 ≤ |ρ.im|) with hF
  set S := F.image (fun ρ => |ρ.im|) with hS
  obtain ⟨y, hy1, hy2, hyS⟩ := OMAHoheisel.EB.avoid S (by linarith : T < T + 1)
  have hFsub : F ⊆ Zf (T + 2) := filter_subset _ _
  have hcnt : ∀ ρ ∈ F, T - 1 ≤ |ρ.im| ∧ |ρ.im| ≤ T + 2 := by
    intro ρ hρ
    obtain ⟨h1, h2⟩ := mem_filter.mp hρ
    obtain ⟨_, _, _, h3⟩ := mem_zeroSet_of_mem_Zf h1
    exact ⟨h2, h3⟩
  have hpos : ∑ ρ ∈ F.filter (fun ρ => 0 ≤ ρ.im), (zmult ρ : ℝ) ≤
      A * Real.log (|T| + 6) + A * Real.log (|T + 3 / 2| + 6) := by
    apply count_two hA ((filter_subset _ _).trans hFsub)
    intro ρ hρ
    obtain ⟨h1, h2⟩ := mem_filter.mp hρ
    obtain ⟨h3, h4⟩ := hcnt ρ h1
    rw [abs_of_nonneg h2] at h3 h4
    by_cases h : ρ.im ≤ T + 1
    · left; rw [abs_le]; constructor <;> linarith
    · right; rw [abs_le]; constructor <;> linarith
  have hneg : ∑ ρ ∈ F.filter (fun ρ => ¬ 0 ≤ ρ.im), (zmult ρ : ℝ) ≤
      A * Real.log (|-T| + 6) + A * Real.log (|-(T + 3 / 2)| + 6) := by
    apply count_two hA ((filter_subset _ _).trans hFsub)
    intro ρ hρ
    obtain ⟨h1, h2⟩ := mem_filter.mp hρ
    obtain ⟨h3, h4⟩ := hcnt ρ h1
    rw [abs_of_neg (not_le.mp h2)] at h3 h4
    by_cases h : -ρ.im ≤ T + 1
    · left; rw [abs_le]; constructor <;> linarith
    · right; rw [abs_le]; constructor <;> linarith
  have hl1 := log_add6_le (T := T) (by linarith) (a := 0) le_rfl (by norm_num)
  have hl2 := log_add6_le (T := T) (by linarith) (a := 3 / 2) (by norm_num) (by norm_num)
  rw [add_zero] at hl1
  rw [abs_neg] at hneg
  rw [abs_neg] at hneg
  have hA0 : 0 ≤ A := by
    have h := hA 0 0
    have h0 : (0 : ℝ) ≤ ∑ ρ ∈ (Zf 0).filter (fun ρ => |ρ.im - 0| ≤ 1), (zmult ρ : ℝ) :=
      sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    by_contra hA0; push_neg at hA0
    have : 0 < Real.log (|(0 : ℝ)| + 6) := Real.log_pos (by norm_num)
    nlinarith
  have hcardF : (F.card : ℝ) ≤ 4 * A * Real.log (T + 8) := by
    have e := Finset.card_filter_add_card_filter_not (s := F) (fun ρ => 0 ≤ ρ.im)
    have c1 := card_le_sum_zmult ((filter_subset (fun ρ => 0 ≤ ρ.im) F).trans hFsub)
    have c2 := card_le_sum_zmult ((filter_subset (fun ρ => ¬ 0 ≤ ρ.im) F).trans hFsub)
    have e' : ((F.filter (fun ρ => 0 ≤ ρ.im)).card : ℝ) +
        ((F.filter (fun ρ => ¬ 0 ≤ ρ.im)).card : ℝ) = F.card := by exact_mod_cast e
    have m1 := mul_le_mul_of_nonneg_left hl1 hA0
    have m2 := mul_le_mul_of_nonneg_left hl2 hA0
    linarith
  have hcardS : (S.card : ℝ) ≤ 4 * A * Real.log (T + 8) :=
    le_trans (by exact_mod_cast Finset.card_image_le) hcardF
  refine ⟨y, (T + 1 - T) / (2 * ((S.card : ℝ) + 1)), hy1, hy2,
    by rw [show T + 1 - T = 1 by ring]; positivity, ?_, ?_⟩
  · rw [show T + 1 - T = 1 by ring, one_div_one_div]; linarith
  · intro τ hτ ρ hρ
    obtain ⟨h1, h2⟩ := mem_filter.mp hρ
    obtain ⟨hz, h0, hre, him⟩ := mem_zeroSet_of_mem_Zf h1
    have hmemF : ρ ∈ F := by
      refine mem_filter.mpr ⟨mem_Zf_iff.mpr ⟨hz, h0, hre, by rw [hτ] at him; linarith⟩, ?_⟩
      have := abs_sub_abs_le_abs_sub τ ρ.im
      rw [abs_sub_comm] at h2
      linarith
    have hsS : |ρ.im| ∈ S := mem_image.mpr ⟨ρ, hmemF, rfl⟩
    have := hyS _ hsS
    have h3 := abs_abs_sub_abs_le_abs_sub τ ρ.im
    rw [hτ] at h3
    linarith

/-- Zeros with `T < |γ| ≤ T'`. -/
lemma tail_bd {A : ℝ} (hA : ∀ R τ : ℝ, ∑ ρ ∈ (Zf R).filter (fun ρ => |ρ.im - τ| ≤ 1),
      (zmult ρ : ℝ) ≤ A * Real.log (|τ| + 6))
    {x δ T T' : ℝ} (hx : 2 ≤ x) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10) (hT : 1 ≤ T) (hT2 : T' ≤ T + 1) :
    ‖∑ ρ ∈ Zf T' \ Zf T, (zmult ρ : ℂ) * Wk x δ ρ‖ ≤
      64 * x / T ^ 2 * (A * Real.log (|T| + 6) + A * Real.log (|-T| + 6)) := by
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hsub : Zf T' \ Zf T ⊆ Zf T' := sdiff_subset
  have hmem : ∀ ρ ∈ Zf T' \ Zf T, T < |ρ.im| ∧ |ρ.im| ≤ T + 1 ∧ ρ.re < 1 := by
    intro ρ hρ
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hρ
    obtain ⟨a, b, c, d⟩ := mem_zeroSet_of_mem_Zf h1
    refine ⟨?_, by linarith, c⟩
    by_contra h; push_neg at h
    exact h2 (mem_Zf_iff.mpr ⟨a, b, c, h⟩)
  have hcnt := count_two hA hsub T (-T) (by
    intro ρ hρ
    obtain ⟨h1, h2, _⟩ := hmem ρ hρ
    rcases le_or_gt 0 ρ.im with h | h
    · rw [abs_of_nonneg h] at h1 h2; left; rw [abs_le]; constructor <;> linarith
    · rw [abs_of_neg h] at h1 h2; right; rw [abs_le]; constructor <;> linarith)
  calc _ ≤ ∑ ρ ∈ Zf T' \ Zf T, ‖(zmult ρ : ℂ) * Wk x δ ρ‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ Zf T' \ Zf T, (zmult ρ : ℝ) * (64 * x / T ^ 2) := by
        apply sum_le_sum; intro ρ hρ
        obtain ⟨h1, _, h3⟩ := hmem ρ hρ
        rw [norm_mul, Complex.norm_natCast]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have hW := Wk_strip hx hδ.le hδ' (s := ρ) (by
          have : 0 < 1 / Real.log x := by positivity
          linarith)
        refine hW.trans ?_
        have hn : T ^ 2 ≤ ‖ρ‖ ^ 2 :=
          pow_le_pow_left₀ (by linarith) (h1.le.trans (Complex.abs_im_le_norm ρ)) 2
        rw [show 4 * (16 * x) = 64 * x by ring]
        exact div_le_div_of_nonneg_left (by linarith) (by positivity) hn
    _ = (∑ ρ ∈ Zf T' \ Zf T, (zmult ρ : ℝ)) * (64 * x / T ^ 2) := by rw [sum_mul]
    _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hcnt (by positivity)

lemma u_facts {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ 4 * Real.log x ∧ ∀ T : ℝ, 0 ≤ T → T ≤ x → Real.log (T + 8) ≤ 4 * Real.log x := by
  have hl2 := Real.log_two_gt_d9
  have hL : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  refine ⟨by linarith, fun T h0 hT => ?_⟩
  have h3 : (2 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
  have h4 : T + 8 ≤ x ^ 4 := by
    have e : x ^ 4 = x * x ^ 3 := by ring
    rw [e]; nlinarith
  calc Real.log (T + 8) ≤ Real.log (x ^ 4) := Real.log_le_log (by linarith) h4
    _ = 4 * Real.log x := by rw [Real.log_pow]; push_cast; ring

set_option maxHeartbeats 1000000 in
/-- **`PieceEFw` from `PieceLeftLine` and `PieceLocal`.** -/
theorem pieceEFw_of (hLL : PieceLeftLine) (hLoc : PieceLocal) : PieceEFw := by
  obtain ⟨CL, hCL⟩ := hLL
  obtain ⟨CP, hCP⟩ := hLoc
  obtain ⟨A, hA0, hA⟩ := local_count
  obtain ⟨B, hB0, hB⟩ := Lf_ge2
  obtain ⟨Cp, hperron⟩ := OMAHoheisel.perron_trunc
  set CL1 := max CL 0 with hCL1
  set CP1 := max CP 0 with hCP1
  have hCL10 : 0 ≤ CL1 := le_max_right _ _
  have hCP10 : 0 ≤ CP1 := le_max_right _ _
  set K := 3 * CP1 + 8 * CP1 * A + 2 * CP1 + B with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨16 * (|Cp| + 512 * K + 12 * Real.pi * CL1 + 128 * A), ?_⟩
  intro x hx δ hδ hδ' T hT hTx
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  obtain ⟨T', d, hT1, hT2, hd, hdinv, hav⟩ := avoid_T hA hT
  obtain ⟨hu1, hl8⟩ := u_facts hx
  set L := Real.log x with hLdef
  set u := 4 * L with hudef
  have hlT8 : Real.log (T + 8) ≤ u := hl8 T hT0.le hTx
  have hlogT8 : 0 ≤ Real.log (T + 8) := Real.log_nonneg (by linarith)
  have hlogle : ∀ r : ℝ, 0 ≤ r → r ≤ T + 2 → Real.log (r + 6) ≤ u := fun r h0 h1 =>
    (Real.log_le_log (by linarith) (by linarith)).trans hlT8
  have hlogle3 : ∀ r : ℝ, 0 ≤ r → r ≤ T + 2 → Real.log (r + 3) ≤ u := fun r h0 h1 =>
    (Real.log_le_log (by linarith) (by linarith)).trans hlT8
  set Lh := CP1 * (T' + 3) + CP1 * u * (2 * (4 * A * u + 1)) + B with hLh
  have hLh0 : 0 ≤ Lh := add_nonneg (add_nonneg (mul_nonneg hCP10 (by linarith)) (by positivity)) hB0
  -- Lf on the horizontal edges
  have hLfh : ∀ τ : ℝ, |τ| = T' → ∀ σ : ℝ, -1 ≤ σ → σ ≤ 1 + 1 / Real.log x →
      ‖OMAHoheisel.Lf ((σ : ℂ) + τ * I)‖ ≤ Lh := by
    intro τ hτ σ h1 h2
    by_cases hσ : σ ≤ 2
    · have hb := (Lf_horiz_bd hCP (τ := τ) (d := d) (by rw [hτ]; linarith) hd
        (hav τ hτ) h1 hσ).2
      have l3 : Real.log (|τ| + 3) ≤ u := hlogle3 _ (abs_nonneg _) (by rw [hτ]; linarith)
      have l30 : 0 ≤ Real.log (|τ| + 3) := Real.log_nonneg (by linarith [abs_nonneg τ])
      have b0 : CP * (|τ| + 3) ≤ CP1 * (T' + 3) := by
        rw [hτ]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      have hdinv' : 1 / d ≤ 2 * (4 * A * u + 1) := by
        refine hdinv.trans ?_
        have := mul_le_mul_of_nonneg_left hlT8 hA0
        nlinarith
      have b2 : CP * Real.log (|τ| + 3) / d ≤ CP1 * u * (2 * (4 * A * u + 1)) := by
        rw [div_eq_mul_one_div]
        apply mul_le_mul _ hdinv' (by positivity) (by positivity)
        exact (mul_le_mul_of_nonneg_right (le_max_left _ _) l30).trans
          (mul_le_mul_of_nonneg_left l3 hCP10)
      linarith
    · push_neg at hσ
      have := hB σ τ hσ.le
      have : 0 ≤ CP1 * (T' + 3) + CP1 * u * (2 * (4 * A * u + 1)) :=
        add_nonneg (mul_nonneg hCP10 (by linarith)) (by positivity)
      linarith
  -- boundary nonvanishing
  have hbd : ∀ z, OMAHoheisel.OnBdry z (-1) (1 + 1 / Real.log x) (-T') T' →
      OMAHoheisel.Z z ≠ 0 := by
    intro z hz hZ
    obtain ⟨_, hζ⟩ := OMAHoheisel.Z_zero_iff.mp hZ
    have hc1 : (-1 : ℝ) ≤ 1 + 1 / Real.log x := by
      have : 0 < 1 / Real.log x := by positivity
      linarith
    have hz' : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
    rcases hz with ⟨hre, him⟩ | ⟨_, hre⟩
    · rw [Set.uIcc_of_le hc1] at hre
      by_cases h2 : z.re ≤ 2
      · have hτ : |z.im| = T' := by
          rcases him with h | h <;> rw [h]
          · rw [abs_neg, abs_of_pos (by linarith)]
          · rw [abs_of_pos (by linarith)]
        have := (Lf_horiz_bd hCP (τ := z.im) (d := d) (by rw [hτ]; linarith) hd
          (hav _ hτ) hre.1 h2).1
        rw [← hz'] at this
        exact this hζ
      · push_neg at h2
        exact riemannZeta_ne_zero_of_one_le_re (by linarith) hζ
    · rcases hre with h | h
      · exact zeta_ne_zero_left (by rw [h]) (by rw [h]; norm_num) hζ
      · have : 0 < 1 / Real.log x := by positivity
        exact riemannZeta_ne_zero_of_one_le_re (by rw [h]; linarith) hζ
  have hP := hperron x hx δ hδ hδ' T' (by linarith)
  rw [Wk_eq_core, gw_eq_core] at hP
  have hid := ef_identity hx hδ hT hT1 hbd hP
  have hTt := horiz_int2 hx hδ.le hδ' (T := T) (τ := T') (by linarith)
    (by rw [abs_of_pos (by linarith)]; exact hT1) hLh0
    (fun σ h1 h2 => hLfh T' (abs_of_pos (by linarith)) σ h1 h2)
  have hBt := horiz_int2 hx hδ.le hδ' (T := T) (τ := -T') (by linarith)
    (by rw [abs_neg, abs_of_pos (by linarith)]; exact hT1) hLh0
    (fun σ h1 h2 => hLfh (-T') (by rw [abs_neg, abs_of_pos (by linarith)]) σ h1 h2)
  have hLt := left_int2 hx0 hδ.le (T' := T') (K := CL1 * (T' + 3)) (by linarith)
    (mul_nonneg hCL10 (by linarith))
    (by
      intro y hy
      have hre : (((-1 : ℝ) : ℂ) + y * I).re = -1 := by simp
      have hs1 : ((-1 : ℝ) : ℂ) + y * I ≠ 1 := by
        intro h; have := congrArg Complex.re h; rw [hre] at this; norm_num at this
      have hz : riemannZeta (((-1 : ℝ) : ℂ) + y * I) ≠ 0 :=
        zeta_ne_zero_left (by rw [hre]) (by rw [hre]; norm_num)
      rw [Lf_eq_neg hs1 hz, norm_neg]
      have e : ((-1 : ℝ) : ℂ) + y * I = -1 + y * I := by push_cast; ring
      rw [e]
      refine (hCL y).trans ?_
      have h0 : 0 ≤ |y| + 3 := by positivity
      calc CL * (|y| + 3) ≤ CL1 * (|y| + 3) := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
        _ ≤ CL1 * (T' + 3) := mul_le_mul_of_nonneg_left (by linarith) hCL10)
  have hD := tail_bd hA hx hδ hδ' (T := T) (T' := T') (by linarith) hT2
  -- arithmetic
  set W := x * u ^ 2 / T with hW
  have hu2 : u ≤ u ^ 2 := by nlinarith
  have hu21 : 1 ≤ u ^ 2 := by nlinarith
  have hTT : T ≤ T ^ 2 := by nlinarith
  have hW1 : 1 ≤ W := by
    rw [hW, le_div_iff₀ hT0]; nlinarith
  have e1 : Cp * x * L / T' ≤ |Cp| * W := by
    have hT'0 : 0 < T' := by linarith
    calc Cp * x * L / T' ≤ |Cp| * x * L / T' := by
          apply div_le_div_of_nonneg_right _ hT'0.le
          apply mul_le_mul_of_nonneg_right _ hlog.le
          exact mul_le_mul_of_nonneg_right (le_abs_self _) hx0.le
      _ ≤ |Cp| * x * L / T := div_le_div_of_nonneg_left (by positivity) hT0 hT1
      _ ≤ |Cp| * x * u ^ 2 / T := by
          apply div_le_div_of_nonneg_right _ hT0.le
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = |Cp| * W := by rw [hW]; ring
  have hLhK : Lh ≤ K * u ^ 2 * T := by
    rw [hLh, hK]
    have hT1' : (1 : ℝ) ≤ T := by linarith
    have q0 : CP1 * (T' + 3) ≤ 3 * CP1 * u ^ 2 * T := by
      have : T' + 3 ≤ 3 * u ^ 2 * T := by nlinarith
      nlinarith
    have q1 : CP1 * u * (2 * (4 * A * u + 1)) ≤ (8 * CP1 * A + 2 * CP1) * u ^ 2 * T := by
      have e : CP1 * u * (2 * (4 * A * u + 1)) = 8 * CP1 * A * u ^ 2 + 2 * CP1 * u := by ring
      rw [e]
      have r1 : 8 * CP1 * A * u ^ 2 ≤ 8 * CP1 * A * u ^ 2 * T :=
        le_mul_of_one_le_right (by positivity) hT1'
      have r2 : 2 * CP1 * u ≤ 2 * CP1 * u ^ 2 * T := by
        have : u ≤ u ^ 2 * T := hu2.trans (le_mul_of_one_le_right (by positivity) hT1')
        nlinarith
      nlinarith
    have q2 : B ≤ B * u ^ 2 * T := by
      have : 1 ≤ u ^ 2 * T := by nlinarith
      nlinarith
    nlinarith
  have e2 : 4 * (64 * x * Lh / T ^ 2) ≤ 256 * K * W := by
    have : 64 * x * Lh / T ^ 2 ≤ 64 * K * W := by
      calc 64 * x * Lh / T ^ 2 ≤ 64 * x * (K * u ^ 2 * T) / T ^ 2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hLhK (by positivity)
        _ = 64 * K * W := by rw [hW]; field_simp
    linarith
  have e3 : 4 * Real.pi * x ^ (-1 : ℝ) * (CL1 * (T' + 3)) ≤ 12 * Real.pi * CL1 * W := by
    rw [Real.rpow_neg_one]
    have h1 : x⁻¹ * (T' + 3) ≤ 3 := by
      rw [inv_mul_le_iff₀ hx0]; linarith
    have h2 : 4 * Real.pi * x⁻¹ * (CL1 * (T' + 3)) = 4 * Real.pi * CL1 * (x⁻¹ * (T' + 3)) := by
      ring
    rw [h2]
    have hpi : 0 ≤ 4 * Real.pi * CL1 := by positivity
    calc 4 * Real.pi * CL1 * (x⁻¹ * (T' + 3)) ≤ 4 * Real.pi * CL1 * 3 :=
          mul_le_mul_of_nonneg_left h1 hpi
      _ ≤ 4 * Real.pi * CL1 * 3 * W := le_mul_of_one_le_right (by positivity) hW1
      _ = 12 * Real.pi * CL1 * W := by ring
  have e4 : 64 * x / T ^ 2 * (A * Real.log (|T| + 6) + A * Real.log (|-T| + 6)) ≤
      128 * A * W := by
    rw [abs_neg, abs_of_pos hT0]
    have l6 : Real.log (T + 6) ≤ u ^ 2 := (hlogle T hT0.le (by linarith)).trans hu2
    have l60 : 0 ≤ Real.log (T + 6) := Real.log_nonneg (by linarith)
    calc 64 * x / T ^ 2 * (A * Real.log (T + 6) + A * Real.log (T + 6))
        ≤ 64 * x / T ^ 2 * (2 * A * u ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith
      _ ≤ 64 * x / T * (2 * A * u ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) hT0 hTT
      _ = 128 * A * W := by rw [hW]; ring
  have hfin : 16 * (|Cp| + 512 * K + 12 * Real.pi * CL1 + 128 * A) * x * L ^ 2 / T =
      (|Cp| + 512 * K + 12 * Real.pi * CL1 + 128 * A) * W := by
    rw [hW, hudef]; ring
  rw [hfin]
  have := hid.trans (by
    apply add_le_add (add_le_add e1 (add_le_add (add_le_add (hTt.trans e2) (hBt.trans e2))
      (hLt.trans e3))) (hD.trans e4))
  linarith

/-- With the proved left-line bound, EF reduces to `PieceLocal`. -/
theorem pieceEFw_of_local (hLoc : PieceLocal) : PieceEFw :=
  pieceEFw_of pieceLeftLine_proof hLoc

end OMA.E1095.H2

end

section

/-!
# `PieceLocal`

Right half `1/2 ≤ σ ≤ 2`: a Landau-type partial fraction (`landau2`), adapted from `landauG` of
proofs/Erdos32.erdos_32.variants.log_squared.lean with larger radii, the zero count coming from
the local count (`local_count`). Left half `−1 ≤ σ ≤ 1/2`: functional equation, as in LeftLine.lean.
-/

open Filter Real Finset Complex Topology Metric

namespace OMA.E1095.H2

noncomputable def zball2 (c : ℂ) : Finset ℂ :=
  (OMAHoheisel.Z_zeros_finite (isCompact_closedBall c (4 / 5))).toFinset

lemma mem_zball2 {c u : ℂ} : u ∈ zball2 c ↔ OMAHoheisel.Z u = 0 ∧ u ∈ closedBall c (4 / 5) := by
  unfold zball2; rw [Set.Finite.mem_toFinset]; rfl

lemma zball2_sub (t : ℝ) :
    zball2 (OMAHoheisel.ctr t) ⊆ (Zf (|t| + 1)).filter (fun ρ => |ρ.im - t| ≤ 1) := by
  intro u hu
  obtain ⟨hZ, hb⟩ := mem_zball2.mp hu
  rw [mem_closedBall, dist_eq_norm] at hb
  obtain ⟨h1, hz⟩ := OMAHoheisel.Z_zero_iff.mp hZ
  have hlt := OMAHoheisel.Z_re_lt_one hZ
  have hre := Complex.abs_re_le_norm (u - OMAHoheisel.ctr t)
  have him := Complex.abs_im_le_norm (u - OMAHoheisel.ctr t)
  rw [Complex.sub_re, OMAHoheisel.ctr_re] at hre
  rw [Complex.sub_im, OMAHoheisel.ctr_im] at him
  have hi : |u.im - t| ≤ 1 := by linarith
  refine mem_filter.mpr ⟨mem_Zf_iff.mpr ⟨hz, ?_, hlt, ?_⟩, hi⟩
  · have := neg_abs_le (u.re - 6 / 5); linarith
  · have := abs_sub_abs_le_abs_sub u.im t; linarith

set_option maxHeartbeats 1000000 in
/-- Landau with radii `23/20 > 4/5 > 7/10` around `6/5 + it`. -/
theorem landau2 : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ∀ s : ℂ, ‖s - OMAHoheisel.ctr t‖ ≤ 7 / 10 →
    OMAHoheisel.Z s ≠ 0 →
    ‖deriv OMAHoheisel.Z s / OMAHoheisel.Z s -
      ∑ u ∈ zball2 (OMAHoheisel.ctr t), (OMAHoheisel.mult u : ℂ) / (s - u)‖ ≤
        C * Real.log (|t| + 3) := by
  obtain ⟨CZ, hCZ, hZb⟩ := OMAHoheisel.Z_bound
  obtain ⟨cz, hcz, hzl⟩ := OMAHoheisel.zeta_lower
  obtain ⟨A, hA0, hA⟩ := local_count
  set m0 := cz / 5 with hm0def
  have hm0 : 0 < m0 := by positivity
  set A0 := |Real.log (CZ / m0)|
  have hA00 : 0 ≤ A0 := abs_nonneg _
  refine ⟨800 * (A0 + 5 + 2 * A), by positivity, fun t s hs hZs => ?_⟩
  set c := OMAHoheisel.ctr t with hc
  set F := zball2 c with hF
  set L := Real.log (|t| + 3) with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; linarith [abs_nonneg t]
  set M := CZ * (|t| + 4) ^ 2 with hMdef
  have hM0 : 0 < M := by positivity
  set Λ := Real.log (M / m0) with hΛdef
  have hΛ : Λ ≤ (A0 + 4) * L := OMAHoheisel.log_ratio_bound A0 t CZ m0 hCZ hm0 le_rfl
  obtain ⟨g, hg, hgF, hZg⟩ := OMAHoheisel.factor F OMAHoheisel.Z OMAHoheisel.Z_diff
    (fun u _ => OMAHoheisel.Z_order_ne_top u)
  set n := ∑ u ∈ F, OMAHoheisel.mult u with hn
  have hmult : ∀ u, analyticOrderNatAt OMAHoheisel.Z u = OMAHoheisel.mult u := fun u => rfl
  simp only [hmult] at hZg
  -- zero count from the local count
  have hnA : (n : ℝ) ≤ 2 * A * L := by
    have hsub := zball2_sub t
    have e : (n : ℝ) = ∑ u ∈ F, (zmult u : ℝ) := by
      rw [hn]; push_cast
      apply sum_congr rfl; intro u hu
      have hu1 : u ≠ 1 := (OMAHoheisel.Z_zero_iff.mp (mem_zball2.mp hu).1).1
      rw [mult_eq_zmult hu1]
    rw [e]
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
    refine (hA _ t).trans ?_
    have h6 : Real.log (|t| + 6) ≤ 2 * L := by
      rw [hLdef, ← Real.log_rpow (by positivity)]
      apply Real.log_le_log (by positivity)
      have : ((|t| + 3) ^ (2 : ℝ)) = (|t| + 3) ^ 2 := by norm_cast
      rw [this]; nlinarith [abs_nonneg t]
    nlinarith
  -- bound of `Z` near the centre (copied from `landauG`)
  have hZbd : ∀ z ∈ closedBall c (23 / 20), ‖OMAHoheisel.Z z‖ ≤ M := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hre : 1 / 20 ≤ z.re := by
      have := Complex.abs_re_le_norm (z - c)
      rw [sub_re, hc, OMAHoheisel.ctr_re] at this
      have := neg_abs_le (z.re - 6 / 5); linarith
    refine (hZb z hre).trans ?_
    have hz' : ‖z‖ ≤ |t| + 47 / 20 := by
      calc ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by simpa using norm_add_le (z - c) c
        _ ≤ 23 / 20 + (|t| + 6 / 5) := add_le_add hz (OMAHoheisel.norm_ctr_le t)
        _ = |t| + 47 / 20 := by ring
    have : (‖z‖ + 1) ^ 2 ≤ (|t| + 4) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [hMdef]; exact mul_le_mul_of_nonneg_left this hCZ.le
  have hZc : m0 ≤ ‖OMAHoheisel.Z c‖ := by
    have hc1 : c ≠ 1 := fun h => by
      have := congrArg Complex.re h; rw [hc, OMAHoheisel.ctr_re] at this; norm_num at this
    rw [OMAHoheisel.Z_eq hc1, norm_mul]
    have h1 : 1 / 5 ≤ ‖c - 1‖ := by
      have := Complex.abs_re_le_norm (c - 1)
      rw [sub_re, hc, OMAHoheisel.ctr_re] at this; norm_num at this ⊢; linarith
    have h2 := hzl c (by rw [hc, OMAHoheisel.ctr_re])
    rw [hm0def]
    calc cz / 5 = 1 / 5 * cz := by ring
      _ ≤ ‖c - 1‖ * ‖riemannZeta c‖ := by gcongr
  have hPsph : ∀ z ∈ sphere c (23 / 20), (7 / 20 : ℝ) ^ n ≤
      ‖∏ u ∈ F, (z - u) ^ OMAHoheisel.mult u‖ := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    rw [norm_prod, hn, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro u hu
    rw [norm_pow]
    apply pow_le_pow_left₀ (by norm_num)
    have hu' := (mem_zball2.1 hu).2
    rw [mem_closedBall, dist_eq_norm] at hu'
    have := norm_sub_norm_le (z - c) (u - c)
    rw [show z - c - (u - c) = z - u by ring] at this
    linarith
  have hPc : ‖∏ u ∈ F, (c - u) ^ OMAHoheisel.mult u‖ ≤ (4 / 5 : ℝ) ^ n := by
    rw [norm_prod, hn, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro u hu
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hu' := (mem_zball2.1 hu).2
    rw [mem_closedBall, dist_eq_norm] at hu'
    rw [norm_sub_rev]; exact hu'
  have hgsph : ∀ z ∈ frontier (ball c (23 / 20)), ‖g z‖ ≤ M / (7 / 20) ^ n := by
    intro z hz
    rw [frontier_ball c (by norm_num)] at hz
    have h1 := hPsph z hz
    have h2 := hZbd z (sphere_subset_closedBall hz)
    rw [hZg z, norm_mul] at h2
    rw [le_div_iff₀ (by positivity)]
    calc ‖g z‖ * (7 / 20) ^ n ≤ ‖g z‖ * ‖∏ u ∈ F, (z - u) ^ OMAHoheisel.mult u‖ := by gcongr
      _ = ‖∏ u ∈ F, (z - u) ^ OMAHoheisel.mult u‖ * ‖g z‖ := by ring
      _ ≤ M := h2
  have hgball : ∀ w ∈ closedBall c (23 / 20), ‖g w‖ ≤ M / (7 / 20) ^ n := by
    intro w hw
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hg.diffContOnCl hgsph
    rwa [closure_ball c (by norm_num)]
  have hgc : m0 / (4 / 5) ^ n ≤ ‖g c‖ := by
    rw [div_le_iff₀ (by positivity)]
    calc m0 ≤ ‖OMAHoheisel.Z c‖ := hZc
      _ = ‖∏ u ∈ F, (c - u) ^ OMAHoheisel.mult u‖ * ‖g c‖ := by rw [hZg c, norm_mul]
      _ ≤ (4 / 5) ^ n * ‖g c‖ := by gcongr
      _ = ‖g c‖ * (4 / 5) ^ n := by ring
  have hgne : ∀ w ∈ ball c (4 / 5), g w ≠ 0 := by
    intro w hw hgw
    by_cases hwF : w ∈ F
    · exact hgF w hwF hgw
    · apply hwF
      rw [hF, mem_zball2]
      refine ⟨by rw [hZg w, hgw, mul_zero], ball_subset_closedBall hw⟩
  obtain ⟨h, hh0, hhd, hhg⟩ := OMAHoheisel.log_on_ball hg hgne (mem_ball_self (by norm_num))
  set Λ2 := max Λ 0 + n + 1 with hΛ2
  have hΛ2pos : 0 < Λ2 := by positivity
  have hre : ∀ w ∈ ball c (4 / 5), (h w).re ≤ Λ2 := by
    intro w hw
    have h1 := hgball w (ball_subset_closedBall (ball_subset_ball (by norm_num) hw))
    have h2 : ‖g w‖ = ‖g c‖ * Real.exp (h w).re := by
      rw [hhg w hw, norm_mul, Complex.norm_exp]
    have hgc0 : 0 < ‖g c‖ := lt_of_lt_of_le (by positivity) hgc
    have h3 : Real.exp (h w).re ≤ (M / m0) * (16 / 7) ^ n := by
      have h4 : ‖g c‖ * Real.exp (h w).re ≤ M / (7 / 20) ^ n := h2 ▸ h1
      have h5 : Real.exp (h w).re ≤ (M / (7 / 20) ^ n) / ‖g c‖ := by
        rw [le_div_iff₀ hgc0]; linarith
      refine h5.trans ?_
      calc (M / (7 / 20) ^ n) / ‖g c‖ ≤ (M / (7 / 20) ^ n) / (m0 / (4 / 5) ^ n) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hgc
        _ = (M / m0) * (16 / 7) ^ n := by
            rw [show (16 / 7 : ℝ) = (4 / 5) / (7 / 20) by norm_num, div_pow]
            field_simp
            rw [← mul_pow, ← mul_pow]; norm_num
    have h6 : (h w).re ≤ Real.log ((M / m0) * (16 / 7) ^ n) :=
      (Real.le_log_iff_exp_le (by positivity)).2 h3
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h6
    have h7 : Real.log (16 / 7) ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.exp_one_gt_d9; linarith
    have h8 : (n : ℝ) * Real.log (16 / 7) ≤ n :=
      by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have : Λ ≤ max Λ 0 := le_max_left _ _
    linarith
  have hdiffh : DifferentiableOn ℂ h (ball c (4 / 5)) :=
    fun w hw => (hhd w hw).differentiableAt.differentiableWithinAt
  have hsball : s ∈ ball c (4 / 5) := by
    rw [mem_ball, dist_eq_norm]; linarith
  have hsub : closedBall s (1 / 40) ⊆ ball c (4 / 5) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm]
    calc ‖z - c‖ ≤ ‖z - s‖ + ‖s - c‖ := by simpa using norm_add_le (z - s) (s - c)
      _ < 4 / 5 := by linarith
  have hcauchy : ‖deriv h s‖ ≤ 20 * Λ2 / (1 / 40) := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
    · exact DifferentiableOn.diffContOnCl
        (hdiffh.mono (closure_ball s (by norm_num : (1 / 40 : ℝ) ≠ 0) ▸ hsub))
    · intro z hz
      have hz' : z ∈ ball c (4 / 5) := hsub (sphere_subset_closedBall hz)
      have hzc : ‖z - c‖ ≤ 29 / 40 := by
        rw [mem_sphere, dist_eq_norm] at hz
        calc ‖z - c‖ ≤ ‖z - s‖ + ‖s - c‖ := by simpa using norm_add_le (z - s) (s - c)
          _ ≤ 29 / 40 := by linarith
      have hbc := OMAHoheisel.bc_at (by norm_num) hΛ2pos hdiffh hre hh0 hz'
      refine hbc.trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg (z - c)]
  have hderiv : deriv h s = deriv g s / g s := (hhd s hsball).deriv
  have hsF : ∀ u ∈ F, s ≠ u := by
    intro u hu hsu
    exact hZs (hsu ▸ (mem_zball2.1 hu).1)
  have hlog : deriv OMAHoheisel.Z s / OMAHoheisel.Z s =
      ∑ u ∈ F, (OMAHoheisel.mult u : ℂ) / (s - u) + deriv g s / g s := by
    have hfun : OMAHoheisel.Z = fun z => (∏ u ∈ F, (z - u) ^ OMAHoheisel.mult u) * g z :=
      funext hZg
    rw [← logDeriv_apply, hfun]
    exact OMAHoheisel.logDeriv_factor hg F OMAHoheisel.mult hsF (hgne s hsball)
  rw [hlog, add_sub_cancel_left, ← hderiv]
  refine hcauchy.trans ?_
  have hmax : max Λ 0 ≤ (A0 + 4) * L := max_le hΛ (by positivity)
  have : Λ2 ≤ (A0 + 5 + 2 * A) * L := by rw [hΛ2]; nlinarith
  linarith

lemma log6_le (t : ℝ) : Real.log (|t| + 6) ≤ 2 * Real.log (|t| + 3) := by
  rw [← Real.log_rpow (by positivity)]
  apply Real.log_le_log (by positivity)
  have : ((|t| + 3) ^ (2 : ℝ)) = (|t| + 3) ^ 2 := by norm_cast
  rw [this]; nlinarith [abs_nonneg t]

lemma one_le_log3 (t : ℝ) : 1 ≤ Real.log (|t| + 3) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9; linarith [abs_nonneg t]

lemma log3_le (t : ℝ) : Real.log (|t| + 3) ≤ |t| + 3 := by
  have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |t| + 3); linarith

/-- `‖Lf‖` is bounded on `Re s ≥ 17/10` (same proof as `Lf_ge2`). -/
lemma Lf_ge17 : ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, 17 / 10 ≤ s.re → ‖OMAHoheisel.Lf s‖ ≤ B := by
  set g := fun n : ℕ =>
    ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (17 / 10 : ℂ) n‖
  have hg : Summable g := summable_norm_iff.mpr
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num))
  refine ⟨∑' n, g n, tsum_nonneg (fun _ => norm_nonneg _), fun s hσ => ?_⟩
  have hs : s = (s.re : ℂ) + s.im * I := (Complex.re_add_im s).symm
  rw [OMAHoheisel.Lf_eq_LSeries (by linarith), hs]
  refine (OMAHoheisel.EM.LS_bound (by linarith) s.im).trans ?_
  have hle : ∀ n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s.re : ℂ) n‖ ≤
      g n := by
    intro n
    simp only [g]
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    split_ifs with hn
    · exact le_rfl
    · apply div_le_div_of_nonneg_left (norm_nonneg _)
      · apply Real.rpow_pos_of_pos; exact_mod_cast Nat.pos_of_ne_zero hn
      · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        simp only [Complex.ofReal_re]
        have : ((17 / 10 : ℂ)).re = 17 / 10 := by norm_num
        rw [this]
        exact Real.rpow_le_rpow_of_exponent_le h1 hσ
  have hs' : Summable (fun n =>
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s.re : ℂ) n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hg
  exact hs'.tsum_le_tsum hle hg

/-- Right half `1/2 ≤ σ ≤ 2`. -/
lemma right_local : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
    riemannZeta s ≠ 0 →
    ∃ (F : Finset ℂ) (w : ℂ → ℕ), F ⊆ (Zf (|s.im| + 1)).filter (fun ρ => |ρ.im - s.im| ≤ 1) ∧
      (∑ ρ ∈ F, (w ρ : ℝ)) ≤ C * Real.log (|s.im| + 3) ∧
      ‖deriv riemannZeta s / riemannZeta s - ∑ ρ ∈ F, (w ρ : ℂ) / (s - ρ)‖ ≤
        C * Real.log (|s.im| + 3) := by
  obtain ⟨C1, hC1, hland⟩ := landau2
  obtain ⟨A, hA0, hA⟩ := local_count
  obtain ⟨B, hB0, hB⟩ := Lf_ge17
  refine ⟨C1 + 1 + 2 * A + B, by positivity, fun s h1 h2 h3 hz => ?_⟩
  set t := s.im with ht
  have hL1 := one_le_log3 t
  have hs1 : s ≠ 1 := by
    intro h
    have h0 : s.im = 0 := by rw [h]; simp
    rw [← ht] at h0; rw [h0] at h3; norm_num at h3
  by_cases hσ : s.re ≤ 17 / 10
  · refine ⟨zball2 (OMAHoheisel.ctr t), zmult, zball2_sub t, ?_, ?_⟩
    · refine (sum_le_sum_of_subset_of_nonneg (zball2_sub t)
        (fun _ _ _ => Nat.cast_nonneg _)).trans ((hA _ t).trans ?_)
      have := log6_le t
      have : 0 ≤ C1 + 1 + B := by positivity
      nlinarith
    · have hsc : ‖s - OMAHoheisel.ctr t‖ ≤ 7 / 10 := by
        have e : s - OMAHoheisel.ctr t = ((s.re - 6 / 5 : ℝ) : ℂ) := by
          apply Complex.ext
          · simp [OMAHoheisel.ctr_re]
          · simp [OMAHoheisel.ctr_im, ht]
        rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
      have hZ : OMAHoheisel.Z s ≠ 0 := by
        rw [OMAHoheisel.Z_eq hs1]; exact mul_ne_zero (sub_ne_zero.mpr hs1) hz
      have hb := hland t s hsc hZ
      have hsum : ∑ u ∈ zball2 (OMAHoheisel.ctr t), (OMAHoheisel.mult u : ℂ) / (s - u) =
          ∑ u ∈ zball2 (OMAHoheisel.ctr t), (zmult u : ℂ) / (s - u) := by
        apply sum_congr rfl; intro u hu
        rw [mult_eq_zmult (OMAHoheisel.Z_zero_iff.mp (mem_zball2.mp hu).1).1]
      rw [hsum] at hb
      have hLf := Lf_eq_neg hs1 hz
      unfold OMAHoheisel.Lf at hLf
      have e : deriv riemannZeta s / riemannZeta s =
          deriv OMAHoheisel.Z s / OMAHoheisel.Z s - 1 / (s - 1) := by
        linear_combination hLf
      rw [e]
      have hinv : ‖1 / (s - 1)‖ ≤ 1 := by
        rw [norm_div, norm_one]
        apply div_le_one_of_le₀ _ (norm_nonneg _)
        have := Complex.abs_im_le_norm (s - 1)
        simp only [Complex.sub_im, Complex.one_im, sub_zero] at this
        linarith
      have : ‖deriv OMAHoheisel.Z s / OMAHoheisel.Z s - 1 / (s - 1) -
          ∑ u ∈ zball2 (OMAHoheisel.ctr t), (zmult u : ℂ) / (s - u)‖ ≤
          C1 * Real.log (|t| + 3) + 1 := by
        rw [show deriv OMAHoheisel.Z s / OMAHoheisel.Z s - 1 / (s - 1) -
            ∑ u ∈ zball2 (OMAHoheisel.ctr t), (zmult u : ℂ) / (s - u) =
            (deriv OMAHoheisel.Z s / OMAHoheisel.Z s -
              ∑ u ∈ zball2 (OMAHoheisel.ctr t), (zmult u : ℂ) / (s - u)) - 1 / (s - 1) by ring]
        exact (norm_sub_le _ _).trans (add_le_add hb hinv)
      have : 0 ≤ (2 * A + B) * Real.log (|t| + 3) := by positivity
      nlinarith
  · push_neg at hσ
    refine ⟨∅, fun _ => 0, empty_subset _, by simp; positivity, ?_⟩
    rw [sum_empty, sub_zero]
    have hb := hB s hσ.le
    rw [Lf_eq_neg hs1 hz, norm_neg] at hb
    have : 0 ≤ (C1 + 1 + 2 * A) * Real.log (|t| + 3) := by positivity
    nlinarith

/-- `‖sin z‖ ≤ 2‖cos z‖` for `|Im z| ≥ 1`. -/
lemma sin_le_two_cos {z : ℂ} (h : 1 ≤ |z.im|) : ‖Complex.sin z‖ ≤ 2 * ‖Complex.cos z‖ := by
  have hs := Complex.two_sin z
  have hc := Complex.two_cos z
  have na : ‖Complex.exp (-z * I)‖ = Real.exp z.im := by rw [Complex.norm_exp]; simp
  have nb : ‖Complex.exp (z * I)‖ = Real.exp (-z.im) := by rw [Complex.norm_exp]; simp
  set a := Real.exp z.im
  set b := Real.exp (-z.im)
  have hab : a * b = 1 := by rw [← Real.exp_add]; simp
  have ha0 : 0 < a := Real.exp_pos _
  have hb0 : 0 < b := Real.exp_pos _
  have h2s : ‖2 * Complex.sin z‖ ≤ a + b := by
    rw [hs, norm_mul, Complex.norm_I, mul_one]
    calc _ ≤ ‖Complex.exp (-z * I)‖ + ‖Complex.exp (z * I)‖ := norm_sub_le _ _
      _ = a + b := by rw [na, nb]
  have h2c : |b - a| ≤ ‖2 * Complex.cos z‖ := by
    rw [hc]
    have := abs_norm_sub_norm_le (Complex.exp (z * I)) (-Complex.exp (-z * I))
    rw [norm_neg, nb, na, sub_neg_eq_add] at this
    exact this
  have he := Real.exp_one_gt_d9
  have key : a + b ≤ 2 * |b - a| := by
    rcases le_or_gt 0 z.im with hp | hn
    · rw [abs_of_nonneg hp] at h
      have : Real.exp 1 ≤ a := Real.exp_le_exp.mpr h
      rw [abs_of_neg (by nlinarith)]
      nlinarith
    · rw [abs_of_neg hn] at h
      have : Real.exp 1 ≤ b := Real.exp_le_exp.mpr h
      rw [abs_of_pos (by nlinarith)]
      nlinarith
  rw [norm_mul, Complex.norm_two] at h2s h2c
  nlinarith

/-- Digamma bound for `Re z ≥ 0`, `|Im z| ≥ 1` (same proof as `digamma_le`). -/
lemma digamma_le2 {z : ℂ} (hz : 0 ≤ z.re) (him : 1 ≤ |z.im|) :
    ‖Complex.digamma z‖ ≤ |Real.eulerMascheroniConstant| + 1 + ‖z‖ * S2 := by
  have hzc : z ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    rw [← hk] at him; simp at him; linarith
  rw [Zeta23.DigammaSeries.digamma_series hzc]
  have hz0 : 1 ≤ ‖z‖ := le_trans him (Complex.abs_im_le_norm z)
  have hterm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) - 1 / (z + n + 1)‖ ≤ ‖z‖ * (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    have hn0 : ((n : ℂ) + 1) ≠ 0 := by
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hre : (z + n + 1).re = z.re + n + 1 := by simp
    have hzn : ((n : ℝ) + 1) ≤ ‖z + n + 1‖ := le_trans (by linarith) (hre ▸ Complex.re_le_norm _)
    have hzn0 : z + n + 1 ≠ 0 := by
      intro h; rw [h] at hzn; simp at hzn; linarith
    have e : 1 / ((n : ℂ) + 1) - 1 / (z + n + 1) = z / (((n : ℂ) + 1) * (z + n + 1)) := by
      field_simp; ring
    rw [e, norm_div, norm_mul]
    have hn1 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hn1]
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_iff₀ (by positivity)]
    calc ‖z‖ = ‖z‖ * (1 / ((n : ℝ) + 1) ^ 2) * (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by
          field_simp
      _ ≤ ‖z‖ * (1 / ((n : ℝ) + 1) ^ 2) * (((n : ℝ) + 1) * ‖z + n + 1‖) := by gcongr
  have hsum : ‖∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1))‖ ≤ ‖z‖ * S2 :=
    tsum_of_norm_bounded (summable_S2.hasSum.mul_left ‖z‖) hterm
  have hinv : ‖1 / z‖ ≤ 1 := by
    rw [norm_div, norm_one]; exact div_le_one_of_le₀ hz0 (by linarith)
  have hγ : ‖-((Real.eulerMascheroniConstant : ℝ) : ℂ)‖ = |Real.eulerMascheroniConstant| := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  calc ‖-((Real.eulerMascheroniConstant : ℝ) : ℂ) - 1 / z +
        ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1))‖
      ≤ ‖-((Real.eulerMascheroniConstant : ℝ) : ℂ)‖ + ‖1 / z‖ +
        ‖∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1))‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
    _ ≤ _ := by rw [hγ]; linarith

/-- Functional equation for `ζ′/ζ` at `w0` with `Im w0 ≠ 0` (adapted from `logDeriv_zeta_left_le`,
LeftLine.lean). -/
lemma fe_logDeriv {w0 : ℂ} (him : w0.im ≠ 0) (hz : riemannZeta w0 ≠ 0) :
    riemannZeta (1 - w0) ≠ 0 ∧ Complex.cos (Real.pi * (1 - w0) / 2) ≠ 0 ∧
    deriv riemannZeta w0 / riemannZeta w0 =
      -(-Complex.log (2 * Real.pi) + Complex.digamma (1 - w0) +
        -(Complex.sin (Real.pi * (1 - w0) / 2) * (Real.pi / 2)) /
          Complex.cos (Real.pi * (1 - w0) / 2) +
        deriv riemannZeta (1 - w0) / riemannZeta (1 - w0)) := by
  set s0 : ℂ := 1 - w0 with hs0
  let A : ℂ → ℂ := fun s => (2 * (Real.pi : ℂ)) ^ (-s)
  let Cf : ℂ → ℂ := fun s => Complex.cos (Real.pi * s / 2)
  let G : ℂ → ℂ := fun s => 2 * A s * Complex.Gamma s * Cf s * riemannZeta s
  have hcond : ∀ s : ℂ, s.im ≠ 0 → (∀ n : ℕ, s ≠ -n) ∧ s ≠ 1 := by
    intro s hs; refine ⟨fun n h => ?_, fun h => ?_⟩
    · apply hs; rw [h]; simp
    · apply hs; rw [h]; simp
  have hev : riemannZeta =ᶠ[𝓝 w0] fun w => G (1 - w) := by
    have hopen : IsOpen {w : ℂ | w.im ≠ 0} :=
      isOpen_ne_fun Complex.continuous_im continuous_const
    have hmem : w0 ∈ {w : ℂ | w.im ≠ 0} := him
    filter_upwards [hopen.mem_nhds hmem] with w hw
    have hw' : (1 - w).im ≠ 0 := by simp at hw ⊢; exact hw
    obtain ⟨h1, h2⟩ := hcond _ hw'
    have := riemannZeta_one_sub h1 h2
    rw [show 1 - (1 - w) = w by ring] at this
    exact this
  have hs0im : s0.im ≠ 0 := by rw [hs0]; simp; exact him
  obtain ⟨hn, h1⟩ := hcond s0 hs0im
  have e0 : riemannZeta w0 = G s0 := hev.eq_of_nhds
  have hGs : G s0 ≠ 0 := e0 ▸ hz
  have hGs' : ((2 * A s0 * Complex.Gamma s0) * Cf s0) * riemannZeta s0 ≠ 0 := hGs
  obtain ⟨hGs1, hz0⟩ := mul_ne_zero_iff.mp hGs'
  obtain ⟨hGs2, hC0⟩ := mul_ne_zero_iff.mp hGs1
  obtain ⟨hGs3, hG0⟩ := mul_ne_zero_iff.mp hGs2
  obtain ⟨_, hA0⟩ := mul_ne_zero_iff.mp hGs3
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  refine ⟨hz0, hC0, ?_⟩
  have hAd : HasDerivAt A (A s0 * Complex.log (2 * Real.pi) * (-1)) s0 :=
    (hasDerivAt_neg s0).const_cpow (Or.inl h2pi)
  have hCd : HasDerivAt Cf (-Complex.sin (Real.pi * s0 / 2) * (Real.pi / 2)) s0 := by
    have h := ((hasDerivAt_id s0).const_mul (Real.pi : ℂ)).div_const 2
    have h2 := (Complex.hasDerivAt_cos _).comp s0 h
    simp only [Function.comp_def, id] at h2
    exact h2.congr_deriv (by ring)
  have hGd : DifferentiableAt ℂ Complex.Gamma s0 := Complex.differentiableAt_Gamma s0 hn
  have hzd : DifferentiableAt ℂ riemannZeta s0 := differentiableAt_riemannZeta h1
  have hd2A : DifferentiableAt ℂ (fun s => 2 * A s) s0 :=
    (differentiableAt_const _).mul hAd.differentiableAt
  have hd3 : DifferentiableAt ℂ (fun s => 2 * A s * Complex.Gamma s) s0 := hd2A.mul hGd
  have hd4 : DifferentiableAt ℂ (fun s => 2 * A s * Complex.Gamma s * Cf s) s0 :=
    hd3.mul hCd.differentiableAt
  have hLG : logDeriv G s0 = -Complex.log (2 * Real.pi) + Complex.digamma s0 +
      -(Complex.sin (Real.pi * s0 / 2) * (Real.pi / 2)) / Cf s0 +
        deriv riemannZeta s0 / riemannZeta s0 := by
    have e1 : logDeriv G s0 = logDeriv (fun s => 2 * A s * Complex.Gamma s * Cf s) s0 +
        logDeriv riemannZeta s0 :=
      logDeriv_mul (f := fun s => 2 * A s * Complex.Gamma s * Cf s) (g := riemannZeta) s0
        (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hA0) hG0) hC0) hz0 hd4 hzd
    have e2 : logDeriv (fun s => 2 * A s * Complex.Gamma s * Cf s) s0 =
        logDeriv (fun s => 2 * A s * Complex.Gamma s) s0 + logDeriv Cf s0 :=
      logDeriv_mul (f := fun s => 2 * A s * Complex.Gamma s) (g := Cf) s0
        (mul_ne_zero (mul_ne_zero two_ne_zero hA0) hG0) hC0 hd3 hCd.differentiableAt
    have e3 : logDeriv (fun s => 2 * A s * Complex.Gamma s) s0 =
        logDeriv (fun s => 2 * A s) s0 + logDeriv Complex.Gamma s0 :=
      logDeriv_mul (f := fun s => 2 * A s) (g := Complex.Gamma) s0
        (mul_ne_zero two_ne_zero hA0) hG0 hd2A hGd
    have e4 : logDeriv (fun s => 2 * A s) s0 = logDeriv A s0 :=
      logDeriv_const_mul s0 2 two_ne_zero
    have e5 : logDeriv A s0 = -Complex.log (2 * Real.pi) := by
      rw [logDeriv_apply, hAd.deriv]; field_simp
    have e6 : logDeriv Cf s0 = -(Complex.sin (Real.pi * s0 / 2) * (Real.pi / 2)) / Cf s0 := by
      rw [logDeriv_apply, hCd.deriv]; ring
    rw [e1, e2, e3, e4, e5, e6, logDeriv_apply riemannZeta, ← Complex.digamma_def]
  have hder : deriv (fun w : ℂ => 1 - w) w0 = -1 := by
    have := ((hasDerivAt_id w0).const_sub 1).deriv
    simpa using this
  have hGdiff : DifferentiableAt ℂ G (1 - w0) := by rw [← hs0]; exact hd4.mul hzd
  have hgd : DifferentiableAt ℂ (fun w : ℂ => 1 - w) w0 := by fun_prop
  have hcomp : logDeriv riemannZeta w0 = logDeriv G s0 * (-1) := by
    have := logDeriv_comp (f := G) (g := fun w => 1 - w) hGdiff hgd
    calc logDeriv riemannZeta w0 = logDeriv (G ∘ fun w => 1 - w) w0 := by
          rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]; rfl
      _ = logDeriv G (1 - w0) * deriv (fun w : ℂ => 1 - w) w0 := this
      _ = logDeriv G s0 * (-1) := by rw [hder, ← hs0]
  have key : deriv riemannZeta w0 / riemannZeta w0 = logDeriv riemannZeta w0 := rfl
  rw [key, hcomp, hLG]
  ring

/-- Zeros reflect: `ζ(ρ) = 0`, `0 < Re ρ < 1` ⟹ `ζ(1−ρ) = 0`. -/
lemma zeta_one_sub_zero {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    riemannZeta (1 - ρ) = 0 := by
  have hn : ∀ n : ℕ, ρ ≠ -n := by
    intro n h; rw [h] at h0; simp at h0; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1' : ρ ≠ 1 := by intro h; rw [h] at h1; simp at h1
  rw [riemannZeta_one_sub hn h1', hz, mul_zero]

/-- Left half `−1 ≤ σ ≤ 1/2`, by reflection. -/
lemma left_local {C : ℝ} (hC0 : 0 ≤ C)
    (hR : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| → riemannZeta s ≠ 0 →
      ∃ (F : Finset ℂ) (w : ℂ → ℕ), F ⊆ (Zf (|s.im| + 1)).filter (fun ρ => |ρ.im - s.im| ≤ 1) ∧
        (∑ ρ ∈ F, (w ρ : ℝ)) ≤ C * Real.log (|s.im| + 3) ∧
        ‖deriv riemannZeta s / riemannZeta s - ∑ ρ ∈ F, (w ρ : ℂ) / (s - ρ)‖ ≤
          C * Real.log (|s.im| + 3))
    (s : ℂ) (h1 : -1 ≤ s.re) (h2 : s.re ≤ 1 / 2) (h3 : 2 ≤ |s.im|) (hz : riemannZeta s ≠ 0) :
    ∃ (F : Finset ℂ) (w : ℂ → ℕ), F ⊆ (Zf (|s.im| + 1)).filter (fun ρ => |ρ.im - s.im| ≤ 1) ∧
      (∑ ρ ∈ F, (w ρ : ℝ)) ≤ C * Real.log (|s.im| + 3) ∧
      ‖deriv riemannZeta s / riemannZeta s - ∑ ρ ∈ F, (w ρ : ℂ) / (s - ρ)‖ ≤
        (C + ‖Complex.log (2 * Real.pi)‖ + |Real.eulerMascheroniConstant| + 1 + S2 + Real.pi) *
          (|s.im| + 3) := by
  have him : s.im ≠ 0 := by intro h; rw [h] at h3; norm_num at h3
  obtain ⟨hz0, hc0, hfe⟩ := fe_logDeriv him hz
  set s0 := 1 - s with hs0
  have hs0re : s0.re = 1 - s.re := by simp [hs0]
  have hs0im : s0.im = -s.im := by simp [hs0]
  have habs : |s0.im| = |s.im| := by rw [hs0im, abs_neg]
  obtain ⟨F', w', hF', hw', hl'⟩ := hR s0 (by rw [hs0re]; linarith) (by rw [hs0re]; linarith)
    (by rw [habs]; exact h3) hz0
  rw [habs] at hF' hw' hl'
  have hinj : Set.InjOn (fun ρ : ℂ => 1 - ρ) (F' : Set ℂ) := by
    intro a _ b _ h; simpa using h
  refine ⟨F'.image (fun ρ => 1 - ρ), fun ρ => w' (1 - ρ), ?_, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨ρ', hρ', rfl⟩ := mem_image.mp hρ
    obtain ⟨hm, hw⟩ := mem_filter.mp (hF' hρ')
    obtain ⟨hz', ha, hb, hc⟩ := mem_zeroSet_of_mem_Zf hm
    refine mem_filter.mpr ⟨mem_Zf_iff.mpr ⟨zeta_one_sub_zero hz' ha hb, ?_, ?_, ?_⟩, ?_⟩
    · simp; linarith
    · simp; linarith
    · simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg]; exact hc
    · rw [hs0im] at hw
      simp only [Complex.sub_im, Complex.one_im, zero_sub]
      rw [show -ρ'.im - s.im = -(ρ'.im - -s.im) by ring, abs_neg]; exact hw
  · rw [sum_image hinj]
    simp only [sub_sub_cancel]
    exact hw'
  · rw [sum_image hinj]
    simp only [sub_sub_cancel]
    have hterm : ∑ x ∈ F', (w' x : ℂ) / (s - (1 - x)) = -∑ x ∈ F', (w' x : ℂ) / (s0 - x) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl; intro x _
      rw [hs0, show s - (1 - x) = -(1 - s - x) by ring, div_neg]
    rw [hterm, hfe]
    set E := -(-Complex.log (2 * Real.pi) + Complex.digamma s0 +
        -(Complex.sin (Real.pi * s0 / 2) * (Real.pi / 2)) / Complex.cos (Real.pi * s0 / 2)) with hE
    have e : -(-Complex.log (2 * Real.pi) + Complex.digamma s0 +
        -(Complex.sin (Real.pi * s0 / 2) * (Real.pi / 2)) / Complex.cos (Real.pi * s0 / 2) +
        deriv riemannZeta s0 / riemannZeta s0) - -∑ x ∈ F', (w' x : ℂ) / (s0 - x) =
        E - (deriv riemannZeta s0 / riemannZeta s0 - ∑ x ∈ F', (w' x : ℂ) / (s0 - x)) := by
      rw [hE]; ring
    rw [e]
    have hdg := digamma_le2 (z := s0) (by rw [hs0re]; linarith) (by rw [habs]; linarith)
    have hn0 : ‖s0‖ ≤ |s.im| + 2 := by
      have : s0 = (s0.re : ℂ) + s0.im * I := (Complex.re_add_im s0).symm
      calc ‖s0‖ ≤ |s0.re| + |s0.im| := Complex.norm_le_abs_re_add_abs_im s0
        _ ≤ 2 + |s.im| := by
            rw [habs]; gcongr; rw [hs0re, abs_le]; constructor <;> linarith
        _ = |s.im| + 2 := by ring
    have htan : ‖-(Complex.sin (Real.pi * s0 / 2) * (Real.pi / 2)) /
        Complex.cos (Real.pi * s0 / 2)‖ ≤ Real.pi := by
      have hsc := sin_le_two_cos (z := Real.pi * s0 / 2) (by
        have : (Real.pi * s0 / 2 : ℂ).im = Real.pi * s0.im / 2 := by simp
        rw [this, abs_div, abs_mul, abs_of_pos Real.pi_pos, habs, abs_two]
        have := Real.pi_gt_three
        rw [le_div_iff₀ (by norm_num)]; nlinarith)
      have hcpos : 0 < ‖Complex.cos (Real.pi * s0 / 2)‖ := norm_pos_iff.mpr hc0
      rw [norm_div, norm_neg, norm_mul, div_le_iff₀ hcpos]
      have hpi : ‖((Real.pi : ℂ) / 2)‖ = Real.pi / 2 := by
        rw [show ((Real.pi : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hpi]; nlinarith [Real.pi_pos]
    have hEb : ‖E‖ ≤ ‖Complex.log (2 * Real.pi)‖ +
        (|Real.eulerMascheroniConstant| + 1 + (|s.im| + 2) * S2) + Real.pi := by
      rw [hE, norm_neg]
      have hS2 : 0 ≤ S2 := tsum_nonneg (fun n => by positivity)
      have : ‖s0‖ * S2 ≤ (|s.im| + 2) * S2 := mul_le_mul_of_nonneg_right hn0 hS2
      calc _ ≤ ‖-Complex.log (2 * Real.pi) + Complex.digamma s0‖ +
            ‖-(Complex.sin (Real.pi * s0 / 2) * (Real.pi / 2)) /
              Complex.cos (Real.pi * s0 / 2)‖ := norm_add_le _ _
        _ ≤ ‖Complex.log (2 * Real.pi)‖ + ‖Complex.digamma s0‖ + Real.pi := by
            have := norm_add_le (-Complex.log (2 * Real.pi)) (Complex.digamma s0)
            rw [norm_neg] at this; linarith
        _ ≤ _ := by linarith
    have hL := log3_le s.im
    have hS2 : 0 ≤ S2 := tsum_nonneg (fun n => by positivity)
    have ht0 : 0 ≤ |s.im| := abs_nonneg _
    calc _ ≤ ‖E‖ + ‖deriv riemannZeta s0 / riemannZeta s0 -
          ∑ x ∈ F', (w' x : ℂ) / (s0 - x)‖ := norm_sub_le _ _
      _ ≤ _ := by
          have hlc : C * Real.log (|s.im| + 3) ≤ C * (|s.im| + 3) :=
            mul_le_mul_of_nonneg_left hL hC0
          have q1 : ‖Complex.log (2 * Real.pi)‖ ≤ ‖Complex.log (2 * Real.pi)‖ * (|s.im| + 3) :=
            le_mul_of_one_le_right (norm_nonneg _) (by linarith)
          have q2 : |Real.eulerMascheroniConstant| + 1 + Real.pi ≤
              (|Real.eulerMascheroniConstant| + 1 + Real.pi) * (|s.im| + 3) :=
            le_mul_of_one_le_right (by positivity) (by linarith)
          have q3 : (|s.im| + 2) * S2 ≤ S2 * (|s.im| + 3) := by nlinarith
          nlinarith

/-- **`PieceLocal`.** -/
theorem pieceLocal_proof : PieceLocal := by
  obtain ⟨C, hC0, hR⟩ := right_local
  set C' := C + ‖Complex.log (2 * Real.pi)‖ + |Real.eulerMascheroniConstant| + 1 + S2 + Real.pi
    with hC'
  have hS2 : 0 ≤ S2 := tsum_nonneg (fun n => by positivity)
  have hCC : C ≤ C' := by
    rw [hC']; have := Real.pi_pos; have := norm_nonneg (Complex.log (2 * Real.pi))
    have := abs_nonneg Real.eulerMascheroniConstant; linarith
  refine ⟨C', fun s h1 h2 h3 hz => ?_⟩
  have hL0 : 0 ≤ Real.log (|s.im| + 3) := Real.log_nonneg (by linarith [abs_nonneg s.im])
  by_cases hσ : 1 / 2 ≤ s.re
  · obtain ⟨F, w, hF, hw, hl⟩ := hR s hσ h2 h3 hz
    refine ⟨F, w, hF, hw.trans (mul_le_mul_of_nonneg_right hCC hL0), hl.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left (log3_le s.im) hC0).trans
      (mul_le_mul_of_nonneg_right hCC (by linarith [abs_nonneg s.im]))
  · push_neg at hσ
    obtain ⟨F, w, hF, hw, hl⟩ := left_local hC0 hR s h1 hσ.le h3 hz
    exact ⟨F, w, hF, hw.trans (mul_le_mul_of_nonneg_right hCC hL0), hl⟩

end OMA.E1095.H2

end

section

/-!
# Weighted Ingham assembly: `PieceEFw + PieceNT + PieceZD + PieceZFR → PsiSP`

Appended after H2All.lean, Split.lean, pieces/NT.lean, pieces/EFw.lean.
The lemmas `trap` … `gw_zero_right`, `norm4`, `Wk_norm_le` are copied from
proofs/Erdos32.erdos_32.variants.log_squared.lean (namespace OMAHoheisel).
-/

open Filter Real Finset Chebyshev Complex

namespace OMA.E1095.H2

theorem trap (a l : ℝ) (hl : 0 ≤ l) :
    max (a + 4 * l) 0 - max (a + 3 * l) 0 - max (a + l) 0 + max a 0 ≤ l ∧
    (0 ≤ a → max (a + 4 * l) 0 - max (a + 3 * l) 0 - max (a + l) 0 + max a 0 = 0) ∧
    (a ≤ -(4 * l) → max (a + 4 * l) 0 - max (a + 3 * l) 0 - max (a + l) 0 + max a 0 = 0) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩ <;>
  · simp only [max_def]; split_ifs <;> linarith

theorem lp_mul_pow {y q : ℝ} (hy : 0 < y) (hq : 0 < q) (k : ℕ) :
    lp (y * q ^ k) = max (Real.log y + k * Real.log q) 0 := by
  unfold lp; rw [Real.log_mul hy.ne' (pow_pos hq k).ne', Real.log_pow]

theorem gw_eq {x δ u : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hu : 0 < u) :
    gw x δ u = max (Real.log (x / u) + 4 * Real.log (1 + δ)) 0
      - max (Real.log (x / u) + 3 * Real.log (1 + δ)) 0
      - max (Real.log (x / u) + Real.log (1 + δ)) 0 + max (Real.log (x / u)) 0 := by
  have hxu : 0 < x / u := div_pos hx hu
  have hq : (0 : ℝ) < 1 + δ := by linarith
  have e4 : x * (1 + δ) ^ 4 / u = x / u * (1 + δ) ^ 4 := by ring
  have e3 : x * (1 + δ) ^ 3 / u = x / u * (1 + δ) ^ 3 := by ring
  have e1 : x * (1 + δ) / u = x / u * (1 + δ) ^ 1 := by ring
  unfold gw
  rw [e4, e3, e1, lp_mul_pow hxu hq, lp_mul_pow hxu hq, lp_mul_pow hxu hq]
  simp [lp]

theorem gw_le {x δ u : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hu : 0 < u) : gw x δ u ≤ δ := by
  rw [gw_eq hx hδ hu]
  have hl : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  have h2 : Real.log (1 + δ) ≤ δ := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < 1 + δ)]
  linarith [(trap (Real.log (x / u)) _ hl).1]

theorem gw_zero_left {x δ u : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hu : 0 < u) (h : u ≤ x) :
    gw x δ u = 0 := by
  rw [gw_eq hx hδ hu]
  have hl : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  exact (trap _ _ hl).2.1 (Real.log_nonneg (by rw [le_div_iff₀ hu]; linarith))

theorem gw_zero_right {x δ u : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hu : 0 < u)
    (h : x * (1 + δ) ^ 4 ≤ u) : gw x δ u = 0 := by
  rw [gw_eq hx hδ hu]
  have hl : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  apply (trap _ _ hl).2.2
  have hq : (0 : ℝ) < (1 + δ) ^ 4 := by positivity
  have : x / u ≤ ((1 + δ) ^ 4)⁻¹ := by
    rw [div_le_iff₀ hu, ← div_eq_inv_mul, le_div_iff₀ hq]; linarith
  have := Real.log_le_log (div_pos hx hu) this
  rw [Real.log_inv, Real.log_pow] at this
  push_cast at this
  linarith


theorem norm4 (a b c d : ℂ) : ‖a - b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have h1 := norm_add_le (a - b - c) d
  have h2 := norm_sub_le (a - b) c
  have h3 := norm_sub_le a b
  linarith

theorem Wk_norm_le {x δ : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖Wk x δ s‖ ≤ 4 * (x * (1 + δ) ^ 4) ^ s.re / ‖s‖ ^ 2 := by
  have h1 : (1 : ℝ) ≤ 1 + δ := by linarith
  have p4 : 1 ≤ (1 + δ) ^ 4 := one_le_pow₀ h1
  have e0 : x ≤ x * (1 + δ) ^ 4 := le_mul_of_one_le_right hx.le p4
  have e1 : x * (1 + δ) ≤ x * (1 + δ) ^ 4 := by
    apply mul_le_mul_of_nonneg_left _ hx.le
    calc 1 + δ = (1 + δ) ^ 1 := (pow_one _).symm
      _ ≤ (1 + δ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have e3 : x * (1 + δ) ^ 3 ≤ x * (1 + δ) ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by norm_num)) hx.le
  have key : ∀ r : ℝ, 0 < r → r ≤ x * (1 + δ) ^ 4 →
      ‖((r : ℝ) : ℂ) ^ s‖ ≤ (x * (1 + δ) ^ 4) ^ s.re := by
    intro r hr hle
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hr]
    exact Real.rpow_le_rpow hr.le hle hs
  have hpos1 : 0 < x * (1 + δ) := by positivity
  have hpos3 : 0 < x * (1 + δ) ^ 3 := by positivity
  have hpos4 : 0 < x * (1 + δ) ^ 4 := by positivity
  unfold Wk
  rw [norm_div, norm_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have k4 := key _ hpos4 le_rfl
  have k3 := key _ hpos3 e3
  have k1 := key _ hpos1 e1
  have k0 := key _ hx e0
  linarith [norm4 (((x * (1 + δ) ^ 4 : ℝ) : ℂ) ^ s) (((x * (1 + δ) ^ 3 : ℝ) : ℂ) ^ s)
    (((x * (1 + δ) : ℝ) : ℂ) ^ s) (((x : ℝ) : ℂ) ^ s)]


theorem gw_nonneg {x δ u : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hu : 0 < u) : 0 ≤ gw x δ u := by
  rw [gw_eq hx hδ hu]
  have hl : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  have key : ∀ a l : ℝ, 0 ≤ l →
      0 ≤ max (a + 4 * l) 0 - max (a + 3 * l) 0 - max (a + l) 0 + max a 0 := by
    intro a l hl; simp only [max_def]; split_ifs <;> linarith
  exact key _ _ hl

lemma Zf_filter_subset {U T : ℝ} (hUT : U ≤ T) :
    (Zf T).filter (fun ρ => |ρ.im| ≤ U) ⊆ Zf U := by
  intro ρ hρ
  obtain ⟨hρT, him⟩ := mem_filter.mp hρ
  have hfinT : (zeroSet T).Finite := by
    by_contra h; rw [Zf_eq_empty h] at hρT; simp at hρT
  have hfinU := hfinT.subset (zeroSet_mono hUT)
  have hz := mem_zeroSet_of_mem_Zf hρT
  unfold Zf
  rw [dif_pos hfinU]
  exact hfinU.mem_toFinset.mpr ⟨hz.1, hz.2.1, hz.2.2.1, him⟩

/-- Layer cake with a general bucket bound `x^{s−1}·N_Z(s) ≤ E`. -/
lemma zero_sum_le_gen (Z : Finset ℂ) (m : ℂ → ℕ) {x E : ℝ} {J : ℕ}
    (hx : 1 ≤ x) (hJ : 1 ≤ J) (hJx : Real.log x ≤ J) (hE : 0 ≤ E)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1)
    (hb : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      x ^ (s - 1) * ∑ ρ ∈ Z.filter (fun ρ => s ≤ ρ.re), (m ρ : ℝ) ≤ E) :
    ∑ ρ ∈ Z, (m ρ : ℝ) * x ^ (ρ.re - 1) ≤ (J + 1) * (Real.exp 1 * E) := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  let g : ℂ → ℕ := fun ρ => ⌊ρ.re * J⌋₊
  have hstep1 : ∑ ρ ∈ Z, (m ρ : ℝ) * x ^ (ρ.re - 1) ≤
      ∑ ρ ∈ Z, (m ρ : ℝ) * (Real.exp 1 * x ^ ((g ρ : ℝ) / J - 1)) := by
    apply sum_le_sum; intro ρ hρ
    exact mul_le_mul_of_nonneg_left (bucket_le hx hJ hJx (hZ ρ hρ).1.le) (by positivity)
  have hmaps : ∀ ρ ∈ Z, g ρ ∈ range (J + 1) := by
    intro ρ hρ
    rw [mem_range, Nat.lt_succ_iff]
    apply Nat.floor_le_of_le
    have := (hZ ρ hρ).2
    nlinarith
  have hbucket : ∀ j ∈ range (J + 1),
      ∑ ρ ∈ Z with g ρ = j, (m ρ : ℝ) * (Real.exp 1 * x ^ ((g ρ : ℝ) / J - 1)) ≤
        Real.exp 1 * E := by
    intro j _
    have hrw : ∑ ρ ∈ Z with g ρ = j, (m ρ : ℝ) * (Real.exp 1 * x ^ ((g ρ : ℝ) / J - 1)) =
        Real.exp 1 * (x ^ ((j : ℝ) / J - 1) * ∑ ρ ∈ Z with g ρ = j, (m ρ : ℝ)) := by
      rw [mul_sum, mul_sum]; apply sum_congr rfl; intro ρ hρ
      rw [(mem_filter.mp hρ).2]; ring
    rw [hrw]
    by_cases hne : (Z.filter (fun ρ => g ρ = j)).Nonempty
    · obtain ⟨ρ0, hρ0⟩ := hne
      obtain ⟨hρ0Z, hgj⟩ := mem_filter.mp hρ0
      set s : ℝ := (j : ℝ) / J with hsdef
      have hs0 : 0 ≤ s := by positivity
      have hsβ : s ≤ ρ0.re := by
        rw [hsdef, div_le_iff₀ hJ0, ← hgj]
        exact Nat.floor_le (by have := (hZ ρ0 hρ0Z).1; positivity)
      have hs1 : s ≤ 1 := le_trans hsβ (hZ ρ0 hρ0Z).2.le
      have hsub : ∑ ρ ∈ Z with g ρ = j, (m ρ : ℝ) ≤
          ∑ ρ ∈ Z.filter (fun ρ => s ≤ ρ.re), (m ρ : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro ρ hρ
          obtain ⟨hρZ, hg⟩ := mem_filter.mp hρ
          refine mem_filter.mpr ⟨hρZ, ?_⟩
          rw [hsdef, div_le_iff₀ hJ0, ← hg]
          exact Nat.floor_le (by have := (hZ ρ hρZ).1; positivity)
        · intros; positivity
      have h1 : x ^ (s - 1) * ∑ ρ ∈ Z with g ρ = j, (m ρ : ℝ) ≤
          x ^ (s - 1) * ∑ ρ ∈ Z.filter (fun ρ => s ≤ ρ.re), (m ρ : ℝ) :=
        mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg (by linarith) _)
      have h2 := hb s hs0 hs1
      have h3 : x ^ (s - 1) * ∑ ρ ∈ Z with g ρ = j, (m ρ : ℝ) ≤ E := le_trans h1 h2
      exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos 1).le
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, mul_zero, mul_zero]
      positivity
  calc ∑ ρ ∈ Z, (m ρ : ℝ) * x ^ (ρ.re - 1)
      ≤ ∑ j ∈ range (J + 1), ∑ ρ ∈ Z with g ρ = j,
          (m ρ : ℝ) * (Real.exp 1 * x ^ ((g ρ : ℝ) / J - 1)) :=
        le_trans hstep1 (le_of_eq (sum_fiberwise_of_maps_to hmaps _).symm)
    _ ≤ ∑ j ∈ range (J + 1), Real.exp 1 * E := sum_le_sum hbucket
    _ = (J + 1) * (Real.exp 1 * E) := by
      rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- The weighted prime sum is at most `δ·(ψ(x+y) − ψ(x))` when the weight lives in `(x, x+y]`. -/
lemma weighted_le_psi {x y δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hy : x * (1 + δ) ^ 4 ≤ x + y)
    (hy2 : y ≤ x) :
    ∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) * gw x δ n ≤
      δ * (ψ (x + y) - ψ x) := by
  have hy0 : 0 ≤ y := by
    have : x ≤ x * (1 + δ) ^ 4 := le_mul_of_one_le_right hx.le (one_le_pow₀ (by linarith))
    linarith
  set a := ⌊x⌋₊
  set b := ⌊x + y⌋₊
  have hab : a ≤ b := Nat.floor_le_floor (by linarith)
  have hb2 : b ≤ ⌊2 * x⌋₊ := Nat.floor_le_floor (by linarith)
  have hpsi : ψ (x + y) - ψ x = ∑ n ∈ Ioc a b, (ArithmeticFunction.vonMangoldt n : ℝ) := by
    rw [Chebyshev.psi, Chebyshev.psi, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le a) hab]
    ring
  rw [hpsi, mul_sum]
  have hterm : ∀ n ∈ Finset.range (⌊2 * x⌋₊ + 1),
      (ArithmeticFunction.vonMangoldt n : ℝ) * gw x δ n ≤
        if n ∈ Ioc a b then δ * (ArithmeticFunction.vonMangoldt n : ℝ) else 0 := by
    intro n _
    have hΛ : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    have hu : (0 : ℝ) < n := by exact_mod_cast hpos
    split_ifs with hn
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (gw_le hx hδ hu) hΛ
    · rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
      rcases hn with h1 | h1
      · have : (n : ℝ) ≤ x := by
          have := (Nat.le_floor_iff hx.le).mp h1
          exact this
        rw [gw_zero_left hx hδ hu this, mul_zero]
      · have : x + y < n := by
          have := Nat.floor_lt (by linarith : (0 : ℝ) ≤ x + y) |>.mp h1
          exact this
        rw [gw_zero_right hx hδ hu (by linarith), mul_zero]
  calc _ ≤ ∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1),
        (if n ∈ Ioc a b then δ * (ArithmeticFunction.vonMangoldt n : ℝ) else 0) := sum_le_sum hterm
    _ = ∑ n ∈ Ioc a b, δ * (ArithmeticFunction.vonMangoldt n : ℝ) := by
      rw [← sum_filter]
      congr 1
      ext n
      simp only [mem_filter, mem_range, mem_Ioc]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨by omega, h⟩

/-- Low zeros (|γ| ≤ x^{27/100}): the Ingham zero sum is ≤ 1/4. -/
lemma low_sum {A : ℝ} {B : ℕ} {C2 : ℝ} (hA : A ≤ 18 / 5)
    (hZD : ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
      ∑ ρ ∈ (Zf T).filter (fun ρ => σ ≤ ρ.re), (zmult ρ : ℝ) ≤
        C2 * T ^ (A * (1 - σ)) * Real.log T ^ B)
    (hZFR : ∀ M : ℝ, ∀ᶠ T : ℝ in atTop, ∀ ρ ∈ Zf T,
      ρ.re ≤ 1 - M * Real.log (Real.log T) / Real.log T) :
    ∀ᶠ x : ℝ in atTop, ∀ T : ℝ, x ^ (27 / 100 : ℝ) ≤ T →
      ∑ ρ ∈ (Zf T).filter (fun ρ => |ρ.im| ≤ x ^ (27 / 100 : ℝ)),
        (zmult ρ : ℝ) * x ^ (ρ.re - 1) ≤ 1 / 4 := by
  obtain ⟨C2', hC2'⟩ : ∃ C : ℝ, C = max C2 0 := ⟨_, rfl⟩
  have hC2a : C2 ≤ C2' := hC2' ▸ le_max_left _ _
  have hC2b : 0 ≤ C2' := hC2' ▸ le_max_right _ _
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 135 * ((B : ℝ) + 3) / 14 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hTt : Tendsto (fun x : ℝ => x ^ (27 / 100 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have ev1 : ∀ᶠ x : ℝ in atTop, 2 ≤ x := eventually_ge_atTop 2
  have ev2 : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ (27 / 100 : ℝ) := hTt.eventually_ge_atTop 2
  have ev3 := hTt.eventually (hZFR M)
  have ev4 : ∀ᶠ x : ℝ in atTop, 72 * C2' + 1 ≤ Real.log (x ^ (27 / 100 : ℝ)) :=
    (tendsto_log_atTop.comp hTt).eventually_ge_atTop _
  filter_upwards [ev1, ev2, ev3, ev4] with x hx2 hU2 hfree hLbig T hUT
  set U := x ^ (27 / 100 : ℝ) with hUdef
  set L := Real.log U with hLdef
  set Z := (Zf T).filter (fun ρ => |ρ.im| ≤ U) with hZdef
  have hsub : Z ⊆ Zf U := Zf_filter_subset hUT
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hU0 : 0 < U := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hLx : L = 27 / 100 * Real.log x := by rw [hLdef, hUdef, Real.log_rpow hx0]
  have hL1 : 1 ≤ L := le_trans (by linarith) hLbig
  set J := ⌈Real.log x⌉₊ with hJdef
  have hJ1 : 1 ≤ J := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hlogx)
  have hJx : Real.log x ≤ J := Nat.le_ceil _
  have hJlt : (J : ℝ) < Real.log x + 1 := Nat.ceil_lt_add_one hlogx.le
  have hη : 0 ≤ M * Real.log L / L := div_nonneg (mul_nonneg hM0 (Real.log_nonneg hL1)) (by linarith)
  have hδ : 0 < 1 - 27 / 100 * A := by linarith
  have hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1 := by
    intro ρ hρ
    obtain ⟨_, h1, h2, _⟩ := mem_zeroSet_of_mem_Zf (mem_filter.mp hρ).1
    exact ⟨h1, h2⟩
  have hdens : ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
      ∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (zmult ρ : ℝ) ≤ C2' * L ^ B * U ^ (A * (1 - σ)) := by
    intro σ h0 h1
    have hz := hZD U hU2 σ h0 h1
    have hss : ∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (zmult ρ : ℝ) ≤
        ∑ ρ ∈ (Zf U).filter (fun ρ => σ ≤ ρ.re), (zmult ρ : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub) (fun _ _ _ => by positivity)
    have hnn : 0 ≤ U ^ (A * (1 - σ)) * L ^ B :=
      mul_nonneg (Real.rpow_nonneg hU0.le _) (pow_nonneg (by linarith) B)
    have := mul_le_mul_of_nonneg_right hC2a hnn
    calc _ ≤ _ := hss
      _ ≤ C2 * U ^ (A * (1 - σ)) * Real.log U ^ B := hz
      _ = C2 * (U ^ (A * (1 - σ)) * L ^ B) := by rw [hLdef]; ring
      _ ≤ C2' * (U ^ (A * (1 - σ)) * L ^ B) := this
      _ = C2' * L ^ B * U ^ (A * (1 - σ)) := by ring
  have hS := zero_sum_le Z zmult (x := x) (T := U) (A := A) (D := C2' * L ^ B)
    (τ := 27 / 100) (η := M * Real.log L / L) (J := J) hx1 hJ1 hJx hUdef (by norm_num)
    (mul_nonneg hC2b (pow_nonneg (by linarith) B)) hη hδ hZ (fun ρ hρ => hfree ρ (hsub hρ)) hdens
  have hstepa : x ^ (-((1 - 27 / 100 * A) * (M * Real.log L / L))) ≤
      x ^ (-((7 / 250 : ℝ) * (M * Real.log L / L))) := by
    apply Real.rpow_le_rpow_of_exponent_le hx1
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 27 / 100 * A - 7 / 250) hη
    linarith
  have hstepb : x ^ (-((7 / 250 : ℝ) * (M * Real.log L / L))) = (L ^ (B + 3))⁻¹ := by
    have hlx : Real.log x = 100 / 27 * L := by linarith
    have hL0 : 0 < L := by linarith
    rw [Real.rpow_def_of_pos hx0]
    have harg : Real.log x * (-((7 / 250 : ℝ) * (M * Real.log L / L))) =
        -(((B + 3 : ℕ) : ℝ) * Real.log L) := by
      rw [hlx, hM]; push_cast; field_simp; ring
    rw [harg, Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) + 1 := by positivity
  calc _ ≤ ((J : ℝ) + 1) * (Real.exp 1 * (C2' * L ^ B) *
        x ^ (-((1 - 27 / 100 * A) * (M * Real.log L / L)))) := hS
    _ ≤ ((J : ℝ) + 1) * (Real.exp 1 * (C2' * L ^ B) * (L ^ (B + 3))⁻¹) := by
        rw [← hstepb]; gcongr
    _ ≤ 1 / 4 := zero_tail_le B hL1 hC2b (by linarith) hJ0 hLbig

/-- One dyadic-type block `x^v < |γ| ≤ x^{v+1/100}` of high zeros. -/
lemma block_le {x v δ : ℝ} {J : ℕ} (hx : 1 < x) (hlx : 1 ≤ Real.log x) (hJ : 1 ≤ J)
    (hJx : Real.log x ≤ J) (hv1 : 27 / 100 ≤ v) (hv2 : v ≤ 52 / 100) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 10) {C1 C2 A : ℝ} {B : ℕ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hA : A ≤ 18 / 5)
    (hNT : ∑ ρ ∈ Zf (x ^ (v + 1 / 100)), (zmult ρ : ℝ) ≤
      C1 * x ^ (v + 1 / 100) * Real.log (x ^ (v + 1 / 100)))
    (hZD : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
      ∑ ρ ∈ (Zf (x ^ (v + 1 / 100))).filter (fun ρ => σ ≤ ρ.re), (zmult ρ : ℝ) ≤
        C2 * (x ^ (v + 1 / 100)) ^ (A * (1 - σ)) * Real.log (x ^ (v + 1 / 100)) ^ B)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ ∈ Zf (x ^ (v + 1 / 100)) ∧ x ^ v < |ρ.im|) :
    ∑ ρ ∈ S, (zmult ρ : ℝ) * ‖Wk x δ ρ‖ ≤
      8 * ((J + 1) * (Real.exp 1 * ((C1 + C2) * Real.log x ^ (B + 1) *
        x ^ (2 * v - 53 / 100)))) * x ^ (1 - 2 * v) := by
  set w := v + 1 / 100 with hw
  set V := x ^ w with hV
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := hx.le
  have hlogx0 : 0 ≤ Real.log x := by linarith
  have hlogV : Real.log V = w * Real.log x := by rw [hV, Real.log_rpow hx0]
  have hlogV0 : 0 ≤ Real.log V := by rw [hlogV]; exact mul_nonneg (by linarith) hlogx0
  have hlogVx : Real.log V ≤ Real.log x := by rw [hlogV]; nlinarith
  have hterm : ∀ ρ ∈ S, (zmult ρ : ℝ) * ‖Wk x δ ρ‖ ≤
      (zmult ρ : ℝ) * (8 * x ^ (1 - 2 * v) * x ^ (ρ.re - 1)) := by
    intro ρ hρ
    obtain ⟨hρV, hgt⟩ := hS ρ hρ
    obtain ⟨_, hb0, hb1, _⟩ := mem_zeroSet_of_mem_Zf hρV
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 := Wk_norm_le hx0 hδ0.le hb0.le
    have hq : (1 + δ) ^ 4 ≤ 2 := by
      have : (1 + δ) ^ 4 ≤ (11 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      linarith [show (11 / 10 : ℝ) ^ 4 ≤ 2 by norm_num]
    have hq1 : 1 ≤ (1 + δ) ^ 4 := one_le_pow₀ (by linarith)
    have h2 : (x * (1 + δ) ^ 4) ^ ρ.re ≤ 2 * x ^ ρ.re := by
      rw [Real.mul_rpow hx0.le (by positivity)]
      have : ((1 + δ) ^ 4) ^ ρ.re ≤ 2 := by
        calc ((1 + δ) ^ 4) ^ ρ.re ≤ ((1 + δ) ^ 4) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hq1 hb1.le
          _ ≤ 2 := by rw [Real.rpow_one]; exact hq
      have hxp : 0 ≤ x ^ ρ.re := Real.rpow_nonneg hx0.le _
      nlinarith
    have h3 : x ^ (2 * v) ≤ ‖ρ‖ ^ 2 := by
      have him : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
      have : x ^ v ≤ ‖ρ‖ := le_trans hgt.le him
      have hxv : 0 ≤ x ^ v := Real.rpow_nonneg hx0.le _
      calc x ^ (2 * v) = (x ^ v) ^ 2 := by
            rw [show 2 * v = v * 2 by ring, Real.rpow_mul hx0.le, Real.rpow_two]
        _ ≤ ‖ρ‖ ^ 2 := pow_le_pow_left₀ hxv this 2
    have hx2v : 0 < x ^ (2 * v) := Real.rpow_pos_of_pos hx0 _
    have h4 : 8 * x ^ (1 - 2 * v) * x ^ (ρ.re - 1) = 8 * x ^ ρ.re / x ^ (2 * v) := by
      rw [mul_assoc, ← Real.rpow_add hx0, show 1 - 2 * v + (ρ.re - 1) = ρ.re - 2 * v by ring,
        Real.rpow_sub hx0]
      ring
    rw [h4]
    calc ‖Wk x δ ρ‖ ≤ 4 * (x * (1 + δ) ^ 4) ^ ρ.re / ‖ρ‖ ^ 2 := h1
      _ ≤ 4 * (2 * x ^ ρ.re) / x ^ (2 * v) := by
          apply div_le_div₀ (by positivity) (by linarith) hx2v h3
      _ = 8 * x ^ ρ.re / x ^ (2 * v) := by ring
  have hsum1 : ∑ ρ ∈ S, (zmult ρ : ℝ) * ‖Wk x δ ρ‖ ≤
      8 * x ^ (1 - 2 * v) * ∑ ρ ∈ Zf V, (zmult ρ : ℝ) * x ^ (ρ.re - 1) := by
    calc _ ≤ ∑ ρ ∈ S, (zmult ρ : ℝ) * (8 * x ^ (1 - 2 * v) * x ^ (ρ.re - 1)) := sum_le_sum hterm
      _ = 8 * x ^ (1 - 2 * v) * ∑ ρ ∈ S, (zmult ρ : ℝ) * x ^ (ρ.re - 1) := by
          rw [mul_sum]; apply sum_congr rfl; intros; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_le_sum_of_subset_of_nonneg (fun ρ hρ => (hS ρ hρ).1)
            (fun _ _ _ => by positivity)
  set E := (C1 + C2) * Real.log x ^ (B + 1) * x ^ (2 * v - 53 / 100) with hE
  have hE0 : 0 ≤ E := by positivity
  have hZV : ∀ ρ ∈ Zf V, 0 < ρ.re ∧ ρ.re < 1 := fun ρ hρ => by
    obtain ⟨_, h1, h2, _⟩ := mem_zeroSet_of_mem_Zf hρ; exact ⟨h1, h2⟩
  have hb : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      x ^ (s - 1) * ∑ ρ ∈ (Zf V).filter (fun ρ => s ≤ ρ.re), (zmult ρ : ℝ) ≤ E := by
    intro s hs0 hs1
    have hxs : 0 ≤ x ^ (s - 1) := Real.rpow_nonneg hx0.le _
    have hxe : 0 ≤ x ^ (2 * v - 53 / 100) := Real.rpow_nonneg hx0.le _
    have hlB : 0 ≤ Real.log x ^ (B + 1) := pow_nonneg hlogx0 _
    rcases le_or_gt (1 / 2) s with hs | hs
    · have hz := hZD s hs hs1
      have hpow : x ^ (s - 1) * V ^ (A * (1 - s)) ≤ x ^ (2 * v - 53 / 100) := by
        rw [hV, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
        apply Real.rpow_le_rpow_of_exponent_le hx1
        rcases le_or_gt (w * A) 1 with hwA | hwA
        · nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hwA)]
        · have hwA' : w * A ≤ w * (18 / 5) := mul_le_mul_of_nonneg_left hA (by linarith)
          nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1 - s ≤ 1 / 2)
            (by linarith : (0 : ℝ) ≤ w * A - 1)]
      have hLB : Real.log V ^ B ≤ Real.log x ^ (B + 1) :=
        le_trans (pow_le_pow_left₀ hlogV0 hlogVx B) (pow_le_pow_right₀ hlx (by omega))
      calc x ^ (s - 1) * ∑ ρ ∈ (Zf V).filter (fun ρ => s ≤ ρ.re), (zmult ρ : ℝ)
          ≤ x ^ (s - 1) * (C2 * V ^ (A * (1 - s)) * Real.log V ^ B) :=
            mul_le_mul_of_nonneg_left hz hxs
        _ = C2 * (x ^ (s - 1) * V ^ (A * (1 - s))) * Real.log V ^ B := by ring
        _ ≤ C2 * x ^ (2 * v - 53 / 100) * Real.log x ^ (B + 1) := by gcongr
        _ ≤ E := by
            rw [hE]
            have : 0 ≤ C1 * x ^ (2 * v - 53 / 100) * Real.log x ^ (B + 1) := by positivity
            nlinarith
    · have hss : ∑ ρ ∈ (Zf V).filter (fun ρ => s ≤ ρ.re), (zmult ρ : ℝ) ≤
          ∑ ρ ∈ Zf V, (zmult ρ : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      have hpow : x ^ (s - 1) * V ≤ x ^ (2 * v - 53 / 100) := by
        rw [hV, ← Real.rpow_add hx0]
        apply Real.rpow_le_rpow_of_exponent_le hx1
        linarith
      have hLx : Real.log V ≤ Real.log x ^ (B + 1) :=
        le_trans hlogVx (by
          have := pow_le_pow_right₀ hlx (show 1 ≤ B + 1 by omega)
          rwa [pow_one] at this)
      calc _ ≤ x ^ (s - 1) * (C1 * V * Real.log V) := mul_le_mul_of_nonneg_left (hss.trans hNT) hxs
        _ = C1 * (x ^ (s - 1) * V) * Real.log V := by ring
        _ ≤ C1 * x ^ (2 * v - 53 / 100) * Real.log x ^ (B + 1) := by gcongr
        _ ≤ E := by
            rw [hE]
            have : 0 ≤ C2 * x ^ (2 * v - 53 / 100) * Real.log x ^ (B + 1) := by positivity
            nlinarith
  have hlc := zero_sum_le_gen (Zf V) zmult hx1 hJ hJx hE0 hZV hb
  calc _ ≤ _ := hsum1
    _ ≤ 8 * x ^ (1 - 2 * v) * ((J + 1) * (Real.exp 1 * E)) :=
        mul_le_mul_of_nonneg_left hlc (by positivity)
    _ = _ := by ring

/-- Cover the high zeros `x^{27/100} < |γ| ≤ x^{53/100}` by the 26 blocks `j ∈ [28, 53]`. -/
lemma cover_sum {x T : ℝ} (hx : 1 < x) (hT : T = x ^ (53 / 100 : ℝ)) (f : ℂ → ℝ) (P : ℕ → ℝ)
    (hblock : ∀ j ∈ (Icc 28 53 : Finset ℕ), ∀ S : Finset ℂ,
      (∀ ρ ∈ S, ρ ∈ Zf (x ^ (((j : ℝ) - 1) / 100 + 1 / 100)) ∧
        x ^ (((j : ℝ) - 1) / 100) < |ρ.im|) → ∑ ρ ∈ S, f ρ ≤ P j) :
    ∑ ρ ∈ (Zf T).filter (fun ρ => ¬ |ρ.im| ≤ x ^ (27 / 100 : ℝ)), f ρ ≤ ∑ j ∈ (Icc 28 53 : Finset ℕ), P j := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx
  set S2 := (Zf T).filter (fun ρ => ¬ |ρ.im| ≤ x ^ (27 / 100 : ℝ)) with hS2
  let g : ℂ → ℕ := fun ρ => ⌈100 * (Real.log |ρ.im| / Real.log x)⌉₊
  have hlogrpow : ∀ a : ℝ, Real.log (x ^ a) = a * Real.log x := fun a => Real.log_rpow hx0 a
  have key : ∀ ρ ∈ S2, 0 < |ρ.im| ∧ 27 / 100 < Real.log |ρ.im| / Real.log x ∧
      Real.log |ρ.im| / Real.log x ≤ 53 / 100 := by
    intro ρ hρ
    obtain ⟨hρT, hnot⟩ := mem_filter.mp hρ
    have hlt : x ^ (27 / 100 : ℝ) < |ρ.im| := lt_of_not_ge hnot
    have hpos : 0 < |ρ.im| := lt_trans (Real.rpow_pos_of_pos hx0 _) hlt
    obtain ⟨_, _, _, hle⟩ := mem_zeroSet_of_mem_Zf hρT
    rw [hT] at hle
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hx0 _) hlt
    have h2 := Real.log_le_log hpos hle
    rw [hlogrpow] at h1 h2
    refine ⟨hpos, ?_, ?_⟩
    · rw [lt_div_iff₀ hlx]; exact h1
    · rw [div_le_iff₀ hlx]; exact h2
  have hmaps : ∀ ρ ∈ S2, g ρ ∈ Icc 28 53 := by
    intro ρ hρ
    obtain ⟨_, h1, h2⟩ := key ρ hρ
    rw [mem_Icc]
    constructor
    · have : 27 < g ρ := Nat.lt_ceil.mpr (by push_cast; linarith)
      omega
    · exact Nat.ceil_le.mpr (by push_cast; linarith)
  rw [← sum_fiberwise_of_maps_to hmaps]
  apply sum_le_sum
  intro j hj
  apply hblock j hj
  intro ρ hρ
  obtain ⟨hρS2, hg⟩ := mem_filter.mp hρ
  obtain ⟨hpos, h1, h2⟩ := key ρ hρS2
  set r := Real.log |ρ.im| / Real.log x with hr
  have hr0 : 0 ≤ 100 * r := by linarith
  have hrj : 100 * r ≤ j := by rw [← hg]; exact Nat.le_ceil _
  have hjr : (j : ℝ) < 100 * r + 1 := by rw [← hg]; exact Nat.ceil_lt_add_one hr0
  have hrl : r * Real.log x = Real.log |ρ.im| := by rw [hr]; field_simp
  have hj53 : (j : ℝ) ≤ 53 := by exact_mod_cast (mem_Icc.mp hj).2
  rw [show ((j : ℝ) - 1) / 100 + 1 / 100 = (j : ℝ) / 100 by ring]
  constructor
  · have hUT : x ^ ((j : ℝ) / 100) ≤ T := by
      rw [hT]; exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
    apply Zf_filter_subset hUT
    rw [mem_filter]
    refine ⟨(mem_filter.mp hρS2).1, ?_⟩
    rw [← Real.log_le_log_iff hpos (Real.rpow_pos_of_pos hx0 _), hlogrpow, ← hrl]
    nlinarith
  · rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hx0 _) hpos, hlogrpow, ← hrl]
    nlinarith

/-- The block bound with the raw `PieceNT`/`PieceZD` data. -/
lemma high_P {x δ : ℝ} {J : ℕ} (hx1 : 1 < x) (hlx : 1 ≤ Real.log x)
    (hU2 : 2 ≤ x ^ (27 / 100 : ℝ)) (hJ1 : 1 ≤ J) (hJx : Real.log x ≤ J) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 10) {C1 C2 C1p C2p A : ℝ} {B : ℕ} (hC1b : 0 ≤ C1p) (hC2b : 0 ≤ C2p)
    (hA : A ≤ 18 / 5) (hC1a : C1 ≤ C1p) (hC2a : C2 ≤ C2p)
    (hC1 : ∀ T : ℝ, 2 ≤ T → ∑ ρ ∈ Zf T, (zmult ρ : ℝ) ≤ C1 * T * Real.log T)
    (hC2 : ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
      ∑ ρ ∈ (Zf T).filter (fun ρ => σ ≤ ρ.re), (zmult ρ : ℝ) ≤
        C2 * T ^ (A * (1 - σ)) * Real.log T ^ B) :
    ∀ j ∈ (Icc 28 53 : Finset ℕ), ∀ S : Finset ℂ,
      (∀ ρ ∈ S, ρ ∈ Zf (x ^ (((j : ℝ) - 1) / 100 + 1 / 100)) ∧
        x ^ (((j : ℝ) - 1) / 100) < |ρ.im|) →
      ∑ ρ ∈ S, (zmult ρ : ℝ) * ‖Wk x δ ρ‖ ≤
        8 * ((J + 1) * (Real.exp 1 * ((C1p + C2p) * Real.log x ^ (B + 1) *
          x ^ (47 / 100 : ℝ)))) := by
  have hx0 : 0 < x := by linarith
  intro j hj S hS
  have hj' := mem_Icc.mp hj
  have hj28 : (28 : ℝ) ≤ j := by exact_mod_cast hj'.1
  have hj53 : (j : ℝ) ≤ 53 := by exact_mod_cast hj'.2
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = ((j : ℝ) - 1) / 100 := ⟨_, rfl⟩
  rw [← hv] at hS
  have hv1 : 27 / 100 ≤ v := by rw [hv]; linarith
  have hv2 : v ≤ 52 / 100 := by rw [hv]; linarith
  have hV2 : 2 ≤ x ^ (v + 1 / 100) :=
    le_trans hU2 (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith))
  have hV1 : 1 ≤ x ^ (v + 1 / 100) := le_trans (by norm_num) hV2
  have hlogV0 : 0 ≤ Real.log (x ^ (v + 1 / 100)) := Real.log_nonneg hV1
  have hV0 : 0 ≤ x ^ (v + 1 / 100) := le_trans (by norm_num) hV2
  have hNT' : ∑ ρ ∈ Zf (x ^ (v + 1 / 100)), (zmult ρ : ℝ) ≤
      C1p * x ^ (v + 1 / 100) * Real.log (x ^ (v + 1 / 100)) :=
    le_trans (hC1 _ hV2) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC1a hV0) hlogV0)
  have hZD'' : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
      ∑ ρ ∈ (Zf (x ^ (v + 1 / 100))).filter (fun ρ => σ ≤ ρ.re), (zmult ρ : ℝ) ≤
        C2p * (x ^ (v + 1 / 100)) ^ (A * (1 - σ)) * Real.log (x ^ (v + 1 / 100)) ^ B :=
    fun σ h1 h2 => le_trans (hC2 _ hV2 σ h1 h2) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC2a (Real.rpow_nonneg hV0 _))
      (pow_nonneg hlogV0 _))
  have hb := block_le hx1 hlx hJ1 hJx hv1 hv2 hδ0 hδ1 hC1b hC2b hA hNT' hZD'' S hS
  have hcomb : x ^ (2 * v - 53 / 100) * x ^ (1 - 2 * v) = x ^ (47 / 100 : ℝ) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  calc _ ≤ _ := hb
    _ = 8 * ((J + 1) * (Real.exp 1 * ((C1p + C2p) * Real.log x ^ (B + 1) *
          (x ^ (2 * v - 53 / 100) * x ^ (1 - 2 * v))))) := by ring
    _ = _ := by rw [hcomb]

lemma pow4_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) : (1 + δ) ^ 4 ≤ 1 + 10 * δ := by
  have hd2 : δ * δ ≤ δ / 10 := by nlinarith
  have hd3 : δ * δ * δ ≤ δ / 10 := by nlinarith
  have hd4 : δ * δ * δ * δ ≤ δ / 10 := by nlinarith
  have e : (1 + δ) ^ 4 = 1 + 4 * δ + 6 * (δ * δ) + 4 * (δ * δ * δ) + δ * δ * δ * δ := by ring
  rw [e]; linarith

set_option maxHeartbeats 1000000 in
/-- Ingham's short-interval theorem (θ = 37/50) from the smoothed explicit formula and the other pieces. -/
theorem PsiSP_of_piecesW (hEF : PieceEFw) (hNT : PieceNT) (hZD : PieceZD) (hZFR : PieceZFR) :
    PsiSP := by
  obtain ⟨A', B', C', hA', hZD'⟩ := ZD_full hNT hZD
  have hlow := low_sum hA' hZD' (ZFR_family hZFR)
  obtain ⟨CE, hCE⟩ := hEF
  obtain ⟨C1, hC1⟩ := hNT
  obtain ⟨A, B, C2, hA, hC2⟩ := hZD
  obtain ⟨C1p, hC1p⟩ : ∃ c : ℝ, c = max C1 0 := ⟨_, rfl⟩
  obtain ⟨C2p, hC2p⟩ : ∃ c : ℝ, c = max C2 0 := ⟨_, rfl⟩
  obtain ⟨CEp, hCEp⟩ : ∃ c : ℝ, c = max CE 0 := ⟨_, rfl⟩
  have hC1a : C1 ≤ C1p := hC1p ▸ le_max_left _ _
  have hC1b : 0 ≤ C1p := hC1p ▸ le_max_right _ _
  have hC2a : C2 ≤ C2p := hC2p ▸ le_max_left _ _
  have hC2b : 0 ≤ C2p := hC2p ▸ le_max_right _ _
  have hCEa : CE ≤ CEp := hCEp ▸ le_max_left _ _
  have hCEb : 0 ≤ CEp := hCEp ▸ le_max_right _ _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = CEp + 1872 * (C1p + C2p) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have ev1 : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ (27 / 100 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop 2
  have ev2 : ∀ᶠ x : ℝ in atTop, 3 ≤ x ^ (53 / 100 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop 3
  have ev3 : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x := tendsto_log_atTop.eventually_ge_atTop 1
  have ev4 : ∀ᶠ x : ℝ in atTop, 2 ≤ x := eventually_ge_atTop 2
  have ev5 : ∀ᶠ x : ℝ in atTop, ‖Real.log x ^ (((B + 2 : ℕ)) : ℝ)‖ ≤
      (3 / (400 * (K + 1))) * ‖x ^ (1 / 100 : ℝ)‖ :=
    (isLittleO_log_rpow_rpow_atTop _ (by norm_num)).bound (by positivity)
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hlow.and (ev1.and (ev2.and (ev3.and (ev4.and ev5)))))
  refine ⟨3 / 40, by norm_num, X, ?_⟩
  intro x hxX y hy1 hy2
  obtain ⟨hlowx, hU2, hT3, hlx, hx2, hlog5⟩ := hX x hxX
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlx0 : 0 ≤ Real.log x := by linarith
  set U := x ^ (27 / 100 : ℝ) with hU
  set T := x ^ (53 / 100 : ℝ) with hT
  have hUT : U ≤ T := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
  have hTx : T ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1.le (show (53 / 100 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hy0 : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hy1
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = y / (10 * x) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 / 10 := by rw [hδ, div_le_iff₀ (by positivity)]; linarith
  have hδx : 10 * x * δ = y := by rw [hδ]; field_simp
  have hEFx := hCE x hx2 δ hδ0 hδ1 T hT3 hTx
  set Sw := ∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1),
    (ArithmeticFunction.vonMangoldt n : ℝ) * gw x δ n with hSw
  set Mm := δ * x * ((1 + δ) ^ 3 - 1) with hMm
  -- size of the main term
  have hδ2 : x ^ (48 / 100 : ℝ) / 100 ≤ δ ^ 2 * x := by
    have e1 : x * x ^ (48 / 100 : ℝ) = x ^ (37 / 50 : ℝ) * x ^ (37 / 50 : ℝ) := by
      rw [← Real.rpow_add hx0, show (37 / 50 : ℝ) + 37 / 50 = 1 + 48 / 100 by norm_num,
        Real.rpow_add hx0, Real.rpow_one]
    have hyy : x ^ (37 / 50 : ℝ) * x ^ (37 / 50 : ℝ) ≤ y * y :=
      mul_le_mul hy1 hy1 (Real.rpow_nonneg hx0.le _) hy0.le
    have e2 : δ ^ 2 * x = y * y / (100 * x) := by rw [hδ]; field_simp; ring
    rw [e2, le_div_iff₀ (by positivity)]
    nlinarith
  have hMm3 : 3 * δ ^ 2 * x ≤ Mm := by
    have h3 : 3 * δ ≤ (1 + δ) ^ 3 - 1 := by nlinarith [sq_nonneg δ, pow_pos hδ0 3]
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ δ * x)
    rw [hMm]; nlinarith
  have hMm0 : 0 ≤ Mm := by nlinarith [sq_nonneg δ]
  set J := ⌈Real.log x⌉₊ with hJdef
  have hlogx : 0 < Real.log x := by linarith
  have hJ1 : 1 ≤ J := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hlogx)
  have hJx : Real.log x ≤ J := Nat.le_ceil _
  have hJlt : (J : ℝ) < Real.log x + 1 := Nat.ceil_lt_add_one hlogx.le
  -- low zeros
  have hZ1 : ∑ ρ ∈ (Zf T).filter (fun ρ => |ρ.im| ≤ U), (zmult ρ : ℝ) * ‖Wk x δ ρ‖ ≤ Mm / 4 := by
    have hl := hlowx T hUT
    calc _ ≤ ∑ ρ ∈ (Zf T).filter (fun ρ => |ρ.im| ≤ U), (zmult ρ : ℝ) * (Mm * x ^ (ρ.re - 1)) := by
          apply sum_le_sum; intro ρ hρ
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          obtain ⟨_, h1, h2, _⟩ := mem_zeroSet_of_mem_Zf (mem_filter.mp hρ).1
          exact Wk_le_main hx0 hδ0.le h1 h2.le
      _ = Mm * ∑ ρ ∈ (Zf T).filter (fun ρ => |ρ.im| ≤ U), (zmult ρ : ℝ) * x ^ (ρ.re - 1) := by
          rw [mul_sum]; apply sum_congr rfl; intros; ring
      _ ≤ Mm * (1 / 4) := mul_le_mul_of_nonneg_left hl hMm0
      _ = Mm / 4 := by ring
  -- high zeros
  have hP := high_P hx1 hlx hU2 hJ1 hJx hδ0 hδ1 hC1b hC2b hA hC1a hC2a hC1 hC2
  have hZ2 := cover_sum hx1 hT (fun ρ => (zmult ρ : ℝ) * ‖Wk x δ ρ‖) _ hP
  have hc : (((Icc 28 53 : Finset ℕ)).card : ℝ) = 26 := by simp
  rw [sum_const, nsmul_eq_mul, hc] at hZ2
  have hJ3 : (J : ℝ) + 1 ≤ 3 * Real.log x := by linarith
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; norm_num at this; linarith
  beta_reduce at hZ2
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (C1p + C2p) * Real.log x ^ (B + 1) * x ^ (47 / 100 : ℝ) :=
    ⟨_, rfl⟩
  rw [← hQ] at hZ2
  have hq : 0 ≤ Q := by rw [hQ]; positivity
  have hstep : ((J : ℝ) + 1) * (Real.exp 1 * Q) ≤ (3 * Real.log x) * (3 * Q) :=
    mul_le_mul hJ3 (mul_le_mul_of_nonneg_right he3 hq) (mul_nonneg (Real.exp_pos 1).le hq)
      (by linarith)
  have hQ' : 26 * (8 * ((3 * Real.log x) * (3 * Q))) =
      1872 * (C1p + C2p) * Real.log x ^ (B + 2) * x ^ (47 / 100 : ℝ) := by rw [hQ]; ring
  have hZ2' : ∑ ρ ∈ (Zf T).filter (fun ρ => ¬ |ρ.im| ≤ U), (zmult ρ : ℝ) * ‖Wk x δ ρ‖ ≤
      1872 * (C1p + C2p) * Real.log x ^ (B + 2) * x ^ (47 / 100 : ℝ) := by
    rw [← hQ']; linarith
  -- explicit-formula error
  have hxT : x / T = x ^ (47 / 100 : ℝ) := by
    rw [div_eq_iff (by positivity), hT, ← Real.rpow_add hx0]; norm_num
  have hE : CE * x * Real.log x ^ 2 / T ≤ CEp * Real.log x ^ (B + 2) * x ^ (47 / 100 : ℝ) := by
    have hxT0 : 0 ≤ x / T := by positivity
    have hl2 : Real.log x ^ 2 ≤ Real.log x ^ (B + 2) := pow_le_pow_right₀ hlx (by omega)
    calc CE * x * Real.log x ^ 2 / T = CE * (x / T) * Real.log x ^ 2 := by ring
      _ ≤ CEp * (x / T) * Real.log x ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCEa hxT0) (by positivity)
      _ ≤ CEp * (x / T) * Real.log x ^ (B + 2) :=
          mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = CEp * Real.log x ^ (B + 2) * x ^ (47 / 100 : ℝ) := by rw [hxT]; ring
  have hsmall : K * Real.log x ^ (B + 2) * x ^ (47 / 100 : ℝ) ≤ 3 / 400 * x ^ (48 / 100 : ℝ) := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlx0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Real.rpow_natCast] at hlog5
    have hx47 : 0 ≤ x ^ (47 / 100 : ℝ) := Real.rpow_nonneg hx0.le _
    have hmul : x ^ (1 / 100 : ℝ) * x ^ (47 / 100 : ℝ) = x ^ (48 / 100 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    have hK1 : K * (3 / (400 * (K + 1))) ≤ 3 / 400 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hx1p : 0 ≤ x ^ (1 / 100 : ℝ) := Real.rpow_nonneg hx0.le _
    calc K * Real.log x ^ (B + 2) * x ^ (47 / 100 : ℝ)
        ≤ K * (3 / (400 * (K + 1)) * x ^ (1 / 100 : ℝ)) * x ^ (47 / 100 : ℝ) := by gcongr
      _ = (K * (3 / (400 * (K + 1)))) * (x ^ (1 / 100 : ℝ) * x ^ (47 / 100 : ℝ)) := by ring
      _ ≤ 3 / 400 * (x ^ (1 / 100 : ℝ) * x ^ (47 / 100 : ℝ)) := by gcongr
      _ = 3 / 400 * x ^ (48 / 100 : ℝ) := by rw [hmul]
  -- assemble
  have hnorm : ‖∑ ρ ∈ Zf T, (zmult ρ : ℂ) * Wk x δ ρ‖ ≤ ∑ ρ ∈ Zf T, (zmult ρ : ℝ) * ‖Wk x δ ρ‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply sum_congr rfl; intro ρ _; rw [norm_mul, Complex.norm_natCast]
  have hsplit := (sum_filter_add_sum_filter_not (Zf T) (fun ρ => |ρ.im| ≤ U)
    (fun ρ => (zmult ρ : ℝ) * ‖Wk x δ ρ‖))
  have hreal : -(CE * x * Real.log x ^ 2 / T) - ∑ ρ ∈ Zf T, (zmult ρ : ℝ) * ‖Wk x δ ρ‖ ≤ Sw - Mm := by
    have h1 : ‖(((Sw - Mm : ℝ)) : ℂ)‖ ≤
        CE * x * Real.log x ^ 2 / T + ‖∑ ρ ∈ Zf T, (zmult ρ : ℂ) * Wk x δ ρ‖ := by
      calc ‖(((Sw - Mm : ℝ)) : ℂ)‖ = ‖((((Sw - Mm : ℝ)) : ℂ) + ∑ ρ ∈ Zf T, (zmult ρ : ℂ) * Wk x δ ρ) -
            ∑ ρ ∈ Zf T, (zmult ρ : ℂ) * Wk x δ ρ‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖(((Sw - Mm : ℝ)) : ℂ) + ∑ ρ ∈ Zf T, (zmult ρ : ℂ) * Wk x δ ρ‖ +
            ‖∑ ρ ∈ Zf T, (zmult ρ : ℂ) * Wk x δ ρ‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [hEFx]
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have := neg_abs_le (Sw - Mm)
    linarith
  have hSwl : Mm / 2 ≤ Sw := by
    have hKe : CE * x * Real.log x ^ 2 / T +
        1872 * (C1p + C2p) * Real.log x ^ (B + 2) * x ^ (47 / 100 : ℝ) ≤
        K * Real.log x ^ (B + 2) * x ^ (47 / 100 : ℝ) := by
      have : K * Real.log x ^ (B + 2) * x ^ (47 / 100 : ℝ) =
          CEp * Real.log x ^ (B + 2) * x ^ (47 / 100 : ℝ) +
            1872 * (C1p + C2p) * Real.log x ^ (B + 2) * x ^ (47 / 100 : ℝ) := by rw [hK]; ring
      linarith [hE]
    linarith
  have hy4 : x * (1 + δ) ^ 4 ≤ x + y := by
    have h4 := pow4_le hδ0 hδ1
    have := mul_le_mul_of_nonneg_left h4 hx0.le
    linarith [hδx]
  have hψ := weighted_le_psi hx0 hδ0 hy4 hy2
  have key : δ * (3 / 20 * y) ≤ δ * (ψ (x + y) - ψ x) := by
    have : δ * (3 / 20 * y) = 3 / 2 * (δ ^ 2 * x) := by rw [← hδx]; ring
    rw [this]; linarith
  have := le_of_mul_le_mul_left key hδ0
  linarith

/-- H2 from the smoothed explicit formula and the other three pieces. -/
theorem H2_of_piecesW (hEF : PieceEFw) (hNT : PieceNT) (hZD : PieceZD) (hZFR : PieceZFR) : H2 :=
  H2_of_PsiSP (PsiSP_of_piecesW hEF hNT hZD hZFR)

end OMA.E1095.H2
end

section
/-! The assembly: smoothed explicit formula (`pieceEFw_of_local`), zero count (`pieceNT_proof`),
and the two hypotheses give ψ in short intervals (`PsiSP_of_piecesW`), hence primes (`SP_of_PsiSP`). -/

theorem OMA.solution : OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H1_R1.H3 := by
  intro hZFR hZD
  obtain ⟨A, B, C, hA, h⟩ := hZD
  refine OMA.E1095.H2.SP_of_PsiSP (OMA.E1095.H2.PsiSP_of_piecesW
    (OMA.E1095.H2.pieceEFw_of_local OMA.E1095.H2.pieceLocal_proof) OMA.E1095.H2.pieceNT_proof
    ⟨A, B, C, hA, fun T hT σ h1 h2 => h T hT σ h1 h2 _ (fun ρ hρ => ?_)⟩ hZFR)
  obtain ⟨hz, hσ⟩ := Finset.mem_filter.mp hρ
  obtain ⟨a, b, c, d⟩ := OMA.E1095.H2.mem_zeroSet_of_mem_Zf hz
  exact ⟨a, b, c, d, hσ⟩
end
