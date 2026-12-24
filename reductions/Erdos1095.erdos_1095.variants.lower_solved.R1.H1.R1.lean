import OMAReductions.R_Erdos1095_erdos_1095_variants_lower_solved_R1
import Mathlib

-- Reduction Erdos1095.erdos_1095.variants.lower_solved.R1.H1.R1 of step Erdos1095.erdos_1095.variants.lower_solved.R1.H1.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-! The step asks, for large `k` and `k + 1 < n < k^3`, for a prime `p ≤ k` dividing `C(n, k)`.
We split the range at `k^(1.03)`.
* Below `k^(1.03)` (`small_range_of_short_interval_primes`): either `n - k` is small, and the
  non-primes in `(k, n]` are too many for every prime factor of `C(n,k)` to exceed `k`; or an
  Erdős–Lacampagne–Selfridge carry argument applies, with a prime from a short interval of length
  `x^(37/50)`. Such primes come from Ingham's method: `H1` (zero-free region), `H2` (zero density)
  and `H3` (the analytic assembly), exactly as in the reduction of step `R1.H2`.
* From `k^(1.03)` to `k^3` (`moderate_of_split`): if no small prime divides `C(n,k)`, Lucas's
  theorem turns the `≫ k^(3/4)` prime multiples of step `R1.H2` (proved here from the same
  short-interval primes) into that many rational approximations, contradicting Konyagin's
  count `H4`. -/

open Filter Finset

namespace OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H1_R1

/-- Zero-free region beating every multiple of `log log t / log t` (Chudakov 1936; implied by
Vinogradov–Korobov): for every `M`, nontrivial zeros `ρ = β + iγ` with `|γ|` large have
`β ≤ 1 - M log log |γ| / log |γ|`. -/
def H1 : Prop :=
  ∀ M : ℝ, ∃ T0 : ℝ, ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → T0 ≤ |ρ.im| →
    ρ.re ≤ 1 - M * Real.log (Real.log |ρ.im|) / Real.log |ρ.im|

/-- Zero density with exponent `18/5`: for `1/2 ≤ σ ≤ 1` and `T ≥ 2`, the nontrivial zeros of `ζ` with
`|Im ρ| ≤ T` and `Re ρ ≥ σ`, counted with multiplicity, number at most `C T^(A(1-σ)) log^B T`
with `A ≤ 18/5` (Ingham's theorem gives `A = 3`). Stated for every finite set of such zeros. -/
def H2 : Prop :=
  ∃ (A : ℝ) (B : ℕ) (C : ℝ), A ≤ 18 / 5 ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
    ∀ S : Finset ℂ, (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ σ ≤ ρ.re) →
      ∑ ρ ∈ S, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) ≤ C * T ^ (A * (1 - σ)) * Real.log T ^ B

/-- The analytic assembly (Ingham's method): the zero-free region and the zero-density estimate give
primes in short intervals `(x, x + y]`, `x^(37/50) ≤ y ≤ x`, of the expected order `y / log x`. -/
def H3 : Prop :=
  (∀ M : ℝ, ∃ T0 : ℝ, ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → T0 ≤ |ρ.im| →
      ρ.re ≤ 1 - M * Real.log (Real.log |ρ.im|) / Real.log |ρ.im|) →
  (∃ (A : ℝ) (B : ℕ) (C : ℝ), A ≤ 18 / 5 ∧ ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
      ∀ S : Finset ℂ, (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ σ ≤ ρ.re) →
        ∑ ρ ∈ S, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) ≤ C * T ^ (A * (1 - σ)) * Real.log T ^ B) →
  ∃ c : ℝ, 0 < c ∧ ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ y : ℝ, x ^ (37 / 50 : ℝ) ≤ y → y ≤ x →
    c * y / Real.log x ≤ (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ)

/-- Konyagin's lattice-point count on the medium range `k^(1.03) ≤ n < k^3`: for each `d > 0` and
large `k`, fewer than `d k^(3/4)` integers `u ∈ (k, k + k^(3/4)]` admit `v, w` with `2 ≤ w ≤ k^(1/40)`
and `n w < v u ≤ n w + w (u - k)`. -/
def H4 : Prop :=
  ∀ d : ℝ, 0 < d → ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (k : ℝ) ^ (103 / 100 : ℝ) ≤ n → n < k ^ 3 →
    ∀ U : Finset ℕ, (∀ u ∈ U, k < u ∧ (u : ℝ) ≤ k + (k : ℝ) ^ (3 / 4 : ℝ) ∧
      ∃ v w : ℕ, 2 ≤ w ∧ (w : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) ∧
        n * w < v * u ∧ v * u ≤ n * w + w * (u - k)) →
      (U.card : ℝ) < d * (k : ℝ) ^ (3 / 4 : ℝ)

section
open Real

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

theorem short_interval_multiples
    (hSP : ∃ c : ℝ, 0 < c ∧ ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ y : ℝ, x ^ (37 / 50 : ℝ) ≤ y → y ≤ x →
        c * y / Real.log x ≤ (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ)) :
    OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1.H2 := by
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

end

section
open Nat


/-- Lowest-digit carry: if `k/2 < p ≤ k` and some multiple `mp` lies in `(n - k + p, n]`, then `p ∣ C(n,k)`. -/
theorem carry_dvd {k n p m : ℕ} (hp : p.Prime) (hk2 : k < 2 * p) (hpk : p ≤ k)
    (h1 : n + p < k + m * p) (h2 : m * p ≤ n) : p ∣ n.choose k := by
  have hkmod : k % p = k - p := by
    rw [Nat.mod_eq_sub_mod hpk, Nat.mod_eq_of_lt (by omega)]
  have hm : m ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).2 h2
  have hn := Nat.mod_add_div n p
  have hpm : p * m ≤ p * (n / p) := Nat.mul_le_mul_left _ hm
  have e1 : p * m = m * p := mul_comm _ _
  have hlt : n % p < k % p := by rw [hkmod]; omega
  let _ : Fact p.Prime := ⟨hp⟩
  have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  rw [Nat.choose_eq_zero_of_lt hlt, zero_mul] at hmod
  exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod)

/-- A prime in `(x, x+y]` from the `SIP` inequality. -/
theorem sip_prime {e c X : ℝ} (hc : 0 < c)
    (hS : ∀ x : ℝ, X ≤ x → ∀ y : ℝ, x ^ e ≤ y → y ≤ x →
      c * y / Real.log x ≤ (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ))
    {x y : ℝ} (hX : X ≤ x) (hx1 : 1 < x) (hy0 : 0 < y) (hey : x ^ e ≤ y) (hyx : y ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + y := by
  have hpos : 0 < c * y / Real.log x := div_pos (mul_pos hc hy0) (Real.log_pos hx1)
  have hcard := lt_of_lt_of_le hpos (hS x hX y hey hyx)
  have hne : ((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast hcard
  obtain ⟨p, hp⟩ := hne
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  exact ⟨p, hp.2, Nat.lt_of_floor_lt hp.1.1, (Nat.le_floor_iff (by linarith)).1 hp.1.2⟩

theorem prod_Ioc_mul_factorial (k : ℕ) : ∀ n, k ≤ n → (∏ i ∈ Ioc k n, i) * k ! = n ! := by
  intro n hkn
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hkn ih =>
    rw [Finset.prod_Ioc_succ_top hkn, Nat.factorial_succ, ← ih]; ring

/-- If no prime `≤ k` divides `C(n,k)` and `n < (k+1)²`, then `C(n,k)` is at most the product of the primes in `(k, n]`. -/
theorem choose_le_prod_primes {k n : ℕ} (hkn : k ≤ n) (hsq : n < (k + 1) ^ 2)
    (hno : ∀ p, p.Prime → p ≤ k → ¬ p ∣ n.choose k) :
    n.choose k ≤ ∏ p ∈ (Ioc k n).filter Nat.Prime, p := by
  rw [← Nat.prod_pow_factorization_choose n k hkn]
  have hset : (Ioc k n).filter Nat.Prime = (range (n + 1)).filter (fun p => p.Prime ∧ k < p) := by
    ext p; simp only [mem_filter, mem_Ioc, mem_range]; constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h3, h1⟩
    · rintro ⟨h1, h3, h2⟩; exact ⟨⟨h2, by omega⟩, h3⟩
  rw [hset, Finset.prod_filter]
  apply Finset.prod_le_prod'
  intro p _
  by_cases hf : (n.choose k).factorization p = 0
  · rw [hf, pow_zero]
    split_ifs with h
    · exact h.1.one_lt.le
    · exact le_rfl
  · have hmem : p ∈ (n.choose k).primeFactors := by
      rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 hf
    have hpp := Nat.prime_of_mem_primeFactors hmem
    have hdvd := Nat.dvd_of_mem_primeFactors hmem
    have hkp : k < p := by
      by_contra h; exact hno p hpp (by omega) hdvd
    rw [if_pos ⟨hpp, hkp⟩]
    have hsq' : n < p ^ 2 := lt_of_lt_of_le hsq (Nat.pow_le_pow_left hkp 2)
    calc p ^ (n.choose k).factorization p ≤ p ^ 1 :=
          Nat.pow_le_pow_right hpp.pos (Nat.factorization_choose_le_one hsq')
      _ = p := pow_one p

/-- Under the same hypotheses, the non-primes in `(k, n]` give `(k+1)^N ≤ (n-k)!`. -/
theorem nonprime_pow_le {k n : ℕ} (hkn : k ≤ n) (hsq : n < (k + 1) ^ 2)
    (hno : ∀ p, p.Prime → p ≤ k → ¬ p ∣ n.choose k) :
    (k + 1) ^ ((Ioc k n).filter (fun i => ¬ i.Prime)).card ≤ (n - k)! := by
  have hPQ := Finset.prod_filter_mul_prod_filter_not (Ioc k n) Nat.Prime (fun i => i)
  have hfac : (∏ i ∈ Ioc k n, i) = n.choose k * (n - k)! := by
    have h1 := prod_Ioc_mul_factorial k n hkn
    have h2 := Nat.choose_mul_factorial_mul_factorial hkn
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k)
    rw [h1, ← h2]; ring
  have hC := choose_le_prod_primes hkn hsq hno
  have hP0 : 0 < ∏ p ∈ (Ioc k n).filter Nat.Prime, p :=
    Finset.prod_pos (fun p hp => (mem_filter.1 hp).2.pos)
  have hQ : (∏ i ∈ (Ioc k n).filter (fun i => ¬ i.Prime), i) ≤ (n - k)! := by
    have : (∏ p ∈ (Ioc k n).filter Nat.Prime, p) * (∏ i ∈ (Ioc k n).filter (fun i => ¬ i.Prime), i)
        ≤ (∏ p ∈ (Ioc k n).filter Nat.Prime, p) * (n - k)! := by
      rw [hPQ, hfac]; exact Nat.mul_le_mul_right _ hC
    exact Nat.le_of_mul_le_mul_left this hP0
  refine le_trans (Finset.pow_card_le_prod _ _ _ (fun i hi => ?_)) hQ
  have := (mem_Ioc.1 (mem_filter.1 hi).1).1
  omega

theorem totient_210 : Nat.totient 210 = 48 := by
  rw [show (210 : ℕ) = 2 * 3 * 5 * 7 by norm_num,
    Nat.totient_mul (by decide), Nat.totient_mul (by decide), Nat.totient_mul (by decide),
    Nat.totient_prime Nat.prime_two, Nat.totient_prime Nat.prime_three,
    Nat.totient_prime Nat.prime_five, Nat.totient_prime (by decide : Nat.Prime 7)]

/-- Primes in `(k, n]` with `k ≥ 210` are coprime to 210, so there are at most `48 ((n-k)/210 + 1)` of them. -/
theorem card_primes_le {k n : ℕ} (hk : 210 ≤ k) (hkn : k ≤ n) :
    ((Ioc k n).filter Nat.Prime).card ≤ 48 * ((n - k) / 210 + 1) := by
  have h := Nat.Ico_filter_coprime_le (a := 210) (k + 1) (n - k) (by norm_num)
  rw [totient_210] at h
  refine le_trans (Finset.card_le_card ?_) h
  intro p hp
  rw [mem_filter, mem_Ioc] at hp
  rw [mem_filter, mem_Ico]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.2).2 ?_)
  intro hd
  have := Nat.le_of_dvd (by norm_num) hd
  omega

set_option maxHeartbeats 1000000 in
theorem small_range_of_short_interval_primes
    (hS : ∃ c : ℝ, 0 < c ∧ ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ y : ℝ, x ^ (37 / 50 : ℝ) ≤ y → y ≤ x →
        c * y / Real.log x ≤ (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ)) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k + 1 < n → (n : ℝ) < (k : ℝ) ^ (103 / 100 : ℝ) →
      ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ p ∣ n.choose k := by
  obtain ⟨c, hc, X, hX⟩ := hS
  have ev1 : ∀ᶠ k : ℕ in atTop, (21 : ℝ) ≤ (k : ℝ) ^ (1 / 5 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 21)
  have ev2 : ∀ᶠ k : ℕ in atTop, max (2 * X) (2 ^ 51 : ℝ) ≤ k :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨F, hF⟩ : ∃ F, (21000)! ≤ F := ⟨_, le_rfl⟩
  filter_upwards [ev1, ev2, eventually_ge_atTop (F + 210)] with k hk5 hkX hkf
  intro n hn1 hn3
  have hfk : ∀ i, i ≤ 21000 → i ! ≤ F := fun i hi => le_trans (Nat.factorial_le hi) hF
  clear hF
  have hkX' : 2 * X ≤ k := le_of_max_le_left hkX
  have hk51 : (2 ^ 51 : ℝ) ≤ k := le_of_max_le_right hkX
  by_contra! hno
  obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
  have hj2 : 2 ≤ j := by omega
  have hK0 : 0 < (k : ℝ) := by linarith [show (0 : ℝ) < 2 ^ 51 by norm_num]
  have hK1 : 1 ≤ (k : ℝ) := by linarith [show (1 : ℝ) ≤ 2 ^ 51 by norm_num]
  -- exponent bookkeeping: b = K^{37/50}, a = K^{3/100}, d = K^{1/5}
  set b : ℝ := (k : ℝ) ^ (37 / 50 : ℝ) with hb
  set a : ℝ := (k : ℝ) ^ (3 / 100 : ℝ) with ha
  set d : ℝ := (k : ℝ) ^ (1 / 5 : ℝ) with hd
  have hb0 : 0 < b := Real.rpow_pos_of_pos hK0 _
  have ha1 : 1 ≤ a := Real.one_le_rpow hK1 (by norm_num)
  have hbad : b * a * a * d = (k : ℝ) := by
    rw [hb, ha, hd, ← Real.rpow_add hK0, ← Real.rpow_add hK0, ← Real.rpow_add hK0]
    norm_num
  have hKa : ((k : ℝ) : ℝ) ^ (103 / 100 : ℝ) = (k : ℝ) * a := by
    rw [ha, show (103 / 100 : ℝ) = 1 + 3 / 100 by norm_num, Real.rpow_add hK0, Real.rpow_one]
  have hba : b * a * a ≤ (k : ℝ) / 21 := by
    rw [le_div_iff₀ (by norm_num)]
    have : 0 ≤ b * a * a := by positivity
    nlinarith
  have hbK : b ≤ (k : ℝ) / 21 := by
    have : b ≤ b * a * a := by
      have h1 : b ≤ b * a := le_mul_of_one_le_right hb0.le ha1
      have h2 : b * a ≤ b * a * a := le_mul_of_one_le_right (by positivity) ha1
      linarith
    linarith
  have hn3' : (k : ℝ) + j < (k : ℝ) * a := by rw [← hKa]; exact_mod_cast hn3
  by_cases hsmall : (j : ℝ) < 2 * b
  · -- counting range
    have hjk : j ≤ k := by
      have : (j : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast this
    have hsq : k + j < (k + 1) ^ 2 := by nlinarith
    have hpow := nonprime_pow_le (by omega) hsq hno
    rw [show k + j - k = j by omega] at hpow
    set N := ((Ioc k (k + j)).filter (fun i => ¬ i.Prime)).card with hN
    by_cases hj0 : j < 21000
    · -- a single even non-prime among k+1, k+2
      have hN1 : 1 ≤ N := by
        rw [hN, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
        rcases Nat.even_or_odd (k + 1) with h | h
        · refine ⟨k + 1, mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by omega⟩, fun hp => ?_⟩⟩
          have := hp.even_iff.1 h; omega
        · have h' : Even (k + 2) := by
            have := h.add_one; simpa [add_assoc] using this
          refine ⟨k + 2, mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by omega⟩, fun hp => ?_⟩⟩
          have := hp.even_iff.1 h'; omega
      have h1 : k + 1 ≤ (k + 1) ^ N := Nat.le_self_pow (by omega) _
      have h2 : j ! ≤ F := hfk j (by omega)
      omega
    · -- 210-sieve count
      have hj21 : 21000 ≤ j := by omega
      have hsplit := Finset.card_filter_add_card_filter_not (s := Ioc k (k + j)) Nat.Prime
      rw [Nat.card_Ioc, show k + j - k = j by omega] at hsplit
      have hpr := card_primes_le (k := k) (n := k + j) (by omega) (by omega)
      rw [show k + j - k = j by omega] at hpr
      have hdiv : (j / 210) * 210 ≤ j := Nat.div_mul_le_self j 210
      -- real form of N ≥ 0.76 j
      have hNr : (76 / 100 : ℝ) * j ≤ N := by
        have e1 : ((Ioc k (k + j)).filter Nat.Prime).card + N = j := hsplit
        have e1r : (((Ioc k (k + j)).filter Nat.Prime).card : ℝ) + N = j := by exact_mod_cast e1
        have e2r : (((Ioc k (k + j)).filter Nat.Prime).card : ℝ) ≤ 48 * ((j / 210 : ℕ) + 1) := by
          exact_mod_cast hpr
        have e3r : ((j / 210 : ℕ) : ℝ) * 210 ≤ j := by exact_mod_cast hdiv
        have e4r : (21000 : ℝ) ≤ j := by exact_mod_cast hj21
        nlinarith
      have hjfac : j ! ≤ j ^ j := Nat.factorial_le_pow j
      have hmain : ((k + 1 : ℕ) : ℝ) ^ N ≤ (j : ℝ) ^ j := by exact_mod_cast le_trans hpow hjfac
      have hj0' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      have hlog := Real.log_le_log (by positivity) hmain
      rw [Real.log_pow, Real.log_pow] at hlog
      have hlogk : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log hK0 (by push_cast; linarith)
      have hlogj : Real.log j < Real.log 2 + 37 / 50 * Real.log (k : ℝ) := by
        have : Real.log j < Real.log (2 * b) := Real.log_lt_log hj0' hsmall
        rwa [Real.log_mul (by norm_num) hb0.ne', hb, Real.log_rpow hK0] at this
      have hlogK51 : 51 * Real.log 2 ≤ Real.log (k : ℝ) := by
        have := Real.log_le_log (by norm_num) hk51
        rwa [Real.log_pow] at this
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hN0 : (0 : ℝ) ≤ N := by positivity
      have hLk : 0 ≤ Real.log (k : ℝ) := by linarith
      -- N log(k+1) ≤ j log j
      have s1 : (76 / 100 : ℝ) * j * Real.log (k : ℝ) ≤ (N : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_right hNr hLk
        nlinarith [mul_le_mul_of_nonneg_left hlogk hN0]
      have s2 : (j : ℝ) * Real.log j < j * (Real.log 2 + 37 / 50 * Real.log (k : ℝ)) :=
        mul_lt_mul_of_pos_left hlogj hj0'
      have s3 : (76 / 100 : ℝ) * j * Real.log (k : ℝ) < j * (Real.log 2 + 37 / 50 * Real.log (k : ℝ)) := by
        linarith
      have s4 : (1 / 50 : ℝ) * Real.log (k : ℝ) < Real.log 2 := by
        by_contra hcon
        push Not at hcon
        nlinarith [mul_le_mul_of_nonneg_left hcon hj0'.le]
      linarith
  · -- SIP range
    push Not at hsmall
    set m := (4 * (k + j) + 5 * k) / (4 * k) with hm
    have hk0 : 0 < k := by omega
    have hdm := Nat.div_add_mod (4 * (k + j) + 5 * k) (4 * k)
    have hmod := Nat.mod_lt (4 * (k + j) + 5 * k) (show 0 < 4 * k by omega)
    rw [← hm] at hdm
    have hm2 : 2 ≤ m := by
      by_contra h
      have : 4 * k * m ≤ 4 * k * 1 := Nat.mul_le_mul_left _ (by omega)
      omega
    have hM2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hJ0 : 0 < (j : ℝ) := by linarith
    have hMlo : 4 * (k : ℝ) * (m : ℝ) ≤ 4 * ((k : ℝ) + (j : ℝ)) + 5 * (k : ℝ) := by
      have : 4 * k * m ≤ 4 * (k + j) + 5 * k := by omega
      exact_mod_cast this
    have hMhi : 4 * ((k : ℝ) + (j : ℝ)) + 5 * (k : ℝ) < 4 * (k : ℝ) * ((m : ℝ) + 1) := by
      have : 4 * (k + j) + 5 * k < 4 * k * (m + 1) := by
        have : 4 * k * (m + 1) = 4 * k * m + 4 * k := by ring
        omega
      exact_mod_cast this
    -- M ≤ 9/4 a, hence 4M² b ≤ K
    have hMa : (m : ℝ) ≤ 9 / 4 * a := by
      have : 4 * (k : ℝ) * (m : ℝ) < 4 * (k : ℝ) * (a + 5 / 4) := by nlinarith
      have := lt_of_mul_lt_mul_left this (by positivity)
      linarith
    have h4M : 4 * (m : ℝ) ^ 2 * b ≤ (k : ℝ) := by
      have hM0 : 0 ≤ (m : ℝ) := by linarith
      have : (m : ℝ) ^ 2 ≤ (9 / 4 * a) ^ 2 := pow_le_pow_left₀ hM0 hMa 2
      nlinarith
    have hMsq : 0 < 4 * (m : ℝ) ^ 2 := by positivity
    set x : ℝ := max ((k : ℝ) / 2) ((j : ℝ) / ((m : ℝ) - 1)) with hx
    set y : ℝ := min ((j : ℝ) / 2) ((k : ℝ) / (4 * (m : ℝ) ^ 2)) with hy
    have hM1 : 0 < (m : ℝ) - 1 := by linarith
    have hxK2 : (k : ℝ) / 2 ≤ x := le_max_left _ _
    have hxJ : (j : ℝ) ≤ ((m : ℝ) - 1) * x := by
      have := le_max_right ((k : ℝ) / 2) ((j : ℝ) / ((m : ℝ) - 1))
      rw [div_le_iff₀ hM1] at this; linarith
    have hy0 : 0 < y := lt_min (by linarith) (div_pos hK0 hMsq)
    have hyK : y * (4 * (m : ℝ) ^ 2) ≤ (k : ℝ) := by
      have := min_le_right ((j : ℝ) / 2) ((k : ℝ) / (4 * (m : ℝ) ^ 2))
      rwa [le_div_iff₀ hMsq] at this
    have hyJ : y ≤ (j : ℝ) / 2 := min_le_left _ _
    have hy0' : 0 ≤ y := hy0.le
    -- key: M (x + y) ≤ K + J and x + y < K
    have hkey : (m : ℝ) * (x + y) ≤ (k : ℝ) + (j : ℝ) ∧ x < (k : ℝ) := by
      rcases le_or_gt ((j : ℝ) / ((m : ℝ) - 1)) ((k : ℝ) / 2) with hc1 | hc1
      · have hxe : x = (k : ℝ) / 2 := max_eq_left hc1
        refine ⟨?_, by rw [hxe]; linarith⟩
        rw [hxe]
        rcases eq_or_lt_of_le hm2 with h | h
        · have : (m : ℝ) = 2 := by rw [← h]; norm_num
          rw [this]; linarith
        · have hM3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
          have : 12 * ((m : ℝ) * y) ≤ (k : ℝ) := by nlinarith
          nlinarith
      · have hxe : x = (j : ℝ) / ((m : ℝ) - 1) := max_eq_right hc1.le
        have hxM : ((m : ℝ) - 1) * x = (j : ℝ) := by rw [hxe]; field_simp
        have hJK : (j : ℝ) + (k : ℝ) / 4 ≤ ((m : ℝ) - 1) * (k : ℝ) := by nlinarith
        have hMy : ((m : ℝ) - 1) * ((m : ℝ) * y) ≤ (k : ℝ) / 4 := by nlinarith
        have hx0 : 0 < x := by rw [hxe]; exact div_pos hJ0 hM1
        constructor
        · -- (M-1)(x + M y) ≤ (M-1) K, so x + M y ≤ K, so M x + M y = J + x + M y ≤ J + K
          have h1 : ((m : ℝ) - 1) * (x + (m : ℝ) * y) ≤ ((m : ℝ) - 1) * (k : ℝ) := by nlinarith
          have h2 : x + (m : ℝ) * y ≤ (k : ℝ) := le_of_mul_le_mul_left h1 hM1
          nlinarith
        · have h1 : ((m : ℝ) - 1) * x < ((m : ℝ) - 1) * (k : ℝ) := by nlinarith
          exact lt_of_mul_lt_mul_left h1 hM1.le
    obtain ⟨hMxy, hxK⟩ := hkey
    have hX' : X ≤ x := by linarith
    have hx1 : 1 < x := by linarith [show (4 : ℝ) ≤ 2 ^ 51 by norm_num]
    have hyx : y ≤ x := by nlinarith
    have hey : x ^ (37 / 50 : ℝ) ≤ y := by
      have h1 : x ^ (37 / 50 : ℝ) ≤ b := Real.rpow_le_rpow (by linarith) hxK.le (by norm_num)
      refine le_trans h1 (le_min (by linarith) ?_)
      rw [le_div_iff₀ hMsq]; linarith
    obtain ⟨p, hp, hxp, hpxy⟩ := sip_prime hc hX hX' hx1 hy0 hey hyx
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by linarith
    have hNK : (k : ℝ) + (j : ℝ) < (k : ℝ) * (m : ℝ) := by linarith
    have hxyK : x + y < (k : ℝ) := by
      by_contra h; push Not at h
      have := mul_le_mul_of_nonneg_left h hm0
      linarith
    have hpk : p ≤ k := by
      have : (p : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this.le
    have hk2 : k < 2 * p := by
      have : (k : ℝ) < 2 * (p : ℝ) := by linarith
      exact_mod_cast this
    have hc1 : k + j + p < k + m * p := by
      have h1 := mul_lt_mul_of_pos_left hxp hM1
      have h2 : ((m : ℝ) - 1) * p = m * p - p := by ring
      have : (k : ℝ) + j + p < k + m * p := by linarith
      exact_mod_cast this
    have hc2 : m * p ≤ k + j := by
      have h1 := mul_le_mul_of_nonneg_left hpxy hm0
      have : (m : ℝ) * p ≤ k + j := by linarith
      exact_mod_cast this
    exact hno p hp hpk (carry_dvd hp hk2 hpk hc1 hc2)

end

section


/-- Lucas: if `p ∤ C(n,k)` then the least base-`p` digit of `n` dominates that of `k`,
which gives the rational approximation (a restatement of the reduction's private lemma). -/
theorem rat_approx {k n p u w : ℕ} (hp : p.Prime)
    (hndvd : ¬ p ∣ n.choose k) (hu : u = w * p) (hw : k / p + 1 = w) :
    ∃ v : ℕ, n * w < v * u ∧ v * u ≤ n * w + w * (u - k) := by
  have hdigit : k % p ≤ n % p := by
    by_contra! h
    let _ : Fact p.Prime := ⟨hp⟩
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
    rw [Nat.choose_eq_zero_of_lt h, zero_mul] at hmod
    exact hndvd (Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod))
  have hk := Nat.mod_add_div k p
  have hn := Nat.mod_add_div n p
  have hlt := Nat.mod_lt n hp.pos
  have hklt := Nat.mod_lt k hp.pos
  refine ⟨n / p + 1, ?_, ?_⟩
  · -- n * w < (n/p + 1) * (w * p)
    have h1 : n < (n / p + 1) * p := by nlinarith
    rw [hu]
    have hw0 : 0 < w := by rw [← hw]; exact Nat.succ_pos _
    calc n * w < ((n / p + 1) * p) * w := Nat.mul_lt_mul_of_pos_right h1 hw0
      _ = (n / p + 1) * (w * p) := by ring
  · -- (n/p+1) * (w*p) ≤ n*w + w*(w*p - k)
    rw [hu]
    subst hw
    have hkp : (k / p + 1) * p = p * (k / p) + p := by ring
    have key : (n / p + 1) * p ≤ n + ((k / p + 1) * p - k) := by
      have : (k / p + 1) * p - k = p - k % p := by
        rw [hkp]; omega
      rw [this]
      have hnp : (n / p + 1) * p = p * (n / p) + p := by ring
      rw [hnp]; omega
    calc (n / p + 1) * ((k / p + 1) * p) = (k / p + 1) * ((n / p + 1) * p) := by ring
      _ ≤ (k / p + 1) * (n + ((k / p + 1) * p - k)) := Nat.mul_le_mul_left _ key
      _ = n * (k / p + 1) + (k / p + 1) * ((k / p + 1) * p - k) := by
        rw [Nat.mul_add, mul_comm (k / p + 1) n]

theorem moderate_of_split
    (hE : ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k + 1 < n → (n : ℝ) < (k : ℝ) ^ (103 / 100 : ℝ) →
      ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ p ∣ n.choose k)
    (hlow : ∀ d : ℝ, 0 < d → ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (k : ℝ) ^ (103 / 100 : ℝ) ≤ n → n < k ^ 3 →
        ∀ U : Finset ℕ, (∀ u ∈ U, k < u ∧ (u : ℝ) ≤ k + (k : ℝ) ^ (3 / 4 : ℝ) ∧
          ∃ v w : ℕ, 2 ≤ w ∧ (w : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) ∧
            n * w < v * u ∧ v * u ≤ n * w + w * (u - k)) →
          (U.card : ℝ) < d * (k : ℝ) ^ (3 / 4 : ℝ))
    (h2 : OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1.H2) : OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1.H1 := by
  obtain ⟨d, hd, hdense⟩ := h2
  filter_upwards [hE, hdense, hlow d hd] with k hEk hdk hlk
  intro n hn1 hn3
  by_cases hsmall : (n : ℝ) < (k : ℝ) ^ (103 / 100 : ℝ)
  · exact hEk n hn1 hsmall
  · by_contra! hno
    obtain ⟨U, hcard, hU⟩ := hdk
    refine (not_lt_of_ge hcard) (hlk n (le_of_not_gt hsmall) hn3 U ?_)
    intro u hu
    obtain ⟨hku, hub, p, w, hp, hpk, hw, hwb, hprod, hquot⟩ := hU u hu
    obtain ⟨v, hv, hv'⟩ := rat_approx hp (hno p hp hpk) hprod hquot
    exact ⟨hku, hub, v, w, hw, hwb, hv, hv'⟩

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1.H1 := by
  intro h1 h2 h3 h4
  have hS := h3 h1 h2
  exact moderate_of_split (small_range_of_short_interval_primes hS) h4
    (short_interval_multiples hS)

end OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H1_R1
