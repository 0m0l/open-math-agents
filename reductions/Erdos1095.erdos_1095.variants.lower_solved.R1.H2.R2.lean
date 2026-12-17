import OMAReductions.R_Erdos1095_erdos_1095_variants_lower_solved_R1
import Mathlib

-- Reduction Erdos1095.erdos_1095.variants.lower_solved.R1.H2.R2 of step Erdos1095.erdos_1095.variants.lower_solved.R1.H2.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-! The step asks for `≫ k^(3/4)` integers `u = w p` in `(k, k + k^(3/4)]` with `p ≤ k` prime and
`2 ≤ w ≤ k^(1/40)`. It follows from primes in short intervals of length `x^(37/50)`
(`short_interval_multiples` below): for each `w`, take the primes in `(k/w, (k + k^(3/4))/w]`, and sum
`1/w` over `2 ≤ w ≤ k^(1/40)`. Primes in such short intervals come from Ingham's method, which needs
a zero-free region (`H1`) and a zero-density estimate (`H2`); the method itself, with the explicit
formula and the zero count, is `H3`. -/

open Filter Real Finset

namespace OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H2_R2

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

theorem main : H1 → H2 → H3 → OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1.H2 := by
  intro h1 h2 h3
  exact short_interval_multiples (h3 h1 h2)

end OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H2_R2
