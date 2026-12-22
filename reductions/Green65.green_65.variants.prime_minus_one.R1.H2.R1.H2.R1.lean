import OMAReductions.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1

-- Reduction Green65.green_65.variants.prime_minus_one.R1.H2.R1.H2.R1 of step Green65.green_65.variants.prime_minus_one.R1.H2.R1.H2
-- Credit: @chikchikchak

/-!
Split of Green's Lemma 15.2 (B. Green, On Sarkozy's theorem for shifted primes, arXiv:2206.08001,
J. Amer. Math. Soc. 37 (2024)), in the form of step R1.H2.R1.H2 (any real trigonometric polynomial f,
weight w of Proposition 12.1). `Λs` is the real part of Lambda_sharp = Lambda_{sharp, T, 1/48}, spelled out
exactly as in step R1.H2.R1.H2, and `Λ'(m) = log m` on primes, `0` otherwise.

* H1 is Green's Proposition 4.6 (the Fourier approximation property, Section 5) with Q = T, read on the
  shifted range (L, N]: the sum over L < n ≤ N of (Λ' - Λs)(n + 1) e(γ n) is e(-γ) times the difference of
  the sums of Proposition 4.6 up to K = N + 1 and K = L + 1. Both K are at least N^(1/2), so T ≤ N^(1/120)
  gives T ≤ K^(1/48), the condition Q ≤ K^(sigma) of Proposition 4.6 with sigma = 1/48.
* H2 is the pointwise bound (lam-sharp-ptwise) of Section 6: |Lambda_sharp(m)| << tau(m) log^3 T times
  1 + sum over the zeros rho of m^(Re rho - 1). With the crude count J << T of (crude-J) (Jutila's estimate)
  this is << N^o(1) T for all m ≤ N + 1; for m > N^(1/2) the sum over zeros is O(1) by Lemma
  crude-zero-density at scale N^(1/2) (T ≤ N^(1/120) ≤ (N^(1/2))^(1/9)). Both bounds absorb log m.
* `main` is the argument of Lemma 15.2: split at L = ceil(N^(1/2)); for n ≤ L use the explicit weight
  (the sum of w(n) over n ≤ L is ≤ 3 N^(3/4)); for n > L write w = v + (w - v) with Proposition 12.1 (6)
  at X = T^(1/12), bound the v part with H2, and for the rest swap the finite sum with the integral and
  expand f(n) cos(2 pi n theta) into four exponentials per frequency before applying H1.
-/

namespace OMA.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1_H2_R1

open Real Finset Filter
open scoped FourierTransform ComplexConjugate Nat ArithmeticFunction.Moebius

-- Green, Proposition 4.6 with Q = T, on the shifted range (L, N].
def H1 : Prop := ∀ ε > (0 : ℝ), ∃ D : ℝ, ∀ᶠ N : ℕ in atTop,
    ∀ T : ℝ, 1 ≤ T → T ≤ (N : ℝ) ^ (1 / 120 : ℝ) →
    ∀ Λs : ℕ → ℝ,
      (∀ m : ℕ, Λs m = ((∑ q ∈ Icc 1 ⌊T⌋₊, (μ q / φ q : ℂ) * ∑ a ∈ range q with a.Coprime q, (𝐞 (a * m / q) : ℂ)) -
        ∑ q ∈ range ⌊T⌋₊, ∑ᶠ χ ∈ {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive},
          ∑ᶠ ρ ∈ {ρ | χ.LFunction ρ = 0 ∧ 47 / 48 ≤ ρ.re ∧ |ρ.im| ≤ T},
            (analyticOrderAt χ.LFunction ρ).toNat * (m : ℂ) ^ (ρ - 1) *
            ∑ r ∈ Icc 1 ((q + 1) * ⌊T⌋₊) with q + 1 ∣ r, ∑ b ∈ range r with b.Coprime r,
              χ b * μ (r / (q + 1)) * conj (χ (r / (q + 1) : ℕ)) *
              conj (∑ a ∈ range (q + 1), χ a * (𝐞 (a / (q + 1)) : ℂ)) * 𝐞 (b * m / r) / φ r).re) →
      ∀ L : ℕ, (N : ℝ) ^ (1 / 2 : ℝ) ≤ L → L ≤ N → ∀ γ : ℝ,
        ‖∑ n ∈ Ioc L N, (((if (n + 1).Prime then log ((n + 1 : ℕ) : ℝ) else 0) - Λs (n + 1) : ℝ) : ℂ) *
          (𝐞 (γ * n) : ℂ)‖ ≤ D * (N : ℝ) ^ (1 + ε) * T ^ (-(1 / 6) : ℝ)

-- Green, the pointwise bound (lam-sharp-ptwise) with (crude-J) and Lemma crude-zero-density.
def H2 : Prop := ∀ ε > (0 : ℝ), ∃ D : ℝ, ∀ᶠ N : ℕ in atTop,
    ∀ T : ℝ, 1 ≤ T → T ≤ (N : ℝ) ^ (1 / 120 : ℝ) →
    ∀ Λs : ℕ → ℝ,
      (∀ m : ℕ, Λs m = ((∑ q ∈ Icc 1 ⌊T⌋₊, (μ q / φ q : ℂ) * ∑ a ∈ range q with a.Coprime q, (𝐞 (a * m / q) : ℂ)) -
        ∑ q ∈ range ⌊T⌋₊, ∑ᶠ χ ∈ {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive},
          ∑ᶠ ρ ∈ {ρ | χ.LFunction ρ = 0 ∧ 47 / 48 ≤ ρ.re ∧ |ρ.im| ≤ T},
            (analyticOrderAt χ.LFunction ρ).toNat * (m : ℂ) ^ (ρ - 1) *
            ∑ r ∈ Icc 1 ((q + 1) * ⌊T⌋₊) with q + 1 ∣ r, ∑ b ∈ range r with b.Coprime r,
              χ b * μ (r / (q + 1)) * conj (χ (r / (q + 1) : ℕ)) *
              conj (∑ a ∈ range (q + 1), χ a * (𝐞 (a / (q + 1)) : ℂ)) * 𝐞 (b * m / r) / φ r).re) →
      ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 →
        |(if m.Prime then log (m : ℝ) else 0) - Λs m| ≤ D * (N : ℝ) ^ ε * T ∧
        ((N : ℝ) ^ (1 / 2 : ℝ) < m → |(if m.Prime then log (m : ℝ) else 0) - Λs m| ≤ D * (N : ℝ) ^ ε)

/-- `∑_{n ≤ L} n^(-1/2) ≤ 2 √L`. -/
lemma sum_inv_sqrt_le (L : ℕ) : ∑ n ∈ Ioc 0 L, 1 / √(n : ℝ) ≤ 2 * √(L : ℝ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le L), Nat.cast_succ]
    have h0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have ha : 0 ≤ √(L : ℝ) := Real.sqrt_nonneg _
    have hb : 0 < √((L : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    have hsa : √(L : ℝ) ^ 2 = L := Real.sq_sqrt h0
    have hsb : √((L : ℝ) + 1) ^ 2 = L + 1 := Real.sq_sqrt (by linarith)
    have hab : √(L : ℝ) ≤ √((L : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have key : 1 / √((L : ℝ) + 1) ≤ 2 * √((L : ℝ) + 1) - 2 * √(L : ℝ) := by
      rw [div_le_iff₀ hb]
      nlinarith
    linarith

/-- The explicit weight is at most `√N / √n` once `2 log N ≥ 1`. -/
lemma weight_le (N n : ℕ) (hN : 3 ≤ N) (hn : 1 ≤ n) :
    exp (-(2 * n * log N / N)) / √(2 * n * log N / N) ≤ √(N : ℝ) / √(n : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 1 ≤ log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hN0]
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have := Real.exp_one_lt_d9
    linarith
  have hx : 0 < 2 * n * log N / N := by positivity
  have hsx : 0 < √(2 * n * log N / N) := Real.sqrt_pos.mpr hx
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn0
  have hexp : exp (-(2 * n * log N / N)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc exp (-(2 * n * log N / N)) / √(2 * n * log N / N) ≤ 1 / √(2 * n * log N / N) :=
        div_le_div_of_nonneg_right hexp hsx.le
    _ ≤ √(N : ℝ) / √(n : ℝ) := by
        rw [div_le_div_iff₀ hsx hsn, one_mul, ← Real.sqrt_mul hN0.le]
        apply Real.sqrt_le_sqrt
        rw [mul_div_cancel₀ _ hN0.ne']
        nlinarith

lemma e_mul (x y : ℝ) : (𝐞 x : ℂ) * (𝐞 y : ℂ) = (𝐞 (x + y) : ℂ) := by
  rw [AddChar.map_add_eq_mul, Circle.coe_mul]

lemma e_conj (x : ℝ) : conj ((𝐞 x : ℂ)) = (𝐞 (-x) : ℂ) := by
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

lemma norm_e (x : ℝ) : ‖(𝐞 x : ℂ)‖ = 1 := Circle.norm_coe _

lemma cos_eq_e (x : ℝ) : ((cos (2 * π * x) : ℝ) : ℂ) = ((𝐞 x : ℂ) + (𝐞 (-x) : ℂ)) / 2 := by
  rw [Real.fourierChar_apply, Real.fourierChar_apply, Complex.ofReal_cos, Complex.cos]
  congr 2 <;> push_cast <;> ring_nf

/-- `f(n) cos(2 π n θ)` as four exponentials per frequency. -/
lemma expand (s : Finset ℝ) (b : ℝ → ℂ) (θ : ℝ) (n : ℕ) :
    ((((∑ α ∈ s, b α * (𝐞 (α * n) : ℂ)).re * cos (2 * π * n * θ) : ℝ)) : ℂ) =
      ∑ α ∈ s, (b α / 4 * (𝐞 ((α + θ) * n) : ℂ) + b α / 4 * (𝐞 ((α - θ) * n) : ℂ) +
        conj (b α) / 4 * (𝐞 ((-α + θ) * n) : ℂ) + conj (b α) / 4 * (𝐞 ((-α - θ) * n) : ℂ)) := by
  set z : ℂ := ∑ α ∈ s, b α * (𝐞 (α * n) : ℂ) with hz
  have hre : ((z.re : ℝ) : ℂ) = (z + conj z) / 2 := Complex.re_eq_add_conj z
  have hcos : ((cos (2 * π * n * θ) : ℝ) : ℂ) = ((𝐞 (θ * n) : ℂ) + (𝐞 (-(θ * n)) : ℂ)) / 2 := by
    rw [show 2 * π * (n : ℝ) * θ = 2 * π * (θ * n) by ring]; exact cos_eq_e _
  have hconj : conj z = ∑ α ∈ s, conj (b α) * (𝐞 (-α * n) : ℂ) := by
    rw [hz, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, e_conj, neg_mul]
  rw [Complex.ofReal_mul, hre, hcos, hconj, hz]
  rw [div_mul_div_comm, add_mul, mul_add, mul_add, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, e_mul, e_mul, e_mul, e_mul]
  ring_nf

/-- After the expansion, each frequency contributes at most `‖b α‖ H`. -/
lemma bound_G (s : Finset ℝ) (b : ℝ → ℂ) (θ β : ℝ) (g : ℕ → ℝ) (L N : ℕ) (H : ℝ)
    (hH : ∀ γ : ℝ, ‖∑ n ∈ Ioc L N, ((g n : ℝ) : ℂ) * (𝐞 (γ * n) : ℂ)‖ ≤ H) :
    ‖∑ n ∈ Ioc L N, (((g n * ((∑ α ∈ s, b α * (𝐞 (α * n) : ℂ)).re * cos (2 * π * n * θ)) : ℝ)) : ℂ) *
        (𝐞 (β * n) : ℂ)‖ ≤ (∑ α ∈ s, ‖b α‖) * H := by
  have hterm : ∀ n : ℕ, (((g n * ((∑ α ∈ s, b α * (𝐞 (α * n) : ℂ)).re * cos (2 * π * n * θ)) : ℝ)) : ℂ) *
      (𝐞 (β * n) : ℂ) = ∑ α ∈ s, (b α / 4 * (((g n : ℝ) : ℂ) * (𝐞 ((α + θ + β) * n) : ℂ)) +
        b α / 4 * (((g n : ℝ) : ℂ) * (𝐞 ((α - θ + β) * n) : ℂ)) +
        conj (b α) / 4 * (((g n : ℝ) : ℂ) * (𝐞 ((-α + θ + β) * n) : ℂ)) +
        conj (b α) / 4 * (((g n : ℝ) : ℂ) * (𝐞 ((-α - θ + β) * n) : ℂ))) := by
    intro n
    rw [Complex.ofReal_mul, expand, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h1 : (𝐞 ((α + θ) * n) : ℂ) * (𝐞 (β * n) : ℂ) = 𝐞 ((α + θ + β) * n) := by rw [e_mul]; ring_nf
    have h2 : (𝐞 ((α - θ) * n) : ℂ) * (𝐞 (β * n) : ℂ) = 𝐞 ((α - θ + β) * n) := by rw [e_mul]; ring_nf
    have h3 : (𝐞 ((-α + θ) * n) : ℂ) * (𝐞 (β * n) : ℂ) = 𝐞 ((-α + θ + β) * n) := by rw [e_mul]; ring_nf
    have h4 : (𝐞 ((-α - θ) * n) : ℂ) * (𝐞 (β * n) : ℂ) = 𝐞 ((-α - θ + β) * n) := by rw [e_mul]; ring_nf
    rw [← h1, ← h2, ← h3, ← h4]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0)
  calc ‖∑ α ∈ s, ∑ n ∈ Ioc L N, (b α / 4 * (((g n : ℝ) : ℂ) * (𝐞 ((α + θ + β) * n) : ℂ)) +
        b α / 4 * (((g n : ℝ) : ℂ) * (𝐞 ((α - θ + β) * n) : ℂ)) +
        conj (b α) / 4 * (((g n : ℝ) : ℂ) * (𝐞 ((-α + θ + β) * n) : ℂ)) +
        conj (b α) / 4 * (((g n : ℝ) : ℂ) * (𝐞 ((-α - θ + β) * n) : ℂ)))‖
      ≤ ∑ α ∈ s, ‖∑ n ∈ Ioc L N, (b α / 4 * (((g n : ℝ) : ℂ) * (𝐞 ((α + θ + β) * n) : ℂ)) +
        b α / 4 * (((g n : ℝ) : ℂ) * (𝐞 ((α - θ + β) * n) : ℂ)) +
        conj (b α) / 4 * (((g n : ℝ) : ℂ) * (𝐞 ((-α + θ + β) * n) : ℂ)) +
        conj (b α) / 4 * (((g n : ℝ) : ℂ) * (𝐞 ((-α - θ + β) * n) : ℂ)))‖ := norm_sum_le _ _
    _ ≤ ∑ α ∈ s, ‖b α‖ * H := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        have hb4 : ‖b α / 4‖ = ‖b α‖ / 4 := by rw [norm_div]; norm_num
        have hc4 : ‖conj (b α) / 4‖ = ‖b α‖ / 4 := by rw [norm_div, Complex.norm_conj]; norm_num
        refine norm_add₄_le.trans ?_
        rw [norm_mul, norm_mul, norm_mul, norm_mul, hb4, hc4]
        have := hH ((α + θ + β)); have := hH ((α - θ + β)); have := hH ((-α + θ + β))
        have := hH ((-α - θ + β))
        have hb0 : 0 ≤ ‖b α‖ / 4 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left (hH (α + θ + β)) hb0,
          mul_le_mul_of_nonneg_left (hH (α - θ + β)) hb0,
          mul_le_mul_of_nonneg_left (hH (-α + θ + β)) hb0,
          mul_le_mul_of_nonneg_left (hH (-α - θ + β)) hb0]
    _ = (∑ α ∈ s, ‖b α‖) * H := by rw [Finset.sum_mul]

lemma abs_f_le (s : Finset ℝ) (b : ℝ → ℂ) (n : ℕ) :
    |(∑ α ∈ s, b α * (𝐞 (α * n) : ℂ)).re| ≤ ∑ α ∈ s, ‖b α‖ :=
  (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl
    fun α _ => by rw [norm_mul, norm_e, mul_one])))

/-- The core estimate for one `N`, with all inputs as hypotheses. -/
lemma core (N L : ℕ) (hLN : L ≤ N) (s : Finset ℝ) (b : ℝ → ℂ) (g w v : ℕ → ℝ) (a : ℝ → ℂ)
    (Y A1 A2 V Aint H : ℝ) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hw0 : ∀ n, 0 ≤ w n)
    (hsmall : ∀ n ∈ Ioc 0 L, |g n| ≤ A1) (hlarge : ∀ n ∈ Ioc L N, |g n| ≤ A2)
    (hH : ∀ γ : ℝ, ‖∑ n ∈ Ioc L N, ((g n : ℝ) : ℂ) * (𝐞 (γ * n) : ℂ)‖ ≤ H)
    (ha : MeasureTheory.Integrable a) (hv : ∑ n ∈ Icc 1 N, |v n| ≤ V) (haint : ∫ ξ, ‖a ξ‖ ≤ Aint)
    (hwv : ∀ n ∈ Icc 1 N, ((w n - v n : ℝ) : ℂ) = ∫ ξ, a ξ * (𝐞 ((ξ / Y) * n) : ℂ)) (θ : ℝ) :
    |∑ n ∈ Icc 1 N, g n * (∑ α ∈ s, b α * (𝐞 (α * n) : ℂ)).re * w n * cos (2 * π * n * θ)| ≤
      A1 * (∑ α ∈ s, ‖b α‖) * ∑ n ∈ Ioc 0 L, w n + A2 * (∑ α ∈ s, ‖b α‖) * V +
        Aint * ((∑ α ∈ s, ‖b α‖) * H) := by
  set B := ∑ α ∈ s, ‖b α‖ with hB
  set f : ℕ → ℝ := fun n => (∑ α ∈ s, b α * (𝐞 (α * n) : ℂ)).re with hf
  have hfB : ∀ n, |f n| ≤ B := fun n => abs_f_le s b n
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0)
  have hIcc : Icc 1 N = Ioc 0 N := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hsub : Ioc L N ⊆ Icc 1 N := by
    intro n hn; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢; omega
  rw [hIcc, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le L) hLN]
  -- the range n ≤ L
  have hS1 : |∑ n ∈ Ioc 0 L, g n * f n * w n * cos (2 * π * n * θ)| ≤ A1 * B * ∑ n ∈ Ioc 0 L, w n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hw0 n)]
    have h1 := hsmall n hn
    have h2 := hfB n
    have h3 := Real.abs_cos_le_one (2 * π * n * θ)
    have hwn := hw0 n
    calc |g n| * |f n| * w n * |cos (2 * π * n * θ)| ≤ |g n| * |f n| * w n * 1 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ A1 * B * w n := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) hA1) hwn
  -- the range n > L: split w = v + (w - v)
  have hsplit : ∑ n ∈ Ioc L N, g n * f n * w n * cos (2 * π * n * θ) =
      ∑ n ∈ Ioc L N, g n * f n * v n * cos (2 * π * n * θ) +
        ∑ n ∈ Ioc L N, g n * (f n * cos (2 * π * n * θ)) * (w n - v n) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ => ?_; ring
  have hS2 : |∑ n ∈ Ioc L N, g n * f n * v n * cos (2 * π * n * θ)| ≤ A2 * B * V := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Ioc L N, |g n * f n * v n * cos (2 * π * n * θ)|
        ≤ ∑ n ∈ Ioc L N, A2 * B * |v n| := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [abs_mul, abs_mul, abs_mul]
          have h1 := hlarge n hn
          have h2 := hfB n
          have h3 := Real.abs_cos_le_one (2 * π * n * θ)
          calc |g n| * |f n| * |v n| * |cos (2 * π * n * θ)| ≤ |g n| * |f n| * |v n| * 1 :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
            _ ≤ A2 * B * |v n| := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) hA2) (abs_nonneg _)
      _ = A2 * B * ∑ n ∈ Ioc L N, |v n| := (Finset.mul_sum (Ioc L N) (fun n => |v n|) (A2 * B)).symm
      _ ≤ A2 * B * ∑ n ∈ Icc 1 N, |v n| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ => abs_nonneg _) (mul_nonneg hA2 hB0)
      _ ≤ A2 * B * V := mul_le_mul_of_nonneg_left hv (mul_nonneg hA2 hB0)
  -- the rest: swap the finite sum and the integral
  have hcont : ∀ n : ℕ, Continuous fun ξ : ℝ => (𝐞 ((ξ / Y) * n) : ℂ) := by
    intro n
    exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))
  have hint : ∀ n : ℕ, MeasureTheory.Integrable fun ξ => a ξ * (𝐞 ((ξ / Y) * n) : ℂ) := by
    intro n
    refine ha.mul_bdd (c := 1) (hcont n).aestronglyMeasurable (Filter.Eventually.of_forall
      fun ξ => le_of_eq (norm_e _))
  have hS3 : |∑ n ∈ Ioc L N, g n * (f n * cos (2 * π * n * θ)) * (w n - v n)| ≤ Aint * (B * H) := by
    have hcomplex : ((∑ n ∈ Ioc L N, g n * (f n * cos (2 * π * n * θ)) * (w n - v n) : ℝ) : ℂ) =
        ∫ ξ, a ξ * ∑ n ∈ Ioc L N, (((g n * (f n * cos (2 * π * n * θ))) : ℝ) : ℂ) *
          (𝐞 (ξ / Y * n) : ℂ) := by
      rw [Complex.ofReal_sum]
      have hpt : ∀ n ∈ Ioc L N, (((g n * (f n * cos (2 * π * n * θ)) * (w n - v n)) : ℝ) : ℂ) =
          ∫ ξ, (((g n * (f n * cos (2 * π * n * θ))) : ℝ) : ℂ) * (a ξ * (𝐞 (ξ / Y * n) : ℂ)) := by
        intro n hn
        rw [Complex.ofReal_mul, hwv n (hsub hn), MeasureTheory.integral_const_mul]
      rw [Finset.sum_congr rfl hpt, ← MeasureTheory.integral_finsetSum _
        (fun n _ => (hint n).const_mul _)]
      congr 1
      ext ξ
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    have hG : ∀ ξ : ℝ, ‖∑ n ∈ Ioc L N, (((g n * (f n * cos (2 * π * n * θ))) : ℝ) : ℂ) *
        (𝐞 (ξ / Y * n) : ℂ)‖ ≤ B * H := fun ξ => bound_G s b θ (ξ / Y) g L N H hH
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hcomplex]
    calc ‖∫ ξ, a ξ * ∑ n ∈ Ioc L N, (((g n * (f n * cos (2 * π * n * θ))) : ℝ) : ℂ) *
          (𝐞 (ξ / Y * n) : ℂ)‖ ≤ ∫ ξ, ‖a ξ‖ * (B * H) :=
          MeasureTheory.norm_integral_le_of_norm_le (ha.norm.mul_const _)
            (Filter.Eventually.of_forall fun ξ => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hG ξ) (norm_nonneg _))
      _ = (∫ ξ, ‖a ξ‖) * (B * H) := MeasureTheory.integral_mul_const _ _
      _ ≤ Aint * (B * H) := mul_le_mul_of_nonneg_right haint (mul_nonneg hB0 hH0)
  rw [hsplit]
  calc |∑ n ∈ Ioc 0 L, g n * f n * w n * cos (2 * π * n * θ) +
        (∑ n ∈ Ioc L N, g n * f n * v n * cos (2 * π * n * θ) +
          ∑ n ∈ Ioc L N, g n * (f n * cos (2 * π * n * θ)) * (w n - v n))|
      ≤ |∑ n ∈ Ioc 0 L, g n * f n * w n * cos (2 * π * n * θ)| +
        (|∑ n ∈ Ioc L N, g n * f n * v n * cos (2 * π * n * θ)| +
          |∑ n ∈ Ioc L N, g n * (f n * cos (2 * π * n * θ)) * (w n - v n)|) :=
        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ A1 * B * ∑ n ∈ Ioc 0 L, w n + A2 * B * V + Aint * (B * H) := by linarith

/-- The sum of the explicit weight over `n ≤ ⌈√N⌉` is at most `3 N^(3/4)`. -/
lemma small_weight (N : ℕ) (hN : 3 ≤ N) (w : ℕ → ℝ)
    (hw : ∀ n : ℕ, w n = exp (-(2 * n * log N / N)) / √(2 * n * log N / N)) :
    ∑ n ∈ Ioc 0 ⌈√(N : ℝ)⌉₊, w n ≤ 3 * (N : ℝ) ^ (3 / 4 : ℝ) := by
  set L := ⌈√(N : ℝ)⌉₊ with hL
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hs1 : 1 ≤ √(N : ℝ) := by rw [Real.one_le_sqrt]; exact hN1
  have hLle : (L : ℝ) ≤ 2 * √(N : ℝ) := by
    have := Nat.ceil_lt_add_one (Real.sqrt_nonneg (N : ℝ)); rw [← hL] at this; linarith
  have h1 : ∑ n ∈ Ioc 0 L, w n ≤ ∑ n ∈ Ioc 0 L, √(N : ℝ) * (1 / √(n : ℝ)) := by
    refine Finset.sum_le_sum fun n hn => ?_
    rw [hw n, mul_one_div]
    exact weight_le N n hN (Finset.mem_Ioc.mp hn).1
  rw [← Finset.mul_sum] at h1
  have h2 := sum_inv_sqrt_le L
  have hsq : √(L : ℝ) ≤ √(2 * √(N : ℝ)) := Real.sqrt_le_sqrt hLle
  have hp : (N : ℝ) ^ (3 / 4 : ℝ) = √(N : ℝ) * √(√(N : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
    norm_num
  have h2s : √(2 * √(N : ℝ)) = √2 * √(√(N : ℝ)) := Real.sqrt_mul (by norm_num) _
  have hr2 : √(2 : ℝ) < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos : 0 ≤ √(N : ℝ) * √(√(N : ℝ)) := by positivity
  calc ∑ n ∈ Ioc 0 L, w n ≤ √(N : ℝ) * (2 * √(L : ℝ)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
    _ ≤ √(N : ℝ) * (2 * (√2 * √(√(N : ℝ)))) := by
        rw [← h2s]; gcongr
    _ ≤ 3 * (N : ℝ) ^ (3 / 4 : ℝ) := by
        rw [hp]; nlinarith

/-- Exponent bookkeeping for one `N`. -/
lemma finish (N T B D1 D2 Dw C ε Ws : ℝ) (hN : 1 ≤ N) (hT1 : 1 ≤ T) (hT2 : T ≤ N ^ (1 / 120 : ℝ))
    (hB : 0 ≤ B) (hε : 0 < ε) (hWs0 : 0 ≤ Ws) (hWs : Ws ≤ 3 * N ^ (3 / 4 : ℝ)) :
    |D2| * N ^ (ε / 2) * T * B * Ws + |D2| * N ^ (ε / 2) * B * (|C| * N / T ^ (1 / 12 : ℝ)) +
        |Dw| * N ^ (ε / 2) * T ^ (1 / 12 : ℝ) * (B * (|D1| * N ^ (1 + ε / 2) * T ^ (-(1 / 6) : ℝ))) ≤
      (3 * |D2| + |D2| * |C| + |Dw| * |D1|) * N ^ (1 + ε) * T ^ (-(1 / 12) : ℝ) * B := by
  have hN0 : 0 < N := by linarith
  have hT0 : 0 < T := by linarith
  have hNe : ∀ x y : ℝ, N ^ x * N ^ y = N ^ (x + y) := fun x y => (Real.rpow_add hN0 x y).symm
  have hTe : ∀ x y : ℝ, T ^ x * T ^ y = T ^ (x + y) := fun x y => (Real.rpow_add hT0 x y).symm
  have hNn : ∀ x : ℝ, 0 ≤ N ^ x := fun x => (Real.rpow_pos_of_pos hN0 x).le
  have hTn : ∀ x : ℝ, 0 < T ^ x := fun x => Real.rpow_pos_of_pos hT0 x
  -- T^(13/12) ≤ N^(1/4)
  have hT13 : T ^ (13 / 12 : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
    calc T ^ (13 / 12 : ℝ) ≤ (N ^ (1 / 120 : ℝ)) ^ (13 / 12 : ℝ) :=
          Real.rpow_le_rpow hT0.le hT2 (by norm_num)
      _ = N ^ ((1 / 120 : ℝ) * (13 / 12)) := by rw [← Real.rpow_mul hN0.le]
      _ ≤ N ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hTinv : T ^ (1 / 12 : ℝ) * T ^ (-(1 / 12) : ℝ) = 1 := by rw [hTe]; norm_num
  -- term 1
  have t1 : |D2| * N ^ (ε / 2) * T * B * Ws ≤ 3 * |D2| * N ^ (1 + ε) * T ^ (-(1 / 12) : ℝ) * B := by
    have hk : N ^ (ε / 2) * T * N ^ (3 / 4 : ℝ) ≤ N ^ (1 + ε) * T ^ (-(1 / 12) : ℝ) := by
      have e1 : T = T ^ (13 / 12 : ℝ) * T ^ (-(1 / 12) : ℝ) := by rw [hTe]; norm_num
      have e2 : N ^ (1 + ε) = N ^ (ε / 2) * N ^ (3 / 4 : ℝ) * N ^ (1 / 4 : ℝ) * N ^ (ε / 2) := by
        rw [hNe, hNe, hNe]; ring_nf
      have hNe1 : 1 ≤ N ^ (ε / 2) := Real.one_le_rpow hN (by positivity)
      rw [e2]
      conv_lhs => rw [e1]
      have := hTn (-(1 / 12) : ℝ)
      have h3 := hNn (3 / 4 : ℝ)
      have h4 := hNn (ε / 2)
      have hA : 0 ≤ N ^ (ε / 2) * N ^ (3 / 4 : ℝ) * T ^ (-(1 / 12) : ℝ) := by positivity
      calc N ^ (ε / 2) * (T ^ (13 / 12 : ℝ) * T ^ (-(1 / 12) : ℝ)) * N ^ (3 / 4 : ℝ)
          = (N ^ (ε / 2) * N ^ (3 / 4 : ℝ) * T ^ (-(1 / 12) : ℝ)) * T ^ (13 / 12 : ℝ) := by ring
        _ ≤ (N ^ (ε / 2) * N ^ (3 / 4 : ℝ) * T ^ (-(1 / 12) : ℝ)) * (N ^ (1 / 4 : ℝ) * N ^ (ε / 2)) := by
            apply mul_le_mul_of_nonneg_left _ hA
            calc T ^ (13 / 12 : ℝ) ≤ N ^ (1 / 4 : ℝ) := hT13
              _ = N ^ (1 / 4 : ℝ) * 1 := (mul_one _).symm
              _ ≤ N ^ (1 / 4 : ℝ) * N ^ (ε / 2) := mul_le_mul_of_nonneg_left hNe1 (hNn _)
        _ = N ^ (ε / 2) * N ^ (3 / 4 : ℝ) * N ^ (1 / 4 : ℝ) * N ^ (ε / 2) * T ^ (-(1 / 12) : ℝ) := by
            ring
    have hD : 0 ≤ |D2| * B := mul_nonneg (abs_nonneg _) hB
    calc |D2| * N ^ (ε / 2) * T * B * Ws ≤ |D2| * N ^ (ε / 2) * T * B * (3 * N ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hWs (by have := hNn (ε / 2); positivity)
      _ = 3 * (|D2| * B) * (N ^ (ε / 2) * T * N ^ (3 / 4 : ℝ)) := by ring
      _ ≤ 3 * (|D2| * B) * (N ^ (1 + ε) * T ^ (-(1 / 12) : ℝ)) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 3 * |D2| * N ^ (1 + ε) * T ^ (-(1 / 12) : ℝ) * B := by ring
  -- term 2
  have t2 : |D2| * N ^ (ε / 2) * B * (|C| * N / T ^ (1 / 12 : ℝ)) ≤
      |D2| * |C| * N ^ (1 + ε) * T ^ (-(1 / 12) : ℝ) * B := by
    have hdiv : |C| * N / T ^ (1 / 12 : ℝ) = |C| * N * T ^ (-(1 / 12) : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hT0.le]
    have hNN : N ^ (ε / 2) * N ≤ N ^ (1 + ε) := by
      calc N ^ (ε / 2) * N = N ^ (ε / 2) * N ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = N ^ (1 + ε / 2) := by rw [hNe]; ring_nf
        _ ≤ N ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    rw [hdiv]
    have hK : 0 ≤ |D2| * |C| * T ^ (-(1 / 12) : ℝ) * B := by
      have := hTn (-(1 / 12) : ℝ); positivity
    calc |D2| * N ^ (ε / 2) * B * (|C| * N * T ^ (-(1 / 12) : ℝ))
        = (|D2| * |C| * T ^ (-(1 / 12) : ℝ) * B) * (N ^ (ε / 2) * N) := by ring
      _ ≤ (|D2| * |C| * T ^ (-(1 / 12) : ℝ) * B) * N ^ (1 + ε) := mul_le_mul_of_nonneg_left hNN hK
      _ = |D2| * |C| * N ^ (1 + ε) * T ^ (-(1 / 12) : ℝ) * B := by ring
  -- term 3
  have t3 : |Dw| * N ^ (ε / 2) * T ^ (1 / 12 : ℝ) * (B * (|D1| * N ^ (1 + ε / 2) * T ^ (-(1 / 6) : ℝ))) =
      |Dw| * |D1| * N ^ (1 + ε) * T ^ (-(1 / 12) : ℝ) * B := by
    have eN : N ^ (ε / 2) * N ^ (1 + ε / 2) = N ^ (1 + ε) := by rw [hNe]; ring_nf
    have eT : T ^ (1 / 12 : ℝ) * T ^ (-(1 / 6) : ℝ) = T ^ (-(1 / 12) : ℝ) := by rw [hTe]; norm_num
    calc |Dw| * N ^ (ε / 2) * T ^ (1 / 12 : ℝ) * (B * (|D1| * N ^ (1 + ε / 2) * T ^ (-(1 / 6) : ℝ)))
        = |Dw| * |D1| * (N ^ (ε / 2) * N ^ (1 + ε / 2)) * (T ^ (1 / 12 : ℝ) * T ^ (-(1 / 6) : ℝ)) * B := by
          ring
      _ = |Dw| * |D1| * N ^ (1 + ε) * T ^ (-(1 / 12) : ℝ) * B := by rw [eN, eT]
  linarith

theorem main : H1 → H2 → OMA.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1.H2 := by
  intro hA hB hW ε hε
  obtain ⟨C, hC⟩ := hW
  obtain ⟨Dw, hDw⟩ := hC (ε / 2) (by positivity)
  obtain ⟨D1, hD1⟩ := hA (ε / 2) (by positivity)
  obtain ⟨D2, hD2⟩ := hB (ε / 2) (by positivity)
  refine ⟨3 * |D2| + |D2| * |C| + |Dw| * |D1|, ?_⟩
  filter_upwards [hDw, hD1, hD2, eventually_ge_atTop 3] with N hwN h1N h2N hN3
  intro T hT1 hT2 s b Λs f w hΛs hf hw θ
  dsimp only at hwN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hT0 : 0 < T := by linarith
  set X : ℝ := T ^ (1 / 12 : ℝ) with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow hT1 (by norm_num)
  have hXN : X ≤ N := by
    calc X ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
      _ = T := Real.rpow_one T
      _ ≤ (N : ℝ) ^ (1 / 120 : ℝ) := hT2
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = N := Real.rpow_one _
  obtain ⟨v, a, ha, hv, haint, hwv⟩ := hwN X hX1 hXN
  set Y : ℝ := (N : ℝ) / (2 * log N) with hY
  have hwv' : ∀ n ∈ Icc 1 N, ((w n - v n : ℝ) : ℂ) = ∫ ξ, a ξ * (𝐞 ((ξ / Y) * n) : ℂ) := by
    intro n hn
    have h := hwv n hn
    have hwn : w n = exp (-(n / Y)) / √(n / Y) := by
      rw [hw n, hY, div_div_eq_mul_div]; ring_nf
    rw [hwn, h]
    congr 1
    ext ξ
    rw [Real.fourierChar_apply]
    congr 2
    push_cast
    ring
  set g : ℕ → ℝ := fun n => (if (n + 1).Prime then log ((n + 1 : ℕ) : ℝ) else 0) - Λs (n + 1) with hg
  set L : ℕ := ⌈√(N : ℝ)⌉₊ with hL
  have hsqrt : (N : ℝ) ^ (1 / 2 : ℝ) = √(N : ℝ) := (Real.sqrt_eq_rpow _).symm
  have hLge : √(N : ℝ) ≤ L := Nat.le_ceil _
  have hLN : L ≤ N := by
    rw [hL, Nat.ceil_le]
    calc √(N : ℝ) ≤ √(N : ℝ) * √(N : ℝ) :=
          le_mul_of_one_le_right (Real.sqrt_nonneg _) (by rw [Real.one_le_sqrt]; exact hN1)
      _ = N := Real.mul_self_sqrt hN0.le
  have h2 := h2N T hT1 hT2 Λs hΛs
  have hsmall : ∀ n ∈ Ioc 0 L, |g n| ≤ |D2| * (N : ℝ) ^ (ε / 2) * T := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    refine ((h2 (n + 1) (by omega) (by omega)).1).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.rpow_pos_of_pos hN0 (ε / 2)).le) hT0.le
  have hlarge : ∀ n ∈ Ioc L N, |g n| ≤ |D2| * (N : ℝ) ^ (ε / 2) := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    have hlt : (N : ℝ) ^ (1 / 2 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      rw [hsqrt]
      have : (L : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : L < n + 1)
      linarith
    refine ((h2 (n + 1) (by omega) (by omega)).2 hlt).trans ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_pos_of_pos hN0 _).le
  have hH : ∀ γ : ℝ, ‖∑ n ∈ Ioc L N, ((g n : ℝ) : ℂ) * (𝐞 (γ * n) : ℂ)‖ ≤
      |D1| * (N : ℝ) ^ (1 + ε / 2) * T ^ (-(1 / 6) : ℝ) := by
    intro γ
    refine (h1N T hT1 hT2 Λs hΛs L (by rw [hsqrt]; exact hLge) hLN γ).trans ?_
    have := Real.rpow_pos_of_pos hN0 (1 + ε / 2)
    have := Real.rpow_pos_of_pos hT0 (-(1 / 6) : ℝ)
    have h' : D1 ≤ |D1| := le_abs_self _
    have hK : 0 ≤ (N : ℝ) ^ (1 + ε / 2) * T ^ (-(1 / 6) : ℝ) := by positivity
    nlinarith
  have hv' : ∑ n ∈ Icc 1 N, |v n| ≤ |C| * N / X := by
    refine hv.trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hN0.le)
      (by linarith)
  have haint' : ∫ ξ, ‖a ξ‖ ≤ |Dw| * (N : ℝ) ^ (ε / 2) * X := by
    refine haint.trans ?_
    have := Real.rpow_pos_of_pos hN0 (ε / 2)
    have h' : Dw ≤ |Dw| := le_abs_self _
    have hK : 0 ≤ (N : ℝ) ^ (ε / 2) * X := by positivity
    nlinarith
  have hw0 : ∀ n, 0 ≤ w n := fun n => by rw [hw n]; positivity
  have hcore := core N L hLN s b g w v a Y (|D2| * (N : ℝ) ^ (ε / 2) * T) (|D2| * (N : ℝ) ^ (ε / 2))
    (|C| * N / X) (|Dw| * (N : ℝ) ^ (ε / 2) * X) (|D1| * (N : ℝ) ^ (1 + ε / 2) * T ^ (-(1 / 6) : ℝ))
    (by have := Real.rpow_pos_of_pos hN0 (ε / 2); positivity)
    (by have := Real.rpow_pos_of_pos hN0 (ε / 2); positivity)
    hw0 hsmall hlarge hH ha hv' haint' hwv' θ
  have hWs := small_weight N hN3 w hw
  have hWs0 : 0 ≤ ∑ n ∈ Ioc 0 L, w n := Finset.sum_nonneg fun n _ => hw0 n
  have hB0 : 0 ≤ ∑ α ∈ s, ‖b α‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hfin := finish N T (∑ α ∈ s, ‖b α‖) D1 D2 Dw C ε (∑ n ∈ Ioc 0 L, w n) hN1 hT1 hT2 hB0 hε
    hWs0 hWs
  simp_rw [hf]
  calc |∑ n ∈ Icc 1 N, ((if (n + 1).Prime then log ((n + 1 : ℕ) : ℝ) else 0) - Λs (n + 1)) *
        (∑ α ∈ s, b α * (𝐞 (α * n) : ℂ)).re * w n * cos (2 * π * n * θ)|
      = |∑ n ∈ Icc 1 N, g n * (∑ α ∈ s, b α * (𝐞 (α * n) : ℂ)).re * w n * cos (2 * π * n * θ)| := rfl
    _ ≤ _ := hcore
    _ ≤ _ := by
        rw [hX]
        exact hfin

end OMA.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1_H2_R1
